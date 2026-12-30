/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V4.Arm64ShallowBridges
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
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5MainRunDecompShards.Meta
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli::run` `Call::Keygen` Loop Body — Kyber Half & Drops (`Cli.MainRunKeygenLoopKyber`)

ProofLib V5 verification of the second half of the `for i in 1..=n` loop body
(`B197` → `B198` → `B199` → `B200` → `B201` → `B202` → `B203` → `B204` → `B205` → `B206` →
`B207` → `B208` → `B209` → `B210` → `B211` → `B212`, `cliRunAtom + 0x1cd8..+0x233c`):
- `64 × Coins::next_u32` stride-4 seed assembly into `[ab 0 + 5968 .. ab 0 + 6032)`
- `mlkem1024::kyber::generate_key_pair` (excused via `SampleNttExcuseCtxKeygen` on divergence)
- boxing `KemKeyPairOwn` + `kem::Key<Public>::serialize`
- XEdDSA signature + `<KyberPreKeyRecord as GenericSignedPreKey>::new`
- `KyberPreKeyFiles::save_one_time` + `PublicFiles::kyber_pre_key`
- dropping `KyberPreKeyRecord`, `sig`, `kem::KeyPair`, and the live `PreKeyRecordOwn`
- branching back to `B195` (`k + 1 < n`) or exiting to `B213` (`k + 1 = n`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName MachineRegs
  AbiSpec AbiCallOk RODataAtomLoaded emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro bupd_mono
)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open ProofLib.V4 (
  AllocaId BlockId Op Term Val W MemW envGet envGetList wpOps wpTerm
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession (stride4Bytes64 le32)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtxKeygen)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustBoxSliceOwn ResultNeg2AnyErrOwn
  IdentityKeyPairAt KemKeyPairOwn PreKeyRecordOwn
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDw coinsTb coinsDw_truncate8)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainDataCtxPart1)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes SignedPreKeyRecordStructureOwn StoresOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  BoxSliceRegsOwn dirUpsert dirUpsert_length_le oneTimeKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresDropRec (
  dropGlueKemKeyPairSpec cli_drop_glue_kem_key_pair_gen_ok
  dropGluePreKeyRecordSpec cli_drop_glue_pre_key_record_gen_ok
  dropGlueKyberPreKeyRecordSpec cli_drop_glue_kyber_pre_key_record_gen_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (mainCore_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_storesDrop
)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunFnSplit runArch runExtEnv runSymAddr runWpBlock runWpOps RunAbOk
  runRegsOfGprs runRegsOfSret run_wp_abi_0 run_wp_abi_1 run_wp_abi_2 run_wp_abi_sret
  run_wpOps_elimBupd_call
)
open LibsignalBinary.Proofs.Cli.MainRun1b (
  sepExists_l pure_l bupd_elim_l bupd_elim_2 bupd_elim_3
  elimBupd_runWpOps_of_pureThenBupd elimBupd_runWpBlock_of_head_ok
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  ITER_POOL_PHYS ITER_POOL_SLOTS6400
  rustDeallocDeserSpec kemPublicKeySerializeDeserSpec
  dirPutStringPoolPhys dirPutStringPoolSlots6400 pathPoolPhys pathPoolSlots6400
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  keygenCoinsOff tapeSliceVec tapeSliceVec_drop keygenCurveKeyPair keygenKyberPair keygenKyberRecord
  keygenStoresAfterPrelude keygenStepOpkStores keygenStepKyberStores keygenStoresPrefix keygenStoresFinal
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
  kyberPreKeyNewPoolPhys kyberPreKeyNewPoolSlots6400 kpkSaveOtPoolPhys kpkSaveOtPoolSlots6400
  pubKyberPoolPhys pubKyberPoolSlots6400
  kyberGenerateKeyPairUncondSpec xeddsaSignDeserSpec
  cliKyberPreKeyNewDeserSpec cliKyberPreKeyFilesSaveOneTimeDeserSpec cliPublicFilesKyberPreKeyDeserSpec
  KeygenRunDeps KeygenEpilogueFrame KeygenPreludeLiveFrame KeygenLoopInv KeygenMidLoopInv
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed (
  run_wp_next_u32 drawU32Ops u32SlotsUninit u32SlotsVal u32SlotsUninit_append u32SlotsVal_append
  bupd_forget_u32SlotsVal descSlots4 ptsToUninit_eq_u32SlotsUninit_desc envGet_append_right
  run_wp_drawU32Ops packSingleOps u8ScatterUninit u8ScatterVal run_wp_packSingleOps
  packPairOps packPairSrcOffs packPairDstOffs run_wp_packPairOps
  rangeNats u8ScatterUninit_rangeNats u8ScatterVal_rangeNats stride4Bytes64_toList_eq_range
  u8ScatterUninit_append u8ScatterVal_append
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
)
open scoped LibsignalBinary.Proofs.Common.FastSep

private abbrev xeddsaSignMultipartCoinsAtom : CodeAtom :=
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom

/-! ## 1. Symbol-Address, Budget, & Pure Helpers -/

private theorem runSymAddr_3 (pl : LinkPlacement) :
    runSymAddr pl 3 = pl.symAddr rustNoAllocShimSym := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 3, target := .sym rustNoAllocShimSym false, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_4 (pl : LinkPlacement) :
    runSymAddr pl 4 = pl.symAddr rustAllocSym := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 4, target := .sym rustAllocSym false, addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_6 (pl : LinkPlacement) :
    runSymAddr pl 6 = pl.symAddr rustDeallocSym := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 6, target := .sym rustDeallocSym false, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_21 (pl : LinkPlacement) :
    runSymAddr pl 21 = pl.atomAddr xeddsaSignMultipartCoinsAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 21, target := .atom xeddsaSignMultipartCoinsAtom.id 0, addend := 0, ccId := 13, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_43 (pl : LinkPlacement) :
    runSymAddr pl 43 = pl.symAddr "memcpy" := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 43, target := .sym "memcpy" false, addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_55 (pl : LinkPlacement) :
    runSymAddr pl 55 =
      pl.symAddr "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair" := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 55, target := .sym "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair" false, addend := 0, ccId := 9, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_sym_zero] using h

private theorem runSymAddr_56 (pl : LinkPlacement) :
    runSymAddr pl 56 = pl.atomAddr LibsignalBinary.Proofs.Cli.KeygenPlacement.cliKyberPreKeyNewAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 56, target := .atom LibsignalBinary.Proofs.Cli.KeygenPlacement.cliKyberPreKeyNewAtom.id 0, addend := 0, ccId := 15, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_59 (pl : LinkPlacement) :
    runSymAddr pl 59 = pl.atomAddr LibsignalBinary.Proofs.Cli.KeygenPlacement.cliPublicFilesKyberPreKeyAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 59, target := .atom LibsignalBinary.Proofs.Cli.KeygenPlacement.cliPublicFilesKyberPreKeyAtom.id 0, addend := 0, ccId := 17, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_64 (pl : LinkPlacement) :
    runSymAddr pl 64 =
      pl.atomAddr LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 64, target := .atom LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom.id 0, addend := 0, ccId := 18, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_65 (pl : LinkPlacement) :
    runSymAddr pl 65 = pl.atomAddr LibsignalBinary.Proofs.Cli.KeygenPlacement.cliKyberPreKeyFilesSaveOneTimeAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 65, target := .atom LibsignalBinary.Proofs.Cli.KeygenPlacement.cliKyberPreKeyFilesSaveOneTimeAtom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_66 (pl : LinkPlacement) :
    runSymAddr pl 66 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id := by
  have h := MainRun1a.runSymAddr_sym pl
    (d := { sym := 66, target := .atom lanon_003f00a79e91920624d59726495b7b90_48Atom.id 0, addend := 0 })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_67 (pl : LinkPlacement) :
    runSymAddr pl 67 = pl.atomAddr LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueKyberPreKeyRecordAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 67, target := .atom LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueKyberPreKeyRecordAtom.id 0, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_68 (pl : LinkPlacement) :
    runSymAddr pl 68 = pl.atomAddr LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueKemKeyPairAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 68, target := .atom LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueKemKeyPairAtom.id 0, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem runSymAddr_69 (pl : LinkPlacement) :
    runSymAddr pl 69 = pl.atomAddr LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGluePreKeyRecordAtom.id := by
  have h := MainRun1a.runSymAddr_callee pl
    (d := { sym := 69, target := .atom LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGluePreKeyRecordAtom.id 0, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv })
    (by decide +kernel)
  simpa [LinkPlacement.resolveTarget_atom_zero] using h

private theorem envGet_cons_zero (v : Val) (env : List Val) :
    envGet (v :: env) 0 = v := rfl

private theorem envGet_cons_succ (v : Val) (env : List Val) (i : Nat) :
    envGet (v :: env) (i + 1) = envGet env i := rfl

private theorem run_wp_undef_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {ty : ProofLib.V4.Ty} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hCont : ∀ v : Val, v.ty = ty → P ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab rest (v :: env) k) :
    P ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab (.undef ty :: rest) env k := by
  unfold runWpOps at hCont ⊢
  exact ProofLib.V4.Tactics.wpOps_undef_erased
    (A := runArch (onExit := onExit) pl ctx maxCallee ab) hCont

private theorem run_wp_pure_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {pop : ProofLib.V4.CorePureOp} {args : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hCont : P ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab rest
      (ProofLib.V4.evalCorePureOp (runSymAddr pl) ab 0#64 pop (envGetList env args) :: env) k) :
    P ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab (.pure pop args :: rest) env k := by
  unfold runWpOps at hCont ⊢
  exact ProofLib.V4.Tactics.wpOps_pure_erased_step
    (runArch (onExit := onExit) pl ctx maxCallee ab)
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} ab (fun o _ => onExit o) hCont

private theorem trunc8_zext64_of_dw (tape : List (BitVec 8)) (bOff j : Nat) :
    ((coinsDw tape bOff j).zeroExtend 64).truncate 8 = coinsTb tape bOff j := by
  rw [show ((coinsDw tape bOff j).zeroExtend 64).truncate 8 = (coinsDw tape bOff j).truncate 8 by bv_omega]
  exact coinsDw_truncate8 tape bOff j

private theorem ptsToU64_eq_u32_pair (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU32 addr dq (v.truncate 32) ∗ ptsToU32 (addr + 4#64) dq ((v >>> 32).truncate 32)) := by
  have hle : Arm64.leBytes64 v = Arm64.leBytes32 (v.truncate 32) ++ Arm64.leBytes32 ((v >>> 32).truncate 32) := by
    simp only [Arm64.leBytes64, Arm64.leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb', BitVec.truncate, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
          BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        omega
  have h := ptsTo_append (addr := addr) (dq := dq)
    (bs1 := Arm64.leBytes32 (v.truncate 32)) (bs2 := Arm64.leBytes32 ((v >>> 32).truncate 32)) (by simp)
  simpa only [ptsToU64, ptsToU32, hle, Arm64.leBytes32, List.length_cons, List.length_nil] using h

private theorem ctx_add_ro48 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id).toNat +
        oneTimeKyberDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded
        oneTimeKyberDirBytes) := by
  have hro : ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_48Atom pl :=
    Entails.trans (LibsignalBinary.Proofs.LinkBase.cliAllLoadedCtx_to_mainCore hctx) (by
      unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx
        LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtx
        LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart1; sep_cancel)
  have hpts0 : RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_48Atom pl ⊢
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded
        oneTimeKyberDirBytes := by
    have h := AtomSep.ObjLink.roDataAtomLoaded_noRelocs
      (atom := lanon_003f00a79e91920624d59726495b7b90_48Atom) (pl := pl) (by decide) (by decide)
    have hbytes : lanon_003f00a79e91920624d59726495b7b90_48Atom.bytes = oneTimeKyberDirBytes := by decide
    rwa [hbytes] at h
  have hpts := Entails.trans hpts0 (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap _ _ _)
  exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
    (sepConj_mono_right _ (Entails.trans hro hpts))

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

private theorem split_uninit_38 (spF : BitVec 64) :
    ptsToUninit (spF + 0x38#64) 0x158 =
      (ptsToUninit (spF + 0x38#64) 4 ∗ ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x40#64) 0x150) := by
  have h := ptsToUninit_eq_segments [4, 4, 0x150] (spF + 0x38#64) (by decide)
  simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using h

private theorem keygenCoinsOff_succ_le {k : Nat} (hk : k < 100) : keygenCoinsOff (k + 1) ≤ 2 ^ 64 := by
  unfold keygenCoinsOff; omega

private theorem bupd_forget_ptsTo_len (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact ptsTo_uninit_of_full p bs

private theorem bupd_forget_u32 (p : BitVec 64) (w : BitVec 32) :
    ptsToU32 p .full w ⊢ |==> ptsToUninit p 4 :=
  bupd_forget_ptsTo_len p (Arm64.leBytes32 w) 4 (by simp)

private theorem bupd_forget_u64 (p : BitVec 64) (w : BitVec 64) :
    ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 :=
  bupd_forget_ptsTo_len p (Arm64.leBytes64 w) 8 (by simp)

private theorem bupd_coins_merge (pl : LinkPlacement) (nextPtr : BitVec 64) (dq : Dfrac)
    (tape : List (BitVec 8)) (n1 n2 n3 : Nat) (hsum : n1 + n2 = n3) (hn3 : n3 ≤ 2 ^ 64) :
    (ptsTo nextPtr dq (tape.take (Nat.min n1 tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min n1 tape.length)) dq
        ((tape.drop n1).take (Nat.min n2 (tape.drop n1).length)) ∗
      CoinsState pl dq
        ((nextPtr + BitVec.ofNat 64 (Nat.min n1 tape.length)) +
          BitVec.ofNat 64 (Nat.min n2 (tape.drop n1).length))
        ((tape.drop n1).drop n2)) ⊢
      (ptsTo nextPtr dq (tape.take (Nat.min n3 tape.length)) ∗
        CoinsState pl dq (nextPtr + BitVec.ofNat 64 (Nat.min n3 tape.length)) (tape.drop n3)) := by
  have h1 : (tape.take (Nat.min n1 tape.length)).length = Nat.min n1 tape.length := by simp
  have h2 : Nat.min n1 tape.length + Nat.min n2 (tape.drop n1).length = Nat.min n3 tape.length := by
    simp only [List.length_drop, Nat.min_def]
    split <;> split <;> split <;> omega
  have happ : tape.take (Nat.min n1 tape.length) ++ (tape.drop n1).take (Nat.min n2 (tape.drop n1).length) =
      tape.take (Nat.min n3 tape.length) := by
    refine List.ext_getElem
      (by simp only [List.length_append, List.length_take, Nat.min_assoc, Nat.min_self]; exact h2)
      fun i hL hR => ?_
    rw [List.getElem_append]
    split
    · simp only [List.getElem_take]
    · rename_i hge
      simp only [List.getElem_take, List.getElem_drop, List.length_take, Nat.min_assoc, Nat.min_self] at hge ⊢
      congr 1
      have hlen_app : i < n1.min tape.length + n2.min (tape.drop n1).length := by
        simpa only [List.length_append, List.length_take, Nat.min_assoc, Nat.min_self] using hL
      simp only [List.length_drop, Nat.min_def] at hge hlen_app ⊢
      by_cases hle : n1 ≤ tape.length <;> simp only [hle, ↓reduceIte] at hge hlen_app ⊢ <;>
        split at hlen_app <;> omega
  have hpts := ptsTo_append (addr := nextPtr) (dq := dq)
    (bs1 := tape.take (Nat.min n1 tape.length))
    (bs2 := (tape.drop n1).take (Nat.min n2 (tape.drop n1).length))
    (by
      simp only [List.length_take, Nat.min_assoc, Nat.min_self]
      rw [h2]
      exact Nat.le_trans (Nat.min_le_left _ _) hn3)
  rw [h1, happ] at hpts
  have haddr : nextPtr + BitVec.ofNat 64 (Nat.min n1 tape.length) +
      BitVec.ofNat 64 (Nat.min n2 (tape.drop n1).length) =
      nextPtr + BitVec.ofNat 64 (Nat.min n3 tape.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h2]
  have hdrop : (tape.drop n1).drop n2 = tape.drop n3 := by
    rw [List.drop_drop, hsum]
  rw [haddr, hdrop, ← sepConj_assoc, ← hpts]
  exact Entails.rfl

private theorem open_resUnit {γ : GName} (p : BitVec 64) :
    ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) p .full (some ()) ⊢
      ∃ₛ pad : List (BitVec 8), ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ pad.length = 40⌝ ∗
        ptsToU64 p .full resultOkNeg2Word ∗ ptsTo (p + 8#64) .full pad := by
  unfold ResultNeg2AnyErrOwn
  dsimp only
  refine AtomSep.sepExists_elim fun pad => ?_
  refine MainRun1b.exists_intro_r pad ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (pure_l fun ⟨h1, _, h2⟩ => ?_)
  rw [show BitVec.ofNat 64 (8 + 0) = 8#64 by decide]
  exact pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel)

private theorem bupd_forget_resUnit (p : BitVec 64) {pad : List (BitVec 8)} (hpad : pad.length = 40) :
    (ptsToU64 p .full resultOkNeg2Word ∗ ptsTo (p + 8#64) .full pad) ⊢ |==> ptsToUninit p 48 := by
  have h1 := bupd_forget_u64 p resultOkNeg2Word
  have h2 := bupd_forget_ptsTo_len (p + 8#64) pad 40 hpad
  have hm := MainRun1b.bupd_merge (ptsToUninit p 8) (ptsToUninit (p + 8#64) 40)
  have hcomb : (ptsToU64 p .full resultOkNeg2Word ∗ ptsTo (p + 8#64) .full pad) ⊢
      |==> (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 40) :=
    Entails.trans (Entails.trans (sepConj_mono_left _ h1) (sepConj_mono_right _ h2)) hm
  have hadd := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  rw [← hadd] at hcomb; exact hcomb

/-! ## 2. Block Descriptors (`B197`–`B212`) & `ElimBupd` for `B197` -/

private def b197Ops : List Op :=
  [Op.undef (.int .w64),
   Op.pure (.trunc .w64 .w32) [1],
   Op.pure (.const .w32 1#32) [],
   Op.pure (.bin .add .w32) [1, 0],
   Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w32 0#32) [],
   Op.pure (.cmp .slt .w32) [2, 0],
   Op.pure (.cmp .eq .w32) [3, 1],
   Op.pure (.ovf .addU .w32) [6, 5],
   Op.pure (.ovf .addS .w32) [7, 6],
   Op.pure (.allocaAddr 0 60) [],
   Op.pure (.trunc .w64 .w32) [17],
   Op.store .w32 1 0]

private theorem b197_blk :
    cliRunFnSplit.blocks[197]? = some
      { params := List.replicate 8 (.int .w64)
        ops := b197Ops
        term := Term.condBr 3 328 [11] 198 [19, 7, 17, 16, 15, 14, 13, 12] } := by
  decide +kernel

/-- `B197` starts with `Op.undef` followed by pure ops and `Op.store`, so `runWpBlock ... 197`
    eliminates `|==>`. -/
theorem elimBupd_runWpBlock_197
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} (args : List Val) :
    AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 197 args) := by
  rw [MainRun1a.runWpBlock_step b197_blk]
  dsimp only [b197Ops]
  unfold runWpOps
  exact @ProofLib.Core.V5.instElimBupdWpOpsUndef _
    (runArch (onExit := onExit) pl ctx maxCallee ab)
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab)
    {} ab (fun o _ => onExit o) (.int .w64) b197Ops.tail args.reverse _
    (fun v => elimBupd_runWpOps_of_pureThenBupd b197Ops.tail (v :: args.reverse) (by decide))

private def b198Offs : List Nat :=
  [384, 376, 368, 360, 356, 344, 336, 328, 320, 312, 304, 296, 288, 284, 272, 264, 256, 248, 240, 232]

private def b199Offs : List Nat := descSlots4 148 21

private def b200OffsA : List Nat := descSlots4 104 10

private def b200OffsB : List Nat := [100, 96, 92, 76, 72, 68, 64]

private def loopKyberSeedOffsA : List Nat :=
  (392 :: b198Offs) ++ b199Offs ++ (144 :: b200OffsA)

private def loopKyberSeedOffsB : List Nat := b200OffsB

private def b201Singles : List (Nat × Nat) :=
  [(356, 5), (344, 6), (336, 7), (328, 8), (320, 9), (312, 10), (304, 11), (296, 12),
   (288, 13), (284, 14), (272, 15), (264, 16), (256, 17), (248, 18), (240, 19)]

private def b201Pairs : List (Nat × Nat × Nat) :=
  [(228, 20, 21), (220, 22, 23), (212, 24, 25), (204, 26, 27), (196, 28, 29)]

private def b202PairsA : List (Nat × Nat × Nat) :=
  [(180, 32, 33), (172, 34, 35), (164, 36, 37), (156, 38, 39), (148, 40, 41),
   (140, 42, 43), (132, 44, 45), (124, 46, 47), (116, 48, 49), (108, 50, 51)]

private def b202MidPair : List (Nat × Nat × Nat) := [(100, 52, 54)]

private def b202PairsB : List (Nat × Nat × Nat) :=
  [(92, 55, 56), (72, 57, 58), (64, 59, 60)]

private def b201HeadOps : List Op :=
  [Op.pure (.allocaAddr 0 4096) [], Op.pure (.allocaAddr 0 392) [], Op.load .w32 0,
   Op.pure (.zext .w32 .w64) [0], Op.pure (.const .w64 1872#64) [], Op.pure (.bin .add .w64) [4, 0],
   Op.pure (.trunc .w64 .w8) [2], Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 384) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 63#64) [], Op.pure (.bin .add .w64) [5, 0], Op.pure (.trunc .w64 .w8) [23],
   Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 4096) [], Op.pure (.const .w64 1#64) [], Op.pure (.bin .add .w64) [9, 0],
   Op.pure (.trunc .w64 .w8) [6], Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 376) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 1872#64) [], Op.pure (.bin .add .w64) [7, 0], Op.pure (.const .w64 53#64) [],
   Op.pure (.bin .add .w64) [17, 0], Op.pure (.trunc .w64 .w8) [27], Op.store .w8 1 0,
   Op.pure (.const .w64 2#64) [], Op.pure (.bin .add .w64) [20, 0], Op.pure (.trunc .w64 .w8) [7],
   Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 368) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 61#64) [], Op.pure (.bin .add .w64) [26, 0], Op.pure (.trunc .w64 .w8) [40],
   Op.store .w8 1 0,
   Op.pure (.const .w64 3#64) [], Op.pure (.bin .add .w64) [29, 0], Op.pure (.trunc .w64 .w8) [5],
   Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 360) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 62#64) [], Op.pure (.bin .add .w64) [35, 0], Op.pure (.trunc .w64 .w8) [42],
   Op.store .w8 1 0,
   Op.pure (.const .w64 4#64) [], Op.pure (.bin .add .w64) [38, 0], Op.pure (.trunc .w64 .w8) [5],
   Op.store .w8 1 0]

private def b201TailOps : List Op :=
  [Op.pure (.allocaAddr 0 188) [], Op.load .w32 0, Op.pure (.const .w64 4#64) [],
   Op.pure (.bin .add .w64) [2, 0], Op.load .w32 0, Op.pure (.zext .w32 .w64) [3],
   Op.pure (.zext .w32 .w64) [1]]

private def b202HeadOps : List Op :=
  [Op.pure (.const .w64 30#64) [], Op.pure (.bin .add .w64) [11, 0], Op.pure (.trunc .w64 .w8) [3],
   Op.store .w8 1 0,
   Op.pure (.const .w64 31#64) [], Op.pure (.bin .add .w64) [14, 0], Op.pure (.trunc .w64 .w8) [7],
   Op.store .w8 1 0]

private def b202TailOps : List Op :=
  [Op.call 55 9 [200, 0],
   Op.pure (.allocaAddr 0 4096) [], Op.pure (.allocaAddr 0 1232) [],
   Op.pure (.const .w32 3168#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 1872#64) [], Op.pure (.bin .add .w64) [4, 0],
   Op.call 43 8 [0, 4, 2],
   Op.pure (.allocaAddr 0 8192) [], Op.pure (.allocaAddr 0 1232) [],
   Op.pure (.const .w32 1568#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 944#64) [], Op.pure (.bin .add .w64) [4, 0],
   Op.pure (.const .w64 3168#64) [], Op.pure (.bin .add .w64) [5, 0],
   Op.call 43 8 [2, 0, 4],
   Op.call 3 3 [],
   Op.pure (.const .w32 1568#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w32 1#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.call 4 4 [2, 0],
   Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [1, 0]]

private theorem b198_blk :
    cliRunFnSplit.blocks[198]? = some
      { params := List.replicate 8 (.int .w64)
        ops := [Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [3, 0],
                Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 3],
                Op.call 13 10 [], Op.pure (.allocaAddr 0 392) [], Op.pure (.trunc .w64 .w32) [1],
                Op.store .w32 1 0] ++ drawU32Ops 9 b198Offs
        term := Term.br 199 [114, 113, 103, 112, 111, 110, 109, 108] } := by
  decide +kernel

private theorem b199_blk :
    cliRunFnSplit.blocks[199]? = some
      { params := List.replicate 8 (.int .w64)
        ops := drawU32Ops 1 b199Offs ++
          [Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [107, 0]]
        term := Term.br 200 [114, 113, 112, 111, 110, 109, 108, 107] } := by
  decide +kernel

private theorem b200_blk :
    cliRunFnSplit.blocks[200]? = some
      { params := List.replicate 8 (.int .w64)
        ops := [Op.call 13 10 [], Op.pure (.allocaAddr 0 144) [], Op.pure (.trunc .w64 .w32) [1],
                Op.store .w32 1 0] ++
          drawU32Ops 4 b200OffsA ++
          [Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [55, 0], Op.call 13 10 [],
           Op.pure (.const .w32 0#32) [], Op.pure (.trunc .w64 .w32) [1], Op.pure (.bin .or .w32) [1, 0],
           Op.pure (.zext .w32 .w64) [0]] ++
          drawU32Ops 61 b200OffsB ++
          [Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [97, 0], Op.call 13 10 [],
           Op.pure (.const .w32 0#32) [], Op.pure (.trunc .w64 .w32) [1], Op.pure (.bin .or .w32) [1, 0],
           Op.pure (.zext .w32 .w64) [0],
           Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [104, 0], Op.call 13 10 [],
           Op.pure (.const .w32 0#32) [], Op.pure (.trunc .w64 .w32) [1], Op.pure (.bin .or .w32) [1, 0],
           Op.pure (.zext .w32 .w64) [0],
           Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [111, 0], Op.call 13 10 []]
        term := Term.br 201 [0, 119, 118, 117, 10, 116, 115, 114, 52, 113, 112, 3] } := by
  decide +kernel

private theorem b201_blk :
    cliRunFnSplit.blocks[201]? = some
      { params := List.replicate 12 (.int .w64)
        ops := b201HeadOps ++ packSingleOps 40 b201Singles ++ packPairOps 130 b201Pairs ++ b201TailOps
        term := Term.br 202 [186, 202, 218, 217, 216, 214, 213, 212, 210, 1, 0, 209] } := by
  decide +kernel

private theorem b202_blk :
    cliRunFnSplit.blocks[202]? = some
      { params := List.replicate 12 (.int .w64)
        ops := b202HeadOps ++ packPairOps 16 b202PairsA ++ packPairOps 146 b202MidPair ++
          packPairOps 159 b202PairsB ++ [Op.pure (.allocaAddr 0 1232) []] ++ b202TailOps
        term := Term.condBr 0 325 [] 203 [2, 221, 220, 219, 218, 217, 216, 215, 212] } := by
  decide +kernel

private def b203Ops : List Op :=
  [Op.pure (.allocaAddr 0 8192) [], Op.pure (.const .w32 1568#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 12], Op.pure (.const .w64 944#64) [],
   Op.pure (.bin .add .w64) [5, 0], Op.call 43 8 [15, 0, 4],
   Op.call 3 3 [],
   Op.pure (.const .w32 3168#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w32 1#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.call 4 4 [2, 0],
   Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [1, 0]]

private theorem b203_blk :
    cliRunFnSplit.blocks[203]? = some
      { params := List.replicate 9 (.int .w64)
        ops := b203Ops
        term := Term.condBr 0 326 [] 204 [2, 22, 21, 20, 19, 18, 17, 16, 15, 10] } := by
  decide +kernel

private def b204HeadOps : List Op :=
  [Op.pure (.allocaAddr 0 4096) [], Op.pure (.const .w32 3168#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 13], Op.pure (.const .w64 1872#64) [],
   Op.pure (.bin .add .w64) [5, 0], Op.call 43 8 [16, 0, 4],
   Op.pure (.const .w32 1568#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 11],
   Op.pure (.const .w32 1568#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.pure (.allocaAddr 0 960) [], Op.store .w64 0 5,
   Op.pure (.const .w32 3168#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.pure (.allocaAddr 0 952) [], Op.store .w64 0 18,
   Op.pure (.allocaAddr 0 968) [], Op.store .w64 0 14,
   Op.pure (.allocaAddr 0 976) [], Op.store .w64 0 3,
   Op.call 64 18 [8, 6]]

private def b204TailOps : List Op :=
  [Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 2],
   Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 3],
   Op.pure (.allocaAddr 0 544) [], Op.pure (.allocaAddr 0 1232) [],
   Op.pure (.const .w64 32#64) [], Op.pure (.bin .add .w64) [2, 0],
   Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [33, 0],
   Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 9],
   Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 9],
   Op.call 21 13 [8, 6, 2, 0, 4],
   Op.pure (.allocaAddr 0 1232) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 1#64) [], Op.pure (.bin .and .w64) [1, 0],
   Op.pure (.const .w64 0#64) [], Op.pure (.cmp .ne .w64) [1, 0]]

private theorem b204_blk :
    cliRunFnSplit.blocks[204]? = some
      { params := List.replicate 10 (.int .w64)
        ops := b204HeadOps ++ b204TailOps
        term := Term.condBr 0 311 [20, 49, 48, 47, 45, 18] 205 [52, 51, 50, 20, 49, 48, 47, 46, 45, 18] } := by
  decide +kernel

private def b205Ops : List Op :=
  [Op.pure (.allocaAddr 0 1240) [], Op.load .w64 0,
   Op.pure (.allocaAddr 0 1248) [], Op.load .w64 0,
   Op.pure (.allocaAddr 0 392) [], Op.store .w64 0 3,
   Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [6, 0]]

private theorem b205_blk :
    cliRunFnSplit.blocks[205]? = some
      { params := List.replicate 10 (.int .w64)
        ops := b205Ops
        term := Term.condBr 0 207 [16, 15, 14, 12, 11, 10, 3, 9, 8] 206 [16, 15, 14, 13, 12, 11, 10, 3, 9, 8, 7] } := by
  decide +kernel

private def b206Ops : List Op :=
  [Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 8],
   Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 3],
   Op.pure (.const .w32 1#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.call 6 5 [4, 2, 0]]

private theorem b206_blk :
    cliRunFnSplit.blocks[206]? = some
      { params := List.replicate 11 (.int .w64)
        ops := b206Ops
        term := Term.br 207 [16, 15, 14, 12, 11, 10, 9, 8, 7] } := by
  decide +kernel

private def b207Ops : List Op :=
  [Op.pure (.allocaAddr 0 392) [], Op.load .w64 0,
   Op.pure (.allocaAddr 0 1232) [], Op.pure (.allocaAddr 0 952) [],
   Op.pure (.const .w32 0#32) [], Op.pure (.trunc .w64 .w32) [12],
   Op.pure (.bin .or .w32) [1, 0], Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 11],
   Op.call 56 15 [7, 2, 6, 8, 0],
   Op.pure (.allocaAddr 0 8192) [], Op.pure (.const .w64 120#64) [],
   Op.pure (.bin .add .w64) [20, 0],
   Op.pure (.allocaAddr 0 1232) [], Op.pure (.const .w64 944#64) [],
   Op.pure (.bin .add .w64) [4, 0],
   Op.pure (.const .w32 0#32) [], Op.pure (.trunc .w64 .w32) [24],
   Op.pure (.bin .or .w32) [1, 0], Op.pure (.zext .w32 .w64) [0],
   Op.call 65 1 [4, 7, 0, 6],
   Op.pure (.allocaAddr 0 9136) [], Op.load .w64 0,
   Op.pure (.const .w64 2#64) [], Op.pure (.bin .add .w64) [1, 0],
   Op.pure (.const .w64 0#64) [],
   Op.pure (.cmp .slt .w64) [1, 0], Op.pure (.cmp .eq .w64) [2, 1],
   Op.pure (.ovf .addU .w64) [5, 4], Op.pure (.ovf .addS .w64) [6, 5],
   Op.pure .boolNot [2]]

private theorem b207_blk :
    cliRunFnSplit.blocks[207]? = some
      { params := List.replicate 9 (.int .w64)
        ops := b207Ops
        term := Term.condBr 0 309 [35, 34, 33, 32, 30] 208 [8, 38, 36, 35, 34, 33, 32, 31, 30] } := by
  decide +kernel

private def b208Ops : List Op :=
  [Op.pure (.allocaAddr 0 8192) [], Op.pure (.const .w64 280#64) [],
   Op.pure (.bin .add .w64) [9, 0],
   Op.pure (.allocaAddr 0 1232) [], Op.pure (.const .w64 944#64) [],
   Op.pure (.bin .add .w64) [4, 0],
   Op.pure (.symAddr 66 0) [], Op.pure (.const .w32 23#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.call 59 17 [3, 6, 2, 0, 5, 17],
   Op.pure (.allocaAddr 0 9136) [], Op.load .w64 0,
   Op.pure (.const .w64 2#64) [], Op.pure (.bin .add .w64) [1, 0],
   Op.pure (.const .w64 0#64) [],
   Op.pure (.cmp .slt .w64) [1, 0], Op.pure (.cmp .eq .w64) [2, 1],
   Op.pure (.ovf .addU .w64) [5, 4], Op.pure (.ovf .addS .w64) [6, 5],
   Op.pure .boolNot [2]]

private theorem b208_blk :
    cliRunFnSplit.blocks[208]? = some
      { params := List.replicate 9 (.int .w64)
        ops := b208Ops
        term := Term.condBr 0 309 [24, 23, 22, 21, 19] 209 [25, 24, 23, 22, 21, 20, 19] } := by
  decide +kernel

private def b209Ops : List Op :=
  [Op.pure (.allocaAddr 0 1232) [], Op.call 67 7 [0],
   Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [4, 0]]

private theorem b209_blk :
    cliRunFnSplit.blocks[209]? = some
      { params := List.replicate 7 (.int .w64)
        ops := b209Ops
        term := Term.condBr 0 211 [9, 8, 7, 6, 4, 3] 210 [9, 8, 7, 6, 5, 4, 3] } := by
  decide +kernel

private def b210Ops : List Op :=
  [Op.pure (.allocaAddr 0 392) [], Op.load .w64 0,
   Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 5],
   Op.pure (.const .w32 1#32) [], Op.pure (.zext .w32 .w64) [0],
   Op.call 6 5 [4, 2, 0]]

private theorem b210_blk :
    cliRunFnSplit.blocks[210]? = some
      { params := List.replicate 7 (.int .w64)
        ops := b210Ops
        term := Term.br 211 [12, 11, 10, 9, 7, 6] } := by
  decide +kernel

private def b211Ops : List Op :=
  [Op.pure (.allocaAddr 0 952) [], Op.call 68 7 [0],
   Op.pure (.allocaAddr 0 896) [], Op.call 69 7 [0],
   Op.pure (.allocaAddr 0 456) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.allocaAddr 0 48) [], Op.load .w64 0,
   Op.pure (.trunc .w64 .w32) [12], Op.pure (.trunc .w64 .w32) [3],
   Op.pure (.bin .sub .w32) [1, 0], Op.pure (.const .w32 0#32) [],
   Op.pure (.cmp .slt .w32) [1, 0], Op.pure (.cmp .eq .w32) [2, 1],
   Op.pure (.cmp .uge .w32) [5, 4], Op.pure (.ovf .subS .w32) [6, 5]]

private theorem b211_blk :
    cliRunFnSplit.blocks[211]? = some
      { params := List.replicate 6 (.int .w64)
        ops := b211Ops
        term := Term.condBr 1 213 [8, 17, 15] 212 [10, 8, 19, 18, 17, 16, 15] } := by
  decide +kernel

private def b212Ops : List Op :=
  [Op.pure (.allocaAddr 0 60) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.trunc .w64 .w32) [0], Op.pure (.trunc .w64 .w32) [10],
   Op.pure (.bin .sub .w32) [1, 0], Op.pure (.const .w32 0#32) [],
   Op.pure (.cmp .slt .w32) [1, 0], Op.pure (.cmp .eq .w32) [2, 1],
   Op.pure (.cmp .uge .w32) [5, 4], Op.pure (.ovf .subS .w32) [6, 5],
   Op.pure (.const .w32 0#32) [], Op.pure (.trunc .w64 .w32) [9],
   Op.pure (.bin .or .w32) [1, 0], Op.pure (.zext .w32 .w64) [0],
   Op.pure .boolNot [6], Op.pure .boolAnd [6, 0], Op.pure .boolNot [0]]

private theorem b212_blk :
    cliRunFnSplit.blocks[212]? = some
      { params := List.replicate 7 (.int .w64)
        ops := b212Ops
        term := Term.condBr 0 195 [24, 23, 22, 21, 20, 19, 18, 3] 213 [23, 20, 18] } := by
  decide +kernel

/-! ## 3. Seed Draw & Stride-4 Scatter (`B197` → `B202[0..219]`) -/

private def loopKyberGaps (base : BitVec 64) : SepProp :=
  ptsToUninit (base + 80#64) 12 ∗
  ptsToUninit (base + 236#64) 4 ∗ ptsToUninit (base + 244#64) 4 ∗ ptsToUninit (base + 252#64) 4 ∗
  ptsToUninit (base + 260#64) 4 ∗ ptsToUninit (base + 268#64) 4 ∗ ptsToUninit (base + 276#64) 8 ∗
  ptsToUninit (base + 292#64) 4 ∗ ptsToUninit (base + 300#64) 4 ∗ ptsToUninit (base + 308#64) 4 ∗
  ptsToUninit (base + 316#64) 4 ∗ ptsToUninit (base + 324#64) 4 ∗ ptsToUninit (base + 332#64) 4 ∗
  ptsToUninit (base + 340#64) 4 ∗ ptsToUninit (base + 348#64) 8 ∗ ptsToUninit (base + 364#64) 4 ∗
  ptsToUninit (base + 372#64) 4 ∗ ptsToUninit (base + 380#64) 4 ∗ ptsToUninit (base + 388#64) 4 ∗
  ptsToUninit (base + 396#64) 4

private theorem loopKyberSeed_uninit_eq (base : BitVec 64) :
    ptsToUninit (base + 0x40#64) 0x150 =
      (u32SlotsUninit base loopKyberSeedOffsA ∗ u32SlotsUninit base loopKyberSeedOffsB ∗
        loopKyberGaps base) := by
  have h1 : ptsToUninit (base + 0x40#64) 0x150 =
      (ptsToUninit (base + 64#64) 16 ∗ ptsToUninit (base + 80#64) 12 ∗
        ptsToUninit (base + 92#64) 144 ∗ ptsToUninit (base + 236#64) 164) := by
    have h := ptsToUninit_eq_segments [16, 12, 144, 164] (base + 64#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc,
      AtomSep.sepConj_emp] using h
  have hlo4 := ptsToUninit_eq_u32SlotsUninit_desc base 64 4 (by decide)
  have hmid36 := ptsToUninit_eq_u32SlotsUninit_desc base 92 36 (by decide)
  have hhi : ptsToUninit (base + 236#64) 164 =
      UninitSegments (base + 236#64)
        [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8,
         4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] :=
    ptsToUninit_eq_segments
      [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8,
       4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (base + 236#64) (by decide)
  have h36split : descSlots4 92 36 = descSlots4 104 33 ++ [100, 96, 92] := by decide
  have hA : loopKyberSeedOffsA =
      [392, 384, 376, 368, 360, 356, 344, 336, 328, 320, 312, 304, 296, 288,
       284, 272, 264, 256, 248, 240] ++ descSlots4 104 33 := by decide
  have hB : loopKyberSeedOffsB = [100, 96, 92] ++ descSlots4 64 4 := by decide
  rw [h1, hlo4, hmid36, h36split, u32SlotsUninit_append, hhi, hA, hB,
    u32SlotsUninit_append, u32SlotsUninit_append]
  dsimp only [UninitSegments, u32SlotsUninit, loopKyberGaps]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)

/-- Helper: executes the 55 head ops of `B201` (`b201HeadOps`) over opaque `rest`/`k`. -/
private theorem run_b201_head_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (tape : List (BitVec 8)) (bOff : Nat)
    (x19 x20 x21 x26 x27 x23 x29 x28 : BitVec 64)
    (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ envHead : List Val,
      envGet envHead 40 = Val.int .w64 (ab 0 + 5968#64) →
      envGet envHead 24 = Val.int .w64 (ab 0 + 5968#64) →
      envGetList envHead [56, 55, 54, 52, 51, 50, 48, 47] =
        [x19, x20, x21, x26, x27, x23, x29, x28].map (Val.int .w64) →
      (u32SlotsVal (ab 0) tape bOff 0 [392, 384, 376, 368, 360] ∗
        u8ScatterVal (ab 0 + 5968#64) tape bOff 0 [0, 1, 2, 3, 4] ∗
        ptsToU8 (ab 0 + 6021#64) .full (coinsTb tape bOff 53) ∗
        u8ScatterVal (ab 0 + 5968#64) tape bOff 61 [61, 62, 63] ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest envHead k) :
    (u32SlotsVal (ab 0) tape bOff 0 [392, 384, 376, 368, 360] ∗
      u8ScatterUninit (ab 0 + 5968#64) [0, 1, 2, 3, 4] ∗
      ptsToUninit (ab 0 + 6021#64) 1 ∗
      u8ScatterUninit (ab 0 + 5968#64) [61, 62, 63] ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (b201HeadOps ++ rest)
        ([(coinsDw tape bOff 63).zeroExtend 64, x19, x20, x21,
          (coinsDw tape bOff 61).zeroExtend 64, x26, x27, x23,
          (coinsDw tape bOff 53).zeroExtend 64, x29, x28,
          (coinsDw tape bOff 62).zeroExtend 64].map (Val.int .w64)).reverse k := by
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append,
    u32SlotsVal, u8ScatterUninit, b201HeadOps]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  dsimp only [runWpOps]
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  simp only [trunc8_zext64_of_dw]
  have hEnc8 : ∀ (p : BitVec 64) (b : BitVec 8),
      ptsTo p .full (Val.encodeLE .w8 (Val.int .w8 b)) = ptsToU8 p .full b := fun _ _ => rfl
  refine Entails.trans ?_ (hCont _ rfl rfl rfl)
  dsimp only [u32SlotsVal, u8ScatterVal]
  simp only [hEnc8, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Nat.reduceAdd]
  sep_perm

/-- Helper: executes `B201` (242 ops) and branches to `B202`. -/
private theorem run_b201_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (tape : List (BitVec 8)) (bOff : Nat)
    (x19 x20 x21 x26 x27 x23 x29 x28 : BitVec 64) (F : SepProp)
    (hCont :
      (u32SlotsVal (ab 0) tape bOff 0 loopKyberSeedOffsA ∗
        u8ScatterVal (ab 0 + 5968#64) tape bOff 0 (rangeNats 0 30) ∗
        u8ScatterUninit (ab 0 + 5968#64) (rangeNats 30 23) ∗
        ptsToU8 (ab 0 + 6021#64) .full (coinsTb tape bOff 53) ∗
        u8ScatterUninit (ab 0 + 5968#64) (rangeNats 54 7) ∗
        u8ScatterVal (ab 0 + 5968#64) tape bOff 61 (rangeNats 61 3) ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 202
          ([ab 0 + 5968#64, ab 0 + 5968#64, x19, x20, x21, x26, x27, x23, x29,
            (coinsDw tape bOff 31).zeroExtend 64, (coinsDw tape bOff 30).zeroExtend 64, x28].map
            (Val.int .w64))) :
    (u32SlotsVal (ab 0) tape bOff 0 loopKyberSeedOffsA ∗
      u8ScatterUninit (ab 0 + 5968#64) (rangeNats 0 64) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 201
        ([(coinsDw tape bOff 63).zeroExtend 64, x19, x20, x21,
          (coinsDw tape bOff 61).zeroExtend 64, x26, x27, x23,
          (coinsDw tape bOff 53).zeroExtend 64, x29, x28,
          (coinsDw tape bOff 62).zeroExtend 64].map (Val.int .w64)) := by
  have hoff_split : loopKyberSeedOffsA =
      [392, 384, 376, 368, 360] ++ b201Singles.map Prod.fst ++
      packPairSrcOffs b201Pairs ++ [192, 188] ++ packPairSrcOffs b202PairsA ++ [104] := by decide
  have hdst_split : rangeNats 0 64 =
      [0, 1, 2, 3, 4] ++ b201Singles.map Prod.snd ++ packPairDstOffs b201Pairs ++
      rangeNats 30 23 ++ [53] ++ rangeNats 54 7 ++ [61, 62, 63] := by decide
  have hLs1 : (b201Singles.map Prod.fst).length = 15 := rfl
  have hLs2 : (b201Singles.map Prod.snd).length = 15 := rfl
  have hLp1 : (packPairSrcOffs b201Pairs).length = 10 := rfl
  have hLpA : (packPairSrcOffs b202PairsA).length = 20 := rfl
  rw [hoff_split, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append,
    u32SlotsVal_append, u32SlotsVal_append]
  rw [hdst_split, u8ScatterUninit_append, u8ScatterUninit_append, u8ScatterUninit_append,
    u8ScatterUninit_append, u8ScatterUninit_append, u8ScatterUninit_append]
  simp only [List.length_cons, List.length_nil, List.length_append, hLs1, hLp1, hLpA, Nat.reduceAdd]
  have h53 : u8ScatterUninit (ab 0 + 5968#64) [53] = (ptsToUninit (ab 0 + 6021#64) 1 ∗ emp) := by
    dsimp only [u8ScatterUninit]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h53]
  set Frest : SepProp :=
    u32SlotsVal (ab 0) tape bOff 5 (b201Singles.map Prod.fst) ∗
    u32SlotsVal (ab 0) tape bOff 20 (packPairSrcOffs b201Pairs) ∗
    u32SlotsVal (ab 0) tape bOff 30 [192, 188] ∗
    u32SlotsVal (ab 0) tape bOff 32 (packPairSrcOffs b202PairsA) ∗
    u32SlotsVal (ab 0) tape bOff 52 [104] ∗
    u8ScatterUninit (ab 0 + 5968#64) (b201Singles.map Prod.snd) ∗
    u8ScatterUninit (ab 0 + 5968#64) (packPairDstOffs b201Pairs) ∗
    u8ScatterUninit (ab 0 + 5968#64) (rangeNats 30 23) ∗
    u8ScatterUninit (ab 0 + 5968#64) (rangeNats 54 7) ∗ F
  refine Entails.trans (by dsimp only [Frest]; sep_perm :
    _ ⊢ u32SlotsVal (ab 0) tape bOff 0 [392, 384, 376, 368, 360] ∗
        u8ScatterUninit (ab 0 + 5968#64) [0, 1, 2, 3, 4] ∗
        ptsToUninit (ab 0 + 6021#64) 1 ∗
        u8ScatterUninit (ab 0 + 5968#64) [61, 62, 63] ∗ Frest) ?_
  rw [MainRun1a.runWpBlock_step b201_blk]
  rw [List.append_assoc, List.append_assoc]
  refine run_b201_head_ok tape bOff x19 x20 x21 x26 x27 x23 x29 x28
    (packSingleOps 40 b201Singles ++ (packPairOps 130 b201Pairs ++ b201TailOps)) _ Frest
    fun envHead hH40 hH24 hHregs => ?_
  refine Entails.trans (by dsimp only [Frest]; sep_perm :
    _ ⊢ u32SlotsVal (ab 0) tape bOff 5 (b201Singles.map Prod.fst) ∗
        u8ScatterUninit (ab 0 + 5968#64) (b201Singles.map Prod.snd) ∗
        (u32SlotsVal (ab 0) tape bOff 0 [392, 384, 376, 368, 360] ∗
         u8ScatterVal (ab 0 + 5968#64) tape bOff 0 [0, 1, 2, 3, 4] ∗
         ptsToU8 (ab 0 + 6021#64) .full (coinsTb tape bOff 53) ∗
         u8ScatterVal (ab 0 + 5968#64) tape bOff 61 [61, 62, 63] ∗
         u32SlotsVal (ab 0) tape bOff 20 (packPairSrcOffs b201Pairs) ∗
         u32SlotsVal (ab 0) tape bOff 30 [192, 188] ∗
         u32SlotsVal (ab 0) tape bOff 32 (packPairSrcOffs b202PairsA) ∗
         u32SlotsVal (ab 0) tape bOff 52 [104] ∗
         u8ScatterUninit (ab 0 + 5968#64) (packPairDstOffs b201Pairs) ∗
         u8ScatterUninit (ab 0 + 5968#64) (rangeNats 30 23) ∗
         u8ScatterUninit (ab 0 + 5968#64) (rangeNats 54 7) ∗ F)) ?_
  refine run_wp_packSingleOps (ab 0 + 5968#64) tape bOff b201Singles 40 5
    (packPairOps 130 b201Pairs ++ b201TailOps) envHead _ _ hH40 fun ext1 hext1 => ?_
  have hBase130 : envGet (ext1 ++ envHead) 130 = Val.int .w64 (ab 0 + 5968#64) := by
    have h90 : (130 : Nat) = ext1.length + 40 := by simp [hext1, b201Singles]
    rw [h90, envGet_append_right]; exact hH40
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsVal (ab 0) tape bOff 20 (packPairSrcOffs b201Pairs) ∗
        u8ScatterUninit (ab 0 + 5968#64) (packPairDstOffs b201Pairs) ∗ _) ?_
  refine run_wp_packPairOps (ab 0 + 5968#64) tape bOff b201Pairs 130 20
    b201TailOps (ext1 ++ envHead) _ _ hBase130 fun ext2 hext2 => ?_
  dsimp only [b201TailOps, u32SlotsVal, runWpOps]
  v5_ipm_do (prog_pure; prog_load; prog_pure; prog_pure; prog_load; prog_pure; prog_pure)
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
  have hE12 : (ext2 ++ ext1).length = 155 := by simp [hext1, hext2, b201Singles, b201Pairs]
  rw [← List.append_assoc]
  dsimp only [envGetList, List.map]
  simp only [envGet_cons_succ]
  have hget : ∀ (n : Nat), envGet ((ext2 ++ ext1) ++ envHead) (155 + n) = envGet envHead n :=
    fun n => by rw [← hE12, envGet_append_right]
  dsimp only [envGetList, List.map] at hHregs
  have hH56 : envGet envHead 56 = Val.int .w64 x19 := by injection hHregs
  have hH55 : envGet envHead 55 = Val.int .w64 x20 := by injection hHregs with _ h; injection h
  have hH54 : envGet envHead 54 = Val.int .w64 x21 := by injection hHregs with _ h; injection h with _ h; injection h
  have hH52 : envGet envHead 52 = Val.int .w64 x26 := by injection hHregs with _ h; injection h with _ h; injection h with _ h; injection h
  have hH51 : envGet envHead 51 = Val.int .w64 x27 := by injection hHregs with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h
  have hH50 : envGet envHead 50 = Val.int .w64 x23 := by injection hHregs with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h
  have hH48 : envGet envHead 48 = Val.int .w64 x29 := by injection hHregs with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h
  have hH47 : envGet envHead 47 = Val.int .w64 x28 := by injection hHregs with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h
  have h179 : envGet ((ext2 ++ ext1) ++ envHead) 179 = Val.int .w64 (ab 0 + 5968#64) := by rw [hget 24, hH24]
  have h195 : envGet ((ext2 ++ ext1) ++ envHead) 195 = Val.int .w64 (ab 0 + 5968#64) := by rw [hget 40, hH40]
  have h211 : envGet ((ext2 ++ ext1) ++ envHead) 211 = Val.int .w64 x19 := by rw [hget 56, hH56]
  have h210 : envGet ((ext2 ++ ext1) ++ envHead) 210 = Val.int .w64 x20 := by rw [hget 55, hH55]
  have h209 : envGet ((ext2 ++ ext1) ++ envHead) 209 = Val.int .w64 x21 := by rw [hget 54, hH54]
  have h207 : envGet ((ext2 ++ ext1) ++ envHead) 207 = Val.int .w64 x26 := by rw [hget 52, hH52]
  have h206 : envGet ((ext2 ++ ext1) ++ envHead) 206 = Val.int .w64 x27 := by rw [hget 51, hH51]
  have h205 : envGet ((ext2 ++ ext1) ++ envHead) 205 = Val.int .w64 x23 := by rw [hget 50, hH50]
  have h203 : envGet ((ext2 ++ ext1) ++ envHead) 203 = Val.int .w64 x29 := by rw [hget 48, hH48]
  have h202 : envGet ((ext2 ++ ext1) ++ envHead) 202 = Val.int .w64 x28 := by rw [hget 47, hH47]
  rw [h179, h195, h211, h210, h209, h207, h206, h205, h203, h202]
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  dsimp only [List.map] at hCont
  rw [show (30 + 1 : Nat) = 31 from rfl]
  refine Entails.trans ?_ hCont
  have h30 : rangeNats 0 30 = [0, 1, 2, 3, 4] ++ b201Singles.map Prod.snd ++ packPairDstOffs b201Pairs := by decide
  have h61 : rangeNats 61 3 = [61, 62, 63] := by decide
  rw [hoff_split, h30, h61,
    u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append,
    u8ScatterVal_append, u8ScatterVal_append]
  simp only [List.length_cons, List.length_nil, List.length_append, hLs1, hLs2, hLp1, hLpA, Nat.reduceAdd]
  have h5eq : u32SlotsVal (ab 0) tape bOff 0 [392, 384, 376, 368, 360] =
      (ptsToU32 (ab 0 + 392#64) .full (coinsDw tape bOff 0) ∗
       ptsToU32 (ab 0 + 384#64) .full (coinsDw tape bOff 1) ∗
       ptsToU32 (ab 0 + 376#64) .full (coinsDw tape bOff 2) ∗
       ptsToU32 (ab 0 + 368#64) .full (coinsDw tape bOff 3) ∗
       ptsToU32 (ab 0 + 360#64) .full (coinsDw tape bOff 4) ∗ emp) := rfl
  have h2eq : u32SlotsVal (ab 0) tape bOff 30 [192, 188] =
      (ptsToU32 (ab 0 + 192#64) .full (coinsDw tape bOff 30) ∗
       ptsToU32 (ab 0 + 188#64) .full (coinsDw tape bOff 31) ∗ emp) := rfl
  have h1eq : u32SlotsVal (ab 0) tape bOff 52 [104] =
      (ptsToU32 (ab 0 + 104#64) .full (coinsDw tape bOff 52) ∗ emp) := rfl
  rw [h5eq, h2eq, h1eq]
  sep_perm

private theorem run_b202_head8_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (tape : List (BitVec 8)) (bOff : Nat)
    (x19 x20 x21 x26 x27 x23 x29 x28 : BitVec 64)
    (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ env8 : List Val,
      envGet env8 16 = Val.int .w64 (ab 0 + 5968#64) →
      envGet env8 17 = Val.int .w64 (ab 0 + 5968#64) →
      envGetList env8 [15, 14, 13, 12, 11, 10, 9, 6] =
        [x19, x20, x21, x26, x27, x23, x29, x28].map (Val.int .w64) →
      (ptsToU8 (ab 0 + 5998#64) .full (coinsTb tape bOff 30) ∗
        ptsToU8 (ab 0 + 5999#64) .full (coinsTb tape bOff 31) ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest env8 k) :
    (u8ScatterUninit (ab 0 + 5968#64) [30, 31] ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (b202HeadOps ++ rest)
        ([ab 0 + 5968#64, ab 0 + 5968#64, x19, x20, x21, x26, x27, x23, x29,
          (coinsDw tape bOff 31).zeroExtend 64, (coinsDw tape bOff 30).zeroExtend 64, x28].map
          (Val.int .w64)).reverse k := by
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append,
    b202HeadOps, u8ScatterUninit, runWpOps]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  v5_ipm_do (prog_steps 8)
  simp only [trunc8_zext64_of_dw]
  have hEnc8 : ∀ (p : BitVec 64) (b : BitVec 8),
      ptsTo p .full (Val.encodeLE .w8 (Val.int .w8 b)) = ptsToU8 p .full b := fun _ _ => rfl
  simp only [hEnc8]
  refine Entails.trans (by sep_perm) (hCont _ rfl rfl rfl)

/-- Helper: executes the single skip-53 pair `packPairOps 146 [(100, 52, 54)]` over opaque `rest`/`k`. -/
private theorem run_b202_mid15_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (tape : List (BitVec 8)) (bOff : Nat)
    (rest : List Op) (env : List Val) (k : List Val → SepProp) (F : SepProp)
    (hBase : envGet env 146 = Val.int .w64 (ab 0 + 5968#64))
    (hCont : ∀ extM : List Val, extM.length = 13 →
      (ptsToU32 (ab 0 + 104#64) .full (coinsDw tape bOff 52) ∗
        ptsToU32 (ab 0 + 100#64) .full (coinsDw tape bOff 54) ∗
        ptsToU8 (ab 0 + 6020#64) .full (coinsTb tape bOff 52) ∗
        ptsToU8 (ab 0 + 6022#64) .full (coinsTb tape bOff 54) ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest (extM ++ env) k) :
    (ptsToU32 (ab 0 + 104#64) .full (coinsDw tape bOff 52) ∗
      ptsToU32 (ab 0 + 100#64) .full (coinsDw tape bOff 54) ∗
      ptsToUninit (ab 0 + 6020#64) 1 ∗ ptsToUninit (ab 0 + 6022#64) 1 ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (packPairOps 146 b202MidPair ++ rest) env k := by
  dsimp only [b202MidPair, packPairOps, List.cons_append, List.nil_append]
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
  rw [show BitVec.ofInt 64 (Int.ofNat 100) = 100#64 from rfl]
  dsimp only [runWpOps]; v5_ipm_do (prog_load; prog_pure; prog_pure; prog_load; prog_pure; prog_pure; prog_pure)
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map]
  simp only [envGet_cons_succ, envGet_cons_zero, hBase, ProofLib.V4.evalCorePureOp,
    ProofLib.V4.argAt, ProofLib.V4.W.bits, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt, ↓reduceDIte]
  rw [show ab 0 + 5968#64 + 52#64 = ab 0 + 6020#64 by bv_omega]
  dsimp only [runWpOps]; v5_ipm_do (prog_pure; prog_store; prog_pure)
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map]
  simp only [envGet_cons_succ, envGet_cons_zero, hBase, ProofLib.V4.evalCorePureOp,
    ProofLib.V4.argAt, ProofLib.V4.W.bits, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt, ↓reduceDIte]
  rw [show ab 0 + 5968#64 + 54#64 = ab 0 + 6022#64 by bv_omega]
  dsimp only [runWpOps]; v5_ipm_do (prog_pure; prog_store)
  rw [trunc8_zext64_of_dw, trunc8_zext64_of_dw]
  let step13 : List Val :=
    [Val.int .w8 (coinsTb tape bOff 54), Val.int .w64 (ab 0 + 6022#64), Val.int .w64 54#64,
     Val.int .w8 (coinsTb tape bOff 52), Val.int .w64 (ab 0 + 6020#64), Val.int .w64 52#64,
     Val.int .w64 ((coinsDw tape bOff 52).zeroExtend 64),
     Val.int .w64 ((coinsDw tape bOff 54).zeroExtend 64),
     Val.int .w32 (coinsDw tape bOff 52), Val.int .w64 (ab 0 + 104#64), Val.int .w64 4#64,
     Val.int .w32 (coinsDw tape bOff 54), Val.int .w64 (ab 0 + 100#64)]
  change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab rest (step13 ++ env) k
  have hEnc8 : ∀ (p : BitVec 64) (b : BitVec 8),
      ptsTo p .full (Val.encodeLE .w8 (Val.int .w8 b)) = ptsToU8 p .full b := fun _ _ => rfl
  simp only [hEnc8]
  refine Entails.trans (by sep_perm) (hCont step13 rfl)

private theorem b202_rejoin_spills (base : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) :
    (u32SlotsVal base tape bOff 0 [392, 384, 376, 368, 360] ∗
      u32SlotsVal base tape bOff 5 (b201Singles.map Prod.fst) ∗
      u32SlotsVal base tape bOff 20 (packPairSrcOffs b201Pairs) ∗
      u32SlotsVal base tape bOff 30 [192, 188] ∗
      u32SlotsVal base tape bOff 32 (packPairSrcOffs b202PairsA) ∗
      ptsToU32 (base + 104#64) .full (coinsDw tape bOff 52) ∗
      ptsToU32 (base + 100#64) .full (coinsDw tape bOff 54) ∗
      u32SlotsVal base tape bOff 55 (packPairSrcOffs b202PairsB)) =
    (u32SlotsVal base tape bOff 0 loopKyberSeedOffsA ∗
      u32SlotsVal base tape bOff 54 loopKyberSeedOffsB) := by
  have hA : loopKyberSeedOffsA =
      [392, 384, 376, 368, 360] ++ b201Singles.map Prod.fst ++
      packPairSrcOffs b201Pairs ++ [192, 188] ++ packPairSrcOffs b202PairsA ++ [104] := by decide
  have hB : loopKyberSeedOffsB = 100 :: packPairSrcOffs b202PairsB := rfl
  have hLs1 : (b201Singles.map Prod.fst).length = 15 := rfl
  have hLp1 : (packPairSrcOffs b201Pairs).length = 10 := rfl
  have hLpA : (packPairSrcOffs b202PairsA).length = 20 := rfl
  rw [hA, hB, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append,
    u32SlotsVal_append, u32SlotsVal_append]
  simp only [List.length_cons, List.length_nil, List.length_append, hLs1, hLp1, hLpA, Nat.reduceAdd]
  have h104 : u32SlotsVal base tape bOff 52 [104] = (ptsToU32 (base + 104#64) .full (coinsDw tape bOff 52) ∗ emp) := rfl
  have h100 : u32SlotsVal base tape bOff 54 (100 :: packPairSrcOffs b202PairsB) =
      (ptsToU32 (base + 100#64) .full (coinsDw tape bOff 54) ∗
        u32SlotsVal base tape bOff 55 (packPairSrcOffs b202PairsB)) := rfl
  rw [h104, h100]
  simp only [sepConj_assoc, AtomSep.sepConj_emp]

private theorem b202_rejoin_seed (base : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) :
    (u8ScatterVal (base + 5968#64) tape bOff 0 (rangeNats 0 30) ∗
      ptsToU8 (base + 5998#64) .full (coinsTb tape bOff 30) ∗
      ptsToU8 (base + 5999#64) .full (coinsTb tape bOff 31) ∗
      u8ScatterVal (base + 5968#64) tape bOff 32 (packPairDstOffs b202PairsA) ∗
      ptsToU8 (base + 6020#64) .full (coinsTb tape bOff 52) ∗
      ptsToU8 (base + 6021#64) .full (coinsTb tape bOff 53) ∗
      ptsToU8 (base + 6022#64) .full (coinsTb tape bOff 54) ∗
      u8ScatterVal (base + 5968#64) tape bOff 55 (packPairDstOffs b202PairsB) ∗
      u8ScatterVal (base + 5968#64) tape bOff 61 (rangeNats 61 3)) =
    ptsTo (base + 5968#64) .full (stride4Bytes64 tape bOff).toList := by
  have h64 : rangeNats 0 64 =
      rangeNats 0 30 ++ [30, 31] ++ packPairDstOffs b202PairsA ++ [52, 53, 54] ++
        packPairDstOffs b202PairsB ++ rangeNats 61 3 := rfl
  have hLr30 : (rangeNats 0 30).length = 30 := rfl
  have hLpA : (packPairDstOffs b202PairsA).length = 20 := rfl
  have hLpB : (packPairDstOffs b202PairsB).length = 6 := rfl
  have hval := u8ScatterVal_rangeNats (base + 5968#64) tape bOff 0 64 (by decide)
  rw [BitVec.add_zero] at hval
  have hpts : ptsTo (base + 5968#64) .full (stride4Bytes64 tape bOff).toList =
      u8ScatterVal (base + 5968#64) tape bOff 0 (rangeNats 0 64) := by
    rw [stride4Bytes64_toList_eq_range, hval]; simp only [Nat.zero_add]
  rw [hpts, h64, u8ScatterVal_append, u8ScatterVal_append, u8ScatterVal_append,
    u8ScatterVal_append, u8ScatterVal_append]
  simp only [List.length_cons, List.length_nil, List.length_append, hLr30, hLpA, hLpB, Nat.reduceAdd]
  have h3031 : u8ScatterVal (base + 5968#64) tape bOff 30 [30, 31] =
      (ptsToU8 (base + 5998#64) .full (coinsTb tape bOff 30) ∗
       ptsToU8 (base + 5999#64) .full (coinsTb tape bOff 31) ∗ emp) := by
    dsimp only [u8ScatterVal]; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
  have h5234 : u8ScatterVal (base + 5968#64) tape bOff 52 [52, 53, 54] =
      (ptsToU8 (base + 6020#64) .full (coinsTb tape bOff 52) ∗
       ptsToU8 (base + 6021#64) .full (coinsTb tape bOff 53) ∗
       ptsToU8 (base + 6022#64) .full (coinsTb tape bOff 54) ∗ emp) := by
    dsimp only [u8ScatterVal]; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
  rw [h3031, h5234]
  simp only [sepConj_assoc, AtomSep.sepConj_emp]

/-- Helper: executes `B202[0..219]` (storing bytes 30..60, stepping `alloca 1232`, reclaiming all
    60 spill slots back into `ptsToUninit (ab 0 + 0x40#64) 0x150`, and handing `env202` to `b202TailOps`). -/
private theorem run_b202_head_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (tape : List (BitVec 8)) (bOff : Nat)
    (x19 x20 x21 x26 x27 x23 x29 x28 : BitVec 64) (F : SepProp)
    (hCont : ∀ env202 : List Val,
      envGet env202 0 = Val.int .w64 (ab 0 + 1232#64) →
      envGet env202 200 = Val.int .w64 (ab 0 + 5968#64) →
      envGetList env202 [198, 197, 196, 195, 194, 193, 192, 189] =
        [x19, x20, x21, x26, x27, x23, x29, x28].map (Val.int .w64) →
      (ptsToUninit (ab 0 + 0x40#64) 0x150 ∗
        ptsTo (ab 0 + 5968#64) .full (stride4Bytes64 tape bOff).toList ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab b202TailOps env202
          (fun env' => wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
            (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 202
            (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost)
            retPost tailPost
            (Term.condBr 0 325 [] 203 [2, 221, 220, 219, 218, 217, 216, 215, 212]) env')) :
    (u32SlotsVal (ab 0) tape bOff 0 loopKyberSeedOffsA ∗
      u32SlotsVal (ab 0) tape bOff 54 loopKyberSeedOffsB ∗
      u8ScatterVal (ab 0 + 5968#64) tape bOff 0 (rangeNats 0 30) ∗
      u8ScatterUninit (ab 0 + 5968#64) (rangeNats 30 23) ∗
      ptsToU8 (ab 0 + 6021#64) .full (coinsTb tape bOff 53) ∗
      u8ScatterUninit (ab 0 + 5968#64) (rangeNats 54 7) ∗
      u8ScatterVal (ab 0 + 5968#64) tape bOff 61 (rangeNats 61 3) ∗
      loopKyberGaps (ab 0) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 202
        ([ab 0 + 5968#64, ab 0 + 5968#64, x19, x20, x21, x26, x27, x23, x29,
          (coinsDw tape bOff 31).zeroExtend 64, (coinsDw tape bOff 30).zeroExtend 64, x28].map
          (Val.int .w64)) := by
  have hA : loopKyberSeedOffsA =
      [392, 384, 376, 368, 360] ++ b201Singles.map Prod.fst ++
      packPairSrcOffs b201Pairs ++ [192, 188] ++ packPairSrcOffs b202PairsA ++ [104] := by decide
  have hB : loopKyberSeedOffsB = 100 :: packPairSrcOffs b202PairsB := rfl
  have hD1 : rangeNats 30 23 = [30, 31] ++ packPairDstOffs b202PairsA ++ [52] := by decide
  have hD2 : rangeNats 54 7 = [54] ++ packPairDstOffs b202PairsB := by decide
  have hLs1 : (b201Singles.map Prod.fst).length = 15 := rfl
  have hLp1 : (packPairSrcOffs b201Pairs).length = 10 := rfl
  have hLpA : (packPairSrcOffs b202PairsA).length = 20 := rfl
  rw [hA, hB, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append,
    u32SlotsVal_append, u32SlotsVal_append]
  rw [hD1, hD2, u8ScatterUninit_append, u8ScatterUninit_append, u8ScatterUninit_append]
  simp only [List.length_cons, List.length_nil, List.length_append, hLs1, hLp1, hLpA, Nat.reduceAdd]
  have h104 : u32SlotsVal (ab 0) tape bOff 52 [104] = (ptsToU32 (ab 0 + 104#64) .full (coinsDw tape bOff 52) ∗ emp) := rfl
  have h100 : u32SlotsVal (ab 0) tape bOff 54 (100 :: packPairSrcOffs b202PairsB) =
      (ptsToU32 (ab 0 + 100#64) .full (coinsDw tape bOff 54) ∗
        u32SlotsVal (ab 0) tape bOff 55 (packPairSrcOffs b202PairsB)) := rfl
  have h52u : u8ScatterUninit (ab 0 + 5968#64) [52] = (ptsToUninit (ab 0 + 6020#64) 1 ∗ emp) := by
    dsimp only [u8ScatterUninit]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h54u : u8ScatterUninit (ab 0 + 5968#64) [54] = (ptsToUninit (ab 0 + 6022#64) 1 ∗ emp) := by
    dsimp only [u8ScatterUninit]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h104, h100, h52u, h54u]
  rw [MainRun1a.runWpBlock_step b202_blk]
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  refine Entails.trans (by sep_perm : _ ⊢ u8ScatterUninit (ab 0 + 5968#64) [30, 31] ∗ _) ?_
  refine run_b202_head8_ok tape bOff x19 x20 x21 x26 x27 x23 x29 x28 _ _ _
    fun env8 h8_16 h8_17 h8_regs => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsVal (ab 0) tape bOff 32 (packPairSrcOffs b202PairsA) ∗
        u8ScatterUninit (ab 0 + 5968#64) (packPairDstOffs b202PairsA) ∗ _) ?_
  refine run_wp_packPairOps (ab 0 + 5968#64) tape bOff b202PairsA 16 32 _ env8 _ _ h8_16
    fun extA hextA => ?_
  have hBase146 : envGet (extA ++ env8) 146 = Val.int .w64 (ab 0 + 5968#64) := by
    have h130 : (146 : Nat) = extA.length + 16 := by simp [hextA, b202PairsA]
    rw [h130, envGet_append_right]; exact h8_16
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU32 (ab 0 + 104#64) .full (coinsDw tape bOff 52) ∗
        ptsToU32 (ab 0 + 100#64) .full (coinsDw tape bOff 54) ∗
        ptsToUninit (ab 0 + 6020#64) 1 ∗ ptsToUninit (ab 0 + 6022#64) 1 ∗ _) ?_
  refine run_b202_mid15_ok tape bOff _ (extA ++ env8) _ _ hBase146 fun extM hextM => ?_
  have hBase159 : envGet (extM ++ (extA ++ env8)) 159 = Val.int .w64 (ab 0 + 5968#64) := by
    have h13 : (159 : Nat) = extM.length + 146 := by omega
    rw [h13, envGet_append_right]; exact hBase146
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsVal (ab 0) tape bOff 55 (packPairSrcOffs b202PairsB) ∗
        u8ScatterUninit (ab 0 + 5968#64) (packPairDstOffs b202PairsB) ∗ _) ?_
  refine run_wp_packPairOps (ab 0 + 5968#64) tape bOff b202PairsB 159 55
    ([Op.pure (.allocaAddr 0 1232) []] ++ b202TailOps) (extM ++ (extA ++ env8)) _ _ hBase159
    fun extB hextB => ?_
  dsimp only [List.cons_append, List.nil_append]
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
  rw [show BitVec.ofInt 64 1232 = 1232#64 from rfl]
  refine Entails.trans (by sep_perm :
    _ ⊢ (u32SlotsVal (ab 0) tape bOff 0 [392, 384, 376, 368, 360] ∗
          u32SlotsVal (ab 0) tape bOff 5 (b201Singles.map Prod.fst) ∗
          u32SlotsVal (ab 0) tape bOff 20 (packPairSrcOffs b201Pairs) ∗
          u32SlotsVal (ab 0) tape bOff 30 [192, 188] ∗
          u32SlotsVal (ab 0) tape bOff 32 (packPairSrcOffs b202PairsA) ∗
          ptsToU32 (ab 0 + 104#64) .full (coinsDw tape bOff 52) ∗
          ptsToU32 (ab 0 + 100#64) .full (coinsDw tape bOff 54) ∗
          u32SlotsVal (ab 0) tape bOff 55 (packPairSrcOffs b202PairsB)) ∗
        (u8ScatterVal (ab 0 + 5968#64) tape bOff 0 (rangeNats 0 30) ∗
          ptsToU8 (ab 0 + 5998#64) .full (coinsTb tape bOff 30) ∗
          ptsToU8 (ab 0 + 5999#64) .full (coinsTb tape bOff 31) ∗
          u8ScatterVal (ab 0 + 5968#64) tape bOff 32 (packPairDstOffs b202PairsA) ∗
          ptsToU8 (ab 0 + 6020#64) .full (coinsTb tape bOff 52) ∗
          ptsToU8 (ab 0 + 6021#64) .full (coinsTb tape bOff 53) ∗
          ptsToU8 (ab 0 + 6022#64) .full (coinsTb tape bOff 54) ∗
          u8ScatterVal (ab 0 + 5968#64) tape bOff 55 (packPairDstOffs b202PairsB) ∗
          u8ScatterVal (ab 0 + 5968#64) tape bOff 61 (rangeNats 61 3)) ∗ _) ?_
  rw [b202_rejoin_spills (ab 0) tape bOff, b202_rejoin_seed (ab 0) tape bOff]
  refine Entails.trans (by sep_perm :
    _ ⊢ (u32SlotsVal (ab 0) tape bOff 0 loopKyberSeedOffsA ∗
          u32SlotsVal (ab 0) tape bOff 54 loopKyberSeedOffsB) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (sepConj_mono_left _ (bupd_forget_u32SlotsVal (ab 0) tape bOff 0 loopKyberSeedOffsA))
      (sepConj_mono_right _ (bupd_forget_u32SlotsVal (ab 0) tape bOff 54 loopKyberSeedOffsB)))) ?_
  refine @bupd_elim_2 _ _ _ _ (run_wpOps_elimBupd_call (sym := 55) (by decide)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (u32SlotsUninit (ab 0) loopKyberSeedOffsA ∗ u32SlotsUninit (ab 0) loopKyberSeedOffsB ∗
          loopKyberGaps (ab 0)) ∗ _) ?_
  rw [← loopKyberSeed_uninit_eq (ab 0)]
  have hLenB : extB.length = 39 := by simp [hextB, b202PairsB]
  have hLenA : extA.length = 130 := by simp [hextA, b202PairsA]
  have h202_get : ∀ n : Nat, envGet (extB ++ (extM ++ (extA ++ env8))) (182 + n) = envGet env8 n := fun n => by
    rw [show (182 + n : Nat) = extB.length + (extM.length + (extA.length + n)) by omega,
      envGet_append_right, envGet_append_right, envGet_append_right]
  refine Entails.trans (by sep_perm)
    (hCont _ rfl
      (by rw [envGet_cons_succ, h202_get 17]; exact h8_17)
      (by dsimp only [envGetList, List.map]; simp only [envGet_cons_succ]
          rw [h202_get 15, h202_get 14, h202_get 13, h202_get 12, h202_get 11, h202_get 10, h202_get 9, h202_get 6]
          exact h8_regs))

/-- Seed draw + stride-4 scatter (`B197` → `B202[0..219]`), handing `env202` directly to `b202TailOps`. -/
private theorem run_loop_kyber_seed_b197_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hStack : 112 ≤ maxCallee)
    (nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8))
    (k bOff : Nat) (w21Init : BitVec 32)
    (storesPtr w21 x26 x27 x23Val fp x28Val w22 : BitVec 64) (F : SepProp)
    (hk : k < 100) (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hw21 : w21.truncate 32 = w21Init)
    (hw22 : w22.truncate 32 = BitVec.ofNat 32 (k + 1))
    (hCont : ∀ env202 : List Val,
      envGet env202 0 = Val.int .w64 (ab 0 + 1232#64) →
      envGet env202 200 = Val.int .w64 (ab 0 + 5968#64) →
      envGetList env202 [198, 197, 196, 195, 194, 193, 192, 189] =
        [storesPtr, (BitVec.ofNat 32 (k + 2)).zeroExtend 64, w22,
          x26, x27, x23Val, fp, x28Val].map (Val.int .w64) →
      (ptsToU32 (ab 0 + 0x3c#64) .full w21Init ∗
        ptsToUninit (ab 0 + 0x40#64) 0x150 ∗
        ptsTo (ab 0 + 5968#64) .full (stride4Bytes64 tape bOff).toList ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length))
          (tape.drop (bOff + 256)) ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab b202TailOps env202
          (fun env' => wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
            (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 202
            (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost)
            retPost tailPost
            (Term.condBr 0 325 [] 203 [2, 221, 220, 219, 218, 217, 216, 215, 212]) env')) :
    (ptsToUninit (ab 0 + 0x3c#64) 4 ∗
      ptsToUninit (ab 0 + 0x40#64) 0x150 ∗
      ptsToUninit (ab 0 + 5968#64) 64 ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min bOff tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min bOff tape.length)) (tape.drop bOff) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 197
        ([storesPtr, w21, x26, x27, x23Val, fp, x28Val, w22].map (Val.int .w64)) := by
  -- Step `B197`
  rw [MainRun1a.runWpBlock_step b197_blk]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b197Ops]
  refine run_wp_undef_step fun _ _ => ?_
  dsimp only [runWpOps]
  v5_ipm_do (prog_steps 12)
  change (ptsToU32 (ab 0 + 60#64) .full (w21.truncate 32) ∗ _) ⊢ _
  rw [hw21, hw22]
  have hOvfF : decide (2 ^ ProofLib.V4.W.w32.bits ≤ (BitVec.ofNat 32 (k + 1)).toNat + (1#32).toNat) = false :=
    decide_eq_false (by simp [ProofLib.V4.W.bits]; omega)
  have hAddK : BitVec.ofNat 32 (k + 1) + 1#32 = BitVec.ofNat 32 (k + 2) := by bv_omega
  rw [hAddK]
  dsimp only [ProofLib.V4.evalOvfPred]
  simp only [hOvfF, Bool.false_eq_true, ↓reduceIte]
  -- Split spill uninit into `loopKyberSeedOffsA`, `loopKyberSeedOffsB`, `loopKyberGaps`
  rw [loopKyberSeed_uninit_eq (ab 0)]
  dsimp only [loopKyberSeedOffsA, loopKyberSeedOffsB]
  rw [u32SlotsUninit_append, u32SlotsUninit_append]
  -- Enter `B198` (4 pure ops + draw 0 at 392 + 20 draws via `run_wp_drawU32Ops`)
  rw [MainRun1a.runWpBlock_step b198_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, u32SlotsUninit]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 4)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * 0) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * 0) tape.length)) (tape.drop (bOff + 4 * 0)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape bOff 0 _ (by omega) ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_pure; prog_pure; prog_store)
  change (ptsToU32 (ab 0 + 392#64) .full (coinsDw tape bOff 0) ∗ _) ⊢ _
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsUninit (ab 0) b198Offs ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * 1) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * 1) tape.length)) (tape.drop (bOff + 4 * 1)) ∗ _) ?_
  refine run_wp_drawU32Ops hpl hctx hStack nextPtr fp dqTape tape bOff b198Offs 9 1 [] _ _ _
    (by simp [b198Offs]; omega) rfl fun ext198 hext198 => ?_
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map]
  have h198_get : ∀ (e : List Val) (n : Nat), envGet (ext198 ++ e) (100 + n) = envGet e n :=
    fun e n => by rw [show (100 : Nat) = ext198.length by simp [hext198, b198Offs], envGet_append_right]
  rw [h198_get _ 14, h198_get _ 13, h198_get _ 3, h198_get _ 12, h198_get _ 11, h198_get _ 10, h198_get _ 9, h198_get _ 8]
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- Enter `B199` (21 draws via `run_wp_drawU32Ops` + 2 pure ops)
  rw [MainRun1a.runWpBlock_step b199_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append]
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsUninit (ab 0) b199Offs ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * 21) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * 21) tape.length)) (tape.drop (bOff + 4 * 21)) ∗ _) ?_
  refine run_wp_drawU32Ops hpl hctx hStack nextPtr fp dqTape tape bOff b199Offs 1 21 _ _ _ _
    (by simp [b199Offs, descSlots4]; omega) rfl fun ext199 hext199 => ?_
  refine run_wp_pure_step ?_
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
  rw [envGet_cons_succ, show (106 : Nat) = ext199.length + 1 by simp [hext199, b199Offs, descSlots4],
    envGet_append_right]
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map]
  have h199_get : ∀ (e : List Val) (n : Nat), envGet (ext199 ++ e) (105 + n) = envGet e n :=
    fun e n => by rw [show (105 : Nat) = ext199.length by simp [hext199, b199Offs, descSlots4], envGet_append_right]
  simp only [envGet_cons_succ]
  rw [h199_get _ 7, h199_get _ 6, h199_get _ 5, h199_get _ 4, h199_get _ 3, h199_get _ 2, h199_get _ 1, h199_get _ 0]
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- Enter `B200` (draw 42 at 144 + 10 draws + reg draw 53 + 7 draws + 3 reg draws 61..63)
  rw [MainRun1a.runWpBlock_step b200_blk]
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, u32SlotsUninit]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * 42) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * 42) tape.length)) (tape.drop (bOff + 4 * 42)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape bOff 42 _ (by omega) ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_pure; prog_pure; prog_store)
  change (ptsToU32 (ab 0 + 144#64) .full (coinsDw tape bOff 42) ∗ _) ⊢ _
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsUninit (ab 0) b200OffsA ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * 43) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * 43) tape.length)) (tape.drop (bOff + 4 * 43)) ∗ _) ?_
  refine run_wp_drawU32Ops hpl hctx hStack nextPtr fp dqTape tape bOff b200OffsA 4 43 _ _ _ _
    (by simp [b200OffsA, descSlots4]; omega) rfl fun ext200A hext200A => ?_
  have h200A_get : ∀ (e : List Val) (n : Nat), envGet (ext200A ++ e) (50 + n) = envGet e n :=
    fun e n => by rw [show (50 : Nat) = ext200A.length by simp [hext200A, b200OffsA, descSlots4], envGet_append_right]
  refine run_wp_pure_step ?_
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
  rw [envGet_cons_succ, h200A_get _ 4]
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * 53) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * 53) tape.length)) (tape.drop (bOff + 4 * 53)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape bOff 53 _ (by omega) ?_
  refine run_wp_pure_step (run_wp_pure_step (run_wp_pure_step (run_wp_pure_step ?_)))
  simp only [envGetList, List.map, ProofLib.V4.evalCorePureOp, envGet_cons_succ, envGet_cons_zero,
    ProofLib.V4.argAt, ProofLib.V4.W.bits, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt, ↓reduceDIte,
    BitVec.zero_or]
  rw [show ((coinsDw tape bOff 53).zeroExtend 64).truncate 32 = coinsDw tape bOff 53 by bv_omega]
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsUninit (ab 0) b200OffsB ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * 54) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * 54) tape.length)) (tape.drop (bOff + 4 * 54)) ∗ _) ?_
  refine run_wp_drawU32Ops hpl hctx hStack nextPtr fp dqTape tape bOff b200OffsB 61 54 _ _ _ _
    (by simp [b200OffsB]; omega) (by simp only [envGet_cons_succ]; rw [h200A_get _ 4]; rfl) fun ext200B hext200B => ?_
  have h200B_get : ∀ (e : List Val) (n : Nat), envGet (ext200B ++ e) (35 + n) = envGet e n :=
    fun e n => by rw [show (35 : Nat) = ext200B.length by simp [hext200B, b200OffsB], envGet_append_right]
  -- 3 register draws (`61, 62, 63`)
  refine run_wp_pure_step ?_
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
  rw [envGet_cons_succ, h200B_get _ 61]; simp only [envGet_cons_succ]; rw [h200A_get _ 4]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * 61) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * 61) tape.length)) (tape.drop (bOff + 4 * 61)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape bOff 61 _ (by omega) ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * 62) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * 62) tape.length)) (tape.drop (bOff + 4 * 62)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape bOff 62 _ (by omega) ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * 63) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * 63) tape.length)) (tape.drop (bOff + 4 * 63)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape bOff 63 _ (by omega) ?_
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map]
  simp only [envGet_cons_succ]
  rw [h200B_get _ 67, h200B_get _ 66, h200B_get _ 65, h200B_get _ 64, h200B_get _ 63,
    h200B_get _ 62, h200B_get _ 61, h200B_get _ 60, h200B_get _ 0]
  simp only [envGet_cons_succ]
  rw [h200A_get _ 10, h200A_get _ 9, h200A_get _ 8, h200A_get _ 7, h200A_get _ 6,
    h200A_get _ 5, h200A_get _ 4, h200A_get _ 3]
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- Run `B201` → `B202[0..219]`
  have hu8_64 : ptsToUninit (ab 0 + 5968#64) 64 = u8ScatterUninit (ab 0 + 5968#64) (rangeNats 0 64) := by
    rw [u8ScatterUninit_rangeNats (ab 0 + 5968#64) 0 64 (by decide), BitVec.add_zero]
  have hL198 : b198Offs.length = 20 := rfl
  have hL199 : b199Offs.length = 21 := rfl
  refine Entails.trans ?_
    (run_b201_ok tape bOff storesPtr ((BitVec.ofNat 32 (k + 2)).zeroExtend 64)
      w22 x26 x27 x23Val fp x28Val
      (u32SlotsVal (ab 0) tape bOff 54 loopKyberSeedOffsB ∗ loopKyberGaps (ab 0) ∗
        ptsToU32 (ab 0 + 0x3c#64) .full w21Init ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length))
          (tape.drop (bOff + 256)) ∗ F)
      (Entails.trans (by sep_perm)
        (run_b202_head_ok tape bOff storesPtr ((BitVec.ofNat 32 (k + 2)).zeroExtend 64)
          w22 x26 x27 x23Val fp x28Val
          (ptsToU32 (ab 0 + 0x3c#64) .full w21Init ∗
            ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
            CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length))
              (tape.drop (bOff + 256)) ∗ F)
          fun env202 h0 h200 hRegs =>
            Entails.trans (by sep_perm) (hCont env202 h0 h200 hRegs))))
  rw [hu8_64]
  dsimp only [loopKyberSeedOffsA, loopKyberSeedOffsB]
  rw [u32SlotsVal_append, u32SlotsVal_append]
  simp only [List.length_cons, List.length_append, hL198, hL199, Nat.reduceAdd]
  have h392 : u32SlotsVal (ab 0) tape bOff 0 (392 :: b198Offs) =
      (ptsToU32 (ab 0 + 392#64) .full (coinsDw tape bOff 0) ∗ u32SlotsVal (ab 0) tape bOff 1 b198Offs) := rfl
  have h144 : u32SlotsVal (ab 0) tape bOff 42 (144 :: b200OffsA) =
      (ptsToU32 (ab 0 + 144#64) .full (coinsDw tape bOff 42) ∗ u32SlotsVal (ab 0) tape bOff 43 b200OffsA) := rfl
  rw [h392, h144, show bOff + 4 * (63 + 1) = bOff + 256 by omega]
  sep_perm

/-! ## 4. Kyber-1024 Keygen, Boxing, & `kem::Key<Public>::serialize` (`B202[219..]` → `B204[0..25]`) -/

private theorem run_loop_kyber_box_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hAb : RunAbOk maxCallee ab) (hStack : 65536 ≤ maxCallee)
    (seed : List.Vector (BitVec 8) 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots : Nat)
    (hphys : poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 ≤ remPhys)
    (hslots : poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 ≤ remSlots)
    (x19 x20 x21 x26 x27 x23 x29 x28 : BitVec 64)
    (env202 : List Val) (F : SepProp)
    (hEnv0 : envGet env202 0 = Val.int .w64 (ab 0 + 1232#64))
    (hEnv200 : envGet env202 200 = Val.int .w64 (ab 0 + 5968#64))
    (hEnvRegs : envGetList env202 [198, 197, 196, 195, 194, 193, 192, 189] =
      [x19, x20, x21, x26, x27, x23, x29, x28].map (Val.int .w64))
    (hCont : ∀ (serPtr serLen : BitVec 64) (env204 : List Val),
      envGet env204 0 = Val.int .w64 serLen →
      envGet env204 1 = Val.int .w64 serPtr →
      envGetList env204 [30, 29, 28, 27, 26, 25, 24, 23] =
        [x19, x20, x21, x26, x27, x23, x29, x28].map (Val.int .w64) →
      (KemKeyPairOwn (MallocngBlock γ) (ab 0 + 0x3b8#64) .full
          (kyber1024KeyPair seed.toList).1 (kyber1024KeyPair seed.toList).2 ∗
        BoxSliceRegsOwn (MallocngBlock γ) serPtr serLen (0x08#8 :: (kyber1024KeyPair seed.toList).1) ∗
        ptsToUninit (ab 0 + 0x4d0#64) 4736 ∗
        ptsToUninit (ab 0 + 0x1750#64) 3168 ∗
        ptsToUninit (ab 0 + 0x23b0#64) 1568 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569)
          (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569) ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab b204TailOps env204
          (fun env' => wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
            (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 204
            (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost)
            retPost tailPost
            (Term.condBr 0 311 [20, 49, 48, 47, 45, 18] 205
              [52, 51, 50, 20, 49, 48, 47, 46, 45, 18]) env')) :
    (ptsToUninit (ab 0 + 0x3b8#64) 32 ∗
      ptsToUninit (ab 0 + 0x4d0#64) 4736 ∗
      ptsTo (ab 0 + 5968#64) .full seed.toList ∗
      ptsToUninit (ab 0 + 0x1790#64) 3104 ∗
      ptsToUninit (ab 0 + 0x23b0#64) 1568 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab b202TailOps env202
        (fun env' => wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
          (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 202
          (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost)
          retPost tailPost
          (Term.condBr 0 325 [] 203 [2, 221, 220, 219, 218, 217, 216, 215, 212]) env') := by
  have hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hkp_lens := kyber1024KeyPair_lengths seed.toList
  set ek := (kyber1024KeyPair seed.toList).1
  set dk := (kyber1024KeyPair seed.toList).2
  have hek_len : ek.length = 1568 := hkp_lens.1
  have hdk_len : dk.length = 3168 := hkp_lens.2
  have h4d0_bnd : (ab 0 + 1232#64).toNat + 4736 ≤ 2 ^ 64 := by bv_omega
  have h1130_bnd : (ab 0 + 4400#64).toNat + 1568 ≤ 2 ^ 64 := by bv_omega
  have h1750_bnd : (ab 0 + 5968#64).toNat + 3168 ≤ 2 ^ 64 := by bv_omega
  have h23b0_bnd : (ab 0 + 9136#64).toNat + 1568 ≤ 2 ^ 64 := by bv_omega
  have hhrm := cliAllLoadedCtx_to_mainCore hctx
  -- 1. `Op.call 55 9 [200, 0]`: `mlkem1024::kyber::generate_key_pair`
  dsimp only [b202TailOps]
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (env := env202) (argVars := [200, 0])
    (sym := 55) (ccId := 9) (nA := 1)
    (sretPtr := ab 0 + 1232#64) (xs := [ab 0 + 5968#64])
    (abi := kyberGenerateKeyPairUncondSpec (ab 0 + 1232#64) (ab 0 + 5968#64) .full seed)
    (by dsimp only [kyberGenerateKeyPairUncondSpec]; omega)
    (deps.crypto.kyber_generate_keypair_uncond_ok (ab 0 + 1232#64) (ab 0 + 5968#64) .full seed hntt)
    (runSymAddr_55 pl) (by decide)
    (by dsimp only [envGetList, List.map, List.cons_append, List.nil_append]; rw [hEnv200, hEnv0]) rfl
    (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [kyberGenerateKeyPairUncondSpec, runRegsOfSret, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 4736 ∗ ptsTo (ab 0 + 5968#64) .full seed.toList) ∗ _)
    (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, h4d0_bnd, by bv_omega⟩ Entails.rfl) |>
      fun h => Entails.trans h (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Split `dk ++ ek` at `ab 0 + 1232`, forget 64-byte seed and merge `[5968..9136)`
  rw [ptsTo_append (addr := ab 0 + 1232#64) (dq := .full) (bs1 := dk) (bs2 := ek) (by omega), hdk_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 5968#64) .full seed.toList ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_ptsTo_len (ab 0 + 5968#64) seed.toList 64 (by simp))) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  have hMerge5968 : (ptsToUninit (ab 0 + 5968#64) 64 ∗ ptsToUninit (ab 0 + 6032#64) 3104) =
      ptsToUninit (ab 0 + 5968#64) 3168 := by
    have h := ptsToUninit_add (addr := ab 0 + 5968#64) (m := 64) (n := 3104) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 5968#64) 64 ∗ ptsToUninit (ab 0 + 6032#64) 3104) ∗ _) ?_
  rw [hMerge5968]
  -- 2. Copy `dk` from `ab 0 + 1232` to `ab 0 + 5968` (`call 43 memcpy`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [ab 0 + 5968#64, ab 0 + 1232#64, 3168#64])
    (abi := memcpyUninitSpec .full dk)
    (by dsimp only [memcpyUninitSpec]; omega)
    (mainCore_memcpy_uninit_ok .full dk hpl.hrm hhrm)
    (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 5968#64) 3168 ∗ ptsTo (ab 0 + 1232#64) .full dk) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hdk_len], by simpa using h1750_bnd, by bv_omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc1 => AtomSep.sepImp_intro ?_)))
  -- Forget `dk` at `ab 0 + 1232`
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 1232#64) .full dk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_ptsTo_len (ab 0 + 1232#64) dk 3168 hdk_len)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  -- 3. Copy `ek` from `ab 0 + 4400` to `ab 0 + 9136` (`call 43 memcpy`)
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 8)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [ab 0 + 9136#64, ab 0 + 4400#64, 1568#64])
    (abi := memcpyUninitSpec .full ek)
    (by dsimp only [memcpyUninitSpec]; omega)
    (mainCore_memcpy_uninit_ok .full ek hpl.hrm hhrm)
    (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 9136#64) 1568 ∗ ptsTo (ab 0 + 4400#64) .full ek) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hek_len], by simpa using h23b0_bnd, by simpa using h1130_bnd⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc2 => AtomSep.sepImp_intro ?_)))
  -- Forget `ek` at `ab 0 + 4400` and merge `[1232..5968)` = 4736
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 4400#64) .full ek ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_ptsTo_len (ab 0 + 4400#64) ek 1568 hek_len)) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 3) (by decide)) ?_
  have hMerge4d0 : (ptsToUninit (ab 0 + 1232#64) 3168 ∗ ptsToUninit (ab 0 + 4400#64) 1568) =
      ptsToUninit (ab 0 + 1232#64) 4736 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 3168) (n := 1568) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 3168 ∗ ptsToUninit (ab 0 + 4400#64) 1568) ∗ _) ?_
  rw [hMerge4d0]
  -- 4. `no_alloc_shim` (`call 3`) + `__rust_alloc(1568, 1)` (`call 4`)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 3) (ccId := 3) (nA := 0) (xs := [])
    (abi := rustNoAllocShimSpec)
    (by dsimp only [rustNoAllocShimSpec]; omega)
    (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
    (runSymAddr_3 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustNoAllocShimSpec]
  refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 4)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 4) (ccId := 4) (nA := 2) (xs := [1568#64, 1#64])
    (abi := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots)
    (by dsimp only [rdlAllocDeserReqSpec]; omega)
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots)
    (runSymAddr_4 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocDeserReqSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun ekPtr => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜ekPtr ≠ 0#64 ∧ ekPtr.toNat % 16 = 0 ∧ ekPtr.toNat + 1568 ≤ USER_VA_LIMIT ∧ ekPtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
          ptsToUninit ekPtr 1568) ∗ _) ?_
  refine pure_l fun ⟨hek_ne, _, _, hek_bnd⟩ => ?_
  -- Branch `ekPtr == 0` -> false -> `B203`
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 2)
  simp only [beq_eq_false_iff_ne.mpr hek_ne, Bool.false_eq_true, ↓reduceIte]
  dsimp only [envGetList, List.map] at hEnvRegs
  simp only [List.cons.injEq, and_true] at hEnvRegs
  obtain ⟨hE198, hE197, hE196, hE195, hE194, hE193, hE192, hE189⟩ := hEnvRegs
  dsimp only [envGet] at hE198 hE197 hE196 hE195 hE194 hE193 hE192 hE189
  rw [hE198, hE197, hE196, hE195, hE194, hE193, hE192, hE189]
  -- 5. Enter `B203`: copy `ek` to `ekPtr` (`call 43`), `no_alloc_shim` (`call 3`), `__rust_alloc(3168, 1)` (`call 4`)
  rw [MainRun1a.runWpBlock_step b203_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b203Ops, runWpOps]
  v5_ipm_do (prog_steps 7)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [ekPtr, ab 0 + 9136#64, 1568#64])
    (abi := memcpyUninitSpec .full ek)
    (by dsimp only [memcpyUninitSpec]; omega)
    (mainCore_memcpy_uninit_ok .full ek hpl.hrm hhrm)
    (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ekPtr 1568 ∗ ptsTo (ab 0 + 9136#64) .full ek) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hek_len], by simpa using hek_bnd, by simpa using h23b0_bnd⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc3 => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 9136#64) .full ek ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_ptsTo_len (ab 0 + 9136#64) ek 1568 hek_len)) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 3) (by decide)) ?_
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 3) (ccId := 3) (nA := 0) (xs := [])
    (abi := rustNoAllocShimSpec)
    (by dsimp only [rustNoAllocShimSpec]; omega)
    (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
    (runSymAddr_3 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustNoAllocShimSpec]
  refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 4)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 4) (ccId := 4) (nA := 2) (xs := [3168#64, 1#64])
    (abi := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 3168
      (remPhys - poolAllocPhys 1568) (remSlots - poolAllocSlots6400 1568))
    (by dsimp only [rdlAllocDeserReqSpec]; omega)
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 3168
      (remPhys - poolAllocPhys 1568) (remSlots - poolAllocSlots6400 1568))
    (runSymAddr_4 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocDeserReqSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 1568) (remSlots - poolAllocSlots6400 1568) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun dkPtr => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜dkPtr ≠ 0#64 ∧ dkPtr.toNat % 16 = 0 ∧ dkPtr.toNat + 3168 ≤ USER_VA_LIMIT ∧ dkPtr.toNat + 3168 ≤ 2 ^ 64⌝ ∗
          ptsToUninit dkPtr 3168) ∗ _) ?_
  refine pure_l fun ⟨hdk_ne, _, _, hdk_bnd⟩ => ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 2)
  simp only [beq_eq_false_iff_ne.mpr hdk_ne, Bool.false_eq_true, ↓reduceIte]
  -- 6. Enter `B204[0..25]`: copy `dk` to `dkPtr`, write `KemKeyPairOwn` at `952..984`, call `kem::Public::serialize`
  rw [MainRun1a.runWpBlock_step b204_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b204HeadOps, runWpOps]
  v5_ipm_do (prog_steps 7)
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 43) (ccId := 8) (nA := 3)
    (xs := [dkPtr, ab 0 + 5968#64, 3168#64])
    (abi := memcpyUninitSpec .full dk)
    (by dsimp only [memcpyUninitSpec]; omega)
    (mainCore_memcpy_uninit_ok .full dk hpl.hrm hhrm)
    (runSymAddr_43 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [memcpyUninitSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit dkPtr 3168 ∗ ptsTo (ab 0 + 5968#64) .full dk) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hdk_len], by simpa using hdk_bnd, by simpa using h1750_bnd⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rMc4 => AtomSep.sepImp_intro ?_)))
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 5968#64) .full dk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_ptsTo_len (ab 0 + 5968#64) dk 3168 hdk_len)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  have hSplit3b8 : ptsToUninit (ab 0 + 952#64) 32 =
      (ptsToUninit (ab 0 + 952#64) 8 ∗ ptsToUninit (ab 0 + 960#64) 8 ∗
        ptsToUninit (ab 0 + 968#64) 8 ∗ ptsToUninit (ab 0 + 976#64) 8) := by
    have h := ptsToUninit_eq_segments [8, 8, 8, 8] (ab 0 + 952#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, AtomSep.sepConj_emp] using h
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 952#64) 32 ∗ _) ?_
  rw [hSplit3b8]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 16)
  refine Entails.trans ?_ (run_wp_abi_2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 64) (ccId := 18) (nA := 2)
    (xs := [ekPtr, 1568#64])
    (abi := kemPublicKeySerializeDeserSpec γ pl ekPtr .full ek gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168)
      (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168))
    (by dsimp only [kemPublicKeySerializeDeserSpec]; omega)
    (deps.pool.kem_pub_serialize_ok ekPtr .full ek gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168)
      (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168))
    (runSymAddr_64 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [kemPublicKeySerializeDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hser_phys : poolAllocPhys (1 + ek.length) ≤ remPhys - poolAllocPhys 1568 - poolAllocPhys 3168 := by
    rw [hek_len, show 1 + 1568 = 1569 from rfl]; omega
  have hser_slots : poolAllocSlots6400 (1 + ek.length) ≤ remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 := by
    rw [hek_len, show 1 + 1568 = 1569 from rfl]; omega
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo ekPtr .full ek ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168)
          (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168)) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by rw [hek_len], by rw [hek_len]; exact hek_bnd, by rw [hek_len]; omega, hser_phys, hser_slots⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun serPtr => AtomSep.sepForall_intro fun serLen =>
        AtomSep.sepImp_intro ?_)))
  rw [show 1 + ek.length = 1569 by omega]
  -- Pack `KemKeyPairOwn` at `ab 0 + 952` and hand off to `hCont`
  have hbox_ek := pack_rustBoxSlice_full (γ := γ) (ab 0 + 952#64) ekPtr ek
    (by omega) (by omega) (by bv_omega) hek_ne (by omega)
  have hbox_dk := pack_rustBoxSlice_full (γ := γ) (ab 0 + 968#64) dkPtr dk
    (by omega) (by omega) (by bv_omega) hdk_ne (by omega)
  have hkem : (ptsToU64 (ab 0 + 952#64) .full ekPtr ∗ ptsToU64 (ab 0 + 960#64) .full 1568#64 ∗
      ptsTo ekPtr .full ek ∗ MallocngBlock γ ekPtr 1568 ∗
      ptsToU64 (ab 0 + 968#64) .full dkPtr ∗ ptsToU64 (ab 0 + 976#64) .full 3168#64 ∗
      ptsTo dkPtr .full dk ∗ MallocngBlock γ dkPtr 3168) ⊢
      KemKeyPairOwn (MallocngBlock γ) (ab 0 + 0x3b8#64) .full ek dk := by
    unfold KemKeyPairOwn
    refine pure_sepConj_intro_left ⟨by bv_omega, hek_len, hdk_len⟩ ?_
    rw [show (ab 0 + 0x3b8#64) + 16#64 = ab 0 + 968#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    rw [hek_len] at hbox_ek; rw [hdk_len] at hbox_dk
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_ek hbox_dk
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hbox_ek) (sepConj_mono_right _ hbox_dk))
  have hEnc64 : ∀ (p v : BitVec 64),
      ptsTo p .full (Val.encodeLE .w64 (Val.int .w64 v)) = ptsToU64 p .full v := fun _ _ => rfl
  simp only [hEnc64]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 952#64) .full ekPtr ∗ ptsToU64 (ab 0 + 960#64) .full 1568#64 ∗
          ptsTo ekPtr .full ek ∗ MallocngBlock γ ekPtr 1568 ∗
          ptsToU64 (ab 0 + 968#64) .full dkPtr ∗ ptsToU64 (ab 0 + 976#64) .full 3168#64 ∗
          ptsTo dkPtr .full dk ∗ MallocngBlock γ dkPtr 3168) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hkem) ?_
  refine Entails.trans (by sep_perm) (hCont serPtr serLen _ rfl rfl rfl)

/-! ## 5. XEdDSA Sign, Record Construction, Store/Public Writes, 4 Drops, & Loop Tail (`B204[25..]` → `B212`) -/

private theorem run_loop_kyber_drops_b209_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hStack : 1712 ≤ maxCallee)
    (storesPtr w22 x26 x27 fp x23Val x28Val sigPtr : BitVec 64)
    (kotRec : SignedPreKeyRecordStructure) (ek dk opkPub opkPriv sig : List (BitVec 8))
    (opkId : BitVec 32) (w21Init : BitVec 32)
    (k n gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut : Nat)
    (hk_lt : k < n) (hn_le : n ≤ 100) (hsig_len : sig.length = 64)
    (hw21_def : w21Init = BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1))
    (hw22 : w22.truncate 32 = BitVec.ofNat 32 (k + 1))
    (hsig_ne : sigPtr ≠ 0#64) (_hsig_bnd : sigPtr.toNat + 64 ≤ 2 ^ 64)
    (F : SepProp)
    (hContNext : k + 1 < n →
      (ptsToU64 (ab 0 + 0x30#64) .full storesPtr ∗
        ptsToUninit (ab 0 + 0x3c#64) 4 ∗
        ptsToUninit (ab 0 + 0x40#64) 0x150 ∗
        ptsToU32 (ab 0 + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        ptsToUninit (ab 0 + 0x380#64) 56 ∗
        ptsToUninit (ab 0 + 0x3b8#64) 32 ∗
        ptsToUninit (ab 0 + 0x4d0#64) 4736 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 195
          ([(BitVec.ofNat 32 n).zeroExtend 64, storesPtr, x26, x27, x23Val, fp, x28Val,
            (BitVec.ofNat 32 (k + 2)).zeroExtend 64].map (Val.int .w64)))
    (hContExit : ¬ (k + 1 < n) →
      (ptsToU64 (ab 0 + 0x30#64) .full storesPtr ∗
        ptsToUninit (ab 0 + 0x3c#64) 4 ∗
        ptsToUninit (ab 0 + 0x40#64) 0x150 ∗
        ptsToU32 (ab 0 + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        ptsToUninit (ab 0 + 0x380#64) 56 ∗
        ptsToUninit (ab 0 + 0x3b8#64) 32 ∗
        ptsToUninit (ab 0 + 0x4d0#64) 4736 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 213
          ([storesPtr, x23Val, x28Val].map (Val.int .w64))) :
    (ptsToU64 (ab 0 + 0x30#64) .full storesPtr ∗
      ptsToU32 (ab 0 + 0x3c#64) .full w21Init ∗
      ptsToUninit (ab 0 + 0x40#64) 0x148 ∗
      ptsToU64 (ab 0 + 0x188#64) .full sigPtr ∗
      ptsToU32 (ab 0 + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
      PreKeyRecordOwn (MallocngBlock γ) (ab 0 + 0x380#64) .full opkPub opkPriv opkId ∗
      KemKeyPairOwn (MallocngBlock γ) (ab 0 + 0x3b8#64) .full ek dk ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 0x4d0#64) .full kotRec ∗
      ptsToUninit (ab 0 + 1320#64) 4648 ∗
      ptsTo sigPtr .full sig ∗ MallocngBlock γ sigPtr 64 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 209
        ([w22, x26, x27, x23Val, 64#64, fp, x28Val].map (Val.int .w64)) := by
  have hsd_ctx := cliAllLoadedCtx_to_storesDrop hctx
  -- 1. `B209`: drop `KyberPreKeyRecord` at `ab 0 + 1232` (`call 67`), check `64 == 0` -> false -> `B210`
  rw [MainRun1a.runWpBlock_step b209_blk]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append, b209Ops, runWpOps]
  v5_ipm_do prog_pure
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 67) (ccId := 7) (nA := 1)
    (xs := [ab 0 + 1232#64])
    (abi := dropGlueKyberPreKeyRecordSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      (ab 0 + 1232#64) kotRec remPhysOut remSlotsOut 1680)
    (by dsimp only [dropGlueKyberPreKeyRecordSpec]; omega)
    (cli_drop_glue_kyber_pre_key_record_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      1680 (ab 0 + 1232#64) kotRec remPhysOut remSlotsOut hpl.storesDrop hsd_ctx
      (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut))
    (runSymAddr_67 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dropGlueKyberPreKeyRecordSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 1232#64) .full kotRec ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  have hMerge4d0 : (ptsToUninit (ab 0 + 1232#64) 88 ∗ ptsToUninit (ab 0 + 1320#64) 4648) =
      ptsToUninit (ab 0 + 1232#64) 4736 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 88) (n := 4648) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 88 ∗ ptsToUninit (ab 0 + 1320#64) 4648) ∗ _) ?_
  rw [hMerge4d0]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 2)
  -- 2. `B210`: dealloc `sigPtr` (64 bytes, `call 6`), forget `ab 0 + 392`, merge `[0x40..0x190)`
  rw [MainRun1a.runWpBlock_step b210_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b210Ops, runWpOps]
  v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo sigPtr .full sig ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_ptsTo_len sigPtr sig 64 hsig_len)) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 6) (by decide)) ?_
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
    (xs := [sigPtr, 64#64, 1#64])
    (abi := rustDeallocDeserSpec γ pl sigPtr 64 gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut)
    (by dsimp only [rustDeallocDeserSpec]; omega)
    (deps.pool.rust_dealloc_ok sigPtr 64 gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut)
    (runSymAddr_6 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit sigPtr 64 ∗ MallocngBlock γ sigPtr 64 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hsig_ne⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map,
    envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- 3. `B211`: drop `kem::KeyPair` (`call 68`), drop `PreKeyRecord` (`call 69`), compare `k + 1` vs `n`
  rw [MainRun1a.runWpBlock_step b211_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b211Ops]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 392#64) .full sigPtr ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 (ab 0 + 392#64) sigPtr)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  have hMerge40 : (ptsToUninit (ab 0 + 64#64) 328 ∗ ptsToUninit (ab 0 + 392#64) 8) =
      ptsToUninit (ab 0 + 64#64) 336 := by
    have h := ptsToUninit_add (addr := ab 0 + 64#64) (m := 328) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 64#64) 328 ∗ ptsToUninit (ab 0 + 392#64) 8) ∗ _) ?_
  rw [hMerge40]
  dsimp only [runWpOps]; v5_ipm_do prog_pure
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 68) (ccId := 7) (nA := 1)
    (xs := [ab 0 + 952#64])
    (abi := dropGlueKemKeyPairSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      (ab 0 + 952#64) ek dk remPhysOut remSlotsOut 1680)
    (by dsimp only [dropGlueKemKeyPairSpec]; omega)
    (cli_drop_glue_kem_key_pair_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      1680 (ab 0 + 952#64) ek dk remPhysOut remSlotsOut hpl.storesDrop hsd_ctx
      (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut))
    (runSymAddr_68 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dropGlueKemKeyPairSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (KemKeyPairOwn (MallocngBlock γ) (ab 0 + 952#64) .full ek dk ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps]; v5_ipm_do prog_pure
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 69) (ccId := 7) (nA := 1)
    (xs := [ab 0 + 896#64])
    (abi := dropGluePreKeyRecordSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      (ab 0 + 896#64) opkPub opkPriv opkId remPhysOut remSlotsOut 1680)
    (by dsimp only [dropGluePreKeyRecordSpec]; omega)
    (cli_drop_glue_pre_key_record_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      1680 (ab 0 + 896#64) opkPub opkPriv opkId remPhysOut remSlotsOut hpl.storesDrop hsd_ctx
      (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut))
    (runSymAddr_69 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dropGluePreKeyRecordSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (PreKeyRecordOwn (MallocngBlock γ) (ab 0 + 896#64) .full opkPub opkPriv opkId ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 13)
  rw [hw22]
  by_cases hlt : k + 1 < n
  · have hUgeF : decide ((BitVec.ofNat 32 n).toNat ≤ (BitVec.ofNat 32 (k + 1)).toNat) = false :=
      decide_eq_false (by
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show k + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
        omega)
    dsimp only [ProofLib.V4.evalCmpPred, BitVec.ule]
    simp only [hUgeF, Bool.false_eq_true, ↓reduceIte]
    -- Enter `B212`: load `w21Init` from `ab 0 + 60`, check `k + 2 ≤ n` -> true -> `B195`
    rw [MainRun1a.runWpBlock_step b212_blk]
    dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b212Ops, runWpOps]
    v5_ipm_do (prog_steps 18)
    have hw21_eq : w21Init = BitVec.ofNat 32 (k + 2) := by
      simp only [hw21_def, hlt, ↓reduceIte]
    rw [hw21_eq]
    have hCondT : (!((BitVec.ofNat 32 n).ule (BitVec.ofNat 32 (k + 2)) &&
        !(BitVec.ofNat 32 (k + 2) - BitVec.ofNat 32 n == 0#32))) = true := by
      by_cases heq : k + 2 = n
      · subst heq; simp [BitVec.sub_self]
      · have hlt' : (BitVec.ofNat 32 (k + 2)).toNat < (BitVec.ofNat 32 n).toNat := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k + 2 < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]; omega
        have hule : (BitVec.ofNat 32 n).ule (BitVec.ofNat 32 (k + 2)) = false := by
          simp only [BitVec.ule]; exact decide_eq_false (by omega)
        rw [hule]; rfl
    simp only [hCondT, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 (ab 0 + 60#64) .full (BitVec.ofNat 32 (k + 2)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_u32 (ab 0 + 60#64) (BitVec.ofNat 32 (k + 2)))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 195 (by decide) _) ?_
    dsimp only [List.map] at hContNext
    exact Entails.trans (by sep_perm) (hContNext hlt)
  · have hUgeT : decide ((BitVec.ofNat 32 n).toNat ≤ (BitVec.ofNat 32 (k + 1)).toNat) = true :=
      decide_eq_true (by
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show k + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
        omega)
    dsimp only [ProofLib.V4.evalCmpPred, BitVec.ule]
    simp only [hUgeT, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 (ab 0 + 60#64) .full w21Init ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_u32 (ab 0 + 60#64) w21Init)) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 213 (by decide) _) ?_
    dsimp only [List.map] at hContExit
    exact Entails.trans (by sep_perm) (hContExit hlt)

private theorem run_loop_kyber_sign_save_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hAb : RunAbOk maxCallee ab) (hStack : 65536 ≤ maxCallee)
    (storesPtr w22 x26 x27 nextPtr fp x23Val x28Val serPtr serLen : BitVec 64) (dqTape : Dfrac)
    (idKp : CryptoGames.LibsignalSession.KeyPair)
    (ek dk opkPub opkPriv : List (BitVec 8)) (opkId : BitVec 32)
    (tape : List (BitVec 8)) (stMid : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState)
    (k n gid0 ma0 m0 paFloor saFloor remPhys remSlots remPhysOut remSlotsOut : Nat)
    (hk_lt : k < n) (hn_le : n ≤ 100) (hek_len : ek.length = 1568) (hdk_len : dk.length = 3168)
    (hw22 : w22.truncate 32 = BitVec.ofNat 32 (k + 1))
    (hch_kot : stMid.kyberOneTime.length ≤ 99) (hch_pub : stMid.pubDir.length ≤ 203)
    (hphys_rem : remPhysOut + (470000 - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569) ≤ remPhys)
    (hslots_rem : remSlotsOut + (355000 - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569) ≤ remSlots)
    (env204 : List Val) (F : SepProp)
    (hEnv0 : envGet env204 0 = Val.int .w64 serLen)
    (hEnv1 : envGet env204 1 = Val.int .w64 serPtr)
    (hEnvRegs : envGetList env204 [30, 29, 28, 27, 26, 25, 24, 23] =
      [storesPtr, (BitVec.ofNat 32 (k + 2)).zeroExtend 64, w22,
        x26, x27, x23Val, fp, x28Val].map (Val.int .w64))
    (hContNext : k + 1 < n →
      let off := keygenCoinsOff k; let kotId := BitVec.ofNat 32 (k + 2); let pubSer := 0x08#8 :: ek
      let sig := (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList
      let kotRec : SignedPreKeyRecordStructure :=
        { id := kotId, publicKey := pubSer, privateKey := 0x08#8 :: dk, signature := sig, timestamp := 0#64 }
      let stNext : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
        { stMid with
          kyberOneTime := dirUpsert stMid.kyberOneTime (decimalBytes kotId.toNat)
            (SignedPreKeyRecordStructure.encode kotRec)
          pubDir := dirUpsert stMid.pubDir (pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat))
            (le32 kotId ++ pubSer ++ sig) }
      (ptsToU64 (ab 0 + 0x30#64) .full storesPtr ∗
        ptsToUninit (ab 0 + 0x3c#64) 4 ∗
        ptsToUninit (ab 0 + 0x40#64) 0x150 ∗
        ptsToU32 (ab 0 + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (ab 0 + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (ab 0 + 0x380#64) 56 ∗
        ptsToUninit (ab 0 + 0x3b8#64) 32 ∗
        ptsToUninit (ab 0 + 0x4d0#64) 4736 ∗
        ptsToUninit (ab 0 + 0x23b0#64) 1568 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stNext ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff (k + 1)) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff (k + 1)) tape.length))
          (tape.drop (keygenCoinsOff (k + 1))) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 195
          ([(BitVec.ofNat 32 n).zeroExtend 64, storesPtr, x26, x27, x23Val, fp, x28Val,
            (BitVec.ofNat 32 (k + 2)).zeroExtend 64].map (Val.int .w64)))
    (hContExit : ¬ (k + 1 < n) →
      let off := keygenCoinsOff k; let kotId := BitVec.ofNat 32 (k + 2); let pubSer := 0x08#8 :: ek
      let sig := (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList
      let kotRec : SignedPreKeyRecordStructure :=
        { id := kotId, publicKey := pubSer, privateKey := 0x08#8 :: dk, signature := sig, timestamp := 0#64 }
      let stNext : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
        { stMid with
          kyberOneTime := dirUpsert stMid.kyberOneTime (decimalBytes kotId.toNat)
            (SignedPreKeyRecordStructure.encode kotRec)
          pubDir := dirUpsert stMid.pubDir (pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat))
            (le32 kotId ++ pubSer ++ sig) }
      (ptsToU64 (ab 0 + 0x30#64) .full storesPtr ∗
        ptsToUninit (ab 0 + 0x3c#64) 4 ∗
        ptsToUninit (ab 0 + 0x40#64) 0x150 ∗
        ptsToU32 (ab 0 + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (ab 0 + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (ab 0 + 0x380#64) 56 ∗
        ptsToUninit (ab 0 + 0x3b8#64) 32 ∗
        ptsToUninit (ab 0 + 0x4d0#64) 4736 ∗
        ptsToUninit (ab 0 + 0x23b0#64) 1568 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stNext ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff (k + 1)) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff (k + 1)) tape.length))
          (tape.drop (keygenCoinsOff (k + 1))) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 213
          ([storesPtr, x23Val, x28Val].map (Val.int .w64))) :
    let off := keygenCoinsOff k
    let w21Init := BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1)
    (ctx ∗
      ptsToU64 (ab 0 + 0x30#64) .full storesPtr ∗
      ptsToU32 (ab 0 + 0x3c#64) .full w21Init ∗
      ptsToUninit (ab 0 + 0x40#64) 0x150 ∗
      ptsToU32 (ab 0 + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
      IdentityKeyPairAt (ab 0 + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
      PreKeyRecordOwn (MallocngBlock γ) (ab 0 + 0x380#64) .full opkPub opkPriv opkId ∗
      KemKeyPairOwn (MallocngBlock γ) (ab 0 + 0x3b8#64) .full ek dk ∗
      BoxSliceRegsOwn (MallocngBlock γ) serPtr serLen (0x08#8 :: ek) ∗
      ptsToUninit (ab 0 + 0x4d0#64) 4736 ∗
      ptsToUninit (ab 0 + 0x23b0#64) 1568 ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full stMid ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min (off + 288) tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length))
        (tape.drop (off + 288)) ∗
      Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab b204TailOps env204
        (fun env' => wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
          (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 204
          (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost)
          retPost tailPost
          (Term.condBr 0 311 [20, 49, 48, 47, 45, 18] 205
            [52, 51, 50, 20, 49, 48, 47, 46, 45, 18]) env') := by
  dsimp only
  have hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  set off := keygenCoinsOff k
  set kotId := BitVec.ofNat 32 (k + 2)
  set pubSer : List (BitVec 8) := 0x08#8 :: ek
  set sig := (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList
  set kotRec : SignedPreKeyRecordStructure :=
    { id := kotId, publicKey := pubSer, privateKey := 0x08#8 :: dk, signature := sig, timestamp := 0#64 }
  set w21Init := BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1)
  have hpubSer_len : pubSer.length = 1569 := by simp [pubSer, hek_len]
  have hsig_len : sig.length = 64 := List.Vector.toList_length _
  have hkot_pub_ex : ∃ ekRaw, kotRec.publicKey = 8#8 :: ekRaw ∧ ekRaw.length = 1568 := ⟨ek, rfl, hek_len⟩
  have hkot_enc : (SignedPreKeyRecordStructure.encode kotRec).length = 4812 :=
    kotRec_encode_len (by omega) kotRec rfl hpubSer_len
      (by dsimp only [kotRec]; simp only [List.length_cons, hdk_len]) hsig_len rfl
  have hbud_phys := c14_pool_phys_budget hkot_enc hch_kot hch_pub
  have hbud_slots := c14_pool_slots_budget stMid.kyberOneTime.length stMid.pubDir.length hkot_enc
  have h4d0_bnd : (ab 0 + 1232#64).toNat + 88 ≤ 2 ^ 64 := by bv_omega
  have h23b0_bnd : (ab 0 + 9136#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have h23b0_al : (ab 0 + 9136#64).toNat % 8 = 0 := by have := hAb.2.2.1; bv_omega
  dsimp only [envGetList, List.map] at hEnvRegs
  simp only [List.cons.injEq, and_true] at hEnvRegs
  obtain ⟨hE30, hE29, hE28, hE27, hE26, hE25, hE24, hE23⟩ := hEnvRegs
  -- Open `BoxSliceRegsOwn` and `IdentityKeyPairAt`
  dsimp only [BoxSliceRegsOwn, IdentityKeyPairAt]
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜(ab 0 + 544#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
          Protocol.DefsLayout.IdentityKeyAt (ab 0 + 544#64) .full { publicKey := idKp.publicKey }) ∗ _) ?_
  refine pure_l fun hid_bnd => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜pubSer.length < 2 ^ 63 ∧ serPtr ≠ 0#64 ∧ serPtr.toNat + pubSer.length ≤ 2 ^ 64 ∧
          serLen = BitVec.ofNat 64 pubSer.length⌝ ∗
          Protocol.DefsLayout.IdentityKeyAt (ab 0 + 544#64) .full { publicKey := idKp.publicKey }) ∗ _) ?_
  refine pure_l fun ⟨_, hser_ne, hser_bnd, hserLen⟩ => ?_
  simp only [hpubSer_len, show (1569 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hserLen hser_bnd ⊢
  -- Split uninit regions
  have hSp40 : ptsToUninit (ab 0 + 0x40#64) 0x150 =
      (ptsToUninit (ab 0 + 0x40#64) 0x148 ∗ ptsToUninit (ab 0 + 392#64) 8) := by
    have h := ptsToUninit_add (addr := ab 0 + 0x40#64) (m := 0x148) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hSp4d0 : ptsToUninit (ab 0 + 1232#64) 4736 =
      (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 64 ∗ ptsToUninit (ab 0 + 1320#64) 4648) := by
    have h := ptsToUninit_eq_segments [24, 64, 4648] (ab 0 + 1232#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, AtomSep.sepConj_emp] using h
  have hSp23b0 : ptsToUninit (ab 0 + 9136#64) 1568 =
      (ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1520) := by
    have h := ptsToUninit_add (addr := ab 0 + 9136#64) (m := 48) (n := 1520) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hSp40, hSp4d0, hSp23b0]
  -- 1. Step `b204TailOps[0..14]` up to `call 21` (`xeddsa_sign`)
  dsimp only [b204TailOps]
  repeat (refine run_wp_pure_step ?_)
  simp only [envGetList, List.map, ProofLib.V4.evalCorePureOp, envGet_cons_succ, envGet_cons_zero,
    hEnv0, hEnv1, hE24, hserLen, BitVec.zero_or,
    ProofLib.V4.argAt, ProofLib.V4.W.bits, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt, ↓reduceDIte]
  rw [show BitVec.ofInt 64 544 = 544#64 from rfl, show BitVec.ofInt 64 1232 = 1232#64 from rfl,
    show ab 0 + 544#64 + 32#64 = ab 0 + 576#64 by bv_omega]
  have hxeddsa_atom := deps.crypto.xeddsa_sign_ok (ab 0 + 1232#64) (ab 0 + 576#64) serPtr (fp - 17#64)
    (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length)) .full .full dqTape
    idKp.privateKey pubSer (tape.drop (off + 288)) gid0 ma0 m0 paFloor saFloor remPhys remSlots
  rw [deps.crypto.sym_xeddsa_sign] at hxeddsa_atom
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 21) (ccId := 13) (nA := 5)
    (xs := [ab 0 + 1232#64, ab 0 + 576#64, serPtr, 1569#64, fp - 17#64])
    (abi := xeddsaSignDeserSpec γ pl (ab 0 + 1232#64) (ab 0 + 576#64) serPtr (fp - 17#64)
      (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length)) .full .full dqTape
      idKp.privateKey pubSer (tape.drop (off + 288)) gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by dsimp only [xeddsaSignDeserSpec]; omega)
    hxeddsa_atom (runSymAddr_21 pl) (by decide)
    (by simp only [envGetList, List.map, envGet_cons_succ, envGet_cons_zero]) rfl
    (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [xeddsaSignDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (ab 0 + 576#64) .full idKp.privateKey ∗
          ptsTo serPtr .full pubSer ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length)) (tape.drop (off + 288)) ∗
          Sha512HwStorageInv pl ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, by rw [hpubSer_len], rfl, by bv_omega, by rw [hpubSer_len]; exact hser_bnd,
        by rw [hpubSer_len]; omega, by omega, by omega⟩
      Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun _rXed => AtomSep.sepImp_intro ?_)))
  simp only [tapeSliceVec_drop, Nat.min_comm (tape.drop (off + 288)).length 64]
  have hDropMin : (tape.drop (off + 288)).drop (Nat.min 64 (tape.drop (off + 288)).length) =
      (tape.drop (off + 288)).drop 64 := by
    by_cases h : 64 ≤ (tape.drop (off + 288)).length
    · rw [show Nat.min 64 (tape.drop (off + 288)).length = 64 by simp only [Nat.min_def, h, ↓reduceIte]]
    · rw [show Nat.min 64 (tape.drop (off + 288)).length = (tape.drop (off + 288)).length by
            simp only [Nat.min_def, h, ↓reduceIte],
        List.drop_length, List.drop_eq_nil_of_le (by omega)]
  rw [hDropMin]
  -- Merge coins `off + 288 + 64 = keygenCoinsOff (k + 1)`
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo nextPtr dqTape (tape.take (Nat.min (off + 288) tape.length)) ∗
          ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length)) dqTape
            ((tape.drop (off + 288)).take (Nat.min 64 (tape.drop (off + 288)).length)) ∗
          CoinsState pl dqTape
            ((nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length)) +
              BitVec.ofNat 64 (Nat.min 64 (tape.drop (off + 288)).length))
            ((tape.drop (off + 288)).drop 64)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (bupd_coins_merge pl nextPtr dqTape tape (off + 288) 64 (keygenCoinsOff (k + 1))
      (by dsimp only [off, keygenCoinsOff]; omega) (keygenCoinsOff_succ_le (by omega)))) ?_
  -- Split `ptsToU64 (ab 0 + 1232) .full 0#64` into two u32s and open `RustBoxSliceOwn` for `sigPtr`
  rw [ptsToU64_eq_u32_pair (ab 0 + 1232#64) .full 0#64]
  refine Entails.trans (by sep_perm :
    _ ⊢ RustBoxSliceOwn (MallocngBlock γ) (ab 0 + 1232#64 + 8#64) .full
          (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList ∗ _) ?_
  dsimp only [RustBoxSliceOwn]
  refine sepExists_l fun sigPtr => pure_l fun ⟨_, _, hsig_ne, hsig_bnd⟩ => ?_
  have hsig_len' : (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList.length = 64 := hsig_len
  simp only [hsig_len', show (64 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hsig_bnd ⊢
  -- Step `b204TailOps[15..21]` -> `condBr` false -> `B205`
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 7)
  simp only [hE30, hE29, hE28, hE27, hE26, hE25, hE24, hE23]
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&& 1#64 != 0#64) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- 2. `B205`: load `sigPtr` & `64`, store `sigPtr` at `ab 0 + 392`, check `1569 == 0` -> false -> `B206`
  rw [MainRun1a.runWpBlock_step b205_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b205Ops, runWpOps]
  v5_ipm_do (prog_steps 8)
  change (ptsToU64 (ab 0 + 392#64) .full sigPtr ∗ _) ⊢ _
  -- 3. `B206`: forget `pubSer` at `serPtr`, dealloc `serPtr` (1569 bytes, `call 6`), branch `B207`
  rw [MainRun1a.runWpBlock_step b206_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b206Ops, runWpOps]
  v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo serPtr .full pubSer ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_ptsTo_len serPtr pubSer 1569 hpubSer_len)) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 6) (by decide)) ?_
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (ccId := 5) (nA := 3)
    (xs := [serPtr, 1569#64, 1#64])
    (abi := rustDeallocDeserSpec γ pl serPtr 1569 gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64))
    (by dsimp only [rustDeallocDeserSpec]; omega)
    (deps.pool.rust_dealloc_ok serPtr 1569 gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64))
    (runSymAddr_6 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustDeallocDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit serPtr 1569 ∗ MallocngBlock γ serPtr 1569 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64)) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hser_ne⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map,
    envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- 4. `B207`: forget `[1232..1256)` & merge to `[1232..1320)` = 88, call `KyberPreKeyRecord::new` (`56`),
  --    call `KyberPreKeyFiles::save_one_time` (`65`), check Ok -> `B208`
  rw [MainRun1a.runWpBlock_step b207_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b207Ops]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU32 (ab 0 + 1232#64) .full ((0#64 : BitVec 64).truncate 32) ∗
          ptsToU32 (ab 0 + 1236#64) .full ((0#64 >>> 32).truncate 32) ∗
          ptsToU64 (ab 0 + 1240#64) .full sigPtr ∗
          ptsToU64 (ab 0 + 1248#64) .full 64#64) ∗ _) ?_
  have hFgt24 : (ptsToU32 (ab 0 + 1232#64) .full ((0#64 : BitVec 64).truncate 32) ∗
        ptsToU32 (ab 0 + 1236#64) .full ((0#64 >>> 32).truncate 32) ∗
        ptsToU64 (ab 0 + 1240#64) .full sigPtr ∗
        ptsToU64 (ab 0 + 1248#64) .full 64#64) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 24 := by
    have h1 := bupd_forget_u32 (ab 0 + 1232#64) ((0#64 : BitVec 64).truncate 32)
    have h2 := bupd_forget_u32 (ab 0 + 1236#64) ((0#64 >>> 32).truncate 32)
    have h3 := bupd_forget_u64 (ab 0 + 1240#64) sigPtr
    have h4 := bupd_forget_u64 (ab 0 + 1248#64) 64#64
    have hm12 := MainRun1b.bupd_merge (ptsToUninit (ab 0 + 1232#64) 4) (ptsToUninit (ab 0 + 1236#64) 4)
    have hm34 := MainRun1b.bupd_merge (ptsToUninit (ab 0 + 1240#64) 8) (ptsToUninit (ab 0 + 1248#64) 8)
    have hmAll := MainRun1b.bupd_merge (ptsToUninit (ab 0 + 1232#64) 4 ∗ ptsToUninit (ab 0 + 1236#64) 4)
      (ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8)
    have hseg := ptsToUninit_eq_segments [4, 4, 8, 8] (ab 0 + 1232#64) (by decide)
    simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hseg
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ h1) (sepConj_mono_right _ h2) |> fun x => Entails.trans x hm12))
        (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ h3) (sepConj_mono_right _ h4) |> fun x => Entails.trans x hm34))
          (Entails.trans hmAll (bupd_mono (by rw [hseg]; sep_perm)))))
  refine Entails.trans (sepConj_mono_left _ hFgt24) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  have hMerge88 : (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 64) =
      ptsToUninit (ab 0 + 1232#64) 88 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 64) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 64) ∗ _) ?_
  rw [hMerge88]
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 10)
  have hnew_phys : kyberPreKeyNewPoolPhys ek.length dk.length sig.length ≤ remPhys - poolAllocPhys 64 := by
    rw [hek_len, hdk_len, hsig_len]; omega
  have hnew_slots : kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length ≤ remSlots - poolAllocSlots6400 64 := by
    rw [hek_len, hdk_len, hsig_len]; omega
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 56) (ccId := 15) (nA := 5)
    (xs := [ab 0 + 1232#64, kotId.zeroExtend 64, ab 0 + 952#64, sigPtr, 64#64])
    (abi := cliKyberPreKeyNewDeserSpec γ pl (ab 0 + 1232#64) (ab 0 + 952#64) sigPtr .full .full
      kotId ek dk sig gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64))
    (by dsimp only [cliKyberPreKeyNewDeserSpec]; omega)
    (deps.cli.kyber_pre_key_new_ok (ab 0 + 1232#64) (ab 0 + 952#64) sigPtr .full .full
      kotId ek dk sig gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64))
    (runSymAddr_56 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [cliKyberPreKeyNewDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 88 ∗ KemKeyPairOwn (MallocngBlock γ) (ab 0 + 952#64) .full ek dk ∗
          ptsTo sigPtr .full sig ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64)) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by bv_omega, rfl, rfl, by rw [hsig_len], h4d0_bnd, by rw [hsig_len]; exact hsig_bnd,
        by rw [hsig_len]; omega, hnew_phys, hnew_slots⟩ Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Open `StoresOwn` for `save_one_time` (`call 65`) and `pub_kyber_pre_key` (`call 59`)
  dsimp only [StoresOwn]
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜storesPtr.toNat + 320 ≤ 2 ^ 64⌝ ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full stMid.identityOwn) ∗ _) ?_
  refine pure_l fun hstores_bnd => ?_
  let rp1 := remPhys - poolAllocPhys 64 - kyberPreKeyNewPoolPhys ek.length dk.length sig.length
  let rs1 := remSlots - poolAllocSlots6400 64 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length
  have hsave_phys : kpkSaveOtPoolPhys kotRec stMid.kyberOneTime.length ≤ rp1 := by
    dsimp only [rp1]; rw [hek_len, hdk_len, hsig_len]; omega
  have hsave_slots : kpkSaveOtPoolSlots6400 kotRec stMid.kyberOneTime.length ≤ rs1 := by
    dsimp only [rs1]; rw [hek_len, hdk_len, hsig_len]; omega
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 10)
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 65) (ccId := 1) (nA := 4)
    (xs := [ab 0 + 9136#64, storesPtr + 120#64, kotId.zeroExtend 64, ab 0 + 1232#64])
    (abi := cliKyberPreKeyFilesSaveOneTimeDeserSpec γ pl (ab 0 + 9136#64) (storesPtr + 120#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) (ab 0 + 1232#64)
      23 .full stMid.kyberOneTime kotId kotRec gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (by dsimp only [cliKyberPreKeyFilesSaveOneTimeDeserSpec]; omega)
    (deps.cli.kpk_save_one_time_ok (ab 0 + 9136#64) (storesPtr + 120#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) (ab 0 + 1232#64)
      23 .full stMid.kyberOneTime kotId kotRec gid0 ma0 m0 paFloor saFloor rp1 rs1)
    (runSymAddr_65 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [cliKyberPreKeyFilesSaveOneTimeDeserSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 9136#64) 48 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 120#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full stMid.kyberOneTime ∗
          SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 1232#64) .full kotRec ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, by bv_omega, rfl, h23b0_bnd, by omega, by omega, hsave_phys, hsave_slots⟩
      Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Open `ResultNeg2AnyErrOwn`, step `B207[22..31]` -> `condBr` false -> `B208`, forget `resUnit`
  refine Entails.trans (by sep_perm : _ ⊢ ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) (ab 0 + 9136#64) .full (some ()) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (open_resUnit (ab 0 + 9136#64))) ?_
  refine sepExists_l fun pad1 => pure_l fun ⟨_, hpad1⟩ => ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 10)
  rw [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- 5. `B208`: forget `pad1`, borrow `ro48`, call `PublicFiles::kyber_pre_key` (`59`, sret), check Ok -> `B209`
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 9136#64) .full resultOkNeg2Word ∗ ptsTo (ab 0 + 9144#64) .full pad1) ∗ _) ?_
  have hFgt1 := bupd_forget_resUnit (ab 0 + 9136#64) hpad1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hFgt1
  refine Entails.trans (sepConj_mono_left _ hFgt1) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 208 (by decide) _) ?_
  rw [MainRun1a.runWpBlock_step b208_blk]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, b208Ops]
  -- Materialize `ro48` from persistent `ctx` via `ctx_add_ro48`
  refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (ctx_add_ro48 hctx)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id).toNat +
            oneTimeKyberDirBytes.length ≤ 2 ^ 64⌝ ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded
            oneTimeKyberDirBytes) ∗ _) ?_
  refine pure_l fun hro48_bnd => ?_
  -- Step `b208Ops[0..8]` up to `call 59 17`
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  rw [show (runArch pl ctx maxCallee ab).symAddr (runExtEnv pl ctx maxCallee ab) 66 =
    pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id from runSymAddr_66 pl]
  let rp2 := rp1 - kpkSaveOtPoolPhys kotRec stMid.kyberOneTime.length
  let rs2 := rs1 - kpkSaveOtPoolSlots6400 kotRec stMid.kyberOneTime.length
  have hpub_phys : pubKyberPoolPhys oneTimeKyberDirBytes.length stMid.pubDir.length ≤ rp2 := by
    dsimp only [rp2, rp1]; rw [hek_len, hdk_len, hsig_len]; omega
  have hpub_slots : pubKyberPoolSlots6400 oneTimeKyberDirBytes.length stMid.pubDir.length ≤ rs2 := by
    dsimp only [rs2, rs1]; rw [hek_len, hdk_len, hsig_len]; omega
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 59) (ccId := 17) (nA := 5)
    (sretPtr := resultOkNeg2Word)
    (xs := [ab 0 + 9136#64, storesPtr + 280#64, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id,
      23#64, ab 0 + 1232#64])
    (abi := cliPublicFilesKyberPreKeyDeserSpec γ pl (ab 0 + 9136#64) (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
      (ab 0 + 1232#64) 6 .discarded .full stMid.pubDir oneTimeKyberDirBytes kotRec
      gid0 ma0 m0 paFloor saFloor rp2 rs2)
    (by dsimp only [cliPublicFilesKyberPreKeyDeserSpec]; omega)
    (deps.cli.pub_kyber_pre_key_ok (ab 0 + 9136#64) (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
      (ab 0 + 1232#64) 6 .discarded .full stMid.pubDir oneTimeKyberDirBytes kotRec
      gid0 ma0 m0 paFloor saFloor rp2 rs2)
    (runSymAddr_59 pl) (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [cliPublicFilesKyberPreKeyDeserSpec, runRegsOfSret, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 9136#64) 48 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 280#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full stMid.pubDir ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded oneTimeKyberDirBytes ∗
          SignedPreKeyRecordStructureOwn (MallocngBlock γ) (ab 0 + 1232#64) .full kotRec ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2) ∗ _)
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, by decide, rfl, h23b0_bnd, hro48_bnd, by decide, by omega, hkot_pub_ex,
        by dsimp only [kotRec]; exact hsig_len, hpub_phys, hpub_slots⟩
      Entails.rfl))
      (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  -- Open `ResultNeg2AnyErrOwn` for `pub_kyber_pre_key`, step `B208[10..19]` -> `condBr` false -> `B209`
  refine Entails.trans (by sep_perm : _ ⊢ ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) (ab 0 + 9136#64) .full (some ()) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (open_resUnit (ab 0 + 9136#64))) ?_
  refine sepExists_l fun pad2 => pure_l fun ⟨_, hpad2⟩ => ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 10)
  rw [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Forget `pad2`, merge `[9136..10704)` = 1568, drop persistent `ro48` + `ctx`, shrink `DeserHeap0` to `remPhysOut`/`remSlotsOut`, hand off to `B209`
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 9136#64) .full resultOkNeg2Word ∗ ptsTo (ab 0 + 9144#64) .full pad2) ∗ _) ?_
  have hFgt2 := bupd_forget_resUnit (ab 0 + 9136#64) hpad2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hFgt2
  refine Entails.trans (sepConj_mono_left _ hFgt2) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 209 (by decide) _) ?_
  have hMerge23b0 : (ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1520) =
      ptsToUninit (ab 0 + 9136#64) 1568 := by
    have h := ptsToUninit_add (addr := ab 0 + 9136#64) (m := 48) (n := 1520) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1520) ∗ _) ?_
  rw [hMerge23b0]
  -- Drop persistent `ctx` and `ro48`
  refine Entails.trans (by sep_perm :
    _ ⊢ (ctx ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded oneTimeKyberDirBytes) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  -- Shrink `DeserHeap0` to `remPhysOut` / `remSlotsOut`
  refine Entails.trans (by sep_perm :
    _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (rp2 - pubKyberPoolPhys oneTimeKyberDirBytes.length stMid.pubDir.length)
          (rs2 - pubKyberPoolSlots6400 oneTimeKyberDirBytes.length stMid.pubDir.length) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (deserHeap0_mono γ pl
      (remPhys := rp2 - pubKyberPoolPhys oneTimeKyberDirBytes.length stMid.pubDir.length)
      (remPhys' := remPhysOut)
      (remSlots6400 := rs2 - pubKyberPoolSlots6400 oneTimeKyberDirBytes.length stMid.pubDir.length)
      (remSlots6400' := remSlotsOut)
      (by dsimp only [rp2, rp1]; rw [hek_len, hdk_len, hsig_len]; omega)
      (by dsimp only [rs2, rs1]; rw [hek_len, hdk_len, hsig_len]; omega))) ?_
  -- Repack `IdentityKeyPairAt` and `StoresOwn` into `F209` and invoke `run_loop_kyber_drops_b209_ok`
  set stNext : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
    { stMid with
      kyberOneTime := dirUpsert stMid.kyberOneTime (decimalBytes kotId.toNat)
        (SignedPreKeyRecordStructure.encode kotRec)
      pubDir := dirUpsert stMid.pubDir (pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat))
        (le32 kotId ++ pubSer ++ sig) }
  have hPackId : (LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (ab 0 + 0x220#64) .full ⟨idKp.publicKey⟩ ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (ab 0 + 576#64) .full idKp.privateKey) ⊢
      IdentityKeyPairAt (ab 0 + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey := by
    unfold IdentityKeyPairAt
    refine pure_sepConj_intro_left hid_bnd ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hPackSt : (LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full stMid.identityOwn ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full stMid.identityPeers ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full stMid.signed ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full stNext.kyberOneTime ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full stMid.kyberLastResort ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full stMid.oneTime ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 8 .full stMid.sessions ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full stNext.pubDir) ⊢
      StoresOwn pl (MallocngBlock γ) storesPtr .full stNext := by
    unfold StoresOwn
    exact pure_sepConj_intro_left hstores_bnd (by sep_perm)
  refine Entails.trans (by sep_perm :
    _ ⊢ (LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (ab 0 + 0x220#64) .full ⟨idKp.publicKey⟩ ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (ab 0 + 576#64) .full idKp.privateKey) ∗
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full stMid.identityOwn ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full stMid.identityPeers ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full stMid.signed ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full stNext.kyberOneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full stMid.kyberLastResort ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full stMid.oneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 8 .full stMid.sessions ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full stNext.pubDir) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPackId) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPackSt)) ?_
  have hDrop := run_loop_kyber_drops_b209_ok (onExit := onExit) (pl := pl) (ctx := ctx) (γ := γ)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
    deps hpl hctx (by omega) storesPtr w22 x26 x27 fp x23Val x28Val sigPtr kotRec ek dk opkPub opkPriv sig opkId w21Init
    k n gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut hk_lt hn_le hsig_len rfl hw22 hsig_ne hsig_bnd
    (IdentityKeyPairAt (ab 0 + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
      ptsToUninit (ab 0 + 0x23b0#64) 1568 ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full stNext ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff (k + 1)) tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff (k + 1)) tape.length))
        (tape.drop (keygenCoinsOff (k + 1))) ∗
      Sha512HwStorageInv pl ∗ F)
    (fun hlt => Entails.trans (by sep_perm) (hContNext hlt))
    (fun hge => Entails.trans (by sep_perm) (hContExit hge))
  dsimp only [List.map] at hDrop
  exact Entails.trans (by sep_perm) hDrop

/-! ## 6. Public Entrypoint (`run_keygen_loop_kyber_b197_ok`) -/

/-- Second half of one `Call::Keygen` loop iteration (`B197` → `B212`, `cliRunAtom + 0x1cd8`):
    branches back to `B195` with `k + 1` when `k + 1 < n`, or exits to `B213` when `k + 1 = n`. -/
theorem run_keygen_loop_kyber_b197_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (mid : KeygenMidLoopInv pl γ)
    (w21 x26 x27 w22 : BitVec 64) (F : SepProp)
    (hpl : CliAllPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hAb : RunAbOk maxCallee ab)
    (hSpF : mid.base.spF = ab 0)
    (hStack : 65536 ≤ maxCallee)
    (hw21 : w21.truncate 32 = BitVec.ofNat 32 (if mid.base.k + 1 < mid.base.n then mid.base.k + 2 else mid.base.k + 1))
    (hw22 : w22.truncate 32 = BitVec.ofNat 32 (mid.base.k + 1))
    (hContNext : ∀ hlt : mid.base.k + 1 < mid.base.n,
      let inv := mid.base
      let invNext : KeygenLoopInv pl γ := { inv with k := inv.k + 1, hk_lt := hlt }
      (invNext.sepProp ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 195
          ([(BitVec.ofNat 32 inv.n).zeroExtend 64, inv.storesPtr, x26, x27, inv.x23Val, inv.fp, inv.x28Val,
            (BitVec.ofNat 32 (inv.k + 2)).zeroExtend 64].map (Val.int .w64)))
    (hContExit : ¬ (mid.base.k + 1 < mid.base.n) →
      let inv := mid.base
      (KeygenEpilogueFrame γ inv.spF inv.sretPtr inv.storesPtr inv.n inv.tape inv.x23Val inv.x28Val ∗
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
          (inv.remSlots0 - inv.n * ITER_POOL_SLOTS6400) ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 213
          ([inv.storesPtr, inv.x23Val, inv.x28Val].map (Val.int .w64))) :
    (ctx ∗ mid.sepProp ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 197
        ([mid.base.storesPtr, w21, x26, x27, mid.base.x23Val, mid.base.fp, mid.base.x28Val, w22].map
          (Val.int .w64)) := by
  set inv := mid.base
  set off := keygenCoinsOff inv.k
  set bOff := off + 32
  set seed := stride4Bytes64 inv.tape bOff
  set idKp := keygenCurveKeyPair inv.tape 0
  set opkId := BitVec.ofNat 32 (inv.k + 1)
  set opkKp := keygenCurveKeyPair inv.tape off
  set stMid := keygenStepOpkStores inv.tape inv.k (keygenStoresPrefix inv.meName inv.meDev inv.tape inv.k)
  set w21Init := BitVec.ofNat 32 (if inv.k + 1 < inv.n then inv.k + 2 else inv.k + 1)
  have hk_lt := inv.hk_lt; have hn_le := inv.hn_le; have hk_100 : inv.k < 100 := by omega
  have hbOff_le : bOff + 256 ≤ 2 ^ 64 := by dsimp only [bOff, off, keygenCoinsOff]; omega
  have hst_lens : stMid.kyberOneTime.length ≤ 99 ∧ stMid.pubDir.length ≤ 203 := by
    have ⟨h1, h2⟩ := keygenStoresPrefix_kyber_lens inv.meName inv.meDev inv.tape inv.k
    dsimp only [stMid, keygenStepOpkStores]
    exact ⟨by omega, Nat.le_trans (dirUpsert_length_le _ _ _) (by omega)⟩
  have hkp_lens := kyber1024KeyPair_lengths seed.toList
  have hbox_phys_le : poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 ≤ 470000 := by decide
  have hbox_slots_le : poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 ≤ 355000 := by decide
  have hphys_mid := mid.hphys_mid; have hslots_mid := mid.hslots_mid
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
  -- Unfold `mid.sepProp` and split `0x38` and `0x1750`
  dsimp only [KeygenMidLoopInv.sepProp, KeygenPreludeLiveFrame]
  rw [hSpF, split_uninit_38 (ab 0),
    ptsToUninit_add (addr := ab 0 + 0x1750#64) (m := 64) (n := 3104) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Stage 1: seed draw + scatter (`B197` → `B202[0..219]`)
  refine Entails.trans (by sep_perm)
    (run_loop_kyber_seed_b197_ok hpl hctx (by omega) inv.nextPtr inv.dqTape inv.tape
      inv.k bOff w21Init inv.storesPtr w21 x26 x27 inv.x23Val inv.fp inv.x28Val w22 _
      hk_100 hbOff_le hw21 hw22 fun env202 h202_0 h202_200 h202_regs => ?_)
  -- Stage 2: Kyber keygen + boxing + `kem::Public::serialize` (`B202[219..]` → `B204[0..25]`)
  refine Entails.trans (by sep_perm)
    (run_loop_kyber_box_ok deps hpl hctx hrt hntt hAb hStack seed
      inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor mid.remPhysMid mid.remSlotsMid
      (by omega) (by omega)
      inv.storesPtr ((BitVec.ofNat 32 (inv.k + 2)).zeroExtend 64)
      w22 x26 x27 inv.x23Val inv.fp inv.x28Val
      env202 _ h202_0 h202_200 h202_regs fun serPtr serLen env204 h204_0 h204_1 h204_regs => ?_)
  -- Stage 3: sign + record + save + pub + 4 drops + loop branch (`B204[25..]` → `B195` / `B213`)
  have hbOff256 : bOff + 256 = off + 288 := rfl
  rw [hbOff256]
  refine Entails.trans (by sep_perm)
    (run_loop_kyber_sign_save_ok deps hpl hctx hAb hStack
      inv.storesPtr w22 x26 x27 inv.nextPtr inv.fp inv.x23Val inv.x28Val serPtr serLen inv.dqTape
      idKp (kyber1024KeyPair seed.toList).1 (kyber1024KeyPair seed.toList).2
      opkKp.publicKey.serialize opkKp.privateKey.bytes.toList opkId inv.tape stMid
      inv.k inv.n inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
      (mid.remPhysMid - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569)
      (mid.remSlotsMid - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569)
      (inv.remPhys0 - (inv.k + 1) * ITER_POOL_PHYS)
      (inv.remSlots0 - (inv.k + 1) * ITER_POOL_SLOTS6400)
      hk_lt hn_le hkp_lens.1 hkp_lens.2 hw22 hst_lens.1 hst_lens.2
      (by dsimp only [inv] at *; omega) (by dsimp only [inv] at *; omega)
      env204 _ h204_0 h204_1 h204_regs
      (fun hlt => by
        dsimp only
        have hn_ne0 : inv.n ≠ 0 := by omega
        refine Entails.trans ?_ (hContNext hlt)
        dsimp only [KeygenLoopInv.sepProp, KeygenEpilogueFrame, KeygenPreludeLiveFrame]
        simp only [hn_ne0, ↓reduceIte]
        rw [hSpF, split_uninit_38 (ab 0), ← hst_eq]
        sep_perm)
      (fun hge => by
        dsimp only
        have hn_ne0 : inv.n ≠ 0 := by omega
        have hkn : inv.k + 1 = inv.n := by omega
        refine Entails.trans ?_ (hContExit hge)
        dsimp only [KeygenEpilogueFrame, KeygenPreludeLiveFrame, keygenStoresFinal]
        simp only [hn_ne0, ↓reduceIte]
        rw [hSpF, split_uninit_38 (ab 0), ← hkn, ← hst_eq]
        sep_perm))

end LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber
