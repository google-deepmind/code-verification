/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfAuthDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfAuthUpdate -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2a -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Hmac.LibcruxHmac
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Spqr.KdfConcat
import LibsignalBinary.Proofs.Spqr.KdfAuth
import LibsignalBinary.Proofs.Spqr.ProtoDropInner
import LibsignalBinary.Proofs.Spqr.PoolAlloc2

/-!
# Framed `mSharedOnce` Allocator, Pooled `calloc`/`hmac`, & Dependency Records (`Spqr.PoolAlloc5a1`)

Part of [LibsignalBinary](../../../README.md).

1. `MallocngIface.withFrame` & `SpqrPoolEnv.mSharedOnce` (framing linear `SpqrOnceStorageInv pl`
   alongside `env.mShared` so `SpqrTopApiDeps.states_recv_ok` threads `SpqrOnceStorageInv pl`
   into `PolyDecoder::decoded_message` with `extraPre = emp`),
2. `.gib2` pooled `calloc_mShared_ok`, `rust_alloc_zeroed_callout_mSharedOnce_ok`,
   `libcrux_hmac_sha256_vec_mSharedOnce_ok` (`CALLOC_ALLZEROP_ZERO_MAX = 10,908`), and
   `auth_update_le32_sym_ok`,
3. `SpqrPooledSiblingDeps`, `SpqrPoolExtDeps`, `frame_shared_exists2`, and
   `drop_glue_opt_pq_inner_pb_ok`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc5a1

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails GName MachineRegs SepPersistent SepProp VaGranularity
  ptsTo ptsToUninit
  pure_intro pure_sepConj_elim_left
  sepConj_assoc sepConj_elim_left sepConj_mono_left
  sepExists_elim sepExists_intro sepExists_sepConj_left
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (
  CALLOC_ALLZEROP_ZERO_MAX Gib2IfacePred MallocngBlock MallocngCodeRodataCtx MallocngDepsIfaceAt
  MallocngExtPlacement MallocngHeapPAt MallocngIface
  callocAtom callocNonOomSpec callocStepSpec_self calloc_pq_sym_ok_at
  freeBlockBudgetSpec malloc_allzeropAtom
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_HEAP_PHYS_INIT MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocZeroedSpec rustAllocZeroedSym rustDeallocSym
)
open CryptoGames.HMAC (ShaState)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chunk Epoch MlKem PolyDecoder PolyEncoder
  ProtoPolynomialDecoder ProtoPolynomialEncoder V1State
)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_alloc_zeroed_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (
  LibcruxHmacCtx LibcruxHmacPlacement hmacPhysCost hmacSlotsCost libcruxHmacSym
  libcruxHmacSha256VecSpec
)
open LibsignalBinary.Proofs.Crypto.Hmac.LibcruxHmac (libcrux_hmac_sha256_vec_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (DeserPoolBPred deserPoolPred_slotted_bfloor)
open LibsignalBinary.Proofs.Spqr.Defs (
  extFormatInnerSym extLibcruxHmacSym extMlKemDecapsSym extMlKemEncaps2Sym
  extMlKemValidatePkSym extSha256CompressSym spqrAuthUpdateSym spqrDecodeStateSym
  spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym spqrPolyEncoderEncodeBytesSym
)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement
  spqrLoaded_to_kdfAuthCodeCtx spqrLoaded_to_protoDropCodeCtx
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.KdfPure (sha256CompressSpec)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (
  SpqrKdfAuthExtDeps hkdf_to_slice_sha_chain_ok
)
open LibsignalBinary.Proofs.Spqr.KdfAuth (spqr_auth_update_sym_ok)
open LibsignalBinary.Proofs.Spqr.KdfConcat (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  dropGlueSpec polyDecoderFromPbCallSpec polyDecoderIntoPbCallSpec
  polyEncoderFromPbCallSpec polyEncoderIntoPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (polyDecoderFromPbAtom polyEncoderFromPbAtom)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (allocFmtFormatInnerU8Spec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  authUpdateCallSpec libcruxHmacSha256CallSpec
  mlKemDecapsCallSpec mlKemEncaps2CallSpec mlKemValidatePkCallSpec
  polyDecoderAddChunkCallSpec polyDecoderDecodedMsgCallSpec polyEncoderEncodeBytesCallSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (dropGluePbInnerStateAtom)
open LibsignalBinary.Proofs.Spqr.ProtoDropInner (drop_glue_v1_state_pb_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (SpqrPoolEnv exit_spqrSharedPool)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2a (
  abiCallOk_frame_conseq mallocngWithFrame mSharedSha mSharedSha_heap
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2 (mShared_heap_le_max)
open LibsignalBinary.Generated.Spqr (
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom
  str1_1_offad3Atom
)

export LibsignalBinary.Proofs.Spqr.PoolAlloc2a (
  abiCallOk_frame_conseq mallocngWithFrame mSharedSha mSharedSha_block mSharedSha_heap
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc2a (
  mSharedSha_mallocStackNeed mSharedSha_reallocStackNeed mSharedSha_freeStackNeed
)
export LibsignalBinary.Proofs.Spqr.KdfAuthDefs (hkdf_to_slice_sha_chain_ok)

/-! ## 1. Generic `mallocngWithFrame` & `mSharedOnce` -/

/-- Shared `.gib2` pooled `MallocngIface` carrying `SpqrOnceStorageInv pl ∗ shaInv` inside `Heap`. -/
@[expose] def mSharedOnce {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor saFloor : Nat) : MallocngIface onExit pl :=
  mallocngWithFrame (env.mShared gid0 ma0 m0 paFloor saFloor) (SpqrOnceStorageInv pl ∗ shaInv)

@[simp] theorem mSharedOnce_block {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Block = MallocngBlock γ := rfl

@[simp] theorem mSharedOnce_heap {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap pa sa =
      ((env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ∗
        (SpqrOnceStorageInv pl ∗ shaInv)) := rfl

@[simp] theorem mSharedOnce_mallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).mallocStackNeed = 4880 := rfl

@[simp] theorem mSharedOnce_reallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).reallocStackNeed = 4960 := rfl

@[simp] theorem mSharedOnce_freeStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).freeStackNeed = 1680 := rfl

theorem mSharedOnce_heap_le_max {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝ :=
  Entails.trans (sepConj_elim_left _ _)
    (mShared_heap_le_max env gid0 ma0 m0 paFloor saFloor pa sa)

theorem mSharedOnce_heap_le_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap pa sa ⊢ ⌜pa ≤ MAX_HEAP_PHYS_INIT⌝ := by
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine Entails.trans (exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa sa) ?_
  unfold MallocngHeapPAt
  refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
    sepExists_elim fun _ => pure_sepConj_elim_left fun ⟨_, _, hgib⟩ => ?_
  unfold Gib2IfacePred VaGranularity.slotBytes at hgib; dsimp only at hgib; unfold MAX_HEAP_PHYS_INIT
  exact pure_intro (by omega)

/-! ## 2. Pooled `calloc`, `libcrux_hmac::hmac`, & `Authenticator::update` -/

/-- Pooled `.gib2` `calloc` contract on `env.mShared` (`1 ≤ req ≤ CALLOC_ALLZEROP_ZERO_MAX = 10,908`). -/
theorem calloc_mShared_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (hplExt : MallocngExtPlacement pl)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) CALLOC_ALLZEROP_ZERO_MAX pa sa 4928) := by
  have hctxM : ctx ⊢ MallocngCodeRodataCtx pl
      (MallocngDepsIfaceAt.ofMuslAllocVmaDeps env.muslDeps).Ctx
      env.auxvPtr env.pairs env.randPtr env.rand16 env.secureByte := env.hm
  have h0 := calloc_pq_sym_ok_at (vg := .gib2)
    (P := DeserPoolBPred gid0 ma0 m0 0 0 (paFloor + 0) (6400 * saFloor + 0))
    (Q := DeserPoolBPred gid0 ma0 m0 0 0 (paFloor + 0) (6400 * saFloor + 0))
    (γ := γ) env.hplM hplExt (MallocngDepsIfaceAt.ofMuslAllocVmaDeps env.muslDeps)
    hctxM hcode_calloc hcode_allzerop hmemset pa sa
    (fun _ _ _ _ req _ _ h1 hle hpc hsc hinv _ hP hstep =>
      deserPoolPred_slotted_bfloor gid0 ma0 m0 0 0 (paFloor + 0) (6400 * saFloor + 0)
        h1 (Nat.lt_of_le_of_lt hle (by decide)) hpc hsc hinv hP hstep)
    (hmeta_guard := fun _ _ _ _ _ _ => trivial)
  rw [callocStepSpec_self] at h0
  exact h0

/-- Framed `calloc` contract on `mSharedOnce env shaInv`. -/
theorem calloc_mSharedOnce_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (hplExt : MallocngExtPlacement pl)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) CALLOC_ALLZEROP_ZERO_MAX pa sa 4928) :=
  abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv)
    (calloc_mShared_ok env hplExt hcode_calloc hcode_allzerop hmemset gid0 ma0 m0 paFloor saFloor pa sa)
    (Nat.le_refl _)
    (fun _ => by dsimp only [callocNonOomSpec, mSharedOnce_heap]; sep_perm)
    (fun _ _ => by dsimp only [callocNonOomSpec, mSharedOnce_heap]; sep_perm)

/-- `__rust_alloc_zeroed` shim contract on `env.mShared` (`CALLOC_ALLZEROP_ZERO_MAX = 10,908`),
discharging `SpqrPoolExtDeps.alloc_zeroed_shared_ok` at `allocZeroedSN = 4928`. -/
theorem rust_alloc_zeroed_callout_mShared_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (hplExt : MallocngExtPlacement pl)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) CALLOC_ALLZEROP_ZERO_MAX pa sa 4928) :=
  rust_alloc_zeroed_in_runtime_ctx (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
    (MallocngBlock γ) CALLOC_ALLZEROP_ZERO_MAX pa sa 4928 env.hplR env.hrt
    (calloc_mShared_ok env hplExt hcode_calloc hcode_allzerop hmemset
      gid0 ma0 m0 paFloor saFloor pa sa)

/-- `__rust_alloc_zeroed` shim contract on `mSharedOnce env shaInv` (`CALLOC_ALLZEROP_ZERO_MAX = 10,908`). -/
theorem rust_alloc_zeroed_callout_mSharedOnce_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (hplExt : MallocngExtPlacement pl)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) CALLOC_ALLZEROP_ZERO_MAX pa sa 4928) :=
  rust_alloc_zeroed_in_runtime_ctx (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap
    (MallocngBlock γ) CALLOC_ALLZEROP_ZERO_MAX pa sa 4928 env.hplR env.hrt
    (calloc_mSharedOnce_ok env shaInv hplExt hcode_calloc hcode_allzerop hmemset
      gid0 ma0 m0 paFloor saFloor pa sa)

/-- `libcrux_hmac::hmac` (`Vec<u8>` spec) on `mSharedOnce env shaInv` with zero external `calloc` assumption. -/
theorem libcrux_hmac_sha256_vec_mSharedOnce_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (hplExt : MallocngExtPlacement pl)
    (hplHmac : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8))
    (tagOpt : Option (BitVec 64)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
      (libcruxHmacSha256VecSpec (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        pa sa 4928 4880 1680) :=
  libcrux_hmac_sha256_vec_in_runtime_ctx (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor)
    sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
    CALLOC_ALLZEROP_ZERO_MAX pa sa 4928 (by decide) hplHmac env.hplR hhmac env.hrt env.hm
    (calloc_mSharedOnce_ok env shaInv hplExt hcode_calloc hcode_allzerop hmemset
      gid0 ma0 m0 paFloor saFloor pa sa)

/-- Physical heap budget (`1.54 MiB` when `auth.rootKey.length ≤ 32`) for `Authenticator::update`
with `k.length ≤ 32`, avoiding `authUpdateUniformPhysNeed`'s `20 GiB` `MAX_MALLOC_REQ` bound. -/
@[expose] def authUpdateLe32Phys (auth : Authenticator) : Nat :=
  Nat.max 1081344 (mallocPhysCost (auth.rootKey.length + 32)) +
    mallocPhysCost 53 + mallocPhysCost 64 + 2 * mallocPhysCost 32

/-- VMA slot budget (`160` slots) for `Authenticator::update` across all `k.length ≤ 32`. -/
@[expose] def authUpdateLe32Slots : Nat := 160

theorem authUpdateLe32Phys_ge_32 (auth : Authenticator) :
    mallocPhysCost (auth.rootKey.length + 32) ≤ authUpdateLe32Phys auth := by
  dsimp only [authUpdateLe32Phys]
  exact Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

/-- `Authenticator::update` (`k.length ≤ 32`) on any `m` with `SpqrKdfAuthExtDeps`. -/
theorem auth_update_le32_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {m : MallocngIface onExit pl}
    {allocSN allocZeroedSN deallocSN compressSN : Nat}
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hdeps : SpqrKdfAuthExtDeps F onExit pl ctx m allocSN allocZeroedSN deallocSN compressSN)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch)
    (k : List (BitVec 8)) (pa sa : Nat) (hk32 : k.length ≤ 32) :
    AbiCallOk onExit (pl.symAddr spqrAuthUpdateSym) ctx
      (authUpdateCallSpec F m.Heap m.Block selfPtr kPtr dqK auth ep k pa sa
        (authUpdateLe32Phys auth) authUpdateLe32Slots
        (1392 + allocSN + allocZeroedSN + compressSN + deallocSN)) := by
  have hmono_optP : optAllocPhysCost (auth.rootKey.length + k.length) ≤
      Nat.max 1081344 (mallocPhysCost (auth.rootKey.length + 32)) := by
    by_cases h0 : auth.rootKey.length + k.length = 0
    · simp [optAllocPhysCost, h0]
    · simp only [optAllocPhysCost, h0, ↓reduceIte]
      by_cases hlt : auth.rootKey.length + k.length < MMAP_THRESHOLD
      · have hle1 : mallocPhysCost (auth.rootKey.length + k.length) ≤ 1081344 := by
          unfold mallocPhysCost; simp only [hlt, ↓reduceIte]; exact Nat.min_le_left _ _
        exact Nat.le_trans hle1 (Nat.le_max_left _ _)
      · have hlt2 : ¬ auth.rootKey.length + 32 < MMAP_THRESHOLD := by omega
        have hle2 : mallocPhysCost (auth.rootKey.length + k.length) ≤
            mallocPhysCost (auth.rootKey.length + 32) := by
          unfold mallocPhysCost; simp only [hlt, hlt2, ↓reduceIte]
          unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
          have hdiv : (auth.rootKey.length + k.length + 20 + 4095) / 4096 ≤
              (auth.rootKey.length + 32 + 20 + 4095) / 4096 :=
            Nat.div_le_div_right (by omega)
          exact Nat.add_le_add_right (Nat.mul_le_mul_right 4096 hdiv) 16384
        exact Nat.le_trans hle2 (Nat.le_max_right _ _)
  have hmono_optS : optAllocSlotsCost (auth.rootKey.length + k.length) ≤ 32 := by
    unfold optAllocSlotsCost mallocSlotsCost
    split_ifs <;> decide
  have hphys_le : KdfAuthUpdate.authUpdatePhysNeed (auth.rootKey.length + k.length) ≤
      authUpdateLe32Phys auth :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hmono_optP _) _) _
  have hslots_le : KdfAuthUpdate.authUpdateSlotsNeed (auth.rootKey.length + k.length) ≤
      authUpdateLe32Slots := by
    have hs53 : mallocSlotsCost 53 = 32 := by decide
    have hs64 : mallocSlotsCost 64 = 32 := by decide
    have hs32 : mallocSlotsCost 32 = 32 := by decide
    dsimp only [KdfAuthUpdate.authUpdateSlotsNeed, authUpdateLe32Slots]
    rw [hs53, hs64, hs32]; omega
  exact spqr_auth_update_sym_ok hpl.kdfAuth (spqrLoaded_to_kdfAuthCodeCtx hctx hro) hdeps
    selfPtr kPtr dqK auth ep k pa sa (authUpdateLe32Phys auth) authUpdateLe32Slots _
    hphys_le hslots_le (Nat.le_refl _)

/-- Frames `(env.mShared ...).Heap pa sa` onto `hcompress` on `shaInv` to satisfy
`SpqrKdfAuthExtDeps.compress_ok` on `mSharedSha env shaInv`. -/
theorem compress_mSharedSha_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {F : ShaCompress} {compressSN : Nat}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (hcompress : ∀ stPtr blkPtr dq st bs,
      AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
        (sha256CompressSpec F shaInv stPtr blkPtr dq st bs compressSN))
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat)
    (stPtr blkPtr : BitVec 64) (dq : Dfrac) (st : ShaState) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
      (sha256CompressSpec F ((mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor).Heap pa sa)
        stPtr blkPtr dq st bs compressSN) :=
  abiCallOk_frame_conseq ((env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa)
    (hcompress stPtr blkPtr dq st bs) (Nat.le_refl _)
    (fun _ => by dsimp only [sha256CompressSpec, mSharedSha_heap]; sep_perm)
    (fun _ _ => by dsimp only [sha256CompressSpec, mSharedSha_heap]; sep_perm)

/-- Frames `shaInv` onto a `PolyDecoder::decoded_message` contract over
`(env.mShared ...).Heap pa0 sa0 ∗ SpqrOnceStorageInv pl` (`PoolAlloc3g.poly_decoded_msg_mSharedOnce_ok`)
to obtain the `(mSharedOnce env shaInv ...).Heap` contract in `SpqrPooledSiblingDeps`. -/
theorem poly_decoded_msg_mSharedOnce_sha_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (optMsg : Option (List (BitVec 8))) (pa sa physNeed slotsNeed sn : Nat)
    (hok : AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
      (polyDecoderDecodedMsgCallSpec
        (fun pa0 sa0 => (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa0 sa0 ∗ SpqrOnceStorageInv pl)
        (MallocngBlock γ) selfPtr sretPtr dqDec dec optMsg pa sa physNeed slotsNeed sn)) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
      (polyDecoderDecodedMsgCallSpec
        (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) selfPtr sretPtr dqDec dec optMsg pa sa physNeed slotsNeed sn) := by
  refine abiCallOk_frame_conseq shaInv hok (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
  · dsimp only [polyDecoderDecodedMsgCallSpec, mSharedOnce_heap]; sep_perm
  · dsimp only [polyDecoderDecodedMsgCallSpec, mSharedOnce_heap]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm

/-! ## 3. Dependency Bundles, Framing Combinator, & `OptPqRatchetInnerPBOwn` Drop Glue -/

/-- Pooled `Poly*` (`PoolAlloc3`) and `decode_state` (`PoolAlloc4`) contracts on `env.mShared` /
`mSharedOnce env shaInv` consumed by `mkSpqrTopApiDepsOnce`. -/
structure SpqrPooledSiblingDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) where
  decodeSN : Nat
  decodePhys : List (BitVec 8) → Nat
  decodeSlots : List (BitVec 8) → Nat
  encodeBytesSN : Nat
  encodeBytesPhys : Nat → Nat
  encodeBytesSlots : Nat → Nat
  addChunkSN : Nat
  addChunkPhys : Nat
  addChunkSlots : Nat
  decodedMsgSN : Nat
  decodedMsgPhys : Nat → Nat
  decodedMsgSlots : Nat → Nat
  encFromPbSN : Nat
  encFromPbPhys : ProtoPolynomialEncoder → Nat
  encFromPbSlots : ProtoPolynomialEncoder → Nat
  decFromPbSN : Nat
  decFromPbPhys : ProtoPolynomialDecoder → Nat
  decFromPbSlots : ProtoPolynomialDecoder → Nat
  encIntoPbSN : Nat
  encIntoPbPhys : PolyEncoder → Nat
  encIntoPbSlots : PolyEncoder → Nat
  decIntoPbSN : Nat
  decIntoPbPhys : PolyDecoder → Nat
  decIntoPbSlots : PolyDecoder → Nat
  decode_state_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor vecPtr sretPtr dq bs pa sa,
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap (MallocngBlock γ)
        vecPtr sretPtr dq bs pa sa (decodePhys bs) (decodeSlots bs) decodeSN)
  poly_encode_bytes_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor sretPtr msgPtr dqMsg msg res pa sa,
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesCallSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) sretPtr msgPtr dqMsg msg res pa sa
        (encodeBytesPhys msg.length) (encodeBytesSlots msg.length) encodeBytesSN)
  poly_add_chunk_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor selfPtr chunkPtr dqC dec dec' ch pa sa,
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderAddChunkSym) ctx
      (polyDecoderAddChunkCallSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) selfPtr chunkPtr dqC dec dec' ch pa sa
        addChunkPhys addChunkSlots addChunkSN)
  poly_decoded_msg_once_ok : ∀ gid0 ma0 m0 paFloor saFloor selfPtr sretPtr dqDec dec optMsg pa sa,
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
      (polyDecoderDecodedMsgCallSpec (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) selfPtr sretPtr dqDec dec optMsg pa sa
        (decodedMsgPhys dec.ptsNeeded) (decodedMsgSlots dec.ptsNeeded) decodedMsgSN)
  poly_enc_from_pb_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor outPtr pbPtr epb res pa sa,
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbCallSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) outPtr pbPtr epb res pa sa
        (encFromPbPhys epb) (encFromPbSlots epb) encFromPbSN)
  poly_dec_from_pb_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor outPtr pbPtr dpb res pa sa,
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (polyDecoderFromPbCallSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) outPtr pbPtr dpb res pa sa
        (decFromPbPhys dpb) (decFromPbSlots dpb) decFromPbSN)
  poly_enc_into_pb_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor outPtr srcPtr enc pa sa,
    outPtr.toNat + 0x38 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
    srcPtr.toNat + 0x190 ≤ 2 ^ 64 → srcPtr.toNat % 8 = 0 →
    AbiCallOk onExit
      (pl.atomAddr rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom.id)
      ctx
      (polyEncoderIntoPbCallSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) outPtr srcPtr enc pa sa
        (encIntoPbPhys enc) (encIntoPbSlots enc) encIntoPbSN)
  poly_dec_into_pb_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor outPtr srcPtr dec pa sa,
    outPtr.toNat + 0x28 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
    srcPtr.toNat + 0x190 ≤ 2 ^ 64 → srcPtr.toNat % 8 = 0 →
    AbiCallOk onExit
      (pl.atomAddr rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom.id)
      ctx
      (polyDecoderIntoPbCallSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) outPtr srcPtr dec pa sa
        (decIntoPbPhys dec) (decIntoPbSlots dec) decIntoPbSN)

/-- External `Crypto`, `Runtime` formatting, and cross-subsystem callbacks for `SpqrTopApiDeps`. -/
structure SpqrPoolExtDeps (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) where
  compressSN : Nat
  validatePkSN : Nat
  encaps2SN : Nat
  decapsSN : Nat
  fmtPhys : Nat
  fmtSlots : Nat
  fmtSN : Nat
  allocZeroedSN : Nat
  hmacSN : Nat
  authUpdateSN : Nat
  authUpdatePhys : Authenticator → Nat
  authUpdateSlots : Authenticator → Nat
  auth_update_phys_ge :
    ∀ a : Authenticator, mallocPhysCost (a.rootKey.length + 32) ≤ authUpdatePhys a
  compress_ok : ∀ stPtr blkPtr dq st bs,
    AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
      (sha256CompressSpec F shaInv stPtr blkPtr dq st bs compressSN)
  validate_pk_ok : ∀ hdrPtr ekPtr dqHdr dqEk hdr ek,
    AbiCallOk onExit (pl.symAddr extMlKemValidatePkSym) ctx
      (mlKemValidatePkCallSpec K validatePkSN hdrPtr ekPtr dqHdr dqEk hdr ek)
  encaps2_ok : ∀ esPtr ekPtr sretPtr dqEs dqEk esVec ekVec,
    AbiCallOk onExit (pl.symAddr extMlKemEncaps2Sym) ctx
      (mlKemEncaps2CallSpec K encaps2SN esPtr ekPtr sretPtr dqEs dqEk esVec ekVec)
  decaps_ok : ∀ dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec,
    AbiCallOk onExit (pl.symAddr extMlKemDecapsSym) ctx
      (mlKemDecapsCallSpec K decapsSN dkPtr ct1Ptr ct2Ptr sretPtr
        dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec)
  fmt_u8_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor argsPtr valPtr sretFmtPtr val pa sa,
    AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) (pl.atomAddr str1_1_offad3Atom.id) argsPtr valPtr sretFmtPtr .full
        val pa sa fmtPhys fmtSlots fmtSN)
  alloc_zeroed_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor pa sa,
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap (MallocngBlock γ)
        CALLOC_ALLZEROP_ZERO_MAX pa sa allocZeroedSN)
  hmac_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor sretPtr keyPtr dataPtr dqKey dqData key data pa sa,
    AbiCallOk onExit (pl.symAddr extLibcruxHmacSym) ctx
      (libcruxHmacSha256CallSpec F (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) sretPtr keyPtr dataPtr dqKey dqData key data pa sa
        hmacPhysCost hmacSlotsCost hmacSN)
  auth_update_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor selfPtr kPtr dqK auth ep k pa sa,
    k.length ≤ 32 →
    AbiCallOk onExit (pl.symAddr spqrAuthUpdateSym) ctx
      (authUpdateCallSpec F (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) selfPtr kPtr dqK auth ep k pa sa
        (authUpdatePhys auth) (authUpdateSlots auth) authUpdateSN)

private theorem frame_exists2_post {P : Nat → Nat → SepProp} {H : Nat → Nat → SepProp}
    {R : SepProp} :
    ((∃ₛ pa' sa' : Nat, P pa' sa' ∗ H pa' sa') ∗ R) ⊢
      ∃ₛ pa' sa' : Nat, P pa' sa' ∗ (H pa' sa' ∗ R) := by
  have heq : ((∃ₛ pa' sa' : Nat, P pa' sa' ∗ H pa' sa') ∗ R) =
      (∃ₛ pa' sa' : Nat, P pa' sa' ∗ (H pa' sa' ∗ R)) := by
    simp only [sepExists_sepConj_left, sepConj_assoc]
  rw [heq]
  exact Entails.rfl

/-- Frames `R` onto any `AbiCallOk` whose postcondition ends with `∃ₛ pa' sa', P pa' sa' ∗ H pa' sa'`. -/
theorem frame_shared_exists2 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {sn : Nat} {pre0 : MachineRegs → SepProp}
    {P : MachineRegs → MachineRegs → Nat → Nat → SepProp}
    {H : Nat → Nat → SepProp} {R : SepProp} {pa sa : Nat}
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := sn
        pre := fun rb => pre0 rb ∗ H pa sa
        post := fun rb rb' => ∃ₛ pa' sa' : Nat, P rb rb' pa' sa' ∗ H pa' sa' }) :
    AbiCallOk onExit entry ctx
      { stackNeed := sn
        pre := fun rb => pre0 rb ∗ (H pa sa ∗ R)
        post := fun rb rb' => ∃ₛ pa' sa' : Nat, P rb rb' pa' sa' ∗ (H pa' sa' ∗ R) } :=
  abiCallOk_frame_conseq R hok (Nat.le_refl _)
    (fun _ => by dsimp only; sep_perm)
    (fun _ _ => frame_exists2_post)

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `V1StatePBOwn` on `mSharedOnce env shaInv`, proved directly
via `drop_glue_v1_state_pb_ok`. -/
theorem drop_glue_opt_pq_inner_pb_once_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor saFloor : Nat) (ptr : BitVec 64)
    (pb : V1State) (pa sa : Nat)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hdealloc : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) p r a s 1680)) :
    AbiCallOk onExit (pl.atomAddr dropGluePbInnerStateAtom.id) ctx
      (dropGlueSpec (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap ptr 0xe0
        (V1StatePBOwn (MallocngBlock γ) ptr .full pb)
        pa sa (96 + 1680)) :=
  drop_glue_v1_state_pb_ok (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor)
    ptr pb pa sa 1680 hpl.protoDrop (spqrLoaded_to_protoDropCodeCtx hctx) hdealloc

end LibsignalBinary.Proofs.Spqr.PoolAlloc5a1
