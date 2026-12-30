/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3f -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.StatesRecv
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.PoolAlloc1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc3b1
import LibsignalBinary.Proofs.Spqr.PoolAlloc3c1
import LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3

/-!
# Top-Level Pooled `.gib2` `spqr::decode_state` & `spqr::recv` Barrel (`Spqr.PoolAlloc`)

Part of [LibsignalBinary](../../../README.md).

Top-level umbrella module for pooled `.gib2` `Spqr` verification:
1. Re-exports `SpqrPoolEnv`, pooled budget constants (`32 MiB` decode / `64 MiB` recv), and
   `chain_recv_key_shared_ok`.
2. Provides `abiCallOk_drop_ctx_inv` and `poly_decoded_msg_once_of_shared_inv_ok` using
   `pers_dup` + `sepConj_elim_left` to supply and drop affine persistent `lseFlag` / `hwcapInv`
   invariants when lifting `PolyDecoder::decoded_message` onto `mSharedOnce`.
3. Pre-wires all 6 compiled `PoolAlloc3b..3f` contracts (`encode_bytes`, `add_chunk`,
   `enc_from_pb`, `dec_from_pb`, `enc_into_pb`, `dec_into_pb`) and all 8 `Poly` budget bounds
   into `SpqrPooledSiblingDeps` and `SpqrSiblingBudgetsOk` via `SpqrRemainingPoolLeaves`
   (leaving only the 2 still-compiling leaves `PoolAlloc3g` `decoded_msg` and `PoolAlloc4`
   `decode_state`).
4. Exports the top-level `.gib2` pooled contracts `spqr_decode_state_pool_sym_ok` (`32 MiB` /
   `4,096` slots) and `spqr_recv_pool_sym_ok` / `spqr_recv_cli_pool_sym_ok` (`64 MiB` / `16,384`
   slots, plus budget-monotonicity corollaries covering `96 MiB` / `32,768` slots).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc

export LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SPQR_DECODE_MARGINAL_PHYS SPQR_DECODE_MARGINAL_SLOTS
  SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS SpqrPoolEnv
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  enter_spqrSharedPool exit_spqrSharedPool sharedPool_to_deserHeap0 deserHeap0_to_sharedPool
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc2 (
  CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS
  chainRecvKeyPoolPhys chainRecvKeyPoolSlots chain_recv_key_shared_ok
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (
  mSharedOnce SpqrPooledSiblingDeps SpqrPoolExtDeps authUpdateLe32Phys authUpdateLe32Slots
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc5a (
  mkSpqrRecvDepsOnce mkSpqrStatesFromPbDepsOnce mkSpqrInitApiDepsOnce mkSpqrTopApiDepsOnce
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc5a (
  spqr_recv_sharedOnce_ok spqr_recv_cli_sharedOnce_ok
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc5b (
  SpqrSiblingBudgetsOk topStateTight_decode_pool_bounds topStateTight_recv_budget_le
  spqr_recv_topStateTight_sharedOnce_ok spqr_recv_cli_topStateTight_sharedOnce_ok
)

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac GName Entails Reaches
  ptsToUninit regsOwn StackBelow
  pers_dup sepConj_mono sepConj_mono_right sepConj_elim_left
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memsetSpec memsetUninitSpec memmoveSpec memmoveInBufSpec)
open VerifiedLibraries.Mallocng (Gib2IfacePred MallocngHeapPAt MallocngBlock)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem PolyDecoder)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemsetSym spqrDecodeStateSym spqrPolyDecoderDecodedMsgSym spqrRecvSym
  SpqrByteVecOwn SpqrOptByteVecOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullPlacement SpqrFullLoadedCtx SpqrExtRoCtx spqrLoaded_to_recvCodeCtx
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecv (spqrStatesRecvPhysNeed spqrStatesRecvSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (DecoderRecvWf)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (polyDecoderDecodedMsgCallSpec)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (recvStackNeed)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (SpqrPoolEnv)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3b1 (
  polyEncodeBytesPoolPhys polyEncodeBytesPoolSlots polyEncodeBytesPoolSN
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3b (poly_encode_bytes_shared_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3c1 (
  polyAddChunkPoolPhys polyAddChunkPoolSlots polyAddChunkPoolSN
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3c (poly_add_chunk_shared_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3d (
  polyEncIntoPbPoolPhys polyEncIntoPbPoolSlots polyEncIntoPbPoolSN
  polyEncIntoPbPoolPhys_le polyEncIntoPbPoolSlots_le poly_encoder_into_pb_shared_ok
  polyDecIntoPbPoolPhys polyDecIntoPbPoolSlots polyDecIntoPbPoolSN
  polyDecIntoPbPoolPhys_le polyDecIntoPbPoolSlots_le poly_decoder_into_pb_shared_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a (
  polyEncFromPbPoolPhys polyEncFromPbPoolSlots polyEncFromPbPoolSN
  polyEncFromPbPoolPhys_le polyEncFromPbPoolSlots_le
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3e (poly_encoder_from_pb_shared_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a (
  polyDecFromPbPoolPhys polyDecFromPbPoolSlots polyDecFromPbPoolSN
  polyDecFromPbPoolPhys_le polyDecFromPbPoolSlots_le
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3f (poly_decoder_from_pb_shared_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (mSharedOnce_heap)

/-! ## 1. Persistent `lseFlag` / `hwcapInv` Drop Bridge for `poly_decoded_msg_once_ok` -/

/-- Duplicates `ctx ⊢ inv` into an `AbiCallOk` precondition and drops affine resources in the
postcondition via `hpost` (`sepConj_elim_left`). -/
theorem abiCallOk_drop_ctx_inv {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx inv : SepProp} [SepPersistent ctx] {s1 s2 : AbiSpec}
    (hinv : ctx ⊢ inv)
    (hok : AbiCallOk onExit entry ctx s1)
    (hst : s1.stackNeed ≤ s2.stackNeed)
    (hpre : ∀ rb, s2.pre rb ∗ inv ⊢ s1.pre rb)
    (hpost : ∀ rb rb', s1.post rb rb' ⊢ s2.post rb rb') :
    AbiCallOk onExit entry ctx s2 := by
  intro rb cap hsp hcap
  have hdup : ctx ⊢ ctx ∗ inv :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono Entails.rfl hinv)
  have hcall := hok rb cap hsp (Nat.le_trans hst hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))
  · refine Entails.trans (sepConj_mono hdup Entails.rfl) ?_
    refine Entails.trans (by sep_perm :
      ((ctx ∗ inv) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ s2.pre rb) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (s2.pre rb ∗ inv))) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb)))

/-- Lifts a pooled `PolyDecoder::decoded_message` contract carrying `SpqrOnceStorageInv pl ∗ shaInv ∗ inv`
(where `inv` bundles persistent `ptsToU8 lseAddr .discarded lseFlag ∗ hwcapInv`, `ctx ⊢ inv`)
onto `(mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap`, dropping `inv` via `sepConj_elim_left`. -/
theorem poly_decoded_msg_once_of_shared_inv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx inv : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (hinv : ctx ⊢ inv)
    (decodedMsgPhys decodedMsgSlots : Nat → Nat) (decodedMsgSN : Nat)
    (gid0 ma0 m0 paFloor saFloor : Nat) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8))) (pa sa : Nat)
    (hok : AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
      { stackNeed := decodedMsgSN
        pre := fun rb =>
          ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
            dec.decodedMessage = .ok optMsg ∧ DecoderRecvWf dec ∧
            selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            decodedMsgPhys dec.ptsNeeded ≤ pa ∧ decodedMsgSlots dec.ptsNeeded ≤ sa⌝ ∗
          ptsToUninit sretPtr 24 ∗ PolyDecoderOwn (MallocngBlock γ) selfPtr dqDec dec ∗
          (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ∗
          (SpqrOnceStorageInv pl ∗ shaInv) ∗ inv
        post := fun _ _ =>
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜pa - decodedMsgPhys dec.ptsNeeded ≤ physAfter ∧
              sa - decodedMsgSlots dec.ptsNeeded ≤ slotsAfter⌝ ∗
            SpqrOptByteVecOwn (MallocngBlock γ) sretPtr .full optMsg ∗
            PolyDecoderOwn (MallocngBlock γ) selfPtr dqDec dec ∗
            (env.mShared gid0 ma0 m0 paFloor saFloor).Heap physAfter slotsAfter ∗
            (SpqrOnceStorageInv pl ∗ shaInv) ∗ inv }) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
      (polyDecoderDecodedMsgCallSpec (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) selfPtr sretPtr dqDec dec optMsg pa sa
        (decodedMsgPhys dec.ptsNeeded) (decodedMsgSlots dec.ptsNeeded) decodedMsgSN) := by
  refine abiCallOk_drop_ctx_inv hinv hok (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
  · dsimp only [polyDecoderDecodedMsgCallSpec, mSharedOnce_heap]; sep_perm
  · dsimp only [polyDecoderDecodedMsgCallSpec, mSharedOnce_heap]
    refine sepExists_elim fun pa' => sepExists_elim fun sa' => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜pa - decodedMsgPhys dec.ptsNeeded ≤ pa' ∧ sa - decodedMsgSlots dec.ptsNeeded ≤ sa'⌝ ∗
        SpqrOptByteVecOwn (MallocngBlock γ) sretPtr .full optMsg ∗
        PolyDecoderOwn (MallocngBlock γ) selfPtr dqDec dec ∗
        ((env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa' sa' ∗ (SpqrOnceStorageInv pl ∗ shaInv))) ∗ inv) ?_
    exact sepConj_elim_left _ inv

/-! ## 2. Pre-Assembled `SpqrPooledSiblingDeps` & `SpqrSiblingBudgetsOk` -/

/-- Minimal seam bundle for the 2 remaining sibling leaf contracts (`PoolAlloc3g` `decoded_msg`
and `PoolAlloc4` `decode_state`); all 6 `PoolAlloc3b..3f` contracts and all 8 `Poly` budget
bounds are wired directly below. -/
structure SpqrRemainingPoolLeaves (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) where
  decodeSN : Nat
  decodePhys : List (BitVec 8) → Nat
  decodeSlots : List (BitVec 8) → Nat
  decodedMsgSN : Nat
  decodedMsgPhys : Nat → Nat
  decodedMsgSlots : Nat → Nat
  decode_phys_le : ∀ bs, TopStateTight F K bs → decodePhys bs ≤ 4000000
  decode_slots_le : ∀ bs, TopStateTight F K bs → decodeSlots bs ≤ 600
  decode_state_shared_ok : ∀ gid0 ma0 m0 paFloor saFloor vecPtr sretPtr dq bs pa sa,
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap (MallocngBlock γ)
        vecPtr sretPtr dq bs pa sa (decodePhys bs) (decodeSlots bs) decodeSN)
  poly_decoded_msg_once_ok : ∀ gid0 ma0 m0 paFloor saFloor selfPtr sretPtr dqDec dec optMsg pa sa,
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
      (polyDecoderDecodedMsgCallSpec (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) selfPtr sretPtr dqDec dec optMsg pa sa
        (decodedMsgPhys dec.ptsNeeded) (decodedMsgSlots dec.ptsNeeded) decodedMsgSN)

/-- Assembles `SpqrPooledSiblingDeps env shaInv` from `PoolAlloc3b`, `PoolAlloc3c`, `PoolAlloc3d`,
`PoolAlloc3e`, `PoolAlloc3f`, and `SpqrRemainingPoolLeaves`. -/
def mkSpqrPooledSiblingDeps (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hmemsetU : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmoveB : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (rem : SpqrRemainingPoolLeaves F K env shaInv) : SpqrPooledSiblingDeps env shaInv where
  decodeSN := rem.decodeSN
  decodePhys := rem.decodePhys
  decodeSlots := rem.decodeSlots
  encodeBytesSN := polyEncodeBytesPoolSN
  encodeBytesPhys := polyEncodeBytesPoolPhys
  encodeBytesSlots := polyEncodeBytesPoolSlots
  addChunkSN := polyAddChunkPoolSN
  addChunkPhys := polyAddChunkPoolPhys
  addChunkSlots := polyAddChunkPoolSlots
  decodedMsgSN := rem.decodedMsgSN
  decodedMsgPhys := rem.decodedMsgPhys
  decodedMsgSlots := rem.decodedMsgSlots
  encFromPbSN := polyEncFromPbPoolSN
  encFromPbPhys := polyEncFromPbPoolPhys
  encFromPbSlots := polyEncFromPbPoolSlots
  decFromPbSN := polyDecFromPbPoolSN
  decFromPbPhys := polyDecFromPbPoolPhys
  decFromPbSlots := polyDecFromPbPoolSlots
  encIntoPbSN := polyEncIntoPbPoolSN
  encIntoPbPhys := polyEncIntoPbPoolPhys
  encIntoPbSlots := polyEncIntoPbPoolSlots
  decIntoPbSN := polyDecIntoPbPoolSN
  decIntoPbPhys := polyDecIntoPbPoolPhys
  decIntoPbSlots := polyDecIntoPbPoolSlots
  decode_state_shared_ok := rem.decode_state_shared_ok
  poly_encode_bytes_shared_ok g m1 m2 pf sf srP mP dqM msg res pa sa :=
    poly_encode_bytes_shared_ok env g m1 m2 pf sf hpl hctx srP mP dqM msg res pa sa
  poly_add_chunk_shared_ok g m1 m2 pf sf sP cP dqC dec dec' ch pa sa :=
    poly_add_chunk_shared_ok env g m1 m2 pf sf hpl hctx hmemmoveB sP cP dqC dec dec' ch pa sa
  poly_decoded_msg_once_ok := rem.poly_decoded_msg_once_ok
  poly_enc_from_pb_shared_ok g m1 m2 pf sf oP pP epb res pa sa :=
    poly_encoder_from_pb_shared_ok env g m1 m2 pf sf hpl hctx hmemsetU hmemmoveB oP pP epb res pa sa
  poly_dec_from_pb_shared_ok g m1 m2 pf sf oP pP dpb res pa sa :=
    poly_decoder_from_pb_shared_ok env g m1 m2 pf sf hpl hctx hmemsetU hmemmoveB oP pP dpb res pa sa
  poly_enc_into_pb_shared_ok g m1 m2 pf sf oP sP enc pa sa _ _ _ _ :=
    poly_encoder_into_pb_shared_ok env g m1 m2 pf sf hpl hctx oP sP enc pa sa
  poly_dec_into_pb_shared_ok g m1 m2 pf sf oP sP dec pa sa _ _ _ _ :=
    poly_decoder_into_pb_shared_ok env g m1 m2 pf sf hpl hctx oP sP dec pa sa

/-- Discharges all 10 pure budget bounds of `SpqrSiblingBudgetsOk` for `mkSpqrPooledSiblingDeps`. -/
theorem mkSpqrSiblingBudgetsOk (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hmemsetU : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmoveB : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (rem : SpqrRemainingPoolLeaves F K env shaInv) :
    SpqrSiblingBudgetsOk F K
      (mkSpqrPooledSiblingDeps F K env shaInv hpl hctx hmemsetU hmemmoveB rem) where
  decode_phys_le := rem.decode_phys_le
  decode_slots_le := rem.decode_slots_le
  encFromPb_phys_le := polyEncFromPbPoolPhys_le
  encFromPb_slots_le := polyEncFromPbPoolSlots_le
  decFromPb_phys_le pb h := polyDecFromPbPoolPhys_le pb (Or.inr h)
  decFromPb_slots_le pb h := polyDecFromPbPoolSlots_le pb (Or.inr h)
  encIntoPb_phys_le := polyEncIntoPbPoolPhys_le
  encIntoPb_slots_le := polyEncIntoPbPoolSlots_le
  decIntoPb_phys_le := polyDecIntoPbPoolPhys_le
  decIntoPb_slots_le := polyDecIntoPbPoolSlots_le

/-! ## 3. Top-Level `.gib2` Pooled Entrypoints (`32 MiB` Decode & `64 MiB` Recv) -/

/-- Pooled `.gib2` `spqr::decode_state` contract (`32 MiB = SPQR_DECODE_POOL_PHYS`,
`4,096 = SPQR_DECODE_POOL_SLOTS`) under `TopStateTight F K stateBs`. -/
theorem spqr_decode_state_pool_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (sib : SpqrPooledSiblingDeps env shaInv) (hsib : SpqrSiblingBudgetsOk F K sib)
    (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (stateBs : List (BitVec 8))
    (pa sa stackNeed : Nat) (htight : TopStateTight F K stateBs)
    (hstack : sib.decodeSN ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec env.mGib2.Heap env.mGib2.Block vecPtr sretPtr dq stateBs
        pa sa SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS stackNeed) := by
  intro rb cap hsp hcap
  dsimp only [spqrDecodeStateSpec, SpqrPoolEnv.mGib2_heap, SpqrPoolEnv.mGib2_block]
  let rest0 := ptsToUninit sretPtr 0x160 ∗
    SpqrByteVecOwn (MallocngBlock γ) vecPtr dq stateBs ∗ MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = vecPtr ∧ rb.x8 = sretPtr ∧
        vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        stateBs.length < 2 ^ 62 ∧
        SPQR_DECODE_POOL_PHYS ≤ pa ∧ SPQR_DECODE_POOL_SLOTS ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest0))
    (by dsimp only [rest0]; sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx8, hv24, hv_al, hsr160, hsr_al, hlen62, hpa, hsa⟩ => ?_
  have henter := enter_spqrSharedPool env (physAvail := pa) (slotsAvail := sa)
    (paFloor := pa - SPQR_DECODE_POOL_PHYS) (saFloor := sa - SPQR_DECODE_POOL_SLOTS)
    (pa := SPQR_DECODE_MARGINAL_PHYS) (sa := SPQR_DECODE_MARGINAL_SLOTS)
    (by unfold DESER_WARMUP_PHYS SPQR_DECODE_POOL_PHYS SPQR_DECODE_MARGINAL_PHYS at *; omega)
    (by unfold SPQR_DECODE_POOL_SLOTS SPQR_DECODE_MARGINAL_SLOTS at *; omega)
  refine Reaches.mono_pre
    (P' := (∃ₛ gid0 ma0 m0 : Nat,
        (env.mShared gid0 ma0 m0 (pa - SPQR_DECODE_POOL_PHYS) (sa - SPQR_DECODE_POOL_SLOTS)).Heap
          SPQR_DECODE_MARGINAL_PHYS SPQR_DECODE_MARGINAL_SLOTS) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn (MallocngBlock γ) vecPtr dq stateBs))
    (by dsimp only [rest0]; sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let paFloor := pa - SPQR_DECODE_POOL_PHYS
  let saFloor := sa - SPQR_DECODE_POOL_SLOTS
  have hp_need : sib.decodePhys stateBs ≤ SPQR_DECODE_MARGINAL_PHYS :=
    Nat.le_trans (hsib.decode_phys_le stateBs htight) (by decide)
  have hs_need : sib.decodeSlots stateBs ≤ SPQR_DECODE_MARGINAL_SLOTS :=
    Nat.le_trans (hsib.decode_slots_le stateBs htight) (by decide)
  have hcall := sib.decode_state_shared_ok gid0 ma0 m0 paFloor saFloor vecPtr sretPtr dq stateBs
    SPQR_DECODE_MARGINAL_PHYS SPQR_DECODE_MARGINAL_SLOTS rb cap hsp (Nat.le_trans hstack hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · dsimp only [spqrDecodeStateSpec, SpqrPoolEnv.mGib2_heap, SpqrPoolEnv.mGib2_block]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => pure_sepConj_elim_left fun _ => ?_
    have hexit := exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    refine pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ ?_
    sep_rw [hexit]; sep_perm
  · dsimp only [spqrDecodeStateSpec]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left
          ⟨hx0, hx8, hv24, hv_al, hsr160, hsr_al, hlen62, hp_need, hs_need⟩ Entails.rfl))))
    sep_perm

/-- Budget-monotonicity corollary for `spqr_decode_state_pool_sym_ok` at any
`physNeed ≥ SPQR_DECODE_POOL_PHYS` and `slotsNeed ≥ SPQR_DECODE_POOL_SLOTS`. -/
theorem spqr_decode_state_pool_mono_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (sib : SpqrPooledSiblingDeps env shaInv) (hsib : SpqrSiblingBudgetsOk F K sib)
    (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (stateBs : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) (htight : TopStateTight F K stateBs)
    (hphys : SPQR_DECODE_POOL_PHYS ≤ physNeed) (hslots : SPQR_DECODE_POOL_SLOTS ≤ slotsNeed)
    (hstack : sib.decodeSN ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec env.mGib2.Heap env.mGib2.Block vecPtr sretPtr dq stateBs
        pa sa physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := spqrDecodeStateSpec env.mGib2.Heap env.mGib2.Block vecPtr sretPtr dq stateBs
      pa sa SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS stackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (spqr_decode_state_pool_sym_ok F K env sib hsib vecPtr sretPtr dq stateBs pa sa stackNeed
      htight hstack)
  · dsimp only [spqrDecodeStateSpec]
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨h0, h1, h2, h3, h4, h5, h6, Nat.le_trans hphys hp, Nat.le_trans hslots hs⟩ Entails.rfl
  · dsimp only [spqrDecodeStateSpec]
    refine sepExists_elim fun pa' => sepExists_elim fun sa' => pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-- Pooled `.gib2` `spqr::recv` contract (`64 MiB = SPQR_RECV_POOL_PHYS`,
`16,384 = SPQR_RECV_POOL_SLOTS`) under `TopStateTight F K stateBs`. -/
theorem spqr_recv_pool_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (htight : TopStateTight F K stateBs) (hsib : SpqrSiblingBudgetsOk F K sib)
    (hfmt_phys : ext.fmtPhys ≤ 1081344) (hfmt_slots : ext.fmtSlots ≤ 128)
    (hrecv_phys : ∀ gid0 ma0 m0 paFloor saFloor st, BOkTight st →
      spqrStatesRecvPhysNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 18000000)
    (hrecv_slots : ∀ gid0 ma0 m0 paFloor saFloor st, BOkTight st →
      spqrStatesRecvSlotsNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 6000)
    (hstack : ∀ gid0 ma0 m0 paFloor saFloor,
      recvStackNeed (mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove
        gid0 ma0 m0 paFloor saFloor) ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec F K env.mGib2.Heap env.mGib2.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg
        stateBs msgBs (SpqrOnceStorageInv pl ∗ shaInv) (SpqrOnceStorageInv pl ∗ shaInv)
        pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS stackNeed) :=
  spqr_recv_topStateTight_sharedOnce_ok F K env hpl hctx hro hlog sib ext hmemset hmemmove
    stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs pa sa stackNeed
    htight hsib hfmt_phys hfmt_slots hrecv_phys hrecv_slots hstack

/-- Pooled `.gib2` `Cli.ExtDepsProtocol3.spqrRecvSpec` contract (`64 MiB = SPQR_RECV_POOL_PHYS`,
`16,384 = SPQR_RECV_POOL_SLOTS`, `stateValid := TopStateTight F K`). -/
theorem spqr_recv_cli_pool_sym_ok (F : ShaCompress) (K : MlKem)
    (recvTerminates : List (BitVec 8) → List (BitVec 8) → Prop)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (pa sa stackNeed : Nat) (hsib : SpqrSiblingBudgetsOk F K sib)
    (hfmt_phys : ext.fmtPhys ≤ 1081344) (hfmt_slots : ext.fmtSlots ≤ 128)
    (hrecv_phys : ∀ gid0 ma0 m0 paFloor saFloor st, BOkTight st →
      spqrStatesRecvPhysNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 18000000)
    (hrecv_slots : ∀ gid0 ma0 m0 paFloor saFloor st, BOkTight st →
      spqrStatesRecvSlotsNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 6000)
    (hstack : ∀ gid0 ma0 m0 paFloor saFloor,
      recvStackNeed (mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove
        gid0 ma0 m0 paFloor saFloor) ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (Cli.ExtDepsProtocol3.spqrRecvSpec F K (TopStateTight F K) recvTerminates
        env.mGib2.Heap env.mGib2.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs
        (SpqrOnceStorageInv pl ∗ shaInv) (SpqrOnceStorageInv pl ∗ shaInv)
        pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS stackNeed) :=
  spqr_recv_cli_topStateTight_sharedOnce_ok F K recvTerminates env hpl hctx hro hlog sib ext
    hmemset hmemmove stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs pa sa stackNeed
    hsib hfmt_phys hfmt_slots hrecv_phys hrecv_slots hstack

/-- Budget-monotonicity corollary for `spqr_recv_cli_pool_sym_ok` at any
`physNeed ≥ SPQR_RECV_POOL_PHYS` and `slotsNeed ≥ SPQR_RECV_POOL_SLOTS`
(in particular `96 MiB = 100,663,296` B and `32,768` slots). -/
theorem spqr_recv_cli_pool_mono_sym_ok (F : ShaCompress) (K : MlKem)
    (recvTerminates : List (BitVec 8) → List (BitVec 8) → Prop)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (pa sa physNeed slotsNeed stackNeed : Nat)
    (hsib : SpqrSiblingBudgetsOk F K sib)
    (hphys : SPQR_RECV_POOL_PHYS ≤ physNeed) (hslots : SPQR_RECV_POOL_SLOTS ≤ slotsNeed)
    (hfmt_phys : ext.fmtPhys ≤ 1081344) (hfmt_slots : ext.fmtSlots ≤ 128)
    (hrecv_phys : ∀ gid0 ma0 m0 paFloor saFloor st, BOkTight st →
      spqrStatesRecvPhysNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 18000000)
    (hrecv_slots : ∀ gid0 ma0 m0 paFloor saFloor st, BOkTight st →
      spqrStatesRecvSlotsNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 6000)
    (hstack : ∀ gid0 ma0 m0 paFloor saFloor,
      recvStackNeed (mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove
        gid0 ma0 m0 paFloor saFloor) ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (Cli.ExtDepsProtocol3.spqrRecvSpec F K (TopStateTight F K) recvTerminates
        env.mGib2.Heap env.mGib2.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs
        (SpqrOnceStorageInv pl ∗ shaInv) (SpqrOnceStorageInv pl ∗ shaInv)
        pa sa physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := Cli.ExtDepsProtocol3.spqrRecvSpec F K (TopStateTight F K) recvTerminates
      env.mGib2.Heap env.mGib2.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs
      (SpqrOnceStorageInv pl ∗ shaInv) (SpqrOnceStorageInv pl ∗ shaInv)
      pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS stackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (spqr_recv_cli_pool_sym_ok F K recvTerminates env hpl hctx hro hlog sib ext hmemset hmemmove
      stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs pa sa stackNeed
      hsib hfmt_phys hfmt_slots hrecv_phys hrecv_slots hstack)
  · dsimp only [Cli.ExtDepsProtocol3.spqrRecvSpec]
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, Nat.le_trans hphys hp, Nat.le_trans hslots hs⟩ Entails.rfl
  · dsimp only [Cli.ExtDepsProtocol3.spqrRecvSpec]
    refine sepExists_elim fun pa' => sepExists_elim fun sa' => pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

end LibsignalBinary.Proofs.Spqr.PoolAlloc
