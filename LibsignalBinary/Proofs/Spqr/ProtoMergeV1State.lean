/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEncBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedBBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKUBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCRBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedESCRBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedNHRBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHRBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSInner -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedC2SBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKU
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKS
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHS
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCR
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedESCR
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedNHR
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHR
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCS
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCS
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCA
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedC2S
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA1
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA2
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA3
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA4
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesB1
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesB2
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesC1
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesC2
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesC3
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Loop

/-!
# SPQR v1.6.0 `V1State` `prost::encoding::message::merge` Top-Level Proof (`ProtoMergeV1State`)

Assembles all 11 jump-table arms (`v1_branch_tag1..11`) and the 11 `v1_state::chunked::*`
`message::merge` contracts into the top-level `0-sorry` `AbiCallOk` theorem `merge_v1_state_atom_ok`
(`depth = 100`, `maxStack = 4`) for `mergeV1StateAtom` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1State

open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails sepConj_elim_left sepConj_elim_right)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType)
open LibsignalBinary.Generated.Spqr (
  cst8_off48Atom cst16_off0Atom cst16_off10Atom cst16_off20Atom cst16_off30Atom
  cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  PolynomialEncoderPBOwn UnchunkedCt1SentEkReceivedPBOwn
  ChunkedHeaderSentPBOwn ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn
  ChunkedNoHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeAuthenticatorAtom mergePolyDecoderAtom mergePolyEncoderAtom
  mergeUnchunkedEkSentCt1ReceivedAtom mergeUnchunkedCt1SentAtom
  mergeChunkedKeysUnsampledAtom mergeChunkedKeysSampledAtom mergeChunkedHeaderSentAtom
  mergeChunkedCt1ReceivedAtom mergeChunkedEkSentCt1ReceivedAtom mergeChunkedNoHeaderReceivedAtom
  mergeChunkedHeaderReceivedAtom mergeChunkedCt1SampledAtom mergeChunkedEkRecvCt1SampledAtom
  mergeChunkedCt1AcknowledgedAtom mergeChunkedCt2SampledAtom
  mergeV1StateAtom mergeV1StateJtAtom
  dropOptInnerStateAtom dropPolyEncoderPbAtom dropChunkedHeaderSentPbAtom
  dropChunkedCt1ReceivedPbAtom dropChunkedHeaderReceivedPbAtom dropChunkedNoHeaderReceivedPbAtom
  dropChunkedEkSentCt1ReceivedPbAtom dropUnchunkedCt1SentEkReceivedPbAtom
  mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (v1StateStepCanon spqrProtoCodecDepsToU)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (v1StateCallOffs V1MergeDepsU)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDecBase (polyDecoderCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEncBase (polyEncoderCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedABase (unchunkedEkSentCt1ReceivedCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedBBase (unchunkedCt1SentCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKUBase (chunkedKeysUnsampledCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKSBase (chunkedKeysSampledCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHSBase (chunkedHeaderSentCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCRBase (chunkedCt1ReceivedCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedESCRBase (chunkedEkSentCt1ReceivedCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedNHRBase (chunkedNoHeaderReceivedCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHRBase (chunkedHeaderReceivedCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSInner (chunkedCt1SampledCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSBase (chunkedEkRecvCt1SampledCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCABase (chunkedCt1AcknowledgedCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedC2SBase (chunkedCt2SampledCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKU (merge_chunked_keys_unsampled_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKS (merge_chunked_keys_sampled_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHS (merge_chunked_header_sent_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCR (merge_chunked_ct1_received_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedESCR (merge_chunked_ek_sent_ct1_received_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedNHR (merge_chunked_no_header_received_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHR (merge_chunked_header_received_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCS (merge_chunked_ct1_sampled_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCS (merge_chunked_ek_received_ct1_sampled_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCA (merge_chunked_ct1_acknowledged_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedC2S (merge_chunked_ct2_sampled_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA1 (v1_branch_tag1)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA2 (v1_branch_tag10)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA3 (v1_branch_tag3)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA4 (v1_branch_tag5)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesB1 (v1_branch_tag4 v1_branch_tag8)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesB2 (v1_branch_tag2 v1_branch_tag6)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesC1 (v1_branch_tag7)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesC2 (v1_branch_tag9)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesC3 (v1_branch_tag11)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Loop (V1Branches merge_v1_state_deps_u_ok)

export LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (merge_v1_vec_le)

/-! ## 1. Placement, Local Code/Jump-Table Context, Cross-Module `.rodata`, & Drop Glue Bundles -/

/-- No-veneer invariants across `mergeV1StateAtom` and all 16 transitive `SpqrAtoms` merge callees. -/
structure ProtoMergeV1Placement (pl : LinkPlacement) : Prop where
  ven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs := by decide
  ven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs := by decide
  ven_pe : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs := by decide
  ven_uc_escr : AtomNoVeneers pl mergeUnchunkedEkSentCt1ReceivedAtom.id
    unchunkedEkSentCt1ReceivedCallOffs := by decide
  ven_uc_cs : AtomNoVeneers pl mergeUnchunkedCt1SentAtom.id unchunkedCt1SentCallOffs := by decide
  ven_ku : AtomNoVeneers pl mergeChunkedKeysUnsampledAtom.id chunkedKeysUnsampledCallOffs := by decide
  ven_ks : AtomNoVeneers pl mergeChunkedKeysSampledAtom.id chunkedKeysSampledCallOffs := by decide
  ven_hs : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs := by decide
  ven_cr : AtomNoVeneers pl mergeChunkedCt1ReceivedAtom.id chunkedCt1ReceivedCallOffs := by decide
  ven_escr : AtomNoVeneers pl mergeChunkedEkSentCt1ReceivedAtom.id
    chunkedEkSentCt1ReceivedCallOffs := by decide
  ven_nhr : AtomNoVeneers pl mergeChunkedNoHeaderReceivedAtom.id
    chunkedNoHeaderReceivedCallOffs := by decide
  ven_hr : AtomNoVeneers pl mergeChunkedHeaderReceivedAtom.id chunkedHeaderReceivedCallOffs := by decide
  ven_cs : AtomNoVeneers pl mergeChunkedCt1SampledAtom.id chunkedCt1SampledCallOffs := by decide
  ven_ercs : AtomNoVeneers pl mergeChunkedEkRecvCt1SampledAtom.id
    chunkedEkRecvCt1SampledCallOffs := by decide
  ven_ca : AtomNoVeneers pl mergeChunkedCt1AcknowledgedAtom.id chunkedCt1AcknowledgedCallOffs := by decide
  ven_c2s : AtomNoVeneers pl mergeChunkedCt2SampledAtom.id chunkedCt2SampledCallOffs := by decide
  ven_v1 : AtomNoVeneers pl mergeV1StateAtom.id v1StateCallOffs := by decide

/-- Persistent `SpqrAtoms` code + local jump-table `.rodata` bundle for `V1State::merge`. -/
@[expose] def ProtoMergeV1CodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded mergeAuthenticatorAtom pl ∗
  CodeAtomLoaded mergePolyDecoderAtom pl ∗
  CodeAtomLoaded mergePolyEncoderAtom pl ∗
  CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl ∗
  CodeAtomLoaded mergeUnchunkedCt1SentAtom pl ∗
  CodeAtomLoaded mergeChunkedKeysUnsampledAtom pl ∗
  CodeAtomLoaded mergeChunkedKeysSampledAtom pl ∗
  CodeAtomLoaded mergeChunkedHeaderSentAtom pl ∗
  CodeAtomLoaded mergeChunkedCt1ReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedEkSentCt1ReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedHeaderReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedCt1SampledAtom pl ∗
  CodeAtomLoaded mergeChunkedEkRecvCt1SampledAtom pl ∗
  CodeAtomLoaded mergeChunkedCt1AcknowledgedAtom pl ∗
  CodeAtomLoaded mergeChunkedCt2SampledAtom pl ∗
  CodeAtomLoaded mergeV1StateAtom pl ∗
  RODataAtomLoaded mergeV1StateJtAtom pl

instance instSepPersistentProtoMergeV1CodeCtx (pl : LinkPlacement) :
    SepPersistent (ProtoMergeV1CodeCtx pl) := by
  unfold ProtoMergeV1CodeCtx; infer_instance

/-- Cross-module `SHF_MERGE` `.rodata` hypotheses used by `V1State`'s nested `chunked::*` callees. -/
structure ProtoMergeV1CrossROData (pl : LinkPlacement) (ctx : SepProp) : Prop where
  h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl
  h_ro_cst16_0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl
  h_ro_cst16_10 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl
  h_ro_cst16_20 : ctx ⊢ RODataAtomLoaded cst16_off20Atom pl
  h_ro_cst16_30 : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl
  h_ro_cst16_40 : ctx ⊢ RODataAtomLoaded cst16_off40Atom pl
  h_ro_cst16_50 : ctx ⊢ RODataAtomLoaded cst16_off50Atom pl
  h_ro_cst16_60 : ctx ⊢ RODataAtomLoaded cst16_off60Atom pl
  h_ro_cst16_70 : ctx ⊢ RODataAtomLoaded cst16_off70Atom pl

/-- Parameterized `drop_glue` `AbiCallOk` contracts called when overwriting existing `oneof` variants. -/
structure ProtoMergeV1DropDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Prop where
  drop_opt_inner_ok : ∀ (ptr : BitVec 64) (v : V1State) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropOptInnerStateAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full v) pa sa dropInnerStack)
  drop_poly_enc_ok : ∀ (ptr : BitVec 64) (enc : PolynomialEncoder) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropPolyEncoderPbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x38 (PolynomialEncoderPBOwn m.Block ptr .full enc) pa sa dropPolyEncStack)
  drop_chunked_hs_ok : ∀ (ptr : BitVec 64) (v : V1State.Chunked.HeaderSent) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedHeaderSentPbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0xb0 (ChunkedHeaderSentPBOwn m.Block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_cr_ok : ∀ (ptr : BitVec 64) (v : V1State.Chunked.Ct1Received) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedCt1ReceivedPbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0xa0 (ChunkedCt1ReceivedPBOwn m.Block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_hr_ok : ∀ (ptr : BitVec 64) (v : V1State.Chunked.HeaderReceived) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedHeaderReceivedPbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x78 (ChunkedHeaderReceivedPBOwn m.Block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_nhr_ok : ∀ (ptr : BitVec 64) (v : V1State.Chunked.NoHeaderReceived) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedNoHeaderReceivedPbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x60 (ChunkedNoHeaderReceivedPBOwn m.Block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_escr_ok : ∀ (ptr : BitVec 64) (v : V1State.Chunked.EkSentCt1Received) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedEkSentCt1ReceivedPbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x90 (ChunkedEkSentCt1ReceivedPBOwn m.Block ptr .full v) pa sa dropChunkedStack)
  drop_unchunked_cser_ok : ∀ (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropUnchunkedCt1SentEkReceivedPbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x80 (UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u) pa sa dropChunkedStack)

/-- Unified `drop_glue` `AbiCallOk` contracts for `V1State::merge`. At `.canon`, only
`drop_opt_inner_ok` is called (on the `none` initial state); all error-path drop hooks are
guarded by `mode = .linear`. -/
structure ProtoMergeV1DropDepsU (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mode : BudgetMode) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Prop where
  h_canon_dropInner : mode = .canon → dropInnerStack ≤ 5600
  drop_opt_inner_ok : ∀ (ptr : BitVec 64) (v : V1State) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropOptInnerStateAtom.id) ctx
      (dropGlueSpec heap ptr 0xe0 (V1StatePBOwn block ptr .full v) pa sa dropInnerStack)
  drop_poly_enc_ok : mode = .linear → ∀ (ptr : BitVec 64) (enc : PolynomialEncoder) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropPolyEncoderPbAtom.id) ctx
      (dropGlueSpec heap ptr 0x38 (PolynomialEncoderPBOwn block ptr .full enc) pa sa dropPolyEncStack)
  drop_chunked_hs_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State.Chunked.HeaderSent) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedHeaderSentPbAtom.id) ctx
      (dropGlueSpec heap ptr 0xb0 (ChunkedHeaderSentPBOwn block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_cr_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State.Chunked.Ct1Received) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedCt1ReceivedPbAtom.id) ctx
      (dropGlueSpec heap ptr 0xa0 (ChunkedCt1ReceivedPBOwn block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_hr_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State.Chunked.HeaderReceived) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedHeaderReceivedPbAtom.id) ctx
      (dropGlueSpec heap ptr 0x78 (ChunkedHeaderReceivedPBOwn block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_nhr_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State.Chunked.NoHeaderReceived) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedNoHeaderReceivedPbAtom.id) ctx
      (dropGlueSpec heap ptr 0x60 (ChunkedNoHeaderReceivedPBOwn block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_escr_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State.Chunked.EkSentCt1Received) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedEkSentCt1ReceivedPbAtom.id) ctx
      (dropGlueSpec heap ptr 0x90 (ChunkedEkSentCt1ReceivedPBOwn block ptr .full v) pa sa dropChunkedStack)
  drop_unchunked_cser_ok : mode = .linear → ∀ (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropUnchunkedCt1SentEkReceivedPbAtom.id) ctx
      (dropGlueSpec heap ptr 0x80 (UnchunkedCt1SentEkReceivedPBOwn block ptr .full u) pa sa dropChunkedStack)

/-- Stack budget required by `mergeV1StateAtom` (`0x330` frame + callee max). -/
@[expose] def v1MergeStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (codec : SpqrProtoCodecDeps onExit pl ctx m)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Nat :=
  0x330 + Nat.max (codec.levelStackNeed 2)
    (Nat.max dropInnerStack (Nat.max dropPolyEncStack dropChunkedStack))

/-- Unified stack budget required by `mergeV1StateAtom` (`6416` at `.canon`, `v1MergeStackNeed` at `.linear`). -/
@[expose] def v1MergeStackNeedU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Nat :=
  0x330 + match mode with
    | .linear => Nat.max (codec.levelStackNeed 2)
        (Nat.max dropInnerStack (Nat.max dropPolyEncStack dropChunkedStack))
    | .canon => 5600

private theorem growVec_min_of_codec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (codec : SpqrProtoCodecDeps onExit pl ctx m) :
    1081344 ≤ codec.growVecPhys ∧ 36 ≤ codec.growVecSlots :=
  ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
   Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩

/-! ## 2. Unified & Legacy Top-Level `AbiCallOk` Theorems -/

/-- Verified unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<V1State>`
(`mergeV1StateAtom`, `depth = 100`, `maxStack = 4`). -/
theorem merge_v1_state_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtoMergeV1Placement pl)
    (hctx : ctx ⊢ ProtoMergeV1CodeCtx pl)
    (hro : ProtoMergeV1CrossROData pl ctx)
    (hdrops : ProtoMergeV1DropDepsU onExit pl ctx mode heap block
      dropInnerStack dropPolyEncStack dropChunkedStack)
    (hbs_max : bs.length ≤ codec.maxWireLen)
    (hvec_init : v1MaxVecLen msg + bs.length ≤ codec.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ codec.growVecPhys ∧ 36 ≤ codec.growVecSlots)
    (hcan : mode = .canon →
      (mergeMsgCanon V1State.mergeField v1StateStepCanon wt () msg bs 100).isSome = true) :
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeUnifiedSpec V1StatePBOwn V1StatePBOwn V1State.mergeField
        heap block wt 100 4 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.mergeField v1StateStepCanon codec.stepPhys codec.errPhys 4 wt () msg bs 100)
        (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon codec.stepSlots codec.errSlots 4 wt () msg bs 100)
        (v1MergeStackNeedU codec dropInnerStack dropPolyEncStack dropChunkedStack)) := by
  have c_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_pe : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_uc_escr : ctx ⊢ CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_uc_cs : ctx ⊢ CodeAtomLoaded mergeUnchunkedCt1SentAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_ku : ctx ⊢ CodeAtomLoaded mergeChunkedKeysUnsampledAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_ks : ctx ⊢ CodeAtomLoaded mergeChunkedKeysSampledAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_hs : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderSentAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_cr : ctx ⊢ CodeAtomLoaded mergeChunkedCt1ReceivedAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_escr : ctx ⊢ CodeAtomLoaded mergeChunkedEkSentCt1ReceivedAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_nhr : ctx ⊢ CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_hr : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderReceivedAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_cs : ctx ⊢ CodeAtomLoaded mergeChunkedCt1SampledAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_ercs : ctx ⊢ CodeAtomLoaded mergeChunkedEkRecvCt1SampledAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_ca : ctx ⊢ CodeAtomLoaded mergeChunkedCt1AcknowledgedAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_c2s : ctx ⊢ CodeAtomLoaded mergeChunkedCt2SampledAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_v1 : ctx ⊢ CodeAtomLoaded mergeV1StateAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  have c_jt : ctx ⊢ RODataAtomLoaded mergeV1StateJtAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoMergeV1CodeCtx; sep_cancel
  let deps : V1MergeDepsU onExit pl ctx mode heap block :=
    { codec := codec
      dropInnerStack := dropInnerStack
      dropPolyEncStack := dropPolyEncStack
      dropChunkedStack := dropChunkedStack
      h_canon_dropInner := hdrops.h_canon_dropInner
      h_code_v1 := c_v1
      h_ro_jt := c_jt
      h_ven_v1 := hpl.ven_v1
      drop_opt_inner_ok := hdrops.drop_opt_inner_ok
      drop_poly_enc_ok := hdrops.drop_poly_enc_ok
      drop_chunked_hs_ok := hdrops.drop_chunked_hs_ok
      drop_chunked_cr_ok := hdrops.drop_chunked_cr_ok
      drop_chunked_hr_ok := hdrops.drop_chunked_hr_ok
      drop_chunked_nhr_ok := hdrops.drop_chunked_nhr_ok
      drop_chunked_escr_ok := hdrops.drop_chunked_escr_ok
      drop_unchunked_cser_ok := hdrops.drop_unchunked_cser_ok
      merge_ku_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hc =>
        merge_chunked_keys_unsampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hc
          c_ku c_auth hro.h_ro_cst8_48 hpl.ven_ku hpl.ven_auth
      merge_ks_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_keys_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          c_ks c_pe c_auth hro.h_ro_cst16_30 hro.h_ro_cst8_48 hpl.ven_ks hpl.ven_pe hpl.ven_auth
      merge_hs_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_header_sent_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          c_hs c_pe c_pd c_auth hro.h_ro_cst16_10 hro.h_ro_cst8_48
          hpl.ven_hs hpl.ven_pe hpl.ven_pd hpl.ven_auth
      merge_cr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct1_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          c_cr c_uc_escr c_pe c_auth hro.h_ro_cst16_20 hro.h_ro_cst8_48
          hpl.ven_cr hpl.ven_uc_escr hpl.ven_pe hpl.ven_auth
      merge_escr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ek_sent_ct1_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          c_escr c_uc_escr c_pd c_auth hro.h_ro_cst16_60 hro.h_ro_cst8_48
          hpl.ven_escr hpl.ven_uc_escr hpl.ven_pd hpl.ven_auth
      merge_nhr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_no_header_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          c_nhr c_pd c_auth hro.h_ro_cst8_48 hpl.ven_nhr hpl.ven_pd hpl.ven_auth
      merge_hr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_header_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          c_hr c_pd c_auth hro.h_ro_cst16_40 hro.h_ro_cst8_48 hpl.ven_hr hpl.ven_pd hpl.ven_auth
      merge_cs_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct1_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          c_cs c_uc_cs c_pe c_pd c_auth hro.h_ro_cst16_0 hro.h_ro_cst8_48
          hpl.ven_cs hpl.ven_uc_cs hpl.ven_pe hpl.ven_pd hpl.ven_auth
      merge_ercs_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ek_received_ct1_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          c_ercs c_pe c_auth hro.h_ro_cst16_70 hro.h_ro_cst8_48 hpl.ven_ercs hpl.ven_pe hpl.ven_auth
      merge_ca_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct1_acknowledged_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          c_ca c_uc_cs c_pd c_auth hro.h_ro_cst16_50 hro.h_ro_cst8_48
          hpl.ven_ca hpl.ven_uc_cs hpl.ven_pd hpl.ven_auth
      merge_c2s_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct2_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          c_c2s c_pe c_auth hro.h_ro_cst8_48 hpl.ven_c2s hpl.ven_pe hpl.ven_auth }
  have brs : V1Branches deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail :=
    { tag1 := v1_branch_tag1 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      tag2 := v1_branch_tag2 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      tag3 := v1_branch_tag3 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      tag4 := v1_branch_tag4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      tag5 := v1_branch_tag5 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      tag6 := v1_branch_tag6 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      tag7 := v1_branch_tag7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      tag8 := v1_branch_tag8 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      tag9 := v1_branch_tag9 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      tag10 := v1_branch_tag10 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      tag11 := v1_branch_tag11 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail }
  have hst : deps.stackNeedU = v1MergeStackNeedU codec dropInnerStack dropPolyEncStack dropChunkedStack := by
    cases mode <;> rfl
  rw [← hst]
  exact merge_v1_state_deps_u_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
    brs wt hbs_max hvec_init hcan

/-- Verified `0-sorry` `AbiCallOk` contract matching `prostMessageMergeSpec` for
`prost::encoding::message::merge<V1State>` (`mergeV1StateAtom`, `depth = 100`, `maxStack = 4`). -/
theorem merge_v1_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (codec : SpqrProtoCodecDeps onExit pl ctx m)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtoMergeV1Placement pl)
    (hctx : ctx ⊢ ProtoMergeV1CodeCtx pl)
    (hro : ProtoMergeV1CrossROData pl ctx)
    (hdrops : ProtoMergeV1DropDeps onExit pl ctx m dropInnerStack dropPolyEncStack dropChunkedStack)
    (hbs_max : bs.length ≤ codec.maxWireLen)
    (hvec_init : v1MaxVecLen msg + bs.length ≤ codec.maxVecCap) :
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeSpec V1StatePBOwn V1State.mergeField
        m.Heap m.Block wt 100 4 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed V1State.mergeField codec.stepPhys codec.errPhys 4 wt msg bs 100)
        (mergeSlotsNeed V1State.mergeField codec.stepSlots codec.errSlots 4 wt msg bs 100)
        (v1MergeStackNeed codec dropInnerStack dropPolyEncStack dropChunkedStack)) := by
  exact merge_v1_state_unified_atom_ok (spqrProtoCodecDepsToU codec)
    dropInnerStack dropPolyEncStack dropChunkedStack wt msgPtr bufPtrPtr slicePtr dataPtr dq
    msg bs physAvail slotsAvail hpl hctx hro
    { h_canon_dropInner := fun h => nomatch h
      drop_opt_inner_ok := hdrops.drop_opt_inner_ok
      drop_poly_enc_ok := fun _ => hdrops.drop_poly_enc_ok
      drop_chunked_hs_ok := fun _ => hdrops.drop_chunked_hs_ok
      drop_chunked_cr_ok := fun _ => hdrops.drop_chunked_cr_ok
      drop_chunked_hr_ok := fun _ => hdrops.drop_chunked_hr_ok
      drop_chunked_nhr_ok := fun _ => hdrops.drop_chunked_nhr_ok
      drop_chunked_escr_ok := fun _ => hdrops.drop_chunked_escr_ok
      drop_unchunked_cser_ok := fun _ => hdrops.drop_unchunked_cser_ok }
    hbs_max hvec_init (fun _ => growVec_min_of_codec codec) (fun h => nomatch h)

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1State
