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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLen
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateEntry
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Top-Level Contract (`ProtoEncodeState`)

Proves the `0-sorry` `AbiCallOk` contract `pq_ratchet_state_encode_to_vec_atom_ok` matching
`ProtoCodecDefs.pqRatchetEncodeToVecSpec` for `pqRatchetEncodeToVecAtom` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeState

open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom ProtoEncodePlacement ProtoEncodeCodeCtx
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLen (
  enc_len_epoch_ok enc_len_chain_ok
  enc_len_ch_header_sent_ok enc_len_ch_ct1_sampled_ok enc_len_v1_state_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (ctx_encoded_len_of_encode)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  ProtoEncodeCompositeLenDeps StateEncEnv
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateEntry (
  pq_ratchet_encode_to_vec_of_v1_6cc_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1 (state_v1_6cc_ok)

export LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
  pqRatchetEncodePhysNeed_le_reserveStepPhys pqRatchetEncodeSlotsNeed_le_32
)

private theorem mk_composite_len_deps {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ProtoEncodeCompositeLenDeps onExit pl ctx where
  enc_len_epoch block selfPtr dq ep :=
    enc_len_epoch_ok block selfPtr dq ep (ctx_encoded_len_of_encode hctx)
  enc_len_chain block selfPtr dq ch :=
    enc_len_chain_ok block selfPtr dq ch hpl (ctx_encoded_len_of_encode hctx)
  enc_len_ch_header_sent block selfPtr dq v :=
    enc_len_ch_header_sent_ok block selfPtr dq v hpl (ctx_encoded_len_of_encode hctx)
  enc_len_ch_ct1_sampled block selfPtr dq v :=
    enc_len_ch_ct1_sampled_ok block selfPtr dq v hpl (ctx_encoded_len_of_encode hctx)
  enc_len_v1_state block selfPtr dq pb :=
    enc_len_v1_state_ok block selfPtr dq pb hpl (ctx_encoded_len_of_encode hctx)

/-- Top-level `AbiCallOk` contract for `<PqRatchetState as prost::Message>::encode_to_vec`
(`pqRatchetEncodeToVecAtom`), producing `Proto.encodeState st` in a freshly allocated `Vec<u8>`. -/
theorem pq_ratchet_state_encode_to_vec_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outVecPtr selfPtr : BitVec 64)
    (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail allocStackNeed physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtoEncodePlacement pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hmax : (encodeState st).length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys : pqRatchetEncodePhysNeed st ≤ physNeed := by omega)
    (hslots : pqRatchetEncodeSlotsNeed st ≤ slotsNeed := by omega)
    (hstack : pqRatchetEncodeStackNeed allocStackNeed ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let env : StateEncEnv onExit pl ctx :=
    ⟨hpl, hctx, hsym_memcpy, hmemcpy, mk_composite_len_deps hpl hctx⟩
  exact pq_ratchet_encode_to_vec_of_v1_6cc_ok env m outVecPtr selfPtr dq st
    physAvail slotsAvail allocStackNeed physNeed slotsNeed stackNeed
    hshim halloc hmax
    (state_v1_6cc_ok (block := m.Block) env selfPtr outVecPtr dq (encodeState st).length)
    hphys hslots hstack

end LibsignalBinary.Proofs.Spqr.ProtoEncodeState
