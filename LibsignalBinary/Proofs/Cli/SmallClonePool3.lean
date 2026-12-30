/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.SmallClonePool2

/-! # Amortized Handshake `<session_structure::Chain as Clone>::clone` (`Cli.SmallClonePool3`) — COMDAT-twin transport of `SmallClonePool2` -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SmallClonePool3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.RustStd (rustAllocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Cli.RatchetDefs (chainCloneAtom
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeChainCloneAtom hrm_ctx_chain_clone
  hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ProtoChainCloneBounded)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (rdlAllocAmortizedSpec)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (amortized_chain_clone_raw_ok)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap codeAtomLoaded_of_checkTwin)
open scoped LibsignalBinary.Proofs.Common.RflKernel

@[expose] def amortizedProtoChainCloneSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 208 + allocStackNeed
    pre := fun rb =>
      ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
        ProtoChainCloneBounded ch ∧ amortizedProtoChainClonePhys ch ≤ physAvail ∧
        amortizedProtoChainCloneSlots ch ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    post := fun _ _ =>
      ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
      heap (physAvail - amortizedProtoChainClonePhys ch) (slotsAvail - amortizedProtoChainCloneSlots ch) }

#derive_abi_frames amortizedProtoChainCloneSpec

private def chainCloneRemap : PlRemap :=
  { atoms := [(chainCloneAtom.id, .atom handshakeChainCloneAtom.id 0)] }

theorem amortized_handshake_chain_clone_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap pa0 sa0 ⊢ heap pa' sa') (halloc_am : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocAmortizedSpec heap block pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx (amortizedProtoChainCloneSpec heap block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed) := by
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt
  have hmem := fun bs => hrm_memcpy_uninit_ok (onExit := onExit) (pl := pl) dq bs hpl hctx
  have hraw := amortized_chain_clone_raw_ok (pl := chainCloneRemap.apply pl) heap block allocStackNeed srcBlock
    sretPtr srcPtr dq ch physAvail slotsAvail
    (Entails.trans (hrm_ctx_chain_clone hctx)
      (codeAtomLoaded_of_checkTwin (m := chainCloneRemap) (aSrc := handshakeChainCloneAtom)
        (aDst := chainCloneAtom) (by rfl_kernel)))
    (chainCloneRemap.apply_no_veneers hpl.no_veneers chainCloneAtom.id)
    hshim hmem hmono halloc_am
  have haddr : (chainCloneRemap.apply pl).atomAddr chainCloneAtom.id = pl.atomAddr handshakeChainCloneAtom.id := by
    rw [chainCloneRemap.apply_atomAddr_of_lookup pl _ (t := .atom handshakeChainCloneAtom.id 0) (by rfl_kernel)]
    simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
  rw [haddr] at hraw
  exact hraw

end LibsignalBinary.Proofs.Cli.SmallClonePool3
