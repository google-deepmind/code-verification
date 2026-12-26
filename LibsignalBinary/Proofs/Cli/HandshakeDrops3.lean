/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3

/-!
# `libsignal_cli_handshake` `drop_glue<SessionStructure>` Contract (`Cli.HandshakeDrops3`)

Transfers the `0-sorry` `AbiCallOk` contract for `handshakeDropGlueSessionStructureAtom` (`69i`)
from the byte-identical `RatchetDefs.dropSessionStructureAtom` via `AutoCliTransfer` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDrops3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Entails)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueChainAtom handshakeDropGlueSessionStructureAtom
  hrm_ctx_drop_chain hrm_ctx_drop_sess
)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (dropChainAtom dropSessionStructureAtom)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_rt_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_code_ok)

private def dropSsRemap : PlRemap :=
  { atoms := [
      (dropSessionStructureAtom.id, .atom handshakeDropGlueSessionStructureAtom.id 0),
      (dropChainAtom.id, .atom handshakeDropGlueChainAtom.id 0)
    ] }

private theorem dropSs_twin_ok :
    checkTwinCodeAtom dropSsRemap handshakeDropGlueSessionStructureAtom dropSessionStructureAtom = true := by
  rfl_kernel

private theorem dropChain_in_ss_twin_ok :
    checkTwinCodeAtom dropSsRemap handshakeDropGlueChainAtom dropChainAtom = true := by
  rfl_kernel

theorem handshake_drop_glue_session_structure_hrm_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed) := by
  have hok := drop_glue_session_structure_code_ok (dropSsRemap.liftMallocng m) selfPtr sd pa sa
    ⟨dropSsRemap.apply_no_veneers hpl.no_veneers,
     fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hpl.runtime hrt hm⟩
    (ctx_codeAtomLoaded_of_checkTwin (hrm_ctx_drop_sess hctx) dropSs_twin_ok)
    (ctx_codeAtomLoaded_of_checkTwin (hrm_ctx_drop_chain hctx) dropChain_in_ss_twin_ok)
  have hok' := abiCallOk_of_twin_entry (m := dropSsRemap)
    (aSrc := handshakeDropGlueSessionStructureAtom) (aDst := dropSessionStructureAtom) (by decide) hok
  exact AbiCallOk.conseq
    (spec := RatchetDrop3.dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
    (by dsimp [RatchetDrop3.dropGlueSessionStructureSpec, dropGlueSessionStructureSpec]; omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'

end LibsignalBinary.Proofs.Cli.HandshakeDrops3
