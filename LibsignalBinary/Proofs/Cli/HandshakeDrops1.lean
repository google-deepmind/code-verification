/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `libsignal_cli_handshake` `drop_glue<SignalProtocolError>` Contracts (`Cli.HandshakeDrops1`)

Instantiates `StoresDropSpe.handshake_drop_glue_spe_val_raw_ok` under `CliHrmPlacement` and
`CliHrmLoadedCtx` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDrops1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails Reaches
  sepConj_assoc sepConj_mono_right pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  SpeRuntimeVal SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement dealloc_no_refund_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec dropGlueSpeAnySpec dropGlueSpeSpec handshake_drop_glue_spe_val_raw_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueSpeAtom hrm_ctx_drop_spe hrm_ctx_spe_jt reaches_pure_4th
)

theorem handshake_drop_glue_spe_val_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (rv : SpeRuntimeVal)
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) :=
  handshake_drop_glue_spe_val_raw_ok m selfPtr rv physAvail slotsAvail hpl.no_veneers
    (hrm_ctx_drop_spe hctx) (hrm_ctx_spe_jt hctx)
    (fun ptr req =>
      dealloc_no_refund_in_runtime_ctx m ptr req physAvail slotsAvail
        ⟨hpl.runtime, hpl.no_veneers⟩ hrt_ctx hm)

theorem handshake_drop_glue_spe_any_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeAnySpec m.Heap m.Block selfPtr physAvail slotsAvail m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [dropGlueSpeAnySpec, SignalProtocolErrorAnyOwn]
  refine reaches_pure_4th fun hx0 => ?_
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
    AtomSep.sepExists_sepConj_right]
  refine Reaches.exists_left fun rv => ?_
  have hval := handshake_drop_glue_spe_val_hrm_ok m selfPtr rv physAvail slotsAvail
    hpl hctx hrt_ctx hm rb (32 + m.freeStackNeed) hsp (Nat.le_refl _)
  dsimp only [dropGlueSpeValSpec] at hval
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left hx0 Entails.rfl)))) hval

theorem handshake_drop_glue_spe_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (err : SignalProtocolError)
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeSpec m.Heap m.Block selfPtr err physAvail slotsAvail m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [dropGlueSpeSpec, SignalProtocolErrorOwn]
  refine reaches_pure_4th fun hx0 => ?_
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
    AtomSep.sepExists_sepConj_right]
  refine Reaches.exists_left fun rv => ?_
  simp only [sepConj_assoc]
  refine reaches_pure_4th fun _ => ?_
  have hval := handshake_drop_glue_spe_val_hrm_ok m selfPtr rv physAvail slotsAvail
    hpl hctx hrt_ctx hm rb (32 + m.freeStackNeed) hsp (Nat.le_refl _)
  dsimp only [dropGlueSpeValSpec] at hval
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left hx0 Entails.rfl)))) hval

end LibsignalBinary.Proofs.Cli.HandshakeDrops1
