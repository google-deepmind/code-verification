/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolyEncodeBytes
import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3

/-!
# `<PolyEncoder as Encoder>::encode_bytes` `Tag64` & `.gib2` Contracts (`Cli.LinkExtSpqrSend1b`)

Part of [LibsignalBinary](../../../README.md).

Provides `Poly` ownership-predicate equality bridges between `Spqr.*` and `Cli.SpqrSend*`, and
discharges `.gib2` `cli_spqr_poly_encode_bytes_tag64_ok` and `cli_spqr_poly_encode_bytes_ok`
directly from `Spqr.PolyEncodeBytes.spqr_poly_encoder_encode_bytes_tag64_sym_ok`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac GName Entails Reaches
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_mono)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (Poly Point SortedSetPt PolyEncoder PolyDecoder
  EncodingError Chunk)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.Defs (spqrPolyEncoderEncodeBytesSym)
open LibsignalBinary.Proofs.Spqr.PolyEncodeBytes (polyEncodeBytesVal encodeBytes_eq_ok
  SpqrPolyEncodeBytesCodeCtx encodeBytesPhysCost encodeBytesSlotsCost
  polyEncoderEncodeBytesTag64Spec spqr_poly_encoder_encode_bytes_tag64_sym_ok)
open LibsignalBinary.Proofs.Spqr.Top (spqr_full_satisfies)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (PointSliceOwn PolySliceOwn SortedSetSliceOwn
  PolyEncoderOwn PolyDecoderOwn ChunkOwn PolyEncoderEncodeResOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (polyEncoderEncodeBytesCallSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (PolyEncoderEncodeResTag64Own
  polyEncoderEncodeBytesTag64CallSpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded
  cliStartupPlacement_of_full nonProtocol_to_noMlKem noMlKem_to_spqrFull)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem)

/-! ## 1. `Spqr.*` ↔ `Cli.SpqrSend*` `Poly` Ownership Equality Bridges -/

private theorem pointSliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (pts : List Point) (p : BitVec 64),
      LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn block p dq pts = PointSliceOwn block p dq pts
  | [], _ => rfl
  | _ :: rest, p => by
    dsimp only [LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn, PointSliceOwn]
    rw [pointSliceOwn_eq block dq rest (p + 24#64)]; rfl

private theorem polySliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (ps : List Poly) (p : BitVec 64),
      LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn block p dq ps = PolySliceOwn block p dq ps
  | [], _ => rfl
  | _ :: rest, p => by
    dsimp only [LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn, PolySliceOwn]
    rw [polySliceOwn_eq block dq rest (p + 24#64)]; rfl

private theorem sortedSetSliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (ss : List SortedSetPt) (p : BitVec 64),
      LibsignalBinary.Proofs.Spqr.Defs.SortedSetSliceOwn block p dq ss =
        SortedSetSliceOwn block p dq ss
  | [], _ => rfl
  | _ :: rest, p => by
    dsimp only [LibsignalBinary.Proofs.Spqr.Defs.SortedSetSliceOwn, SortedSetSliceOwn]
    rw [sortedSetSliceOwn_eq block dq rest (p + 24#64)]; rfl

theorem polyEncoderOwn_eq (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (enc : PolyEncoder) :
    LibsignalBinary.Proofs.Spqr.Defs.PolyEncoderOwn block ptr dq enc =
      PolyEncoderOwn block ptr dq enc := by
  unfold LibsignalBinary.Proofs.Spqr.Defs.PolyEncoderOwn PolyEncoderOwn
  cases enc.s <;> simp only [pointSliceOwn_eq, polySliceOwn_eq]

theorem polyEncoderTag64Own_eq (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (enc : PolyEncoder) :
    LibsignalBinary.Proofs.Spqr.StatesDefs.PolyEncoderTag64Own block ptr dq enc =
      PolyEncoderTag64Own block ptr dq enc := by
  unfold LibsignalBinary.Proofs.Spqr.StatesDefs.PolyEncoderTag64Own PolyEncoderTag64Own
  cases enc.s <;> simp only [pointSliceOwn_eq, polySliceOwn_eq]

theorem polyDecoderOwn_eq (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (dec : PolyDecoder) :
    LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block ptr dq dec =
      PolyDecoderOwn block ptr dq dec := by
  unfold LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn PolyDecoderOwn
  simp only [sortedSetSliceOwn_eq]

theorem chunkOwn_eq (ptr : BitVec 64) (dq : Dfrac) (c : Chunk) :
    LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn ptr dq c = ChunkOwn ptr dq c := rfl

theorem relocatable_spqr_eq_send (sz : Nat) (P : BitVec 64 → SepProp) :
    LibsignalBinary.Proofs.Spqr.RelocOwn.Relocatable sz P =
      LibsignalBinary.Proofs.Cli.SpqrSendReloc.Relocatable sz P := rfl

private theorem polyEncoderEncodeResOwn_eq (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (res : Except EncodingError PolyEncoder) :
    LibsignalBinary.Proofs.Spqr.PolyBase.PolyEncoderEncodeResOwn block ptr res =
      PolyEncoderEncodeResOwn block ptr res := by
  unfold LibsignalBinary.Proofs.Spqr.PolyBase.PolyEncoderEncodeResOwn PolyEncoderEncodeResOwn
  cases res with | ok enc => exact polyEncoderOwn_eq block ptr .full enc | error e => cases e <;> rfl

private theorem polyEncoderEncodeResTag64Own_eq (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (res : Except EncodingError PolyEncoder) :
    LibsignalBinary.Proofs.Spqr.PolyEncodeBytes.PolyEncoderEncodeResTag64Own block ptr res =
      PolyEncoderEncodeResTag64Own block ptr res := by
  unfold LibsignalBinary.Proofs.Spqr.PolyEncodeBytes.PolyEncoderEncodeResTag64Own
    PolyEncoderEncodeResTag64Own
  cases res with | ok enc => exact polyEncoderTag64Own_eq block ptr .full enc | error e => cases e <;> rfl

/-! ## 2. Concrete `.gib2` `PolyEncoder::encode_bytes` Exports -/

section WithCliEnvNoMlKem
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)

include hrt hstat hm in
/-- `onExit`-polymorphic `Tag64` `PolyEncoder::encode_bytes` contract over `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_spqr_poly_encode_bytes_tag64_of_nonProtocolNoMlKem
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
        (cliSpqrSendBudgets.encodeBytesPhys msg.length)
        (cliSpqrSendBudgets.encodeBytesSlots msg.length)
        cliSpqrSendBudgets.encodeBytesStack) := by
  intro m rb cap hsp hcap
  dsimp only [polyEncoderEncodeBytesTag64CallSpec]
  refine Reaches.assert_pure
    (φ := rb.x8 = sretPtr ∧ rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msg.length ∧
      PolyEncoder.encodeBytes msg = .ok res ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧
      cliSpqrSendBudgets.encodeBytesPhys msg.length ≤ pa ∧
      cliSpqrSendBudgets.encodeBytesSlots msg.length ≤ sa)
    (by sep_cancel) fun ⟨_, _, _, henc, _, _, _, _, _, _⟩ => ?_
  have hres : res = polyEncodeBytesVal msg := by
    rw [encodeBytes_eq_ok msg] at henc; exact (Except.ok.inj henc).symm
  subst hres
  have hcode : ctx ⊢ SpqrPolyEncodeBytesCodeCtx pl :=
    Entails.trans (noMlKem_to_spqrFull hstat) (by extract_loaded_ctx)
  have hms : m.mallocStackNeed = 4880 := rfl
  exact (AbiCallOk.conseq
    (spec := polyEncoderEncodeBytesTag64Spec m.Heap m.Block sretPtr msgPtr dqMsg msg pa sa m.mallocStackNeed)
    (by dsimp only [polyEncoderEncodeBytesTag64Spec, polyEncoderEncodeBytesTag64CallSpec, cliSpqrSendBudgets]
        rw [hms]; decide)
    (fun _ => by
      dsimp only [polyEncoderEncodeBytesTag64CallSpec, polyEncoderEncodeBytesTag64Spec, cliSpqrSendBudgets]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, _, _, h5, h6, h7, h8, h9⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h5, h6, h7, h8, h9⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [polyEncoderEncodeBytesTag64CallSpec, polyEncoderEncodeBytesTag64Spec, cliSpqrSendBudgets]
      rw [polyEncoderEncodeResTag64Own_eq]
      refine Entails.trans ?_ (sepExists_intro _ (pa - encodeBytesPhysCost msg.length))
      refine Entails.trans ?_ (sepExists_intro _ (sa - encodeBytesSlotsCost msg.length))
      exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl)
    (spqr_poly_encoder_encode_bytes_tag64_sym_ok m sretPtr msgPtr dqMsg msg pa sa
      m.mallocStackNeed m.freeStackNeed m.reallocStackNeed hfull.spqrFull.poly.encode_bytes hcode
      (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm))) rb cap hsp hcap

include hrt hstat hm in
/-- `onExit`-polymorphic `PolyEncoder::encode_bytes` contract over `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_spqr_poly_encode_bytes_of_nonProtocolNoMlKem
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
        (cliSpqrSendBudgets.encodeBytesPhys msg.length)
        (cliSpqrSendBudgets.encodeBytesSlots msg.length)
        cliSpqrSendBudgets.encodeBytesStack) := by
  intro m
  have hms : m.mallocStackNeed = 4880 := rfl
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps.polyEncoderEncodeBytesCallSpec
      m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
      (cliSpqrSendBudgets.encodeBytesPhys msg.length)
      (cliSpqrSendBudgets.encodeBytesSlots msg.length)
      cliSpqrSendBudgets.encodeBytesStack)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps.polyEncoderEncodeBytesCallSpec,
        polyEncoderEncodeBytesCallSpec]
      refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
      rw [polyEncoderEncodeResOwn_eq]; exact Entails.rfl)
    ((spqr_full_satisfies hfull.spqrFull).poly_encode_bytes_call_ok m sretPtr msgPtr dqMsg msg res pa sa
      (cliSpqrSendBudgets.encodeBytesPhys msg.length) (cliSpqrSendBudgets.encodeBytesSlots msg.length)
      cliSpqrSendBudgets.encodeBytesStack m.mallocStackNeed m.freeStackNeed m.reallocStackNeed
      (noMlKem_to_spqrFull hstat) (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)
      (Nat.le_refl _) (Nat.le_refl _) (by dsimp only [cliSpqrSendBudgets]; rw [hms]; decide))

end WithCliEnvNoMlKem

section WithCliEnv
variable {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)

include hrt hstat hm in
/-- `.gib2` `Tag64` contract matching `CliSpqrSendArmsExtraDeps.poly_encode_bytes_tag64_ok`. -/
theorem cli_spqr_poly_encode_bytes_tag64_ok
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
        (cliSpqrSendBudgets.encodeBytesPhys msg.length)
        (cliSpqrSendBudgets.encodeBytesSlots msg.length)
        cliSpqrSendBudgets.encodeBytesStack) :=
  cli_spqr_poly_encode_bytes_tag64_of_nonProtocolNoMlKem hfull hrt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm sretPtr msgPtr dqMsg msg res pa sa

include hrt hstat hm in
/-- `.gib2` contract matching `CliSpqrSendExtDeps.poly_encode_bytes_ok`. -/
theorem cli_spqr_poly_encode_bytes_ok
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
        (cliSpqrSendBudgets.encodeBytesPhys msg.length)
        (cliSpqrSendBudgets.encodeBytesSlots msg.length)
        cliSpqrSendBudgets.encodeBytesStack) :=
  cli_spqr_poly_encode_bytes_of_nonProtocolNoMlKem hfull hrt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm sretPtr msgPtr dqMsg msg res pa sa

end WithCliEnv

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1b
