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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group1
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group2
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group3
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group4
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group5
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group6

/-!
# SPQR v1.6.0 `States::from_pb` Top-Level `AbiCallOk` Contracts (**EXPORT 30**, `StatesFromPb`)

Assembles the `none` branch and all 11 jump-table arms (`0..10`, including untagged Arm `7`
`Ct1Sampled`) of `_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb`
(`spqrStatesFromPbSym`, `2,886` instructions) via ProofLib V5 into `0-sorry` atom-level
and symbol-level `AbiCallOk` contracts against `statesFromPbSpec` for [SPQR](.).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPb

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails AbiCallOk
  sepExists_elim sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open LibsignalBinary.Proofs.Spqr.Defs (spqrStatesFromPbSym)
open LibsignalBinary.Proofs.Spqr.StatesDefs (statesFromPbSpec)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx SpqrStatesFromPbDeps
  V1StateAuthMaxOk
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed statesFromPbStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group1 (
  states_from_pb_none_ok states_from_pb_arm0_ok states_from_pb_arm3_ok states_from_pb_arm10_ok
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group2 (
  states_from_pb_arm5_ok states_from_pb_arm9_ok
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group3 (
  states_from_pb_arm4_ok states_from_pb_arm6_ok
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group4 (
  states_from_pb_arm1_ok states_from_pb_arm8_ok
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group5 (states_from_pb_arm2_ok)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group6 (states_from_pb_arm7_ok)

section TopContracts

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl)
  (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
  (hpl : SpqrStatesFromPbPlacement pl)
  (pbPtr sretPtr : BitVec 64)
  (pb : V1State)
  (physAvail slotsAvail : Nat)
include hpl

/-- Exact-budget `AbiCallOk` contract for `statesFromPbAtom` given `SpqrStatesFromPbDeps`. -/
theorem states_from_pb_atom_ok_exact_of_deps
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb)
        (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  rcases hpb : pb.innerState with _ | st
  · exact states_from_pb_none_ok m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx hpb
  · cases st with
    | keysUnsampled v =>
      exact states_from_pb_arm0_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb
    | keysSampled v =>
      exact states_from_pb_arm1_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb
    | headerSent v =>
      exact states_from_pb_arm2_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb
    | ct1Received v =>
      exact states_from_pb_arm3_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb
    | ekSentCt1Received v =>
      exact states_from_pb_arm4_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb
    | noHeaderReceived v =>
      exact states_from_pb_arm5_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb
    | headerReceived v =>
      exact states_from_pb_arm6_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb
    | ct1Sampled v =>
      exact states_from_pb_arm7_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb
    | ekReceivedCt1Sampled v =>
      exact states_from_pb_arm8_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb
    | ct1Acknowledged v =>
      exact states_from_pb_arm9_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb
    | ct2Sampled v =>
      exact states_from_pb_arm10_ok m deps hpl pbPtr sretPtr pb v physAvail slotsAvail hmax_or hctx hpb

/-- Monotone-budget `AbiCallOk` contract for `statesFromPbAtom` given `SpqrStatesFromPbDeps`. -/
theorem states_from_pb_atom_ok_of_deps
    (physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
      (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesFromPbStackNeed deps))
    hstk_le (fun rb => ?_) (fun _ _ => ?_)
    (states_from_pb_atom_ok_exact_of_deps m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx)
  · dsimp only [statesFromPbSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, hx8, hb0, ha0, hb8, ha8, hp, hs⟩ =>
      pure_sepConj_intro_left
        ⟨hx0, hx8, hb0, ha0, hb8, ha8, Nat.le_trans hphys_le hp, Nat.le_trans hslots_le hs⟩
        Entails.rfl
  · dsimp only [statesFromPbSpec]
    refine sepExists_elim fun pa => Entails.trans ?_ (sepExists_intro _ pa)
    refine sepExists_elim fun sa => Entails.trans ?_ (sepExists_intro _ sa)
    exact pure_sepConj_elim_left fun ⟨hp, hs⟩ =>
      pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-- Symbol-level `AbiCallOk` contract for **EXPORT 30** `spqrStatesFromPbSym` given `SpqrStatesFromPbDeps`. -/
theorem states_from_pb_sym_ok_of_deps
    (physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hpl.sym_states_from_pb]
  exact states_from_pb_atom_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed hmax_or hphys_le hslots_le hstk_le hctx

/-- Unbundled atom-level `AbiCallOk` contract for `States::from_pb` (`statesFromPbAtom`). -/
theorem states_from_pb_atom_ok
    (physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed := by omega)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_from_pb_atom_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed hmax_or hphys_le hslots_le hstk_le hctx

/-- Symbol-level `@[fn_spec]` `AbiCallOk` contract for **EXPORT 30** `spqrStatesFromPbSym`
(`_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb`). -/
@[fn_spec "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb"]
theorem states_from_pb_sym_ok
    (physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed := by omega)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_from_pb_sym_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed hmax_or hphys_le hslots_le hstk_le hctx

/-- Alias of `states_from_pb_sym_ok` matching the `spqr_*_sym_ok` top-level export convention. -/
theorem spqr_states_from_pb_sym_ok
    (physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed := by omega)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_from_pb_sym_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed hmax_or hphys_le hslots_le hstk_le hctx

end TopContracts

end LibsignalBinary.Proofs.Spqr.StatesFromPb
