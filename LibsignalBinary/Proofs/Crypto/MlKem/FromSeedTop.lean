/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedWrap
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttLoop
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttE
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThat
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeDk

/-!
# Top-Level `mlkem768::incremental::KeyPairCompressedBytes::from_seed` Contract (`FromSeedTop`)

Instantiates `FromSeedWrap.mlkem_from_seed_sym_of_tracks` across all four proved phase contracts
(`FromSeedSampleNttLoop.step_trackA`, `FromSeedNttE.step_trackB`, `FromSeedThat.step_trackC`,
`FromSeedEncodeDk.step_trackD`) and `KeccakNeon.keccak_neon_holds`, delivering both
`mlkem_from_seed_sym_ok` and the caller-aligned `mlkem_from_seed_call_ok` (`rfl`-identical to
`Cli.SpqrSendExtDeps.mlkemFromSeedCallSpec mlkem768Incremental`) for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac Entails Reaches
  SepProp StackBelow ptsTo ptsToUninit regsOwn sepConj_mono_right sepExists_mono
)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates mlkem768Incremental)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemFromSeedSym)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  FromSeedPlacement FromSeedLoadedCtx mlkemFromSeedSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedWrap (
  mlkem_from_seed_atom_of_tracks mlkem_from_seed_sym_of_tracks
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttLoop (step_trackA)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttE (step_trackB)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThat (step_trackC)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeDk (step_trackD)

/-- Caller-aligned `AbiSpec` for `KeyPairCompressedBytes::from_seed(&seed @ x0, sret @ x8)`
(`rfl`-identical to `Cli.SpqrSendExtDeps.mlkemFromSeedCallSpec`). -/
@[expose] def mlkemFromSeedCallSpec (K : MlKem)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧
      Mlkem768FromSeedTerminates seed ∧
      seedPtr.toNat + 64 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 2400 ∗
    ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ =>
    ptsTo sretPtr .full (K.keyPair seed).toList ∗
    ptsTo seedPtr dqSeed seed.toList

@[simp] theorem mlkemFromSeedCallSpec_frameX16 (K : MlKem)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (sn : Nat) :
    (mlkemFromSeedCallSpec K seedPtr sretPtr dqSeed seed sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem mlkemFromSeedCallSpec_frameX30 (K : MlKem)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (sn : Nat) :
    (mlkemFromSeedCallSpec K seedPtr sretPtr dqSeed seed sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- End-to-end terminating `AbiCallOk` on `fromSeedAtom` (`0-sorry`). -/
theorem mlkem_from_seed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Mlkem768FromSeedTerminates seed) :
    AbiCallOk onExit (pl.atomAddr FromSeedDefs.fromSeedAtom.id)
      (FromSeedLoadedCtx pl) (mlkemFromSeedSpec dqSeed sretPtr seedPtr seed) :=
  mlkem_from_seed_atom_of_tracks step_trackA step_trackB step_trackC step_trackD
    hpl (keccak_neon_holds hpl.toKeccak) dqSeed sretPtr seedPtr seed hterm

/-- End-to-end terminating `AbiCallOk` at `pl.symAddr mlkemFromSeedSym` (`0-sorry`). -/
theorem mlkem_from_seed_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Mlkem768FromSeedTerminates seed) :
    AbiCallOk onExit (pl.symAddr mlkemFromSeedSym)
      (FromSeedLoadedCtx pl) (mlkemFromSeedSpec dqSeed sretPtr seedPtr seed) :=
  mlkem_from_seed_sym_of_tracks step_trackA step_trackB step_trackC step_trackD
    hpl (keccak_neon_holds hpl.toKeccak) dqSeed sretPtr seedPtr seed hterm

attribute [local irreducible] mlkem768Incremental in
/-- Caller-aligned `AbiCallOk` at `pl.symAddr mlkemFromSeedSym` for any `ctx ⊢ FromSeedLoadedCtx pl`
and `33712 ≤ stackNeed` (`rfl`-matching `Cli.SpqrSendExtDeps.mlkemFromSeedCallSpec mlkem768Incremental`). -/
theorem mlkem_from_seed_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (hpl : FromSeedPlacement pl) (hctx : ctx ⊢ FromSeedLoadedCtx pl)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat)
    (hstack : 33712 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemFromSeedSym) ctx
      (mlkemFromSeedCallSpec mlkem768Incremental seedPtr sretPtr dqSeed seed stackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [mlkemFromSeedCallSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧
        Mlkem768FromSeedTerminates seed ∧
        seedPtr.toNat + 64 ≤ 2 ^ 64 ∧
        sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx8, hterm, _, _⟩ => ?_
  have hok := AbiCallOk.mono_ctx hctx
    (mlkem_from_seed_sym_ok (onExit := onExit) hpl dqSeed sretPtr seedPtr seed hterm)
  refine Reaches.conseq ?_ (fun _ => ?_) (hok rb stackNeed hsp hstack)
  · dsimp only [mlkemFromSeedSpec]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (Carbon.pure_sepConj_intro_left ⟨hx8, hx0⟩ Entails.rfl))))
  · refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
    dsimp only [mlkemFromSeedSpec]
    exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop
