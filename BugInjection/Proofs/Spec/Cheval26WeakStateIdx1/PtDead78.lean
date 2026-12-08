/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.PtDead38

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000
namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead78
open ByteSpecs
open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement Symbolic.BugInjection Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 Symbolic.BugInjection.Proofs.Common443.Census443Defs Symbolic.BugInjection.Proofs.Common443.CompI0Laws Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt Symbolic.BugInjection.Proofs.Common443.CompRSchedBSalts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop hiding compI0
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead35 Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead38 Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy
attribute [local irreducible] Symbolic.BugInjection.hexBytes
export Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead38 (PtAvoid PtAvoidFull ptAvoid_of_memoInjGt ptAvoidFull_of_memoInjGt ptAvoidFull_lit ptAvoidFull_literalToBytes ptAvoidFull_randTerm_ptAtom ptAvoidFull_randTerm_ne ptAvoidFull_randTerm_of_pin mem_rng36_inits_ne_and_perm_ne ptAvoidFull_concat ptAvoidFull_prefixTerms ptAvoidFull_hmac gamma_hmac ptAvoidFull_trunc8_of_len ptAvoidFull_trunc8_hmac ptAvoidFull_trWire ptAvoidFull_trWireMsg ptAvoidFull_spqrInit_elim ptAvoidFull_spqrChainKey ptAvoidFull_spqrSendState ptAvoidFull_spqrSendKey_pack ptAvoidFull_spqrSendKey ptAvoidFull_spqrSendMsg ptAvoidFull_hkdfBlock1 ptAvoidFull_hkdfBlock2 ptAvoidFull_hkdfBlock3 ptAvoidFull_trMsgKeys ptAvoidFull_kdfCk ptAvoidFull_kdfCk_fst ptAvoidFull_kdfCk_snd ptAvoidFull_computeMac ptAvoidFull_mem_slowNat ptAvoidFull_mem_uint32 ptAvoidFull_mem_bool ptAvoidFull_mem_slowString ptAvoidFull_mem_slowBytes ptAvoidFull_serialize_local_tr rng36Chars rngAt36_eq_hex rng36Str_eq pt38Chars ptAt38_eq_hex pt38Str_eq ptAt38_eq_fast pt78Chars ptAt78_eq_hex pt78Str_eq ptAt78_eq_fast ptAt78_length call0Rng_take_1_gt_6 call0Rng_drop_33_gt_6 ptAt35_eq_fast ptAt35_eq_compAesPt1 ptAt38_eq_compAesPt2 ptAt78_eq_compAesPt3 PqxdhSecretsInv PtVisRandTermsInv ptAvoidFull_ptVis_of_randTermsInv ptAvoidFull_storedSecrets_of_inv)
def call4Rng : List MachineEvent := ((trace.drop 43).take 35).tail
def rng44Chars : List Char := chars_of_hex (rngAt 44)
theorem rngAt44_eq_hex : rngAt 44 = hexBytes (str_of_hex (rngAt 44)) := rfl
theorem rng44Str_eq : (str_of_hex (rngAt 44)) = String.ofList rng44Chars := rfl
theorem rngAt44_length : (rngAt 44).length = 32 := by
  have h : rngAt 44 = hexBytes.go hexDigit rng44Chars := by rw [rngAt44_eq_hex, rng44Str_eq, hexBytes_ofList]
  rw [h]; rfl
def rng77Chars : List Char := chars_of_hex (rngAt 77)
theorem rngAt77_eq_hex : rngAt 77 = hexBytes (str_of_hex (rngAt 77)) := rfl
theorem rng77Str_eq : (str_of_hex (rngAt 77)) = String.ofList rng77Chars := rfl
theorem rngAt77_length : (rngAt 77).length = 32 := by
  have h : rngAt 77 = hexBytes.go hexDigit rng77Chars := by rw [rngAt77_eq_hex, rng77Str_eq, hexBytes_ofList]
  rw [h]; rfl
theorem call4Rng_take_1_eq : call4Rng.take 1 = [.rng (rngAt 44)] := rfl
theorem call4Rng_drop_33_eq : call4Rng.drop 33 = [.rng (rngAt 77)] := rfl
theorem call4Rng_take_1_gt_6 : ∀ e ∈ call4Rng.take 1, 6 < (Common443.Census443Defs.eventBytes e).length := by
  intro e he; rw [call4Rng_take_1_eq, List.mem_singleton] at he; subst he; show 6 < (rngAt 44).length; rw [rngAt44_length]; decide
theorem call4Rng_drop_33_gt_6 : ∀ e ∈ call4Rng.drop 33, 6 < (Common443.Census443Defs.eventBytes e).length := by
  intro e he; rw [call4Rng_drop_33_eq, List.mem_singleton] at he; subst he; show 6 < (rngAt 77).length; rw [rngAt77_length]; decide
theorem compAesPt2_ne_pt78 : compAesPt2 ≠ ptAt 78 := by rw [ptAt78_eq_compAesPt3]; decide +kernel
theorem compAesPerm_compAesPt2_ne_pt78 (k iv : HwBytes) : compAesPerm k iv compAesPt2 ≠ ptAt 78 := by
  intro h; have h16 := compAesPerm_length_ge_16 k iv compAesPt2; have h5 := ptAt78_length; rw [h, h5] at h16; omega
end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead78
