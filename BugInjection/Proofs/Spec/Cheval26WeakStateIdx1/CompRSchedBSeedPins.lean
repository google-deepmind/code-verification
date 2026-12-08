/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean
public import Symbolic.Proofs.LegacyFromInit.Statement
public import BugInjection.Proofs.Spec.Common.DefsCompI0
public import BugInjection.Proofs.Spec.Common443.Census443Defs
public import BugInjection.Proofs.Spec.Common443.CompRTag
public import BugInjection.Proofs.Spec.Fixtures.Cheval26WeakStateIdx1
public import BugInjection.Proofs.Spec.Common443.WsIdx1Split40OwnSalt
public meta import BugInjection.Proofs.Spec.Common.DefsCompI0
public meta import BugInjection.Proofs.Spec.Common443.Census443Defs
public meta import BugInjection.Proofs.Spec.Common443.CompRTag
public meta import BugInjection.Proofs.Spec.Common443.CompRNbscTable
public meta import BugInjection.Proofs.Spec.Common443.WsIdx1Split40OwnSalt
public meta import Symbolic.Specifications.Concrete.ByteSpecs

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000
namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CompRSchedBSeedPins
open ByteSpecs
open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Refinement (sha256CompressFunction sha256CompressSymbol shaStateBytes shaStateOfBytes)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement Symbolic.BugInjection Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 Symbolic.BugInjection.Proofs.Common443.Census443Defs Symbolic.BugInjection.Proofs.Common443.CompRTag
theorem gamma_hmac_compI0 (S : Sem) (g : Ghost) (k m : DY.Bytes) : gamma compI0 S g (DY.Libsignal.TripleRatchet.hmac k m) = hmacWith (sha256CompressFunction compI0) (gamma compI0 S g k) (gamma compI0 S g m) := by
  unfold gamma gamma'
  show ((({ salt := k, ikm := m } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).rec (gAll compI0 S g)).val = _
  rw [DY.Bytes.rec_eq (gKdf0 compI0) (gAll compI0 S g)]; rfl
theorem gamma_trunc8_eq (i : ExternInterpretation) (S : Sem) (g : Ghost) (b : DY.Bytes) : gamma i S g (DY.Trunc.trunc8 b) = (gamma i S g b).take 8 := by
  unfold gamma gamma'
  show ((({ input := b } : DY.Trunc.Trunc8.SubF DY.Bytes).pack).rec (gAll i S g)).val = _
  rw [DY.Bytes.rec_eq gTrunc0 (gAll i S g)]; rfl
export Symbolic.BugInjection.Proofs.Common443.WsIdx1Split40OwnSalt ( length_append_entry at?_append_eq_of_eq F0 OnTab tagW compI0_sha256Compress sha256CompressFunction_compI0_head compDefaultSha256_take4 compSha256_row_of_untagged leBytes_bytesToNat toBEBytes_tagW shaStateOfBytes_compTag4_head hstep0 shaStateBytes_take4_of_head hT1_0 onTab_of_sha256With_untagged kblk kblk_length hmacWith_eq hmac_outer_first_onTab ivNat map_xor_xor digestOfOut rowOfTake8 rowByOut keyOfRow1 keyOfTake8 rows_out_nodup rows_take8_nodup rows_out_roundtrip find?_eq_some_of_nodup F0_eq row_step keyOfTake8_hmacWith take4_take8 msgMac8 macChainOk wireMacChainOk macChainOk_spec macChainOk_of_wire hexBytes_ofList)
export Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs (hexDigit)
private theorem encPreSaltTr_getMessageSentAt_self (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl : Nat) : (encPreSaltTr tr₂ stA cl).getMessageSentAt (tr₂.length + 2) = some (DY.Spqr.spqrSend stA.spqr (randTerm (tr₂.length + 1) cl)).2.1 := by
  unfold encPreSaltTr
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getMessageSentAt_eq_at?]; dsimp only
  rw [at?_append_eq_of_eq (T := DY.Network.ExecEntryT) _ (NetE _) (i := tr₂.length + 2) (by simp)]; rfl
theorem encSalt_self (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl : Nat) : encSalt tr₂ stA cl (tr₂.length + 2) = (DY.Spqr.spqrSend stA.spqr (randTerm (tr₂.length + 1) cl)).2.1 := by unfold encSalt; rw [encPreSaltTr_getMessageSentAt_self]; rfl
theorem gamma_spqrSendKey_length {S : Sem} {g : Ghost} (st c : DY.Bytes) : (gamma compI0 S g (DY.Spqr.spqrSend st c).2.1).length = 32 := by
  unfold DY.Spqr.spqrSend; dsimp only
  cases st.view? DY.Spqr.InitState.SubF with
  | some s =>
    unfold gamma gamma' DY.Spqr.spqrChainKey; rw [DY.Bytes.rec_eq (gSpqrChainKey S) (gAll compI0 S g)]
    show (spqrKeyBytes _).length = 32; unfold spqrKeyBytes; simp
  | none =>
    unfold gamma gamma'; rw [DY.Bytes.rec_eq (gSpqrSendKey S) (gAll compI0 S g)]
    show (spqrKeyBytes _).length = 32; unfold spqrKeyBytes; simp
theorem hT2_0 : ∀ s b, b.take 4 = toBEBytes 4 tagW → ¬ OnTab s b := by intro s b hb h; rw [toBEBytes_tagW] at hb; apply h; unfold compSha256; simp only [hb, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]; exact compDefaultSha256_take4 _ _
theorem gamma_hmac_length (S : Sem) (g : Ghost) (k m : DY.Bytes) :
    (gamma compI0 S g (DY.Libsignal.TripleRatchet.hmac k m)).length = 32 := by rw [gamma_hmac_compI0]; exact sha256With_length F0 _
attribute [local irreducible] Symbolic.BugInjection.hexBytes
def schedBCall1SendBytes : HwBytes := Refinement.eventBytes ((Witnesses.Cheval26WeakStateIdx1.trace.drop 37).headD (.send []))
def schedBCall2SendBytes : HwBytes := Refinement.eventBytes ((Witnesses.Cheval26WeakStateIdx1.trace.drop 39).headD (.send []))
def schedBCall5SendBytes : HwBytes := Refinement.eventBytes ((Witnesses.Cheval26WeakStateIdx1.trace.drop 80).headD (.send []))
def schedBCall6RecvBytes : HwBytes := Refinement.eventBytes ((Witnesses.Cheval26WeakStateIdx1.trace.drop 81).headD (.recv []))
def schedBCall1SendChars : List Char := chars_of_hex_def schedBCall1SendBytes
theorem schedBCall1SendStr_eq : (str_of_hex_def schedBCall1SendBytes) = String.ofList schedBCall1SendChars := rfl
def schedBCall2SendChars : List Char := chars_of_hex_def schedBCall2SendBytes
theorem schedBCall2SendStr_eq : (str_of_hex_def schedBCall2SendBytes) = String.ofList schedBCall2SendChars := rfl
def schedBCall5SendChars : List Char := chars_of_hex_def schedBCall5SendBytes
theorem schedBCall5SendStr_eq : (str_of_hex_def schedBCall5SendBytes) = String.ofList schedBCall5SendChars := rfl
def schedBCall6RecvChars : List Char := chars_of_hex_def schedBCall6RecvBytes
theorem schedBCall6RecvStr_eq : (str_of_hex_def schedBCall6RecvBytes) = String.ofList schedBCall6RecvChars := rfl
end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CompRSchedBSeedPins
