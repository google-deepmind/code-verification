/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetClone0

/-!
# Shared `Reaches`, `PollReady*`, & `CliAddressOwn` Helpers (`Cli.RatchetEncrypt4`)

Provides persistent-context stripping (`reaches_pers_extract`, `StripRoCtx`, `reaches_clean_ctx`),
`PollReady*` unfolding lemmas, `CliAddressOwn → CliAddressRef` borrowing, and `applyOtrProto`
invariance used across `Cli.RatchetEncrypt*`, `Cli.RatchetDecrypt*`, and `Cli.LinkPureLaws` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails Reaches SepPersistent SepProp emp emp_sepConj pers_dup ptsTo ptsToU64 ptsToU8
  pure_sepConj_elim_left sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepImp_intro
)
open CryptoGames.LibsignalSession (OutgoingTripleRatchet)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoSessionData RustVecU8Own SignalProtocolErrorAnyOwn resultOkNeg2Word
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliAddressRef PollReadyUnitResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (PollReadyBoolResultOwn)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)

theorem reaches_pers_extract {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx Q R : SepProp}
    [SepPersistent ctx] {post : BitVec 64 → SepProp} (hq : ctx ⊢ Q)
    (hk : Reaches onExit pc (ctx ∗ Q ∗ R) post) : Reaches onExit pc (ctx ∗ R) post :=
  Reaches.mono_pre
    (Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx)))
      (Entails.trans (by sep_perm) (sepConj_mono_right ctx (sepConj_mono_left R hq)))) hk

class SepJoin (A B : SepProp) (C : outParam SepProp) where eq : A ∗ B = C
instance (priority := 100) sepJoin_emp_l {B : SepProp} : SepJoin emp B B := ⟨emp_sepConj B⟩
instance (priority := 90) sepJoin_emp_r {A : SepProp} : SepJoin A emp A := ⟨sepConj_emp A⟩
instance (priority := 10) sepJoin_def {A B : SepProp} : SepJoin A B (A ∗ B) := ⟨rfl⟩

class StripRoCtx (ctx P : SepProp) (Q : outParam SepProp) where entails : P ⊢ Q
instance (priority := 100) stripRoCtx_sep {ctx A B A' B' C : SepProp} [ha : StripRoCtx ctx A A']
    [hb : StripRoCtx ctx B B'] [hj : SepJoin A' B' C] :
    StripRoCtx ctx (A ∗ B) C :=
  ⟨Entails.trans (sepConj_mono ha.entails hb.entails) (Entails.of_eq hj.eq)⟩
instance (priority := 100) stripRoCtx_big_nil {ctx : SepProp} :
    StripRoCtx ctx (AtomSep.sepBig []) emp := ⟨Entails.rfl⟩
instance (priority := 100) stripRoCtx_big_cons {ctx A A' B' C : SepProp} {ps : List SepProp}
    [ha : StripRoCtx ctx A A'] [hb : StripRoCtx ctx (AtomSep.sepBig ps) B'] [hj : SepJoin A' B' C] :
    StripRoCtx ctx (AtomSep.sepBig (A :: ps)) C :=
  ⟨Entails.trans (sepConj_mono ha.entails hb.entails) (Entails.of_eq hj.eq)⟩
instance (priority := 90) stripRoCtx_ctx {ctx : SepProp} : StripRoCtx ctx ctx emp := ⟨by sep_cancel⟩
instance (priority := 90) stripRoCtx_emp {ctx : SepProp} : StripRoCtx ctx emp emp := ⟨Entails.rfl⟩
instance (priority := 90) stripRoCtx_ptsTo {ctx : SepProp} {p : BitVec 64} {bs : List (BitVec 8)} :
    StripRoCtx ctx (ptsTo p .discarded bs) emp := ⟨by sep_cancel⟩
instance (priority := 90) stripRoCtx_u64 {ctx : SepProp} {p v : BitVec 64} :
    StripRoCtx ctx (ptsToU64 p .discarded v) emp := ⟨by sep_cancel⟩
instance (priority := 90) stripRoCtx_u8 {ctx : SepProp} {p : BitVec 64} {v : BitVec 8} :
    StripRoCtx ctx (ptsToU8 p .discarded v) emp := ⟨by sep_cancel⟩
instance (priority := 10) stripRoCtx_keep {ctx P : SepProp} : StripRoCtx ctx P P := ⟨Entails.rfl⟩

theorem reaches_clean_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} (ctx : SepProp)
    [SepPersistent ctx] {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : StripRoCtx ctx P Q) (hdup : P ⊢ ctx ∗ P) (hk : Reaches onExit pc (ctx ∗ Q) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hdup (sepConj_mono_right ctx h.entails)) hk

theorem pollReadyUnit_true (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    PollReadyUnitResultOwn b p true =
      (∃ₛ t : List (BitVec 8), ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ t.length = 40⌝ ∗
        ptsToU64 p .full resultOkNeg2Word ∗ ptsTo (p + 8#64) .full t) := rfl

theorem pollReadyUnit_false (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    PollReadyUnitResultOwn b p false = SignalProtocolErrorAnyOwn b p .full := rfl

theorem pollReadyBool_some (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) (v : Bool) :
    PollReadyBoolResultOwn b p (some v) =
      (∃ₛ t : List (BitVec 8), ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ t.length = 39⌝ ∗
        ptsToU64 p .full resultOkNeg2Word ∗ ptsToU8 (p + 8#64) .full (if v then 1#8 else 0#8) ∗
        ptsTo (p + 9#64) .full t) := rfl

theorem cliAddressOwn_as_ref (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr dq nameBytes devId ⊢ CliAddressRef block ptr dq nameBytes devId ∗
      (CliAddressRef block ptr dq nameBytes devId -∗ CliAddressOwn block ptr dq nameBytes devId) := by
  unfold CliAddressOwn CliAddressRef
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hbnd, hl7⟩ => ?_
  have hp : (RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId ∗
      ptsTo (ptr + 25#64) dq pad7) =
      ((RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId) ∗
        ptsTo (ptr + 25#64) dq pad7) := by sep_perm
  rw [hp, pure_eq_emp hbnd, emp_sepConj]; refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad7); rw [pure_eq_emp ⟨hbnd, hl7⟩, emp_sepConj]; sep_perm

theorem applyOtrProto_otrSessionAfter {pops : CliProtocolModelOps} {sd : ProtoSessionData}
    (heq : pops.otrSessionAfter sd = sd ∨ pops.otrSessionAfter sd = { sd with pqRatchetState := [] })
    (otr' : OutgoingTripleRatchet (List (BitVec 8))) :
    applyOtrProto otr' (pops.otrSessionAfter sd) = applyOtrProto otr' sd := by
  rcases heq with h | h
  · rw [h]
  · rw [h]; rfl

end LibsignalBinary.Proofs.Cli.RatchetEncrypt4
