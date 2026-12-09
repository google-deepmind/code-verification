/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge -- proof-setup: allow-public-import

/-!
# Pure `sendAfterStates` Branch & Budget Lemmas for `0x0c00..0x1004` (`Cli.SpqrSendChainPure`)

Proves `0-sorry` pure `sendAfterStates` branch/non-panic lemmas, `Chain::from_pb` /
`chain_from_version_negotiation` link-count lemmas, branch-exact heap/stack cost definitions, and
BitVec branch-condition equivalences for `spqrSendCoinsAtom` (`0x0c00..0x1004`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendChainPure

open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction Error EpochSecret
  ChainEpoch Chain ChainPB VersionNegotiationPB PqRatchetState
  V1Send Send SpqrApiResult SpqrApiError
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  pqRatchetStateToPb chainFromVersionNegotiation sendAfterStates send sendPanicsPureB
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (
  message_serialize_cons_one sendAfterStates_no_panic encodeState_spqrDeps_eq
)

/-! ## 1. Pure `sendAfterStates` Branch & Non-Panic Lemmas -/

theorem sendAfterStates_no_panic_of_fst {F : ShaCompress} {K : MlKem}
    {stateBs padded : List (BitVec 8)} {stPb : PqRatchetState}
    {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    (heq : (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 =
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
        sOut.msg sOut.key sOut.state)
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false) :
    ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p) :=
  sendAfterStates_no_panic (Prod.ext heq rfl) hnp

private theorem serialize_tail_ok (F : ShaCompress) (K : MlKem)
    (vn : Option VersionNegotiationPB) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (index : BitVec 32) (msgKey : List (BitVec 8)) (chainPb : Option ChainPB) :
    (match (spqrDeps F K).msgSerialize sOut.msg index with
     | [] => (Except.error (.panic .sendMsgEmpty) : SpqrApiResult Send)
     | b0 :: _ =>
       if (b0 != Version.v1.toU8) = true then Except.error (.panic .sendMsgBadVersion)
       else
         Except.ok
           { state := (spqrDeps F K).encodeState
               { inner := some ((spqrDeps F K).statesIntoPb sOut.state)
                 versionNegotiation := vn
                 chain := chainPb }
             msg := (spqrDeps F K).msgSerialize sOut.msg index
             key := if msgKey.isEmpty = true then none else some msgKey }) =
    .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState
            { inner := some (.v1 sOut.state.into_pb)
              versionNegotiation := vn
              chain := chainPb }
          msg := sOut.msg.serialize index
          key := if msgKey.isEmpty then none else some msgKey } := by
  obtain ⟨tl, hcons⟩ := message_serialize_cons_one sOut.msg index
  have hms : (spqrDeps F K).msgSerialize sOut.msg index = sOut.msg.serialize index := rfl
  rw [hms]
  generalize hs : sOut.msg.serialize index = bs at hcons ⊢
  subst hcons
  have hv1 : ((1#8 : BitVec 8) != Version.v1.toU8) = false := by decide
  simp only [hv1, Bool.false_eq_true, ↓reduceIte]
  have henc := encodeState_spqrDeps_eq F K sOut.state.into_pb vn chainPb
  dsimp only [spqrDeps] at henc ⊢
  rw [henc]

theorem sendAfterStates_chainFromPb_err {F : ShaCompress} {K : MlKem}
    {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    {cPb : ChainPB} {err : Error}
    (hch : stPb.chain = some cPb) (hfp : Chain.fromPb cPb = .error err) :
    sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .error (.err err) := by
  unfold sendAfterStates pqRatchetStateToPb
  simp [hch, hfp, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError, Bind.bind, Except.bind]

theorem sendAfterStates_missing_chain_vn {F : ShaCompress} {K : MlKem}
    {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    (hch : stPb.chain = none) (hvn : stPb.versionNegotiation = none) :
    sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .error (.err .chainNotAvailable) := by
  unfold sendAfterStates pqRatchetStateToPb
  simp [hch, hvn, Bind.bind, Except.bind]

theorem sendAfterStates_vn_le_zero {F : ShaCompress} {K : MlKem}
    {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    {vn : VersionNegotiationPB}
    (hch : stPb.chain = none) (hvn : stPb.versionNegotiation = some vn)
    (hle : Version.v0.toI32.slt vn.minVersion = false)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p)) :
    sOut.key = none ∧
    sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state =
      .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState
              { inner := some (.v1 sOut.state.into_pb)
                versionNegotiation := some vn
                chain := none }
            msg := sOut.msg.serialize 0#32
            key := none } := by
  cases hkey : sOut.key with
  | some es =>
    exfalso
    apply hnp .sendKeySomeWithoutChain
    unfold sendAfterStates pqRatchetStateToPb
    simp [hch, hvn, hle, hkey, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | none =>
    refine ⟨rfl, ?_⟩
    unfold sendAfterStates
    have hpb_ch : (pqRatchetStateToPb stPb).chain = none := by simp [pqRatchetStateToPb, hch]
    have hpb_vn : (pqRatchetStateToPb stPb).versionNegotiation = some vn := by
      simp [pqRatchetStateToPb, hvn]
    rw [hpb_ch, hpb_vn]
    dsimp only [spqrDeps, Bind.bind, Except.bind, Pure.pure, Except.pure, Option.isNone]
    rw [hle]
    try dsimp only
    have hser := serialize_tail_ok F K (some vn) sOut 0#32 [] none
    dsimp only [spqrDeps] at hser
    exact hser

theorem sendAfterStates_chainFromVn_err {F : ShaCompress} {K : MlKem}
    {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    {vn : VersionNegotiationPB} {err : Error}
    (hch : stPb.chain = none) (hvn : stPb.versionNegotiation = some vn)
    (hgt : Version.v0.toI32.slt vn.minVersion = true)
    (hcv : chainFromVersionNegotiation (spqrHkdfWith F) vn = .error err) :
    sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .error (.err err) := by
  unfold sendAfterStates pqRatchetStateToPb
  simp [hch, hvn, hgt, hcv, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    Bind.bind, Except.bind]

/-- Witness that `sendAfterStates` produced initial chain `ch0` via `Chain::from_pb` or
`chain_from_version_negotiation`. -/
@[expose] def Chain0Reached (F : ShaCompress) (stPb : PqRatchetState) (ch0 : Chain) : Prop :=
  (∃ cPb, stPb.chain = some cPb ∧ Chain.fromPb cPb = .ok ch0) ∨
  (stPb.chain = none ∧ ∃ vn, stPb.versionNegotiation = some vn ∧
    Version.v0.toI32.slt vn.minVersion = true ∧
    chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch0)

private theorem sendAfterStates_eq_after_chain0 {F : ShaCompress} {K : MlKem}
    {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {ch0 : Chain}
    (hc0 : Chain0Reached F stPb ch0) :
    sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state =
    (match sOut.key with
     | none =>
       if sOut.msg.epoch == 0#64 then
         Except.error (.panic .sendEpochUnderflow)
       else
         match SpqrApiResult.ofChainResult
           (Chain.sendKey (spqrHkdfWith F) ch0 (sOut.msg.epoch - 1#64)) with
         | .error e => .error e
         | .ok (chain2, (idx, mk)) =>
           Except.ok
             { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState
                 { inner := some (.v1 sOut.state.into_pb)
                   versionNegotiation := stPb.versionNegotiation
                   chain := some chain2.intoPb }
               msg := sOut.msg.serialize idx
               key := if mk.isEmpty then none else some mk }
     | some es =>
       match Chain.addEpoch (spqrHkdfWith F) ch0 es with
       | .error cp => .error (.panic (.chain cp))
       | .ok ch1 =>
         if sOut.msg.epoch == 0#64 then
           Except.error (.panic .sendEpochUnderflow)
         else
           match SpqrApiResult.ofChainResult
             (Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64)) with
           | .error e => .error e
           | .ok (chain2, (idx, mk)) =>
             Except.ok
               { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState
                   { inner := some (.v1 sOut.state.into_pb)
                     versionNegotiation := stPb.versionNegotiation
                     chain := some chain2.intoPb }
                 msg := sOut.msg.serialize idx
                 key := if mk.isEmpty then none else some mk }) := by
  unfold sendAfterStates
  have hpb_vn : (pqRatchetStateToPb stPb).versionNegotiation = stPb.versionNegotiation := rfl
  rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
  · have hpb_ch : (pqRatchetStateToPb stPb).chain = some cPb := by simp [pqRatchetStateToPb, hch]
    rw [hpb_ch, hpb_vn]
    dsimp only [spqrDeps, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hfp]
    cases sOut.key with
    | none =>
      dsimp only
      split
      · rfl
      · cases Chain.sendKey (spqrHkdfWith F) ch0 (sOut.msg.epoch - 1#64) with
        | error ce => cases ce <;> rfl
        | ok p =>
          rcases p with ⟨chain2, idx, mk⟩
          have hser := serialize_tail_ok F K stPb.versionNegotiation sOut idx mk (some chain2.intoPb)
          dsimp only [spqrDeps] at hser
          exact hser
    | some es =>
      dsimp only
      cases Chain.addEpoch (spqrHkdfWith F) ch0 es with
      | error _ => rfl
      | ok ch1 =>
        dsimp only
        split
        · rfl
        · cases Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) with
          | error ce => cases ce <;> rfl
          | ok p =>
            rcases p with ⟨chain2, idx, mk⟩
            have hser := serialize_tail_ok F K stPb.versionNegotiation sOut idx mk (some chain2.intoPb)
            dsimp only [spqrDeps] at hser
            exact hser
  · have hpb_ch : (pqRatchetStateToPb stPb).chain = none := by simp [pqRatchetStateToPb, hch]
    rw [hpb_ch, hpb_vn, hvn]
    dsimp only [spqrDeps, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hgt]
    simp only [↓reduceIte]
    rw [hcv]
    cases sOut.key with
    | none =>
      dsimp only
      split
      · rfl
      · cases Chain.sendKey (spqrHkdfWith F) ch0 (sOut.msg.epoch - 1#64) with
        | error ce => cases ce <;> rfl
        | ok p =>
          rcases p with ⟨chain2, idx, mk⟩
          have hser := serialize_tail_ok F K (some vn) sOut idx mk (some chain2.intoPb)
          dsimp only [spqrDeps] at hser
          exact hser
    | some es =>
      dsimp only
      cases Chain.addEpoch (spqrHkdfWith F) ch0 es with
      | error _ => rfl
      | ok ch1 =>
        dsimp only
        split
        · rfl
        · cases Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) with
          | error ce => cases ce <;> rfl
          | ok p =>
            rcases p with ⟨chain2, idx, mk⟩
            have hser := serialize_tail_ok F K (some vn) sOut idx mk (some chain2.intoPb)
            dsimp only [spqrDeps] at hser
            exact hser

theorem addEpoch_ok_of_chain0 {F : ShaCompress} {K : MlKem}
    {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    {ch0 : Chain} {es : EpochSecret}
    (hc0 : Chain0Reached F stPb ch0) (hkey : sOut.key = some es)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p)) :
    ∃ ch1, Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧
      ch1.links.length = ch0.links.length + 1 := by
  have heq := sendAfterStates_eq_after_chain0 (K := K) (sOut := sOut) hc0
  cases hadd : Chain.addEpoch (spqrHkdfWith F) ch0 es with
  | error cp =>
    exfalso
    apply hnp (.chain cp)
    rw [heq, hkey]
    dsimp only
    rw [hadd]
  | ok ch1 =>
    refine ⟨ch1, rfl, ?_⟩
    unfold Chain.addEpoch at hadd
    split at hadd <;> [contradiction; skip]
    split at hadd <;> [contradiction; skip]
    injection hadd with hch1
    rw [← hch1]
    simp

/-- Witness that `sendAfterStates` reached `ch1` after optional `Chain::add_epoch`. -/
@[expose] def Chain1Reached (F : ShaCompress) (stPb : PqRatchetState)
    (optKey : Option EpochSecret) (ch1 : Chain) : Prop :=
  ∃ ch0, Chain0Reached F stPb ch0 ∧
    match optKey with
    | none => ch1 = ch0
    | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1

theorem sendKey_step_of_chain1 {F : ShaCompress} {K : MlKem}
    {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {ch1 : Chain}
    (hc1 : Chain1Reached F stPb sOut.key ch1)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p)) :
    sOut.msg.epoch ≠ 0#64 ∧
    ((∃ err,
        Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) = .error (.err err) ∧
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
          sOut.msg sOut.key sOut.state = .error (.err err)) ∨
     (∃ ch2 idx msgKey,
        Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) = .ok (ch2, (idx, msgKey)) ∧
        ch2.links.length ≤ ch1.links.length ∧
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
          sOut.msg sOut.key sOut.state =
          .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState
                  { inner := some (.v1 sOut.state.into_pb)
                    versionNegotiation := stPb.versionNegotiation
                    chain := some ch2.intoPb }
                msg := sOut.msg.serialize idx
                key := if msgKey.isEmpty then none else some msgKey })) := by
  rcases hc1 with ⟨ch0, hc0, hstep1⟩
  have heq := sendAfterStates_eq_after_chain0 (K := K) (sOut := sOut) hc0
  have heq1 :
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
        sOut.msg sOut.key sOut.state =
      (if sOut.msg.epoch == 0#64 then
         Except.error (.panic .sendEpochUnderflow)
       else
         match SpqrApiResult.ofChainResult
           (Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64)) with
         | .error e => .error e
         | .ok (chain2, (idx, mk)) =>
           Except.ok
             { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState
                 { inner := some (.v1 sOut.state.into_pb)
                   versionNegotiation := stPb.versionNegotiation
                   chain := some chain2.intoPb }
               msg := sOut.msg.serialize idx
               key := if mk.isEmpty then none else some mk }) := by
    rw [heq]
    cases hkey : sOut.key with
    | none => rw [hkey] at hstep1; subst hstep1; rfl
    | some es =>
      rw [hkey] at hstep1
      dsimp only at hstep1 ⊢
      rw [hstep1]
  have hep : sOut.msg.epoch ≠ 0#64 := by
    intro h0
    apply hnp .sendEpochUnderflow
    rw [heq1, h0]; rfl
  have hep_f : (sOut.msg.epoch == 0#64) = false := beq_false_of_ne hep
  refine ⟨hep, ?_⟩
  cases hsk : Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) with
  | error ce =>
    cases ce with
    | err err =>
      left
      refine ⟨err, rfl, ?_⟩
      rw [heq1, hep_f, hsk]; rfl
    | panic cp =>
      exfalso
      apply hnp (.chain cp)
      rw [heq1, hep_f, hsk]; rfl
  | ok res =>
    rcases res with ⟨ch2, idx, msgKey⟩
    right
    refine ⟨ch2, idx, msgKey, rfl, ?_, ?_⟩
    · unfold Chain.sendKey at hsk
      split at hsk <;> [contradiction; skip]
      cases heidx : ch1.epochIdx (sOut.msg.epoch - 1#64) with
      | error _ =>
        simp [heidx, CryptoVerification.LibsignalSpqrV1.ChainResult.ofError,
          Bind.bind, Except.bind] at hsk
      | ok idx0 =>
        simp only [heidx, CryptoVerification.LibsignalSpqrV1.ChainResult.ofError,
          Bind.bind, Except.bind] at hsk
        have hlen1 :
            (if ch1.sendEpoch != (sOut.msg.epoch - 1#64) then
               let dropCount := idx0 - CryptoVerification.LibsignalSpqrV1.EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH
               let epochIndex' := idx0 - dropCount
               ({ ch1 with sendEpoch := sOut.msg.epoch - 1#64
                           links := CryptoVerification.LibsignalSpqrV1.Chain.clearSendNextPrefix
                             epochIndex' (ch1.links.drop dropCount) }, epochIndex')
             else (ch1, idx0)).1.links.length ≤ ch1.links.length := by
          split
          · have hclr : ∀ k (ls : List ChainEpoch),
                (CryptoVerification.LibsignalSpqrV1.Chain.clearSendNextPrefix k ls).length = ls.length := by
              intro k ls
              induction k generalizing ls with
              | zero => simp [CryptoVerification.LibsignalSpqrV1.Chain.clearSendNextPrefix]
              | succ k' ih =>
                cases ls with
                | nil => simp [CryptoVerification.LibsignalSpqrV1.Chain.clearSendNextPrefix]
                | cons hd tl =>
                  simp [CryptoVerification.LibsignalSpqrV1.Chain.clearSendNextPrefix, ih]
            simp [hclr]
          · exact Nat.le_refl _
        generalize hp1 : (if ch1.sendEpoch != (sOut.msg.epoch - 1#64) then _ else (ch1, idx0)) = p1 at hsk hlen1
        rcases p1 with ⟨self1, eIdx⟩
        dsimp only at hsk hlen1
        cases hget : self1.links[eIdx]? with
        | none => rw [hget] at hsk; contradiction
        | some link =>
          rw [hget] at hsk
          cases hn : link.send.nextKey (spqrHkdfWith F) with
          | error _ =>
            simp [hn, CryptoVerification.LibsignalSpqrV1.ChainResult.ofPanic] at hsk
          | ok nk =>
            simp only [hn, CryptoVerification.LibsignalSpqrV1.ChainResult.ofPanic,
              Pure.pure, Except.pure] at hsk
            injection hsk with hpair
            injection hpair with hch2 _
            rw [← hch2]
            simpa using hlen1
    · rw [heq1, hep_f, hsk]; rfl

theorem linksFromPb_length_eq {pbs : List CryptoVerification.LibsignalSpqrV1.ChainEpochPB}
    {links : List ChainEpoch} (h : Chain.linksFromPb pbs = .ok links) :
    links.length = pbs.length := by
  induction pbs generalizing links with
  | nil =>
    simp only [Chain.linksFromPb, Except.ok.injEq] at h
    subst h; rfl
  | cons ep rest ih =>
    unfold Chain.linksFromPb at h
    cases hs : ep.send with
    | none => simp [hs, Bind.bind, Except.bind] at h
    | some s =>
      simp only [hs, Bind.bind, Except.bind] at h
      cases hsf : CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.fromPb s with
      | error _ => simp [hsf] at h
      | ok cs =>
        simp only [hsf] at h
        cases hr : ep.recv with
        | none => simp [hr] at h
        | some r =>
          simp only [hr] at h
          cases hrf : CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.fromPb r with
          | error _ => simp [hrf] at h
          | ok cr =>
            simp only [hrf] at h
            cases htl : Chain.linksFromPb rest with
            | error _ => simp [htl] at h
            | ok tl =>
              simp only [htl, Pure.pure, Except.pure, Except.ok.injEq] at h
              subst h
              simp [ih htl]

theorem chainFromPb_links_len {cPb : ChainPB} {ch0 : Chain}
    (h : Chain.fromPb cPb = .ok ch0) :
    ch0.links.length = cPb.links.length := by
  unfold Chain.fromPb at h
  cases hd : Direction.fromI32? cPb.direction with
  | none => simp [hd, Bind.bind, Except.bind] at h
  | some dir =>
    simp only [hd, Bind.bind, Except.bind] at h
    cases hl : Chain.linksFromPb cPb.links with
    | error _ => simp [hl] at h
    | ok links =>
      simp only [hl] at h
      cases hp : cPb.params with
      | none => simp [hp] at h
      | some params =>
        simp only [hp, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact linksFromPb_length_eq hl

theorem chainFromVn_links_len {hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn}
    {vn : VersionNegotiationPB} {ch0 : Chain}
    (h : chainFromVersionNegotiation hkdf vn = .ok ch0) :
    ch0.links.length = 1 := by
  unfold chainFromVersionNegotiation at h
  cases hd : Direction.fromI32? vn.direction with
  | none => simp [hd, Bind.bind, Except.bind] at h
  | some dir =>
    simp only [hd, Bind.bind, Except.bind] at h
    cases hp : vn.chainParams with
    | none => simp [hp] at h
    | some params =>
      simp only [hp] at h
      unfold Chain.new at h
      dsimp only at h
      injection h with hch0
      rw [← hch0]
      rfl

/-! ## 2. Branch-Exact Heap & Stack Budgets (`0x0c00..0x1004` & `0x1188..0x11fc`) -/

@[expose] def sendAfterChain0Cost (F : ShaCompress)
    (addEpochCost : Nat → Nat) (sendKeyCost : Nat) (intoPbCost : Nat → Nat)
    (tailCost : Nat) (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (ch0 : Chain) : Nat :=
  let addCost := match sOut.key with
    | none => 0
    | some _ => addEpochCost ch0.links.length
  addCost + sendKeyCost +
  let ch1? : Option Chain := match sOut.key with
    | none => some ch0
    | some es => (Chain.addEpoch (spqrHkdfWith F) ch0 es).toOption
  match ch1? with
  | none => 0
  | some ch1 =>
    match Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) with
    | .error _ => 0
    | .ok (ch2, _) => intoPbCost (112 * ch2.links.length) + tailCost

@[expose] def sendChainPhysNeed (F : ShaCompress) (B : CliSpqrSendBudgets)
    (encodePhysNeed : Nat) (stPb : PqRatchetState)
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) : Nat :=
  let tailPhys := B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed
  match stPb.chain with
  | some cPb =>
    match Chain.fromPb cPb with
    | .error _ => 0
    | .ok ch0 =>
      sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys optAllocPhysCost
        tailPhys sOut ch0
  | none =>
    match stPb.versionNegotiation with
    | none => 0
    | some vn =>
      if Version.v0.toI32.slt vn.minVersion then
        B.chainFromVnPhys +
        match chainFromVersionNegotiation (spqrHkdfWith F) vn with
        | .error _ => 0
        | .ok ch0 =>
          sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys optAllocPhysCost
            tailPhys sOut ch0
      else
        tailPhys

@[expose] def sendChainSlotsNeed (F : ShaCompress) (B : CliSpqrSendBudgets)
    (encodeSlotsNeed : Nat) (stPb : PqRatchetState)
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) : Nat :=
  let tailSlots := B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed
  match stPb.chain with
  | some cPb =>
    match Chain.fromPb cPb with
    | .error _ => 0
    | .ok ch0 =>
      sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots optAllocSlotsCost
        tailSlots sOut ch0
  | none =>
    match stPb.versionNegotiation with
    | none => 0
    | some vn =>
      if Version.v0.toI32.slt vn.minVersion then
        B.chainFromVnSlots +
        match chainFromVersionNegotiation (spqrHkdfWith F) vn with
        | .error _ => 0
        | .ok ch0 =>
          sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots optAllocSlotsCost
            tailSlots sOut ch0
      else
        tailSlots

/-- Callee stack budget covering every external/local `BL` in `0x0c00..0x1004` & `0x1188..0x11fc`. -/
@[expose] def sendChainCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) : Nat :=
  Nat.max (256 + m.freeStackNeed)
    (Nat.max (352 + m.mallocStackNeed + m.freeStackNeed)
      (Nat.max B.chainFromVnStack
        (Nat.max B.chainAddEpochStack
          (Nat.max B.chainSendKeyStack
            (Nat.max B.msgSerializeStack B.statesIntoPbStack)))))

theorem sendChainCalleeStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {B : CliSpqrSendBudgets} {calleeStack : Nat}
    (h : sendChainCalleeStack m B ≤ calleeStack) :
    256 + m.freeStackNeed ≤ calleeStack ∧
    352 + m.mallocStackNeed + m.freeStackNeed ≤ calleeStack ∧
    64 + m.freeStackNeed ≤ calleeStack ∧
    32 + m.freeStackNeed ≤ calleeStack ∧
    m.freeStackNeed ≤ calleeStack ∧
    B.chainFromVnStack ≤ calleeStack ∧
    B.chainAddEpochStack ≤ calleeStack ∧
    B.chainSendKeyStack ≤ calleeStack ∧
    B.msgSerializeStack ≤ calleeStack ∧
    B.statesIntoPbStack ≤ calleeStack := by
  unfold sendChainCalleeStack at h
  simp only [Nat.max_le] at h
  omega

/-! ## 3. BitVec Branch Conditions (`cmn x23, #1`, `cmp w8, #0`) -/

theorem ofNat64_ne_niche {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n ≠ vecNoneNicheWord := by
  intro h
  have h1 := congrArg BitVec.toNat h
  simp only [vecNoneNicheWord, BitVec.toNat_ofNat] at h1
  have hm : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [hm] at h1
  omega

theorem slt_zero_i32_iff (v : BitVec 32) :
    Version.v0.toI32.slt v = !(v.sle 0#32) := by
  change decide ((0#32).toInt < v.toInt) = !decide (v.toInt ≤ (0#32).toInt)
  rw [show (0#32 : BitVec 32).toInt = 0 from rfl]
  by_cases h : (0 : Int) < v.toInt
  · have hle : ¬ v.toInt ≤ 0 := by omega
    simp [h, hle]
  · have hle : v.toInt ≤ 0 := by omega
    simp [h, hle]

end LibsignalBinary.Proofs.Cli.SpqrSendChainPure
