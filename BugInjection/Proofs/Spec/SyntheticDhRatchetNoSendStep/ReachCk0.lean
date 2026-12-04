/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.DefsI0 -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common443.CompRTag
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.ShaMacLaws
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge

/-!
# `ReachablePqxdhSession dhP0` Invariant Ruling Out `dhCk0Bytes`

Proves that no `ReachablePqxdhSession dhP0` (whether initiator or responder) can ever hold
`senderChain.chainKey.key = dhCk0Bytes` (`afe3ec71...`): every constructor either sets
`senderChain.chainKey.key` via `rootKdf` (47-byte HMAC message) or `chainHmac` (1-byte HMAC message),
while `dhCk0Bytes` is an untagged HMAC output on a 79-byte PQXDH message
(`ShaMacLaws.hmacWith_msg_inj_of_untaggedE`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.ReachCk0

open CryptoGames.HKDF (bytesToKey32 hkdf hkdfBlocks hkdfExpand hkdfExtract)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey GhostState MessageKeyGenerator Mut OutgoingTripleRatchet Params RatchetState
  ReceiverChain SenderChain SessionState SignalMessage SignalProtocolError TripleRatchet
  initializeInitiatorSession initializeRecipientSession liftE rootCreateChain zoom
)
open CryptoGames.Ratchet (chainHmac chainKeySeed createChain rootKdf rootSalt whisperRatchetInfo)
open CryptoVerification.E2E (
  LocalIdentity PEParams ReachablePqxdhSession RecordExtras initiateState pqxdhSessionParams
  pqxdhSpqrSession recvPrekeyState
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (leBytes)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compTag4)
open Symbolic.BugInjection.Proofs.Common443.CompRTag (sha256With_length)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0 (
  dhRatchetHooks0 dhRatchetI0
)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.ShaMacLaws (
  FE hmacWith_msg_inj_of_untaggedE
)
open Symbolic.Swarm.CREF.Cli (keyToBytes32_bytesToKey32)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-- `PEParams` view of `dhRatchetHooks0`. -/
@[expose] def dhP0 : PEParams := ⟨dhRatchetHooks0.C, dhRatchetHooks0.Q⟩

/-- The PQXDH initial chain key (`ck0`, 32 bytes) left unrotated in Bob's `sender_chain` by the
mutant's omitted sending half-step. -/
@[expose] def dhCk0Bytes : HwBytes :=
  leBytes 32 0xe44d7386028958b64ebb5f751324b0e67d621f120eeea63263e77b2c71ece3af

private def dhPqxdhPrk : HwBytes :=
  leBytes 32 0xec19597384b08680a028b22d7cc7f415e6979b2ee95643f6b6e07905d9c622df

private def dhCk0Msg : HwBytes :=
  leBytes 79 0x2343230312d524542594b2d534c4154535952435f3635322d4148535f3931353532585f747865547265707369685761ee114c7c6218231d5dc8989c493e319e457ca30a25aa7f31b40835507e86c9

private theorem dhCk0_eq_hmac : ByteSpecs.hmacWith FE dhPqxdhPrk dhCk0Msg = dhCk0Bytes := by
  decide +kernel

private theorem dhCk0_untagged : dhCk0Bytes.take 4 ≠ compTag4 := by
  decide

private theorem dhCk0Msg_length : dhCk0Msg.length = 79 := by
  decide

private theorem hmacWith_eq_byteSpecs (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (k m : HwBytes) :
    CryptoGames.HMAC.hmacWith F k m = ByteSpecs.hmacWith F k m := rfl

private theorem hmacWith_length (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (k m : HwBytes) :
    (CryptoGames.HMAC.hmacWith F k m).length = 32 := by
  rw [hmacWith_eq_byteSpecs]
  unfold ByteSpecs.hmacWith
  exact sha256With_length F _

private theorem hmacWith_ne_ck0_of_len_ne_79 (k m : HwBytes) (hlen : m.length ≠ 79) :
    CryptoGames.HMAC.hmacWith FE k m ≠ dhCk0Bytes := by
  intro heq
  rw [hmacWith_eq_byteSpecs] at heq
  have huntag : (ByteSpecs.hmacWith FE dhPqxdhPrk dhCk0Msg).take 4 ≠ compTag4 := by
    rw [dhCk0_eq_hmac]; exact dhCk0_untagged
  have hm := hmacWith_msg_inj_of_untaggedE huntag (dhCk0_eq_hmac.trans heq.symm)
  exact hlen ((congrArg List.length hm.symm).trans dhCk0Msg_length)

private theorem dhP0_F_eq : dhP0.C.F = FE := rfl

private theorem chainHmac_ne_ck0 (ck : BitVec 256) :
    keyToBytes32 (bytesToKey32 (chainHmac FE ck chainKeySeed)) ≠ dhCk0Bytes := by
  unfold chainHmac
  rw [keyToBytes32_bytesToKey32 (hmacWith_length FE _ _)]
  exact hmacWith_ne_ck0_of_len_ne_79 _ [chainKeySeed] (by decide)

private theorem whisperRatchetInfo_length : whisperRatchetInfo.length = 14 := by
  decide

private theorem rootKdf_snd_ne_ck0 (rk : BitVec 256) (ikm : HwBytes) :
    keyToBytes32 (rootKdf FE rk ikm).2 ≠ dhCk0Bytes := by
  unfold rootKdf hkdf hkdfExpand
  change keyToBytes32 (bytesToKey32
    (((hkdfBlocks FE (hkdfExtract FE (rootSalt rk) ikm) whisperRatchetInfo 2).flatten.take 64).drop 32 |>.take 32))
      ≠ dhCk0Bytes
  set prk := hkdfExtract FE (rootSalt rk) ikm
  set t1 := CryptoGames.HMAC.hmacWith FE prk ([] ++ whisperRatchetInfo ++ [1#8])
  set t2 := CryptoGames.HMAC.hmacWith FE prk (t1 ++ whisperRatchetInfo ++ [2#8])
  have hblk : hkdfBlocks FE prk whisperRatchetInfo 2 = [t1, t2] := rfl
  have ht1 : t1.length = 32 := hmacWith_length FE _ _
  have ht2 : t2.length = 32 := hmacWith_length FE _ _
  have hslice : ((([t1, t2].flatten.take 64).drop 32).take 32) = t2 := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    have h64 : (t1 ++ t2).length = 64 := by rw [List.length_append, ht1, ht2]
    have htake64 : (t1 ++ t2).take 64 = t1 ++ t2 := List.take_of_length_le h64.le
    rw [htake64, List.drop_left' ht1, List.take_of_length_le ht2.le]
  rw [hblk, hslice, keyToBytes32_bytesToKey32 ht2]
  refine hmacWith_ne_ck0_of_len_ne_79 prk (t1 ++ whisperRatchetInfo ++ [2#8]) ?_
  simp only [List.length_append, List.length_singleton, ht1, whisperRatchetInfo_length]
  omega

private theorem rootCreateChain_snd_ne_ck0 {rk : BitVec 256}
    {their : CryptoGames.LibsignalSession.PublicKey}
    {our : CryptoGames.LibsignalSession.PrivateKey}
    {rk' : BitVec 256} {ck' : ChainKey}
    (h : rootCreateChain dhP0.C rk their our = .ok (rk', ck')) :
    keyToBytes32 ck'.key ≠ dhCk0Bytes := by
  unfold rootCreateChain createChain at h
  dsimp only at h
  split_ifs at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩
  exact rootKdf_snd_ne_ck0 rk _

/-! ## `Mut.exec` Monadic Unfolding Helpers for `senderChain` -/

private theorem exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with
      | (.ok a, s') => Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  change (match m s with | (a, s') => ExceptT.bindCont f a s') =
    (match m s with | (.ok a, s') => f a s' | (.error e, s') => (.error e, s'))
  cases m s with
  | mk r s' => cases r <;> rfl

private theorem exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
private theorem exec_set {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ PUnit) s = (.ok ⟨⟩, s') := rfl
private theorem exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
private theorem exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
private theorem exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl
private theorem exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    Mut.exec (modify f : Mut σ PUnit) s = (.ok ⟨⟩, f s) := rfl
private theorem exec_modifyGet {σ α : Type} (f : σ → α × σ) (s : σ) :
    Mut.exec (modifyGet f : Mut σ α) s = (.ok (f s).1, (f s).2) := rfl
private theorem exec_zoom {σ τ α : Type} (proj : σ → τ) (inj : σ → τ → σ)
    (m : Mut τ α) (s : σ) :
    Mut.exec (zoom proj inj m) s =
      let (r, t) := Mut.exec m (proj s)
      (r, inj s t) := by
  unfold zoom
  simp only [exec_bind, exec_get, exec_set, exec_liftE]

private theorem storeSkippedKey_senderChain (their : CryptoGames.LibsignalSession.PublicKey)
    (key : MessageKeyGenerator) (s : RatchetState) :
    (Mut.exec (RatchetState.storeSkippedKey their key) s).2.senderChain = s.senderChain := by
  unfold RatchetState.storeSkippedKey
  simp only [exec_bind, exec_get]
  cases s.findReceiverChainIndex their with
  | none => rfl
  | some idx =>
    dsimp only
    cases s.receiverChains[idx]? with
    | none => simp [exec_throw]
    | some c => simp [exec_set]

private theorem takeSkippedKey_senderChain (their : CryptoGames.LibsignalSession.PublicKey)
    (counter : BitVec 32) (s : RatchetState) :
    (Mut.exec (RatchetState.takeSkippedKey their counter) s).2.senderChain = s.senderChain := by
  unfold RatchetState.takeSkippedKey
  simp only [exec_bind, exec_get]
  cases s.findReceiverChainIndex their with
  | none => rfl
  | some idx =>
    dsimp only
    cases s.receiverChains[idx]? with
    | none => simp [exec_throw]
    | some c =>
      dsimp only
      cases c.messageKeys.findIdx? (fun mk => mk.counter == counter) with
      | none => rfl
      | some pos =>
        dsimp only
        cases c.messageKeys[pos]? with
        | none => simp [exec_throw]
        | some key => rfl

private theorem setReceiverChainKey_senderChain (their : CryptoGames.LibsignalSession.PublicKey)
    (ck : ChainKey) (s : RatchetState) :
    (Mut.exec (RatchetState.setReceiverChainKey their ck) s).2.senderChain = s.senderChain := by
  unfold RatchetState.setReceiverChainKey
  simp only [exec_bind, exec_get]
  cases s.findReceiverChainIndex their with
  | none => rfl
  | some idx =>
    dsimp only
    cases s.receiverChains[idx]? with
    | none => simp [exec_throw]
    | some c => simp [exec_set]

private theorem advanceChain_senderChain (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (their : CryptoGames.LibsignalSession.PublicKey) (counter : BitVec 32) :
    ∀ (fuel : Nat) (ck : ChainKey) (s : RatchetState),
      (Mut.exec (RatchetState.advanceChain F their counter fuel ck) s).2.senderChain =
        s.senderChain
  | 0, _, _ => rfl
  | fuel + 1, ck, s => by
    unfold RatchetState.advanceChain
    split_ifs with hlt
    · simp only [exec_bind]
      rcases hst : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) s with ⟨r, s1⟩
      have hs1 : s1.senderChain = s.senderChain := by
        have := storeSkippedKey_senderChain their (ck.messageKeys F) s; rw [hst] at this; exact this
      cases r with
      | error e => exact hs1
      | ok _ =>
        dsimp only
        simp only [exec_liftE]
        cases ck.nextChainKey F with
        | error e => exact hs1
        | ok ck' => exact (advanceChain_senderChain F their counter fuel ck' s1).trans hs1
    · rfl

private theorem consumeMessageKey_senderChain (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (their : CryptoGames.LibsignalSession.PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (mt : CryptoGames.LibsignalSession.MessageType) (s : RatchetState) :
    (Mut.exec (RatchetState.consumeMessageKey F their ck counter mt) s).2.senderChain =
      s.senderChain := by
  unfold RatchetState.consumeMessageKey
  dsimp +zetaHave only
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte, exec_bind]
    rcases ht : Mut.exec (RatchetState.takeSkippedKey their counter) s with ⟨r, s1⟩
    have hs1 : s1.senderChain = s.senderChain := by
      have := takeSkippedKey_senderChain their counter s; rw [ht] at this; exact this
    cases r with
    | error _ => exact hs1
    | ok opt => cases opt <;> simpa [exec_bind, exec_pure, exec_throw] using hs1
  · simp only [hlt, ↓reduceIte, exec_bind, exec_get]
    by_cases hj : s.maxForwardJumps < (counter - ck.index).toNat
    · simp only [hj, ↓reduceIte, exec_bind, exec_throw]
    · simp only [hj, ↓reduceIte, exec_bind]
      rcases ha : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) s with
        ⟨r, s1⟩
      have hs1 : s1.senderChain = s.senderChain := by
        have := advanceChain_senderChain F their counter (counter - ck.index).toNat ck s
        rw [ha] at this; exact this
      cases r with
      | error _ => exact hs1
      | ok ck' =>
        simp only [exec_liftE]
        cases ck'.nextChainKey F with
        | error _ => exact hs1
        | ok ck'' =>
          dsimp only
          rcases hset : Mut.exec (RatchetState.setReceiverChainKey their ck'') s1 with ⟨r2, s2⟩
          have hs2 : s2.senderChain = s1.senderChain := by
            have := setReceiverChainKey_senderChain their ck'' s1; rw [hset] at this; exact this
          cases r2 with
          | error _ => exact hs2.trans hs1
          | ok _ => exact hs2.trans hs1

private theorem dhRatchetStep_ok_senderChain_ne_ck0
    {their : CryptoGames.LibsignalSession.PublicKey} {coins : BitVec 256}
    {s s' : RatchetState} {ck : ChainKey}
    (h : Mut.exec (RatchetState.dhRatchetStep dhP0.C their coins) s = (.ok ck, s')) :
    ∀ sc, s'.senderChain = some sc → keyToBytes32 sc.chainKey.key ≠ dhCk0Bytes := by
  unfold RatchetState.dhRatchetStep at h
  simp only [exec_bind, exec_get] at h
  cases hsc : s.senderChain with
  | none => simp [hsc, exec_throw] at h
  | some sc0 =>
    simp only [hsc, RatchetState.takeRootKey, exec_bind, exec_modifyGet, exec_liftE] at h
    cases hrc1 : rootCreateChain dhP0.C s.rootKey their sc0.ratchetKey.privateKey with
    | error e => simp [hrc1] at h
    | ok p1 =>
      rcases p1 with ⟨newRk, recvCk⟩
      simp only [hrc1] at h
      cases hrc2 : rootCreateChain dhP0.C newRk their
          (CryptoGames.LibsignalSession.KeyPair.generate dhP0.C coins).privateKey with
      | error e => simp [hrc2] at h
      | ok p2 =>
        rcases p2 with ⟨finalRk, sendCk⟩
        simp only [hrc2, exec_modify, exec_pure, Prod.mk.injEq, Except.ok.injEq] at h
        rcases h with ⟨_, rfl⟩
        intro sc hsome
        injection hsome with hsc_eq
        subst hsc_eq
        exact rootCreateChain_snd_ne_ck0 hrc2

private theorem tryDecryptFromRecord_ok_senderChain_ne_ck0
    {expected : Option HwBytes} {msg : SignalMessage}
    {mt : CryptoGames.LibsignalSession.MessageType} {rc : BitVec 256}
    {rec_ s' : SessionState HwBytes} {pt : HwBytes}
    (hprev : rec_.receiverChains = [] ∨
      ∀ sc, rec_.senderChain = some sc → keyToBytes32 sc.chainKey.key ≠ dhCk0Bytes)
    (hdec : SessionState.tryDecryptFromRecord dhP0.C (pqxdhSpqrSession dhP0)
        expected msg mt rc rec_ = (.ok pt, s')) :
    ∀ sc, s'.senderChain = some sc → keyToBytes32 sc.chainKey.key ≠ dhCk0Bytes := by
  unfold SessionState.tryDecryptFromRecord at hdec
  split_ifs at hdec with hver
  · cases hdec
  · rcases hws : Mut.exec (SessionState.tryDecryptWithState dhP0.C (pqxdhSpqrSession dhP0)
        expected msg mt rc) rec_ with ⟨r, updated⟩
    rw [hws] at hdec
    cases r with
    | error _ => cases hdec
    | ok pt' =>
      simp only [Prod.mk.injEq, Except.ok.injEq] at hdec
      rcases hdec with ⟨_, rfl⟩
      unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
        SessionState.takeRatchetState SessionState.takePqRatchetState at hws
      simp only [exec_bind, exec_modifyGet, exec_get] at hws
      cases hrem : rec_.remoteIdentity with
      | none => simp [hrem, exec_throw] at hws
      | some rem =>
        simp only [hrem, exec_pure] at hws
        set tr0 : TripleRatchet HwBytes :=
          ⟨⟨rec_.rootKey, rec_.senderChain, rec_.receiverChains, rec_.previousCounter,
            CryptoGames.LibsignalSession.maxForwardJumps⟩,
           rec_.pqRatchetState, rec_.localIdentity, rem⟩
        rcases hd : Mut.exec (TripleRatchet.decrypt dhP0.C (pqxdhSpqrSession dhP0)
            expected msg mt rc) tr0 with ⟨rd, tr1⟩
        rw [hd] at hws
        simp only [exec_liftE] at hws
        cases rd with
        | error _ => simp at hws
        | ok p' =>
          simp only [exec_modify, Prod.mk.injEq, Except.ok.injEq] at hws
          rcases hws with ⟨_, rfl⟩
          dsimp only [SessionState.clearUnacknowledgedPreKeyMessage, TripleRatchet.applyToSessionState]
          unfold TripleRatchet.decrypt TripleRatchet.onRatchet at hd
          simp only [exec_bind, exec_zoom] at hd
          rcases hens : Mut.exec (RatchetState.ensureReceiverChain dhP0.C msg.senderRatchetKey rc)
              tr0.ratchet with ⟨re, r1⟩
          rw [hens] at hd
          cases re with
          | error _ => simp at hd
          | ok ck =>
            dsimp only at hd
            rcases hcon : Mut.exec (RatchetState.consumeMessageKey dhP0.C.F msg.senderRatchetKey
                ck msg.counter mt) r1 with ⟨rc2, r2⟩
            rw [hcon] at hd
            cases rc2 with
            | error _ => simp at hd
            | ok mkg =>
              have hr2_sc : r2.senderChain = r1.senderChain := by
                have := consumeMessageKey_senderChain dhP0.C.F msg.senderRatchetKey ck msg.counter mt r1
                rw [hcon] at this; exact this
              have htr1_sc : tr1.ratchet.senderChain = r2.senderChain := by
                dsimp only at hd
                simp only [exec_get] at hd
                split_ifs at hd with hp
                · simp [exec_throw] at hd
                · cases hsp : (pqxdhSpqrSession dhP0).recv tr0.pqrState msg.pqRatchet with
                  | error b => cases b <;> simp [hsp, exec_throw] at hd
                  | ok sp =>
                    simp only [hsp, exec_bind, exec_pure] at hd
                    split_ifs at hd with hmac
                    · simp [exec_throw] at hd
                    · cases haes : CryptoGames.LibsignalSession.aesCbcDecrypt dhP0.C.D
                          (mkg.generateKeys dhP0.C.F sp.2).cipherKey
                          (mkg.generateKeys dhP0.C.F sp.2).iv msg.ciphertext with
                      | none => simp [haes, exec_throw] at hd
                      | some p0 =>
                        simp only [haes] at hd
                        cases hd
                        rfl
              rw [htr1_sc, hr2_sc]
              unfold RatchetState.ensureReceiverChain at hens
              simp only [exec_bind, exec_get, exec_liftE] at hens
              cases hfind : tr0.ratchet.findReceiverChainKey msg.senderRatchetKey with
              | error _ => simp [hfind] at hens
              | ok opt =>
                rw [hfind] at hens
                cases opt with
                | some ck0 =>
                  simp only [exec_pure, Prod.mk.injEq, Except.ok.injEq] at hens
                  rcases hens with ⟨_, rfl⟩
                  rcases hprev with hnil | hok
                  · unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex at hfind
                    change (match rec_.receiverChains.findIdx? _ with | none => Except.ok none | some _ => _) = Except.ok (some ck0) at hfind
                    rw [hnil] at hfind
                    cases hfind
                  · exact hok
                | none =>
                  exact dhRatchetStep_ok_senderChain_ne_ck0 hens

/-- Every `ReachablePqxdhSession dhP0` (whether initiator or responder) has `senderChain` key
strictly distinct from `dhCk0Bytes`. -/
theorem reachable_senderChain_ne_ck0 {me : LocalIdentity} {x : RecordExtras}
    {g : GhostState HwBytes} (hr : ReachablePqxdhSession dhP0 me x g) :
    ∀ sc, g.session.senderChain = some sc → keyToBytes32 sc.chainKey.key ≠ dhCk0Bytes := by
  induction hr with
  | initiate X P me b t x g hinit =>
    unfold initiateState at hinit
    cases hkeys : SignalPqxdh.Model.initiateKeys (CryptoVerification.E2E.modelPrims X dhP0)
        (CryptoVerification.E2E.initiateInput dhP0 me b t) with
    | none => simp [hkeys] at hinit
    | some pair =>
      rcases pair with ⟨dk, hdr⟩
      rw [hkeys] at hinit
      dsimp only at hinit
      cases hst : initializeInitiatorSession dhP0.C (pqxdhSpqrSession dhP0)
          ⟨(CryptoVerification.E2E.keyPairOf dhP0.C me.idPriv).publicKey⟩
          ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
          (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
          (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
          (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
          (bytesToKey32 ((t.toList.drop 160).take 32)) with
      | error _ => rw [hst] at hinit; cases hinit
      | ok st =>
        rw [hst] at hinit
        simp only [Option.some.injEq, Prod.mk.injEq] at hinit
        rcases hinit with ⟨_, rfl⟩
        unfold initializeInitiatorSession at hst
        dsimp +zetaHave only at hst
        cases hrc : rootCreateChain dhP0.C
            (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
            ⟨b.spkPub⟩
            (CryptoGames.LibsignalSession.KeyPair.generate dhP0.C
              (bytesToKey32 ((t.toList.drop 160).take 32))).privateKey with
        | error _ => rw [hrc] at hst; cases hst
        | ok pair2 =>
          rcases pair2 with ⟨rk', ck'⟩
          rw [hrc] at hst
          dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map] at hst
          injection hst with hst_eq
          subst hst_eq
          intro sc hsome
          dsimp only [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
            SessionState.addReceiverChain, SessionState.new] at hsome
          injection hsome with hsc_eq
          subst hsc_eq
          exact rootCreateChain_snd_ne_ck0 hrc
  | recvPrekey X P me k m rc x g pt hrecv =>
    unfold recvPrekeyState at hrecv
    cases htf : SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner with
    | error _ => simp [htf] at hrecv
    | ok inner =>
      rw [htf] at hrecv
      dsimp only at hrecv
      split_ifs at hrecv with hids
      · cases hrecv
      · cases hkeys : SignalPqxdh.Model.acceptKeys (CryptoVerification.E2E.modelPrims X dhP0)
            (CryptoVerification.E2E.acceptInput dhP0 me k m) with
        | none => rw [hkeys] at hrecv; cases hrecv
        | some dk =>
          rw [hkeys] at hrecv
          dsimp only at hrecv
          let st0 : SessionState HwBytes :=
            initializeRecipientSession (pqxdhSpqrSession dhP0)
              ⟨(CryptoVerification.E2E.keyPairOf dhP0.C me.idPriv).publicKey⟩
              ⟨⟨m.idPub⟩⟩ (CryptoVerification.E2E.keyPairOf dhP0.C k.spkPriv)
              (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
              (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
              (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
          rcases hdec : SessionState.tryDecryptFromRecord dhP0.C (pqxdhSpqrSession dhP0)
              ((pqxdhSessionParams dhP0).expectedAddrs P) inner .preKey rc st0 with ⟨res, st⟩
          change (match SessionState.tryDecryptFromRecord dhP0.C (pqxdhSpqrSession dhP0)
              ((pqxdhSessionParams dhP0).expectedAddrs P) inner .preKey rc st0 with
              | (.ok pt', st') => some (some (_, ⟨P, st', 1, [1]⟩, pt'))
              | (.error .panic, _) => none
              | (.error _, _) => some none) = some (some (x, g, pt)) at hrecv
          rw [hdec] at hrecv
          cases res with
          | error e => cases e <;> simp at hrecv
          | ok pt' =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hrecv
            rcases hrecv with ⟨_, rfl, _⟩
            exact tryDecryptFromRecord_ok_senderChain_ne_ck0 (Or.inl rfl) hdec
  | @send me x g m r _ _ ih =>
    unfold CryptoGames.LibsignalSession.Params.send
    rcases henc : SessionState.messageEncrypt (pqxdhSessionParams dhP0).C
        (pqxdhSessionParams dhP0).codec (pqxdhSessionParams dhP0).spqr
        ((pqxdhSessionParams dhP0).sendAddrs g.party) m r g.session with ⟨res, s'⟩
    cases res with
    | error _ => exact ih
    | ok msg =>
      dsimp only
      unfold SessionState.messageEncrypt at henc
      rcases hfr : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨r1, taken⟩
      rw [hfr] at henc
      cases r1 with
      | error _ => cases henc
      | ok o =>
        dsimp only at henc
        rcases he2 : Mut.exec (OutgoingTripleRatchet.encrypt (pqxdhSessionParams dhP0).C
            (pqxdhSessionParams dhP0).codec (pqxdhSessionParams dhP0).spqr m
            (g.session.encryptAddresses ((pqxdhSessionParams dhP0).sendAddrs g.party)) r) o with
          ⟨r2, o'⟩
        rw [he2] at henc
        cases r2 with
        | error _ => cases henc
        | ok msg' =>
          simp only [Prod.mk.injEq, Except.ok.injEq] at henc
          rcases henc with ⟨_, rfl⟩
          unfold OutgoingTripleRatchet.encrypt at he2
          simp only [exec_bind, exec_get] at he2
          split_ifs at he2 with hp
          · simp [exec_throw] at he2
          · cases hsp : (pqxdhSessionParams dhP0).spqr.send o.pqrState r with
            | none => simp [hsp, exec_throw] at he2
            | some triple =>
              rw [hsp] at he2
              dsimp only at he2
              cases hnext : o.senderChainKey.nextChainKey (pqxdhSessionParams dhP0).C.F with
              | error _ => simp only [hnext, exec_bind, exec_liftE] at he2; cases he2
              | ok nxt =>
                simp only [hnext, exec_bind, exec_liftE] at he2
                cases he2
                unfold OutgoingTripleRatchet.applyToSessionState
                intro sc hsome
                cases hsc_t : taken.senderChain with
                | none => simp [hsc_t] at hsome
                | some sc0 =>
                  simp only [hsc_t, Option.map_some, Option.some.injEq] at hsome
                  subst hsome
                  unfold ChainKey.nextChainKey at hnext
                  split_ifs at hnext
                  simp only [Except.ok.injEq] at hnext
                  subst hnext
                  exact chainHmac_ne_ck0 o.senderChainKey.key
  | @recv me x g g' c rc r _ _ hrcv ih =>
    unfold CryptoGames.LibsignalSession.Params.receive at hrcv
    cases htf : SignalMessage.tryFrom (pqxdhSessionParams dhP0).codec c with
    | error _ => rw [htf] at hrcv; cases hrcv
    | ok msg =>
      rw [htf] at hrcv
      dsimp only at hrcv
      rcases hdec : SessionState.tryDecryptFromRecord (pqxdhSessionParams dhP0).C
          (pqxdhSessionParams dhP0).spqr ((pqxdhSessionParams dhP0).expectedAddrs g.party) msg
          .whisper rc g.session with ⟨res, s'⟩
      rw [hdec] at hrcv
      cases res with
      | error _ => cases hrcv
      | ok pt =>
        dsimp +zetaHave only at hrcv
        simp only [Option.some.injEq, Prod.mk.injEq] at hrcv
        rcases hrcv with ⟨rfl, _⟩
        exact tryDecryptFromRecord_ok_senderChain_ne_ck0 (Or.inr ih) hdec

end

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.ReachCk0
