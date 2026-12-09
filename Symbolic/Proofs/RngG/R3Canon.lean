/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.TripleRatchet.Seeds.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.ModelW -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.CliPureBytes
import Symbolic.Proofs.RngG.R3ModelInv
public import LibsignalBinary.Proofs.TripleRatchetReprGhostDefs

/-!
# State invariants preserved by `SessionState.tryDecryptFromRecordW`

Establishes preservation of `RatchetRepr`, `SessRepr`, 32-byte message-key seed lengths,
receiver-chain count bounds, and empty SPQR state across a successful
`SessionState.tryDecryptFromRecordW` call (`tryDecryptFromRecordW_ok_state_props`).
-/

public section

set_option autoImplicit false

namespace Proofs.libsignal.RngG.R3

open CryptoVerification
open CryptoVerification.E2E CryptoVerification.E2E.Bin CryptoVerification.E2E.Record
open CryptoVerification.E2E.Reach
open CryptoVerification.LibsignalTripleRatchetRepr CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.LibsignalTripleRatchet.Seeds
open CryptoVerification.LibsignalSessionRepr CryptoVerification.LibsignalProtoCodec
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open Proofs.libsignal.SR

/-! ## `RatchetRepr` preservation -/

/-- Ratchet-state invariant bounding skipped message keys by `maxMessageKeys` per receiver chain
and requiring a clamped sender ratchet private key. -/
def RatchetRepr (r : RatchetState) : Prop :=
  (∀ c ∈ r.receiverChains, c.messageKeys.length ≤ maxMessageKeys) ∧ (∀ sc, r.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes)

/-- Session-state counterpart of `RatchetRepr`. -/
@[expose] def SessRepr {PQ : Type} (st : SessionState PQ) : Prop :=
  (∀ c ∈ st.receiverChains, c.messageKeys.length ≤ maxMessageKeys) ∧ (∀ sc, st.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes)

theorem takeSkippedKey_ratchetRepr (their : PublicKey) (counter : BitVec 32) (r : RatchetState) (h : RatchetRepr r) :
    RatchetRepr (Mut.exec (RatchetState.takeSkippedKey their counter) r).2 :=
  CryptoVerification.E2E.Reach.takeSkippedKey_ratchetRepr their counter r h

theorem storeSkippedKey_ratchetRepr (their : PublicKey) (key : MessageKeyGenerator)
    (r : RatchetState) (h : RatchetRepr r) :
    RatchetRepr (Mut.exec (RatchetState.storeSkippedKey their key) r).2 :=
  CryptoVerification.E2E.Reach.storeSkippedKey_ratchetRepr their key r h

theorem setReceiverChainKey_ratchetRepr (their : PublicKey) (ck : ChainKey) (r : RatchetState) (h : RatchetRepr r) :
    RatchetRepr (Mut.exec (RatchetState.setReceiverChainKey their ck) r).2 :=
  CryptoVerification.E2E.Reach.setReceiverChainKey_ratchetRepr their ck r h

theorem advanceChain_ratchetRepr (F : ShaCompress) (their : PublicKey)
    (counter : BitVec 32) (fuel : Nat) (ck : ChainKey) (r : RatchetState) (h : RatchetRepr r) :
    RatchetRepr (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2 :=
  CryptoVerification.E2E.Reach.advanceChain_ratchetRepr F their counter fuel ck r h

theorem consumeMessageKey_ratchetRepr (F : ShaCompress) (their : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (r : RatchetState) (h : RatchetRepr r) :
    RatchetRepr (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2 :=
  CryptoVerification.E2E.Reach.consumeMessageKey_ratchetRepr F their ck counter msgType r h

theorem dhRatchetStep_ratchetRepr (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (h : RatchetRepr r) :
    RatchetRepr (Mut.exec (RatchetState.dhRatchetStep C their coins) r).2 :=
  CryptoVerification.E2E.Reach.dhRatchetStep_ratchetRepr C their coins r h

theorem ensureReceiverChain_ratchetRepr (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (h : RatchetRepr r) :
    RatchetRepr (Mut.exec (RatchetState.ensureReceiverChain C their coins) r).2 :=
  CryptoVerification.E2E.Reach.ensureReceiverChain_ratchetRepr C their coins r h

/-! ## Receiver-chain length bounds -/

theorem length_evictReceiverChains_le (cs : List ReceiverChain) :
    (RatchetState.evictReceiverChains cs).length ≤ maxReceiverChains :=
  CryptoVerification.E2E.Reach.length_evictReceiverChains_le cs

theorem takeSkippedKey_receiverChains_length (their : PublicKey) (counter : BitVec 32) (r : RatchetState) :
    (Mut.exec (RatchetState.takeSkippedKey their counter) r).2.receiverChains.length = r.receiverChains.length :=
  CryptoVerification.E2E.Reach.takeSkippedKey_receiverChains_length their counter r

theorem storeSkippedKey_receiverChains_length (their : PublicKey) (key : MessageKeyGenerator) (r : RatchetState) :
    (Mut.exec (RatchetState.storeSkippedKey their key) r).2.receiverChains.length = r.receiverChains.length :=
  CryptoVerification.E2E.Reach.storeSkippedKey_receiverChains_length their key r

theorem setReceiverChainKey_receiverChains_length (their : PublicKey) (ck : ChainKey) (r : RatchetState) :
    (Mut.exec (RatchetState.setReceiverChainKey their ck) r).2.receiverChains.length = r.receiverChains.length :=
  CryptoVerification.E2E.Reach.setReceiverChainKey_receiverChains_length their ck r

@[local simp] private theorem exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
@[local simp] private theorem exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
@[local simp] private theorem exec_modify {σ : Type} (f : σ → σ) (s : σ) : Mut.exec (modify f : Mut σ PUnit) s = (.ok (), f s) := rfl
@[local simp] private theorem exec_modifyGet {σ α : Type} (f : σ → α × σ) (s : σ) : Mut.exec (modifyGet f : Mut σ α) s = (.ok (f s).1, (f s).2) := rfl
@[local simp] private theorem exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) : Mut.exec (liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl
@[local simp] private theorem exec_bind_loc {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  unfold Mut.exec; change (ExceptT.run (m >>= f)).run s = _; rw [ExceptT.run_bind]
  simp only [StateT.run_bind]; rcases (m.run).run s with ⟨r, s'⟩; cases r <;> rfl

theorem advanceChain_receiverChains_length (F : ShaCompress) (their : PublicKey)
    (counter : BitVec 32) (fuel : Nat) (ck : ChainKey) (r : RatchetState) :
    (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2.receiverChains.length =
      r.receiverChains.length := by
  induction fuel generalizing ck r with
  | zero => rfl
  | succ fuel ih =>
    unfold RatchetState.advanceChain; split
    · rw [exec_bind_loc]; have h1 := storeSkippedKey_receiverChains_length their (ck.messageKeys F) r
      rcases hs : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with ⟨_ | _, r1⟩
      · simpa [hs] using h1
      · rw [hs] at h1; simp only [exec_bind_loc, exec_liftE]
        rcases ck.nextChainKey F with _ | ck'
        · exact h1
        · exact (ih ck' r1).trans h1
    · rfl

theorem consumeMessageKey_receiverChains_length (F : ShaCompress) (their : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType) (r : RatchetState) :
    (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2.receiverChains.length =
      r.receiverChains.length :=
  CryptoVerification.E2E.Reach.consumeMessageKey_receiverChains_length F their ck counter msgType r

theorem dhRatchetStep_receiverChains_lt (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (h : r.receiverChains.length < 2 ^ 32) :
    (Mut.exec (RatchetState.dhRatchetStep C their coins) r).2.receiverChains.length < 2 ^ 32 := by
  unfold RatchetState.dhRatchetStep RatchetState.takeRootKey
  simp only [exec_bind_loc, exec_get]; rcases hsc : r.senderChain with _ | sc
  · simpa using h
  · simp only [exec_bind_loc, exec_modifyGet, exec_liftE]
    rcases hrc1 : rootCreateChain C r.rootKey their sc.ratchetKey.privateKey with _ | ⟨newRootKey, receiverChainKey⟩
    · exact h
    · simp only [exec_modify, exec_pure]
      rcases hrc2 : rootCreateChain C newRootKey their (KeyPair.generate C coins).privateKey with _ | ⟨_, _⟩
      · exact h
      · have hLe := length_evictReceiverChains_le (r.receiverChains ++ [⟨their, some receiverChainKey, []⟩])
        unfold maxReceiverChains at hLe; dsimp only; omega

theorem ensureReceiverChain_receiverChains_lt (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (h : r.receiverChains.length < 2 ^ 32) :
    (Mut.exec (RatchetState.ensureReceiverChain C their coins) r).2.receiverChains.length < 2 ^ 32 := by
  unfold RatchetState.ensureReceiverChain; simp only [exec_bind_loc, exec_get, exec_liftE]
  rcases hf : r.findReceiverChainKey their with _ | (_ | ck)
  · exact h
  · exact dhRatchetStep_receiverChains_lt C their coins r h
  · simpa using h

theorem dhRatchetStep_receiverChains_le (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (h : r.receiverChains.length ≤ maxReceiverChains) :
    (Mut.exec (RatchetState.dhRatchetStep C their coins) r).2.receiverChains.length ≤ maxReceiverChains :=
  CryptoVerification.E2E.Reach.dhRatchetStep_receiverChains_le C their coins r h

theorem ensureReceiverChain_receiverChains_le (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (h : r.receiverChains.length ≤ maxReceiverChains) :
    (Mut.exec (RatchetState.ensureReceiverChain C their coins) r).2.receiverChains.length ≤ maxReceiverChains :=
  CryptoVerification.E2E.Reach.ensureReceiverChain_receiverChains_le C their coins r h

/-! ## Session-state properties of `tryDecryptFromRecordW` -/

/-- Structural equalities and invariant preservation across a successful
`SessionState.tryDecryptFromRecordW`. -/
theorem tryDecryptFromRecordW_ok_state_props {PQC : Type}
    {C : Crypto} {W : AesW} {spqr : Spqr (List (BitVec 8)) PQC}
    {expected : Option (List (BitVec 8))} {msg : SignalMessage} {msgType : MessageType}
    {coins : BitVec 256} {st st' : SessionState (List (BitVec 8))} {pt : List (BitVec 8)}
    (hok : SessionState.tryDecryptFromRecordW C W spqr expected msg msgType coins st = (.ok pt, st')) :
    st'.localIdentity = st.localIdentity ∧
    st'.remoteIdentity = st.remoteIdentity ∧
    st'.pendingPreKey = false ∧
    (SeedsLen32 st → SeedsLen32 st') ∧
    (st.receiverChains.length < 2 ^ 32 → st'.receiverChains.length < 2 ^ 32) ∧
    (st.receiverChains.length ≤ maxReceiverChains → st'.receiverChains.length ≤ maxReceiverChains) ∧
    (SessRepr st → SessRepr st') ∧
    (st.pqRatchetState = [] → (∀ m st'' k, spqr.recv [] m = .ok (st'', k) → st'' = []) →
      st'.pqRatchetState = []) := by
  unfold SessionState.tryDecryptFromRecordW at hok
  split at hok
  · cases hok
  · rcases hd : Mut.exec (SessionState.tryDecryptWithStateW C W spqr expected msg msgType coins) st
      with ⟨e | ptext, updated⟩
    · rw [hd] at hok; cases hok
    · rw [hd] at hok; injection hok with h1 h2; injection h1 with hpt; subst hpt h2
      obtain ⟨remIk, tr_out, _, hTr, hSt'⟩ := tryDecryptWithStateW_ok_inv hd
      obtain ⟨ck, r1, r2, mkGen, newPqrState, pqrKey, hens, hcmk, hspqr, _, _, hTrOut⟩ :=
        tripleRatchet_decryptW_ok_inv hTr
      rw [hSt', hTrOut]; dsimp only
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro hSeeds
        have h1 : RatchetSeedsLen32 r1 := by
          simpa [hens] using ensureReceiverChain_preserves C msg.senderRatchetKey coins
            ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ hSeeds
        have h2 : RatchetSeedsLen32 r2 := by
          simpa [hcmk] using consumeMessageKey_preserves C.F msg.senderRatchetKey ck msg.counter msgType r1 h1
        exact h2
      · intro hLt
        have h1 : r1.receiverChains.length < 2 ^ 32 := by
          simpa [hens] using ensureReceiverChain_receiverChains_lt C msg.senderRatchetKey coins
            ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ hLt
        have h2 := consumeMessageKey_receiverChains_length C.F msg.senderRatchetKey ck msg.counter msgType r1
        rw [hcmk] at h2; dsimp only at h2; omega
      · intro hLe
        have h1 : r1.receiverChains.length ≤ maxReceiverChains := by
          simpa [hens] using ensureReceiverChain_receiverChains_le C msg.senderRatchetKey coins
            ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ hLe
        have h2 := consumeMessageKey_receiverChains_length C.F msg.senderRatchetKey ck msg.counter msgType r1
        rw [hcmk] at h2; dsimp only at h2; omega
      · intro hRepr
        have h1 : RatchetRepr r1 := by
          simpa [hens] using ensureReceiverChain_ratchetRepr C msg.senderRatchetKey coins
            ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ hRepr
        have h2 : RatchetRepr r2 := by
          simpa [hcmk] using consumeMessageKey_ratchetRepr C.F msg.senderRatchetKey ck msg.counter msgType r1 h1
        exact h2
      · intro hPq0 hPqRecv; rw [hPq0] at hspqr; exact hPqRecv msg.pqRatchet newPqrState pqrKey hspqr

end Proofs.libsignal.RngG.R3
