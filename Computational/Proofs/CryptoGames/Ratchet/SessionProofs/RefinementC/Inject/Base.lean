/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux

/-!
# Inject step: shared combinators

Shared invariant, non-stopping step, receive-panic, absorbing-win, and `CloseByStateC` combinators for `closeByStateC_inject_step`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

/-! ## Monotonicity -/

theorem SimInvCX.mono_r {P : Params PQ PQC} {Inv : ℕ → PQ → Prop} {ℓ : ℕ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {qep q r r' : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))} {sC : LibsignalToModularSchemeSimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)} {ec : Party → BitVec 256}
    {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (h : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hle : r' ≤ r) :
    SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R sC s_fig8 ec winBefore epExp :=
  { h with
    hsim :=
      { h.hsim with
        hamb := by have := h.hsim.hamb; omega
        hamb_strict := fun h' => by have := h.hsim.hamb_strict h'; omega
        hidx_le := fun Q => by have := h.hsim.hidx_le Q; omega
        hhon_len := by have := h.hsim.hhon_len; omega
        hhon := h.hsim.hhon
        hpqInv := fun Q => InvB.mono hle (h.hsim.hpqInv Q) } }

/-! ## Non-stopping eager inject step -/

theorem simRecvStops_eq_false_of (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool)
    (st : SimState PQ Pt ℓ × SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (h : (simRecvStep P ℓ Dh encPt encT decT idOf lam qep k Q w isDel 0 st).2.1.stopped = false) :
    simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w isDel st = false := by
  unfold simRecvStops
  rw [h, Bool.and_false]

theorem stepSimCEager_inject_of_not_stops_core (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (huse' : (simRecvUsesCoin P encT decT k Q w false x.sim && !recvPanicsW P Q w x.1.base) =
      false)
    (hstops : simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w false x.sim = false)
    (hev : evictStopsC P encT decT k Q w false x = false) :
    stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inr (Q, w))) x ec =
      (let res := simRecvStepCGen P ℓ Dh encPt encT decT idOf lam qep false Q w false x
       updateAllEagerCoins x.1.base.mir res.2.1.base.mir (fun _ => false) ec >>= fun ec' =>
         pure (res.1, (res.2, ec'))) := by
  change stepSimCEagerInject P ℓ Dh encPt encT decT idOf lam qep k Q w x ec = _
  unfold stepSimCEagerInject
  simp only [huse', hev, Bool.false_eq_true, ↓reduceIte]
  change (if simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w false x.sim then _
    else stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inl (.inr (Q, w))) x) >>= _ = _
  simp only [hstops, Bool.false_eq_true, ↓reduceIte]
  rw [stepSimCNone_inject_eq,
    simRecvStepC_eq_gen_false P ℓ Dh encPt encT decT idOf lam qep Q w false x (Or.inl rfl),
    pure_bind]

theorem stepSimCEager_inject_of_not_stops_gen (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (huse : simRecvUsesCoin P encT decT k Q w false x.sim = false)
    (hstops : simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w false x.sim = false)
    (hev : evictStopsC P encT decT k Q w false x = false := by evict_stops_tac) :
    stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inr (Q, w))) x ec =
      (let res := simRecvStepCGen P ℓ Dh encPt encT decT idOf lam qep false Q w false x
       updateAllEagerCoins x.1.base.mir res.2.1.base.mir (fun _ => false) ec >>= fun ec' =>
         pure (res.1, (res.2, ec'))) :=
  stepSimCEager_inject_of_not_stops_core P ℓ Dh encPt encT decT idOf lam qep k Q w x ec
    (by rw [huse, Bool.false_and]) hstops hev


/-- At a receive that uses no coin, does not stop, and preserves both epochs, `stepSimCEager` on an inject query equals `pure` of `simRecvStepCGen … false` with unchanged eager coins. -/
theorem stepSimCEager_inject_of_not_stops (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (hec : ValidEagerCoins x.1.base.mir ec)
    (huse : simRecvUsesCoin P encT decT k Q w false x.sim = false)
    (hstops : simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w false x.sim = false)
    (res : Option (RecvResult (Plain ℓ)) × JointC PQ Pt ℓ)
    (hres : simRecvStepCGen P ℓ Dh encPt encT decT idOf lam qep false Q w false x = res)
    (hep : res.2.1.base.mir.epoch = x.1.base.mir.epoch)
    (hev : evictStopsC P encT decT k Q w false x = false := by evict_stops_tac) :
    stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inr (Q, w))) x ec =
      pure (res.1, (res.2, ec)) := by
  rw [stepSimCEager_inject_of_not_stops_gen P ℓ Dh encPt encT decT idOf lam qep k Q w x ec huse
    hstops hev]
  dsimp only
  rw [hres]
  have hA : inReceiveOnlyEpoch res.2.1.base.mir .A = inReceiveOnlyEpoch x.1.base.mir .A := by simp [inReceiveOnlyEpoch, hep]
  have hB : inReceiveOnlyEpoch res.2.1.base.mir .B = inReceiveOnlyEpoch x.1.base.mir .B := by simp [inReceiveOnlyEpoch, hep]
  rw [updateAllEagerCoins_same_inWin x.1.base.mir res.2.1.base.mir ec hA hB hec, pure_bind]

/-! ## Receive panics -/

theorem recvPanicsW_eq_true_of (P : Params PQ PQC) (Q : Party) (w : List (BitVec 8))
    (s : SimState PQ Pt ℓ) (hlen : ¬ w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    (hpan : P.spqr.recvPanics (s.pq Q) h.pqRatchet = true) :
    recvPanicsW P Q w s = true := by
  unfold recvPanicsW
  simp [hlen, hparse, haddrs, hpan]

theorem recvPanicsW_eq_false_of (P : Params PQ PQC) (Q : Party) (w : List (BitVec 8))
    (s : SimState PQ Pt ℓ) (hlen : ¬ w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hpan : P.spqr.recvPanics (s.pq Q) h.pqRatchet = false) :
    recvPanicsW P Q w s = false := by
  unfold recvPanicsW
  simp [hlen, hparse, hpan]

theorem simRecvStops_of_recvPanicsW (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool)
    (st : SimState PQ Pt ℓ × SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (h : recvPanicsW P Q w st.1 = true) :
    simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w isDel st = false := by
  unfold simRecvStops
  rw [h]
  rfl

theorem evictCaseC_of_recvPanicsW (P : Params PQ PQC) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (Q : Party) (w : List (BitVec 8)) (isDel : Bool)
    (s : SimState PQ Pt ℓ) (h : recvPanicsW P Q w s = true) :
    evictCaseC P encT decT Q w isDel s = false := by
  unfold recvPanicsW at h
  unfold evictCaseC
  by_cases hlen : w.length < 9
  · simp [hlen] at h
  cases hp : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
  | none => simp [hlen, hp] at h
  | some hb =>
    rcases hb with ⟨hd, body⟩
    by_cases haddrs : addressCheckPasses hd.addresses (P.expectedAddrs Q) = true
    · have hpan : P.spqr.recvPanics (s.pq Q) hd.pqRatchet = true := by
        simpa [hlen, hp, haddrs] using h
      simp [hlen, hp, haddrs, hpan]
    · simp [hlen, hp, haddrs] at h

theorem evictStopsC_of_recvPanicsW (P : Params PQ PQC) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (k : Option ℕ) (Q : Party) (w : List (BitVec 8))
    (isDel : Bool) (x : JointC PQ Pt ℓ) (h : recvPanicsW P Q w x.1.base = true) :
    evictStopsC P encT decT k Q w isDel x = false := by
  unfold evictStopsC
  rw [evictCaseC_of_recvPanicsW P encT decT Q w isDel x.1.base h, Bool.false_and]

theorem stepSimCEager_inject_of_recvPanics (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (hec : ValidEagerCoins x.1.base.mir ec)
    (hpanW : recvPanicsW P Q w x.1.base = true)
    (hres : simRecvStepCGen P ℓ Dh encPt encT decT idOf lam qep false Q w false x =
      (some .rejected, x)) :
    stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inr (Q, w))) x ec =
      pure (some .rejected, (x, ec)) := by
  rw [stepSimCEager_inject_of_not_stops_core P ℓ Dh encPt encT decT idOf lam qep k Q w x ec
    (by rw [hpanW, Bool.not_true, Bool.and_false])
    (simRecvStops_of_recvPanicsW P ℓ Dh encPt encT decT idOf lam qep k Q w false x.sim hpanW)
    (evictStopsC_of_recvPanicsW P encT decT k Q w false x hpanW)]
  dsimp only
  rw [hres]
  rw [updateAllEagerCoins_same_inWin x.1.base.mir x.1.base.mir ec rfl rfl hec, pure_bind]

/-- Libsignal `receive` returns `none` whenever `P.spqr.recvPanics` holds on the wire's SPQR ratchet payload. -/
theorem receive_eq_none_of_spqr_panic (P : Params PQ PQC)
    (Q : Party) (g_in : GhostState PQ) (hparty : g_in.party = Q)
    (w : List (BitVec 8)) (hw_len : ¬ w.length < 9)
    (h : SignalHeader) (body : List (BitVec 8))
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hpan : P.spqr.recvPanics g_in.session.pqRatchetState h.pqRatchet = true)
    (rc : BitVec 256) :
    P.receive g_in w rc = none := by
  have htry : SignalMessage.tryFrom P.codec w =
      .ok ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body,
        h.pqRatchet, h.addresses, w⟩ :=
    tryFrom_of_parse P.codec w h body hw_len hparse
  unfold Params.receive
  rw [htry, hparty]
  dsimp only
  unfold SessionState.tryDecryptFromRecord
  by_cases hver : g_in.session.version.toNat ≠ h.messageVersion.toNat
  · rw [ite_eq_left hver]
  · rw [ite_eq_right hver]
    unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
      SessionState.takeRatchetState SessionState.takePqRatchetState
      TripleRatchet.decrypt TripleRatchet.onRatchet zoom
    simp only [Mut.exec_bind, Mut.exec_modifyGet, Mut.exec_get, Mut.exec_set]
    cases g_in.session.remoteIdentity with
    | none => simp [Mut.exec_throw]
    | some remote =>
      dsimp only [Mut.exec_pure]
      rcases h_ens : Mut.exec (RatchetState.ensureReceiverChain P.C h.senderRatchetKey rc)
        { rootKey := g_in.session.rootKey, senderChain := g_in.session.senderChain,
          receiverChains := g_in.session.receiverChains,
          previousCounter := g_in.session.previousCounter,
          maxForwardJumps := maxForwardJumps } with ⟨r_ens, s_ens⟩
      cases r_ens with
      | error e => simp [h_ens, Mut.exec_liftE_error]
      | ok ck =>
        rcases h_con : Mut.exec (RatchetState.consumeMessageKey P.C.F h.senderRatchetKey ck h.counter .whisper)
          s_ens with ⟨r_con, s_con⟩
        cases r_con with
        | error e => simp [h_ens, h_con, Mut.exec_liftE_ok, Mut.exec_liftE_error]
        | ok mkGen =>
          simp [h_ens, h_con, hpan, Mut.exec_liftE_ok, Mut.exec_throw, Mut.exec_liftE_error]

private theorem skr_receive_eq {P : Params PQ PQC} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {s st' : Fig8St Pt} {c' : Fig8C Pt} {res : ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ)}
    (hfig : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive s c' = some (st', res)) :
    s.id.sendsIn c'.1.1 = false ∧
    ((c'.1.1 = s.tcur + 1 ∧ st'.tcur = c'.1.1 ∧
        ∃ v', st'.vR = Function.update s.vR c'.1.1 (some v')) ∨
      (c'.1.1 ≤ s.tcur ∧ st'.tcur = s.tcur ∧
        ∃ v v' im, s.vR c'.1.1 = some v ∧
          (lFS P.C P.codec ℓ encT idOf 25000).receive v c'.1 c'.2 = some (v', im) ∧
          st'.vR = Function.update s.vR c'.1.1 (some v'))) := by
  change SM.Construction.receive (dhScheme Dh) (rootPRNG P.C.F encPt)
    (lFS P.C P.codec ℓ encT idOf 25000) s c' = some (st', res) at hfig
  unfold SM.Construction.receive at hfig
  dsimp only at hfig
  split_ifs at hfig with hcond hnew
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, not_lt] at hcond
    refine ⟨hcond.1, Or.inl ⟨hnew, ?_⟩⟩
    cases hT : c'.1.2 with
    | none => simp [hT] at hfig
    | some Tn =>
      simp only [hT, Function.update_self] at hfig
      rcases hfs : (lFS P.C P.codec ℓ encT idOf 25000).receive
          ((lFS P.C P.codec ℓ encT idOf 25000).initReceiver
            ((rootPRNG P.C.F encPt).up s.root ((dhScheme Dh).receive s.γ Tn).2).2)
          c'.1 c'.2 with _ | ⟨v', i, m⟩
      · simp [hfs] at hfig
      · simp only [hfs, Option.some.injEq, Prod.mk.injEq] at hfig
        rcases hfig with ⟨rfl, _⟩
        exact ⟨rfl, v', by funext t; by_cases ht : t = c'.1.1 <;> simp [ht]⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, not_lt] at hcond
    refine ⟨hcond.1, Or.inr ⟨by omega, ?_⟩⟩
    cases hv : s.vR c'.1.1 with
    | none => simp [hv] at hfig
    | some v =>
      simp only [hv] at hfig
      cases hfs : (lFS P.C P.codec ℓ encT idOf 25000).receive v c'.1 c'.2 with
      | none => simp [hfs] at hfig
      | some vim =>
        rcases vim with ⟨v', i, m⟩
        simp only [hfs, Option.some.injEq, Prod.mk.injEq] at hfig
        rcases hfig with ⟨rfl, _⟩
        exact ⟨rfl, v, v', (i, m), rfl, hfs, rfl⟩

/-- Preserves `KeptInv` when Fig. 8 accepts `c'` at `Q` and `Q`'s `kept` advances by `Kept.recv c'`. -/
theorem keptInv_recv_accept {P : Params PQ PQC} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {sC sC' : LibsignalToModularSchemeSimState PQ Pt ℓ}
    {s_fig8 s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    (h : KeptInv P Dh encPt encT idOf lam sC s_fig8)
    (Q : Party) (hid : (s_fig8.st Q).id = Q)
    (c' : Fig8C Pt) (st' : Fig8St Pt) (res : ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))
    (hfig : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (s_fig8.st Q) c' =
      some (st', res))
    (hst : s_fig8'.st = Function.update s_fig8.st Q st')
    (hkept : sC'.kept = Function.update sC.kept Q
      (Kept.recv (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
        (fs := lFS P.C P.codec ℓ encT idOf 25000) c' (sC.kept Q))) :
    KeptInv P Dh encPt encT idOf lam sC' s_fig8' where
  hfull R st hst' := by
    rw [hst]
    rw [hkept] at hst'
    by_cases hR : R = Q
    · subst hR
      simp only [Function.update_self, Kept.recv] at hst' ⊢
      cases hfull0 : (sC.kept R).full with
      | none => simp [hfull0] at hst'
      | some st0 =>
        have hst0 := h.hfull R st0 hfull0
        subst hst0
        simp [hfull0, hfig] at hst'
        exact hst'.symm
    · simp only [Function.update_of_ne hR] at hst' ⊢
      exact h.hfull R st hst'
  hrs R t v hfull' hrs' := by
    rw [hst]
    rw [hkept] at hfull' hrs'
    by_cases hR : R = Q
    · subst hR
      simp only [Function.update_self, Kept.recv] at hfull' hrs' ⊢
      cases hfull0 : (sC.kept R).full with
      | some st0 =>
        have hst0 := h.hfull R st0 hfull0
        subst hst0
        simp [hfull0, hfig] at hfull'
      | none =>
        simp only [hfull0] at hrs'
        obtain ⟨_, hcase⟩ := skr_receive_eq hfig
        by_cases ht : t = c'.1.1
        · subst ht
          simp only [Function.update_self, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrs'
          rcases hrs' with ⟨v₀, hrs0, ⟨v', im⟩, hfs, rfl⟩
          have hvR0 := h.hrs R c'.1.1 v₀ hfull0 hrs0
          have hle : c'.1.1 ≤ (s_fig8.st R).tcur :=
            ((h.hvR R c'.1.1).mp (by simp [hvR0])).1
          rcases hcase with ⟨hnew, _⟩ | ⟨_, _, v₁, v₁', im₁, hvR1, hfs1, hvR'⟩
          · omega
          · rw [hvR', Function.update_self]
            rw [hvR0] at hvR1
            cases hvR1
            rw [hfs] at hfs1
            cases hfs1
            rfl
        · simp only [Function.update_of_ne ht] at hrs'
          have hvR0 := h.hrs R t v hfull0 hrs'
          rcases hcase with ⟨_, _, v', hvR'⟩ | ⟨_, _, _, v', _, _, _, hvR'⟩ <;>
            simp [hvR', Function.update_of_ne ht, hvR0]
    · simp only [Function.update_of_ne hR] at hfull' hrs' ⊢
      exact h.hrs R t v hfull' hrs'
  hvR R t := by
    rw [hst]
    by_cases hR : R = Q
    · subst hR
      simp only [Function.update_self]
      obtain ⟨hsends, hcase⟩ := skr_receive_eq hfig
      rw [hid] at hsends
      rcases hcase with ⟨hnew, htcur', v', hvR'⟩ | ⟨hle, htcur', _, v', _, _, _, hvR'⟩
      · rw [hvR', htcur']
        by_cases ht : t = c'.1.1
        · subst ht
          simp [hsends]
        · have hle : (t ≤ (s_fig8.st R).tcur) ↔ (t ≤ c'.1.1) := by omega
          simp [Function.update_of_ne ht, h.hvR R t, hle]
      · rw [hvR', htcur']
        by_cases ht : t = c'.1.1
        · subst ht
          simp [hle, hsends]
        · simp [Function.update_of_ne ht, h.hvR R t]
    · simp only [Function.update_of_ne hR]
      exact h.hvR R t

end CryptoGames.LibsignalSM.Proofs.Refinement
