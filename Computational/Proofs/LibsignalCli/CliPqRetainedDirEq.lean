/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Game.StatementPq -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.CliPqBadKemBound
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap
import Computational.Proofs.SignalPqxdh.Security.CollisionsB
public import Computational.Proofs.E2E.Relabel.GameEq -- proof-setup: allow-public-import

public section

set_option autoImplicit false

/-!
# Equivalence of the retained-directory CLI game and the projected `BinState` staging game

**Checked by Lean.** Shows that projecting `CliDriverState` to `ModelDriverState` commutes with
every oracle of `Dir.cliDrvImpl` under `CliSpecPqxdh run X W` and `l < 10 ^ 6` (`DEV-CLI18`),
yielding exact equality of `cliPqExp` with `cliPqExpProj` and `CliPqxdhAdvantage` with
`CliPqxdhAdvantageProj`.
-/

namespace CryptoVerification.E2E

open CryptoGames (
  Party SM.GameState SM.challImpl SM.challR SM.corrR SM.deliverR SM.initState SM.injectR
  SM.oracleImplR SM.transmitImpl SM.transmitR SMSchemeR
)
open CryptoGames.CBC (Plain)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState IdentityKey PublicKey SessionState SignalMessage)
open CryptoGames.Ratchet (padOrTruncatePlain)
open CryptoGames.SM (inWindow)
open CryptoVerification.E2E.Relabel.GameEq (
  epMgmt_st_trans mapSt mapSt_accept mapSt_afterCorr mapSt_b mapSt_epMgmt mapSt_epoch mapSt_idx
  mapSt_inTransit mapSt_record mapSt_safeCh mapSt_safeInj mapSt_trivial mapSt_win
)
open CryptoVerification.LibsignalCli.Entry (reachPq_invCli wfPq_step_r3)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open CryptoVerification.SignalSession (
  CliRun CliSpecPqxdh Inputs PqDirIdsNodup PqParty PqSessionMatches PqStep PqxdhPartyInSpecDomain
  cliPqDirRawSpec cliPqDirRawSpec_encodeRecordX_eq_encodeDir cliPqDirRawSpec_nil_eq_encodeDir
  coinBytesVec64 coinBytesVec64_toList encodeDir encodeRecordX_isEmpty_eq_false filesOf
  filesOf_append_encodeDir_sessionFile_eq lastResortUses markKyberUsed observe
  partyAddress pqDirIdsNodup_of_wfPq pqInitInputs pqInitModel pqInputs pqPartyCandidatePathsOf
  pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel pqxdhExpectedOutcome
  pqxdhSessionDecryptModel preKeysNamedBy readBackDir readBackDir_pqObserve_ok_eq removeOpk
  sessionFile stdinCapBytes
)
open SignalPqxdh.Security (PreservesAt)
open _root_.OracleComp (bind_congr_of_forall_mem_support)

/-! ## Per-party retained-directory invariant -/

private theorem dirCliPqAfter_pqObserve_eq {X : UnreachedPqxdhPrimitives} {W : PEParams}
    {st : PqParty} (hnd : PqDirIdsNodup st) (P : Party) (i : Inputs)
    (r : Option (Option (PqParty × List (BitVec 8))))
    (h_ok : ∀ st' out, r = some (some (st', out)) →
      st'.party = P ∧ PqStep X W st st' ∧ ∃ x' g', st'.session = some (x', g')) :
    Dir.cliPqAfter P (cliPqPartyPathsOf st) (some (pqxdhExpectedOutcome W i r)) =
      r.join.map (fun (st', out) => (encodeDir W st',
        match st'.session with
        | some (x', g') => encodeRecordUnderExtras (fun _ => x') g'
        | none => [], out)) ∧
    cliPqAfter P (some (pqxdhExpectedOutcome W i r)) =
      r.join.map (fun (st', out) =>
        (match st'.session with
         | some (x', g') => encodeRecordUnderExtras (fun _ => x') g'
         | none => [], out)) := by
  rcases r with _ | (_ | ⟨st', out⟩)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · obtain ⟨hp, hstep, x', g', hsess⟩ := h_ok st' out rfl
    have hdir : readBackDir (pqPartyCandidatePathsOf st) (filesOf (i.files ++ encodeDir W st')) = encodeDir W st' :=
      readBackDir_pqObserve_ok_eq i.files hnd hstep
    have hrec : filesOf (i.files ++ encodeDir W st') (sessionFile (partyAddress P.other)) =
        some (encodeRecordUnderExtras (fun _ => x') g') := by
      rw [← hp]
      exact filesOf_append_encodeDir_sessionFile_eq W i.files st' x' g' hsess
    simp [Dir.cliPqAfter, cliPqAfter, pqxdhExpectedOutcome, observe,
      show cliPqPartyPathsOf st = pqPartyCandidatePathsOf st from rfl,
      show cliPqReadBack = readBackDir from rfl, hdir, hrec, hsess]

/-- Per-party retained-directory invariant in a promoted CLI instance `bi`. -/
@[expose] def CliPartyDirInv {S : SignalPqxdh.Setup} {l : Nat} (W : PEParams)
    (bi : ModelDriverInstance S l) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) :
    Party → CliPartyState → Prop
  | .A, s =>
    ∃ x g,
      PqxdhPartyInSpecDomain W { cliPqDirA bi with session := some (x, g) } ∧
      s.bin.party = .A ∧ s.bin.bytes = encodeRecordUnderExtras (fun _ => x) g ∧
      s.paths = cliPqPartyPathsOf (cliPqDirA bi) ∧ s.dir = encodeDir W { cliPqDirA bi with session := some (x, g) }
  | .B, s =>
    s = cliPartyStateB0 W bi sigs ∨
    ∃ x g,
      PqxdhPartyInSpecDomain W { cliPqxdhDirBobAfterAccept bi sigs with session := some (x, g) } ∧
      x.aliceBaseKey = djbKey (u8Vec 32 bi.hdr.ekAPk) ∧
      s.bin.party = .B ∧ s.bin.bytes = encodeRecordUnderExtras (fun _ => x) g ∧
      s.paths = cliPqPartyPathsOf (cliPqxdhDirBobBeforeAccept bi sigs) ∧
      s.dir = encodeDir W { cliPqxdhDirBobAfterAccept bi sigs with session := some (x, g) }

private theorem cliPqDirRaw_eq_of_inv {S : SignalPqxdh.Setup} {l : Nat} (W : PEParams)
    (bi : ModelDriverInstance S l) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    {P : Party} {s : CliPartyState} (hInv : CliPartyDirInv W bi sigs P s) :
    ∃ st : PqParty,
      PqxdhPartyInSpecDomain W st ∧ st.party = P ∧ s.bin.party = P ∧
      s.dir = encodeDir W st ∧ s.paths = cliPqPartyPathsOf st ∧
      cliPqDirRaw W (cliPqDirOf bi sigs s.bin) s.bin.bytes = encodeDir W st ∧
      (match P with
       | .A => ∃ x g, st = { cliPqDirA bi with session := some (x, g) }
       | .B =>
         (s = cliPartyStateB0 W bi sigs ∧ st = cliPqxdhDirBobBeforeAccept bi sigs) ∨
         ∃ x g, st = { cliPqxdhDirBobAfterAccept bi sigs with session := some (x, g) } ∧
           x.aliceBaseKey = djbKey (u8Vec 32 bi.hdr.ekAPk) ∧ s.bin.bytes.isEmpty = false) := by
  have hraw : cliPqDirRaw = cliPqDirRawSpec := rfl
  cases P with
  | A =>
    rcases hInv with ⟨x, g, hwf, hp, hbytes, hpaths, hdir⟩
    refine ⟨{ cliPqDirA bi with session := some (x, g) }, hwf, rfl, hp, hdir, hpaths, ?_, ⟨x, g, rfl⟩⟩
    simp only [cliPqDirOf, hp, hbytes, hraw]
    exact cliPqDirRawSpec_encodeRecordX_eq_encodeDir W (cliPqDirA bi) x g
  | B =>
    rcases hInv with rfl | ⟨x, g, hwf, habk, hp, hbytes, hpaths, hdir⟩
    · refine ⟨cliPqxdhDirBobBeforeAccept bi sigs, wfPq_cliPqDirB0 W bi sigs, rfl, rfl, rfl, rfl, ?_,
        Or.inl ⟨rfl, rfl⟩⟩
      simp only [cliPqDirOf, cliPartyStateB0, List.isEmpty_nil, ↓reduceIte, hraw]
      exact cliPqDirRawSpec_nil_eq_encodeDir W (cliPqxdhDirBobBeforeAccept bi sigs)
    · obtain ⟨hp1, _, _, _, _, _, hpaths1⟩ := cliPqDirB1_props bi sigs
      have hne : s.bin.bytes.isEmpty = false := by
        rw [hbytes]
        exact encodeRecordX_isEmpty_eq_false (fun _ => x) g
      refine ⟨{ cliPqxdhDirBobAfterAccept bi sigs with session := some (x, g) }, hwf, hp1, hp, hdir,
        hpaths.trans hpaths1.symm, ?_, Or.inr ⟨x, g, rfl, habk, hne⟩⟩
      simp only [cliPqDirOf, hp, hbytes, encodeRecordX_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte, hraw]
      exact cliPqDirRawSpec_encodeRecordX_eq_encodeDir W (cliPqxdhDirBobAfterAccept bi sigs) x g

/-! ## Step bridges for `cliPqInit`, `cliPqSend`, and `cliPqReceive` -/

theorem cliPqInit_dir_eq_proj {S : SignalPqxdh.Setup} {l : Nat}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (bi : ModelDriverInstance S l)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (bundleE : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    (Dir.cliPqInit run W (cliPqDirA bi) bundleE t).map CliPartyState.bin =
      cliPqInit run W (cliPqDirA bi) bundleE t ∧
    (∀ stA0, Dir.cliPqInit run W (cliPqDirA bi) bundleE t = some stA0 → CliPartyDirInv W bi sigs .A stA0) := by
  set dA := cliPqDirA bi
  have hwf := wfPq_cliPqDirA W bi
  have hok : ∀ st' out, pqInitModel X W dA bundleE t = some (some (st', out)) →
      st'.party = .A ∧ PqStep X W dA st' ∧ ∃ x' g', st'.session = some (x', g') ∧
        st' = { dA with session := some (x', g') } ∧ PqxdhPartyInSpecDomain W st' := by
    intro st' out hmod
    have hstep := PqStep.init bundleE t st' out rfl hmod
    unfold pqInitModel at hmod
    split_ifs at hmod with hnt
    · simp at hmod
    rcases hi : initiateState X W dA.party dA.me bundleE t with _ | ⟨x, g⟩
    · simp [hi] at hmod
    rw [hi] at hmod
    simp only [Option.some.injEq, Prod.mk.injEq] at hmod
    rcases hmod with ⟨rfl, rfl⟩
    have hst_eq :
        ({ dA with
           peerId := some ⟨⟨bundleE.idPub⟩⟩
           session := some (x, g) } : PqParty) =
        { dA with session := some (x, g) } := by
      have ht : dA.trusts ⟨⟨bundleE.idPub⟩⟩ = true := by simpa using hnt
      unfold PqParty.trusts at ht
      rw [show dA.peerId = some (bhIdKeyOf bi.idBBytes) from rfl, decide_eq_true_eq] at ht
      rw [← ht]
      rfl
    have hlr : lastResortUses { dA with session := some (x, g) } < 2 ^ 25 := by
      simp [dA, cliPqDirA, lastResortUses]
    exact ⟨rfl, hstep, x, g, rfl, hst_eq, (wfPq_step_r3 hwf hstep hlr).1⟩
  obtain ⟨ha_dir, ha_proj⟩ :=
    dirCliPqAfter_pqObserve_eq (pqDirIdsNodup_of_wfPq hwf) .A (pqInitInputs W dA bundleE t)
      (pqInitModel X W dA bundleE t) fun st' out hm =>
        let ⟨hp, hs, x', g', hsess, _, _⟩ := hok st' out hm
        ⟨hp, hs, x', g', hsess⟩
  unfold Dir.cliPqInit cliPqInit
  dsimp only
  rw [(hCli dA hwf).1 bundleE t rfl, ha_dir, ha_proj]
  refine ⟨?_, ?_⟩
  · rcases pqInitModel X W dA bundleE t with _ | (_ | ⟨_, _⟩)
    all_goals rfl
  · rcases hm : pqInitModel X W dA bundleE t with _ | (_ | ⟨st', out⟩)
    · intro _ h
      cases h
    · intro _ h
      cases h
    · obtain ⟨_, _, x, g, hsess, hst_eq, hwf'⟩ := hok st' out hm
      simp only [Option.join_some, Option.map_some, Option.some.injEq, hsess]
      rintro stA0 rfl
      refine ⟨x, g, hst_eq ▸ hwf', rfl, rfl, rfl, ?_⟩
      rw [hst_eq]

private theorem pqParty_step_same_dir {X : UnreachedPqxdhPrimitives} {W : PEParams}
    {d st' : PqParty} {peer k : IdentityKey} {x : RecordExtras} {g g' : GhostState Bytes}
    (hwf : PqxdhPartyInSpecDomain W { d with session := some (x, g) })
    (hpeer : d.peerId = some peer) (hlr : lastResortUses d ≤ 1)
    (hnt : (!({ d with session := some (x, g) } : PqParty).trusts k) = false)
    (hstep : PqStep X W { d with session := some (x, g) } st')
    (hst'_eq : st' = { d with
      peerId := some k
      session := some (x, g') }) :
    st'.party = d.party ∧ PqStep X W { d with session := some (x, g) } st' ∧
    ∃ g₁, st'.session = some (x, g₁) ∧ st' = { d with session := some (x, g₁) } ∧ PqxdhPartyInSpecDomain W st' := by
  have ht : ({ d with session := some (x, g) } : PqParty).trusts k = true := by simpa using hnt
  unfold PqParty.trusts at ht
  rw [show ({ d with session := some (x, g) } : PqParty).peerId = some peer from hpeer, decide_eq_true_eq] at ht
  have hst' : st' = { d with session := some (x, g') } := by rw [hst'_eq, ← ht, ← hpeer]
  have hlr' : lastResortUses st' < 2 ^ 25 := by
    rw [hst']
    change lastResortUses d < 2 ^ 25
    omega
  exact ⟨hst' ▸ rfl, hstep, g', hst' ▸ rfl, hst', (wfPq_step_r3 hwf hstep hlr').1⟩

theorem cliPqSend_dir_eq_proj {S : SignalPqxdh.Setup} {l : Nat}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) {bi : ModelDriverInstance S l}
    {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64} {P : Party} {s : CliPartyState}
    (hInv : CliPartyDirInv W bi sigs P s) (m : List (BitVec 8)) (hm : m.length < 2 ^ 32) (rs : BitVec 512) :
    (Dir.cliPqSend run s m rs).1.bin = (cliPqSend run W (cliPqDirOf bi sigs s.bin) s.bin m rs).1 ∧
    (Dir.cliPqSend run s m rs).2 = (cliPqSend run W (cliPqDirOf bi sigs s.bin) s.bin m rs).2 ∧
    CliPartyDirInv W bi sigs P (Dir.cliPqSend run s m rs).1 := by
  obtain ⟨st, hwf, hstP, hp, hdir, hpaths, hraw_eq, hshape⟩ := cliPqDirRaw_eq_of_inv W bi sigs hInv
  have hMod : ∀ (hOk : ∀ st' out, pqSendModel W st m (coinBytes rs) = some (some (st', out)) →
      st'.party = P ∧ PqStep X W st st' ∧ ∃ x' g', st'.session = some (x', g') ∧
        ∀ ep', CliPartyDirInv W bi sigs P
          { bin := { party := P
                     bytes := encodeRecordUnderExtras (fun _ => x') g'
                     epochs := ep' }
            paths := s.paths
            dir := encodeDir W st' }),
      (Dir.cliPqSend run s m rs).1.bin = (cliPqSend run W (cliPqDirOf bi sigs s.bin) s.bin m rs).1 ∧
      (Dir.cliPqSend run s m rs).2 = (cliPqSend run W (cliPqDirOf bi sigs s.bin) s.bin m rs).2 ∧
      CliPartyDirInv W bi sigs P (Dir.cliPqSend run s m rs).1 := fun hOk => by
    have hinp_dir : cliPqDirInputs s.dir (.send (partyAddress s.bin.party.other)) [] (coinBytes rs) m =
        pqSendInputs W st m (coinBytesVec64 rs) := by
      simp [cliPqDirInputs, pqSendInputs, pqInputs, hdir, hp, hstP, coinBytesVec64_toList]
    have hinp_proj : cliPqInputs W (cliPqDirOf bi sigs s.bin) s.bin.bytes (.send (partyAddress s.bin.party.other)) []
        (coinBytes rs) m = pqSendInputs W st m (coinBytesVec64 rs) := by
      simp [cliPqInputs, pqSendInputs, pqInputs, hraw_eq, hp, hstP, coinBytesVec64_toList]
    have hrun := (hCli st hwf).2.1 m (coinBytesVec64 rs) hm
    rw [coinBytesVec64_toList] at hrun
    unfold Dir.cliPqSend cliPqSend cliPqSendInp
    rw [hinp_dir, hinp_proj, hrun]
    split_ifs
    · exact ⟨rfl, rfl, hInv⟩
    · exact ⟨rfl, rfl, hInv⟩
    · obtain ⟨ha_dir, ha_proj⟩ := dirCliPqAfter_pqObserve_eq (pqDirIdsNodup_of_wfPq hwf) P
        (pqSendInputs W st m (coinBytesVec64 rs)) (pqSendModel W st m (coinBytes rs)) fun st' out hm' =>
          let ⟨hp', hs', x', g', hsess', _⟩ := hOk st' out hm'
          ⟨hp', hs', x', g', hsess'⟩
      rw [hp, hpaths, ha_dir, ha_proj]
      rcases hm' : pqSendModel W st m (coinBytes rs) with _ | (_ | ⟨st', out⟩)
      case some.some =>
        obtain ⟨_, _, x', g', hsess', hInv'⟩ := hOk st' out hm'
        simp only [Option.join_some, Option.map_some, hsess']
        exact ⟨trivial, trivial, hpaths ▸ hInv' _⟩
      all_goals exact ⟨rfl, rfl, hInv⟩
  have hStep : ∀ {d : PqParty} {peer : IdentityKey} {x : RecordExtras} {g : GhostState Bytes},
      PqxdhPartyInSpecDomain W { d with session := some (x, g) } → d.peerId = some peer → lastResortUses d ≤ 1 →
      ∀ {st' : PqParty} {out : List (BitVec 8)},
      pqSendModel W { d with session := some (x, g) } m (coinBytes rs) = some (some (st', out)) →
      st'.party = d.party ∧ PqStep X W { d with session := some (x, g) } st' ∧
      ∃ g', st'.session = some (x, g') ∧ st' = { d with session := some (x, g') } ∧ PqxdhPartyInSpecDomain W st' := by
      intro d peer x g hwf hpeer hlr st' out hmod
      have hstep : PqStep X W _ _ :=
        PqStep.send m (coinBytesVec64 rs) _ _ hm (by simpa [coinBytesVec64_toList] using hmod)
      unfold pqSendModel at hmod
      dsimp only at hmod
      rcases henc : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
          ((pqxdhSessionParams W).sendAddrs g.party) m (coinBytes rs) g.session with ⟨err | msg, s'⟩
      · rw [henc] at hmod
        cases err
        all_goals simp at hmod
      rw [henc] at hmod
      rcases hrem : g.session.remoteIdentity with _ | k
      · simp [hrem] at hmod
      simp only [hrem] at hmod
      split_ifs at hmod with hnt
      · simp at hmod
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq] at hmod
        exact pqParty_step_same_dir hwf hpeer hlr (Bool.eq_false_iff.mpr hnt) hstep hmod.1.symm
  cases P with
  | A =>
    rcases hshape with ⟨x, g, rfl⟩
    refine hMod fun st' out hm' => ?_
    obtain ⟨hp', hs', g', hsess', hst', hwf'⟩ := hStep hwf (peer := bhIdKeyOf bi.idBBytes) rfl
      (by simp [cliPqDirA, lastResortUses]) hm'
    exact ⟨hp', hs', x, g', hsess', fun _ => ⟨x, g', hst' ▸ hwf', rfl, rfl, hpaths, hst' ▸ rfl⟩⟩
  | B =>
    rcases hshape with ⟨rfl, rfl⟩ | ⟨x, g, rfl, habk, _⟩
    · exact hMod fun _ _ h => by cases h
    · obtain ⟨hp1, _, hpeer1, _, _, hlr1, hpaths1⟩ := cliPqDirB1_props bi sigs
      refine hMod fun st' out hm' => ?_
      obtain ⟨hp', hs', g', hsess', hst', hwf'⟩ := hStep hwf hpeer1 hlr1 hm'
      exact ⟨hp'.trans hp1, hs', x, g', hsess',
        fun _ => Or.inr ⟨x, g', hst' ▸ hwf', habk, rfl, rfl, hpaths.trans hpaths1, hst' ▸ rfl⟩⟩

/-! ### `cliPqReceive` step bridges -/

private theorem cliPqRecv_model_dir_eq_proj {S : SignalPqxdh.Setup} {l l' : Nat}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    {bi : ModelDriverInstance S l'} {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {P : Party} {s : CliPartyState} {st : PqParty} {c : List (BitVec 8)} {rc : BitVec 256}
    (hwf : PqxdhPartyInSpecDomain W st) (hstP : st.party = P) (hp : s.bin.party = P)
    (hdir : s.dir = encodeDir W st) (hpaths : s.paths = cliPqPartyPathsOf st)
    (hraw_eq : cliPqDirRaw W (cliPqDirOf bi sigs s.bin) s.bin.bytes = encodeDir W st)
    (modRes : Option (Option (PqParty × List (BitVec 8))))
    (hrun : run (pqRecvInputs W st c rc) =
      if c.length > stdinCapBytes then some (.exited 2 [] (filesOf (pqRecvInputs W st c rc).files))
      else some (pqxdhExpectedOutcome W (pqRecvInputs W st c rc) modRes))
    (hOk : ∀ st' out, modRes = some (some (st', out)) →
      st'.party = P ∧ PqStep X W st st' ∧
      ∃ x' g', st'.session = some (x', g') ∧
        ∀ ep', CliPartyDirInv W bi sigs P
          { bin := { party := P
                     bytes := encodeRecordUnderExtras (fun _ => x') g'
                     epochs := ep' }
            paths := s.paths
            dir := encodeDir W st' }) :
    ((Dir.cliPqRecv run s c rc).map (fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2))).map
        (fun x => (x.1.bin, x.2.1, x.2.2.1, x.2.2.2)) =
      (cliPqRecv run W (cliPqDirOf bi sigs s.bin) s.bin c rc).map
        (fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) ∧
    ∀ y, (Dir.cliPqRecv run s c rc).map (fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) =
      some y → CliPartyDirInv W bi sigs P y.1 := by
  have hinp_dir : cliPqDirInputs s.dir (.recv (partyAddress s.bin.party.other)) [] (keyToBytes32 rc) c =
      pqRecvInputs W st c rc := by
    simp [cliPqDirInputs, pqRecvInputs, pqInputs, hdir, hp, hstP]
  have hinp_proj : cliPqInputs W (cliPqDirOf bi sigs s.bin) s.bin.bytes (.recv (partyAddress s.bin.party.other))
      [] (keyToBytes32 rc) c = pqRecvInputs W st c rc := by
    simp [cliPqInputs, pqRecvInputs, pqInputs, hraw_eq, hp, hstP]
  unfold Dir.cliPqRecv cliPqRecv cliPqRecvInp
  rw [hinp_dir, hinp_proj, hrun]
  split_ifs with hc_cap
  · refine ⟨rfl, fun _ h => ?_⟩
    cases h
  · obtain ⟨ha_dir, ha_proj⟩ := dirCliPqAfter_pqObserve_eq (pqDirIdsNodup_of_wfPq hwf) P
      (pqRecvInputs W st c rc) modRes fun st' out hm' =>
        let ⟨hp', hs', x', g', hsess', _⟩ := hOk st' out hm'
        ⟨hp', hs', x', g', hsess'⟩
    rw [hp, hpaths, ha_dir, ha_proj]
    rcases hm' : modRes with _ | (_ | ⟨st', out⟩)
    case some.some =>
      obtain ⟨_, _, x', g', hsess', hmk⟩ := hOk st' out hm'
      simp only [Option.join_some, Option.map_some, hsess']
      rcases (bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) with _ | (_ | msg)
      all_goals
        refine ⟨rfl, ?_⟩
        rintro _ ⟨rfl⟩
        exact hpaths ▸ hmk _
    all_goals
      refine ⟨rfl, fun _ h => ?_⟩
      cases h

theorem cliPqReceive_dir_eq_proj {S : SignalPqxdh.Setup} {l l' : Nat}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) {bi : ModelDriverInstance S l'}
    {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64} {P : Party} {s : CliPartyState}
    (hInv : CliPartyDirInv W bi sigs P s) (c : List (BitVec 8)) (rc : BitVec 256) :
    (Dir.cliPqReceive run l bi s c rc).map (fun x => (x.1.bin, x.2.1, x.2.2.1, x.2.2.2)) =
      cliPqReceive run W l bi sigs s.bin c rc ∧
    ∀ x, Dir.cliPqReceive run l bi s c rc = some x → CliPartyDirInv W bi sigs P x.1 := by
  obtain ⟨st, hwf, hstP, hp, hdir, hpaths, hraw_eq, hshape⟩ := cliPqDirRaw_eq_of_inv W bi sigs hInv
  unfold Dir.cliPqReceive cliPqReceive
  dsimp only
  cases hlen : cliPqLenOk c with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hclen : c.length < 2 ^ 32 := by
      unfold cliPqLenOk shortCiphertext at hlen
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hlen).1
    let RecvGoal : Prop :=
      ((Dir.cliPqRecv run s c rc).map (fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2))).map
          (fun x => (x.1.bin, x.2.1, x.2.2.1, x.2.2.2)) =
        (cliPqRecv run W (cliPqDirOf bi sigs s.bin) s.bin c rc).map
          (fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) ∧
      ∀ y, (Dir.cliPqRecv run s c rc).map (fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) =
        some y → CliPartyDirInv W bi sigs P y.1
    have hWhisper : ∀ {d : PqParty} {peer : IdentityKey} {x : RecordExtras} {g : GhostState Bytes}
        (_ : st = { d with session := some (x, g) }),
        d.party = P → d.peerId = some peer → lastResortUses d ≤ 1 → c.head? = some wireWhisper →
        (∀ g' ep', PqxdhPartyInSpecDomain W { d with session := some (x, g') } →
          CliPartyDirInv W bi sigs P
            { bin := { party := P
                       bytes := encodeRecordUnderExtras (fun _ => x) g'
                       epochs := ep' }
              paths := s.paths
              dir := encodeDir W { d with session := some (x, g') } }) → RecvGoal := by
      rintro d peer x g rfl hdP hpeer hlr hwh hmk
      rcases c with _ | ⟨t, body⟩
      · cases hwh
      obtain rfl := Option.some.inj hwh
      have hblt : body.length < 2 ^ 32 := by
        simp only [List.length_cons] at hclen
        omega
      refine cliPqRecv_model_dir_eq_proj (X := X) hwf hdP hp hdir hpaths hraw_eq (pqRecvWhisperModel W _ body rc)
        ((hCli _ hwf).2.2.1 body rc hblt) fun st' out hm' => ?_
      have hstep : PqStep X W { d with session := some (x, g) } st' := PqStep.recvWhisper body rc st' out hblt hm'
      unfold pqRecvWhisperModel pqxdhSessionDecryptModel at hm'
      dsimp only at hm'
      rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | msg
      · simp [htry] at hm'
      simp only [htry] at hm'
      rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
          ((pqxdhSessionParams W).expectedAddrs g.party) msg .whisper rc g.session with ⟨err | pt, s'⟩
      · rw [hdec] at hm'
        cases err
        all_goals simp at hm'
      rw [hdec] at hm'
      rcases hrem : s'.remoteIdentity with _ | k
      · simp [hrem] at hm'
      simp only [hrem] at hm'
      split_ifs at hm' with hnt
      · simp at hm'
      simp only [Option.some.injEq, Prod.mk.injEq] at hm'
      obtain ⟨hp', hs', g', hsess', hst', hwf'⟩ :=
        pqParty_step_same_dir hwf hpeer hlr (Bool.eq_false_iff.mpr hnt) hstep hm'.1.symm
      refine ⟨hp'.trans hdP, hs', x, g', hsess', fun ep' => ?_⟩
      rw [hst']
      exact hmk g' ep' (hst' ▸ hwf')
    rw [hp]
    cases P with
    | A =>
      rcases hshape with ⟨x, g, rfl⟩
      cases hpk : c.head? == some wirePrekey with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hwh : c.head? = some wireWhisper
        · exact hWhisper rfl rfl rfl (by simp [cliPqDirA, lastResortUses]) hwh fun g' _ hwf' =>
            ⟨x, g', hwf', rfl, rfl, hpaths, rfl⟩
        · exact cliPqRecv_model_dir_eq_proj (X := X) hwf rfl hp hdir hpaths hraw_eq (some none)
            ((hCli _ hwf).2.2.2.2.1 c rc hclen hwh fun hc => by simp [hc] at hpk) fun _ _ h => nomatch h
    | B =>
      cases hdec : bhDecodePreKeyMsgE c with
      | none =>
        cases hmal : bhMalformedPreKeyForBob (!s.bin.bytes.isEmpty) bi.hdr c with
        | true =>
          simp only [↓reduceIte]
          let hmal_call := fun body (hc_eq : c = wirePrekey :: body) hrej =>
            cliPqRecv_model_dir_eq_proj (l := l) (X := X) hwf hstP hp hdir hpaths hraw_eq (some none)
              (hc_eq.symm ▸ (hCli _ hwf).2.2.2.2.2 body rc (by
                rw [hc_eq] at hclen
                simp only [List.length_cons] at hclen
                omega) hrej) fun _ _ h => nomatch h
          rcases hshape with ⟨rfl, rfl⟩ | ⟨x, g, rfl, habk, hne_emp⟩
          · obtain ⟨body, hc_eq, hrej⟩ := pksmRejectedAt_of_bhMalformedPreKeyForBob
              (st := cliPqxdhDirBobBeforeAccept bi sigs) hmal (fun _ => rfl) (fun h => by simp [cliPartyStateB0] at h)
            exact hmal_call body hc_eq hrej
          · obtain ⟨body, hc_eq, hrej⟩ := pksmRejectedAt_of_bhMalformedPreKeyForBob
              (st := { cliPqxdhDirBobAfterAccept bi sigs with session := some (x, g) })
              hmal (fun h => by simp [hne_emp] at h) (fun _ x0 g0 hsess => by
                rcases Option.some.inj hsess with ⟨rfl, rfl⟩
                obtain ⟨⟨g₀, hR, _, hgs⟩, _, _⟩ := hwf.1 x g rfl
                exact ⟨habk, hgs ▸ (reachPq_invCli hR).sessionVersion_eq⟩)
            exact hmal_call body hc_eq hrej
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hemp : s.bin.bytes.isEmpty || s.bin.epochs.epoch == 0 with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hwh : c.head? == some wireWhisper with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              rcases hshape with ⟨rfl, rfl⟩ | ⟨x, g, rfl, habk, _⟩
              · simp [cliPartyStateB0] at hemp
              obtain ⟨hp1, _, hpeer1, _, _, hlr1, hpaths1⟩ := cliPqDirB1_props bi sigs
              exact hWhisper rfl hp1 hpeer1 hlr1 (beq_iff_eq.mp hwh) fun g' _ hwf' =>
                Or.inr ⟨x, g', hwf', habk, rfl, rfl, hpaths.trans hpaths1, rfl⟩
      | some m =>
        have hc_eq : c = wirePrekey :: m.bytes := (bhDecodePreKeyMsgE_eq_some_imp hdec).1
        have hinner : m.inner.length + 2048 < 2 ^ 32 := by
          unfold cliPqLenOk at hlen
          rw [hdec] at hlen
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp hlen).2
        have hPrekeyCall :
            (s.bin.bytes.isEmpty = true → m = bhExpectedPreKeyMsg bi.meA.regId bi.hdr m.inner) →
            m.baseKey = u8Vec 32 bi.hdr.ekAPk → RecvGoal := fun hm_if_empty hbk => by
          set d1 := cliPqxdhDirBobAfterAccept bi sigs
          obtain ⟨hp1, _, hpeer1, _, _, hlr1, hpaths1⟩ := cliPqDirB1_props bi sigs
          rcases hshape with ⟨rfl, rfl⟩ | ⟨x, g, rfl, habk, _⟩
          · set d0 := cliPqxdhDirBobBeforeAccept bi sigs
            refine cliPqRecv_model_dir_eq_proj (X := X) hwf rfl rfl rfl rfl hraw_eq (pqRecvPrekeyModel X W _ m rc)
              (hc_eq.symm ▸ (hCli _ hwf).2.2.2.1 m rc hinner (fun _ _ h => by cases h))
              fun st' out hmod => ?_
            have hm_eq := hm_if_empty rfl
            have hstep : PqStep X W d0 st' :=
              PqStep.recvPrekey m rc st' out hinner (by simp [d0, cliPqxdhDirBobBeforeAccept]) hmod
            unfold pqRecvPrekeyModel at hmod
            rcases htry : SignalMessage.tryFrom protoSignalCodec m.inner with _ | inner
            · simp [htry] at hmod
            simp only [htry] at hmod
            split_ifs at hmod
            · simp at hmod
            simp only [show d0.session = none from rfl] at hmod
            rcases hpk : preKeysNamedBy d0 m with _ | k
            · simp [hpk] at hmod
            simp only [hpk] at hmod
            rcases hrec : recvPrekeyState X W d0.party d0.me k m rc with _ | (_ | ⟨x', g', pt⟩)
            · simp [hrec] at hmod
            · simp [hrec] at hmod
            simp only [hrec] at hmod
            rcases hmk : markKyberUsed d0 m with _ | st1
            · simp [hmk] at hmod
            simp only [hmk, Option.some.injEq, Prod.mk.injEq] at hmod
            rcases hmod with ⟨rfl, rfl⟩
            have hd1_eq : removeOpk st1 m = d1 := by
              have hmk0 : markKyberUsed d0 (bhExpectedPreKeyMsg bi.meA.regId bi.hdr []) = some st1 := by
                rw [← hmk, hm_eq]
                rfl
              change removeOpk st1 m = removeOpk ((markKyberUsed d0 _).getD d0) _
              rw [hmk0, hm_eq]
              rfl
            have hst' :
                ({ removeOpk st1 m with
                   peerId := some ⟨⟨m.idPub⟩⟩
                   session := some (x', g') } : PqParty) = { d1 with session := some (x', g') } := by
              dsimp only
              rw [hd1_eq, show some (⟨⟨m.idPub⟩⟩ : IdentityKey) = d1.peerId by
                rw [hpeer1, hm_eq]
                rfl]
            have habk' : x'.aliceBaseKey = djbKey (u8Vec 32 bi.hdr.ekAPk) := by
              unfold recvPrekeyState at hrec
              simp only [htry] at hrec
              split_ifs at hrec
              · simp at hrec
              rcases hak : SignalPqxdh.Model.acceptKeys (modelPrims X W) (acceptInput W d0.me k m) with _ | dk
              · simp [hak] at hrec
              simp only [hak] at hrec
              split at hrec
              · simp only [Option.some.injEq, Prod.mk.injEq] at hrec
                rw [← hrec.1, hm_eq]
                rfl
              · cases hrec
              · simp at hrec
            have hwf' := (wfPq_step_r3 hwf hstep (by
              rw [hst']
              unfold lastResortUses
              exact Nat.lt_of_le_of_lt hlr1 (by decide))).1
            refine ⟨?_, hstep, x', g', rfl,
              fun _ => Or.inr ⟨x', g', hst' ▸ hwf', habk', rfl, rfl, rfl, ?_⟩⟩
            · simpa [d1, hp1] using congrArg PqParty.party hst'
            · rw [hst']
          · have hmatch : ∀ x0 g0, ({ d1 with session := some (x, g) } : PqParty).session = some (x0, g0) →
                PqSessionMatches x0 g0 m := by
              rintro x0 g0 ⟨rfl, rfl⟩
              obtain ⟨⟨g₀, hR, _, hgs⟩, _, _⟩ := hwf.1 x g rfl
              refine ⟨?_, ?_⟩
              · rw [habk, hbk]
              · rw [← hgs, (reachPq_invCli hR).sessionVersion_eq]
            refine cliPqRecv_model_dir_eq_proj (X := X) hwf hp1 hp hdir hpaths hraw_eq (pqRecvPrekeyModel X W _ m rc)
              (hc_eq.symm ▸ (hCli _ hwf).2.2.2.1 m rc hinner hmatch) fun st' out hmod => ?_
            have hstep := PqStep.recvPrekey m rc st' out hinner hmatch hmod
            unfold pqRecvPrekeyModel at hmod
            rcases htry : SignalMessage.tryFrom protoSignalCodec m.inner with _ | inner
            · simp [htry] at hmod
            simp only [htry] at hmod
            by_cases hnt : (!({ d1 with session := some (x, g) } : PqParty).trusts ⟨⟨m.idPub⟩⟩) = true
            · simp [hnt] at hmod
            simp only [Bool.eq_false_iff.mpr hnt, Bool.false_eq_true, ↓reduceIte, hmatch x g rfl] at hmod
            split_ifs at hmod
            · simp at hmod
            rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
                ((pqxdhSessionParams W).expectedAddrs g.party) inner .preKey rc g.session with ⟨err | pt, s'⟩
            · rw [hdec] at hmod
              cases err
              all_goals simp at hmod
            simp only [hdec, Option.some.injEq, Prod.mk.injEq] at hmod
            obtain ⟨hp', hs', g', hsess', hst', hwf'⟩ :=
              pqParty_step_same_dir hwf hpeer1 hlr1 (Bool.eq_false_iff.mpr hnt) hstep hmod.1.symm
            refine ⟨hp'.trans hp1, hs', x, g', hsess',
              fun _ => Or.inr ⟨x, g', hst' ▸ hwf', habk, rfl, rfl, hpaths.trans hpaths1, ?_⟩⟩
            rw [hst']
        cases hemp : s.bin.bytes.isEmpty || s.bin.epochs.epoch == 0 with
        | true =>
          simp only [↓reduceIte]
          cases hexp : c == wirePrekey :: (bhExpectedPreKeyMsg bi.meA.regId bi.hdr m.inner).bytes with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            have hm_eq : m = bhExpectedPreKeyMsg bi.meA.regId bi.hdr m.inner := by
              have hd' := cliBhDecodePreKeyMsgE_wirePrekey (bhExpectedPreKeyMsg bi.meA.regId bi.hdr m.inner)
              rw [← beq_iff_eq.mp hexp, hdec] at hd'
              exact Option.some.inj hd'
            exact hPrekeyCall (fun _ => hm_eq) (hm_eq ▸ rfl)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hhdr : bhHdrOfPreKeyMsg m == bi.hdr with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            have hbk : m.baseKey = u8Vec 32 bi.hdr.ekAPk := by
              have h1 : vecU8 m.baseKey = bi.hdr.ekAPk := congrArg SignalPqxdh.HandshakeHdr.ekAPk (beq_iff_eq.mp hhdr)
              rw [← h1, u8Vec_vecU8_eq]
            exact hPrekeyCall (fun he => by simp [he] at hemp) hbk

/-! ## SM oracle and driver commutation with `projCliDrv` -/

private theorem cliPartyDirInv_update {S : SignalPqxdh.Setup} {l : Nat} {W : PEParams}
    {bi : ModelDriverInstance S l} {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {st : Party → CliPartyState} (hGs : ∀ Q, CliPartyDirInv W bi sigs Q (st Q))
    {P : Party} {s' : CliPartyState} (hs' : CliPartyDirInv W bi sigs P s') :
    ∀ Q, CliPartyDirInv W bi sigs Q (Function.update st P s' Q) := fun Q => by
  by_cases hQ : Q = P
  · subst hQ
    simpa using hs'
  · simp [Function.update_of_ne hQ]
    exact hGs Q

private theorem bind_map_inv {α β γ : Type} (proj : β → γ) (inv : β → Prop)
    (m : ProbComp α) (f₁ : α → ProbComp β) (f₂ : α → ProbComp γ)
    (h : ∀ a ∈ support m, proj <$> f₁ a = f₂ a ∧ ∀ z ∈ support (f₁ a), inv z) :
    proj <$> (m >>= f₁) = (m >>= f₂) ∧ ∀ z ∈ support (m >>= f₁), inv z := by
  refine ⟨?_, ?_⟩
  · rw [map_bind]
    exact bind_congr_of_forall_mem_support _ fun a ha => (h a ha).1
  · intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨a, ha, hz⟩ := hz
    exact (h a ha).2 z hz

private theorem cliOracleImplR_send_or_chall_step {S : SignalPqxdh.Setup} {l : Nat} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hl : l < 10 ^ 6) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (bi : ModelDriverInstance S l)
    (gsProj : Option (SM.GameState BinState (Plain l) Bytes))
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (stA0 stB0 : CliPartyState) (stA0' stB0' : BinState)
    (gs : SM.GameState CliPartyState (Plain l) Bytes) (hGs : ∀ P, CliPartyDirInv W bi sigs P (gs.st P))
    (isChall : Bool) (P : Party) (m₀ m₁ : Plain l) (rCoins : Option (BitVec 512)) :
    let schemeDir := Dir.cliPqScheme run l bi stA0 stB0
    let schemeProj := cliPqScheme run W l { bi with gs := gsProj } sigs stA0' stB0'
    let cfgDir := cliConfigSpkS (St := CliPartyState) (Msg := Plain l) decT encT
    let cfgProj := bhConfigSpkS (Msg := Plain l) decT encT
    let mDir := if isChall then (SM.challR schemeDir (2 + 1) qep cfgDir (P, m₀, m₁, rCoins)).run gs
      else (SM.transmitR schemeDir (2 + 1) qep cfgDir (P, m₀, rCoins)).run gs
    let mProj := if isChall then (SM.challR schemeProj (2 + 1) qep cfgProj (P, m₀, m₁, rCoins)).run
        (mapSt CliPartyState.bin gs)
      else (SM.transmitR schemeProj (2 + 1) qep cfgProj (P, m₀, rCoins)).run (mapSt CliPartyState.bin gs)
    Prod.map id (mapSt CliPartyState.bin) <$> mDir = mProj ∧
    ∀ z ∈ support mDir, ∀ Q, CliPartyDirInv W bi sigs Q (z.2.st Q) := by
  have hSendRec : ∀ (gs₁ : SM.GameState CliPartyState (Plain l) Bytes) (m : Plain l) (coins : BitVec 512)
      (ch : Bool), (∀ Q, CliPartyDirInv W bi sigs Q (gs₁.st Q)) →
      let sD := (Dir.cliPqScheme run l bi stA0 stB0).send (gs₁.st P) m coins
      let sP := (cliPqScheme run W l { bi with gs := gsProj } sigs stA0' stB0').send
        ((mapSt CliPartyState.bin gs₁).st P) m coins
      Prod.map id (mapSt CliPartyState.bin)
        (some sD.2, gs₁.record (2 + 1) P sD.1 ⟨⟨P, gs₁.epoch P, gs₁.idx P + 1⟩, m, sD.2⟩ ch) =
        (some sP.2, (mapSt CliPartyState.bin gs₁).record (2 + 1) P sP.1
          ⟨⟨P, (mapSt CliPartyState.bin gs₁).epoch P, (mapSt CliPartyState.bin gs₁).idx P + 1⟩, m, sP.2⟩ ch) ∧
      ∀ Q, CliPartyDirInv W bi sigs Q
        ((gs₁.record (2 + 1) P sD.1 ⟨⟨P, gs₁.epoch P, gs₁.idx P + 1⟩, m, sD.2⟩ ch).st Q) := by
    intro gs₁ m coins ch hGs₁
    have hm : m.toList.length < 2 ^ 32 := by
      rw [List.Vector.toList_length]
      omega
    obtain ⟨hs1, hs2, hsInv⟩ := cliPqSend_dir_eq_proj hCli (hGs₁ P) m.toList hm coins
    refine ⟨?_, fun Q => cliPartyDirInv_update hGs₁ hsInv Q⟩
    simp only [Prod.map_apply, id_eq, mapSt_epoch, mapSt_idx]
    rw [show (cliPqScheme run W l { bi with gs := gsProj } sigs stA0' stB0').send ((mapSt CliPartyState.bin gs₁).st P)
        m coins = ((Dir.cliPqScheme run l bi stA0 stB0).send (gs₁.st P) m coins |>.1.bin,
          (Dir.cliPqScheme run l bi stA0 stB0).send (gs₁.st P) m coins |>.2) from Prod.ext hs1.symm hs2.symm,
      ← mapSt_record]
  cases isChall
  all_goals
    dsimp only
    unfold SM.transmitR SM.transmitImpl SM.challR SM.challImpl
    dsimp only
    simp only [StateT.run_bind, StateT.run_get, pure_bind,
      show (bhConfigSpkS (Msg := Plain l) decT encT).sendOK (mapSt CliPartyState.bin gs) P =
        (cliConfigSpkS (St := CliPartyState) (Msg := Plain l) decT encT).sendOK gs P from rfl,
      show (bhConfigSpkS (Msg := Plain l) decT encT).base =
        (cliConfigSpkS (St := CliPartyState) (Msg := Plain l) decT encT).base from rfl]
    by_cases hok : (cliConfigSpkS (St := CliPartyState) (Msg := Plain l) decT encT).sendOK gs P = true
    on_goal 2 => simp [Bool.eq_false_iff.mpr hok, hGs]
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, mapSt_win]
    by_cases hwin : gs.win = true
    on_goal 1 => simp [hwin, hGs]
    simp only [Bool.eq_false_iff.mpr hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, bind_assoc, pure_bind]
    refine bind_map_inv (Prod.map id (mapSt CliPartyState.bin))
      (fun z => ∀ Q, CliPartyDirInv W bi sigs Q (z.2.st Q)) _ _ _ fun ⟨coins, bad⟩ _ => ?_
    dsimp only
    rw [mapSt_epMgmt]
    cases hep : gs.epMgmt (2 + 1) qep P bad
    on_goal 1 => simp [hGs]
    rename_i gs₁
    simp only [Option.map_some, mapSt_safeCh, mapSt_epoch, mapSt_b, mapSt_idx]
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure,
      support_pure, Set.mem_singleton_iff, SMSchemeR.sendPart]
    obtain ⟨heq, hinv⟩ := hSendRec gs₁ m₀ coins false ((epMgmt_st_trans hep).1 ▸ hGs)
    exact ⟨congrArg pure heq, fun z hz Q => hz ▸ hinv Q⟩
  · by_cases hch : (!(gs₁.safeCh (2 + 1) P) ||
        !((cliConfigSpkS (St := CliPartyState) (Msg := Plain l) decT encT).base.challAllowedIn
          (gs₁.epoch P))) = true
    · simp [hch, hGs]
    · simp only [Bool.eq_false_iff.mpr hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind, map_pure, support_pure, Set.mem_singleton_iff, SMSchemeR.sendPart]
      obtain ⟨heq, hinv⟩ := hSendRec gs₁ _ coins true ((epMgmt_st_trans hep).1 ▸ hGs)
      exact ⟨congrArg pure heq, fun z hz Q => hz ▸ hinv Q⟩

theorem cliOracleImplR_transmit_step {S : SignalPqxdh.Setup} {l : Nat} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hl : l < 10 ^ 6) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (bi : ModelDriverInstance S l)
    (gsProj : Option (SM.GameState BinState (Plain l) Bytes))
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (stA0 stB0 : CliPartyState) (stA0' stB0' : BinState)
    (gs : SM.GameState CliPartyState (Plain l) Bytes) (hGs : ∀ P, CliPartyDirInv W bi sigs P (gs.st P))
    (q : Party × Plain l × Option (BitVec 512)) :
    let schemeDir := Dir.cliPqScheme run l bi stA0 stB0
    let schemeProj := cliPqScheme run W l { bi with gs := gsProj } sigs stA0' stB0'
    let cfgDir := cliConfigSpkS (St := CliPartyState) (Msg := Plain l) decT encT
    let cfgProj := bhConfigSpkS (Msg := Plain l) decT encT
    Prod.map id (mapSt CliPartyState.bin) <$> ((SM.transmitR schemeDir (2 + 1) qep cfgDir q).run gs) =
      (SM.transmitR schemeProj (2 + 1) qep cfgProj q).run (mapSt CliPartyState.bin gs) ∧
    ∀ z ∈ support ((SM.transmitR schemeDir (2 + 1) qep cfgDir q).run gs), ∀ P,
      CliPartyDirInv W bi sigs P (z.2.st P) := by
  exact cliOracleImplR_send_or_chall_step hCli hl qep decT encT bi gsProj sigs stA0 stB0 stA0' stB0' gs hGs
    false q.1 q.2.1 q.2.1 q.2.2

theorem cliOracleImplR_step {S : SignalPqxdh.Setup} {l : Nat} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hl : l < 10 ^ 6) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (bi : ModelDriverInstance S l)
    (gsProj : Option (SM.GameState BinState (Plain l) Bytes))
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (stA0 stB0 : CliPartyState) (stA0' stB0' : BinState)
    (gs : SM.GameState CliPartyState (Plain l) Bytes) (hGs : ∀ P, CliPartyDirInv W bi sigs P (gs.st P))
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    let schemeDir := Dir.cliPqScheme run l bi stA0 stB0
    let schemeProj := cliPqScheme run W l { bi with gs := gsProj } sigs stA0' stB0'
    let cfgDir := cliConfigSpkS (St := CliPartyState) (Msg := Plain l) decT encT
    let cfgProj := bhConfigSpkS (Msg := Plain l) decT encT
    Prod.map id (mapSt CliPartyState.bin) <$> ((cliOracleImplR CliPartyState.bin schemeDir (2 +
      1) qep cfgDir q).run gs) =
      (SM.oracleImplR schemeProj (2 + 1) qep cfgProj q).run (mapSt CliPartyState.bin gs) ∧
    ∀ z ∈ support ((cliOracleImplR CliPartyState.bin schemeDir (2 + 1) qep cfgDir q).run gs), ∀ P,
      CliPartyDirInv W bi sigs P (z.2.st P) := by
  intro schemeDir schemeProj cfgDir cfgProj
  rcases q with (((q₁ | ⟨P, m₀, m₁, rCoins⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · exact cliOracleImplR_transmit_step hCli hl qep decT encT bi gsProj sigs stA0 stB0 stA0' stB0' gs hGs q₁
  · exact cliOracleImplR_send_or_chall_step hCli hl qep decT encT bi gsProj sigs stA0 stB0 stA0' stB0' gs hGs
      true P m₀ m₁ rCoins
  · dsimp only [cliOracleImplR, SM.oracleImplR, QueryImpl.add_apply]
    unfold SM.deliverR
    simp only [StateT.run_bind, StateT.run_get, pure_bind, mapSt_win, mapSt_inTransit]
    cases hwin : gs.win with
    | true => simp [hGs]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hit : gs.inTransit P.other c with
      | none => simp [hGs]
      | some r =>
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
        refine bind_map_inv (Prod.map id (mapSt CliPartyState.bin))
          (fun z => ∀ Q, CliPartyDirInv W bi sigs Q (z.2.st Q)) _ _ _ fun rc _ => ?_
        obtain ⟨hrec_eq, hrec_inv⟩ := cliPqReceive_dir_eq_proj (l := l) hCli (hGs P) c rc
        rw [show (cfgProj.base.deliverWin && cfgProj.must (mapSt CliPartyState.bin gs) P r) =
            (cfgDir.base.deliverWin && cfgDir.must gs P r) from rfl,
          show schemeProj.receive ((mapSt CliPartyState.bin gs).st P) c rc =
            (schemeDir.receive (gs.st P) c rc).map (fun x => (x.1.bin, x.2.1, x.2.2.1, x.2.2.2)) from hrec_eq.symm,
          show (mapSt CliPartyState.bin gs).chall = gs.chall from rfl]
        cases hrec : schemeDir.receive (gs.st P) c rc with
        | none =>
          dsimp only [Option.map]
          cases cfgDir.base.deliverWin && cfgDir.must gs P r
          all_goals simp [mapSt, hGs]
        | some res =>
          rcases res with ⟨st', t', i', m'⟩
          dsimp only [Option.map]
          rw [mapSt_accept]
          cases (cfgDir.base.deliverWin && cfgDir.must gs P r) &&
            !(decide ((t', i', m') = (r.pos.epoch, r.pos.idx, r.msg)))
          all_goals
            refine ⟨?_, fun z hz P' => ?_⟩
            · simp [mapSt]
            · simp at hz
              exact hz ▸ cliPartyDirInv_update hGs (hrec_inv _ hrec) P'
  · dsimp only [cliOracleImplR, SM.oracleImplR, QueryImpl.add_apply]
    unfold SM.injectR
    simp only [StateT.run_bind, StateT.run_get, pure_bind, mapSt_win, mapSt_inTransit, mapSt_safeInj,
      show cfgProj.injOK = cfgDir.injOK from rfl, show cfgProj.base = cfgDir.base from rfl]
    cases hguard : gs.win || (gs.inTransit P.other c).isSome || !(gs.safeInj (2 + 1)) || !(cfgDir.injOK c) with
    | true => simp [hGs]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        bind_assoc, pure_bind]
      refine bind_map_inv (Prod.map id (mapSt CliPartyState.bin))
        (fun z => ∀ Q, CliPartyDirInv W bi sigs Q (z.2.st Q)) _ _ _ fun rc _ => ?_
      obtain ⟨hrec_eq, hrec_inv⟩ := cliPqReceive_dir_eq_proj (l := l) hCli (hGs P) c rc
      rw [show schemeProj.receive ((mapSt CliPartyState.bin gs).st P) c rc =
          (schemeDir.receive (gs.st P) c rc).map (fun x => (x.1.bin, x.2.1, x.2.2.1, x.2.2.2)) from hrec_eq.symm]
      cases hrec : schemeDir.receive (gs.st P) c rc with
      | none => simp [hGs]
      | some res =>
        rcases res with ⟨st', t', i', m'⟩
        dsimp only [Option.map]
        by_cases hqep : qep + 1 < t'
        · simp [hqep, hGs]
        simp only [hqep, ↓reduceIte, mapSt_trivial]
        by_cases htriv : gs.trivial (2 + 1) ⟨P.other, t', i'⟩ = true
        · simp only [htriv, ↓reduceIte]
          refine ⟨?_, fun z hz P' => ?_⟩
          · simp [mapSt_accept]
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hz
            exact hz ▸ cliPartyDirInv_update hGs (hrec_inv _ hrec) P'
        · simp only [Bool.eq_false_iff.mpr htriv, Bool.false_eq_true, ↓reduceIte]
          cases cfgDir.base.injectFull t'
          all_goals simp [mapSt, hGs]
  · dsimp only [cliOracleImplR, SM.oracleImplR, QueryImpl.add_apply]
    unfold SM.corrR
    simp only [StateT.run_map, StateT.run_bind, StateT.run_get, pure_bind,
      show ((mapSt CliPartyState.bin gs).win || !((mapSt CliPartyState.bin gs).corrAllowed P) ||
        (cfgProj.r1 && inWindow (mapSt CliPartyState.bin gs) P) ||
        !(cfgProj.corrOK (mapSt CliPartyState.bin gs) P)) =
        (gs.win || !(gs.corrAllowed P) || (cfgDir.r1 && inWindow gs P) || !(cfgDir.corrOK gs P)) from rfl]
    cases hg : gs.win || !(gs.corrAllowed P) || (cfgDir.r1 && inWindow gs P) || !(cfgDir.corrOK gs P) with
    | true => simp [hGs]
    | false => simp [mapSt_afterCorr, show (gs.afterCorr P).st = gs.st from rfl, hGs]

/-! ### `KeyInd` `spkLookup` invariance and `projCliDrv` state invariant -/

@[expose] def spkLookup (idx₀ : Nat × Nat) (bs : List ((Nat × Nat) × SignalPqxdh.SpkBundleEntry)) :
    Option (SignalPqxdh.Bytes × SignalPqxdh.Bytes) :=
  (bs.find? (fun (idx, _) => idx == idx₀)).map (fun (_, e) => (e.spkSig, e.pqspkSig))

theorem cliPqSigsOf_eq_of_spkLookup {S : SignalPqxdh.Setup} {l : Nat}
    {kst₁ kst₂ : SignalPqxdh.KeyIndState S} {bi : ModelDriverInstance S l}
    {sigPair : SignalPqxdh.Bytes × SignalPqxdh.Bytes}
    (h₁' : spkLookup (bi.respSlot.1.val, bi.respSlot.2.val) kst₁.spkBundles = some sigPair)
    (h₂' : spkLookup (bi.respSlot.1.val, bi.respSlot.2.val) kst₂.spkBundles = some sigPair) :
    cliPqSigsOf kst₂ bi = cliPqSigsOf kst₁ bi := by
  rcases hf₁ : kst₁.spkBundles.find? (fun (idx, _) => idx == (bi.respSlot.1.val, bi.respSlot.2.val)) with _ | ⟨_, e₁⟩
  · simp [spkLookup, hf₁] at h₁'
  rcases hf₂ : kst₂.spkBundles.find? (fun (idx, _) => idx == (bi.respSlot.1.val, bi.respSlot.2.val)) with _ | ⟨_, e₂⟩
  · simp [spkLookup, hf₂] at h₂'
  simp only [spkLookup, hf₁, hf₂, Option.map_some, Option.some.injEq] at h₁' h₂'
  have heq := h₂'.trans h₁'.symm
  simp only [Prod.mk.injEq] at heq
  simp [cliPqSigsOf, hf₁, hf₂, heq.1, heq.2]

private theorem pqxdhKeyIndImpl_preserves_spkLookup {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S) (kst : SignalPqxdh.KeyIndState S)
    {z : SignalPqxdh.KeyIndResponse × SignalPqxdh.KeyIndState S}
    (hz : z ∈ support ((SignalPqxdh.pqxdhKeyIndImpl false S P q).run kst)) :
    ∀ idx₀ sigPair, spkLookup idx₀ kst.spkBundles = some sigPair → spkLookup idx₀ z.2.spkBundles = some sigPair := by
  cases q with
  | genSPK u j =>
    unfold SignalPqxdh.pqxdhKeyIndImpl at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hany
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ fun _ _ h => h
    cases hfu : kst.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [hfu, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ fun _ _ h => h
    | some _ =>
      simp only [hfu, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, _, _, ⟨_, _⟩, _, _, _, rfl⟩
      intro idx₀ sigPair hl
      unfold spkLookup at hl ⊢
      rcases hfd : kst.spkBundles.find? (fun (idx, _) => idx == idx₀) with _ | ⟨idx, e⟩
      · simp [hfd] at hl
      have hidx_eq : idx = idx₀ :=
        beq_iff_eq.mp (by simpa using List.find?_some hfd : (idx == idx₀) = true)
      have hkne : ((u.val, j.val) == idx₀) = false := Bool.eq_false_iff.mpr fun hk =>
        hany (List.any_eq_true.mpr ⟨(idx, e), List.mem_of_find?_eq_some hfd,
          beq_iff_eq.mpr (hidx_eq.trans (beq_iff_eq.mp hk).symm)⟩)
      simpa [List.find?, hkne, hfd] using hl
  | revealSpkSk u j =>
    unfold SignalPqxdh.pqxdhKeyIndImpl at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    cases hfu : kst.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none =>
      simp only [hfu, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ fun _ _ h => h
    | some _ =>
      simp only [hfu, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      intro idx₀ sigPair h
      have hmap : ∀ bs : List ((Nat × Nat) × SignalPqxdh.SpkBundleEntry),
          spkLookup idx₀ (bs.map fun (idx, b) => if idx == (u.val, j.val) then
            (idx, { b with revealed := true }) else (idx, b)) = spkLookup idx₀ bs := fun bs => by
        unfold spkLookup
        induction bs with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨idx, b⟩
          simp only [List.map_cons]
          split_ifs
          all_goals
            simp only [List.find?_cons]
            cases idx == idx₀
            · exact ih
            · rfl
      rwa [hmap]
  | _ =>
    suffices hEq : z.2.spkBundles = kst.spkBundles by exact fun _ _ h => hEq.symm ▸ h
    revert z hz
    change PreservesAt (fun s : SignalPqxdh.KeyIndState S => s.spkBundles) kst _
    unfold SignalPqxdh.pqxdhKeyIndImpl
    dsimp only
    repeat
      first
      | with_reducible apply PreservesAt.pure
      | with_reducible apply PreservesAt.get_bind
      | (with_reducible apply PreservesAt.liftM_bind
         intro _)
      | (with_reducible apply PreservesAt.recordKeyIndResp_pure
         intro _
         rfl)
      | (with_reducible apply PreservesAt.runKeyIndInitiate
         intro _ _
         rfl)
      | (with_reducible apply PreservesAt.set_bind
         rfl)
      | (split
         all_goals try dsimp only)

/-- Projects `bhInsts` for `CliDriverState` by mapping party states through `CliPartyState.bin`. -/
@[expose] def projInsts {S : SignalPqxdh.Setup} {l : Nat} (cds : CliDriverState S l) : List (ModelDriverInstance S l) :=
  cds.bhInsts.zipWith (fun bi gsOpt => { bi with gs := gsOpt.map (mapSt CliPartyState.bin) }) cds.instGs

/-- Project `CliDriverState` to `ModelDriverState` for `cliDrvImpl`. -/
@[expose] def projCliDrv {S : SignalPqxdh.Setup} {l : Nat} (cds : CliDriverState S l) : ModelDriverState S l :=
  { cds.toModelDriverState with bhInsts := projInsts cds }

/-- Driver + `KeyInd` state invariant for the retained-directory CLI game. -/
@[expose] def CliRetainedStateInv {S : SignalPqxdh.Setup} {l : Nat} (W : PEParams)
    (cds : CliDriverState S l) (kst : SignalPqxdh.KeyIndState S) : Prop :=
  cds.instGs.length = cds.bhInsts.length ∧
  ∀ (i : Nat) (bi : ModelDriverInstance S l), cds.bhInsts[i]? = some bi →
    (∃ gsOpt : Option (SM.GameState CliPartyState (Plain l) Bytes),
      cds.instGs[i]? = some gsOpt ∧ bi.gs = gsOpt.map (cliMapGameState CliPartyState.bin)) ∧
    (∃ sigPair, spkLookup (bi.respSlot.1.val, bi.respSlot.2.val) kst.spkBundles = some sigPair) ∧
    (∀ gs : SM.GameState CliPartyState (Plain l) Bytes,
      cds.instGs[i]? = some (some gs) → ∀ P, CliPartyDirInv W bi (cliPqSigsOf kst bi) P (gs.st P))

theorem cliRetainedStateInv_init {S : SignalPqxdh.Setup} {l : Nat} (W : PEParams) (kst : SignalPqxdh.KeyIndState S) :
    CliRetainedStateInv (S := S) (l := l) W {} kst := ⟨rfl, fun _ _ h => by simp at h⟩

theorem cliRetainedStateInv_of_spkLookup {S : SignalPqxdh.Setup} {l : Nat} {W : PEParams}
    {cds cds' : CliDriverState S l} {kst kst' : SignalPqxdh.KeyIndState S}
    (hInv : CliRetainedStateInv W cds kst) (hbi : cds'.bhInsts = cds.bhInsts) (higs : cds'.instGs = cds.instGs)
    (hspk : ∀ idx₀ sigPair,
      spkLookup idx₀ kst.spkBundles = some sigPair → spkLookup idx₀ kst'.spkBundles = some sigPair) :
    CliRetainedStateInv W cds' kst' := by
  refine ⟨by rw [higs, hbi, hInv.1], fun i bi hget => ?_⟩
  rw [hbi] at hget
  obtain ⟨⟨gsOpt, hgsOpt, hbigs⟩, ⟨sigPair, hsig⟩, hdir⟩ := hInv.2 i bi hget
  have hsig' := hspk _ _ hsig
  refine ⟨⟨gsOpt, higs ▸ hgsOpt, hbigs⟩, ⟨sigPair, hsig'⟩, fun gs hgs P => ?_⟩
  rw [higs] at hgs
  rw [cliPqSigsOf_eq_of_spkLookup (h₁' := hsig) (h₂' := hsig')]
  exact hdir gs hgs P

private theorem zipWith_getElem?_ret {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β) (i : Nat), (xs.zipWith f ys)[i]? =
      match xs[i]?, ys[i]? with
      | some x, some y => some (f x y)
      | _, _ => none
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, i + 1 => zipWith_getElem?_ret f xs ys i

private theorem zipWith_set_ret {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β) (i : Nat) (x : α) (y : β), (xs.set i x).zipWith f (ys.set i y) =
      (xs.zipWith f ys).set i (f x y)
  | [], _, _, _, _ | _ :: _, [], _, _, _ => by simp
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, x, y => by simp [zipWith_set_ret f xs ys i x y]

private theorem zipWith_any_congr_ret {α β γ : Type} (f : α → β → γ) (p : γ → Bool) (q : α → Bool) :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length →
      (∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → p (f x y) = q x) → (xs.zipWith f ys).any p = xs.any q
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, h, hpq => by
    simp only [List.zipWith_cons_cons, List.any_cons, hpq 0 x y rfl rfl,
      zipWith_any_congr_ret f p q xs ys (Nat.succ.inj h) fun i a b ha hb => hpq (i + 1) a b ha hb]

theorem bhDrvInstClean_projCliDrv {S : SignalPqxdh.Setup} {l : Nat}
    {cds : CliDriverState S l} (hlen : cds.instGs.length = cds.bhInsts.length) (i : Nat) :
    bhDrvInstClean (projCliDrv cds) i = bhDrvInstClean cds.toModelDriverState i := by
  unfold bhDrvInstClean projCliDrv projInsts
  dsimp only
  rw [zipWith_getElem?_ret]
  cases hbi : cds.bhInsts[i]? with
  | none => rfl
  | some bi =>
    rw [List.getElem?_eq_getElem (hlen ▸ (List.getElem?_eq_some_iff.mp hbi).1)]
    cases cds.instMeta[i]?
    all_goals rfl

theorem bhDrvGuard_projCliDrv {S : SignalPqxdh.Setup} {l : Nat}
    {cds : CliDriverState S l} (hlen : cds.instGs.length = cds.bhInsts.length) (sid : SignalPqxdh.SessionId S) :
    bhDrvGuard (projCliDrv cds) sid = bhDrvGuard cds.toModelDriverState sid := by
  unfold bhDrvGuard projCliDrv projInsts
  dsimp only
  rw [zipWith_any_congr_ret _ _ (fun bi => bi.sid == sid) cds.bhInsts cds.instGs hlen (fun _ _ _ _ _ => rfl)]
  cases cds.sends.find? (fun (s, _, _) => s == sid) with
  | none => rfl
  | some sh =>
    rcases sh with ⟨_, bnd, hdr⟩
    dsimp only
    rw [zipWith_any_congr_ret _ _ (fun bi => bi.hdr.ekAPk == hdr.ekAPk) cds.bhInsts cds.instGs hlen
      (fun _ _ _ _ _ => rfl)]

theorem driverSomeInstanceWon_projCliDrv {S : SignalPqxdh.Setup} {l : Nat} {W : PEParams}
    {cds : CliDriverState S l} {kst : SignalPqxdh.KeyIndState S} (hInv : CliRetainedStateInv W cds kst) (b : Bool) :
    driverSomeInstanceWon (projCliDrv cds) b = driverSomeInstanceWon cds.toModelDriverState b := by
  unfold driverSomeInstanceWon projCliDrv projInsts
  exact zipWith_any_congr_ret _ _ _ cds.bhInsts cds.instGs hInv.1 fun i bi gsOpt hbi hgs => by
    obtain ⟨gsOpt', hgs', hbigs⟩ := (hInv.2 i bi hbi).1
    obtain rfl := Option.some.inj (hgs.symm.trans hgs')
    rw [hbigs]
    cases gsOpt
    all_goals rfl

/-! ### Driver oracle commutation -/

private theorem twoStateProj_pure {α σ₁ σ₂ τ : Type} {proj : σ₁ → σ₂} {inv : σ₁ → τ → Prop}
    {a : α} {s : σ₁} {kst : τ} (hInv : inv s kst) :
    Prod.map (Prod.map id proj) id <$> (((Pure.pure a : StateT σ₁ (StateT τ ProbComp) α).run s).run kst) =
      ((Pure.pure a : StateT σ₂ (StateT τ ProbComp) α).run (proj s)).run kst ∧
    ∀ z ∈ support (((Pure.pure a : StateT σ₁ (StateT τ ProbComp) α).run s).run kst), inv z.1.2 z.2 := by
  simp only [StateT.run_pure, map_pure, Prod.map_apply, id_eq, support_pure, Set.mem_singleton_iff]
  exact ⟨trivial, fun _ hz => hz ▸ hInv⟩

private theorem bhRunInitiate_withInsts {S : SignalPqxdh.Setup} {l : Nat}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bnd : SignalPqxdh.PreKeyBundleInput)
    (ds : ModelDriverState S l) (insts : List (ModelDriverInstance S l)) (kst : SignalPqxdh.KeyIndState S) :
    Prod.map (Prod.map id (fun ds' => { ds' with bhInsts := insts })) id <$>
        (((bhRunInitiate S P sid u bnd false).run ds).run kst) =
      ((bhRunInitiate S P sid u bnd false).run { ds with bhInsts := insts }).run kst ∧
    ∀ z ∈ support (((bhRunInitiate S P sid u bnd false).run ds).run kst),
      z.1.2.bhInsts = ds.bhInsts ∧ z.2.spkBundles = kst.spkBundles := by
  let proj : ModelDriverState S l → ModelDriverState S l := fun ds' => { ds' with bhInsts := insts }
  let inv : (SignalPqxdh.KeyIndResponse × ModelDriverState S l) × SignalPqxdh.KeyIndState S → Prop :=
    fun z => z.1.2.bhInsts = ds.bhInsts ∧ z.2.spkBundles = kst.spkBundles
  unfold bhRunInitiate
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc]
  cases hs : kst.sessions.any (fun e => e.sid == sid) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases kst.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp
    | some p =>
      dsimp only
      split_ifs
      · simp
      · simp
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_liftM, bind_assoc, pure_bind]
        exact bind_map_inv (Prod.map (Prod.map id proj) id) inv _ _ _ fun _ _ => by simp [proj, inv]
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_liftM, bind_assoc, pure_bind]
        refine bind_map_inv (Prod.map (Prod.map id proj) id) inv _ _ _ fun t_init _ => ?_
        cases P.kemEncaps bnd.pqspkB (tapeKemCoins t_init) with
        | none => simp [proj, inv]
        | some sc =>
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_liftM, bind_assoc, pure_bind]
          refine bind_map_inv (Prod.map (Prod.map id proj) id) inv _ _ _ fun ⟨_, _⟩ _ => ?_
          dsimp only
          cases SignalPqxdh.keyIndPartnerRandKey? P kst.respSessions _ with
          | none =>
            simp only [StateT.run_bind, StateT.run_lift, StateT.run_liftM, StateT.run_set, StateT.run_modify,
              bind_assoc, pure_bind]
            refine bind_map_inv (Prod.map (Prod.map id proj) id) inv _ _ _ fun _ _ => ?_
            cases SignalPqxdh.findHonestPrincipal P kst.principals bnd.ikB
            all_goals simp [proj, inv]
          | some _ =>
            cases SignalPqxdh.findHonestPrincipal P kst.principals bnd.ikB
            all_goals simp [proj, inv]

theorem bhDrvKeyInd_step_proj {S : SignalPqxdh.Setup} {l : Nat} {W : PEParams}
    (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S)
    (cds : CliDriverState S l) (kst : SignalPqxdh.KeyIndState S) (hInv : CliRetainedStateInv W cds kst) :
    Prod.map (Prod.map id projCliDrv) id <$> (((bhLiftCli (bhDrvKeyInd S l P false q)).run cds).run kst) =
      ((bhDrvKeyInd S l P false q).run (projCliDrv cds)).run kst ∧
    ∀ z ∈ support (((bhLiftCli (bhDrvKeyInd S l P false q)).run cds).run kst), CliRetainedStateInv W z.1.2 z.2 := by
  let inv : (SignalPqxdh.KeyIndResponse × CliDriverState S l) × SignalPqxdh.KeyIndState S → Prop :=
    fun z => CliRetainedStateInv W z.1.2 z.2
  have hMirrorProj : ∀ (ds' : ModelDriverState S l) q' r, ds'.bhInsts = cds.bhInsts →
      projCliDrv { cds with toModelDriverState := bhDrvMirror ds' q' r } =
        bhDrvMirror { ds' with bhInsts := projInsts cds } q' r := fun ds' q' r hbi => by
    unfold projCliDrv projInsts bhDrvMirror
    dsimp only
    rw [hbi]
  have hMirPure : ∀ (q' : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse)
      (kst' : SignalPqxdh.KeyIndState S),
      (∀ idx₀ sigPair, spkLookup idx₀ kst.spkBundles = some sigPair → spkLookup idx₀ kst'.spkBundles = some sigPair) →
      Prod.map (Prod.map id projCliDrv) id <$>
          (pure ((r, { cds with toModelDriverState := bhDrvMirror cds.toModelDriverState q' r }), kst') :
            ProbComp ((SignalPqxdh.KeyIndResponse × CliDriverState S l) × SignalPqxdh.KeyIndState S)) =
        pure ((r, bhDrvMirror (projCliDrv cds) q' r), kst') ∧
      ∀ z ∈ support (pure ((r, { cds with toModelDriverState := bhDrvMirror cds.toModelDriverState q' r }), kst') :
            ProbComp ((SignalPqxdh.KeyIndResponse × CliDriverState S l) × SignalPqxdh.KeyIndState S)),
        inv z := fun q' r kst' hspk => by
    simp only [map_pure, Prod.map_apply, id_eq, support_pure, Set.mem_singleton_iff]
    rw [hMirrorProj cds.toModelDriverState q' r rfl]
    exact ⟨rfl, fun _ hz => hz ▸ cliRetainedStateInv_of_spkLookup hInv rfl rfl hspk⟩
  let liftKi (q' : SignalPqxdh.KeyIndQuery S) : BHDrvM S l SignalPqxdh.KeyIndResponse := do
    let r ← StateT.lift (SignalPqxdh.pqxdhKeyIndImpl false S P q')
    modify (fun ds => bhDrvMirror ds q' r)
    return r
  have hLiftKeyInd : ∀ q',
      Prod.map (Prod.map id projCliDrv) id <$> (((bhLiftCli (liftKi q')).run cds).run kst) =
        ((liftKi q').run (projCliDrv cds)).run kst ∧
      ∀ z ∈ support (((bhLiftCli (liftKi q')).run cds).run kst), CliRetainedStateInv W z.1.2 z.2 := fun q' => by
    unfold bhLiftCli liftKi
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_modify, StateT.run_set,
      StateT.run_pure, pure_bind, bind_assoc]
    exact bind_map_inv (Prod.map (Prod.map id projCliDrv) id) inv _ _ _ fun ⟨r, kst'⟩ hrk =>
      hMirPure q' r kst' (pqxdhKeyIndImpl_preserves_spkLookup P q' kst hrk)
  let initM (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bnd : SignalPqxdh.PreKeyBundleInput)
      (q' : SignalPqxdh.KeyIndQuery S) : BHDrvM S l SignalPqxdh.KeyIndResponse := do
    let r ← bhRunInitiate S P sid u bnd false
    modify (fun ds => bhDrvMirror ds q' r)
    return r
  have hInitStep : ∀ sid u bnd q',
      Prod.map (Prod.map id projCliDrv) id <$> (((bhLiftCli (initM sid u bnd q')).run cds).run kst) =
        ((initM sid u bnd q').run (projCliDrv cds)).run kst ∧
      ∀ z ∈ support (((bhLiftCli (initM sid u bnd q')).run cds).run kst), CliRetainedStateInv W z.1.2 z.2 :=
    fun sid u bnd q' => by
      obtain ⟨hinit_eq, hinit_supp⟩ := bhRunInitiate_withInsts P sid u bnd cds.toModelDriverState (projInsts cds) kst
      unfold bhLiftCli initM
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_modify, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc, map_bind]
      refine ⟨?_, fun z hz => ?_⟩
      · change _ = ((bhRunInitiate S P sid u bnd false).run { cds.toModelDriverState with bhInsts := projInsts cds }
          |>.run kst) >>= _
        rw [← hinit_eq, bind_map_left]
        refine bind_congr_of_forall_mem_support _ fun z hz => ?_
        simp only [map_pure, Prod.map_apply, id_eq]
        rw [hMirrorProj z.1.2 q' z.1.1 (hinit_supp z hz).1]
        rfl
      · rw [mem_support_bind_iff] at hz
        obtain ⟨w, hw, hz⟩ := hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        obtain ⟨hbi, hspk⟩ := hinit_supp w hw
        exact cliRetainedStateInv_of_spkLookup hInv hbi rfl fun _ _ h => hspk.symm ▸ h
  cases q with
  | testSession _ | revealDhSecrets =>
    unfold bhDrvKeyInd bhLiftCli
    simp [projCliDrv, hInv]
  | initPrin u =>
    unfold bhDrvKeyInd bhLiftCli
    simp only [Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_modify,
      StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
    cases kst.principals.any (fun (idx, _) => idx == u.val) with
    | true =>
      simp only [↓reduceIte, StateT.run_pure, pure_bind]
      exact hMirPure (.initPrin u) .noneResp kst fun _ _ h => h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      exact bind_map_inv (Prod.map (Prod.map id projCliDrv) id) inv _ _ _ fun _ _ =>
        hMirPure (.initPrin u) _ _ fun _ _ h => h
  | initiateOPK u i bnd | initiateNoOPK u i bnd =>
    unfold bhDrvKeyInd bhLiftCli
    simp only [StateT.run_bind, StateT.run_get, pure_bind,
      show (projCliDrv cds).toModelDriverBase = cds.toModelDriverBase from rfl]
    split_ifs
    · simp [projCliDrv, hInv]
    · simpa [bhLiftCli, initM] using hInitStep _ u bnd _
  | acceptOPK k j o hdr | acceptNoOPK k j l hdr | corruptIK u =>
    unfold bhDrvKeyInd bhLiftCli
    simp only [StateT.run_bind, StateT.run_get, pure_bind,
      show (projCliDrv cds).toModelDriverBase = cds.toModelDriverState.toModelDriverBase from rfl,
      show (projCliDrv cds).instMeta = cds.toModelDriverState.instMeta from rfl]
    split_ifs
    · simp [projCliDrv, hInv]
    · simpa [bhLiftCli, liftKi] using hLiftKeyInd _
  | roQuery _ =>
    unfold bhDrvKeyInd bhLiftCli
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_liftM, StateT.run_set,
      StateT.run_pure, pure_bind, bind_assoc]
    refine bind_map_inv (Prod.map (Prod.map id projCliDrv) id) inv _ _ _ fun _ _ => ?_
    simp only [map_pure, Prod.map_apply, id_eq, support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ hz => hz ▸ cliRetainedStateInv_of_spkLookup hInv rfl rfl fun _ _ h => h⟩
  | genSPK _ _ | genOPK _ _ _ | revealSessionKey _ | revealSpkSk _ _ | registerKey _ =>
    exact hLiftKeyInd _

theorem cliDrvStart_step_proj {S : SignalPqxdh.Setup} {l : Nat}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (P : SignalPqxdh.Primitives) (mode : BHDrvMode S) (sid : SignalPqxdh.SessionId S)
    (cds : CliDriverState S l) (kst : SignalPqxdh.KeyIndState S) (hInv : CliRetainedStateInv W cds kst) :
    Prod.map (Prod.map id projCliDrv) id <$> (((Dir.cliDrvStart S l P run W mode sid).run cds).run kst) =
      ((cliDrvStart S l P run W mode sid).run (projCliDrv cds)).run kst ∧
    ∀ z ∈ support (((Dir.cliDrvStart S l P run W mode sid).run cds).run kst), CliRetainedStateInv W z.1.2 z.2 := by
  have hlen_proj : (projCliDrv cds).bhInsts.length = cds.bhInsts.length := by
    unfold projCliDrv projInsts
    dsimp only
    rw [List.length_zipWith, hInv.1, Nat.min_self]
  rw [Dir.cliDrvStart_eq]
  unfold cliDrvStart
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bhDrvGuard_projCliDrv hInv.1 sid]
  rcases bhDrvGuard cds.toModelDriverState sid with _ | ⟨hdr, bnd, u_resp, j_resp⟩
  · exact twoStateProj_pure hInv
  dsimp only
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_liftM, StateT.run_get, bind_assoc, pure_bind]
  refine bind_map_inv (Prod.map (Prod.map id projCliDrv) id) (fun z => CliRetainedStateInv W z.1.2 z.2) _ _ _
    fun ⟨r₁, kst₁⟩ h₁ => ?_
  have hspk₁ := pqxdhKeyIndImpl_preserves_spkLookup P (.testSession sid) kst h₁
  cases r₁ with
  | drKeyResp _ =>
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_liftM, bind_assoc, pure_bind]
    refine bind_map_inv (Prod.map (Prod.map id projCliDrv) id) (fun z => CliRetainedStateInv W z.1.2 z.2) _ _ _
      fun ⟨r₂, st⟩ h₂ => ?_
    have hspk₂ : ∀ idx₀ sigPair, spkLookup idx₀ kst.spkBundles = some sigPair →
        spkLookup idx₀ st.spkBundles = some sigPair := fun idx₀ sigPair h =>
      pqxdhKeyIndImpl_preserves_spkLookup P (.revealSpkSk u_resp j_resp) kst₁ h₂ idx₀ sigPair (hspk₁ idx₀ sigPair h)
    cases r₂ with
    | spkSkResp spkSk =>
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_liftM, bind_assoc, pure_bind,
        show (projCliDrv cds).initTapes = cds.initTapes from rfl]
      refine bind_map_inv (Prod.map (Prod.map id projCliDrv) id) (fun z => CliRetainedStateInv W z.1.2 z.2) _ _ _
        fun t_dr _ => ?_
      have hInv_st := cliRetainedStateInv_of_spkLookup hInv rfl rfl hspk₂
      have hNone := twoStateProj_pure (proj := projCliDrv) (a := (none : Option Nat)) hInv
      cases cds.initTapes.find? (fun x => x.1 == sid)
      · exact hNone
      rename_i initE
      rcases initE with ⟨_, u_init, _, t_init⟩
      dsimp only
      cases st.principals.find? (fun x => x.1 == u_init.val)
      · exact hNone
      rename_i initP
      rcases initP with ⟨_, initPrinEntry⟩
      dsimp only
      cases st.principals.find? (fun x => x.1 == u_resp.val)
      · exact hNone
      rename_i respP
      rcases respP with ⟨_, respPrinEntry⟩
      dsimp only
      cases hf_spk : st.spkBundles.find? (fun x => x.1 == (u_resp.val, j_resp.val))
      · exact hNone
      rename_i spkP
      rcases spkP with ⟨k0, respSpkEntry⟩
      dsimp only
      cases hdr.opkId?
      on_goal 2 =>
        rename_i opkId
        dsimp only
        cases st.opkEntries.find? (fun x => x.1 == (u_resp.val, j_resp.val, opkId.toNat))
        · exact hNone
        rename_i opkP
        dsimp only
        cases opkP.2.consumed
        swap
        · exact hNone
      all_goals
        try dsimp only
        cases mkMeEStrict u_init.val initPrinEntry.secIKA0
        · exact hNone
        rename_i meA
        dsimp only
        cases mkMeEStrict u_resp.val respPrinEntry.secIKA0
        · exact hNone
        rename_i meB
        dsimp only
        cases mkKeysEStrict j_resp.val respSpkEntry _
        · exact hNone
        rename_i keysB
        dsimp only
        cases mkBundleEStrict u_resp.val bnd
        · exact hNone
        rename_i bundleE
        dsimp only
        let stB0Bin : BinState :=
          { party := .B
            bytes := []
            epochs :=
              { epoch := 0
                chains := [] } }
        let mkBi0 (stA0Bin : BinState) : ModelDriverInstance S l :=
          { sid := sid
            hdr := hdr
            idBBytes := bnd.ikB
            respSlot := (u_resp, j_resp)
            meA := meA
            meB := meB
            keysB := keysB
            stA0 := stA0Bin
            stB0 := stB0Bin
            gs := none }
        obtain ⟨hinit_eq, hinit_inv⟩ :=
          cliPqInit_dir_eq_proj hCli (mkBi0 stB0Bin) (cliPqSigsOf st (mkBi0 stB0Bin)) bundleE
            (appendInitiateTape t_init t_dr)
        dsimp only [cliPqDirA, mkBi0] at hinit_eq
        rw [← hinit_eq]
        cases hinit : Dir.cliPqInit run W _ bundleE (appendInitiateTape t_init t_dr) with
        | none =>
          dsimp only
          exact twoStateProj_pure hInv
        | some stA0 =>
          simp only [Option.map_some]
          let bi0 := mkBi0 stA0.bin
          let gsDir := (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map
            (fun b => SM.initState (Dir.cliPqScheme run l bi0 stA0
              (cliPartyStateB0 W bi0 (cliPqSigsOf st bi0))).sendPart () b)
          have hgsProj : gsDir.map (mapSt CliPartyState.bin) =
              (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map (fun b =>
                SM.initState (cliPqScheme run W l bi0 (cliPqSigsOf st bi0) stA0.bin stB0Bin).sendPart () b) := by
            dsimp only [gsDir]
            cases mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk with
            | none => rfl
            | some b =>
              refine congrArg some ?_
              unfold mapSt SM.initState
              congr 1
              funext P
              cases P
              all_goals rfl
          try simp only [Bool.not_false, ↓reduceIte]
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
            map_pure, Prod.map_apply, id_eq, hlen_proj]
          refine ⟨?_, fun z hz => ?_⟩
          · congr 3
            unfold projCliDrv projInsts
            dsimp only
            dsimp only [gsDir, bi0, mkBi0, stB0Bin] at hgsProj
            rw [List.zipWith_append hInv_st.1.symm]
            simp only [List.zipWith_cons_cons, List.zipWith_nil_left, hgsProj]
          · simp only [support_pure, Set.mem_singleton_iff] at hz
            subst hz
            refine ⟨?_, fun i bi' hi => ?_⟩
            · simp [hInv_st.1]
            · by_cases hlt : i < cds.bhInsts.length
              · have hlt_gs : i < cds.instGs.length := hInv_st.1 ▸ hlt
                rw [List.getElem?_append_left hlt] at hi
                obtain ⟨⟨gsOpt, hgsOpt, hbigs⟩, hsig, hdir⟩ := hInv_st.2 i bi' hi
                have hgsOpt' : (cds.instGs ++ [gsDir])[i]? = some gsOpt := by
                  rwa [List.getElem?_append_left hlt_gs]
                refine ⟨⟨gsOpt, hgsOpt', hbigs⟩, hsig, fun gs hgs P => ?_⟩
                rw [List.getElem?_append_left hlt_gs] at hgs
                exact hdir gs hgs P
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
                rcases hsub : i - cds.bhInsts.length with _ | _
                all_goals rw [hsub] at hi
                · obtain rfl : i = cds.bhInsts.length := by omega
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
                  subst hi
                  have higs_end : (cds.instGs ++ [gsDir])[cds.bhInsts.length]? = some gsDir := by
                    rw [← hInv_st.1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                    rfl
                  refine ⟨⟨gsDir, higs_end, rfl⟩, ⟨(respSpkEntry.spkSig, respSpkEntry.pqspkSig), ?_⟩,
                    fun gs hgs P => ?_⟩
                  · unfold spkLookup
                    rw [hf_spk]
                    rfl
                  · rw [higs_end] at hgs
                    cases hm : mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk with
                    | none => simp [gsDir, hm] at hgs
                    | some b_m =>
                      simp only [gsDir, hm, Option.map_some, Option.some.injEq] at hgs
                      subst hgs
                      cases P with
                      | A => exact hinit_inv stA0 hinit
                      | B => exact Or.inl rfl
                · simp at hi
    | _ => exact twoStateProj_pure hInv
  | _ => exact twoStateProj_pure hInv

theorem cliRunStdSM_step_proj {S : SignalPqxdh.Setup} {l : Nat} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hl : l < 10 ^ 6) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (cds : CliDriverState S l)
    (kst : SignalPqxdh.KeyIndState S) (hInv : CliRetainedStateInv W cds kst)
    (i : Nat) (bi : ModelDriverInstance S l) (im : ModelDriverInstanceMeta S)
    (gs : SM.GameState CliPartyState (Plain l) Bytes)
    (hbi : cds.bhInsts[i]? = some bi) (higs : cds.instGs[i]? = some (some gs))
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    let biProj : ModelDriverInstance S l := { bi with gs := some (mapSt CliPartyState.bin gs) }
    Prod.map (Prod.map id projCliDrv) id <$>
      (((Dir.cliRunStdSM S l run qep decT encT cds i bi im gs q).run cds).run kst) =
      ((cliRunStdSM S l run W qep decT encT (projCliDrv cds) i biProj im (mapSt CliPartyState.bin gs) q).run
        (projCliDrv cds)).run kst ∧
    ∀ z ∈ support (((Dir.cliRunStdSM S l run qep decT encT cds i bi im gs q).run cds).run kst),
      CliRetainedStateInv W z.1.2 z.2 := by
  intro biProj
  obtain ⟨_, hsig, hdir_all⟩ := hInv.2 i bi hbi
  have hGs := hdir_all gs higs
  have hstep : ∀ (q₀ : (cliGameSmSpec l (BitVec 512)).Domain) gsIn gsProjIn
      (fDir : (cliGameSmSpec l (BitVec 512)).Range q₀ × SM.GameState CliPartyState (Plain l) Bytes →
        SM.GameState CliPartyState (Plain l) Bytes)
      (fProj : (cliGameSmSpec l (BitVec 512)).Range q₀ × SM.GameState BinState (Plain l) Bytes →
        SM.GameState BinState (Plain l) Bytes),
      gsProjIn = mapSt CliPartyState.bin gsIn → gsIn.st = gs.st →
      (∀ r gsOut, mapSt CliPartyState.bin (fDir (r, gsOut)) = fProj (r, mapSt CliPartyState.bin gsOut) ∧
        (fDir (r, gsOut)).st = gsOut.st) →
      let mDir := (cliOracleImplR CliPartyState.bin (Dir.cliPqScheme run l bi (gs.st .A) (gs.st .B)) (2 + 1) qep
        (cliConfigSpkS decT encT) q₀).run gsIn >>= fun a =>
        pure ((a.1, { cds with
          bhInsts := cds.bhInsts.set i { bi with gs := some (cliMapGameState CliPartyState.bin (fDir a)) }
          instMeta := cds.instMeta.set i (bhMetaAfterSM cds.toModelDriverState bi im q₀ a.1)
          instGs := cds.instGs.set i (some (fDir a)) }), kst)
      Prod.map (Prod.map id projCliDrv) id <$> mDir =
       ((SM.oracleImplR (cliPqScheme run W l biProj (cliPqSigsOf kst bi) biProj.stA0 biProj.stB0) (2 + 1) qep
          (bhConfigSpkS decT encT) q₀).run gsProjIn >>= fun a =>
        pure ((a.1, { projCliDrv cds with
          bhInsts := (projCliDrv cds).bhInsts.set i { biProj with gs := some (fProj a) }
          instMeta := (projCliDrv cds).instMeta.set i (bhMetaAfterSM (projCliDrv cds) biProj im q₀ a.1) }), kst)) ∧
      ∀ z ∈ support mDir, CliRetainedStateInv W z.1.2 z.2 := by
    intro q₀ gsIn gsProjIn fDir fProj hgsIn_map hgsIn_st hpost
    subst hgsIn_map
    simp only [map_bind, map_pure, Prod.map_apply, id_eq]
    obtain ⟨horacle_eq, horacle_inv⟩ :=
      cliOracleImplR_step hCli hl qep decT encT bi (some (mapSt CliPartyState.bin gs)) (cliPqSigsOf kst bi)
        (gs.st .A) (gs.st .B) bi.stA0 bi.stB0 gsIn (fun P => hgsIn_st ▸ hGs P) q₀
    rw [show cliPqScheme run W l biProj (cliPqSigsOf kst bi) biProj.stA0 biProj.stB0 =
      cliPqScheme run W l biProj (cliPqSigsOf kst bi) bi.stA0 bi.stB0 from rfl, ← horacle_eq, bind_map_left]
    refine ⟨bind_congr_of_forall_mem_support _ fun ⟨r, gsOut⟩ _ => ?_, fun z hz => ?_⟩
    · dsimp only [Prod.map, id]
      rw [show bhMetaAfterSM (projCliDrv cds) biProj im q₀ r =
        bhMetaAfterSM cds.toModelDriverState bi im q₀ r from rfl]
      congr 3
      unfold projCliDrv projInsts cliMapGameState
      dsimp only [Option.map]
      rw [zipWith_set_ret]
      dsimp only [Option.map]
      rw [(hpost r gsOut).1]
    · rw [mem_support_bind_iff] at hz
      obtain ⟨⟨r, gsOut⟩, hro, hz⟩ := hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      have hlt_bi : i < cds.bhInsts.length := (List.getElem?_eq_some_iff.mp hbi).1
      have hlen_set : (cds.instGs.set i (some (fDir (r, gsOut)))).length =
          (cds.bhInsts.set i { bi with gs := some (cliMapGameState CliPartyState.bin (fDir (r, gsOut))) }).length := by
        simp [hInv.1]
      refine ⟨hlen_set, fun j bj hj => ?_⟩
      by_cases hji : i = j
      · subst hji
        rw [List.getElem?_set_self hlt_bi] at hj
        obtain rfl := Option.some.inj hj
        rw [List.getElem?_set_self (hInv.1 ▸ hlt_bi)]
        refine ⟨⟨_, rfl, rfl⟩, hsig, fun gs'' hgs'' P => ?_⟩
        obtain rfl := Option.some.inj (Option.some.inj hgs'')
        dsimp only
        rw [show cliPqSigsOf kst { bi with gs := some (cliMapGameState CliPartyState.bin (fDir (r, gsOut))) } =
            cliPqSigsOf kst bi from rfl, (hpost r gsOut).2]
        cases P
        · exact horacle_inv (r, gsOut) hro .A
        · exact horacle_inv (r, gsOut) hro .B
      · rw [List.getElem?_set_ne hji] at hj ⊢
        exact hInv.2 j bj hj
  rw [Dir.cliRunStdSM_eq]
  unfold cliRunStdSM
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_liftM, StateT.run_set, StateT.run_pure,
    pure_bind, bind_assoc, show cliPqSigsOf kst biProj = cliPqSigsOf kst bi from rfl]
  match q with
  | .inl (.inl (.inr (.B, c))) =>
    have hAl : bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c (mapSt CliPartyState.bin gs) =
        mapSt CliPartyState.bin (bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c gs) ∧
        (bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c gs).st = gs.st := by
      unfold bhAlignTransForBob
      split_ifs
      · exact ⟨rfl, rfl⟩
      · cases bhPartneredInnerBytes true bi.meA.regId bi.hdr c
        all_goals exact ⟨rfl, rfl⟩
    refine hstep _ _ _ _ _ hAl.1 hAl.2 fun r gsOut => ?_
    rcases r with _ | (_ | _)
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · dsimp only
      rw [hAl.1, mapSt_inTransit]
      cases (bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c gs).inTransit .A c
      all_goals exact ⟨rfl, rfl⟩
  | .inl (.inl (.inl (.inl _))) | .inl (.inl (.inl (.inr _)))
  | .inl (.inl (.inr (.A, _))) | .inl (.inr _) | .inr _ =>
    exact hstep _ gs (mapSt CliPartyState.bin gs) Prod.snd Prod.snd rfl rfl (fun _ _ => ⟨rfl, rfl⟩)

theorem cliStepLocalSM_step_proj {S : SignalPqxdh.Setup} {l : Nat} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hl : l < 10 ^ 6) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (cds : CliDriverState S l)
    (kst : SignalPqxdh.KeyIndState S) (hInv : CliRetainedStateInv W cds kst)
    (i : Nat) (bi : ModelDriverInstance S l) (im : ModelDriverInstanceMeta S)
    (gs : SM.GameState CliPartyState (Plain l) Bytes)
    (hbi : cds.bhInsts[i]? = some bi) (higs : cds.instGs[i]? = some (some gs))
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    let biProj : ModelDriverInstance S l := { bi with gs := some (mapSt CliPartyState.bin gs) }
    Prod.map (Prod.map id projCliDrv) id <$>
      (((Dir.cliStepLocalSM S l run qep decT encT cds i bi im gs q).run cds).run kst) =
      ((cliStepLocalSM S l run W qep decT encT (projCliDrv cds) i biProj im (mapSt CliPartyState.bin gs) q).run
        (projCliDrv cds)).run kst ∧
    ∀ z ∈ support (((Dir.cliStepLocalSM S l run qep decT encT cds i bi im gs q).run cds).run kst),
      CliRetainedStateInv W z.1.2 z.2 := by
  have hRun := cliRunStdSM_step_proj hCli hl qep decT encT cds kst hInv i bi im gs hbi higs
  match q with
  | .inl (.inl (.inr (p, c))) =>
    cases p
    all_goals
      dsimp only [Dir.cliStepLocalSM, Dir.cliStepLocalSMM, cliStepLocalSM]
      split_ifs
    · exact twoStateProj_pure hInv
    · exact hRun _
    · exact twoStateProj_pure hInv
    · exact hRun _
  | .inl (.inr (.A, c)) =>
    dsimp only [Dir.cliStepLocalSM, Dir.cliStepLocalSMM, cliStepLocalSM]
    split_ifs
    · exact twoStateProj_pure hInv
    · exact hRun _
  | .inl (.inr (.B, c)) =>
    dsimp only [Dir.cliStepLocalSM, Dir.cliStepLocalSMM, cliStepLocalSM]
    rw [show bhPartneredInTransitA true bi.meA.regId bi.hdr c (mapSt CliPartyState.bin gs) =
      bhPartneredInTransitA true bi.meA.regId bi.hdr c gs from rfl]
    cases hmal : bhMalformedPreKeyForBob im.bobAccepted bi.hdr c with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hstep_eq, hstep_inv⟩ := hRun (.inl (.inr (.B, c)))
      refine ⟨?_, fun z hz => ?_⟩
      · rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, StateT.run_bind]
        simp only [StateT.run_pure, bind_pure_comp, Functor.map_map]
        rw [← hstep_eq, Functor.map_map]
        rfl
      · rw [StateT.run_bind, StateT.run_bind] at hz
        simp only [StateT.run_pure, bind_pure_comp, support_map, Set.mem_image] at hz
        rcases hz with ⟨w, hw, rfl⟩
        exact hstep_inv w hw
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact twoStateProj_pure hInv
      · exact twoStateProj_pure hInv
      · exact hRun _
  | .inl (.inl (.inl (.inl _))) | .inl (.inl (.inl (.inr _))) | .inr _ => exact hRun _

theorem cliDrvSM_step_proj {S : SignalPqxdh.Setup} {l : Nat} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hl : l < 10 ^ 6) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (cds : CliDriverState S l)
    (kst : SignalPqxdh.KeyIndState S) (hInv : CliRetainedStateInv W cds kst)
    (tq : (cliGameDrSpec l (BitVec 512)).Domain) :
    Prod.map (Prod.map id projCliDrv) id <$>
      (((Dir.cliDrvSM S l run qep decT encT bhNoExtWithSpqr tq).run cds).run kst) =
      ((cliDrvSM S l run W qep decT encT bhNoExtWithSpqr tq).run (projCliDrv cds)).run kst ∧
    ∀ z ∈ support (((Dir.cliDrvSM S l run qep decT encT bhNoExtWithSpqr tq).run cds).run kst),
      CliRetainedStateInv W z.1.2 z.2 := by
  rcases tq with ⟨i, q⟩
  unfold Dir.cliDrvSM Dir.cliDrvSMM cliDrvSM
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bhDrvInstClean_projCliDrv hInv.1 i,
    show (projCliDrv cds).instMeta = cds.instMeta from rfl]
  split_ifs
  · exact twoStateProj_pure hInv
  · have hproj_get := zipWith_getElem?_ret
      (fun bi gsOpt => { bi with gs := gsOpt.map (mapSt CliPartyState.bin) }) cds.bhInsts cds.instGs i
    change (projCliDrv cds).bhInsts[i]? = _ at hproj_get
    rw [hproj_get]
    cases hbi : cds.bhInsts[i]? with
    | none => exact twoStateProj_pure hInv
    | some bi =>
      obtain ⟨⟨gsOpt, higs, _⟩, _⟩ := hInv.2 i bi hbi
      rw [higs]
      cases cds.instMeta[i]? with
      | none => exact twoStateProj_pure hInv
      | some im =>
        dsimp only
        rw [show bhInstIkACorrupted (projCliDrv cds) { bi with gs := gsOpt.map (mapSt CliPartyState.bin) } =
          bhInstIkACorrupted cds.toModelDriverState bi from rfl]
        split_ifs
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure, Prod.map_apply,
            id_eq, support_pure, Set.mem_singleton_iff]
          exact ⟨rfl, fun _ hz => hz ▸ cliRetainedStateInv_of_spkLookup hInv rfl rfl fun _ _ h => h⟩
        · cases gsOpt with
          | none =>
            dsimp only [Option.map]
            unfold bhNoExtWithSpqr
            simp only [StateT.run_bind, StateT.run_pure, StateT.run_set, pure_bind, map_pure, Prod.map_apply,
              id_eq, support_pure, Set.mem_singleton_iff,
              show bhMetaAfterSM (projCliDrv cds) { bi with gs := none } im q (bhSmDefaultWithSpqr q) =
                bhMetaAfterSM cds.toModelDriverState bi im q (bhSmDefaultWithSpqr q) from rfl]
            exact ⟨rfl, fun _ hz => hz ▸ cliRetainedStateInv_of_spkLookup hInv rfl rfl fun _ _ h => h⟩
          | some gs =>
            dsimp only [Option.map]
            exact cliStepLocalSM_step_proj hCli hl qep decT encT cds kst hInv i bi im gs hbi higs q

theorem cliDrvImpl_step_proj {S : SignalPqxdh.Setup} {l : Nat} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hl : l < 10 ^ 6) (P : SignalPqxdh.Primitives) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (cds : CliDriverState S l) (kst : SignalPqxdh.KeyIndState S) (hInv : CliRetainedStateInv W cds kst)
    (t : (cliGameSpec S l (BitVec 512)).Domain) :
    Prod.map (Prod.map id projCliDrv) id <$>
      (((Dir.cliDrvImpl S l P run W qep decT encT bhNoExtWithSpqr mode t).run cds).run kst) =
      ((cliDrvImpl S l P run W qep decT encT bhNoExtWithSpqr mode t).run (projCliDrv cds)).run kst ∧
    ∀ z ∈ support (((Dir.cliDrvImpl S l P run W qep decT encT bhNoExtWithSpqr mode t).run cds).run kst),
      CliRetainedStateInv W z.1.2 z.2 := by
  rcases t with ((t_unif | t_ki) | t_ctl) | t_sm
  · dsimp only [Dir.cliDrvImpl, cliDrvImpl, QueryImpl.add_apply]
    simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, bind_assoc, pure_bind]
    exact bind_map_inv (Prod.map (Prod.map id projCliDrv) id) (fun z => CliRetainedStateInv W z.1.2 z.2)
      _ _ _ fun _ _ => twoStateProj_pure hInv
  · exact bhDrvKeyInd_step_proj P t_ki cds kst hInv
  · rcases t_ctl with ⟨sid⟩
    exact cliDrvStart_step_proj hCli P mode sid cds kst hInv
  · exact cliDrvSM_step_proj hCli hl qep decT encT cds kst hInv t_sm

/-! ## Experiment and advantage equivalence -/

theorem simulateQ_twoState_proj {ι : Type} {ospec : OracleSpec.{0, 0} ι} {α σ₁ σ₂ τ : Type}
    (impl₁ : QueryImpl ospec (StateT σ₁ (StateT τ ProbComp)))
    (impl₂ : QueryImpl ospec (StateT σ₂ (StateT τ ProbComp)))
    (inv : σ₁ → τ → Prop) (proj : σ₁ → σ₂)
    (hstep : ∀ t s kst, inv s kst →
      Prod.map (Prod.map id proj) id <$> (((impl₁ t).run s).run kst) = ((impl₂ t).run (proj s)).run kst ∧
      ∀ z ∈ support (((impl₁ t).run s).run kst), inv z.1.2 z.2)
    (oa : OracleComp ospec α) :
    ∀ (s : σ₁) (kst : τ), inv s kst →
      Prod.map (Prod.map id proj) id <$> (((simulateQ impl₁ oa).run s).run kst) =
        ((simulateQ impl₂ oa).run (proj s)).run kst ∧
      ∀ z ∈ support (((simulateQ impl₁ oa).run s).run kst), inv z.1.2 z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro s kst hs
    exact twoStateProj_pure hs
  | query_bind t k ih =>
    intro s kst hs
    obtain ⟨hproj_t, hinv_t⟩ := hstep t s kst hs
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [← hproj_t, bind_map_left]
      exact bind_congr_of_forall_mem_support _ fun z hz => by simpa using (ih z.1.1 z.1.2 z.2 (hinv_t z hz)).1
    · rw [mem_support_bind_iff] at hw
      obtain ⟨z, hz, hw⟩ := hw
      exact (ih z.1.1 z.1.2 z.2 (hinv_t z hz)).2 w hw

/-- Exact equivalence of `cliPqExp` and `cliPqExpProj` under `CliSpecPqxdh run X W` and `l < 10 ^ 6`
(`DEV-CLI18`). -/
theorem cliPqExp_eq_proj (S : SignalPqxdh.Setup) (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (l qep : Nat) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) (hCli : CliSpecPqxdh run X W) (hl : l < 10 ^ 6) :
    cliPqExp S run X W l qep decT encT A = cliPqExpProj S run X W l qep decT encT A := by
  unfold cliPqExp cliPqExpProj composedExp cliIface cliIfaceProj
  dsimp only
  refine bind_congr_of_forall_mem_support ($ᵗ Bool) fun b _ => ?_
  let mode : BHDrvMode S := fun _ _ _ _ _ => some b
  let kst₀ := SignalPqxdh.KeyIndState.empty S true
  let impl₁ := Dir.cliDrvImpl S l (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode
  let impl₂ := cliDrvImpl S l (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode
  obtain ⟨hsim_eq, hsim_inv⟩ := simulateQ_twoState_proj impl₁ impl₂
    (CliRetainedStateInv W) projCliDrv
    (fun t cds kst hInv => cliDrvImpl_step_proj hCli hl (modelPrims X W) qep decT encT mode cds kst hInv t)
    A.run {} kst₀ (cliRetainedStateInv_init W kst₀)
  change ((((simulateQ impl₁ A.run).run {}).run kst₀) >>= _) =
    ((((simulateQ impl₂ A.run).run (projCliDrv {})).run kst₀) >>= _)
  rw [← hsim_eq, bind_map_left]
  exact bind_congr_of_forall_mem_support _ fun z hz => by
    dsimp only [Prod.map, id]
    rw [driverSomeInstanceWon_projCliDrv (hsim_inv z hz) b]

/-- Exact advantage equality `CliPqxdhAdvantage = CliPqxdhAdvantageProj` under `CliSpecPqxdh run X W`
and `l < 10 ^ 6` (`DEV-CLI18`). -/
theorem cliPqxdhAdvantage_eq_proj (S : SignalPqxdh.Setup) (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (l qep : Nat) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) (hCli : CliSpecPqxdh run X W) (hl : l < 10 ^ 6) :
    CliPqxdhAdvantage S run X W l qep decT encT A = CliPqxdhAdvantageProj S run X W l qep decT encT A := by
  unfold CliPqxdhAdvantage CliPqxdhAdvantageProj
  rw [cliPqExp_eq_proj S run X W l qep decT encT A hCli hl]

end CryptoVerification.E2E
