/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import Computational.Specifications.LibsignalCli.KeygenBudgets
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
-- proof-setup: allow-public-import (BhG, kemFailCoreTracker in CliHaltedPointwiseCoupledKeygen)
public import Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh
-- proof-setup: allow-public-import (bhE2EExpWithKiSessionTracked in CliHaltedPointwiseCoupledKeygen)
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
-- proof-setup: allow-public-import (cliDslBA_hop1Keygen in exported theorem statement)
public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA
-- proof-setup: allow-public-import (re-export CliSpecDirReadEquivTotal from DirBridgeBase)
public import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA3
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopB
import Computational.Proofs.LibsignalCli.CliKemFailCoupling
import Computational.Proofs.LibsignalCli.MainHaltedOnline
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import VCVio.EvalDist.EvalDistEq
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure

/-!
# Directory-Opaque `keygen` CLI Game to `BhG` Pointwise Coupling

Bridges the total patched directory-opaque game `cliPqxdhExpFlaggedWithKeygen` (running `keygen`,
verbatim `public/ → bundle/` copy, and `FsReadEquiv` `init`/`send`/`recv`) to
`bhE2EExpWithKiSessionTracked (kemFailCoreTracker ...) true ... (cliDslBA_hop1Keygen ...)` by
composing:
1. `TapeCoupling`: `452 + 352 * n` Fubini pushforward and RFC 7748 clamping invariance;
2. `KeygenPatchRun`: total `CliSpecPqxdh`, `CliSpecPqxdhKeygen`, and `CliSpecDirReadEquivTotal`;
3. `Hop1FixA`: 1-based ↔ 0-based `UInt32` bijection and uniform `randRegId` / field-5
   `PreKeySignalMessage` rewrite;
4. `CliPqRetainedDirEq` / `CliKemFailCoupling` session simulation, combining `DirBridgeHopA3`
   and `DirBridgeHopB`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.DirBridge

open scoped ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (
  CryptoWellFormedPrimitivesδ KemDeltaCorrect QueryBudget Setup pqxdhKeyIndImpl1KeyReal
)
open _root_.SignalPqxdh.Security (kemDecapsFailureTerm)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.SM (ConfigR GameState deliverR injectR)
open _root_.CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes)
open CryptoVerification.E2E (
  BHE2EDrvState BinState Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded L_bh
  MathPqxdhOracles PEParams PEParamsWithKeygen SampledSessionKey SetupMatchesKeygen
  bhDecodePreKeyMsgE cliGameAdversaryReassoc cliKeygenCoinsTape? cliPqxdhExpFlaggedWithKeygen
  cliRunBadKemExp copyPublicBundle deliverRM injectRM keygenDirLookup liftStateT
  modelPrimsWithKeygen two_mul_cliBadKemProb_modelPrims_le_kemCorrTerm
)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.E2E.RAM (BhG)
open CryptoVerification.SignalSession (
  CliRun CliSpecPqxdh CliSpecPqxdhKeygen encodeKeygenOut encodeKeygenOutFor encodePublicDir
  keygenTapeLen pqKeygenModel publicIdentityKeyFile publicLastResortKyberPreKeyFile
  publicOneTimePreKeyFile publicRegistrationIdFile publicSignedPreKeyFile realPEParams
  realPEParamsWithKeygen
)
open Computational.Proofs.LibsignalCli.CliKemFailCoupling (
  cliPqExpProjCoinLogged_good_val_le_e2eCoinLogged
)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (
  cliE2EExpWithKiCoinLogged cliPqExpProjCoinLogged kemFailBad_sendTapesOfInputs sendTapesOfInputs
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519DecT_x25519EncT x25519Dh_commutes x25519Dh_zero x25519EncT_ne_dummyKey
  x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (
  kemFailCoreTracker validSessionHaltTracker_kemFailCoreTracker
)
open Computational.Proofs.LibsignalCli.MainHaltedOnline (
  cliE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr
)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhE2EExpWithKiSessionTracked)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses (
  encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (cliDslBA_hop1Keygen)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (
  wkgAdv wkgAdv_perInstanceBounded
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)

/-! ## 1. Total `FsReadEquiv` specification and halted pointwise coupling seam -/

/-- Total `FsReadEquiv` preservation satisfied by `patchRunWithKeygen`, scoped to the exact
5-clause domain of `CliSpecPqxdh` (definitionally matching `KeygenPatchRun.CliPqxdhSpecInputs`). -/
abbrev CliSpecDirReadEquivTotal (run₀ : CliRun) (W : PEParams) : Prop :=
  DirBridgeBase.CliSpecDirReadEquivTotal run₀ W

/-- Pointwise `KemFailBad`-halted coupling between `cliPqxdhExpFlaggedWithKeygen` under any total
patched runner `run₀` and `bhE2EExpWithKiSessionTracked` over target `BhG S ℓ` adversary `B_A`. -/
@[expose] def CliHaltedPointwiseCoupledKeygen (S : Setup) (ℓ : ℕ)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (qep : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) : Prop :=
  let X := W.toUnreachedPrims M
  let P := modelPrimsWithKeygen M W
  ∀ (run₀ : CliRun),
    CliSpecPqxdh run₀ X W.base →
    CliSpecPqxdhKeygen run₀ W.base →
    CliSpecDirReadEquivTotal run₀ W.base →
    ∀ (δ_kem : ℝ≥0∞), KemDeltaCorrect P δ_kem →
      ∃ δ_extra : ℝ≥0∞,
        2 * δ_extra ≤ kemDecapsFailureTerm S δ_kem ∧
        ∀ v : Bool,
          Pr{let z ← cliPqxdhExpFlaggedWithKeygen S run₀ M W ℓ qep x25519DecT x25519EncT A}[
            z.1 = v ∧
              ¬ (W.base.Q.K.KemFailBad (z.2.filterMap cliKeygenCoinsTape?) = true)] ≤
            𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker W.base.C.F W.base.Q.K)
              true S P (pqxdhKeyIndImpl1KeyReal S P) W.base.C W.base.Q.K qep
              x25519DecT x25519EncT B_A] {v} + δ_extra

/-! ## 2. Directory-equivalence and coupling theorems -/

private theorem keygenDirLookup_isSome_of_mem {dir : List (String × List (BitVec 8))}
    {p : String} {bs : List (BitVec 8)} (h : (p, bs) ∈ dir) :
    (keygenDirLookup dir p).isSome = true := by
  unfold keygenDirLookup
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨(p, bs), List.mem_reverse.mpr h, beq_self_eq_true p⟩

/-- Verbatim `copyPublicBundle` on a `pqKeygenModel` output succeeds for `opkId? = none` and for
every `1 ≤ id ≤ n`. -/
theorem copyPublicBundle_pqKeygenModel_isSome (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) (opkId? : Option UInt32)
    (hopk : ∀ id, opkId? = some id → 1 ≤ id.toNat ∧ id.toNat ≤ n) :
    let (st, pub) := pqKeygenModel realPEParams realXeddsaSignVec P n t
    (copyPublicBundle (encodeKeygenOut realPEParams st pub t.toList) opkId?).isSome = true := by
  let _ := hn
  dsimp only
  set dir := encodeKeygenOut realPEParams (pqKeygenModel realPEParams realXeddsaSignVec P n t).1
    (pqKeygenModel realPEParams realXeddsaSignVec P n t).2 t.toList
  have hPubSub : ∀ e, e ∈ encodePublicDir (pqKeygenModel realPEParams realXeddsaSignVec P n t).2 →
      e ∈ dir := by
    intro e he
    simp only [dir, encodeKeygenOut, encodeKeygenOutFor, List.mem_append]
    exact Or.inr he
  have hIk : (keygenDirLookup dir publicIdentityKeyFile).isSome = true :=
    keygenDirLookup_isSome_of_mem (bs := (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.identityKey)
      (hPubSub _ (by simp [encodePublicDir]))
  have hReg : (keygenDirLookup dir publicRegistrationIdFile).isSome = true :=
    keygenDirLookup_isSome_of_mem
      (bs := CryptoVerification.SignalSession.le32 (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.regId)
      (hPubSub _ (by simp [encodePublicDir]))
  have hSpk : (keygenDirLookup dir (publicSignedPreKeyFile 1#32)).isSome = true := by
    have h1 : (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.signedPreKey.1 = 1#32 := rfl
    refine keygenDirLookup_isSome_of_mem
      (bs := CryptoVerification.SignalSession.le32 1#32 ++
        (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.signedPreKey.2.1 ++
        (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.signedPreKey.2.2)
      (hPubSub _ ?_)
    simp [encodePublicDir, h1]
  have hKpk : (keygenDirLookup dir (publicLastResortKyberPreKeyFile 1#32)).isSome = true := by
    have h1 : (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.lastResort.1 = 1#32 := rfl
    refine keygenDirLookup_isSome_of_mem
      (bs := CryptoVerification.SignalSession.le32 1#32 ++
        (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.lastResort.2.1 ++
        (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.lastResort.2.2)
      (hPubSub _ ?_)
    simp [encodePublicDir, h1]
  obtain ⟨ik, hik⟩ := Option.isSome_iff_exists.mp hIk
  obtain ⟨reg, hreg⟩ := Option.isSome_iff_exists.mp hReg
  obtain ⟨spk, hspk⟩ := Option.isSome_iff_exists.mp hSpk
  obtain ⟨kpk, hkpk⟩ := Option.isSome_iff_exists.mp hKpk
  unfold copyPublicBundle
  rw [hik, hreg, hspk, hkpk]
  cases opkId? with
  | none => rfl
  | some id =>
      obtain ⟨h1, hle⟩ := hopk id rfl
      have hmemOpk : ∃ bs, (publicOneTimePreKeyFile id.toBitVec, bs) ∈
          encodePublicDir (pqKeygenModel realPEParams realXeddsaSignVec P n t).2 := by
        have hkMem : id.toNat - 1 ∈ List.range n := List.mem_range.mpr (by omega)
        have hbv : BitVec.ofNat 32 (id.toNat - 1 + 1) = id.toBitVec := by
          rw [Nat.sub_add_cancel h1]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
          exact Nat.mod_eq_of_lt (by omega)
        have h1mem : ∃ pk, (id.toBitVec, pk) ∈
            (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.oneTime := by
          unfold pqKeygenModel
          dsimp only
          rw [List.map_map]
          have hmem := List.mem_map_of_mem
            (f := (fun (x : BitVec 32 × List.Vector (BitVec 8) 32 × List (BitVec 8) ×
                BitVec 32 × CryptoVerification.SignalSession.PqKyberKey) => (x.1, x.2.2.1)) ∘
              (fun k =>
                let sliceVec (off len : Nat) : List.Vector (BitVec 8) len :=
                  CryptoGames.MLKEM.toByteVec len ((t.toList.drop off).take len)
                let idPriv := CryptoGames.Ratchet.clampScalar (sliceVec 0 32)
                let off := 452 + 352 * k
                let opkId := BitVec.ofNat 32 (k + 1)
                let opkPriv := CryptoGames.Ratchet.clampScalar (sliceVec off 32)
                let opkPub := CryptoVerification.E2E.djbKey
                  (CryptoVerification.E2E.keyPairOf realPEParams.C opkPriv).publicKey.bytes
                let kotId := BitVec.ofNat 32 (k + 2)
                let (kotPkRaw, kotSkRaw) :=
                  CryptoGames.MLKEM.kyber1024KeyPair
                    (CryptoVerification.SignalSession.stride4Bytes64 t.toList (off + 32)).toList
                let kotPub := CryptoGames.MLKEM.toByteVec 1568 kotPkRaw
                let kotSec := CryptoGames.MLKEM.toByteVec 3168 kotSkRaw
                let kotSig := realXeddsaSignVec idPriv (CryptoVerification.E2E.kyberKey kotPub)
                  (sliceVec (off + 288) 64)
                (opkId, opkPriv, opkPub, kotId,
                  (⟨kotPub, kotSec, kotSig, 0#64⟩ : CryptoVerification.SignalSession.PqKyberKey))))
            hkMem
          dsimp only [Function.comp_apply] at hmem
          rw [hbv] at hmem
          exact ⟨_, hmem⟩
        rcases h1mem with ⟨pk, hpk⟩
        refine ⟨CryptoVerification.SignalSession.le32 id.toBitVec ++ pk, ?_⟩
        unfold encodePublicDir
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨(id.toBitVec, pk), hpk, rfl⟩))
      obtain ⟨bs, hbs⟩ := hmemOpk
      have hOpk := keygenDirLookup_isSome_of_mem (hPubSub _ hbs)
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hOpk
      simp [hf]

/-! ## 5. Hop 4: `cliE2EExpWithKiCoinLogged` → `bhE2EExpWithKiSessionTracked` -/

private def toCouplingTracker {St Msg Coins C Key τ : Type}
    (T : MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ) :
    MainHaltedCoupling.SessionHaltTracker St Msg Coins C Key τ where
  init := T.init
  checkSend s₁ P coins tr :=
    let r := T.onSend s₁ P coins tr
    (r.1, r.2.1)
  commitSend s₁ P coins ct tr :=
    (T.onSend s₁ P coins tr).2.2 ct
  onDeliver := T.onDeliver

private theorem validSessionHaltTracker_toCouplingTracker {St Msg Coins C Key τ : Type}
    {badGlobal : List Coins → Bool}
    {T : MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ}
    {TrInv : τ → List Coins → Prop}
    (hT : MainHaltedPrefixCore.ValidSessionHaltTracker badGlobal T TrInv) :
    MainHaltedCoupling.ValidSessionHaltTracker badGlobal (toCouplingTracker T) TrInv where
  inv_init := hT.inv_init
  inv_mono := hT.inv_mono
  inv_deliver := hT.inv_deliver
  send_good := hT.send_good

private theorem liftM_state_run_kg {τ α : Type} (p : ProbComp α) (tr : τ) :
    (liftM p : StateT τ ProbComp α).run tr = (fun a => (a, tr)) <$> p := by
  show (StateT.lift p).run tr = _
  simp [StateT.run_lift, map_eq_bind_pure_comp]

private theorem liftStateT_run_state_kg {σ τ α : Type} (m : StateT σ ProbComp α)
    (s : σ) (tr : τ) :
    ((liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (fun x => (x, tr)) <$> m.run s := by
  change (liftM (m.run s) : StateT τ ProbComp (α × σ)).run tr = _
  exact liftM_state_run_kg (m.run s) tr

private theorem rawState_run_kg {τ α : Type} (f : τ → ProbComp (α × τ)) (tr : τ) :
    StateT.run f tr = f tr := rfl

private theorem raw_set_bind_kg {τ β : Type} (x : τ) (f : PUnit → StateT τ ProbComp β) (tr : τ) :
    (set x >>= f) tr = (f ()).run x := rfl

private theorem raw_pure_comp_kg {τ α β : Type} (g : α → β) (a : α) (tr : τ) :
    ((pure ∘ g) a : StateT τ ProbComp β).run tr = pure (g a, tr) := rfl

private theorem raw_pure_apply_kg {τ α : Type} (a : α) (tr : τ) :
    (pure a : StateT τ ProbComp α) tr = pure (a, tr) := rfl

private theorem deliverRM_smSchemeTrackState_eq_kg {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : Party × C) :
    deliverRM (MainHaltedPrefixCore.smSchemeTrackState (τ := τ) sm) cfg q =
      liftStateT (deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state_kg]
  unfold deliverRM deliverR MainHaltedPrefixCore.smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
  cases s.inTransit P.other c with
  | none => simp
  | some _ =>
    dsimp only
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_kg, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext rc
    rcases hrecv : sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩ <;>
      (dsimp only; try split_ifs) <;>
      simp [StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp]

private theorem injectRM_smSchemeTrackState_eq_kg {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    injectRM (MainHaltedPrefixCore.smSchemeTrackState (τ := τ) sm) Δ qep cfg =
      fun q => liftStateT (injectR sm Δ qep cfg q) := by
  funext ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state_kg]
  unfold injectRM injectR MainHaltedPrefixCore.smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_lift, liftM_state_run_kg, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    congr 1; funext rc
    rcases hrecv : sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
    · simp [StateT.run_pure]
    · dsimp only
      split_ifs <;> simp [StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp]
  · simp [StateT.run_pure, map_eq_bind_pure_comp]

private theorem transmitRSessionTracked_coupling_eq_prefixCore_kg
    {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    MainHaltedCoupling.transmitRSessionTracked (toCouplingTracker T) sm Δ qep cfg =
      MainHaltedPrefixCore.transmitRSessionTracked T sm Δ qep cfg := by
  rcases T with ⟨init, onSend, onDeliver⟩
  funext ⟨P, m, r⟩; funext s tr
  unfold MainHaltedCoupling.transmitRSessionTracked MainHaltedPrefixCore.transmitRSessionTracked
    toCouplingTracker
  dsimp only
  change StateT.run (StateT.run _ s) tr = StateT.run (StateT.run _ s) tr
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_kg,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1; funext ⟨coins, bad⟩
  rcases hep : s.epMgmt Δ qep P bad with _ | s₁
  · rfl
  · cases hbad : (onSend s₁ P coins tr).1 <;>
      (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, hbad, ↓reduceIte]
       simp [hbad, raw_set_bind_kg, raw_pure_apply_kg, rawState_run_kg,
          StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
          map_eq_bind_pure_comp, bind_assoc])

private theorem challRSessionTracked_coupling_eq_prefixCore_kg
    {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    MainHaltedCoupling.challRSessionTracked (toCouplingTracker T) sm Δ qep cfg =
      MainHaltedPrefixCore.challRSessionTracked T sm Δ qep cfg := by
  rcases T with ⟨init, onSend, onDeliver⟩
  funext ⟨P, m₀, m₁, r⟩; funext s tr
  unfold MainHaltedCoupling.challRSessionTracked MainHaltedPrefixCore.challRSessionTracked
    toCouplingTracker
  dsimp only
  change StateT.run (StateT.run _ s) tr = StateT.run (StateT.run _ s) tr
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_kg,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1; funext ⟨coins, bad⟩
  rcases hep : s.epMgmt Δ qep P bad with _ | s₁
  · rfl
  · cases hok : (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      cases hbad : (onSend s₁ P coins tr).1 <;>
        (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, hbad, ↓reduceIte]
         simp [hbad, raw_set_bind_kg, raw_pure_apply_kg, rawState_run_kg,
            StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
            map_eq_bind_pure_comp, bind_assoc])
    · simp only [hok, ↓reduceIte]

private theorem deliverRSessionTracked_coupling_eq_prefixCore_kg
    {Key St Msg Coins RCoins C τ : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (T : MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) :
    MainHaltedCoupling.deliverRSessionTracked (toCouplingTracker T) sm cfg =
      MainHaltedPrefixCore.deliverRSessionTracked T sm cfg := by
  funext ⟨P, c⟩
  unfold MainHaltedCoupling.deliverRSessionTracked MainHaltedPrefixCore.deliverRSessionTracked
  simp only [deliverRM_smSchemeTrackState_eq_kg]
  ext s tr
  simp only [toCouplingTracker, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_pure, liftStateT_run_state_kg, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]
  simp [rawState_run_kg]

private theorem oracleImplRSessionTracked_coupling_eq_prefixCore_kg
    {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (T : MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    MainHaltedCoupling.oracleImplRSessionTracked (toCouplingTracker T) sm Δ qep cfg =
      MainHaltedPrefixCore.oracleImplRSessionTracked T sm Δ qep cfg := by
  unfold MainHaltedCoupling.oracleImplRSessionTracked MainHaltedPrefixCore.oracleImplRSessionTracked
  rw [transmitRSessionTracked_coupling_eq_prefixCore_kg,
    challRSessionTracked_coupling_eq_prefixCore_kg,
    deliverRSessionTracked_coupling_eq_prefixCore_kg,
    injectRM_smSchemeTrackState_eq_kg]

private theorem bhE2EStepLocalSmSessionTracked_coupling_eq_prefixCore_kg
    {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : MainHaltedPrefixCore.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    MainHaltedCoupling.bhE2EStepLocalSmSessionTracked (toCouplingTracker T) C K qep decT encT
        σH i q =
      MainHaltedPrefixCore.bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i q := by
  unfold MainHaltedCoupling.bhE2EStepLocalSmSessionTracked
    MainHaltedPrefixCore.bhE2EStepLocalSmSessionTracked
  dsimp only
  by_cases hClean : (!CryptoVerification.E2E.bhE2EDrvInstClean σH.1 i) = true
  · simp only [hClean, ↓reduceIte]
  · simp only [hClean, Bool.false_eq_true, ↓reduceIte]
    cases σH.1.insts[i]? with
    | none => rfl
    | some d =>
      cases σH.1.instMeta[i]? with
      | none => rfl
      | some im =>
        dsimp only
        by_cases hEarly : (!im.bobAccepted && CryptoVerification.E2E.bhIsBobRecvSMQuery q &&
            CryptoVerification.E2E.bhE2EInstIkACorr σH.1 d) = true
        · simp only [hEarly, ↓reduceIte]
        · simp only [hEarly, Bool.false_eq_true, ↓reduceIte]
          cases d.gs with
          | none => rfl
          | some _ =>
            have hInit : (toCouplingTracker T).init = T.init := rfl
            simp only [hInit, oracleImplRSessionTracked_coupling_eq_prefixCore_kg]
            rcases q with (((_ | _) | ⟨P, c⟩) | ⟨P, c⟩) | _
            · rfl
            · rfl
            · cases P <;> dsimp only [MainHaltedCoupling.bhDecodeSmWireQuery]
              · cases (bhDecodePreKeyMsgE c).isSome <;> rfl
              · cases im.bobAccepted
                · cases bhDecodePreKeyMsgE c with
                  | none => rfl
                  | some _ => dsimp only; split_ifs <;> rfl
                · cases bhDecodePreKeyMsgE c with
                  | none => rfl
                  | some _ => dsimp only; split_ifs <;> rfl
            · cases P <;> dsimp only [MainHaltedCoupling.bhDecodeSmWireQuery]
              · cases (bhDecodePreKeyMsgE c).isSome <;> rfl
              · cases im.bobAccepted
                · rfl
                · cases bhDecodePreKeyMsgE c with
                  | none => rfl
                  | some _ => dsimp only; split_ifs <;> rfl
            · rfl

private theorem bhE2EDrvImplWithSessionTracked_coupling_eq_prefixCore_kg
    {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : MainHaltedPrefixCore.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    MainHaltedCoupling.bhE2EDrvImplWithSessionTracked (toCouplingTracker T) P ki C K qep decT encT =
      MainHaltedPrefixCore.bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT := by
  funext q
  rcases q with _ | ((_ | _) | ⟨_, _⟩)
  · rfl
  · rfl
  · rfl
  · dsimp only [MainHaltedCoupling.bhE2EDrvImplWithSessionTracked,
      MainHaltedPrefixCore.bhE2EDrvImplWithSessionTracked]
    simp only [bhE2EStepLocalSmSessionTracked_coupling_eq_prefixCore_kg]

private theorem bhE2EExpWithKiSessionTracked_coupling_eq_prefixCore_kg
    {τ : Type} {ℓ : ℕ}
    (T : MainHaltedPrefixCore.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    MainHaltedCoupling.bhE2EExpWithKiSessionTracked (toCouplingTracker T) secb S P ki C K qep
        decT encT B =
      MainHaltedPrefixCore.bhE2EExpWithKiSessionTracked T secb S P ki C K qep decT encT B := by
  unfold MainHaltedCoupling.bhE2EExpWithKiSessionTracked
    MainHaltedPrefixCore.bhE2EExpWithKiSessionTracked
  rw [bhE2EDrvImplWithSessionTracked_coupling_eq_prefixCore_kg]

/-! ## 6. Top-level Hops A & B and outer coupling assembly -/

/-- Hop A: directory-opaque `cliPqxdhExpFlaggedWithKeygen` under `A` has the exact same
`(Bool, 64-byte send tapes)` distribution as `cliPqExpProjCoinLogged` under `wkgAdv S ℓ qStart A`. -/
private theorem hopA_keygen_to_projCoinLogged (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    (Prod.map id sendTapesOfInputs <$>
        cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
          x25519DecT x25519EncT A) =ᵈ
      (Prod.map id (List.map coinBytes) <$>
        cliPqExpProjCoinLogged S run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles)
          realPEParams ℓ qep x25519DecT x25519EncT (wkgAdv S ℓ qStart A)) :=
  DirBridgeHopA3.hopA_keygen_to_projCoinLogged S ℓ hSetup hP qep hℓ b qStart qs
    run₀ hSpec hKg hDir A hA

/-- Hop B: running `L_bh` on `wkgAdv S ℓ qStart A` inside `cliE2EExpWithKiCoinLogged` has the exact
same distribution as running `cliDslBA_hop1Keygen S ℓ b qStart A`. -/
private theorem hopB_Lbh_wkg_eq_hop1Keygen (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    (cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
        realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (wkgAdv S ℓ qStart A)) ())) =ᵈ
      (cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
        realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
        (cliDslBA_hop1Keygen S ℓ b qStart A)) :=
  DirBridgeHopB.hopB_Lbh_wkg_eq_hop1Keygen S ℓ hSetup hP qep hℓ b qStart qs A hA

/-- Main coupling theorem: `cliDslBA_hop1Keygen S ℓ b qStart A` satisfies
`CliHaltedPointwiseCoupledKeygen` for every `SetupMatchesKeygen S` and bounded adversary `A`. -/
theorem cliHaltedPointwiseCoupledKeygen_cliDslBA_hop1Keygen (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CliHaltedPointwiseCoupledKeygen S ℓ realMathOracles realPEParamsWithKeygen qep A
      (cliDslBA_hop1Keygen S ℓ b qStart A) := by
  intro run₀ hSpec hKg hDir δ_kem hKemBin
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
  let A_wkg := wkgAdv S ℓ qStart A
  have hA_wkg : CliGameAdversaryPerInstanceBounded A_wkg b qStart qs :=
    wkgAdv_perInstanceBounded hA
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
      (K := realPEParams.Q.K) rfl
  have hD : ∀ k x, realPEParams.C.D k (realPEParams.C.E k x) = x :=
    aes256Dec_aes256Enc
  refine ⟨𝒟[cliRunBadKemExp S P run₀ realPEParams ℓ qep x25519DecT x25519EncT A_wkg] {true},
    two_mul_cliBadKemProb_modelPrims_le_kemCorrTerm S ℓ qep X run₀ realPEParams
      x25519DecT x25519EncT δ_kem hKemBin A_wkg,
    fun v => ?_⟩
  have hHopA := hopA_keygen_to_projCoinLogged S ℓ hSetup hP qep hℓ b qStart qs
    run₀ hSpec hKg hDir A hA
  have hLHS :
      Pr{let z ← cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
          x25519DecT x25519EncT A}[
          z.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad (z.2.filterMap cliKeygenCoinsTape?) = true)] =
        Pr{let w ← cliPqExpProjCoinLogged S run₀ X realPEParams ℓ qep
            x25519DecT x25519EncT A_wkg}[
          w.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad (w.2.map coinBytes) = true)] := by
    have h1 :
        Pr{let z ← cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
            x25519DecT x25519EncT A}[
            z.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad (z.2.filterMap cliKeygenCoinsTape?) = true)] =
          Pr{let p ← Prod.map id sendTapesOfInputs <$>
              cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
                x25519DecT x25519EncT A}[
            p.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad p.2 = true)] := by
      rw [prEvent_map]
      exact prEvent_congr _ _ _ fun z => by
        dsimp only [Prod.map, id]
        rw [kemFailBad_sendTapesOfInputs]
        rfl
    have h2 :
        Pr{let p ← Prod.map id (List.map coinBytes) <$>
            cliPqExpProjCoinLogged S run₀ X realPEParams ℓ qep x25519DecT x25519EncT A_wkg}[
            p.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad p.2 = true)] =
          Pr{let w ← cliPqExpProjCoinLogged S run₀ X realPEParams ℓ qep
              x25519DecT x25519EncT A_wkg}[
            w.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad (w.2.map coinBytes) = true)] := by
      rw [prEvent_map]
      exact prEvent_congr _ _ _ fun _ => Iff.rfl
    let _ : MeasurableSpace (Bool × List (List (BitVec 8))) := ⊤
    rw [h1, prEvent_eq_evalDist_of_discrete, hHopA.evalDist_eq,
      ← prEvent_eq_evalDist_of_discrete, h2]
  have hHop2 := cliPqExpProjCoinLogged_good_val_le_e2eCoinLogged S ℓ run₀ X realPEParams
    hSpec hK_tot hP x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT
    x25519EncT_ne_dummyKey x25519Dh_zero hD b qStart qs hq32 A_wkg hA_wkg v
  have hHopB := hopB_Lbh_wkg_eq_hop1Keygen S ℓ hSetup hP qep hℓ b qStart qs A hA
  have hMidEq :
      Pr{let w ← cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
          realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
          ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc A_wkg) ())}[
          w.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad (w.2.map coinBytes) = true)] =
        Pr{let w ← MainHaltedCoupling.cliE2EExpWithKiCoinLogged true S P
            (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
            x25519DecT x25519EncT (cliDslBA_hop1Keygen S ℓ b qStart A)}[
          w.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad (w.2.map coinBytes) = true)] := by
    let _ : MeasurableSpace (Bool × List (BitVec 512)) := ⊤
    rw [prEvent_eq_evalDist_of_discrete, hHopB.evalDist_eq, ← prEvent_eq_evalDist_of_discrete]
    rfl
  have hHop4 := cliE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr
    (MainHaltedCoupling.validBadLog_kemFailBadLog realPEParams.Q.K)
    (validSessionHaltTracker_toCouplingTracker
      (validSessionHaltTracker_kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ)
        (C := Bytes) realPEParams.C.F realPEParams.Q.K))
    true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K qep
    x25519DecT x25519EncT (cliDslBA_hop1Keygen S ℓ b qStart A) v
  dsimp only [MainHaltedCoupling.kemFailBadLog] at hHop4
  rw [bhE2EExpWithKiSessionTracked_coupling_eq_prefixCore_kg] at hHop4
  rw [prEvent_eq_evalDist_singleton _ v] at hHop4
  have hbase : realPEParamsWithKeygen.base = realPEParams := rfl
  simp only [hbase]
  rw [hLHS]
  calc
    Pr{let w ← cliPqExpProjCoinLogged S run₀ X realPEParams ℓ qep
        x25519DecT x25519EncT A_wkg}[
        w.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad (w.2.map coinBytes) = true)]
      ≤ Pr{let w ← (cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
            realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
            ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
              (fun _ => cliGameAdversaryReassoc A_wkg) ()))}[
          w.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad (w.2.map coinBytes) = true)] +
        𝒟[cliRunBadKemExp S P run₀ realPEParams ℓ qep x25519DecT x25519EncT A_wkg] {true} :=
      hHop2
    _ = Pr{let w ← (MainHaltedCoupling.cliE2EExpWithKiCoinLogged true S P
            (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
            x25519DecT x25519EncT (cliDslBA_hop1Keygen S ℓ b qStart A))}[
          w.1 = v ∧ ¬ (realPEParams.Q.K.KemFailBad (w.2.map coinBytes) = true)] +
        𝒟[cliRunBadKemExp S P run₀ realPEParams ℓ qep x25519DecT x25519EncT A_wkg] {true} := by
      rw [hMidEq]
    _ ≤ 𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
          true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K qep
          x25519DecT x25519EncT (cliDslBA_hop1Keygen S ℓ b qStart A)] {v} +
        𝒟[cliRunBadKemExp S P run₀ realPEParams ℓ qep x25519DecT x25519EncT A_wkg] {true} :=
      add_le_add hHop4 le_rfl

end Computational.Proofs.LibsignalCli.Keygen.DirBridge
