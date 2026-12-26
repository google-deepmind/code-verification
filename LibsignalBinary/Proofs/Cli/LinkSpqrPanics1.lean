/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiPreambleBase
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopBytesSize
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopRecv
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopRecvEqual
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainSmall
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainPrev
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidCodec
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync

/-!
# SPQR `spqr::recv` Panic Classification & Specs (`Cli.LinkSpqrPanics1`)

Pure `TopStateTight` panic classification (`topStateTight_recv_panic_cases`), panic `AbiSpec`s, and
resource/stack budgets for `spqrRecvSym` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanics1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec Dfrac SepProp ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Bytes Chain ChainPB ChainParamsPB Direction Epoch
  EpochSecret Message MlKem MsgPreamble SpqrApiError SpqrApiResult States V1Recv V1State
  VersionNegotiationPB chainFrom decodeState decode_varint liftStatesResult
  msgPreamble recv spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi stateVersion)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk addEpoch_ok chainOk_congr)
open CryptoVerification.SpqrV1Sync.SendTotal (RecvSmallTight st_bCodec st_chainFrom_ok
  st_recvSmallAdd_tight treq_spqrDeps_statesFromPb)
open CryptoVerification.SpqrV1Sync.TopSync (chainCur_recv_key decodeState_topBytes
  partyTop_epoch_pos recvEqual recv_topBytes topBytes topPb vnOf)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps)
open LibsignalBinary.Proofs.Spqr.TopApiPreambleBase (
  msgPreamble_err_of_epoch_zero msgPreamble_err_of_index_ge32 msgPreamble_ok_of_index_lt32)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopWitness TopStateTightW
  TopStateTight topStateTightW_length_le)

/-! ## 1. Pure `TopStateTight` Panic Classification (`topStateTight_recv_panic_cases`) -/

/-- Exact reachable panic branches of `spqr::recv` on a `TopStateTight` serialized state. -/
inductive TopRecvPanicCase (F : ShaCompress) (K : MlKem) (w : TopWitness F) (mp : MsgPreamble) : Prop where
  | greater (hgt : 1#8 < mp.version) (hvn : w.vn? = some (vnOf w.dir w.authKey))
      (hcf : chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE)
      (hpan : (w.chE.recvKey (spqrHkdfWith F) 0#64 mp.index).isPanic = true)
  | v1States (sckaMsg : Message spqrPolyApi) (hv1 : mp.version = 1#8)
      (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
      (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st)
      (hpan : (w.st.recv K sckaMsg).isPanic = true)
  | v1Chain (sckaMsg : Message spqrPolyApi) (rOut : V1Recv spqrPolyApi (spqrAuthApi F))
      (ch1 : Chain) (secret1 : Nat → Bytes) (hv1 : mp.version = 1#8)
      (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
      (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st)
      (hsr : w.st.recv K sckaMsg = .ok rOut) (hep_nz : mp.epoch ≠ 0#64)
      (hcf : chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE)
      (hadd : (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1)
      (hok1 : ChainOk F w.authKey w.dir secret1 w.sendCtr w.recvSet ch1)
      (hsmall1 : RecvSmallTight ch1)
      (hpan : (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index).isPanic = true)

private theorem msgPreamble_decomp_of_ver_ne_zero {msgBs : List (BitVec 8)} {mp : MsgPreamble}
    (hmp : msgPreamble msgBs = .ok mp) (hver : mp.version ≠ 0#8) :
    ∃ rest1 rest2 idx64, msgBs = mp.version :: rest1 ∧ decode_varint rest1 = .ok (mp.epoch, rest2) ∧
      mp.epoch ≠ 0#64 ∧ decode_varint rest2 = .ok (idx64, mp.remaining) ∧
      idx64.toNat < 2 ^ 32 ∧ mp.index = idx64.setWidth 32 := by
  cases msgBs with
  | nil =>
    have h0 : msgPreamble [] = .ok { version := 0#8, epoch := 0#64, index := 0#32, remaining := [] } := rfl
    rw [h0] at hmp; injection hmp with heq; subst heq; exact absurd rfl hver
  | cons v rest1 =>
    cases hd1 : decode_varint rest1 with
    | error e =>
      unfold msgPreamble CryptoVerification.LibsignalSpqrV1.msg_preamble at hmp
      dsimp only at hmp; rw [hd1] at hmp; cases hmp
    | ok er1 =>
      rcases er1 with ⟨ep, rest2⟩
      by_cases hep0 : ep = 0#64
      · subst hep0; rw [msgPreamble_err_of_epoch_zero hd1] at hmp; cases hmp
      · cases hd2 : decode_varint rest2 with
        | error e =>
          unfold msgPreamble CryptoVerification.LibsignalSpqrV1.msg_preamble at hmp
          dsimp only [Bind.bind, Except.bind] at hmp; rw [hd1] at hmp; dsimp only at hmp
          simp only [hep0, ↓reduceIte] at hmp; rw [hd2] at hmp; cases hmp
        | ok ir2 =>
          rcases ir2 with ⟨idx64, rest3⟩
          by_cases hlt32 : idx64.toNat < 2 ^ 32
          · rw [msgPreamble_ok_of_index_lt32 hd1 hep0 hd2 hlt32] at hmp
            injection hmp with heq; subst heq; exact ⟨rest1, rest2, idx64, rfl, hd1, hep0, hd2, hlt32, rfl⟩
          · rw [msgPreamble_err_of_index_ge32 hd1 hep0 hd2 hlt32] at hmp; cases hmp

private def addEpochSecret' (secret : Nat → Bytes) (cur : Nat) : Option EpochSecret → Nat → Bytes
  | none => secret
  | some es => Function.update secret (cur + 1) es.secret

private theorem recv_addEpoch_tight' (F : ShaCompress) (K : MlKem) {w : TopWitness F}
    {m : Message spqrPolyApi} {rOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    (hw : TopStateTightW F K (topBytes F K w.st w.vn? w.ch?) w) (hrecvB : w.st.recv K m = .ok rOut) :
    ∃ ch1 secret1,
      (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1 ∧
      ChainOk F w.authKey w.dir secret1 w.sendCtr w.recvSet ch1 ∧ RecvSmallTight ch1 := by
  have hep_pos : 1 ≤ w.st.epoch.toNat := partyTop_epoch_pos ⟨w.vn?, w.ch?, w.chE, hw.htop⟩
  rcases rOut with ⟨key, st'⟩
  cases key with
  | none => exact ⟨w.chE, w.secret, rfl, hw.htop.hok, hw.hsmall⟩
  | some es =>
    obtain ⟨hes_ep, _⟩ := chainCur_recv_key F K w.st st' m es hep_pos hrecvB
    have hep : es.epoch.toNat = w.chE.currentEpoch.toNat + 1 := by have := hw.htop.hcur; omega
    let sec1 := addEpochSecret' w.secret w.chE.currentEpoch.toNat (some es)
    have hok1 := chainOk_congr F w.authKey w.dir w.secret sec1 w.sendCtr w.recvSet w.chE hw.htop.hok
      (fun _ _ he => Function.update_of_ne (by omega) _ _)
    have hsec1 : es.secret = sec1 (w.chE.currentEpoch.toNat + 1) :=
      (Function.update_self (w.chE.currentEpoch.toNat + 1) es.secret w.secret).symm
    obtain ⟨ch1, hadd, _, _, hok'⟩ := addEpoch_ok F w.authKey w.dir sec1 w.sendCtr w.recvSet w.chE hok1 es hep hsec1
    exact ⟨ch1, sec1, hadd, hok', st_recvSmallAdd_tight hw.hsmall hadd⟩

/-- Classifies every reachable panic of `spqr::recv` on a `TopStateTight` state into `TopRecvPanicCase`. -/
theorem topStateTight_recv_panic_cases {F : ShaCompress} {K : MlKem} {stateBs msgBs : List (BitVec 8)}
    (htight : TopStateTight F K stateBs)
    (hp : (recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic = true) :
    ∃ (w : TopWitness F) (mp : MsgPreamble) (rest1 rest2 : List (BitVec 8)) (idx64 : BitVec 64),
      TopStateTightW F K stateBs w ∧ stateBs.length ≤ 286196 ∧
      msgPreamble msgBs = .ok mp ∧ msgBs = mp.version :: rest1 ∧
      decode_varint rest1 = .ok (mp.epoch, rest2) ∧ mp.epoch ≠ 0#64 ∧
      decode_varint rest2 = .ok (idx64, mp.remaining) ∧ idx64.toNat < 2 ^ 32 ∧
      mp.index = idx64.setWidth 32 ∧
      decodeState (spqrDeps F K) stateBs = .ok (topPb w.st w.vn? w.ch?) ∧
      TopRecvPanicCase F K w mp := by
  obtain ⟨w, hw⟩ := htight
  have hst_len : stateBs.length ≤ 286196 := topStateTightW_length_le F K hw
  have hsize' : (topBytes F K w.st w.vn? w.ch?).length < 2 ^ 64 := hw.htop.hbytes ▸ (by omega)
  have hdec_top : decodeState (spqrDeps F K) stateBs = .ok (topPb w.st w.vn? w.ch?) := by
    rw [hw.htop.hbytes]; exact decodeState_topBytes F K w.st w.vn? w.ch? hsize'
  have hcf := st_chainFrom_ok F w.authKey w.dir w.secret w.sendCtr w.recvSet w.vn? w.ch? w.chE hw.htop.hch hw.htop.hok
  cases hpre : msgPreamble msgBs with
  | error _ =>
    unfold recv at hp; simp [hpre, SpqrApiResult.ofError, Bind.bind, Except.bind, SpqrApiResult.isPanic, SpqrApiError.isPanic] at hp
  | ok pre =>
    have hcase : pre.version ≠ 0#8 ∧ TopRecvPanicCase F K w pre := by
      by_cases hver : pre.version = 1#8
      · have hver_nz : pre.version ≠ 0#8 := by rw [hver]; decide
        refine ⟨hver_nz, ?_⟩
        obtain ⟨_, _, _, _, _, hep0, _, _, _⟩ := msgPreamble_decomp_of_ver_ne_zero hpre hver_nz
        rw [hw.htop.hbytes, recv_topBytes F K w.authKey w.dir w.st w.vn? w.ch? msgBs pre hsize' hw.htop.hvn hpre hver] at hp
        unfold recvEqual at hp
        have hfp : States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st := st_bCodec F w.st hw.hbok.1
        cases hdes' : Message.deserialize spqrPolyApi pre.epoch pre.remaining with
        | error e =>
          have hdes_err : (spqrDeps F K).msgDeserialize pre.epoch pre.remaining = .error (.err e) := by
            dsimp [spqrDeps, SpqrApiResult.ofError]; rw [hdes']
          rw [hdes_err] at hp; cases hp
        | ok sckaMsg =>
          have hdes : (spqrDeps F K).msgDeserialize pre.epoch pre.remaining = .ok sckaMsg := by
            dsimp [spqrDeps, SpqrApiResult.ofError]; rw [hdes']
          rw [hdes, treq_spqrDeps_statesFromPb F K w.st hfp] at hp; dsimp only [Bind.bind, Except.bind] at hp
          cases hsr_raw : w.st.recv K sckaMsg with
          | error srErr =>
            cases srErr with
            | panic p => exact .v1States sckaMsg hver hdes' hfp (by rw [hsr_raw]; rfl)
            | err e =>
              have hsr_dep : (spqrDeps F K).statesRecv w.st sckaMsg = .error (.err e) := by
                dsimp [spqrDeps, liftStatesResult]; rw [hsr_raw]
              rw [hsr_dep] at hp; cases hp
          | ok rOut =>
            have hsr_dep : (spqrDeps F K).statesRecv w.st sckaMsg = .ok (rOut.key, rOut.state) := by
              dsimp [spqrDeps, liftStatesResult]; rw [hsr_raw]
            rw [hsr_dep] at hp; dsimp only [Bind.bind, Except.bind] at hp
            simp only [beq_false_of_ne hep0, Bool.false_eq_true, ↓reduceIte] at hp
            have hw' : TopStateTightW F K (topBytes F K w.st w.vn? w.ch?) w := hw.htop.hbytes ▸ hw
            obtain ⟨ch1, secret1, hadd, hok1, hsmall1⟩ := recv_addEpoch_tight' F K hw' hsr_raw
            rw [hcf] at hp; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind] at hp
            have hrk_pan : (ch1.recvKey (spqrHkdfWith F) (pre.epoch - 1#64) pre.index).isPanic = true := by
              cases hk : rOut.key <;> simp only [hk] at hadd hp
              · injection hadd with hch_eq; subst hch_eq; dsimp only [Pure.pure, Except.pure] at hp
                cases hrk : w.chE.recvKey (spqrHkdfWith F) (pre.epoch - 1#64) pre.index with
                | ok _ => rw [hrk] at hp; cases hp
                | error ce => cases ce with | panic _ => rfl | err _ => rw [hrk] at hp; cases hp
              · dsimp only [SpqrApiResult.ofChainPanic] at hp; rw [hadd] at hp; dsimp only at hp
                cases hrk : ch1.recvKey (spqrHkdfWith F) (pre.epoch - 1#64) pre.index with
                | ok _ => rw [hrk] at hp; cases hp
                | error ce => cases ce with | panic _ => rfl | err _ => rw [hrk] at hp; cases hp
            exact .v1Chain sckaMsg rOut ch1 secret1 hver hdes' hfp hsr_raw hep0 hcf hadd hok1 hsmall1 hrk_pan
      · rcases hw.htop.hvn with hvn | hvn
        · rw [hw.htop.hbytes] at hp; unfold recv at hp
          rw [hpre, hvn, decodeState_topBytes F K w.st none w.ch? (hvn ▸ hsize')] at hp
          dsimp only [spqrDeps, SpqrApiResult.ofError, Bind.bind, Except.bind, topPb, stateVersion,
            CryptoVerification.LibsignalSpqrV1.Version.toU8] at hp
          have hbne : (pre.version != 1#8) = true := bne_iff_ne.mpr hver
          by_cases hlt : pre.version < 1#8 <;> simp [hlt, hbne, SpqrApiResult.isPanic, SpqrApiError.isPanic] at hp
        · rw [hw.htop.hbytes] at hp; unfold recv at hp
          rw [hpre, hvn, decodeState_topBytes F K w.st (some (vnOf w.dir w.authKey)) w.ch? (hvn ▸ hsize')] at hp
          dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, topPb, stateVersion,
            CryptoVerification.LibsignalSpqrV1.Version.toU8] at hp
          simp only [show (vnOf w.dir w.authKey).minVersion = CryptoVerification.LibsignalSpqrV1.Version.v1.toI32 from rfl,
            show BitVec.truncate 8 CryptoVerification.LibsignalSpqrV1.Version.v1.toI32 = 1#8 from rfl] at hp
          by_cases hlt : pre.version < 1#8
          · simp only [hlt, ↓reduceIte] at hp; cases hp
          · have hgt : 1#8 < pre.version := by
              rw [BitVec.lt_def] at hlt ⊢; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hlt ⊢
              have hne : pre.version.toNat ≠ 1 := fun h => hver (BitVec.eq_of_toNat_eq h)
              omega
            refine ⟨by intro h0; rw [h0] at hgt; revert hgt; decide, ?_⟩
            have hgt' : pre.version > 1#8 := hgt
            have h18_z : (1#8 == 0#8) = false := rfl
            simp only [hlt, Bool.not_true, Bool.and_false, h18_z, hgt', ↓reduceIte] at hp
            have hcf' := hvn ▸ hcf
            rw [hcf'] at hp; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind] at hp
            have hrk_pan : (w.chE.recvKey (spqrHkdfWith F) 0#64 pre.index).isPanic = true := by
              cases hrk : w.chE.recvKey (spqrHkdfWith F) 0#64 pre.index with
              | ok _ => rw [hrk] at hp; cases hp
              | error ce => cases ce with | panic _ => rfl | err _ => rw [hrk] at hp; cases hp
            exact .greater hgt hvn hcf hrk_pan
    obtain ⟨rest1, rest2, idx64, hms_eq, hd1, hep_nz, hd2, hlt32, hidx_eq⟩ :=
      msgPreamble_decomp_of_ver_ne_zero hpre hcase.1
    exact ⟨w, pre, rest1, rest2, idx64, hw, hst_len, rfl, hms_eq, hd1, hep_nz, hd2, hlt32, hidx_eq, hdec_top, hcase.2⟩

/-! ## 2. Panic `AbiSpec`s, Budgets, & Preamble `+0x00..+0x138` -/

/-- Parameterized-budget `AbiSpec` for `Chain::recv_key` divergence (`chainRecvKeyAtom`). -/
@[expose] def chainRecvKeyPanicBudgetSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (ch : Chain)
    (epoch : BitVec 64) (idx : BitVec 32) (abortPre : SepProp) (pa sa pn sln sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3.truncate 32 = idx ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      (ch.recvKey (spqrHkdfWith F) epoch idx).isPanic = true ∧ pn ≤ pa ∧ sln ≤ sa⌝ ∗
    ChainOwn block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames chainRecvKeyPanicBudgetSpec

/-- Branch-exact resource cost (`physNeed` or `slotsNeed`) of `spqr::recv` on a panicking input. -/
@[expose] def spqrRecvPanicBranchCost (F : ShaCompress) (K : MlKem)
    (decodeCost : List (BitVec 8) → Nat) (msgDeserCost : Epoch → List (BitVec 8) → Nat)
    (statesFromPbCost : V1State → Nat)
    (statesRecvOkCost statesRecvPanicCost : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (chainFromPbCost : ChainPB → Nat) (chainNewCost : List (BitVec 8) → Direction → ChainParamsPB → Nat)
    (chainFromCost : Option ChainPB → Option VersionNegotiationPB → Nat)
    (chainAddEpochCost : Chain → EpochSecret → Nat)
    (rkPanicCost : Chain → Epoch → BitVec 32 → Nat)
    (stateBs msgBs : List (BitVec 8)) : Nat :=
  match msgPreamble msgBs, decodeState (spqrDeps F K) stateBs with
  | .ok mp, .ok statePb =>
    decodeCost stateBs +
      if mp.version = 1#8 then
        match statePb.inner, Message.deserialize spqrPolyApi mp.epoch mp.remaining with
        | some pb, .ok sckaMsg =>
          msgDeserCost mp.epoch mp.remaining + statesFromPbCost pb +
            match States.from_pb spqrPolyApi (spqrAuthApi F) pb with
            | .ok st0 =>
              match st0.recv K sckaMsg with
              | .error (.panic _) => statesRecvPanicCost st0 sckaMsg
              | .ok rOut =>
                statesRecvOkCost st0 sckaMsg + chainFromCost statePb.chain statePb.versionNegotiation +
                  match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
                  | .ok ch0 =>
                    (match rOut.key with | some es => chainAddEpochCost ch0 es | none => 0) +
                      match (match rOut.key with | some es => ch0.addEpoch (spqrHkdfWith F) es | none => .ok ch0) with
                      | .ok ch1 => rkPanicCost ch1 (mp.epoch - 1#64) mp.index
                      | .error _ => 0
                  | .error _ => 0
              | .error (.err _) => 0
            | .error _ => 0
        | _, _ => 0
      else
        (match statePb.chain, statePb.versionNegotiation with
         | some cpb, _ => chainFromPbCost cpb
         | none, some vn =>
           match Direction.fromI32? vn.direction, vn.chainParams with
           | some dir, some cp => chainNewCost vn.authKey dir cp
           | _, _ => 0
         | none, none => 0) +
        match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
        | .ok ch0 => rkPanicCost ch0 0#64 mp.index
        | .error _ => 0
  | _, _ => 0

/-- Stack requirement of `spqr::recv` on its reachable panic paths. -/
@[expose] def spqrRecvPanicStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) (statesPanicSN rkPanicSN : Nat) : Nat :=
  0x1380 + Nat.max 16 (Nat.max d.decodeSN (Nat.max d.msgDeserSN (Nat.max d.statesFromPbSN
    (Nat.max d.statesRecvSN (Nat.max d.chainFromPbSN (Nat.max d.chainNewSN
      (Nat.max d.chainFromSN (Nat.max d.chainAddEpochSN (Nat.max statesPanicSN rkPanicSN)))))))))

/-- AAPCS64 panic contract for **Export 32** `spqrRecvSym` (`spqr::recv`) under `TopStateTight`. -/
@[expose] def spqrRecvPanicSpec (F : ShaCompress) (K : MlKem) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (stateVecPtr msgVecPtr sretPtr : BitVec 64)
    (dqSt dqMsg : Dfrac) (stateBs msgBs : List (BitVec 8)) (abortPre : SepProp)
    (pa sa pn sln sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = stateVecPtr ∧ rb.x1 = msgVecPtr ∧ rb.x8 = sretPtr ∧
      stateVecPtr ≠ 0#64 ∧ stateVecPtr.toNat % 8 = 0 ∧ stateVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgVecPtr ≠ 0#64 ∧ msgVecPtr.toNat % 8 = 0 ∧ msgVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      TopStateTight F K stateBs ∧ msgBs.length < 2 ^ 61 ∧
      (recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic = true ∧
      pn ≤ pa ∧ sln ≤ sa⌝ ∗
    ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn block stateVecPtr dqSt stateBs ∗
    SpqrByteVecOwn block msgVecPtr dqMsg msgBs ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames spqrRecvPanicSpec


end LibsignalBinary.Proofs.Cli.LinkSpqrPanics1
