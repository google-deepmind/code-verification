/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.TopApiPreambleBase
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopBytesSize
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopRecv
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopRecvEqual
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainSmall
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainPrev
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidCodec
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync

/-!
# SPQR `spqr::recv` Panic Classification, Specs, & Preamble (`Cli.LinkSpqrPanics1`)

Pure `TopStateTight` panic classification (`topStateTight_recv_panic_cases`), panic `AbiSpec`s and
resource/stack budgets, and machine-code preamble execution (`recv_panic_to_138`) for `spqrRecvSym`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanics1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  emp ptsTo ptsToU64 ptsToUninit regsOwn ptsTo_append ptsToUninit_add
  sepConj_assoc sepExists_sepConj_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Bytes Chain ChainPB ChainParamsPB Direction Epoch
  EpochSecret Message MlKem MsgPreamble SpqrApiError SpqrApiResult States V1Recv V1State
  VersionNegotiationPB chainFrom decodeState decodeVarintLoop decode_varint liftStatesResult
  msgPreamble recv spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi stateVersion)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk addEpoch_ok chainOk_congr)
open CryptoVerification.SpqrV1Sync.SendTotal (RecvSmallTight st_bCodec st_chainFrom_ok
  st_recvSmallAdd_tight treq_spqrDeps_statesFromPb)
open CryptoVerification.SpqrV1Sync.TopSync (chainCur_recv_key decodeState_topBytes
  partyTop_epoch_pos recvEqual recv_topBytes topBytes topPb vnOf)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (ofNat64_ne_zero_of_pos)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps)
open LibsignalBinary.Proofs.Spqr.TopApiPreambleBase (varint_acc_step_eq bv64_ofNat_sub bv64_ofNat_add
  bv64_ofNat_eq_iff lsr32_ubfm_eq lsr32_eq_zero_iff mvn_add_rem decodeVarint_done_of_bit7_false
  decodeVarint_err_of_bit7_true_at_max decodeVarintLoop_step_of_bit7_true_lt
  msgPreamble_err_of_epoch_zero msgPreamble_err_of_index_ge32 msgPreamble_ok_of_index_lt32
  forget_probe_and_merge)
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

@[simp] theorem chainRecvKeyPanicBudgetSpec_frameX16 (F : ShaCompress) (h : Nat → Nat → SepProp)
    (b : BitVec 64 → Nat → SepProp) (sr sf : BitVec 64) (ch : Chain) (ep : BitVec 64)
    (i : BitVec 32) (ap : SepProp) (pa sa pn sln sn : Nat) :
    (chainRecvKeyPanicBudgetSpec F h b sr sf ch ep i ap pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainRecvKeyPanicBudgetSpec_frameX30 (F : ShaCompress) (h : Nat → Nat → SepProp)
    (b : BitVec 64 → Nat → SepProp) (sr sf : BitVec 64) (ch : Chain) (ep : BitVec 64)
    (i : BitVec 32) (ap : SepProp) (pa sa pn sln sn : Nat) :
    (chainRecvKeyPanicBudgetSpec F h b sr sf ch ep i ap pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

@[simp] theorem spqrRecvPanicSpec_frameX16 (F : ShaCompress) (K : MlKem) (h : Nat → Nat → SepProp)
    (b : BitVec 64 → Nat → SepProp) (svp mvp srp : BitVec 64) (ds dm : Dfrac)
    (sb mb : List (BitVec 8)) (ap : SepProp) (pa sa pn sln sn : Nat) :
    (spqrRecvPanicSpec F K h b svp mvp srp ds dm sb mb ap pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrRecvPanicSpec_frameX30 (F : ShaCompress) (K : MlKem) (h : Nat → Nat → SepProp)
    (b : BitVec 64 → Nat → SepProp) (svp mvp srp : BitVec 64) (ds dm : Dfrac)
    (sb mb : List (BitVec 8)) (ap : SepProp) (pa sa pn sln sn : Nat) :
    (spqrRecvPanicSpec F K h b svp mvp srp ds dm sb mb ap pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem sxtb_bit31_eq (b : BitVec 8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) |||
      (if b.getLsbD 7 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1))).getLsbD 31 = b.getLsbD 7 := by revert b; decide

private theorem csel_lo_min10_eq {n : Nat} (hn : n < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 n < 10#64) = true then BitVec.ofNat 64 n else 10#64) = BitVec.ofNat 64 (min 10 n) := by
  by_cases h : n < 10
  · have hlt : BitVec.ofNat 64 n < 10#64 := by rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    simp [hlt, show min 10 n = n by omega]
  · have hnlt : ¬ (BitVec.ofNat 64 n < 10#64) := by rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    simp [hnlt, show min 10 n = 10 by omega]

private theorem trunc32_zext64_u8 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by revert b; decide

theorem split_uninit_zero (b o2 : BitVec 64) (m n tot : Nat)
    (hm : m + n = tot := by decide) (hb : tot < 2 ^ 64 := by decide) (ho : BitVec.ofNat 64 m = o2 := by decide) :
    ptsToUninit b tot = (ptsToUninit b m ∗ ptsToUninit (b + o2) n) := by
  subst hm ho; exact ptsToUninit_add (by omega)

theorem split_uninit_off (b o1 o2 : BitVec 64) (m n tot : Nat)
    (hm : m + n = tot := by decide) (hb : tot < 2 ^ 64 := by decide) (ho : o1 + BitVec.ofNat 64 m = o2 := by decide) :
    ptsToUninit (b + o1) tot = (ptsToUninit (b + o1) m ∗ ptsToUninit (b + o2) n) := by
  subst hm ho; rw [ptsToUninit_add (by omega), BitVec.add_assoc]

private theorem reaches_step_byte {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Rg Rest : SepProp} {bufPtr : BitVec 64} (dq : Dfrac) {bs pref vtail : List (BitVec 8)}
    {b : BitVec 8} {count count' : Nat} {post : BitVec 64 → SepProp}
    (hbs : bs = pref ++ (b :: vtail)) (hpref : pref.length = count)
    (hcnt : count + 1 = count') (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64)
    (hk : Reaches onExit pc
      (C ∗ Rg ∗ ptsTo bufPtr dq (pref ++ [b]) ∗ ptsTo (bufPtr + BitVec.ofNat 64 count') dq vtail ∗ Rest) post) :
    Reaches onExit pc
      (C ∗ Rg ∗ ptsTo (bufPtr + BitVec.ofNat 64 count) dq (b :: vtail) ∗ ptsTo bufPtr dq pref ∗ Rest) post := by
  have hbnd_tot : bufPtr.toNat + pref.length + 1 + vtail.length ≤ 2 ^ 64 := by
    rw [hbs, List.length_append, List.length_cons] at hbnd; omega
  have h1 : (ptsTo bufPtr dq pref ∗ ptsTo (bufPtr + BitVec.ofNat 64 count) dq (b :: vtail)) =
      (ptsTo bufPtr dq (pref ++ [b]) ∗ ptsTo (bufPtr + BitVec.ofNat 64 count') dq vtail) := by
    have ha : bufPtr + BitVec.ofNat 64 count + 1#64 = bufPtr + BitVec.ofNat 64 count' := by
      subst hcnt; rw [BitVec.add_assoc, show BitVec.ofNat 64 count + 1#64 = BitVec.ofNat 64 (count + 1) from bv64_ofNat_add]
    rw [show b :: vtail = [b] ++ vtail from rfl, ptsTo_append (by simp; omega), List.length_singleton, ha,
        ← sepConj_assoc, ← hpref, ← ptsTo_append (by simp; omega)]
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (by sep_perm : _ ⊢ C ∗ Rg ∗ (ptsTo bufPtr dq pref ∗ ptsTo (bufPtr + BitVec.ofNat 64 count) dq (b :: vtail)) ∗ Rest) ?_
  rw [h1]; sep_perm

private theorem recv_panic_loop2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl)
    (spF fp stateVecPtr sretPtr bufPtr : BitVec 64) (dqMsg : Dfrac) (msgBs rest2 rem : List (BitVec 8))
    (version : BitVec 8) (epoch idx64 : BitVec 64) (k1 : Nat) (R_rest : SepProp) (hk1_pos : 1 ≤ k1)
    (hmsg_lt64 : msgBs.length < 2 ^ 64) (hbnd_bs : bufPtr.toNat + msgBs.length ≤ 2 ^ 64)
    (hms_len_k1 : msgBs.length = 1 + k1 + rest2.length) (hidx_dec : decode_varint rest2 = .ok (idx64, rem))
    (hidx_lt32 : idx64.toNat < 2 ^ 32)
    (h138 : ∀ (cur : MachineRegs) (remPtr : BitVec 64) (R_msg : SepProp),
      cur.sp = spF → cur.x29 = fp → cur.x0 = stateVecPtr → cur.x19 = sretPtr →
      cur.x22 = epoch → cur.x21 = idx64 → cur.x25.truncate 32 = version.zeroExtend 32 →
      cur.x24 = remPtr → cur.x23 = BitVec.ofNat 64 rem.length →
      (rem ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + rem.length ≤ 2 ^ 64) →
      Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x138#64)
        (ctx ∗ regsOwn cur ∗ ptsTo remPtr dqMsg rem ∗ R_msg ∗ R_rest) (fun _ => ⌜False⌝)) :
    ∀ (fuel j : Nat) (acc : BitVec 64) (prefAll vpref2 vsuff2 : List (BitVec 8)) (cur : MachineRegs),
      min 10 rest2.length - j = fuel → j < min 10 rest2.length →
      msgBs = prefAll ++ vsuff2 → prefAll.length = 1 + k1 + j →
      rest2 = vpref2 ++ vsuff2 → vpref2.length = j →
      decodeVarintLoop 0 0#64 rest2 = decodeVarintLoop j acc vsuff2 →
      cur.sp = spF → cur.x29 = fp → cur.x0 = stateVecPtr → cur.x19 = sretPtr →
      cur.x8 = bufPtr + 1#64 → cur.x9 = BitVec.ofNat 64 msgBs.length →
      cur.x10 = BitVec.ofNat 64 (k1 + j) → cur.x11 = BitVec.ofNat 64 (7 * j) →
      cur.x12 = BitVec.ofNat 64 (k1 - 1 + j) → cur.x13 = BitVec.ofNat 64 (min 10 rest2.length) →
      cur.x14 = BitVec.ofNat 64 (msgBs.length - 2) → cur.x15 = BitVec.ofNat 64 (j + 1) →
      cur.x21 = acc → cur.x22 = epoch → cur.x25.truncate 32 = version.zeroExtend 32 →
      Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0xc0#64)
        (ctx ∗ regsOwn cur ∗ ptsTo bufPtr dqMsg prefAll ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (1 + k1 + j)) dqMsg vsuff2 ∗ R_rest) (fun _ => ⌜False⌝) := by
  intro fuel; induction fuel with
  | zero => intro j _ _ _ _ _ hfuel hj_lt; exfalso; omega
  | succ fuel ih =>
    intro j acc prefAll vpref2 vsuff2 cur hfuel hj_lt hbs hprefAll hr2 hvpref2 hinv2
      hsp hx29 hx0 hx19 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx21 hx22 hx25
    cases vsuff2 with
    | nil => exfalso; have : rest2.length = j := by rw [hr2, List.append_nil, hvpref2]
             omega
    | cons b vtail =>
      have hlen_r2 : rest2.length = j + 1 + vtail.length := by
        have := congrArg List.length hr2; simp [hvpref2] at this; omega
      have hne_panic : BitVec.ofNat 64 (msgBs.length - 2) ≠ BitVec.ofNat 64 (k1 - 1 + j) :=
        fun heq => by have := (bv64_ofNat_eq_iff (by omega) (by omega)).mp heq; omega
      have haddr_c8 : 1 + k1 + j = 1 + (k1 + j) := by omega
      conv in regsOwn _ => rw [show cur = { cur with
          sp := spF, x29 := fp, x0 := stateVecPtr, x19 := sretPtr, x8 := bufPtr + 1#64,
          x9 := BitVec.ofNat 64 msgBs.length, x10 := BitVec.ofNat 64 (k1 + j),
          x11 := BitVec.ofNat 64 (7 * j), x12 := BitVec.ofNat 64 (k1 - 1 + j),
          x13 := BitVec.ofNat 64 (min 10 rest2.length), x14 := BitVec.ofNat 64 (msgBs.length - 2),
          x15 := BitVec.ofNat 64 (j + 1), x21 := acc, x22 := epoch } by
        cases cur; dsimp at hsp hx29 hx0 hx19 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx21 hx22
        subst hsp hx29 hx0 hx19 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx21 hx22; rfl]
      sym_step; sym_branch hbr_panic
      · exact absurd (by simpa [beq_iff_eq] using hbr_panic) hne_panic
      · rw [haddr_c8]; sym_steps; rw [← haddr_c8]
        refine reaches_step_byte dqMsg hbs hprefAll (count' := 1 + (k1 + (j + 1))) (by omega) hbnd_bs ?_
        have hbs' : msgBs = (prefAll ++ [b]) ++ vtail := by rw [hbs, List.append_assoc]; rfl
        have hprefAll' : (prefAll ++ [b]).length = 1 + (k1 + (j + 1)) := by
          rw [List.length_append, hprefAll, List.length_singleton]; omega
        let acc' : BitVec 64 := acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * j))
        have hdone : b.getLsbD 7 = false → ∀ curFc : MachineRegs,
            curFc.sp = spF → curFc.x29 = fp → curFc.x0 = stateVecPtr → curFc.x19 = sretPtr →
            curFc.x8 = bufPtr + 1#64 → curFc.x9 = BitVec.ofNat 64 msgBs.length →
            curFc.x10 = BitVec.ofNat 64 (k1 + (j + 1)) → curFc.x21 = acc' → curFc.x22 = epoch →
            curFc.x25.truncate 32 = version.zeroExtend 32 →
            Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0xfc#64)
              (ctx ∗ regsOwn curFc ∗ ptsTo bufPtr dqMsg (prefAll ++ [b]) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (1 + (k1 + (j + 1)))) dqMsg vtail ∗ R_rest) (fun _ => ⌜False⌝) := by
          intro hb7 curFc hspF hx29F hx0F hx19F hx8F hx9F hx10F hx21F hx22F hx25F
          have hok2 := decodeVarint_done_of_bit7_false hinv2 hb7
          rw [hidx_dec] at hok2; injection hok2 with hp; injection hp with hidx_eq hrem_eq
          subst hrem_eq; dsimp only [acc'] at hx21F; rw [← hidx_eq] at hx21F
          conv in regsOwn _ => rw [show curFc = { curFc with
              sp := spF, x29 := fp, x0 := stateVecPtr, x19 := sretPtr, x8 := bufPtr + 1#64,
              x9 := BitVec.ofNat 64 msgBs.length, x10 := BitVec.ofNat 64 (k1 + (j + 1)),
              x21 := idx64, x22 := epoch } by
            cases curFc; dsimp at hspF hx29F hx0F hx19F hx8F hx9F hx10F hx21F hx22F
            subst hspF hx29F hx0F hx19F hx8F hx9F hx10F hx21F hx22F; rfl]
          sym_step; sym_branch hbr_hi32
          · exfalso; rw [lsr32_ubfm_eq, (lsr32_eq_zero_iff idx64).mpr hidx_lt32] at hbr_hi32; simp at hbr_hi32
          · sym_steps to 0x138; sym_bind_regs cur138
            have htot_eq : msgBs.length = 1 + (k1 + (j + 1)) + rem.length := by rw [hbs', List.length_append, hprefAll']
            have hrem_ptr : rem ≠ [] → bufPtr + BitVec.ofNat 64 (1 + (k1 + (j + 1))) ≠ 0#64 ∧
                (bufPtr + BitVec.ofNat 64 (1 + (k1 + (j + 1)))).toNat + rem.length ≤ 2 ^ 64 := by
              intro hne; have hrpos : 1 ≤ rem.length := by cases rem with | nil => exact absurd rfl hne | cons _ _ => simp
              have hadd_nat : (bufPtr + BitVec.ofNat 64 (1 + (k1 + (j + 1)))).toNat = bufPtr.toNat + (1 + (k1 + (j + 1))) := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              exact ⟨fun hz => by have := congrArg BitVec.toNat hz; rw [hadd_nat, BitVec.toNat_ofNat] at this; omega, by omega⟩
            have hk := h138 cur138 (bufPtr + BitVec.ofNat 64 (1 + (k1 + (j + 1)))) (ptsTo bufPtr dqMsg (prefAll ++ [b]))
              rfl rfl rfl rfl rfl rfl hx25F (by dsimp only [cur138])
              (by dsimp only [cur138]; exact mvn_add_rem htot_eq hmsg_lt64) hrem_ptr
            exact Reaches.mono_pre (by sep_perm) hk
        sym_branch hbr_hs
        · have hj_max : j + 1 = min 10 rest2.length := by simp at hbr_hs; omega
          sym_branch hbr_b7
          · exfalso; rw [sxtb_bit31_eq] at hbr_b7
            have herr := decodeVarint_err_of_bit7_true_at_max hr2 hvpref2 hinv2 hbr_b7 hj_max
            rw [herr] at hidx_dec; cases hidx_dec
          · rw [sxtb_bit31_eq] at hbr_b7; sym_bind_regs curFc
            exact hdone hbr_b7 curFc rfl rfl rfl rfl rfl rfl
              (by dsimp only [curFc]; rw [bv64_ofNat_add]; congr 1)
              (by dsimp [curFc, acc']; exact varint_acc_step_eq acc b (by omega)) rfl hx25
        · have hj_lt_max : j + 1 < min 10 rest2.length := by simp at hbr_hs; omega
          sym_steps; sym_branch hbr_loop
          · rw [sxtb_bit31_eq] at hbr_loop; sym_bind_regs curNext
            rw [show 1 + (k1 + (j + 1)) = 1 + k1 + (j + 1) by omega]
            exact ih (j + 1) acc' (prefAll ++ [b]) (vpref2 ++ [b]) vtail curNext
              (by omega) hj_lt_max hbs' (by omega) (by rw [hr2, List.append_assoc]; rfl) (by simp [hvpref2])
              (decodeVarintLoop_step_of_bit7_true_lt hinv2 hbr_loop (by omega))
              rfl rfl rfl rfl rfl rfl
              (by dsimp only [curNext]; rw [bv64_ofNat_add]; congr 1)
              (by dsimp only [curNext]; rw [bv64_ofNat_add]; congr 1)
              (by dsimp only [curNext]; rw [bv64_ofNat_add]; congr 1)
              rfl rfl (by dsimp only [curNext]; rw [bv64_ofNat_add])
              (by dsimp [curNext, acc']; exact varint_acc_step_eq acc b (by omega)) rfl hx25
          · sym_step; rw [sxtb_bit31_eq] at hbr_loop; sym_bind_regs curFc
            exact hdone hbr_loop curFc rfl rfl rfl rfl rfl rfl
              (by dsimp only [curFc]; rw [bv64_ofNat_add]; congr 1)
              (by dsimp [curFc, acc']; exact varint_acc_step_eq acc b (by omega)) rfl hx25

set_option maxHeartbeats 400000 in
/-- Steps `spqrRecvAtom` (`+0x00..+0x138`) through stack probing and message-preamble decoding. -/
theorem recv_panic_to_138 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl) (rb : MachineRegs) (stackNeed : Nat)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msgBs rest1 rest2 : List (BitVec 8))
    (mp : MsgPreamble) (idx64 : BitVec 64) (R_rest : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsn : 0x1380 ≤ stackNeed)
    (hx0 : rb.x0 = stateVecPtr) (hx1 : rb.x1 = msgVecPtr) (hx8 : rb.x8 = sretPtr)
    (_hmsg_nz : msgVecPtr ≠ 0#64) (_hmsg_al : msgVecPtr.toNat % 8 = 0) (hmsg_lt61 : msgBs.length < 2 ^ 61)
    (hms_eq : msgBs = mp.version :: rest1) (hepoch_dec : decode_varint rest1 = .ok (mp.epoch, rest2))
    (hepoch_nz : mp.epoch ≠ 0#64) (hidx_dec : decode_varint rest2 = .ok (idx64, mp.remaining))
    (hidx_lt32 : idx64.toNat < 2 ^ 32)
    (h138 : ∀ (cur : MachineRegs) (remPtr : BitVec 64) (R_frame : SepProp),
      0x1380 ≤ rb.sp.toNat →
      cur.sp = rb.sp - 0x1380#64 → cur.x29 = rb.sp - 0x60#64 →
      cur.x0 = stateVecPtr → cur.x19 = sretPtr →
      cur.x22 = mp.epoch → cur.x21 = idx64 → cur.x25.truncate 32 = mp.version.zeroExtend 32 →
      cur.x24 = remPtr → cur.x23 = BitVec.ofNat 64 mp.remaining.length →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x138#64)
        (ctx ∗ regsOwn cur ∗ StackBelow (rb.sp - 0x1380#64) (stackNeed - 0x1380) ∗
          ptsToUninit (rb.sp - 0x1380#64) 0x1320 ∗ ptsTo remPtr dqMsg mp.remaining ∗
          R_frame ∗ R_rest) (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        SpqrByteVecOwn m.Block msgVecPtr dqMsg msgBs ∗ R_rest) (fun _ => ⌜False⌝) := by
  rw [show stackNeed = 0x1380 + (stackNeed - 0x1380) by omega]
  sym_stack_alloc 0x1380
  sym_steps to 0x28
  let spF := rb.sp - 0x1380#64
  let fp := rb.sp - 0x60#64
  have hprobe_addr : rb.sp - 96#64 - 4096#64 = spF + 800#64 := by
    dsimp [spF]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsp_4912 : (rb.sp - 4992#64) + 4912#64 = rb.sp - 80#64 := by simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsp_808 : (rb.sp - 4992#64) + 808#64 = spF + 808#64 := rfl
  simp only [hprobe_addr, BitVec.add_sub_cancel, hsp_4912, hsp_808, Nat.add_sub_cancel_left]
  sym_bind_regs cur28
  let R_saved : SepProp :=
    ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 80#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
    ptsTo ((rb.sp - 80#64) + 16#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo (((rb.sp - 80#64) + 16#64) + 16#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo ((((rb.sp - 80#64) + 16#64) + 16#64) + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo (((((rb.sp - 80#64) + 16#64) + 16#64) + 16#64) + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
  refine Reaches.mono_pre (by dsimp only [spF, R_saved]; sep_perm :
    _ ⊢ ctx ∗ regsOwn cur28 ∗ StackBelow spF (stackNeed - 0x1380) ∗
      ptsTo (spF + 800#64) .full (leBytes64 0#64) ∗
      (ptsToUninit spF 800 ∗ ptsToUninit (spF + 808#64) 4088 ∗
        SpqrByteVecOwn m.Block msgVecPtr dqMsg msgBs ∗ R_saved ∗ R_rest)) ?_
  refine forget_probe_and_merge spF ?_
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ SpqrByteVecOwn m.Block msgVecPtr dqMsg msgBs ∗
      (ctx ∗ regsOwn cur28 ∗ StackBelow spF (stackNeed - 0x1380) ∗
        ptsToUninit spF 0x1320 ∗ R_saved ∗ R_rest)) ?_
  unfold SpqrByteVecOwn
  simp only [sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
  apply Reaches.exists_left; intro bufPtr; rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hmsg_bnd, hlen_le, hcap_lt, hbuf_nz, hbuf_bnd⟩ => ?_
  have hcap_pos : cap ≠ 0 := by rw [hms_eq] at hlen_le; simp only [List.length_cons] at hlen_le; omega
  simp only [hcap_pos, ↓reduceIte]
  let R_vec : SepProp :=
    ptsToU64 msgVecPtr dqMsg (BitVec.ofNat 64 cap) ∗
    ptsToU64 (msgVecPtr + 8#64) dqMsg bufPtr ∗
    ptsToU64 (msgVecPtr + 16#64) dqMsg (BitVec.ofNat 64 msgBs.length) ∗
    (if dqMsg = .full then
       ptsToUninit (bufPtr + BitVec.ofNat 64 msgBs.length) (cap - msgBs.length) ∗ m.Block bufPtr cap
     else emp)
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ctx ∗ regsOwn cur28 ∗ ptsToU64 msgVecPtr dqMsg (BitVec.ofNat 64 cap) ∗
      ptsToU64 (msgVecPtr + 8#64) dqMsg bufPtr ∗
      ptsToU64 (msgVecPtr + 16#64) dqMsg (BitVec.ofNat 64 msgBs.length) ∗
      ptsTo bufPtr dqMsg msgBs ∗
      ((if dqMsg = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 msgBs.length) (cap - msgBs.length) ∗ m.Block bufPtr cap
        else emp) ∗ StackBelow spF (stackNeed - 0x1380) ∗ ptsToUninit spF 0x1320 ∗ R_saved ∗ R_rest)) ?_
  conv in regsOwn _ => rw [show cur28 = { cur28 with x0 := stateVecPtr, x1 := msgVecPtr, x8 := sretPtr } by
    dsimp [cur28]; rw [hx0, hx1, hx8]]
  sym_steps
  have hmsg_lt64 : msgBs.length < 2 ^ 64 := Nat.lt_trans hmsg_lt61 (by decide)
  have hlen_ms0 : msgBs.length = rest1.length + 1 := by rw [hms_eq, List.length_cons]
  have hbnd_bs : bufPtr.toNat + msgBs.length ≤ 2 ^ 64 := by omega
  have hr1_ne : rest1 ≠ [] := by rintro rfl; cases hepoch_dec
  have hr1_pos : 1 ≤ rest1.length := by cases rest1 with | nil => exact absurd rfl hr1_ne | cons _ _ => simp
  sym_branch hbr_empty
  · exact absurd (by simpa [beq_iff_eq] using hbr_empty) (ofNat64_ne_zero_of_pos (by rw [hms_eq]; simp) hmsg_lt64)
  · sym_step; sym_branch hbr_len1
    · exfalso
      have heq1 := (bv64_ofNat_eq_iff (a := msgBs.length) (b := 1) hmsg_lt64 (by decide)).mp
        (by simpa [beq_iff_eq] using hbr_len1)
      rw [hms_eq, List.length_cons] at heq1; omega
    · have hsplit0 : ptsTo bufPtr dqMsg msgBs = (ptsTo bufPtr dqMsg [mp.version] ∗ ptsTo (bufPtr + 1#64) dqMsg rest1) := by
        rw [hms_eq]; simpa using ptsTo_append (addr := bufPtr) (dq := dqMsg) (bs1 := [mp.version]) (bs2 := rest1) (by simp; omega)
      rw [hsplit0]
      sym_steps to 0x60; sym_bind_regs cur60
      have hx8_sub : BitVec.ofNat 64 msgBs.length - 1#64 = BitVec.ofNat 64 rest1.length := by
        rw [bv64_ofNat_sub (by rw [hms_eq]; simp) hmsg_lt64, hms_eq, List.length_cons]; simp
      let R_tail : SepProp := R_vec ∗ StackBelow spF (stackNeed - 0x1380) ∗ ptsToUninit spF 0x1320 ∗ R_saved ∗ R_rest
      have ha90 : ∀ (k1 : Nat) (pref1All : List (BitVec 8)) (cur90 : MachineRegs),
          1 ≤ k1 → msgBs = pref1All ++ rest2 → pref1All.length = 1 + k1 →
          cur90.sp = spF → cur90.x29 = fp → cur90.x0 = stateVecPtr → cur90.x19 = sretPtr →
          cur90.x8 = bufPtr + 1#64 → cur90.x9 = BitVec.ofNat 64 msgBs.length →
          cur90.x13 = BitVec.ofNat 64 (1 + k1) → cur90.x22 = mp.epoch →
          cur90.x25.truncate 32 = mp.version.zeroExtend 32 →
          Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x90#64)
            (ctx ∗ regsOwn cur90 ∗ ptsTo bufPtr dqMsg pref1All ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (1 + k1)) dqMsg rest2 ∗ R_tail) (fun _ => ⌜False⌝) := by
        intro k1 pref1All cur90 hk1_pos hbs1 hpref1 hsp9 hx29_9 hx0_9 hx19_9 hx8_9 hx9_9 hx13_9 hx22_9 hx25_9
        have hms_len_k1 : msgBs.length = 1 + k1 + rest2.length := by rw [hbs1, List.length_append, hpref1]
        conv in regsOwn _ => rw [show cur90 = { cur90 with
            sp := spF, x29 := fp, x0 := stateVecPtr, x19 := sretPtr, x8 := bufPtr + 1#64,
            x9 := BitVec.ofNat 64 msgBs.length, x13 := BitVec.ofNat 64 (1 + k1), x22 := mp.epoch } by
          cases cur90; dsimp at hsp9 hx29_9 hx0_9 hx19_9 hx8_9 hx9_9 hx13_9 hx22_9
          subst hsp9 hx29_9 hx0_9 hx19_9 hx8_9 hx9_9 hx13_9 hx22_9; rfl]
        sym_branch hbr_ep0
        · exact absurd (by simpa [beq_iff_eq] using hbr_ep0) hepoch_nz
        · sym_step; sym_branch hbr_ls
          · exfalso
            have h1 : BitVec.ofNat 64 msgBs.length ≤ BitVec.ofNat 64 (1 + k1) := by simpa using hbr_ls
            rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
            have hr2_nil : rest2 = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hr2_nil] at hidx_dec; cases hidx_dec
          · have hr2_pos : 1 ≤ rest2.length := by
              have h1 : ¬ (BitVec.ofNat 64 msgBs.length ≤ BitVec.ofNat 64 (1 + k1)) := by simpa using hbr_ls
              rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1; omega
            sym_steps to 0xc0; sym_bind_regs curC0
            have hx14_sub : BitVec.ofNat 64 msgBs.length - BitVec.ofNat 64 (1 + k1) = BitVec.ofNat 64 rest2.length := by
              rw [bv64_ofNat_sub (by omega) hmsg_lt64]; congr 1; omega
            exact recv_panic_loop2 hcode spF fp stateVecPtr sretPtr bufPtr dqMsg msgBs rest2 mp.remaining
              mp.version mp.epoch idx64 k1 R_tail hk1_pos hmsg_lt64 hbnd_bs hms_len_k1 hidx_dec hidx_lt32
              (fun cur138 remPtr R_msg hs1 hx29_1 hx0_1 hx19_1 hx22_1 hx21_1 hx25_1 hx24_1 hx23_1 hrem_ptr =>
                Reaches.mono_pre (by dsimp only [R_tail, spF]; sep_perm)
                  (h138 cur138 remPtr (R_msg ∗ R_vec ∗ R_saved) hsp_bound hs1 hx29_1 hx0_1 hx19_1
                    hx22_1 hx21_1 hx25_1 hx24_1 hx23_1 hrem_ptr))
              (min 10 rest2.length) 0 0#64 pref1All [] rest2 curC0
              (by omega) (by omega) hbs1 (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (by dsimp [curC0]; rw [bv64_ofNat_sub (by omega) (by omega)]; congr 1; omega) rfl
              (by dsimp [curC0]; rw [bv64_ofNat_sub (by omega) (by omega)]; congr 1; omega)
              (by dsimp [curC0]; rw [hx14_sub]; exact csel_lo_min10_eq (by omega))
              (by dsimp [curC0]; rw [bv64_ofNat_sub (by omega) hmsg_lt64])
              rfl rfl rfl hx25_9
      suffices hloop1 : ∀ (fuel i : Nat) (acc : BitVec 64) (prefAll vpref1 vsuff1 : List (BitVec 8)) (cur : MachineRegs),
          min 10 rest1.length - i = fuel → i < min 10 rest1.length →
          msgBs = prefAll ++ vsuff1 → prefAll.length = 1 + i →
          rest1 = vpref1 ++ vsuff1 → vpref1.length = i →
          decodeVarintLoop 0 0#64 rest1 = decodeVarintLoop i acc vsuff1 →
          cur.sp = spF → cur.x29 = fp → cur.x0 = stateVecPtr → cur.x19 = sretPtr →
          cur.x8 = bufPtr + 1#64 → cur.x9 = BitVec.ofNat 64 msgBs.length →
          cur.x10 = BitVec.ofNat 64 (7 * i) → cur.x11 = bufPtr →
          cur.x12 = BitVec.ofNat 64 (min 10 rest1.length) → cur.x14 = BitVec.ofNat 64 (1 + i) →
          cur.x22 = acc → cur.x25.truncate 32 = mp.version.zeroExtend 32 →
          Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x60#64)
            (ctx ∗ regsOwn cur ∗ ptsTo bufPtr dqMsg prefAll ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (1 + i)) dqMsg vsuff1 ∗ R_tail) (fun _ => ⌜False⌝) by
        refine Reaches.mono_pre (by dsimp only [R_tail, R_vec]; sep_perm)
          (hloop1 (min 10 rest1.length) 0 0#64 [mp.version] [] rest1 cur60
            (by omega) (by omega) hms_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by dsimp [cur60]; rw [hx8_sub]; exact csel_lo_min10_eq (by omega)) rfl rfl
            (by dsimp [cur60]; exact trunc32_zext64_u8 mp.version))
      intro fuel; induction fuel with
      | zero => intro i _ _ _ _ _ hfuel hi_lt; exfalso; omega
      | succ fuel ih =>
        intro i acc prefAll vpref1 vsuff1 cur hfuel hi_lt hbs hprefAll hr1 hvpref1 hinv1
          hsp1 hx29_1 hx0_1 hx19_1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx14_1 hx22_1 hx25_1
        cases vsuff1 with
        | nil => exfalso; have : rest1.length = i := by rw [hr1, List.append_nil, hvpref1]
                 omega
        | cons b vtail =>
          have hlen_r1 : rest1.length = i + 1 + vtail.length := by
            have := congrArg List.length hr1; simp [hvpref1] at this; omega
          have hlen_ms1 : msgBs.length = 1 + (i + 1) + vtail.length := by
            have := congrArg List.length hbs; simp [hprefAll] at this; omega
          conv in regsOwn _ => rw [show cur = { cur with
              sp := spF, x29 := fp, x0 := stateVecPtr, x19 := sretPtr, x8 := bufPtr + 1#64,
              x9 := BitVec.ofNat 64 msgBs.length, x10 := BitVec.ofNat 64 (7 * i), x11 := bufPtr,
              x12 := BitVec.ofNat 64 (min 10 rest1.length), x14 := BitVec.ofNat 64 (1 + i), x22 := acc } by
            cases cur; dsimp at hsp1 hx29_1 hx0_1 hx19_1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx14_1 hx22_1
            subst hsp1 hx29_1 hx0_1 hx19_1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx14_1 hx22_1; rfl]
          sym_steps
          refine reaches_step_byte dqMsg hbs hprefAll (count' := 1 + (i + 1)) (by omega) hbnd_bs ?_
          have hbs' : msgBs = (prefAll ++ [b]) ++ vtail := by rw [hbs, List.append_assoc]; rfl
          have hprefAll' : (prefAll ++ [b]).length = 1 + (i + 1) := by
            rw [List.length_append, hprefAll, List.length_singleton]; omega
          let acc' : BitVec 64 := acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i))
          sym_branch hbr_hs
          · have hi_max : i + 1 = min 10 rest1.length := by simp at hbr_hs; omega
            sym_branch hbr_b7
            · exfalso; rw [sxtb_bit31_eq] at hbr_b7
              have herr1 := decodeVarint_err_of_bit7_true_at_max hr1 hvpref1 hinv1 hbr_b7 hi_max
              rw [herr1] at hepoch_dec; cases hepoch_dec
            · rw [sxtb_bit31_eq] at hbr_b7
              have hok1 := decodeVarint_done_of_bit7_false hinv1 hbr_b7
              rw [hepoch_dec] at hok1; injection hok1 with hp; injection hp with hep_eq hr2_eq
              subst hr2_eq; sym_bind_regs cur90
              exact ha90 (i + 1) (prefAll ++ [b]) cur90 (by omega) hbs' hprefAll' rfl rfl rfl rfl rfl rfl
                (by dsimp only [cur90]; rw [bv64_ofNat_add]; congr 1)
                (by dsimp [cur90]; rw [hep_eq]; exact varint_acc_step_eq acc b (by omega)) hx25_1
          · have hi_lt_max : i + 1 < min 10 rest1.length := by simp at hbr_hs; omega
            sym_steps; sym_branch hbr_loop
            · rw [sxtb_bit31_eq] at hbr_loop; sym_bind_regs curNext
              exact ih (i + 1) acc' (prefAll ++ [b]) (vpref1 ++ [b]) vtail curNext
                (by omega) hi_lt_max hbs' hprefAll' (by rw [hr1, List.append_assoc]; rfl) (by simp [hvpref1])
                (decodeVarintLoop_step_of_bit7_true_lt hinv1 hbr_loop (by omega))
                rfl rfl rfl rfl rfl rfl
                (by dsimp only [curNext]; rw [bv64_ofNat_add]; congr 1) rfl rfl
                (by dsimp only [curNext]; rw [bv64_ofNat_add]; congr 1)
                (by dsimp [curNext, acc']; exact varint_acc_step_eq acc b (by omega)) hx25_1
            · sym_step; rw [sxtb_bit31_eq] at hbr_loop
              have hok1 := decodeVarint_done_of_bit7_false hinv1 hbr_loop
              rw [hepoch_dec] at hok1; injection hok1 with hp; injection hp with hep_eq hr2_eq
              subst hr2_eq; sym_bind_regs cur90
              exact ha90 (i + 1) (prefAll ++ [b]) cur90 (by omega) hbs' hprefAll' rfl rfl rfl rfl rfl rfl
                (by dsimp only [cur90]; rw [bv64_ofNat_add]; congr 1)
                (by dsimp [cur90]; rw [hep_eq]; exact varint_acc_step_eq acc b (by omega)) hx25_1

end LibsignalBinary.Proofs.Cli.LinkSpqrPanics1
