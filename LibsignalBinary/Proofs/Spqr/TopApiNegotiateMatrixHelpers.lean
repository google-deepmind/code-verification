/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateLessHelpers

/-!
# SPQR v1.6.0 `spqr::recv` Matrix Pure Reductions & Sub-Joins (`TopApiNegotiateMatrixHelpers`)

Pure `spqrDecodeState` / `recv` branch reductions and machine-code proofs of `+0x394` (empty V0
output) and `+0x318` (equal-version V1 `memcpy` into `+0x604`) for **Export 32** (`spqr::recv`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrixHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem VersionNegotiationPB PqRatchetState V1State Error
  MsgPreamble PqRatchetStatePB SpqrApiResult
  spqrDeps spqrHkdfWith spqrDecodeState
  msgPreamble stateVersion decodeState recv
  pbToPqRatchetState pbToPqRatchetState_pqRatchetStateToPb
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom RecvResultOwn reaches_materialize_4th
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq)
open LibsignalBinary.Proofs.Spqr.InitApiInner (
  split_uninit_zero split_uninit_off simd_stepN
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvBranchCost recvPhysNeed recvSlotsNeed
  cst16_offb0_w128_eq pack_recvResult_ok_empty
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv RecvRelocFacts OptVnWordOwn PreSlotOwn
  optVnWord_to_pb recvV1Post recvV1PhysNeed recvV1SlotsNeed
  RecvAt3a8 RecvAt604
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase (
  reaches_spF_props spF_off_ok spF_self_ok reaches_with_pers_3rd
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail (
  recvFrameSavedOwn_eq pack_recvFrameSavedOwn
  reaches_reloc_any reaches_entails_4th reaches_forget_4th
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateLessHelpers (
  reaches_drop_any reaches_materialize_3rd
)
open LibsignalBinary.Generated.Spqr (cst16_offb0Atom)

/-! ## 1. Pure `spqrDecodeState` & Version-Matrix Reductions -/

theorem spqrDecodeState_eq_map (F : ShaCompress) (K : MlKem) (bs : List (BitVec 8)) :
    spqrDecodeState bs = pbToPqRatchetState <$> decodeState (spqrDeps F K) bs := by
  unfold spqrDecodeState CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState
    decodeState spqrDeps
  dsimp only
  by_cases he : bs.isEmpty
  · simp [he, Functor.map, Except.map, pbToPqRatchetState]
  · simp only [he]
    change (match CryptoVerification.LibsignalSpqrV1.Proto.decodeState bs with
      | Except.ok st => Except.ok st
      | Except.error _ => Except.error Error.stateDecode) = _
    cases CryptoVerification.LibsignalSpqrV1.Proto.decodeState bs with
    | error _ => rfl
    | ok st => simp [Functor.map, Except.map, pbToPqRatchetState_pqRatchetStateToPb]

theorem decodeCost_le_recvPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    (hmp : msgPreamble msgBs = .ok mp) :
    d.decodePhys stateBs ≤ recvPhysNeed d stateBs msgBs := by
  unfold recvPhysNeed recvBranchCost; rw [hmp]; exact Nat.le_add_right _ _

theorem decodeCost_le_recvSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    (hmp : msgPreamble msgBs = .ok mp) :
    d.decodeSlots stateBs ≤ recvSlotsNeed d stateBs msgBs := by
  unfold recvSlotsNeed recvBranchCost; rw [hmp]; exact Nat.le_add_right _ _

theorem recv_eq_dec_err (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {err : Error}
    (hmp : msgPreamble msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) stateBs = .error err) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .error (.err err) := by
  unfold recv; rw [hmp, hdec]; rfl

theorem recvPhysNeed_eq_dec_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {err : Error}
    (hmp : msgPreamble msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) stateBs = .error err) :
    recvPhysNeed d stateBs msgBs = d.decodePhys stateBs := by
  unfold recvPhysNeed recvBranchCost; rw [hmp, hdec]; dsimp only; omega

theorem recvSlotsNeed_eq_dec_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {err : Error}
    (hmp : msgPreamble msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) stateBs = .error err) :
    recvSlotsNeed d stateBs msgBs = d.decodeSlots stateBs := by
  unfold recvSlotsNeed recvBranchCost; rw [hmp, hdec]; dsimp only; omega

theorem recv_eq_minVer_vn (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hmin : mp.version < vn.minVersion.truncate 8) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .error (.err .minimumVersion) := by
  unfold recv; rw [hmp]; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hdec]; dsimp only; rw [hvn]; simp [hmin]

theorem recvCost_eq_minVer_vn (F : ShaCompress) (K : MlKem)
    (decodeCost encCost initInnerCost msgDeserCost statesFromPbCost statesRecvCost
     statesIntoPbCost chainFromPbCost chainNewCost chainFromCost chainIntoPbCost
     chainAddEpochCost chainRecvKeyCost)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hmin : mp.version < vn.minVersion.truncate 8) :
    recvBranchCost F K decodeCost encCost initInnerCost msgDeserCost statesFromPbCost
      statesRecvCost statesIntoPbCost chainFromPbCost chainNewCost chainFromCost
      chainIntoPbCost chainAddEpochCost chainRecvKeyCost stateBs msgBs = decodeCost stateBs := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; rw [hvn]; simp [hmin]

theorem recv_eq_v0_vn (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hinner : pre.inner = none) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .ok { state := [], key := none } := by
  unfold recv; rw [hmp]; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]
  simp [hmin, CryptoVerification.LibsignalSpqrV1.Version.toU8]

theorem recvCost_eq_v0_vn (F : ShaCompress) (K : MlKem)
    (decodeCost encCost initInnerCost msgDeserCost statesFromPbCost statesRecvCost
     statesIntoPbCost chainFromPbCost chainNewCost chainFromCost chainIntoPbCost
     chainAddEpochCost chainRecvKeyCost)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hinner : pre.inner = none) :
    recvBranchCost F K decodeCost encCost initInnerCost msgDeserCost statesFromPbCost
      statesRecvCost statesIntoPbCost chainFromPbCost chainNewCost chainFromCost
      chainIntoPbCost chainAddEpochCost chainRecvKeyCost stateBs msgBs = decodeCost stateBs := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]
  simp [hmin, CryptoVerification.LibsignalSpqrV1.Version.toU8]

theorem recv_eq_v0_novn (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {pre : PqRatchetStatePB V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = none) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .ok { state := [], key := none } := by
  unfold recv; rw [hmp]; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]
  simp [CryptoVerification.LibsignalSpqrV1.Version.toU8]

theorem recvCost_eq_v0_novn (F : ShaCompress) (K : MlKem)
    (decodeCost encCost initInnerCost msgDeserCost statesFromPbCost statesRecvCost
     statesIntoPbCost chainFromPbCost chainNewCost chainFromCost chainIntoPbCost
     chainAddEpochCost chainRecvKeyCost)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {pre : PqRatchetStatePB V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = none) :
    recvBranchCost F K decodeCost encCost initInnerCost msgDeserCost statesFromPbCost
      statesRecvCost statesIntoPbCost chainFromPbCost chainNewCost chainFromCost
      chainIntoPbCost chainAddEpochCost chainRecvKeyCost stateBs msgBs = decodeCost stateBs := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]
  simp [CryptoVerification.LibsignalSpqrV1.Version.toU8]

theorem recv_eq_minVer_novn (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = some pb) (hv0 : mp.version = 0#8) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .error (.err .minimumVersion) := by
  unfold recv; rw [hmp]; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn, hv0]
  rfl

theorem recvCost_eq_minVer_novn (F : ShaCompress) (K : MlKem)
    (decodeCost encCost initInnerCost msgDeserCost statesFromPbCost statesRecvCost
     statesIntoPbCost chainFromPbCost chainNewCost chainFromCost chainIntoPbCost
     chainAddEpochCost chainRecvKeyCost)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = some pb) (hv0 : mp.version = 0#8) :
    recvBranchCost F K decodeCost encCost initInnerCost msgDeserCost statesFromPbCost
      statesRecvCost statesIntoPbCost chainFromPbCost chainNewCost chainFromCost
      chainIntoPbCost chainAddEpochCost chainRecvKeyCost stateBs msgBs = decodeCost stateBs := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn, hv0]
  dsimp only [CryptoVerification.LibsignalSpqrV1.Version.toU8]; simp

theorem recv_eq_mismatch_novn (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = some pb) (hgt : mp.version > 1#8) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .error (.err .versionMismatch) := by
  have hnot_lt : ¬ (mp.version < 1#8) := by
    change 1#8 < mp.version at hgt; rw [BitVec.lt_def] at hgt ⊢; omega
  have hne : (mp.version != 1#8) = true := by
    rw [bne_iff_ne]; intro heq; rw [heq] at hgt; simp at hgt
  unfold recv; rw [hmp]; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]
  dsimp only [CryptoVerification.LibsignalSpqrV1.Version.toU8]
  simp [hnot_lt, hne]

theorem recvCost_eq_mismatch_novn (F : ShaCompress) (K : MlKem)
    (decodeCost encCost initInnerCost msgDeserCost statesFromPbCost statesRecvCost
     statesIntoPbCost chainFromPbCost chainNewCost chainFromCost chainIntoPbCost
     chainAddEpochCost chainRecvKeyCost)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = some pb) (hgt : mp.version > 1#8) :
    recvBranchCost F K decodeCost encCost initInnerCost msgDeserCost statesFromPbCost
      statesRecvCost statesIntoPbCost chainFromPbCost chainNewCost chainFromCost
      chainIntoPbCost chainAddEpochCost chainRecvKeyCost stateBs msgBs = decodeCost stateBs := by
  have hnot_lt : ¬ (mp.version < 1#8) := by
    change 1#8 < mp.version at hgt; rw [BitVec.lt_def] at hgt ⊢; omega
  have hne : (mp.version != 1#8) = true := by
    rw [bne_iff_ne]; intro heq; rw [heq] at hgt; simp at hgt
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]
  dsimp only [CryptoVerification.LibsignalSpqrV1.Version.toU8]
  simp [hnot_lt, hne]

theorem recv_eq_v1_eq (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hinner : pre.inner = some pb) (hv1 : mp.version = 1#8)
    (hmin_ok : ∀ vn, pre.versionNegotiation = some vn → ¬ (1#8 < vn.minVersion.truncate 8)) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = recvV1Post F K mp pre := by
  unfold recv recvV1Post; rw [hmp]
  dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hdec]; dsimp only; unfold stateVersion; rw [hinner, hv1]
  dsimp only [CryptoVerification.LibsignalSpqrV1.Version.toU8]
  have hnlt11 : ¬ (1#8 < 1#8) := by decide
  have hn10 : (1#8 == 0#8) = false := rfl
  have heq11 : (1#8 == 1#8) = true := rfl
  have hne11 : (1#8 != 1#8) = false := rfl
  cases hvn : pre.versionNegotiation with
  | none =>
    simp only [hnlt11, hn10, heq11, hne11, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases (spqrDeps F K).msgDeserialize mp.epoch mp.remaining with
    | error _ => rfl
    | ok sckaMsg =>
      dsimp only
      cases (spqrDeps F K).statesFromPb pb with
      | error _ => rfl
      | ok st0 =>
        dsimp only
        cases (spqrDeps F K).statesRecv st0 sckaMsg with
        | error _ => rfl
        | ok p =>
          rcases p with ⟨key, st1⟩; dsimp only
          by_cases he0 : (mp.epoch == 0#64) = true
          · simp only [he0, ↓reduceIte]
          · simp only [he0, Bool.false_eq_true, ↓reduceIte]
            cases CryptoVerification.LibsignalSpqrV1.chainFrom (spqrHkdfWith F) pre.chain none with
            | error _ => rfl
            | ok ch0 =>
              dsimp only
              cases key with
              | none =>
                cases ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index <;> rfl
              | some es =>
                dsimp only [SpqrApiResult.ofChainPanic]
  | some vn =>
    have hnlt := hmin_ok vn hvn
    simp only [hnlt, hnlt11, hn10, heq11, hne11, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases (spqrDeps F K).msgDeserialize mp.epoch mp.remaining with
    | error _ => rfl
    | ok sckaMsg =>
      dsimp only
      cases (spqrDeps F K).statesFromPb pb with
      | error _ => rfl
      | ok st0 =>
        dsimp only
        cases (spqrDeps F K).statesRecv st0 sckaMsg with
        | error _ => rfl
        | ok p =>
          rcases p with ⟨key, st1⟩; dsimp only
          by_cases he0 : (mp.epoch == 0#64) = true
          · simp only [he0, ↓reduceIte]
          · simp only [he0, Bool.false_eq_true, ↓reduceIte]
            cases CryptoVerification.LibsignalSpqrV1.chainFrom (spqrHkdfWith F) pre.chain (some vn) with
            | error _ => rfl
            | ok ch0 =>
              dsimp only
              cases key with
              | none =>
                cases ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index <;> rfl
              | some es =>
                dsimp only [SpqrApiResult.ofChainPanic]

theorem recvPhysNeed_eq_v1_eq {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hinner : pre.inner = some pb) (hv1 : mp.version = 1#8)
    (hmin_ok : ∀ vn, pre.versionNegotiation = some vn → ¬ (1#8 < vn.minVersion.truncate 8)) :
    recvPhysNeed d stateBs msgBs = d.decodePhys stateBs + recvV1PhysNeed d mp pre := by
  unfold recvPhysNeed recvBranchCost recvV1PhysNeed; rw [hmp, hdec]; dsimp only
  unfold stateVersion; rw [hinner, hv1]
  dsimp only [CryptoVerification.LibsignalSpqrV1.Version.toU8]
  cases hvn : pre.versionNegotiation with
  | none =>
    have hnlt : ¬ (1#8 < 1#8) := by decide
    have hn10 : (1#8 == 0#8) = false := rfl
    have heq11 : (1#8 == 1#8) = true := rfl
    have hne11 : (1#8 != 1#8) = false := rfl
    simp only [hnlt, hn10, heq11, hne11, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | some vn =>
    have hnlt := hmin_ok vn hvn
    have hnlt11 : ¬ (1#8 < 1#8) := by decide
    have hn10 : (1#8 == 0#8) = false := rfl
    have heq11 : (1#8 == 1#8) = true := rfl
    have hne11 : (1#8 != 1#8) = false := rfl
    simp only [hnlt, hnlt11, hn10, heq11, hne11, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem recvSlotsNeed_eq_v1_eq {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hinner : pre.inner = some pb) (hv1 : mp.version = 1#8)
    (hmin_ok : ∀ vn, pre.versionNegotiation = some vn → ¬ (1#8 < vn.minVersion.truncate 8)) :
    recvSlotsNeed d stateBs msgBs = d.decodeSlots stateBs + recvV1SlotsNeed d mp pre := by
  unfold recvSlotsNeed recvBranchCost recvV1SlotsNeed; rw [hmp, hdec]; dsimp only
  unfold stateVersion; rw [hinner, hv1]
  dsimp only [CryptoVerification.LibsignalSpqrV1.Version.toU8]
  cases hvn : pre.versionNegotiation with
  | none =>
    have hnlt : ¬ (1#8 < 1#8) := by decide
    have hn10 : (1#8 == 0#8) = false := rfl
    have heq11 : (1#8 == 1#8) = true := rfl
    have hne11 : (1#8 != 1#8) = false := rfl
    simp only [hnlt, hn10, heq11, hne11, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | some vn =>
    have hnlt := hmin_ok vn hvn
    have hnlt11 : ¬ (1#8 < 1#8) := by decide
    have hn10 : (1#8 == 0#8) = false := rfl
    have heq11 : (1#8 == 1#8) = true := rfl
    have hne11 : (1#8 != 1#8) = false := rfl
    simp only [hnlt, hnlt11, hn10, heq11, hne11, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem reaches_pull_pure_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (P : Prop) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ ⌜P⌝ ∗ R) (hk : P → Reaches onExit pc R post) :
    Reaches onExit pc S post :=
  Reaches.mono_pre hperm (Reaches.pure_left hk)

theorem reaches_front3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (A B C : SepProp) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ A ∗ B ∗ C ∗ R) (hk : Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc S post :=
  Reaches.mono_pre hperm hk

theorem reaches_front4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (A B C D : SepProp) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ A ∗ B ∗ C ∗ D ∗ R) (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ R) post) :
    Reaches onExit pc S post :=
  Reaches.mono_pre hperm hk

theorem reaches_materialize_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C Tail R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ Tail) post :=
  Reaches.mono_pre (by rw [← sepConj_assoc, ← sepConj_assoc]; exact sepConj_mono_right _ hperm)
    (by simp only [sepConj_assoc]; exact reaches_materialize_4th addr len hk)

theorem bv8_trichotomy (v : BitVec 8) : v = 0#8 ∨ v = 1#8 ∨ v > 1#8 := by
  by_cases h0 : v = 0#8
  · exact Or.inl h0
  · by_cases h1 : v = 1#8
    · exact Or.inr (Or.inl h1)
    · right; right; change 1#8 < v; rw [BitVec.lt_def]
      have hz : v.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      have ho : v.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
      change 1 < v.toNat; omega

theorem sle_one_of_pos_lt63 {cap : Nat} (hpos : 1 ≤ cap) (hlt : cap < 2 ^ 63) :
    BitVec.sle 1#64 (BitVec.ofNat 64 cap) = true := by
  rw [BitVec.sle_iff_toInt_le]
  have htn : (BitVec.ofNat 64 cap).toInt = (cap : Int) := by
    unfold BitVec.toInt
    have h : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h]; split <;> omega
  have h1 : (1#64 : BitVec 64).toInt = 1 := rfl
  omega

theorem ofNat64_ne_zero_of_lt63 {cap : Nat} (hpos : 1 ≤ cap) (hlt : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap ≠ 0#64 := by
  intro hz
  have hto : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hz] at hto; simp at hto; omega

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvFrameSavedOwn RecvResultOwn recv
  recvV1Post recvV1PhysNeed recvV1SlotsNeed V1StatePBOwn OptPqRatchetInnerPBOwn

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 2. `+0x394`: Empty V0 Output Path (`-> +0x3a8`) -/

set_option maxHeartbeats 400000 in
theorem recv_at_394_empty {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h3a8 : ∀ cur preVn preChain preInner pa sa, RecvAt3a8 e cur preVn preChain preInner pa sa)
    (cur : MachineRegs) (pre : PqRatchetStatePB V1State) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx19 : cur.x19 = e.sretPtr)
    (hx26 : cur.x26 = nicheMinus3Word ↔ pre.inner.map PqRatchetState.Inner.v1 = none)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      .ok { state := [], key := none })
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x394#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        OptVnWordOwn m.Block e.spF cur.x20 pre.versionNegotiation ∗
        OptChainPBOwn m.Block (e.spF + 0x30#64) .full pre.chain ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (pre.inner.map PqRatchetState.Inner.v1) ∗
        ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode; have hsret_nz := e.hsret_nz; have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  refine reaches_with_pers_3rd
    (Entails.trans e.hro_b0 (roDataAtomLoaded_bounds cst16_offb0Atom pl)) ?_
  refine reaches_pull_pure_any
    ((pl.atomAddr cst16_offb0Atom.id).toNat % (cst16_offb0Atom.align.max 1) = 0 ∧
      (pl.atomAddr cst16_offb0Atom.id).toNat + cst16_offb0Atom.size ≤ 2 ^ 48)
    (by sep_frame; exact Entails.rfl) fun ⟨hro_al_raw, hro_bnd48⟩ => ?_
  have hro_al : (pl.atomAddr cst16_offb0Atom.id).toNat % 16 = 0 := hro_al_raw
  have hro_bnd : (pl.atomAddr cst16_offb0Atom.id).toNat + 16 ≤ 2 ^ 64 := by
    have : cst16_offb0Atom.size = 16 := rfl; omega
  rw [split_uninit_zero e.sretPtr 0x10#64 16 32 0x30,
      split_uninit_off e.sretPtr 0x10#64 0x20#64 16 16 32]
  refine reaches_materialize_3rd (e.sretPtr + 0x20#64) 16
    (by sep_frame; exact Entails.rfl) fun keyTail hkeyTail => ?_
  refine reaches_with_pers_3rd
    (Entails.trans e.hro_b0 (roDataAtomLoaded_noRelocs (atom := cst16_offb0Atom) (pl := pl))) ?_
  let cur1 : MachineRegs := { cur with sp := e.spF, x19 := e.sretPtr }
  have hcur_rw : cur = cur1 := by
    dsimp only [cur1]; cases cur; dsimp only at hsp hx19; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hcur_rw]
  dsimp only [cur1]; try simp only [sepConj_assoc]
  sym_steps to 0x3a8
  refine reaches_drop_any
    (ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes)
    (by sep_frame; exact Entails.rfl) ?_
  try rw [cst16_offb0_w128_eq]
  have hb0_eq : cst16_offb0Atom.bytes = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
  try rw [hb0_eq]
  have hz1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  try rw [hz1]
  have hpack := pack_recvResult_ok_empty m.Block e.sretPtr keyTail e.hsret_bnd hkeyTail
  rw [← hrecv_eq] at hpack
  sep_rw [hpack]
  sym_bind_regs rbCur
  have hs_cur : SimdD8To15Eq e.rb rbCur :=
    ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
     hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
  have h3a8_call := h3a8 rbCur pre.versionNegotiation pre.chain
    (pre.inner.map PqRatchetState.Inner.v1) pa sa rfl hs_cur hx26 hpa hsa
  have hx20_eq : rbCur.x20 = cur.x20 := rfl; rw [hx20_eq] at h3a8_call
  refine Reaches.mono_pre ?_ h3a8_call
  sep_cancel

/-! ## 3. `+0x318`: Equal-Version V1 `memcpy` (`-> +0x604`) -/

set_option maxHeartbeats 400000 in
theorem recv_at_318_eq_ver {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h604 : ∀ cur mp remPtr msgRest dropPre preVn preInner statePb pb pa sa,
      RecvAt604 e cur mp remPtr msgRest dropPre preVn preInner statePb pb pa sa)
    (cur : MachineRegs) (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp)
    (pre : PqRatchetStatePB V1State) (pb : V1State) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp) (hx19 : cur.x19 = e.sretPtr)
    (hx27 : cur.x27 = e.spF + 0x790#64) (hx22 : cur.x22 = mp.epoch)
    (hx21 : cur.x21.truncate 32 = mp.index) (hx24 : cur.x24 = remPtr)
    (hx23 : cur.x23 = BitVec.ofNat 64 mp.remaining.length)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hrem_lt : mp.remaining.length < 2 ^ 61)
    (hrem_ptr : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hrepack_msg : (ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs)
    (hinner : pre.inner = some pb)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp pre)
    (hphys_eq : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs + recvV1PhysNeed d mp pre)
    (hslots_eq : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs + recvV1SlotsNeed d mp pre)
    (hpa_max : pa ≤ MAX_MALLOC_REQ)
    (hpa_dec : e.physAvail - d.decodePhys e.stateBs ≤ pa)
    (hsa_dec : e.slotsAvail - d.decodeSlots e.stateBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x318#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        OptVnWordOwn m.Block e.spF cur.x20 pre.versionNegotiation ∗
        OptChainPBOwn m.Block (e.spF + 0x30#64) .full pre.chain ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb)) ∗
        ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode; have hven_324 := e.hpl.ven_0x324
  have hphys_tot := e.hphys; have hslots_tot := e.hslots
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  have hsp0_bnd := (spF_self_ok 0x160 h16 hal hbnd).2.2
  have h160_bnd := (spF_off_ok 0x160 0x160 h16 hal hbnd).2.2
  have h1e0_bnd := (spF_off_ok 0x1e0 0xe0 h16 hal hbnd).2.2
  have hpack_pq :
      (OptVnWordOwn m.Block e.spF cur.x20 pre.versionNegotiation ∗
       OptChainPBOwn m.Block (e.spF + 0x30#64) .full pre.chain ∗
       OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb))) ⊢
      PqRatchetStatePBOwn m.Block e.spF .full (pbToPqRatchetState pre) := by
    unfold PqRatchetStatePBOwn pbToPqRatchetState; rw [hinner]; dsimp only
    refine pure_sepConj_intro_left hsp0_bnd ?_
    exact sepConj_mono_left _ (optVnWord_to_pb m.Block e.spF cur.x20 pre.versionNegotiation)
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_pq ?_
  refine reaches_reloc_any (by sep_frame; exact Entails.rfl)
    (hrel.reloc_pq_pb (pbToPqRatchetState pre)) hsp0_bnd fun pqBs Hpq hpq_len hpq_rec => ?_
  rw [split_uninit_off e.spF 0x160#64 0x2c0#64 0x160 0x1060 0x11c0, recvFrameSavedOwn_eq]
  let cur1 : MachineRegs := { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr, x27 := e.spF + 0x790#64 }
  have hcur_rw : cur = cur1 := by
    dsimp only [cur1]; cases cur; dsimp only at hsp hx29 hx19 hx27; subst hsp hx29 hx19 hx27; rfl
  conv in regsOwn _ => rw [hcur_rw]
  refine reaches_front3 emp (regsOwn cur1) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
    (by sep_frame; exact Entails.rfl) ?_
  rw [emp_sepConj]
  dsimp only [cur1, RecvEnv.spF] at hal hsp0_bnd h160_bnd h1e0_bnd hpq_rec ⊢
  try simp only [sepConj_assoc]
  sym_steps
  have hz352 : BitVec.zeroExtend 64 (BitVec.truncate 32 352#64) = 352#64 := rfl
  try simp only [hz352]
  have hlen_mc : pqBs.length = (352#64 : BitVec 64).toNat := hpq_len
  have hmc_call := d.memcpy_ok .full pqBs
  sym_call hmc_call
  have hs1 := simd_stepN (by assumption) hsimd
  refine reaches_forget_4th (e.rb.sp - 0x1380#64) 0x160 (by sep_frame; exact Entails.rfl) ?_ (hlen := hpq_len)
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (hpq_rec _ h160_bnd) ?_
  unfold PqRatchetStatePBOwn pbToPqRatchetState; rw [hinner]; dsimp only [Option.map]
  refine reaches_pull_pure_any (((e.rb.sp - 0x1380#64) + 0x160#64).toNat + 0x160 ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl) fun _ => ?_
  have ha190 : ((e.rb.sp - 0x1380#64) + 0x160#64) + 0x30#64 = (e.rb.sp - 0x1380#64) + 0x190#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha1e0 : ((e.rb.sp - 0x1380#64) + 0x160#64) + 0x80#64 = (e.rb.sp - 0x1380#64) + 0x1e0#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha190, ha1e0]
  sym_bind_regs rPostMc
  refine reaches_front4 emp (regsOwn rPostMc) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
    (OptPqRatchetInnerPBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x1e0#64) .full (some (.v1 pb)))
    (by sep_frame; exact Entails.rfl) ?_
  refine hrel.inner_word0 h1e0_bnd fun w8_0 bs216 Hin hbs216 hw8_iff _ hrec_in => ?_
  rw [emp_sepConj]
  have hw8_ne : w8_0 ≠ nicheMinus3Word := fun hz => by cases hw8_iff.mp hz
  have hw8_add : w8_0 + 3#64 ≠ 0#64 := by unfold nicheMinus3Word at hw8_ne; intro hz; apply hw8_ne; bv_omega
  have hw8_bne : (w8_0 + 3#64 != 0#64) = true := bne_iff_ne.mpr hw8_add
  unfold ptsToU64; try simp only [sepConj_assoc]
  sym_steps to 0x604
  have hrec_pb :
      (ptsTo ((e.rb.sp - 0x1380#64) + 0x1e0#64) .full (leBytes64 w8_0) ∗
       ptsTo (((e.rb.sp - 0x1380#64) + 0x1e0#64) + 8#64) .full bs216 ∗ Hin) ⊢
      V1StatePBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x1e0#64) .full pb := by
    have h := hrec_in _ h1e0_bnd
    unfold OptPqRatchetInnerPBOwn at h
    exact h
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hrec_pb ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
  sym_bind_regs rbCur
  have hs_cur : SimdD8To15Eq e.rb rbCur :=
    ⟨hs1.d8_eq, hs1.d9_eq, hs1.d10_eq, hs1.d11_eq, hs1.d12_eq, hs1.d13_eq, hs1.d14_eq, hs1.d15_eq⟩
  have h604_call := h604 rbCur mp remPtr msgRest false pre.versionNegotiation (some (.v1 pb)) pre pb pa sa
    rfl rfl rfl rfl hx22 hx21 hx24 hx23 rfl hs_cur hrem_lt hrem_ptr hinner hrecv_eq
    (by omega) (by omega) (by omega) (by omega) hpa_max hrepack_msg
  simp only [PreSlotOwn, Bool.false_eq_true, ↓reduceIte, RecvEnv.spF] at h604_call
  have h1060 : 0x1320 - 0x2c0 = 0x1060 := rfl
  rw [h1060] at h604_call
  refine Reaches.mono_pre ?_ h604_call
  sep_cancel

end LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrixHelpers
