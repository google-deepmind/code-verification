/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiVDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
import LibsignalBinary.Proofs.Spqr.TopApiVDecV1
import LibsignalBinary.Proofs.Spqr.TopApiReloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Pure
import LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Helpers
import LibsignalBinary.Proofs.SpqrV1.Top.StateSize
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5TopRecvDecomp

/-!
# SPQR v1.6.0 `spqr::recv` VDec Decode & Version-Negotiation Proof (`TopApiVDecNegotiate`)

Verifies `B17`, `B19..B34`, `B52..B61`, `B72..B74`, `B76..B78`, `B80..B81`, `B101..B102` of
`GeneratedLean.VDec.SpqrV5TopRecvDecomp.spqrTopRecv_l2` (`decode_state`, version-negotiation matrix,
`Ordering::Less` downgrade arm, and `Ordering::Greater` chain-only arm), connecting
`TopApiVDecPreamble.preamble_b0` at `B17` to `TopApiVDecV1.v1_b62` at `B62` and `TopApiVDecCleanup`
at all early exits in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Qp Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_sepConj bupd_mono
  sepImp_mp_symm
)
open AtomSep.Pure (
  leBytes64_length leBytes128_length
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
  word64OfBytesLE_leBytes64 word128OfBytesLE_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction Epoch EpochSecret MsgPreamble ChainParamsPB ChainPB Chain
  VersionNegotiationPB PqRatchetState PqRatchetStatePB V1State Error SpqrApiResult
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith msgPreamble decodeState
  stateVersion initInner chainFrom recv pbToPqRatchetState
  pbToPqRatchetState_pqRatchetStateToPb
)
open CryptoVerification.SpqrV1.Top.StateSize (
  rawPqState optRaw rawVN decodeState_spqrDeps_raw_le
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState spqrDecodeState)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn OptChainParamsPBOwn
  ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  ChainOwn ChainResultOwn ByteVecResultOwn SpqrErrorOwn spqrErrorTag
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn
  PqRatchetStatePBOwn PqRatchetStateResultOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  spqrDecodeStateSpec pqRatchetEncodeToVecSpec
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (RecvResultOwn spqrInitInnerSpec)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  OptVnRefOwn ChainRecvKeyPostOwn
  chainFromPbSpec chainNewSpec chainFromSpec chainIntoPbCallSpec chainRecvKeySpec
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvBranchCost recvPhysNeed recvSlotsNeed recvV1CoreCost
  opt_req_le_max_of_phys_avail recv_encode_len_lt
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  OptVnWordOwn optVnPB_to_word optVnWord_to_pb recvV1Post recvV1PhysNeed recvV1SlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (optPqInner_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (pack_recvResult_ok_full)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (chainOwn_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiV1Helpers (
  OptVnHalfResidualOwn optVnWordOwn_split_ref optVnWordOwn_rejoin_ref
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  TopApiVDecEnv TopApiWP TopApiReaches topApiProg topApiExt
  topApiExt_symAddr_11 topApiExt_decodeState topApiExt_memcpy
  topApiExt_chainFromPb topApiExt_chainRecvKey topApiExt_dropChain
  topApiExt_initInner topApiExt_chainFrom topApiExt_chainIntoPb
  topApiExt_encodeToVec topApiExt_dropPqState topApiExt_chainNew
  uninit_split uninit_merge uninit_split_off uninit_merge_off exit_b51 exit_b51_bupd
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (
  PreResidualOwn add3_beq_zero_iff add1_beq_zero_iff forget_u64
  pack_sret_err_16_8 spqrError_split_16_8
  cleanup_b18 cleanup_b43_or_b44 cleanup_b42 cleanup_b40 cleanup_b35 cleanup_b79 cleanup_b87
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble (frameNoMsg)
open LibsignalBinary.Proofs.Spqr.TopApiVDecV1 (v1_b62)
open ProofLib.V4 (Val BlockId V4Block wpBlockTerm wpOps wpTerm)
open ProofLib.Core.V5 (progArch)
open ProofLib.Arm64.V4 (arm64V4Arch)
open GeneratedLean.VDec.SpqrV5TopRecvDecomp (spqrTopRecv_l1 spqrTopRecv_l2)

/-! ## 1. Pure Negotiation Reductions & Byte-Splitting Helpers -/

theorem spqrDecodeState_eq_map (F : ShaCompress) (K : MlKem) (bs : List (BitVec 8)) :
    spqrDecodeState bs = pbToPqRatchetState <$> decodeState (spqrDeps F K) bs := by
  unfold spqrDecodeState decodeState spqrDeps
  dsimp only
  by_cases he : bs.isEmpty
  · simp [he, Functor.map, Except.map, pbToPqRatchetState]
  · simp only [he]
    change (match CryptoVerification.LibsignalSpqrV1.Proto.decodeState bs with
      | Except.ok st => Except.ok st | Except.error _ => Except.error Error.stateDecode) = _
    cases CryptoVerification.LibsignalSpqrV1.Proto.decodeState bs with
    | error _ => rfl
    | ok st => simp [Functor.map, Except.map, pbToPqRatchetState_pqRatchetStateToPb]

private theorem decodeCost_le_recvPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} (hmp : msgPreamble msgBs = .ok mp) :
    d.decodePhys stateBs ≤ recvPhysNeed d stateBs msgBs := by
  unfold recvPhysNeed recvBranchCost; rw [hmp]; exact Nat.le_add_right _ _

private theorem decodeCost_le_recvSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} (hmp : msgPreamble msgBs = .ok mp) :
    d.decodeSlots stateBs ≤ recvSlotsNeed d stateBs msgBs := by
  unfold recvSlotsNeed recvBranchCost; rw [hmp]; exact Nat.le_add_right _ _

private theorem recv_eq_dec_err (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {err : Error}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .error err) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .error (.err err) := by
  unfold recv; rw [hmp, hdec]; rfl

private theorem recvCost_eq_dec_err (F : ShaCompress) (K : MlKem)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {err : Error}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .error err) :
    recvBranchCost F K c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 stateBs msgBs = c1 stateBs := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; omega

private theorem recv_eq_minVer_vn (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hmin : mp.version < vn.minVersion.truncate 8) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .error (.err .minimumVersion) := by
  unfold recv; rw [hmp]; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hdec]; dsimp only; rw [hvn]; simp [hmin]

private theorem recvCost_eq_minVer_vn (F : ShaCompress) (K : MlKem)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hmin : mp.version < vn.minVersion.truncate 8) :
    recvBranchCost F K c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 stateBs msgBs = c1 stateBs := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; rw [hvn]; simp [hmin]

private theorem recv_eq_v0_vn (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hinner : pre.inner = none) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .ok { state := [], key := none } := by
  unfold recv; rw [hmp]; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]
  simp [hmin, Version.toU8]

private theorem recvCost_eq_v0_vn (F : ShaCompress) (K : MlKem)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hinner : pre.inner = none) :
    recvBranchCost F K c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 stateBs msgBs = c1 stateBs := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]
  simp [hmin, Version.toU8]

private theorem recv_eq_v0_novn (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {pre : PqRatchetStatePB V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = none) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .ok { state := [], key := none } := by
  unfold recv; rw [hmp]; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]; simp [Version.toU8]

private theorem recvCost_eq_v0_novn (F : ShaCompress) (K : MlKem)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {pre : PqRatchetStatePB V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = none) :
    recvBranchCost F K c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 stateBs msgBs = c1 stateBs := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]
  simp [Version.toU8]

private theorem recv_eq_minVer_novn (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = some pb) (hv0 : mp.version = 0#8) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .error (.err .minimumVersion) := by
  unfold recv; rw [hmp]; dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn, hv0]; rfl

private theorem recvCost_eq_minVer_novn (F : ShaCompress) (K : MlKem)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = some pb) (hv0 : mp.version = 0#8) :
    recvBranchCost F K c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 stateBs msgBs = c1 stateBs := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn, hv0]
  dsimp only [Version.toU8]; simp

private theorem recv_eq_mismatch_novn (F : ShaCompress) (K : MlKem)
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
  dsimp only [Version.toU8]; simp [hnot_lt, hne]

private theorem recvCost_eq_mismatch_novn (F : ShaCompress) (K : MlKem)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = none) (hinner : pre.inner = some pb) (hgt : mp.version > 1#8) :
    recvBranchCost F K c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 stateBs msgBs = c1 stateBs := by
  have hnot_lt : ¬ (mp.version < 1#8) := by
    change 1#8 < mp.version at hgt; rw [BitVec.lt_def] at hgt ⊢; omega
  have hne : (mp.version != 1#8) = true := by
    rw [bne_iff_ne]; intro heq; rw [heq] at hgt; simp at hgt
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; unfold stateVersion; rw [hinner, hvn]
  dsimp only [Version.toU8]; simp [hnot_lt, hne]

private theorem recv_eq_v1_eq (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hinner : pre.inner = some pb) (hv1 : mp.version = 1#8)
    (hmin_ok : ∀ vn, pre.versionNegotiation = some vn → ¬ (1#8 < vn.minVersion.truncate 8)) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = recvV1Post F K mp pre := by
  unfold recv recvV1Post; rw [hmp]
  dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hdec]; dsimp only; unfold stateVersion; rw [hinner, hv1]; dsimp only [Version.toU8]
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
            cases chainFrom (spqrHkdfWith F) pre.chain none with
            | error _ => rfl
            | ok ch0 =>
              dsimp only
              cases key with
              | none => cases ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index <;> rfl
              | some es => dsimp only [SpqrApiResult.ofChainPanic]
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
            cases chainFrom (spqrHkdfWith F) pre.chain (some vn) with
            | error _ => rfl
            | ok ch0 =>
              dsimp only
              cases key with
              | none => cases ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index <;> rfl
              | some es => dsimp only [SpqrApiResult.ofChainPanic]

private theorem recvCost_eq_v1_eq (F : ShaCompress) (K : MlKem)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hinner : pre.inner = some pb) (hv1 : mp.version = 1#8)
    (hmin_ok : ∀ vn, pre.versionNegotiation = some vn → ¬ (1#8 < vn.minVersion.truncate 8)) :
    recvBranchCost F K c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 stateBs msgBs =
      c1 stateBs + recvV1CoreCost F K c4 c5 c6 c10 c12 c13 c7 c11 c2 mp pre := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only; unfold stateVersion; rw [hinner, hv1]
  dsimp only [Version.toU8]
  have hnlt11 : ¬ (1#8 < 1#8) := by decide
  have hn10 : (1#8 == 0#8) = false := rfl
  have heq11 : (1#8 == 1#8) = true := rfl
  have hne11 : (1#8 != 1#8) = false := rfl
  cases hvn : pre.versionNegotiation with
  | none =>
    simp only [hnlt11, hn10, heq11, hne11, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | some vn =>
    have hnlt := hmin_ok vn hvn
    simp only [hnlt, hnlt11, hn10, heq11, hne11, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem recv_eq_less (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hv0 : mp.version = 0#8) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs =
      match Direction.fromI32? vn.direction with
      | none => .error (.err .stateDecode)
      | some _ =>
        match chainFrom (spqrHkdfWith F) pre.chain (some vn) with
        | .error err => .error (.err err)
        | .ok _ => .ok { state := [], key := none } := by
  unfold recv; rw [hmp, hdec]
  dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, stateVersion]
  rw [hinner, hvn, hv0]
  have hmin0 : ¬ (0#8 < vn.minVersion.truncate 8) := by rw [← hv0]; exact hmin
  have h1 : (0#8 < vn.minVersion.truncate 8) ↔ False := iff_false_intro hmin0
  have hfv : Version.fromU8? 0#8 = some .v0 := rfl
  simp only [Version.toU8, h1, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    show (1#8 == 0#8) = false from rfl, show ¬(1#8 < 0#8) by decide,
    show (0#8 == 1#8) = false from rfl, show (1#8 > 0#8) ↔ True by decide, decide_true,
    Bool.true_and, hfv, Pure.pure, Except.pure]
  cases Direction.fromI32? vn.direction with
  | none => rfl
  | some dir =>
    dsimp only [initInner, SpqrApiResult.ofPanic]
    cases chainFrom (spqrHkdfWith F) pre.chain (some vn) <;> rfl

private theorem recvBranchCost_eq_less (F : ShaCompress) (K : MlKem)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hv0 : mp.version = 0#8) :
    recvBranchCost F K c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 stateBs msgBs =
      c1 stateBs +
        match Direction.fromI32? vn.direction with
        | none => 0
        | some dir =>
          c3 .v0 dir vn.authKey + c10 pre.chain (some vn) +
          match chainFrom (spqrHkdfWith F) pre.chain (some vn) with
          | .error _ => 0
          | .ok ch' => c11 ch' := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only [stateVersion]; rw [hinner, hvn, hv0]
  have hmin0 : ¬ (0#8 < vn.minVersion.truncate 8) := by rw [← hv0]; exact hmin
  have h1 : (0#8 < vn.minVersion.truncate 8) ↔ False := iff_false_intro hmin0
  have hfv : Version.fromU8? 0#8 = some .v0 := rfl
  simp only [Version.toU8, h1, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    show (1#8 == 0#8) = false from rfl, show ¬(1#8 < 0#8) by decide,
    show (0#8 == 1#8) = false from rfl, hfv]
  cases Direction.fromI32? vn.direction with
  | none => rfl
  | some dir =>
    dsimp only [initInner]
    cases chainFrom (spqrHkdfWith F) pre.chain (some vn) with
    | error _ => simp
    | ok ch' => dsimp only [recvV1CoreCost]; simp [Nat.add_assoc]

private theorem recv_eq_greater (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hgt : mp.version > 1#8) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs =
      (do
        let chain0 ← SpqrApiResult.ofError (chainFrom (spqrHkdfWith F) pre.chain (some vn))
        let (chain1, rawKey) ←
          SpqrApiResult.ofChainResult (chain0.recvKey (spqrHkdfWith F) 0#64 mp.index)
        let stOut : PqRatchetState :=
          { chain := some chain1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }
        .ok { key := some rawKey, state := encodeState stOut }) := by
  unfold recv; rw [hmp, hdec]
  dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, stateVersion]
  rw [hinner, hvn]; dsimp only [Version.toU8]
  have h1 : (mp.version < vn.minVersion.truncate 8) ↔ False := iff_false_intro hmin
  have hgt' : (1#8 < mp.version) := hgt
  simp only [h1, ↓reduceIte, Bool.not_true, Bool.and_false, hgt']
  cases chainFrom (spqrHkdfWith F) pre.chain (some vn) with
  | error _ => rfl
  | ok ch0 =>
    dsimp only
    cases ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
    | error _ => rfl
    | ok p => rcases p with ⟨ch1, rawKey⟩; rfl

private theorem recvBranchCost_eq_greater (F : ShaCompress) (K : MlKem)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hgt : mp.version > 1#8) :
    recvBranchCost F K c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 stateBs msgBs =
      c1 stateBs +
        ((match pre.chain with
          | some cpb => c8 cpb
          | none =>
            match Direction.fromI32? vn.direction, vn.chainParams with
            | some dir, some cp => c9 vn.authKey dir cp
            | _, _ => 0) +
         match chainFrom (spqrHkdfWith F) pre.chain (some vn) with
         | .error _ => 0
         | .ok ch0 =>
           c13 ch0 0#64 mp.index +
           match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
           | .error _ => 0
           | .ok (ch1, _) =>
             c11 ch1 +
             c2 { chain := some ch1.intoPb, versionNegotiation := some vn,
                  inner := some (.v1 pb) }) := by
  unfold recvBranchCost; rw [hmp, hdec]; dsimp only [stateVersion]; rw [hinner, hvn]
  dsimp only [Version.toU8, pbToPqRatchetState, Option.map]
  have h1 : (mp.version < vn.minVersion.truncate 8) ↔ False := iff_false_intro hmin
  have hgt' : (1#8 < mp.version) := hgt
  simp only [h1, ↓reduceIte, Bool.not_true, Bool.and_false, hgt']; rfl

private theorem decodeState_vn_authKey_lt62 {F : ShaCompress} {K : MlKem}
    {stateBs : List (BitVec 8)} {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB}
    (hs : stateBs.length < 2 ^ 32) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) :
    vn.authKey.length < 2 ^ 62 := by
  have hraw := decodeState_spqrDeps_raw_le hdec
  unfold rawPqState pbToPqRatchetState at hraw; rw [hvn] at hraw
  dsimp only [optRaw, rawVN] at hraw; omega

private theorem bv8_trichotomy (v : BitVec 8) : v = 0#8 ∨ v = 1#8 ∨ v > 1#8 := by
  by_cases h0 : v = 0#8
  · exact Or.inl h0
  · by_cases h1 : v = 1#8
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ?_)
      change 1#8 < v; rw [BitVec.lt_def]
      have h0' : v.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      have h1' : v.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
      simp only [BitVec.toNat_ofNat]; omega

theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  rw [← h]; exact ptsTo_uninit_of_full p bs

theorem forget_q128 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 :=
  forget_ptsTo (leBytes128_length w)

private theorem forget_u8 (p : BitVec 64) (b : BitVec 8) :
    ptsToU8 p .full b ⊢ |==> ptsToUninit p 1 :=
  forget_ptsTo rfl

private theorem forget_u32 (p : BitVec 64) (w : BitVec 32) :
    ptsToU32 p .full w ⊢ |==> ptsToUninit p 4 :=
  forget_ptsTo (AtomSep.Pure.leBytes32_length w)

private def IsTagOnlyError : Error → Prop
  | .stateDecode | .chainNotAvailable | .minimumVersion => True
  | _ => False

private theorem pack_spqrError_tag (errPtr : BitVec 64) (err : Error) (tail23 : List (BitVec 8))
    (hbnd : errPtr.toNat + 0x18 ≤ 2 ^ 64) (htail : tail23.length = 23)
    (htag_only : IsTagOnlyError err) :
    (ptsToU8 errPtr .full (spqrErrorTag err) ∗ ptsTo (errPtr + 1#64) .full tail23) ⊢
      SpqrErrorOwn errPtr .full err := by
  have hjoin : (ptsTo errPtr .full [spqrErrorTag err] ∗ ptsTo (errPtr + 1#64) .full tail23) =
      ptsTo errPtr .full (spqrErrorTag err :: tail23) :=
    (ptsTo_append (addr := errPtr) (bs1 := [spqrErrorTag err]) (bs2 := tail23)
      (by rw [List.length_singleton, htail]; decide)).symm
  change (ptsTo errPtr .full [spqrErrorTag err] ∗ ptsTo (errPtr + 1#64) .full tail23) ⊢ _
  rw [hjoin]; unfold SpqrErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ (spqrErrorTag err :: tail23))
  cases err with
  | stateDecode | chainNotAvailable | minimumVersion =>
    refine pure_sepConj_intro_left ⟨hbnd, ⟨by simp [htail], rfl, trivial⟩⟩ ?_
    rw [sepConj_emp]; exact Entails.rfl
  | _ => exact False.elim htag_only

private theorem pack_recvResult_err_tag (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (tail23 resTail : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64) (htail : tail23.length = 23) (hres : resTail.length = 16)
    (htag_only : IsTagOnlyError err) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsToU8 (sretPtr + 8#64) .full (spqrErrorTag err) ∗
      ptsTo (sretPtr + 9#64) .full tail23 ∗
      ptsTo (sretPtr + 0x20#64) .full resTail) ⊢
      RecvResultOwn block sretPtr .full (.error (.err err)) := by
  have ha9 : (sretPtr + 8#64) + 1#64 = sretPtr + 9#64 := by bv_solve
  unfold RecvResultOwn
  refine Entails.trans ?_ (sepExists_intro _ resTail)
  refine pure_sepConj_intro_left ⟨hsret_bnd, hres⟩ ?_
  have hrearr :
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
        ptsToU8 (sretPtr + 8#64) .full (spqrErrorTag err) ∗
        ptsTo (sretPtr + 9#64) .full tail23 ∗
        ptsTo (sretPtr + 0x20#64) .full resTail) ⊢
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
        (ptsToU8 (sretPtr + 8#64) .full (spqrErrorTag err) ∗ ptsTo ((sretPtr + 8#64) + 1#64) .full tail23) ∗
        ptsTo (sretPtr + 0x20#64) .full resTail) := by
    rw [ha9]; sep_frame
  exact Entails.trans hrearr (sepConj_mono_right _ (sepConj_mono_left _
      (pack_spqrError_tag (sretPtr + 8#64) err tail23 (by
        have h8 : (sretPtr + 8#64).toNat = sretPtr.toNat + 8 := by
          rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        omega) htail htag_only)))

private theorem ptsTo_split_len {p : BitVec 64} {bs : List (BitVec 8)} (k : Nat) (hk : k ≤ bs.length)
    (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  have heq : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hkt : (bs.take k).length = k := by simp [List.length_take]; omega
  conv_lhs => rw [heq]
  rw [ptsTo_append (by rw [← List.length_append, ← heq]; exact hlen), hkt]

private theorem ptsTo_take16_eq_leBytes128 {bs : List (BitVec 8)} (h : bs.length = 16) :
    bs = leBytes128 (word128OfBytesLE bs 0) := by
  have h1 := leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h)] at h1
  exact h1.symm

private theorem ptsTo_take8_eq_leBytes64 {bs : List (BitVec 8)} (h : bs.length = 8) :
    bs = leBytes64 (word64OfBytesLE bs 0) := by
  have h1 := leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h)] at h1
  exact h1.symm

private theorem ptsTo_48_split3_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 48) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0))) := by
  have ha : ∀ a b : Nat, (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ptsTo_split_len (bs := bs) 16 (by omega) (by omega), ha,
    ptsTo_split_len (bs := bs.drop 16) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ← ptsTo_take16_eq_leBytes128 (bs := bs.take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 16).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := bs.drop 32) (by simp; omega)]

theorem ptsTo_80_split5_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 80) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 24)) .full (leBytes128 (word128OfBytesLE ((bs.drop 24).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 40).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 56)) .full (leBytes128 (word128OfBytesLE ((bs.drop 56).take 16) 0)) ∗
        ptsToU64 (base + BitVec.ofNat 64 (off + 72)) .full (word64OfBytesLE (bs.drop 72) 0)) := by
  have ha : ∀ a b : Nat, (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold ptsToU64
  rw [ptsTo_split_len (bs := bs) 16 (by omega) (by omega), ha,
    ptsTo_split_len (bs := bs.drop 16) 8 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 24) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 40) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 56) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ← ptsTo_take16_eq_leBytes128 (bs := bs.take 16) (by simp; omega),
    ← ptsTo_take8_eq_leBytes64 (bs := (bs.drop 16).take 8) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 24).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 40).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 56).take 16) (by simp; omega),
    ← ptsTo_take8_eq_leBytes64 (bs := bs.drop 72) (by simp; omega)]

private theorem ptsTo_224_split14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 224) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  have ha : ∀ a b : Nat, (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ptsTo_split_len (bs := bs) 16 (by omega) (by omega), ha,
    ptsTo_split_len (bs := bs.drop 16) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 32) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 48) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 64) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 80) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 96) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 112) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 128) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 144) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 160) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 176) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 192) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ← ptsTo_take16_eq_leBytes128 (bs := bs.take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 16).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 32).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 48).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 64).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 80).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 96).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 112).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 128).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 144).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 160).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 176).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 192).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := bs.drop 208) (by simp; omega)]

theorem ptsTo_80_rejoin5_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 80) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 24)) .full (leBytes128 (word128OfBytesLE ((bs.drop 24).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 40).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 56)) .full (leBytes128 (word128OfBytesLE ((bs.drop 56).take 16) 0)) ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 72)) .full (word64OfBytesLE (bs.drop 72) 0)) ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full bs := by
  rw [ptsTo_80_split5_off base off bs hlen]; exact Entails.rfl

theorem ptsTo_80_forget5_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 80) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 24)) .full (leBytes128 (word128OfBytesLE ((bs.drop 24).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 40).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 56)) .full (leBytes128 (word128OfBytesLE ((bs.drop 56).take 16) 0)) ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 72)) .full (word64OfBytesLE (bs.drop 72) 0)) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 80 := by
  rw [← ptsTo_80_split5_off base off bs hlen]; exact forget_ptsTo hlen

private theorem ptsTo_224_rejoin14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 224) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full bs := by
  rw [ptsTo_224_split14_off base off bs hlen]; exact Entails.rfl

private theorem ptsTo_224_forget14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 224) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 0xe0 := by
  rw [← ptsTo_224_split14_off base off bs hlen]; exact forget_ptsTo hlen

private theorem uninit_split14_off (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 0xe0 ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x10)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x20)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x40)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x50)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x60)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x70)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x80)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x90)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0xa0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xb0)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0xc0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xd0)) 16 := by
  refine Entails.trans (uninit_split_off base off 16 208 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 16) 16 192 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 32) 16 176 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 48) 16 160 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 64) 16 144 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 80) 16 128 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 96) 16 112 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 112) 16 96 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 128) 16 80 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 144) 16 64 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 160) 16 48 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 176) 16 32 (by decide)) (sepConj_mono_right _
    (uninit_split_off base (off + 192) 16 16 (by decide)))))))))))))))))))))))))

private theorem spqrByteVec_split_16_8 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H : SepProp),
        ⌜(∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full (leBytes128 w16) ∗ ptsToU64 (dst + 16#64) .full w8 ∗ H) ⊢
            SpqrByteVecOwn block dst .full bs)⌝ ∗
        ptsTo ptr .full (leBytes128 w16) ∗ ptsToU64 (ptr + 16#64) .full w8 ∗ H := by
  unfold SpqrByteVecOwn
  refine sepExists_elim fun cap => sepExists_elim fun buf => ?_
  refine pure_sepConj_elim_left fun ⟨hb, hle, hcap, hnz, hbb⟩ => ?_
  let b16 : List (BitVec 8) := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 buf
  have hb16 : b16.length = 16 := by simp [b16, leBytes64_length]
  let w16 : BitVec 128 := word128OfBytesLE b16 0
  have hw16 : leBytes128 w16 = b16 := (ptsTo_take16_eq_leBytes128 hb16).symm
  let H := if cap = 0 then emp else ptsTo buf .full bs ∗
    ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap
  refine Entails.trans ?_ (sepExists_intro _ w16)
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bs.length))
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left (fun dst hdst => ?_) ?_
  · refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine pure_sepConj_intro_left ⟨hdst, hle, hcap, hnz, hbb⟩ ?_
    rw [hw16, ptsTo_append (by simp [leBytes64_length]), leBytes64_length]
    change (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full buf) ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ H ⊢ _
    simp only [H, ↓reduceIte]; sep_frame
  · rw [hw16, ptsTo_append (by simp [leBytes64_length]), leBytes64_length]
    simp only [H, ↓reduceIte]; sep_frame

private theorem spqrByteVec_to_opt_some (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢ SpqrOptByteVecOwn block ptr .full (some bs) :=
  Entails.rfl

theorem pqRatchetState_split_3 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : PqRatchetState) :
    PqRatchetStatePBOwn block ptr .full st ⊢
      OptVersionNegotiationPBOwn block ptr .full st.versionNegotiation ∗
      OptChainPBOwn block (ptr + 0x30#64) .full st.chain ∗
      OptPqRatchetInnerPBOwn block (ptr + 0x80#64) .full st.inner := by
  unfold PqRatchetStatePBOwn; exact pure_sepConj_elim_left fun _ => Entails.rfl

theorem pqRatchetState_pack_3 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : PqRatchetState) (hbnd : ptr.toNat + 0x160 ≤ 2 ^ 64) :
    (OptVersionNegotiationPBOwn block ptr .full st.versionNegotiation ∗
      OptChainPBOwn block (ptr + 0x30#64) .full st.chain ∗
      OptPqRatchetInnerPBOwn block (ptr + 0x80#64) .full st.inner) ⊢
      PqRatchetStatePBOwn block ptr .full st := by
  unfold PqRatchetStatePBOwn; exact pure_sepConj_intro_left hbnd Entails.rfl

theorem optVnSome_repack_fields (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (vn : VersionNegotiationPB)
    (cap : Nat) (buf : BitVec 64) (pad : List (BitVec 8))
    (hp : ptr.toNat + 48 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ vnWord = BitVec.ofNat 64 cap ∧
      vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 8#64) .full buf ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      (if cap = 0 then emp else ptsTo buf .full vn.authKey ∗
        ptsToUninit (buf + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
        block buf cap) ∗
      OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
      ptsToU32 (ptr + 36#64) .full vn.direction ∗
      ptsToU32 (ptr + 40#64) .full vn.minVersion ∗
      ptsTo (ptr + 44#64) .full pad) ⊢
      OptVnWordOwn block ptr vnWord (some vn) := by
  unfold OptVnWordOwn; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left hp Entails.rfl

/-- Unpack `OptVersionNegotiationPBOwn` (48 B) into `(vnW0, w16, w8, tail16, H)` for `B17/B19`
relocation (`vnW0 ≠ nicheMinus2Word`, `vnW0 = vecNoneNicheWord ↔ optVn = none`). -/
theorem optVnPB_unpack_b17 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (optVn : Option VersionNegotiationPB) (hbnd : ptr.toNat + 48 ≤ 2 ^ 64) :
    OptVersionNegotiationPBOwn block ptr .full optVn ⊢
      ∃ₛ (vnW0 : BitVec 64) (w16 : BitVec 128) (w8 : BitVec 64) (tail16 : List (BitVec 8)) (H : SepProp),
        ⌜vnW0 ≠ nicheMinus2Word ∧ (vnW0 = vecNoneNicheWord ↔ optVn = none) ∧ tail16.length = 16 ∧
          (∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
            (ptsToU64 dst .full vnW0 ∗ ptsTo (dst + 8#64) .full (leBytes128 w16) ∗
              ptsToU64 (dst + 0x18#64) .full w8 ∗ ptsTo (dst + 0x20#64) .full tail16 ∗ H) ⊢
            OptVnWordOwn block dst vnW0 optVn)⌝ ∗
        ptsToU64 ptr .full vnW0 ∗ ptsTo (ptr + 8#64) .full (leBytes128 w16) ∗
        ptsToU64 (ptr + 0x18#64) .full w8 ∗ ptsTo (ptr + 0x20#64) .full tail16 ∗ H := by
  cases optVn with
  | none =>
    unfold OptVersionNegotiationPBOwn
    refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    let w16 := word128OfBytesLE (t.take 16) 0
    let w8 := word64OfBytesLE ((t.drop 16).take 8) 0
    let t16 := t.drop 24
    have hsplit : ∀ p : BitVec 64, ptsTo (p + 8#64) .full t =
        (ptsTo (p + 8#64) .full (leBytes128 w16) ∗ ptsToU64 (p + 0x18#64) .full w8 ∗
          ptsTo (p + 0x20#64) .full t16) := fun p => by
      have ha1 : (p + 8#64) + BitVec.ofNat 64 16 = p + 0x18#64 := by bv_solve
      have ha2 : (p + 0x18#64) + BitVec.ofNat 64 8 = p + 0x20#64 := by bv_solve
      unfold ptsToU64
      rw [ptsTo_split_len (bs := t) 16 (by omega) (by omega), ha1,
        ptsTo_split_len (bs := t.drop 16) 8 (by simp; omega) (by simp; omega), ha2, List.drop_drop,
        ← ptsTo_take16_eq_leBytes128 (bs := t.take 16) (by simp; omega),
        ← ptsTo_take8_eq_leBytes64 (bs := (t.drop 16).take 8) (by simp; omega)]
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ w16)
    refine Entails.trans ?_ (sepExists_intro _ w8)
    refine Entails.trans ?_ (sepExists_intro _ t16)
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨by decide, ⟨fun _ => rfl, fun _ => rfl⟩, by simp [t16, ht], fun dst hdst => ?_⟩ ?_
    · unfold OptVnWordOwn; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ t)
      refine pure_sepConj_intro_left ⟨hdst, ht, rfl⟩ ?_
      rw [hsplit dst, sepConj_emp]; sep_frame
    · rw [hsplit ptr, sepConj_emp]; sep_frame
  | some vn =>
    unfold OptVersionNegotiationPBOwn VersionNegotiationPBOwn SpqrByteVecOwn
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun buf => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧
        buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨_, hle, hcap, hbnz, hbbnd⟩ => ?_
    have hcp_bytes : ∀ p : BitVec 64, p.toNat + 48 ≤ 2 ^ 64 →
        OptChainParamsPBOwn (p + 24#64) .full vn.chainParams ⊢
        ∃ₛ cp12 : List (BitVec 8), ⌜cp12.length = 12 ∧
          (∀ q : BitVec 64, q.toNat + 12 ≤ 2 ^ 64 →
            ptsTo q .full cp12 ⊢ OptChainParamsPBOwn q .full vn.chainParams)⌝ ∗
          ptsTo (p + 24#64) .full cp12 := fun p hp => by
      cases hcp : vn.chainParams with
      | none =>
        unfold OptChainParamsPBOwn; refine sepExists_elim fun t8 => pure_sepConj_elim_left fun ⟨_, ht8⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (leBytes32 0#32 ++ t8))
        refine pure_sepConj_intro_left ⟨by simp [AtomSep.Pure.leBytes32_length, ht8], fun q hq => ?_⟩ ?_
        · dsimp only; refine Entails.trans ?_ (sepExists_intro _ t8)
          refine pure_sepConj_intro_left ⟨hq, ht8⟩ ?_
          unfold ptsToU32; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes32_length, ht8]), AtomSep.Pure.leBytes32_length]
          exact Entails.rfl
        · unfold ptsToU32; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes32_length, ht8]), AtomSep.Pure.leBytes32_length]
          exact Entails.rfl
      | some cp =>
        unfold OptChainParamsPBOwn; refine pure_sepConj_elim_left fun _ => ?_
        let bs := leBytes32 1#32 ++ leBytes32 cp.maxJump ++ leBytes32 cp.maxOooKeys
        have hbs : bs.length = 12 := by simp [bs, AtomSep.Pure.leBytes32_length]
        have hj : ∀ q : BitVec 64, ptsTo q .full bs =
            (ptsToU32 q .full 1#32 ∗ ptsToU32 (q + 4#64) .full cp.maxJump ∗ ptsToU32 (q + 8#64) .full cp.maxOooKeys) := fun q => by
          have ha : (q + 4#64) + 4#64 = q + 8#64 := by bv_solve
          dsimp only [bs, ptsToU32]
          rw [ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
            ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
            List.length_append, AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes32_length, sepConj_assoc]
        refine Entails.trans ?_ (sepExists_intro _ bs)
        refine pure_sepConj_intro_left ⟨hbs, fun q hq => ?_⟩ (by rw [hj]; exact Entails.rfl)
        dsimp only; rw [hj]; exact pure_sepConj_intro_left hq Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢ OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (hcp_bytes ptr hbnd)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cp12 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hcp12, hcpRepack⟩ => ?_
    let b16 : List (BitVec 8) := leBytes64 buf ++ leBytes64 (BitVec.ofNat 64 vn.authKey.length)
    have hb16 : b16.length = 16 := by simp [b16, leBytes64_length]
    let w16 := word128OfBytesLE b16 0
    let w8 := word64OfBytesLE (cp12.take 8) 0
    let tail16 := cp12.drop 8 ++ leBytes32 vn.direction ++ leBytes32 vn.minVersion ++ pad
    have htail16 : tail16.length = 16 := by simp [tail16, hcp12, AtomSep.Pure.leBytes32_length, hpad]
    let H := if cap = 0 then emp else ptsTo buf .full vn.authKey ∗
      ptsToUninit (buf + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗ block buf cap
    have hne2 : BitVec.ofNat 64 cap ≠ nicheMinus2Word := by
      intro h; have := congrArg BitVec.toNat h
      simp [nicheMinus2Word, BitVec.toNat_ofNat] at this; omega
    have hne1 : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
      intro h; have := congrArg BitVec.toNat h
      simp [vecNoneNicheWord, BitVec.toNat_ofNat] at this; omega
    have hjoin_all : ∀ p : BitVec 64,
        (ptsTo (p + 8#64) .full (leBytes128 w16) ∗ ptsToU64 (p + 0x18#64) .full w8 ∗
          ptsTo (p + 0x20#64) .full tail16) =
        (ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
          ptsTo (p + 24#64) .full cp12 ∗ ptsToU32 (p + 36#64) .full vn.direction ∗
          ptsToU32 (p + 40#64) .full vn.minVersion ∗ ptsTo (p + 44#64) .full pad) := fun p => by
      have ha1 : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : (p + 0x18#64) + BitVec.ofNat 64 8 = p + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have ha3 : (p + 0x20#64) + BitVec.ofNat 64 4 = p + 36#64 := by rw [BitVec.add_assoc]; rfl
      have ha4 : (p + 0x20#64) + BitVec.ofNat 64 8 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
      have ha5 : (p + 0x20#64) + BitVec.ofNat 64 12 = p + 44#64 := by rw [BitVec.add_assoc]; rfl
      have h16 : ptsTo (p + 8#64) .full (leBytes128 w16) =
          (ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) := by
        rw [(ptsTo_take16_eq_leBytes128 hb16).symm]; dsimp only [b16, ptsToU64]
        rw [ptsTo_append (by simp [leBytes64_length]), leBytes64_length, ha1]
      have hcp_eq : (ptsToU64 (p + 0x18#64) .full w8 ∗ ptsTo (p + 0x20#64) .full (cp12.drop 8)) =
          ptsTo (p + 24#64) .full cp12 := by
        unfold ptsToU64; dsimp only [w8]
        rw [← ptsTo_take8_eq_leBytes64 (bs := cp12.take 8) (by simp; omega)]
        have hs := ptsTo_split_len (p := p + 24#64) (bs := cp12) 8 (by omega) (by omega)
        rw [ha2] at hs; exact hs.symm
      have ht_eq : ptsTo (p + 0x20#64) .full tail16 =
          (ptsTo (p + 0x20#64) .full (cp12.drop 8) ∗ ptsToU32 (p + 36#64) .full vn.direction ∗
            ptsToU32 (p + 40#64) .full vn.minVersion ∗ ptsTo (p + 44#64) .full pad) := by
        dsimp only [tail16, ptsToU32]
        rw [ptsTo_append (by simp [hcp12, AtomSep.Pure.leBytes32_length, hpad]),
          ptsTo_append (by simp [hcp12, AtomSep.Pure.leBytes32_length]),
          ptsTo_append (by simp [hcp12, AtomSep.Pure.leBytes32_length])]
        simp only [List.length_append, List.length_drop, hcp12, AtomSep.Pure.leBytes32_length,
          ha3, ha4, ha5, sepConj_assoc]
      rw [h16, ht_eq]
      calc ((ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) ∗
            ptsToU64 (p + 0x18#64) .full w8 ∗ ptsTo (p + 0x20#64) .full (cp12.drop 8) ∗
            ptsToU32 (p + 36#64) .full vn.direction ∗ ptsToU32 (p + 40#64) .full vn.minVersion ∗
            ptsTo (p + 44#64) .full pad)
          = (ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
            (ptsToU64 (p + 0x18#64) .full w8 ∗ ptsTo (p + 0x20#64) .full (cp12.drop 8)) ∗
            ptsToU32 (p + 36#64) .full vn.direction ∗ ptsToU32 (p + 40#64) .full vn.minVersion ∗
            ptsTo (p + 44#64) .full pad) := by simp only [sepConj_assoc]
        _ = _ := by rw [hcp_eq]
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
    refine Entails.trans ?_ (sepExists_intro _ w16)
    refine Entails.trans ?_ (sepExists_intro _ w8)
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    refine Entails.trans ?_ (sepExists_intro _ H)
    refine pure_sepConj_intro_left ⟨hne2, ⟨fun h => absurd h hne1, fun h => nomatch h⟩, htail16, fun dst hdst => ?_⟩ ?_
    · have hdst24 : (dst + 24#64).toNat + 12 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (dst + 8#64) .full (leBytes128 w16) ∗ ptsToU64 (dst + 0x18#64) .full w8 ∗
            ptsTo (dst + 0x20#64) .full tail16) ∗ ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ H) ?_
      rw [hjoin_all dst]
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo (dst + 24#64) .full cp12 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (hcpRepack (dst + 24#64) hdst24)) ?_
      refine Entails.trans ?_ (optVnSome_repack_fields block dst (BitVec.ofNat 64 cap) vn cap buf pad
        ⟨hdst, hpad, rfl, hle, hcap, hbnz, hbbnd⟩)
      dsimp only [H]; sep_frame
    · refine Entails.trans ?_ (by sep_perm :
          (ptsTo (ptr + 8#64) .full (leBytes128 w16) ∗ ptsToU64 (ptr + 0x18#64) .full w8 ∗
            ptsTo (ptr + 0x20#64) .full tail16) ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ H ⊢ _)
      rw [hjoin_all ptr]; simp only [H, ↓reduceIte]; sep_frame

theorem optChainPB_unpack_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (optCh : Option ChainPB) :
    OptChainPBOwn block ptr .full optCh ⊢
      ∃ₛ (w0 : BitVec 64) (H : SepProp),
        ⌜(w0 = vecNoneNicheWord ↔ optCh = none) ∧
          (ptsToU64 ptr .full w0 ∗ H ⊢ OptChainPBOwn block ptr .full optCh)⌝ ∗
        ptsToU64 ptr .full w0 ∗ H := by
  cases optCh with
  | none =>
    unfold OptChainPBOwn
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨hb, ht⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (ptr + 8#64) .full tail))
    refine pure_sepConj_intro_left ⟨⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩ Entails.rfl
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left ⟨hb, ht⟩ Entails.rfl
  | some cpb =>
    unfold OptChainPBOwn ChainPBOwn
    refine sepExists_elim fun cap => sepExists_elim fun buf => ?_
    refine pure_sepConj_elim_left fun hvec => ?_
    have hne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
      intro h; have := congrArg BitVec.toNat h
      simp [vecNoneNicheWord, BitVec.toNat_ofNat] at this; omega
    let H : SepProp :=
      ptsToU64 (ptr + 8#64) .full buf ∗
      ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 cpb.links.length) ∗
      (if cap = 0 then emp
       else LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn block buf .full cpb.links ∗
         (if Dfrac.full = .full then
            ptsToUninit (buf + BitVec.ofNat 64 (cpb.links.length * 112))
              ((cap - cpb.links.length) * 112) ∗
            block buf (cap * 112)
          else emp)) ∗
      SpqrByteVecOwn block (ptr + 0x18#64) .full cpb.nextRoot ∗
      ptsToU64 (ptr + 0x30#64) .full cpb.currentEpoch ∗
      ptsToU64 (ptr + 0x38#64) .full cpb.sendEpoch ∗
      OptChainParamsPBOwn (ptr + 0x40#64) .full cpb.params ∗
      ptsToU32 (ptr + 0x4c#64) .full cpb.direction
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
    refine Entails.trans ?_ (sepExists_intro _ H)
    refine pure_sepConj_intro_left ⟨⟨fun h => absurd h hne, fun h => nomatch h⟩, ?_⟩ Entails.rfl
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    exact pure_sepConj_intro_left hvec Entails.rfl

theorem optVnSome_unpack_fields (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (vn : VersionNegotiationPB) :
    OptVnWordOwn block ptr vnWord (some vn) ⊢
      ∃ₛ (cap : Nat) (buf : BitVec 64) (pad : List (BitVec 8)),
        ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ vnWord = BitVec.ofNat 64 cap ∧
          vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full buf ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
        (if cap = 0 then emp else ptsTo buf .full vn.authKey ∗
          ptsToUninit (buf + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
          block buf cap) ∗
        OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
        ptsToU32 (ptr + 36#64) .full vn.direction ∗
        ptsToU32 (ptr + 40#64) .full vn.minVersion ∗
        ptsTo (ptr + 44#64) .full pad :=
  Entails.rfl

theorem ptsToU32_split_b0 (p : BitVec 64) (w : BitVec 32) :
    ptsToU32 p .full w =
      (ptsToU8 p .full (w.truncate 8) ∗ ptsTo (p + 1#64) .full ((leBytes32 w).drop 1)) := by
  unfold ptsToU32 ptsToU8
  have hlen : (leBytes32 w).length = 4 := AtomSep.Pure.leBytes32_length w
  have h0 : (leBytes32 w).take 1 = [w.truncate 8] := by simp [leBytes32, BitVec.truncate]; bv_solve
  rw [ptsTo_split_len 1 (by omega) (by omega), h0]

private theorem u32_lt2_iff_dir (w : BitVec 32) :
    (decide (w.toNat < (2#32).toNat) = true ↔ ∃ d, Direction.fromI32? w = some d) := by
  simp only [decide_eq_true_eq, BitVec.toNat_ofNat]
  constructor
  · intro h
    rcases (show w.toNat = 0 ∨ w.toNat = 1 by omega) with h0 | h1
    · exact ⟨.a2b, by rw [BitVec.eq_of_toNat_eq (by simpa using h0 : w.toNat = (0#32).toNat)]; rfl⟩
    · exact ⟨.b2a, by rw [BitVec.eq_of_toNat_eq (by simpa using h1 : w.toNat = (1#32).toNat)]; rfl⟩
  · rintro ⟨d, hd⟩
    unfold Direction.fromI32? at hd
    by_cases h0 : w = 0#32
    · subst h0; decide
    · by_cases h1 : w = 1#32
      · subst h1; decide
      · exfalso; split at hd <;> simp_all

private theorem u32_hi1_iff_dir_none (w : BitVec 32) :
    (decide ((1#32).toNat < w.toNat) = true ↔ Direction.fromI32? w = none) := by
  simp only [decide_eq_true_eq, BitVec.toNat_ofNat]
  constructor
  · intro hgt
    have hne0 : w ≠ 0#32 := fun h => by rw [h] at hgt; simp at hgt
    have hne1 : w ≠ 1#32 := fun h => by rw [h] at hgt; simp at hgt
    unfold Direction.fromI32?; split <;> simp_all
  · intro hnone
    by_contra hlt
    rcases (show w.toNat = 0 ∨ w.toNat = 1 by omega) with h0 | h1
    · rw [BitVec.eq_of_toNat_eq (by simpa using h0 : w.toNat = (0#32).toNat)] at hnone; exact absurd hnone (by decide)
    · rw [BitVec.eq_of_toNat_eq (by simpa using h1 : w.toNat = (1#32).toNat)] at hnone; exact absurd hnone (by decide)

private theorem dir_toNat_of_fromI32 {w : BitVec 32} {d : Direction}
    (h : Direction.fromI32? w = some d) :
    BitVec.zeroExtend 64 w = (match d with | .a2b => 0#64 | .b2a => 1#64) := by
  by_cases h0 : w = 0#32
  · subst h0; cases h; rfl
  · by_cases h1 : w = 1#32
    · subst h1; cases h; rfl
    · exfalso; unfold Direction.fromI32? at h; split at h <;> simp_all

/-! ## 1b. ProofLib V5 Stepping & View-Shift Helpers -/

section V5Helpers

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}

private theorem entails_bupd_of_elim {P Q : SepProp} [hQ : AtomSep.IPM.ElimBupd Q]
    (h : P ⊢ |==> Q) : P ⊢ Q :=
  Entails.trans h hQ.elim_bupd

private theorem entails_of_bupd_left {P Q : SepProp} [hQ : AtomSep.IPM.ElimBupd Q]
    (h : P ⊢ Q) : (|==> P) ⊢ Q :=
  Entails.trans (bupd_mono h) hQ.elim_bupd

local instance instElimBupdTopApiWpOpsLoad (e : TopApiVDecEnv F K m d)
    (w : ProofLib.V4.MemW) (addrVar : ProofLib.V4.VarId) (rest : List ProofLib.V4.Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
        (.load w addrVar :: rest) env k) :=
  ProofLib.Core.V5.instElimBupdWpOpsLoad _ _ _ _ _ _ _ _ _ _

local instance instElimBupdTopApiWpOpsStore (e : TopApiVDecEnv F K m d)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId) (rest : List ProofLib.V4.Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
        (.store w addrVar valVar :: rest) env k) :=
  ProofLib.Core.V5.instElimBupdWpOpsStore _ _ _ _ _ _ _ _ _ _ _

local instance instElimBupdTopApiWpOpsCall (e : TopApiVDecEnv F K m d)
    (sym : ProofLib.V4.SymId) (cc : ProofLib.V4.CallConvId) (argVars : List ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
        (.call sym cc argVars :: rest) env k) :=
  ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch topApiProg (topApiExt F K pl m d) {} e.ab
    (fun o _ => onExit o) sym cc argVars rest env k

local instance instElimBupdTopApiWpOpsPure (e : TopApiVDecEnv F K m d)
    (pop : ProofLib.V4.CorePureOp) (argVars : List ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o) rest
        (ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr (topApiExt F K pl m d)) e.ab 0#64 pop (ProofLib.V4.envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
        (.pure pop argVars :: rest) env k) :=
  @ProofLib.Core.V5.instElimBupdWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _ hRest

local instance instElimUninitTopApiWpOpsLoad (e : TopApiVDecEnv F K m d)
    (w : ProofLib.V4.MemW) (addrVar : ProofLib.V4.VarId) (rest : List ProofLib.V4.Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
        (.load w addrVar :: rest) env k) :=
  ProofLib.Core.V5.instElimUninitWpOpsLoad _ _ _ _ _ _ _ _ _ _

local instance instElimUninitTopApiWpOpsCall (e : TopApiVDecEnv F K m d)
    (sym : ProofLib.V4.SymId) (cc : ProofLib.V4.CallConvId) (argVars : List ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
        (.call sym cc argVars :: rest) env k) :=
  ProofLib.Core.V5.instElimUninitWpOpsProgCall arm64V4Arch topApiProg (topApiExt F K pl m d) {} e.ab
    (fun o _ => onExit o) sym cc argVars rest env k

local instance instElimUninitTopApiWpOpsPure (e : TopApiVDecEnv F K m d)
    (pop : ProofLib.V4.CorePureOp) (argVars : List ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o) rest
        (ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr (topApiExt F K pl m d)) e.ab 0#64 pop (ProofLib.V4.envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
        (.pure pop argVars :: rest) env k) :=
  @ProofLib.Core.V5.instElimUninitWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _ hRest

private theorem spqrTopRecv_l2_blk {bid : BlockId} {b0 bOut : V4Block}
    (hGet : spqrTopRecv_l1.blocks[bid]? = some b0)
    (hRaise : ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0 = bOut) :
    spqrTopRecv_l2.blocks[bid]? = some bOut :=
  ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock
    .erased spqrTopRecv_l1 ProofLib.V4.L2.L2Hints.default bid (Or.inl rfl) hGet hRaise

omit [SepPersistent ctx] in
private theorem topApiWP_eq_enter (e : TopApiVDecEnv F K m d)
    {blkId : BlockId} {blk : V4Block} {args : List Val}
    (hBlk : spqrTopRecv_l2.blocks[blkId]? = some blk) :
    TopApiWP e blkId args =
      wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
        blk.ops args.reverse (fun env' =>
          wpTerm (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
            .erased (topApiExt F K pl m d) blkId
            (wpBlockTerm (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
              .erased (topApiExt F K pl m d) {} spqrTopRecv_l2 e.ab e.retPost e.retPost (fun o _ => onExit o))
            e.retPost e.retPost blk.term env') :=
  (ProofLib.V4.wpBlockTerm_eq_step
    (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
    .erased (topApiExt F K pl m d) {} spqrTopRecv_l2 e.ab e.retPost e.retPost
    (fun o _ => onExit o) blkId args).trans (by
      dsimp only [ProofLib.V4.wpBlockStep]; rw [hBlk]; dsimp only
      rw [(progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o)).emitLeak_erased]
      exact emp_sepConj _)

omit [SepPersistent ctx] in
private theorem topApiWP_elimBupd_pure1_load (e : TopApiVDecEnv F K m d) {blkId : BlockId} {vs : List Val}
    {params : List ProofLib.V4.Ty} {pop : ProofLib.V4.CorePureOp} {argVars : List ProofLib.V4.VarId}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {term : ProofLib.V4.Term}
    (hBlk : spqrTopRecv_l2.blocks[blkId]? = some ⟨params, .pure pop argVars :: .load w addrVar :: rest, term⟩) :
    AtomSep.IPM.ElimBupd (TopApiWP e blkId vs) := by
  rw [topApiWP_eq_enter e hBlk]
  exact @ProofLib.Core.V5.instElimBupdWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _
    (ProofLib.Core.V5.instElimBupdWpOpsLoad _ _ _ _ _ _ _ _ _ _)

omit [SepPersistent ctx] in
private theorem topApiWP_elimUninit_pure1_load (e : TopApiVDecEnv F K m d) {blkId : BlockId} {vs : List Val}
    {params : List ProofLib.V4.Ty} {pop : ProofLib.V4.CorePureOp} {argVars : List ProofLib.V4.VarId}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {term : ProofLib.V4.Term}
    (hBlk : spqrTopRecv_l2.blocks[blkId]? = some ⟨params, .pure pop argVars :: .load w addrVar :: rest, term⟩) :
    AtomSep.IPM.ElimUninit (TopApiWP e blkId vs) := by
  rw [topApiWP_eq_enter e hBlk]
  exact @ProofLib.Core.V5.instElimUninitWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _
    (ProofLib.Core.V5.instElimUninitWpOpsLoad _ _ _ _ _ _ _ _ _ _)

private theorem call_pre_intro {Pre S F : SepProp} {φ : Prop}
    (hPull : Pre ⊢ S ∗ F) (hPure : φ) : Pre ⊢ (⌜φ⌝ ∗ S) ∗ F :=
  Entails.trans hPull (sepConj_mono_left F (pure_sepConj_intro_left hPure Entails.rfl))

private theorem v5_exists_intro {α : Sort _} {Φ : α → SepProp} {P R Q : SepProp}
    (hp : P ⊢ (∃ₛ x, Φ x) ∗ R) (hk : ∀ x, (Φ x ∗ R) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hp ?_
  rw [sepExists_sepConj_left]
  exact sepExists_elim hk

private theorem v5_pure_intro {φ : Prop} {P R Q : SepProp}
    (hp : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → R ⊢ Q) : P ⊢ Q :=
  Entails.trans hp (pure_sepConj_elim_left hk)

omit [SepPersistent ctx] in
private theorem topApiWP_elimBupd_pure2_load (e : TopApiVDecEnv F K m d) {blkId : BlockId} {vs : List Val}
    {params : List ProofLib.V4.Ty} {p1 p2 : ProofLib.V4.CorePureOp} {a1 a2 : List ProofLib.V4.VarId}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {term : ProofLib.V4.Term}
    (hBlk : spqrTopRecv_l2.blocks[blkId]? = some ⟨params, .pure p1 a1 :: .pure p2 a2 :: .load w addrVar :: rest, term⟩) :
    AtomSep.IPM.ElimBupd (TopApiWP e blkId vs) := by
  rw [topApiWP_eq_enter e hBlk]
  exact @ProofLib.Core.V5.instElimBupdWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _
    (@ProofLib.Core.V5.instElimBupdWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _
      (ProofLib.Core.V5.instElimBupdWpOpsLoad _ _ _ _ _ _ _ _ _ _))

omit [SepPersistent ctx] in
private theorem topApiWP_elimBupd_pure3_call (e : TopApiVDecEnv F K m d) {blkId : BlockId} {vs : List Val}
    {params : List ProofLib.V4.Ty} {p1 p2 p3 : ProofLib.V4.CorePureOp} {a1 a2 a3 : List ProofLib.V4.VarId}
    {sym : ProofLib.V4.SymId} {cc : ProofLib.V4.CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {term : ProofLib.V4.Term}
    (hBlk : spqrTopRecv_l2.blocks[blkId]? = some ⟨params, .pure p1 a1 :: .pure p2 a2 :: .pure p3 a3 :: .call sym cc argVars :: rest, term⟩) :
    AtomSep.IPM.ElimBupd (TopApiWP e blkId vs) := by
  rw [topApiWP_eq_enter e hBlk]
  exact @ProofLib.Core.V5.instElimBupdWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _
    (@ProofLib.Core.V5.instElimBupdWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _
      (@ProofLib.Core.V5.instElimBupdWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _
        (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch topApiProg (topApiExt F K pl m d) {} e.ab
          (fun o _ => onExit o) sym cc argVars rest _ _)))

omit [SepPersistent ctx] in
private theorem topApiWP_elimUninit_pure3_call (e : TopApiVDecEnv F K m d) {blkId : BlockId} {vs : List Val}
    {params : List ProofLib.V4.Ty} {p1 p2 p3 : ProofLib.V4.CorePureOp} {a1 a2 a3 : List ProofLib.V4.VarId}
    {sym : ProofLib.V4.SymId} {cc : ProofLib.V4.CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {term : ProofLib.V4.Term}
    (hBlk : spqrTopRecv_l2.blocks[blkId]? = some ⟨params, .pure p1 a1 :: .pure p2 a2 :: .pure p3 a3 :: .call sym cc argVars :: rest, term⟩) :
    AtomSep.IPM.ElimUninit (TopApiWP e blkId vs) := by
  rw [topApiWP_eq_enter e hBlk]
  exact @ProofLib.Core.V5.instElimUninitWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _
    (@ProofLib.Core.V5.instElimUninitWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _
      (@ProofLib.Core.V5.instElimUninitWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _
        (ProofLib.Core.V5.instElimUninitWpOpsProgCall arm64V4Arch topApiProg (topApiExt F K pl m d) {} e.ab
          (fun o _ => onExit o) sym cc argVars rest _ _)))

omit [SepPersistent ctx] in
private theorem elimBupd_wpOps_pures (e : TopApiVDecEnv F K m d)
    (ops : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    (hPure : ops.all (fun | .pure _ _ => true | _ => false) = true)
    (hk : ∀ env', AtomSep.IPM.ElimBupd (k env')) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o) ops env k) := by
  induction ops generalizing env with
  | nil => exact @ProofLib.Core.V5.instElimBupdWpOpsNil SepProp _ _ _ _ _ _ _ (hk env)
  | cons op rest ih =>
    cases op with
    | pure pop args =>
      simp only [List.all_cons, Bool.true_and] at hPure
      exact @ProofLib.Core.V5.instElimBupdWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _ (ih _ hPure)
    | _ => simp at hPure

omit [SepPersistent ctx] in
private theorem elimUninit_wpOps_pures (e : TopApiVDecEnv F K m d)
    (ops : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    (hPure : ops.all (fun | .pure _ _ => true | _ => false) = true)
    (hk : ∀ env', AtomSep.IPM.ElimUninit (k env')) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o) ops env k) := by
  induction ops generalizing env with
  | nil => exact @ProofLib.Core.V5.instElimUninitWpOpsNil SepProp _ _ _ _ _ _ _ (hk env)
  | cons op rest ih =>
    cases op with
    | pure pop args =>
      simp only [List.all_cons, Bool.true_and] at hPure
      exact @ProofLib.Core.V5.instElimUninitWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _ (ih _ hPure)
    | _ => simp at hPure

omit [SepPersistent ctx] in
private theorem topApiWP_elimBupd_pures_condBr (e : TopApiVDecEnv F K m d) {blkId t1 t2 : BlockId} {vs : List Val}
    {params : List ProofLib.V4.Ty} {ops : List ProofLib.V4.Op}
    {c : ProofLib.V4.VarId} {a1 a2 : List ProofLib.V4.VarId}
    (hBlk : spqrTopRecv_l2.blocks[blkId]? = some ⟨params, ops, .condBr c t1 a1 t2 a2⟩)
    (hPure : ops.all (fun | .pure _ _ => true | _ => false) = true)
    (ht1 : ∀ xs, AtomSep.IPM.ElimBupd (TopApiWP e t1 xs))
    (ht2 : ∀ xs, AtomSep.IPM.ElimBupd (TopApiWP e t2 xs)) :
    AtomSep.IPM.ElimBupd (TopApiWP e blkId vs) := by
  rw [topApiWP_eq_enter e hBlk]
  exact elimBupd_wpOps_pures e ops vs.reverse _ hPure (fun _ =>
    @ProofLib.Core.V5.instElimBupdWpTermCondBr SepProp _ _ _ _ _ _ _ _ _ _ _ _ (ht1 _) (ht2 _))

omit [SepPersistent ctx] in
private theorem topApiWP_elimUninit_pures_condBr (e : TopApiVDecEnv F K m d) {blkId t1 t2 : BlockId} {vs : List Val}
    {params : List ProofLib.V4.Ty} {ops : List ProofLib.V4.Op}
    {c : ProofLib.V4.VarId} {a1 a2 : List ProofLib.V4.VarId}
    (hBlk : spqrTopRecv_l2.blocks[blkId]? = some ⟨params, ops, .condBr c t1 a1 t2 a2⟩)
    (hPure : ops.all (fun | .pure _ _ => true | _ => false) = true)
    (ht1 : ∀ xs, AtomSep.IPM.ElimUninit (TopApiWP e t1 xs))
    (ht2 : ∀ xs, AtomSep.IPM.ElimUninit (TopApiWP e t2 xs)) :
    AtomSep.IPM.ElimUninit (TopApiWP e blkId vs) := by
  rw [topApiWP_eq_enter e hBlk]
  exact elimUninit_wpOps_pures e ops vs.reverse _ hPure (fun _ =>
    @ProofLib.Core.V5.instElimUninitWpTermCondBr SepProp _ _ _ _ _ _ _ _ _ _ _ _ (ht1 _) (ht2 _))

omit [SepPersistent ctx] in
private theorem topApiWP_elimBupd_b87 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 87 vs) :=
  topApiWP_elimBupd_pures_condBr e (spqrTopRecv_l2_blk (bid := 87) rfl rfl) (by decide)
    (fun _ => topApiWP_elimBupd_pure3_call e (spqrTopRecv_l2_blk (bid := 50) rfl rfl))
    (fun _ => topApiWP_elimBupd_pure1_load e (spqrTopRecv_l2_blk (bid := 88) rfl rfl))

omit [SepPersistent ctx] in
private theorem topApiWP_elimUninit_b87 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimUninit (TopApiWP e 87 vs) :=
  topApiWP_elimUninit_pures_condBr e (spqrTopRecv_l2_blk (bid := 87) rfl rfl) (by decide)
    (fun _ => topApiWP_elimUninit_pure3_call e (spqrTopRecv_l2_blk (bid := 50) rfl rfl))
    (fun _ => topApiWP_elimUninit_pure1_load e (spqrTopRecv_l2_blk (bid := 88) rfl rfl))

local instance instElimBupdTopApi18 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 18 vs) :=
  topApiWP_elimBupd_pure1_load e (spqrTopRecv_l2_blk (bid := 18) rfl rfl)

local instance instElimBupdTopApi79 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 79 vs) :=
  topApiWP_elimBupd_pure1_load e (spqrTopRecv_l2_blk (bid := 79) rfl rfl)

local instance instElimUninitTopApi79 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimUninit (TopApiWP e 79 vs) :=
  topApiWP_elimUninit_pure1_load e (spqrTopRecv_l2_blk (bid := 79) rfl rfl)

local instance instElimBupdTopApi87 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 87 vs) :=
  topApiWP_elimBupd_b87 e vs

local instance instElimUninitTopApi87 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimUninit (TopApiWP e 87 vs) :=
  topApiWP_elimUninit_b87 e vs

local instance instElimUninitTopApi43 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimUninit (TopApiWP e 43 vs) :=
  topApiWP_elimUninit_pure1_load e (spqrTopRecv_l2_blk (bid := 43) rfl rfl)

local instance instElimUninitTopApi44 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimUninit (TopApiWP e 44 vs) :=
  topApiWP_elimUninit_pure1_load e (spqrTopRecv_l2_blk (bid := 44) rfl rfl)

private def opsStartsEffect : List ProofLib.V4.Op → Bool
  | .pure _ _ :: rest => opsStartsEffect rest
  | .load _ _ :: _ | .store _ _ _ :: _ | .call _ _ _ :: _ => true
  | _ => false

omit [SepPersistent ctx] in
private theorem elimBupd_wpOps_of_effect (e : TopApiVDecEnv F K m d)
    (ops : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    (hEff : opsStartsEffect ops = true) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased topApiProg (topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (topApiExt F K pl m d) {} e.ab (fun o _ => onExit o) ops env k) := by
  induction ops generalizing env with
  | nil => simp [opsStartsEffect] at hEff
  | cons op rest ih =>
    cases op with
    | pure pop args =>
      exact @ProofLib.Core.V5.instElimBupdWpOpsPure SepProp _ _ _ _ _ _ _ _ _ _ (ih _ hEff)
    | load w a =>
      exact ProofLib.Core.V5.instElimBupdWpOpsLoad _ _ _ _ _ _ _ _ _ _
    | store w a v =>
      exact ProofLib.Core.V5.instElimBupdWpOpsStore _ _ _ _ _ _ _ _ _ _ _
    | call sym cc args =>
      exact ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch topApiProg (topApiExt F K pl m d) {} e.ab
        (fun o _ => onExit o) sym cc args rest env k
    | _ => simp [opsStartsEffect] at hEff

omit [SepPersistent ctx] in
private theorem topApiWP_elimBupd_of_effect (e : TopApiVDecEnv F K m d) {blkId : BlockId} {vs : List Val}
    {b : V4Block} (hBlk : spqrTopRecv_l2.blocks[blkId]? = some b)
    (hEff : opsStartsEffect b.ops = true) :
    AtomSep.IPM.ElimBupd (TopApiWP e blkId vs) := by
  rw [topApiWP_eq_enter e hBlk]
  exact elimBupd_wpOps_of_effect e b.ops vs.reverse _ hEff

local instance instElimBupdTopApi30 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 30 vs) :=
  topApiWP_elimBupd_of_effect e (spqrTopRecv_l2_blk (bid := 30) rfl rfl) (by decide)

local instance instElimBupdTopApi34 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 34 vs) :=
  topApiWP_elimBupd_of_effect e (spqrTopRecv_l2_blk (bid := 34) rfl rfl) (by decide)

local instance instElimBupdTopApi35 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 35 vs) :=
  topApiWP_elimBupd_of_effect e (spqrTopRecv_l2_blk (bid := 35) rfl rfl) (by decide)

local instance instElimBupdTopApi40 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 40 vs) :=
  topApiWP_elimBupd_pures_condBr e (spqrTopRecv_l2_blk (bid := 40) rfl rfl) (by decide)
    (fun _ => topApiWP_elimBupd_of_effect e (spqrTopRecv_l2_blk (bid := 42) rfl rfl) (by decide))
    (fun _ => topApiWP_elimBupd_of_effect e (spqrTopRecv_l2_blk (bid := 41) rfl rfl) (by decide))

local instance instElimBupdTopApi42 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 42 vs) :=
  topApiWP_elimBupd_of_effect e (spqrTopRecv_l2_blk (bid := 42) rfl rfl) (by decide)

private theorem entails_if_rhs {P A B : SepProp} {c : Bool}
    (ht : c = true → P ⊢ A) (hf : c = false → P ⊢ B) :
    P ⊢ (if c = true then A else B) := by
  cases c with
  | true => exact ht rfl
  | false => exact hf rfl

local macro "v5_branch " h:ident : tactic =>
  `(tactic| refine entails_if_rhs (fun $h => ?_) (fun $h => ?_))

local macro "v5_sep_apply " t:term : tactic =>
  `(tactic| (first
    | sep_apply $t
    | (refine entails_bupd_of_elim ?_; sep_apply $t; refine Entails.trans ?_ (AtomSep.bupd_intro _))))

local macro "v5_exists " x:ident : tactic =>
  `(tactic| (
    repeat rw [sepConj_assoc]
    first
    | refine sepExists_elim fun $x => ?_
    | (rw [sepExists_sepConj_left]; refine sepExists_elim fun $x => ?_)))

local macro "v5_pure_left " h:rcasesPat : tactic =>
  `(tactic| (
    repeat rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun htmp => ?_; rcases htmp with $h))

local macro "v5_pure_left " h:ident : tactic =>
  `(tactic| (
    repeat rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun $h => ?_))

omit [SepPersistent ctx] in
private theorem retPost_of_exit_b51_bupd (e : TopApiVDecEnv F K m d) {P : SepProp} {pa' sa' : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa')
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa')
    (h : P ⊢ |==> (e.frame ∗ ptsToUninit e.ab0 4896 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa' sa')) : P ⊢ e.retPost [] := by
  have h51 : TopApiWP e 51 [] = e.retPost [] := by
    rw [topApiWP_eq_enter e (spqrTopRecv_l2_blk (bid := 51) rfl rfl)]; rfl
  rw [← h51]; exact exit_b51_bupd e hpa hsa h

private theorem optChainParams_unpack_none (p : BitVec 64) :
    OptChainParamsPBOwn p .full none ⊢
    ∃ₛ tail : List (BitVec 8), ⌜p.toNat + 12 ≤ 2 ^ 64 ∧ tail.length = 8⌝ ∗
      ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full tail := Entails.rfl

private theorem optChainParams_unpack_some (p : BitVec 64) (cp : ChainParamsPB) :
    OptChainParamsPBOwn p .full (some cp) ⊢
    ⌜p.toNat + 12 ≤ 2 ^ 64⌝ ∗ ptsToU32 p .full 1#32 ∗
      ptsToU32 (p + 4#64) .full cp.maxJump ∗ ptsToU32 (p + 8#64) .full cp.maxOooKeys := Entails.rfl

private theorem neg_b30 (e : TopApiVDecEnv F K m d)
    {pre : PqRatchetStatePB V1State} {preVnWord innerW0 : BitVec 64} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err .minimumVersion))
    (hinnerW : innerW0 = nicheMinus3Word ↔ (pre.inner.map PqRatchetState.Inner.v1) = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 30 [.int .w64 e.sretPtr, .int .w64 preVnWord, .int .w64 innerW0]
      (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord pre.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full pre.chain ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full (pre.inner.map PqRatchetState.Inner.v1) ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  sep_apply (uninit_split e.sretPtr 0x8 0x28 (by decide))
  sep_apply (uninit_split_off e.sretPtr 0x8 0x1 0x27 (by decide))
  sep_apply (uninit_split_off e.sretPtr 0x9 0x17 0x10 (by decide))
  prog_steps_block
  have h4344 := cleanup_b43_or_b44 e (vnWord := preVnWord) (innerWord := innerW0)
    (optVn := pre.versionNegotiation) (optCh := pre.chain)
    (optInner := pre.inner.map PqRatchetState.Inner.v1) (pa := pa) (sa := sa) hinnerW hpa hsa
  have hsle_iff : (1#64).sle preVnWord = !preVnWord.slt 1#64 := by
    simp only [BitVec.sle, BitVec.slt, show (1#64).toInt = 1 from rfl]
    by_cases h : preVnWord.toInt < 1
    · simp [h, show ¬ (1 ≤ preVnWord.toInt) by omega]
    · simp [h, show 1 ≤ preVnWord.toInt by omega]
  prog_branch
  · rename_i hbr
    have hf : BitVec.slt preVnWord 1#64 = false := by rw [hsle_iff] at hbr; simpa using hbr
    change _ ⊢ TopApiWP e 43 _
    prog_materialize (e.sretPtr + 0x9#64)
    intro errTail herrTail
    prog_materialize (e.sretPtr + 0x20#64)
    intro resTail hresTail
    sep_apply (pack_recvResult_err_tag m.Block e.sretPtr .minimumVersion errTail resTail
      e.hsret_bnd herrTail hresTail trivial)
    rw [← hrecv]; exact TopApiReaches.conseq (by sep_frame) (h4344.2 hf)
  · rename_i hbr
    have ht : BitVec.slt preVnWord 1#64 = true := by rw [hsle_iff] at hbr; simpa using hbr
    prog_steps_block
    change _ ⊢ TopApiWP e 44 _
    prog_materialize (e.sretPtr + 0x9#64)
    intro errTail herrTail
    prog_materialize (e.sretPtr + 0x20#64)
    intro resTail hresTail
    sep_apply (pack_recvResult_err_tag m.Block e.sretPtr .minimumVersion errTail resTail
      e.hsret_bnd herrTail hresTail trivial)
    rw [← hrecv]; exact TopApiReaches.conseq (by sep_frame) (h4344.1 ht)

private theorem neg_b34 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {pre : PqRatchetStatePB V1State} {pb : V1State}
    {remPtr preVnWord : BitVec 64} {frameRest : SepProp} {pa sa : Nat}
    (hmp : msgPreamble e.msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) e.stateBs = .ok pre)
    (hinner : pre.inner = some pb) (hv1 : mp.version = 1#8)
    (hmin_ok : ∀ vn, pre.versionNegotiation = some vn → ¬ (1#8 < vn.minVersion.truncate 8))
    (hrem_lt : mp.remaining.length < 2 ^ 63)
    (hrem_ne : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hrepack_frame : (ptsTo remPtr e.dqMsg mp.remaining ∗ frameRest) ⊢ e.frame)
    (hpa_ge : e.physAvail - d.decodePhys e.stateBs ≤ pa)
    (hsa_ge : e.slotsAvail - d.decodeSlots e.stateBs ≤ sa)
    (hpa_le : pa ≤ e.physAvail) :
    TopApiReaches e 34
      [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64), .int .w64 (BitVec.zeroExtend 64 mp.index),
       .int .w64 mp.epoch, .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
       .int .w64 preVnWord, .int .w64 (e.ab 0 + 0x790#64)]
      (frameRest ∗ ptsTo remPtr e.dqMsg mp.remaining ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord pre.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full pre.chain ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  let stPb : PqRatchetState := pbToPqRatchetState pre
  sep_apply (optVnWord_to_pb m.Block (e.ab 0) preVnWord pre.versionNegotiation)
  sep_apply (show (OptVersionNegotiationPBOwn m.Block (e.ab 0) .full pre.versionNegotiation ∗
      OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full pre.chain ∗
      V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full pb) ⊢
      PqRatchetStatePBOwn m.Block (e.ab 0) .full stPb by
    refine Entails.trans ?_ (pqRatchetState_pack_3 m.Block (e.ab 0) stPb (by have h := e.ab0_bnd; dsimp only [TopApiVDecEnv.ab0] at h; omega))
    simp only [stPb, pbToPqRatchetState, hinner, Option.map, OptPqRatchetInnerPBOwn]; exact Entails.rfl)
  sep_apply (e.hrel.reloc_pq_pb stPb (e.ab 0) (by have h := e.ab0_bnd; dsimp only [TopApiVDecEnv.ab0] at h; omega))
  v5_exists pqBs; v5_exists H_pq; v5_pure_left ⟨hpqLen, hpqRepack⟩
  sep_apply (uninit_split_off (e.ab 0) 0x160 0x160 0x1060 (by decide))
  prog_steps_block
  dsimp only [TopApiVDecEnv.ctxBlock]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [_, _, _]) rfl (topApiExt_memcpy .full pqBs) rfl rfl
  · dsimp only [TopApiVDecBase.topApiRegsOf, memcpyUninitSpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [hpqLen]
    apply call_pre_intro
    · sep_cancel; exact Entails.rfl
    · exact ⟨rfl, e.ab0_off_bnd 0x160 0x160 (by decide),
        by have h := e.ab0_bnd; dsimp only [TopApiVDecEnv.ab0] at h; simp only [BitVec.toNat_ofNat]; omega⟩
  intro _
  dsimp only [TopApiVDecBase.topApiRegsOf, memcpyUninitSpec, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  v5_sep_apply (forget_ptsTo hpqLen (p := e.ab 0))
  sep_apply (hpqRepack (e.ab 0 + 0x160#64) (e.ab0_off_bnd 0x160 0x160 (by decide)))
  sep_apply (pqRatchetState_split_3 m.Block (e.ab 0 + 0x160#64) stPb)
  simp only [stPb, pbToPqRatchetState, hinner, Option.map, BitVec.add_assoc]
  sep_apply (optVnPB_to_word m.Block (e.ab 0 + 0x160#64) pre.versionNegotiation)
  v5_exists curVnWord
  sep_apply (optPqInner_unpack_word0 m.Block (e.ab 0 + 0x1e0#64) (some (.v1 pb)) (e.ab0_off_bnd 0x1e0 0xe0 (by decide)))
  v5_exists inW0; v5_exists inTail; v5_exists H_in; v5_pure_left ⟨_, hinW0, hinRepack⟩
  prog_steps_block
  prog_branch
  · rename_i hbr
    sep_apply (hinRepack (e.ab 0 + 0x1e0#64) (e.ab0_off_bnd 0x1e0 0xe0 (by decide)))
    dsimp only [OptPqRatchetInnerPBOwn]
    have hrecv_v1 := recv_eq_v1_eq F K hmp hdec hinner hv1 hmin_ok
    have hphys_v1 : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs + recvV1PhysNeed d mp pre :=
      recvCost_eq_v1_eq F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
        d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys d.chainNewPhys
        d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys hmp hdec hinner hv1 hmin_ok
    have hslots_v1 : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs + recvV1SlotsNeed d mp pre :=
      recvCost_eq_v1_eq F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
        d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots d.chainNewSlots
        d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots hmp hdec hinner hv1 hmin_ok
    have hpa_need := e.hphys; have hsa_need := e.hslots
    rw [hphys_v1] at hpa_need; rw [hslots_v1] at hsa_need
    sep_apply (show ptsToUninit (e.ab 0) 0x160 ⊢
        PreResidualOwn m.Block (e.ab 0) 0#64 preVnWord none pb by
      simp only [PreResidualOwn, ↓reduceIte]; exact Entails.rfl)
    exact TopApiReaches.conseq (by sep_frame)
      (v1_b62 e (mp := mp) (statePb := pre) (pb := pb) (remPtr := remPtr) (curVnWord := curVnWord)
        (dropFlag := 0#64) (preVnWord := preVnWord) (preVn := none) (preV1 := pb) (frameRest := frameRest)
        (pa := pa) (sa := sa) hrecv_v1 hinner hrem_lt hrem_ne hrepack_frame
        (by omega) (by omega) (by rw [hphys_v1]; omega) (by rw [hslots_v1]; omega) hpa_le)
  · rename_i hbr
    exfalso
    have hnone := hinW0.mp ((add3_beq_zero_iff inW0).mp (by simpa using hbr))
    cases hnone

omit [SepPersistent ctx] in
set_option maxHeartbeats 800000 in
private theorem neg_b77 (e : TopApiVDecEnv F K m d)
    {vn : VersionNegotiationPB} {pb : V1State} {ch1 : Chain} {rawKey : List (BitVec 8)}
    {preVnWord : BitVec 64} {pa sa : Nat}
    (hrecv_ok : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      .ok { key := some rawKey,
            state := encodeState { chain := some ch1.intoPb, versionNegotiation := some vn,
                                   inner := some (.v1 pb) } })
    (hpa_ci : d.chainIntoPbPhys ch1 +
      d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) } ≤ pa)
    (hsa_ci : d.chainIntoPbSlots ch1 +
      d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) } ≤ sa)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - d.chainIntoPbPhys ch1 -
        d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) })
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - d.chainIntoPbSlots ch1 -
        d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) })
    (hpa_le : pa ≤ e.physAvail) :
    (|==> (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some vn) ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x160 ∗
        ChainOwn m.Block (e.ab 0 + 0x2c0#64) .full ch1 ∗
        ptsToUninit (e.ab 0 + 0x318#64) 0x838 ∗
        SpqrByteVecOwn m.Block (e.ab 0 + 0xb50#64) .full rawKey ∗
        ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa)) ⊢
    TopApiWP e 77
      [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 0x790#64), .int .w64 (e.ab 0 + 0xb50#64)] := by
  let stOut : PqRatchetState :=
    { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }
  prog_enter
  dsimp only [TopApiVDecEnv.ctxBlock]
  apply entails_of_bupd_left
  sep_apply (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0xb50#64) rawKey)
  v5_exists rk16; v5_exists rk8; v5_exists H_rk; v5_pure_left hrkPack
  have ha_b60 : ptsToU64 ((e.ab 0 + 0xb50#64) + 16#64) .full rk8 = ptsToU64 (e.ab 0 + 0xb60#64) .full rk8 := by
    rw [BitVec.add_assoc]; rfl
  sep_rw [ha_b60]
  sep_apply (uninit_split_off (e.ab 0) 0x318 0x58 0x7e0 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x370 0x10 0x7d0 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x380 0x8 0x7c8 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x388 0x408 0x3c0 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x790 0x30 0x390 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x7c0 0x50 0x340 (by decide))
  prog_steps_block
  v5_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) rk16)
  v5_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) rk8)
  sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
  have hch_max : 112 * ch1.links.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ :=
    opt_req_le_max_of_phys_avail (pa := e.physAvail)
      (le_trans (d.chainIntoPb_phys_ge ch1) (by omega)) e.hmax
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (xs := [_]) rfl
    (topApiExt_chainIntoPb (e.ab 0 + 0x2c0#64) (e.ab 0 + 0x7c0#64) ch1 pa sa) rfl rfl
  · dsimp only [TopApiVDecBase.topApiRegsOf, chainIntoPbCallSpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    apply call_pre_intro
    · sep_cancel; exact Entails.rfl
    · exact ⟨rfl, by bv_solve, e.ab0_off_bnd 0x2c0 0x58 (by decide), e.ab0_off_al8 0x2c0 (by decide) (by decide),
        e.ab0_off_bnd 0x7c0 0x50 (by decide), e.ab0_off_al8 0x7c0 (by decide) (by decide),
        hch_max, by omega, by omega⟩
  dsimp only [TopApiVDecBase.topApiRegsOf, chainIntoPbCallSpec, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  v5_exists pa1; v5_exists sa1; v5_pure_left ⟨hpa1, hsa1⟩
  sep_apply (optVnWord_to_pb m.Block (e.ab 0) preVnWord (some vn))
  sep_apply (e.hrel.reloc_vn (some vn) (e.ab 0) (by have h := e.ab0_bnd; dsimp only [TopApiVDecEnv.ab0] at h; omega))
  v5_exists vnBs; v5_exists H_vn; v5_pure_left ⟨hvnLen, hvnRepack⟩
  sep_apply (e.hrel.reloc_v1_pb pb (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0 (by decide)))
  v5_exists v1Bs; v5_exists H_v1; v5_pure_left ⟨hv1Len, hv1Repack⟩
  have hvn_base : ptsTo (e.ab 0) .full vnBs = ptsTo (e.ab 0 + BitVec.ofNat 64 0) .full vnBs := by
    simp only [BitVec.add_zero]
  sep_rw [hvn_base, ptsTo_48_split3_off (e.ab 0) 0 vnBs hvnLen]
  simp only [BitVec.add_zero]
  sep_rw [ptsTo_224_split14_off (e.ab 0) 0x80 v1Bs hv1Len]
  sep_apply (uninit_split_off (e.ab 0) 0x790 0x10 0x20 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x7a0 0x10 0x10 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x810 0xe0 0x260 (by decide))
  sep_apply (uninit_split14_off (e.ab 0) 0x810)
  prog_steps_block
  have hrejoin_vn :
      (ptsTo (e.ab 0 + 0x790#64) .full (leBytes128 (word128OfBytesLE (vnBs.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7a0#64) .full (leBytes128 (word128OfBytesLE ((vnBs.drop 16).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7b0#64) .full (leBytes128 (word128OfBytesLE (vnBs.drop 32) 0))) ⊢
      ptsTo (e.ab 0 + 0x790#64) .full vnBs := by
    rw [ptsTo_48_split3_off (e.ab 0) 0x790 vnBs hvnLen]; exact Entails.rfl
  have hforget_vn :
      (ptsTo (e.ab 0) .full (leBytes128 (word128OfBytesLE (vnBs.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x10#64) .full (leBytes128 (word128OfBytesLE ((vnBs.drop 16).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x20#64) .full (leBytes128 (word128OfBytesLE (vnBs.drop 32) 0))) ⊢
      |==> ptsToUninit (e.ab 0) 48 := by
    have h0 := ptsTo_48_split3_off (e.ab 0) 0 vnBs hvnLen
    simp only [BitVec.add_zero] at h0
    rw [← h0]; exact forget_ptsTo hvnLen
  sep_apply hrejoin_vn; v5_sep_apply hforget_vn
  sep_apply (ptsTo_224_rejoin14_off (e.ab 0) 0x810 v1Bs hv1Len)
  v5_sep_apply (ptsTo_224_forget14_off (e.ab 0) 0x80 v1Bs hv1Len)
  sep_apply (hvnRepack (e.ab 0 + 0x790#64) (e.ab0_off_bnd 0x790 48 (by decide)))
  sep_apply (hv1Repack (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0 (by decide)))
  have hpack_pq :
      (OptVersionNegotiationPBOwn m.Block (e.ab 0 + 0x790#64) .full (some vn) ∗
        ChainPBOwn m.Block (e.ab 0 + 0x7c0#64) .full ch1.intoPb ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x810#64) .full pb) ⊢
      PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full stOut := by
    refine Entails.trans ?_ (pqRatchetState_pack_3 m.Block (e.ab 0 + 0x790#64) stOut (e.ab0_off_bnd 0x790 0x160 (by decide)))
    simp only [stOut, OptChainPBOwn, OptPqRatchetInnerPBOwn, BitVec.add_assoc]; exact Entails.rfl
  sep_apply hpack_pq
  sep_apply (uninit_split_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0xb68 0x10 0x7a8 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0xb78 0x8 0x7a0 (by decide))
  have henc_len : (encodeState stOut).length < 2 ^ 62 :=
    recv_encode_len_lt F K e.hstate_lt32 hrecv_ok
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [_, _]) rfl
    (topApiExt_encodeToVec (e.ab 0 + 0xb50#64) (e.ab 0 + 0x790#64) .full stOut pa1 sa1) rfl rfl
  · dsimp only [TopApiVDecBase.topApiRegsOf, pqRatchetEncodeToVecSpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    apply call_pre_intro
    · sep_cancel; exact Entails.rfl
    · exact ⟨rfl, rfl, e.ab0_off_bnd 0xb50 24 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide),
        e.ab0_off_bnd 0x790 0x160 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide),
        henc_len, by dsimp only [stOut]; omega, by dsimp only [stOut]; omega⟩
  dsimp only [TopApiVDecBase.topApiRegsOf, pqRatchetEncodeToVecSpec, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  v5_exists pa2; v5_exists sa2; v5_pure_left ⟨hpa2, hsa2⟩
  sep_apply (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0xb50#64) (encodeState stOut))
  v5_exists st16; v5_exists st8; v5_exists H_st; v5_pure_left hstPack
  have ha_b60' : ptsToU64 ((e.ab 0 + 0xb50#64) + 16#64) .full st8 = ptsToU64 (e.ab 0 + 0xb60#64) .full st8 := by
    rw [BitVec.add_assoc]; rfl
  sep_rw [ha_b60']
  prog_steps_block
  let mid32 : List (BitVec 8) := leBytes64 st8 ++ leBytes128 rk16 ++ leBytes64 rk8
  have hmid32 : mid32.length = 32 := by simp [mid32, leBytes64_length, leBytes128_length]
  have hreslice_b60 :
      (ptsToU64 (e.ab 0 + 0xb60#64) .full st8 ∗
        ptsTo (e.ab 0 + 0xb68#64) .full (leBytes128 rk16) ∗
        ptsToU64 (e.ab 0 + 0xb78#64) .full rk8) ⊢
      ptsTo (e.ab 0 + 0xb60#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
      ptsTo (e.ab 0 + 0xb70#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)) := by
    have ha1 : (e.ab 0 + 0xb60#64) + BitVec.ofNat 64 8 = e.ab 0 + 0xb68#64 := by bv_solve
    have ha2 : (e.ab 0 + 0xb60#64) + BitVec.ofNat 64 24 = e.ab 0 + 0xb78#64 := by bv_solve
    have ha3 : (e.ab 0 + 0xb60#64) + BitVec.ofNat 64 16 = e.ab 0 + 0xb70#64 := by bv_solve
    have hj : (ptsToU64 (e.ab 0 + 0xb60#64) .full st8 ∗
        ptsTo (e.ab 0 + 0xb68#64) .full (leBytes128 rk16) ∗
        ptsToU64 (e.ab 0 + 0xb78#64) .full rk8) = ptsTo (e.ab 0 + 0xb60#64) .full mid32 := by
      dsimp only [mid32, ptsToU64]
      rw [ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        List.length_append, leBytes64_length, leBytes128_length, ha1, ha2, sepConj_assoc]
    rw [hj, ptsTo_split_len 16 (by omega) (by omega), ha3,
      ← ptsTo_take16_eq_leBytes128 (bs := mid32.take 16) (by simp; omega),
      ← ptsTo_take16_eq_leBytes128 (bs := mid32.drop 16) (by simp; omega)]
    exact Entails.rfl
  sep_apply hreslice_b60
  sep_apply (uninit_split e.sretPtr 0x10 0x20 (by decide))
  sep_apply (uninit_split_off e.sretPtr 0x10 0x10 0x10 (by decide))
  prog_steps_block
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [_]) rfl
    (topApiExt_dropPqState (e.ab 0 + 0x790#64) stOut pa2 sa2) rfl rfl
  · dsimp only [TopApiVDecBase.topApiRegsOf, dropGlueSpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    apply call_pre_intro
    · sep_cancel; exact Entails.rfl
    · exact ⟨rfl, e.ab0_off_bnd 0x790 0x160 (by decide)⟩
  dsimp only [TopApiVDecBase.topApiRegsOf, dropGlueSpec, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  v5_exists pa3; v5_pure_left hpa3
  prog_steps_block
  have hpack_sret :
      (ptsTo e.sretPtr .full (leBytes128 st16) ∗
        ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
        ptsTo (e.sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)) ∗
        H_st ∗ H_rk) ⊢
      RecvResultOwn m.Block e.sretPtr .full
        (.ok { state := encodeState stOut, key := some rawKey }) := by
    have h16_mid :
        (ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
          ptsTo (e.sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) =
        (ptsToU64 (e.sretPtr + 0x10#64) .full st8 ∗
          ptsTo (e.sretPtr + 0x18#64) .full (leBytes128 rk16) ∗
          ptsToU64 (e.sretPtr + 0x28#64) .full rk8) := by
      have ha1 : (e.sretPtr + 0x10#64) + BitVec.ofNat 64 16 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : (e.sretPtr + 0x10#64) + BitVec.ofNat 64 8 = e.sretPtr + 0x18#64 := by rw [BitVec.add_assoc]; rfl
      have ha3 : (e.sretPtr + 0x10#64) + BitVec.ofNat 64 24 = e.sretPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      have hmid32 : mid32.length = 32 := by simp [mid32, leBytes64_length, leBytes128_length]
      have hl : ptsTo (e.sretPtr + 0x10#64) .full mid32 =
          (ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
            ptsTo (e.sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) := by
        rw [ptsTo_split_len 16 (by omega) (by omega), ha1,
          ← ptsTo_take16_eq_leBytes128 (bs := mid32.take 16) (by simp; omega),
          ← ptsTo_take16_eq_leBytes128 (bs := mid32.drop 16) (by simp; omega)]
      rw [← hl]; dsimp only [mid32, ptsToU64]
      rw [ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        List.length_append, leBytes64_length, leBytes128_length, ha2, ha3, sepConj_assoc]
    have ha_28 : (e.sretPtr + 0x18#64) + 16#64 = e.sretPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    have hsbnd1 : e.sretPtr.toNat + 24 ≤ 2 ^ 64 := by have := e.hsret_bnd; omega
    have hsbnd2 : (e.sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
      have h := e.hsret_bnd
      have h18 : (e.sretPtr + 0x18#64).toNat = e.sretPtr.toNat + 0x18 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      omega
    refine Entails.trans (by rw [ha_28, ← sepConj_assoc (ptsTo (e.sretPtr + 0x10#64) _ _), h16_mid]; sep_perm : _ ⊢
      (ptsTo e.sretPtr .full (leBytes128 st16) ∗ ptsToU64 (e.sretPtr + 16#64) .full st8 ∗ H_st) ∗
      (ptsTo (e.sretPtr + 0x18#64) .full (leBytes128 rk16) ∗ ptsToU64 ((e.sretPtr + 0x18#64) + 16#64) .full rk8 ∗ H_rk)) ?_
    exact Entails.trans (sepConj_mono (hstPack e.sretPtr hsbnd1)
      (Entails.trans (hrkPack (e.sretPtr + 0x18#64) hsbnd2) (spqrByteVec_to_opt_some _ _ _)))
      (pack_recvResult_ok_full m.Block e.sretPtr (encodeState stOut) (some rawKey) e.hsret_bnd)
  dsimp only [stOut] at hpa2 hsa2
  refine retPost_of_exit_b51_bupd e (pa' := pa3) (sa' := sa2) (by omega) (by omega) ?_
  sep_apply hpack_sret
  v5_sep_apply (forget_q128 (e.ab 0 + 0x370#64) rk16)
  v5_sep_apply (forget_u64 (e.ab 0 + 0x380#64) rk8)
  v5_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) st16)
  v5_sep_apply (forget_q128 (e.ab 0 + 0xb60#64) (word128OfBytesLE (mid32.take 16) 0))
  v5_sep_apply (forget_q128 (e.ab 0 + 0xb70#64) (word128OfBytesLE (mid32.drop 16) 0))
  sep_apply (uninit_merge (e.ab 0) 0x30 0x50 (by decide))
  sep_apply (uninit_merge (e.ab 0) 0x80 0xe0 (by decide))
  sep_apply (uninit_merge (e.ab 0) 0x160 0x160 (by decide))
  sep_apply (uninit_merge (e.ab 0) 0x2c0 0x58 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x370 0x10 0x8 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x318 0x58 0x18 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x318 0x70 0x408 (by decide))
  sep_apply (uninit_merge (e.ab 0) 0x318 0x478 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x790 0x160 0x260 (by decide))
  sep_apply (uninit_merge (e.ab 0) 0x790 0x3c0 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0xb60 0x10 0x10 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x20 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x30 0x7a0 (by decide))
  sep_apply (uninit_merge (e.ab 0) 0xb50 0x7d0 (by decide))
  rw [← hrecv_ok]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  sep_frame

set_option maxHeartbeats 400000 in
private theorem neg_b27 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {vn : VersionNegotiationPB} {pb : V1State} {ch0 : Chain}
    {chW0 preVnWord : BitVec 64} {pa sa : Nat}
    (hrecv_gt : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      (do
        let (chain1, rawKey) ←
          SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) 0#64 mp.index)
        let stOut : PqRatchetState :=
          { chain := some chain1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }
        .ok { key := some rawKey, state := encodeState stOut }))
    (hpa_rk : d.chainRecvKeyPhys ch0 0#64 mp.index +
      (match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
        | .error _ => 0
        | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
            d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) ≤ pa)
    (hsa_rk : d.chainRecvKeySlots ch0 0#64 mp.index +
      (match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
        | .error _ => 0
        | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
            d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) ≤ sa)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - (d.chainRecvKeyPhys ch0 0#64 mp.index +
        match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
        | .error _ => 0
        | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
            d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }))
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - (d.chainRecvKeySlots ch0 0#64 mp.index +
        match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
        | .error _ => 0
        | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
            d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }))
    (hpa_le : pa ≤ e.physAvail)
    {chTail : List (BitVec 8)} {H_ch : SepProp}
    (hchTail : chTail.length = 80)
    (hchRepack : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full chW0 ∗ ptsTo (dst + 8#64) .full chTail ∗ H_ch) ⊢ ChainOwn m.Block dst .full ch0) :
    (|==> (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some vn) ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗
        ptsTo (e.ab 0 + 0xb58#64) .full chTail ∗ H_ch ∗
        ptsToUninit (e.ab 0 + 0xba8#64) 0x778 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa)) ⊢
    TopApiWP e 27
      [.int .w64 chW0, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
       .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 (e.ab 0 + 0xb50#64),
       .int .w64 preVnWord, .int .w64 (e.ab 0 + 0x790#64), .int .w64 (e.ab 0 + 0x2c0#64)] := by
  prog_enter
  dsimp only [TopApiVDecEnv.ctxBlock]
  apply entails_of_bupd_left
  sep_rw [ptsTo_80_split5_off (e.ab 0) 0xb58 chTail hchTail]
  sep_apply (uninit_split_off (e.ab 0) 0x160 0x160 0x898 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x2c0 0x8 0x890 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x2c8 0x10 0x880 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x2d8 0x8 0x878 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x2e0 0x10 0x868 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x2f0 0x10 0x858 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x300 0x10 0x848 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x310 0x8 0x840 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x318 0x478 0x3c8 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x790 0x20 0x3a8 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0xba8 0x748 0x30 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
  have h12f0 : e.ab 0 + 4896#64 + 0xffffffffffffffd0#64 = e.ab 0 + 0x12f0#64 := by bv_solve
  have h0b58 : e.ab 0 + 0xb50#64 + 8#64 = e.ab 0 + 0xb58#64 := by bv_solve
  have h02c8 : e.ab 0 + 0x2c0#64 + 8#64 = e.ab 0 + 0x2c8#64 := by bv_solve
  have h02f0 : e.ab 0 + 0x2e0#64 + 0x10#64 = e.ab 0 + 0x2f0#64 := by bv_solve
  prog_steps_block
  sep_apply (ptsTo_80_rejoin5_off (e.ab 0) 0x2c8 chTail hchTail)
  v5_sep_apply (ptsTo_80_forget5_off (e.ab 0) 0xb58 chTail hchTail)
  v5_sep_apply (forget_q128 (e.ab 0 + 0x12f0#64) (word128OfBytesLE (chTail.take 16) 0))
  sep_apply (uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0xba8 0x748 0x30 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0xb58 0x50 0x778 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x7b0 0x3a0 0x8 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x8 0x7c8 (by decide))
  sep_apply (show (ptsToU64 (e.ab 0 + 0x2c0#64) .full chW0 ∗ ptsTo (e.ab 0 + 0x2c8#64) .full chTail ∗ H_ch) ⊢
      ChainOwn m.Block (e.ab 0 + 0x2c0#64) .full ch0 by
    rw [← h02c8]; exact hchRepack (e.ab 0 + 0x2c0#64) (e.ab0_off_bnd 0x2c0 0x58 (by decide)))
  have hnp_rk : !(SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) 0#64 mp.index)).isPanic = true := by
    have hnp := e.hno_panic; rw [hrecv_gt] at hnp
    cases hrk : ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
    | ok _ => rfl
    | error e1 =>
      cases e1 with
      | err _ => rfl
      | panic _ =>
        rw [hrk] at hnp
        simp [SpqrApiResult.ofChainResult, SpqrApiResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.SpqrApiError.ofChainError,
          CryptoVerification.LibsignalSpqrV1.SpqrApiError.isPanic,
          Bind.bind, Except.bind] at hnp
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [_, _, _, _]) rfl
    (topApiExt_chainRecvKey (e.ab 0 + 0x790#64) (e.ab 0 + 0x2c0#64) ch0 0#64 mp.index pa sa) rfl rfl
  · dsimp only [TopApiVDecBase.topApiRegsOf, chainRecvKeySpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    apply call_pre_intro
    · sep_cancel; exact Entails.rfl
    · exact ⟨rfl, rfl, rfl, by bv_solve,
        e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x20 (by decide),
        e.ab0_off_nz 0x2c0 (by decide), e.ab0_off_al8 0x2c0 (by decide) (by decide), e.ab0_off_bnd 0x2c0 0x58 (by decide),
        hnp_rk, by omega, by omega⟩
  dsimp only [TopApiVDecBase.topApiRegsOf, chainRecvKeySpec, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  v5_exists pa1; v5_exists sa1; v5_pure_left ⟨hpa1, hsa1⟩
  cases hrk : ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
  | error e1 =>
    cases e1 with
    | panic msg =>
      rw [hrk] at hnp_rk; exfalso
      simp [SpqrApiResult.ofChainResult, SpqrApiResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.SpqrApiError.ofChainError,
        CryptoVerification.LibsignalSpqrV1.SpqrApiError.isPanic] at hnp_rk
    | err err =>
      rw [hrk] at hpa_rk hsa_rk hpa_fin hsa_fin hrecv_gt
      dsimp only [SpqrApiResult.ofChainResult, CryptoVerification.LibsignalSpqrV1.SpqrApiError.ofChainError,
        ChainRecvKeyPostOwn, ByteVecResultOwn] at *
      simp only [Nat.add_zero] at hpa_rk hsa_rk hpa_fin hsa_fin
      v5_exists chErr; v5_pure_left _
      sep_apply (uninit_split_off (e.ab 0) 0xb50 0x10 0x7c0 (by decide))
      sep_apply (uninit_split_off (e.ab 0) 0xb60 0x8 0x7b8 (by decide))
      sep_apply (spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0x790#64 + 8#64) err
        (by rw [BitVec.add_assoc]; exact e.ab0_off_bnd 0x798 24 (by decide)))
      v5_exists w16; v5_exists w8; v5_exists H_err; v5_pure_left hpack
      simp only [BitVec.add_assoc]
      prog_steps_block
      prog_enter
      sep_apply (uninit_split e.sretPtr 0x8 0x28 (by decide))
      sep_apply (uninit_split_off e.sretPtr 0x8 0x10 0x18 (by decide))
      sep_apply (uninit_split_off e.sretPtr 0x18 0x8 0x10 (by decide))
      prog_steps_block
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [_]) rfl
        (topApiExt_dropChain (e.ab 0 + 0x2c0#64) chErr pa1 sa1) rfl rfl
      · dsimp only [TopApiVDecBase.topApiRegsOf, dropGlueSpec, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        apply call_pre_intro
        · sep_cancel; exact Entails.rfl
        · exact ⟨rfl, e.ab0_off_bnd 0x2c0 88 (by decide)⟩
      dsimp only [TopApiVDecBase.topApiRegsOf, dropGlueSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      v5_exists pa2; v5_pure_left hpa2
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
      change _ ⊢ TopApiWP e 87 _
      prog_materialize (e.sretPtr + 0x20#64)
      intro resTail hresTail
      sep_apply (show ptsToU64 (e.sretPtr + 0x18#64) .full w8 ⊢ ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 w8) from Entails.rfl)
      sep_apply (pack_sret_err_16_8 m.Block e.sretPtr err w16 w8 resTail H_err e.hsret_bnd hresTail hpack)
      v5_sep_apply (forget_u64 (e.ab 0 + 0x790#64) 1#64)
      v5_sep_apply (forget_q128 (e.ab 0 + 0x798#64) w16)
      v5_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) w8)
      v5_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) w16)
      v5_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) w8)
      sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0x3a0 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x3c0 0x7d0 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x318 0x478 0xb90 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x2c0 0x58 0x1008 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x160 0x160 0x1060 (by decide))
      dsimp only [Bind.bind, Except.bind] at hrecv_gt
      rw [← hrecv_gt]
      exact Entails.trans (by sep_frame) (cleanup_b87 e (pa := pa2) (sa := sa1) (by omega) (by omega))
  | ok p =>
    rcases p with ⟨ch1, rawKey⟩
    rw [hrk] at hpa_rk hsa_rk hpa_fin hsa_fin hrecv_gt
    dsimp only [SpqrApiResult.ofChainResult, CryptoVerification.LibsignalSpqrV1.SpqrApiError.ofChainError,
      ChainRecvKeyPostOwn, ByteVecResultOwn] at *
    v5_pure_left _
    sep_apply (uninit_split_off (e.ab 0) 0xb50 0x10 0x7c0 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0xb60 0x8 0x7b8 (by decide))
    sep_apply (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0x790#64 + 8#64) rawKey)
    v5_exists rk16; v5_exists rk8; v5_exists H_rk; v5_pure_left hrkPack
    simp only [BitVec.add_assoc]
    prog_steps_block
    dsimp only [Bind.bind, Except.bind] at hrecv_gt
    have hpa_rk' : d.chainRecvKeyPhys ch0 0#64 mp.index +
        (d.chainIntoPbPhys ch1 + d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) ≤ pa := hpa_rk
    have hsa_rk' : d.chainRecvKeySlots ch0 0#64 mp.index +
        (d.chainIntoPbSlots ch1 + d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) ≤ sa := hsa_rk
    have hpa_fin' : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
        pa - (d.chainRecvKeyPhys ch0 0#64 mp.index +
          (d.chainIntoPbPhys ch1 + d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) })) := hpa_fin
    have hsa_fin' : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
        sa - (d.chainRecvKeySlots ch0 0#64 mp.index +
          (d.chainIntoPbSlots ch1 + d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) })) := hsa_fin
    refine Entails.trans ?_ (neg_b77 e (vn := vn) (pb := pb) (ch1 := ch1) (rawKey := rawKey)
      (preVnWord := preVnWord)
      (pa := pa - d.chainRecvKeyPhys ch0 0#64 mp.index)
      (sa := sa - d.chainRecvKeySlots ch0 0#64 mp.index)
      hrecv_gt (by omega) (by omega) (by omega) (by omega) (by omega))
    v5_sep_apply (forget_u64 (e.ab 0 + 0x790#64) 0#64)
    v5_sep_apply (forget_q128 (e.ab 0 + 0x798#64) rk16)
    v5_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) rk8)
    sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
    sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
    sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0x3a0 (by decide))
    sep_apply (uninit_merge_off (e.ab 0) 0x318 0x478 0x3c0 (by decide))
    have ha_b60 : (e.ab 0 + 0xb50#64) + 16#64 = e.ab 0 + 0xb60#64 := by bv_solve
    sep_apply (show (ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 rk16) ∗
        ptsToU64 (e.ab 0 + 0xb60#64) .full rk8 ∗ H_rk) ⊢
        SpqrByteVecOwn m.Block (e.ab 0 + 0xb50#64) .full rawKey by
      rw [← ha_b60]; exact hrkPack (e.ab 0 + 0xb50#64) (e.ab0_off_bnd 0xb50 24 (by decide)))
    sep_apply (m.Heap_mono hpa1 hsa1)
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    sep_frame

set_option maxHeartbeats 800000 in
private theorem neg_b24 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB} {pb : V1State}
    {preVnWord : BitVec 64} {pa sa : Nat}
    (hmp : msgPreamble e.msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) e.stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hgt : mp.version > 1#8)
    (hpa_gt : e.physAvail - d.decodePhys e.stateBs ≤ pa) (hsa_gt : e.slotsAvail - d.decodeSlots e.stateBs ≤ sa)
    (hpa_le : pa ≤ e.physAvail) :
    (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some vn) ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full pre.chain ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
    TopApiWP e 24
      [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
       .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 preVnWord,
       .int .w64 (e.ab 0 + 0x790#64), .int .w64 (e.ab 0 + 0x2c0#64)] := by
  have hrecv := recv_eq_greater F K hmp hdec hvn hinner hmin hgt
  have hphys_eq : recvPhysNeed d e.stateBs e.msgBs = _ :=
    recvBranchCost_eq_greater F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
      d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys d.chainNewPhys
      d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys hmp hdec hvn hinner hmin hgt
  have hslots_eq : recvSlotsNeed d e.stateBs e.msgBs = _ :=
    recvBranchCost_eq_greater F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
      d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots d.chainNewSlots
      d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots hmp hdec hvn hinner hmin hgt
  have hpa_need := e.hphys; have hsa_need := e.hslots
  rw [hphys_eq] at hpa_need; rw [hslots_eq] at hsa_need
  prog_enter
  dsimp only [TopApiVDecEnv.ctxBlock]
  sep_apply (optChainPB_unpack_word0 m.Block (e.ab 0 + 0x30#64) pre.chain)
  v5_exists chW0; v5_exists H_och; v5_pure_left ⟨hchW0, hrepack_och⟩
  prog_steps_block
  prog_branch
  · rename_i hbr
    have hch_none : pre.chain = none := hchW0.mp ((add1_beq_zero_iff chW0).mp hbr)
    sep_apply hrepack_och
    rw [hch_none] at hrecv hpa_need hsa_need ⊢
    prog_enter
    have hforget_none : OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full none ⊢ |==> ptsToUninit (e.ab 0 + 0x30#64) 0x50 := by
      unfold OptChainPBOwn; refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      have h2 : ptsTo (e.ab 0 + 0x30#64 + 8#64) .full t ⊢ |==> ptsToUninit (e.ab 0 + 0x38#64) 72 := by
        rw [BitVec.add_assoc]; exact forget_ptsTo ht
      exact Entails.trans (sepConj_mono (forget_u64 _ _) h2)
        (Entails.trans (bupd_sepConj _ _) (bupd_mono (uninit_merge_off (e.ab 0) 0x30 8 72 (by decide))))
    v5_sep_apply hforget_none
    sep_apply (optVnSome_unpack_fields m.Block (e.ab 0) preVnWord vn)
    v5_exists cap; v5_exists buf; v5_exists pad; v5_pure_left hvn_p
    prog_steps_block
    v5_branch hbr_dir
    · have hdir_none : Direction.fromI32? vn.direction = none :=
        (u32_hi1_iff_dir_none vn.direction).mp (by simpa [BitVec.ult, BitVec.lt_def] using hbr_dir)
      sep_apply (optVnSome_repack_fields m.Block (e.ab 0) preVnWord vn cap buf pad hvn_p)
      sep_apply (uninit_split_off (e.ab 0) 0x160 0x9f8 0x7c8 (by decide))
      sep_apply (uninit_split_off (e.ab 0) 0xb58 0x1 0x7c7 (by decide))
      sep_apply (uninit_split_off (e.ab 0) 0xb59 0x17 0x7b0 (by decide))
      prog_enter
      prog_steps_block
      change _ ⊢ TopApiWP e 79 _
      prog_materialize (e.ab 0 + 0xb59#64)
      intro errTail herrTail
      have ha_b59 : (e.ab 0 + 0xb58#64) + 1#64 = e.ab 0 + 0xb59#64 := by bv_solve
      sep_apply (show (ptsToU8 (e.ab 0 + 0xb58#64) .full 0#8 ∗ ptsTo (e.ab 0 + 0xb59#64) .full errTail) ⊢
          SpqrErrorOwn (e.ab 0 + 0xb58#64) .full .stateDecode by
        rw [← ha_b59]; exact pack_spqrError_tag (e.ab 0 + 0xb58#64) .stateDecode errTail
          (e.ab0_off_bnd 0xb58 24 (by decide)) herrTail trivial)
      have hcf : chainFrom (spqrHkdfWith F) none (some vn) = .error .stateDecode := by
        dsimp only [chainFrom, CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation]; rw [hdir_none]; rfl
      rw [hcf] at hrecv hpa_need hsa_need; rw [hdir_none] at hpa_need hsa_need
      exact Entails.trans (by sep_frame)
        (cleanup_b79 e hrecv (by rw [hphys_eq, hch_none, hdir_none, hcf]; dsimp only; omega)
          (by rw [hslots_eq, hch_none, hdir_none, hcf]; dsimp only; omega))
    · have hdir_some : ∃ dir, Direction.fromI32? vn.direction = some dir := by
        cases hd : Direction.fromI32? vn.direction with
        | some dir => exact ⟨dir, rfl⟩
        | none =>
          exfalso
          have h1 := (u32_hi1_iff_dir_none vn.direction).mpr hd
          have h2 : BitVec.ult 1#32 vn.direction = true := by simpa [BitVec.ult, BitVec.lt_def] using h1
          rw [hbr_dir] at h2; exact absurd h2 (by decide)
      rcases hdir_some with ⟨dir, hdir⟩
      cases hcp : vn.chainParams with
      | none =>
        sep_apply (optChainParams_unpack_none (e.ab 0 + 24#64))
        v5_exists cpTail; v5_pure_left ⟨hcp_b, hcp_t⟩
        prog_enter
        prog_steps_block
        sep_apply (show (ptsToU32 (e.ab 0 + 0x18#64) .full 0#32 ∗ ptsTo (e.ab 0 + 0x18#64 + 4#64) .full cpTail) ⊢
            OptChainParamsPBOwn (e.ab 0 + 24#64) .full vn.chainParams by
          rw [hcp]; dsimp only [OptChainParamsPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ cpTail)
          exact pure_sepConj_intro_left ⟨hcp_b, hcp_t⟩ Entails.rfl)
        sep_apply (optVnSome_repack_fields m.Block (e.ab 0) preVnWord vn cap buf pad hvn_p)
        sep_apply (uninit_split_off (e.ab 0) 0x160 0x9f8 0x7c8 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xb58 0x1 0x7c7 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xb59 0x17 0x7b0 (by decide))
        prog_enter
        prog_steps_block
        change _ ⊢ TopApiWP e 79 _
        prog_materialize (e.ab 0 + 0xb59#64)
        intro errTail herrTail
        have ha_b59 : (e.ab 0 + 0xb58#64) + 1#64 = e.ab 0 + 0xb59#64 := by bv_solve
        sep_apply (show (ptsToU8 (e.ab 0 + 0xb58#64) .full 0xf#8 ∗ ptsTo (e.ab 0 + 0xb59#64) .full errTail) ⊢
            SpqrErrorOwn (e.ab 0 + 0xb58#64) .full .chainNotAvailable by
          rw [← ha_b59]; exact pack_spqrError_tag (e.ab 0 + 0xb58#64) .chainNotAvailable errTail
            (e.ab0_off_bnd 0xb58 24 (by decide)) herrTail trivial)
        have hcf : chainFrom (spqrHkdfWith F) none (some vn) = .error .chainNotAvailable := by
          dsimp only [chainFrom, CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation]; rw [hdir, hcp]; rfl
        rw [hcf] at hrecv
        exact Entails.trans (by sep_frame)
          (cleanup_b79 e hrecv (by rw [hphys_eq, hch_none, hdir, hcp, hcf]; dsimp only; omega)
            (by rw [hslots_eq, hch_none, hdir, hcp, hcf]; dsimp only; omega))
      | some cp =>
        sep_apply (optChainParams_unpack_some (e.ab 0 + 24#64) cp)
        v5_pure_left hcp_b
        prog_enter
        prog_steps_block
        prog_enter
        have ha1c : e.ab 0 + 24#64 + 4#64 = e.ab 0 + 28#64 := by bv_solve
        have ha20 : e.ab 0 + 24#64 + 8#64 = e.ab 0 + 28#64 + 4#64 := by bv_solve
        rw [ha1c, ha20]
        sep_apply (uninit_split_off (e.ab 0) 0x160 0x9f0 0x7d0 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xb50 0x58 0x778 (by decide))
        let H_ak : SepProp := if cap = 0 then emp else ptsTo buf .full vn.authKey ∗
          ptsToUninit (buf + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗ m.Block buf cap
        have hbuf_split : H_ak ⊢
            ptsTo buf (.own Qp.half) vn.authKey ∗ (ptsTo buf (.own Qp.half) vn.authKey -∗ H_ak) := by
          dsimp only [H_ak]; by_cases hc0 : cap = 0
          · subst hc0
            have hnil : vn.authKey = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp only [↓reduceIte, hnil, AtomSep.ptsTo_nil]
            exact Entails.trans (by rw [emp_sepConj]; exact Entails.rfl)
              (sepConj_mono_right _ (AtomSep.sepImp_intro (by rw [emp_sepConj]; exact Entails.rfl)))
          · simp only [hc0, ↓reduceIte]
            have hsp : ptsTo buf .full vn.authKey =
                (ptsTo buf (.own Qp.half) vn.authKey ∗ ptsTo buf (.own Qp.half) vn.authKey) := by
              rw [show Dfrac.full = .own (Qp.half + Qp.half) from congrArg Dfrac.own Qp.full_eq_half_add_half,
                AtomSep.ptsTo_split_own]
            rw [hsp]
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo buf (.own Qp.half) vn.authKey ∗ _)
              (sepConj_mono_right _ (AtomSep.sepImp_intro (by sep_perm)))
        sep_apply hbuf_split
        prog_steps_block
        have hdir_t : BitVec.truncate 32 (BitVec.zeroExtend 64 vn.direction) = dir.toI32 := by
          have hd := dir_toNat_of_fromI32 hdir
          cases dir <;> simp only [Direction.toI32] at hd ⊢ <;> rw [hd] <;> rfl
        have hak_lt : vn.authKey.length < 2 ^ 63 :=
          Nat.lt_trans (decodeState_vn_authKey_lt62 e.hstate_lt32 hdec hvn) (by decide)
        have hpa_cn : d.chainNewPhys vn.authKey dir cp ≤ pa := by rw [hdir, hcp] at hpa_need; dsimp only at hpa_need; omega
        have hsa_cn : d.chainNewSlots vn.authKey dir cp ≤ sa := by rw [hdir, hcp] at hsa_need; dsimp only at hsa_need; omega
        apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [_, _, _, _, _, _]) rfl
          (topApiExt_chainNew (e.ab 0 + 0xb50#64) buf (.own Qp.half) vn.authKey dir cp pa sa) rfl rfl
        · dsimp only [TopApiVDecBase.topApiRegsOf, chainNewSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          apply call_pre_intro
          · sep_cancel; exact Entails.rfl
          · exact ⟨rfl, rfl, rfl, hdir_t, by bv_omega, by bv_omega,
              e.ab0_off_nz 0xb50 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide),
              e.ab0_off_bnd 0xb50 0x58 (by decide),
              hvn_p.2.2.2.2.2.1, hak_lt, by omega, hpa_cn, hsa_cn⟩
        intro _
        dsimp only [TopApiVDecBase.topApiRegsOf, chainNewSpec, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        v5_exists pa1; v5_exists sa1; v5_pure_left ⟨hpa1, hsa1⟩
        sep_apply (sepImp_mp_symm (ptsTo buf (.own Qp.half) vn.authKey) H_ak)
        dsimp only [H_ak]
        rw [← ha20, ← ha1c]
        sep_apply (show (ptsToU32 (e.ab 0 + 24#64) .full 1#32 ∗
            ptsToU32 (e.ab 0 + 24#64 + 4#64) .full cp.maxJump ∗
            ptsToU32 (e.ab 0 + 24#64 + 8#64) .full cp.maxOooKeys) ⊢
            OptChainParamsPBOwn (e.ab 0 + 24#64) .full vn.chainParams by
          rw [hcp]; dsimp only [OptChainParamsPBOwn]
          exact pure_sepConj_intro_left hcp_b Entails.rfl)
        sep_apply (optVnSome_repack_fields m.Block (e.ab 0) preVnWord vn cap buf pad hvn_p)
        have hcf_eq : chainFrom (spqrHkdfWith F) none (some vn) =
            Chain.new (spqrHkdfWith F) vn.authKey dir cp := by
          dsimp only [chainFrom, CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation]; rw [hdir, hcp]; rfl
        cases hcn : Chain.new (spqrHkdfWith F) vn.authKey dir cp with
        | error err =>
          sep_apply (show ChainResultOwn m.Block (e.ab 0 + 0xb50#64) .full (.error err) ⊢
              ∃ₛ pad56 : List (BitVec 8), ⌜(e.ab 0 + 0xb50#64).toNat + 88 ≤ 2 ^ 64 ∧ pad56.length = 56⌝ ∗
                ptsToU64 (e.ab 0 + 0xb50#64) .full vecNoneNicheWord ∗
                SpqrErrorOwn (e.ab 0 + 0xb50#64 + 8#64) .full err ∗
                ptsTo (e.ab 0 + 0xb50#64 + 32#64) .full pad56 from Entails.rfl)
          v5_exists pad56; v5_pure_left ⟨_, hpad56⟩
          prog_steps_block
          v5_branch hbr_cn
          · exfalso; exact absurd hbr_cn (by decide)
          · prog_enter
            dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
            change _ ⊢ TopApiWP e 79 _
            v5_sep_apply (forget_u64 (e.ab 0 + 0xb50#64) vecNoneNicheWord)
            v5_sep_apply (forget_ptsTo hpad56 (p := e.ab 0 + 0xb50#64 + 0x20#64))
            simp only [BitVec.add_assoc]
            sep_apply (uninit_merge_off (e.ab 0) 0x160 0x9f0 0x8 (by decide))
            sep_apply (uninit_merge_off (e.ab 0) 0xb70 0x38 0x778 (by decide))
            rw [hcf_eq, hcn] at hrecv
            exact Entails.trans (by sep_frame)
              (cleanup_b79 e hrecv (by rw [hphys_eq, hch_none, hdir, hcp, hcf_eq, hcn]; dsimp only; omega)
                (by rw [hslots_eq, hch_none, hdir, hcp, hcf_eq, hcn]; dsimp only; omega))
        | ok ch0 =>
          dsimp only [ChainResultOwn]
          sep_apply (chainOwn_unpack_word0 m.Block (e.ab 0 + 0xb50#64) ch0)
          v5_exists cW0; v5_exists cTail; v5_exists H_ch; v5_pure_left ⟨_, hcW0_ne, hcTail, hcRepack⟩
          prog_steps_block
          v5_branch hbr_cn
          · rw [hcf_eq, hcn] at hrecv
            rw [hdir, hcp, hcf_eq, hcn] at hpa_need hsa_need
            dsimp only at hpa_need hsa_need
            have hphys_c : recvPhysNeed d e.stateBs e.msgBs =
                d.decodePhys e.stateBs + d.chainNewPhys vn.authKey dir cp +
                (d.chainRecvKeyPhys ch0 0#64 mp.index +
                  match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
                  | .error _ => 0
                  | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
                      d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) := by
              rw [hphys_eq, hch_none, hdir, hcp, hcf_eq, hcn]; exact (Nat.add_assoc _ _ _).symm
            have hslots_c : recvSlotsNeed d e.stateBs e.msgBs =
                d.decodeSlots e.stateBs + d.chainNewSlots vn.authKey dir cp +
                (d.chainRecvKeySlots ch0 0#64 mp.index +
                  match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
                  | .error _ => 0
                  | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
                      d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) := by
              rw [hslots_eq, hch_none, hdir, hcp, hcf_eq, hcn]; exact (Nat.add_assoc _ _ _).symm
            have hpa_need' := e.hphys; rw [hphys_c] at hpa_need'
            have hsa_need' := e.hslots; rw [hslots_c] at hsa_need'
            refine Entails.trans ?_ (neg_b27 e hrecv (pa := pa - d.chainNewPhys vn.authKey dir cp)
              (sa := sa - d.chainNewSlots vn.authKey dir cp)
              (by omega) (by omega)
              (by rw [hphys_c]; omega)
              (by rw [hslots_c]; omega)
              (by omega) hcTail hcRepack)
            v5_sep_apply (forget_u64 (e.ab 0 + 0xb50#64) cW0)
            sep_apply (uninit_merge_off (e.ab 0) 0x160 0x9f0 0x8 (by decide))
            simp only [BitVec.add_assoc]
            sep_apply (m.Heap_mono hpa1 hsa1)
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            sep_frame
          · exfalso; exact hcW0_ne ((add1_beq_zero_iff cW0).mp (by simpa using hbr_cn))
  · rename_i hbr
    have hch_some : ∃ cpb, pre.chain = some cpb := by
      cases hc : pre.chain with
      | some cpb => exact ⟨cpb, rfl⟩
      | none => exfalso; exact absurd ((add1_beq_zero_iff chW0).mpr (hchW0.mpr hc)) hbr
    rcases hch_some with ⟨cpb, hch_eq⟩
    sep_apply hrepack_och
    rw [hch_eq] at hrecv hpa_need hsa_need ⊢
    dsimp only [OptChainPBOwn] at hpa_need hsa_need ⊢
    prog_enter
    sep_apply (uninit_split_off (e.ab 0) 0x160 0x210 0xfb0 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0x370 0x10 0xfa0 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0x380 0x8 0xf98 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0x388 0x408 0xb90 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0x790 0x58 0xb38 (by decide))
    prog_steps_block
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (xs := [_]) rfl
      (topApiExt_chainFromPb (e.ab 0 + 0x30#64) (e.ab 0 + 0x790#64) cpb pa sa) rfl rfl
    · dsimp only [TopApiVDecBase.topApiRegsOf, chainFromPbSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      apply call_pre_intro
      · sep_cancel; exact Entails.rfl
      · exact ⟨rfl, rfl, e.ab0_off_bnd 0x30 0x50 (by decide), e.ab0_off_al8 0x30 (by decide) (by decide),
          e.ab0_off_bnd 0x790 0x58 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide),
          by omega, by omega⟩
    dsimp only [TopApiVDecBase.topApiRegsOf, chainFromPbSpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    v5_exists pa1; v5_exists sa1; v5_pure_left ⟨hpa1, hsa1⟩
    have hcf_eq : chainFrom (spqrHkdfWith F) (some cpb) (some vn) = Chain.fromPb cpb := rfl
    cases hfp : Chain.fromPb cpb with
    | error err =>
      dsimp only [ChainResultOwn]
      v5_exists pad56; v5_pure_left ⟨_, hpad56⟩
      sep_apply (spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0x790#64 + 8#64) err
        (by rw [BitVec.add_assoc]; exact e.ab0_off_bnd 0x798 24 (by decide)))
      v5_exists w16; v5_exists w8; v5_exists H_err; v5_pure_left hpack
      simp only [BitVec.add_assoc]
      prog_steps_block
      prog_branch
      · sep_apply (uninit_split_off (e.ab 0) 0x7e8 0x370 0x7c8 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xb58 0x10 0x7b8 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xb68 0x8 0x7b0 (by decide))
        prog_enter
        prog_steps_block
        have ha_b68 : (e.ab 0 + 0xb58#64) + 16#64 = e.ab 0 + 0xb68#64 := by bv_solve
        sep_apply (show (ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16) ∗
            ptsToU64 (e.ab 0 + 0xb68#64) .full w8 ∗ H_err) ⊢
            SpqrErrorOwn (e.ab 0 + 0xb58#64) .full err by
          have hj : (ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16) ∗ ptsToU64 (e.ab 0 + 0xb68#64) .full w8) =
              ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16 ++ leBytes64 w8) := by
            unfold ptsToU64; rw [ptsTo_append (by simp [leBytes128_length, leBytes64_length]),
              leBytes128_length, ha_b68]
          rw [← sepConj_assoc, hj]; exact hpack (e.ab 0 + 0xb58#64) (e.ab0_off_bnd 0xb58 24 (by decide)))
        change _ ⊢ TopApiWP e 79 _
        v5_sep_apply (forget_q128 (e.ab 0 + 0x370#64) w16)
        v5_sep_apply (forget_u64 (e.ab 0 + 0x380#64) w8)
        v5_sep_apply (forget_u64 (e.ab 0 + 0x790#64) vecNoneNicheWord)
        v5_sep_apply (forget_q128 (e.ab 0 + 0x798#64) w16)
        v5_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) w8)
        v5_sep_apply (forget_ptsTo hpad56 (p := e.ab 0 + 0x7b0#64))
        sep_apply (uninit_merge_off (e.ab 0) 0x370 0x10 0x8 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x370 0x18 0x408 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x160 0x210 0x420 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0x38 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x790 0x58 0x370 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0x3c8 (by decide))
        rw [hcf_eq, hfp] at hrecv
        exact Entails.trans (by sep_frame)
          (cleanup_b79 e hrecv (by rw [hphys_eq, hch_eq, hcf_eq, hfp]; dsimp only; omega)
            (by rw [hslots_eq, hch_eq, hcf_eq, hfp]; dsimp only; omega))
    | ok ch0 =>
      dsimp only [ChainResultOwn]
      sep_apply (chainOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) ch0)
      v5_exists cW0; v5_exists cTail; v5_exists H_ch; v5_pure_left ⟨_, hcW0_ne, hcTail, hcRepack⟩
      simp only [BitVec.add_assoc]
      sep_rw [ptsTo_80_split5_off (e.ab 0) 0x798 cTail hcTail]
      prog_steps_block
      prog_branch
      · rename_i hbr_fp; exfalso; exact hcW0_ne ((add1_beq_zero_iff cW0).mp hbr_fp)
      · prog_enter
        sep_apply (uninit_split_off (e.ab 0) 0x7e8 0x370 0x7c8 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xb58 0x10 0x7b8 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xb68 0x8 0x7b0 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xb70 0x10 0x7a0 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xb80 0x10 0x790 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xb90 0x10 0x780 (by decide))
        sep_apply (uninit_split_off (e.ab 0) 0xba0 0x8 0x778 (by decide))
        prog_steps_block
        rw [hcf_eq, hfp] at hrecv hpa_need hsa_need
        dsimp only at hpa_need hsa_need
        have hphys_c : recvPhysNeed d e.stateBs e.msgBs =
            d.decodePhys e.stateBs + d.chainFromPbPhys cpb +
            (d.chainRecvKeyPhys ch0 0#64 mp.index +
              match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
              | .error _ => 0
              | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
                  d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) := by
          rw [hphys_eq, hch_eq, hcf_eq, hfp]; exact (Nat.add_assoc _ _ _).symm
        have hslots_c : recvSlotsNeed d e.stateBs e.msgBs =
            d.decodeSlots e.stateBs + d.chainFromPbSlots cpb +
            (d.chainRecvKeySlots ch0 0#64 mp.index +
              match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
              | .error _ => 0
              | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
                  d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) := by
          rw [hslots_eq, hch_eq, hcf_eq, hfp]; exact (Nat.add_assoc _ _ _).symm
        have hpa_need' := e.hphys; rw [hphys_c] at hpa_need'
        have hsa_need' := e.hslots; rw [hslots_c] at hsa_need'
        refine Entails.trans ?_ (neg_b27 e hrecv (pa := pa - d.chainFromPbPhys cpb)
          (sa := sa - d.chainFromPbSlots cpb)
          (by omega) (by omega)
          (by rw [hphys_c]; omega)
          (by rw [hslots_c]; omega)
          (by omega) hcTail hcRepack)
        sep_apply (ptsTo_80_rejoin5_off (e.ab 0) 0xb58 cTail hcTail)
        v5_sep_apply (ptsTo_80_forget5_off (e.ab 0) 0x798 cTail hcTail)
        v5_sep_apply (forget_u64 (e.ab 0 + 0x790#64) cW0)
        v5_sep_apply (forget_q128 (e.ab 0 + 0x370#64) (word128OfBytesLE (cTail.take 16) 0))
        v5_sep_apply (forget_u64 (e.ab 0 + 0x380#64) (word64OfBytesLE ((cTail.drop 16).take 8) 0))
        sep_apply (uninit_merge_off (e.ab 0) 0x370 0x10 0x8 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x370 0x18 0x408 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x160 0x210 0x420 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x50 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x790 0x58 0x370 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0x3c8 (by decide))
        sep_apply (m.Heap_mono hpa1 hsa1)
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        sep_frame

set_option maxHeartbeats 800000 in
private theorem neg_b61 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {vn : VersionNegotiationPB} {pb : V1State} {ch' : Chain}
    {remPtr preVnWord cW0 : BitVec 64} {cTail : List (BitVec 8)} {H_ch : SepProp} {pa2 sa2 : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok { state := [], key := none })
    (hcTail : cTail.length = 80)
    (hcRepack : ∀ dst : BitVec 64, dst.toNat + 88 ≤ 2 ^ 64 →
      (ptsToU64 dst .full cW0 ∗ ptsTo (dst + 8#64) .full cTail ∗ H_ch) ⊢ ChainOwn m.Block dst .full ch')
    (hch_max : 112 * ch'.links.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hpa_cn : d.chainIntoPbPhys ch' ≤ pa2) (hsa_cn : d.chainIntoPbSlots ch' ≤ sa2)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa2 - d.chainIntoPbPhys ch')
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa2 - d.chainIntoPbSlots ch') :
    (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some vn) ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x210 ∗
        ptsTo (e.ab 0 + 0x370#64) .full (leBytes128 (word128OfBytesLE (cTail.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x380#64) .full (word64OfBytesLE ((cTail.drop 16).take 8) 0) ∗
        ptsToUninit (e.ab 0 + 0x388#64) 0x408 ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x790#64) .full none ∗
        ptsToUninit (e.ab 0 + 0x870#64) 0x2e0 ∗
        ptsToU64 (e.ab 0 + 0xb50#64) .full cW0 ∗
        ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 (word128OfBytesLE (cTail.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0xb68#64) .full (word64OfBytesLE ((cTail.drop 16).take 8) 0) ∗
        ptsTo (e.ab 0 + 0xb70#64) .full (leBytes128 (word128OfBytesLE ((cTail.drop 24).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb80#64) .full (leBytes128 (word128OfBytesLE ((cTail.drop 40).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb90#64) .full (leBytes128 (word128OfBytesLE ((cTail.drop 56).take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0xba0#64) .full (word64OfBytesLE (cTail.drop 72) 0) ∗
        H_ch ∗
        ptsToUninit (e.ab 0 + 0xba8#64) 0x778 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa2 sa2) ⊢
    TopApiWP e 61
      [.int .w64 cW0, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
       .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
       .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
       .int .w64 preVnWord, .int .w64 (e.ab 0 + 0x790#64)] := by
  prog_enter
  dsimp only [TopApiVDecEnv.ctxBlock]
  sep_apply (uninit_split_off (e.ab 0) 0x160 0x8 0x208 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x168 0x28 0x1e0 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x190 0x50 0x190 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x1e0 0xe0 0xb0 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x2c0 0x58 0x58 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x318 0x8 0x50 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x320 0x10 0x40 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x330 0x8 0x38 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x338 0x10 0x28 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x348 0x10 0x18 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x358 0x10 0x8 (by decide))
  prog_steps_block
  sep_apply (ptsTo_80_rejoin5_off (e.ab 0) 0x320 cTail hcTail)
  v5_sep_apply (ptsTo_80_forget5_off (e.ab 0) 0xb58 cTail hcTail)
  v5_sep_apply (forget_u64 (e.ab 0 + 0xb50#64) cW0)
  v5_sep_apply (forget_q128 (e.ab 0 + 0x370#64) (word128OfBytesLE (cTail.take 16) 0))
  v5_sep_apply (forget_u64 (e.ab 0 + 0x380#64) (word64OfBytesLE ((cTail.drop 16).take 8) 0))
  have ha320 : (e.ab 0 + 0x318#64) + 8#64 = e.ab 0 + 0x320#64 := by rw [BitVec.add_assoc]; rfl
  sep_apply (show (ptsToU64 (e.ab 0 + 0x318#64) .full cW0 ∗ ptsTo (e.ab 0 + 0x320#64) .full cTail ∗ H_ch) ⊢
      ChainOwn m.Block (e.ab 0 + 0x318#64) .full ch' by
    rw [← ha320]; exact hcRepack (e.ab 0 + 0x318#64) (e.ab0_off_bnd 0x318 0x58 (by decide)))
  prog_materialize (e.ab 0 + 0x168#64)
  intro curVnTail hcurVnTail
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (xs := [_]) rfl
    (topApiExt_chainIntoPb (e.ab 0 + 0x318#64) (e.ab 0 + 0x190#64) ch' pa2 sa2) rfl rfl
  · dsimp only [TopApiVDecBase.topApiRegsOf, chainIntoPbCallSpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    apply call_pre_intro
    · sep_cancel; exact Entails.rfl
    · exact ⟨rfl, by bv_solve, e.ab0_off_bnd 0x318 0x58 (by decide), e.ab0_off_al8 0x318 (by decide) (by decide),
        e.ab0_off_bnd 0x190 0x50 (by decide), e.ab0_off_al8 0x190 (by decide) (by decide),
        hch_max, hpa_cn, hsa_cn⟩
  dsimp only [TopApiVDecBase.topApiRegsOf, chainIntoPbCallSpec, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  v5_exists pa3; v5_exists sa3; v5_pure_left ⟨hpa3, hsa3⟩
  have hunpack_none : OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x790#64) .full none ⊢
      ∃ₛ (bs : List (BitVec 8)), ⌜bs.length = 224 ∧ word64OfBytesLE (bs.take 8) 0 = nicheMinus3Word⌝ ∗
        ptsTo (e.ab 0 + 0x790#64) .full bs := by
    unfold OptPqRatchetInnerPBOwn
    refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ (leBytes64 nicheMinus3Word ++ t))
    refine pure_sepConj_intro_left ⟨by simp [leBytes64_length, ht], by
      rw [List.take_left' (leBytes64_length nicheMinus3Word), word64OfBytesLE_leBytes64]⟩ ?_
    unfold ptsToU64; rw [ptsTo_append (by simp [leBytes64_length, ht]), leBytes64_length]
    exact Entails.rfl
  sep_apply hunpack_none; v5_exists inBs; v5_pure_left ⟨hinLen, hinW0⟩
  sep_rw [ptsTo_224_split14_off (e.ab 0) 0x790 inBs hinLen]
  sep_apply (uninit_split14_off (e.ab 0) 0x1e0)
  prog_steps_block
  have h1e0_eq :
      ptsTo (e.ab 0 + 0x1e0#64) .full (leBytes128 (word128OfBytesLE (inBs.take 16) 0)) =
      (ptsToU64 (e.ab 0 + 0x1e0#64) .full nicheMinus3Word ∗
        ptsTo (e.ab 0 + 0x1e8#64) .full ((inBs.take 16).drop 8)) := by
    have h8len : (inBs.take 8).length = 8 := by simp; omega
    have h16len : (inBs.take 16).length = 16 := by simp; omega
    rw [← ptsTo_take16_eq_leBytes128 h16len, ptsTo_split_len 8 (by omega) (by omega)]
    have ha : (e.ab 0 + 0x1e0#64) + BitVec.ofNat 64 8 = e.ab 0 + 0x1e8#64 := by bv_solve
    rw [ha, List.take_take]
    have hmin : min 8 16 = 8 := rfl
    rw [hmin]
    have h8 : inBs.take 8 = leBytes64 nicheMinus3Word := by
      rw [← hinW0, leBytes64_word64OfBytesLE (by omega)]; simp
    rw [h8]; rfl
  sep_apply (show ptsTo (e.ab 0 + 0x1e0#64) .full
      (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE (inBs.take 16) 0))) ⊢
      ptsToU64 (e.ab 0 + 0x1e0#64) .full nicheMinus3Word ∗
        ptsTo (e.ab 0 + 0x1e8#64) .full ((inBs.take 16).drop 8) by
    change ptsTo (e.ab 0 + 0x1e0#64) .full (leBytes128 (word128OfBytesLE (inBs.take 16) 0)) ⊢ _
    rw [h1e0_eq]; exact Entails.rfl)
  prog_steps_block
  change _ ⊢ TopApiWP e 35 _
  sep_apply (show (ptsToU64 (e.ab 0 + 0x1e0#64) .full nicheMinus3Word ∗
      ptsTo (e.ab 0 + 0x1e8#64) .full ((inBs.take 16).drop 8)) ⊢
      ptsTo (e.ab 0 + 0x1e0#64) .full (leBytes128 (word128OfBytesLE (inBs.take 16) 0)) by
    rw [h1e0_eq]; exact Entails.rfl)
  v5_sep_apply (ptsTo_224_forget14_off (e.ab 0) 0x1e0 inBs hinLen)
  v5_sep_apply (ptsTo_224_forget14_off (e.ab 0) 0x790 inBs hinLen)
  sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0xe0 0x58 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0x138 0x58 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x370 0x10 0x8 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x370 0x18 0x408 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0x190 0x420 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x790 0xe0 0x2e0 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x8 0x50 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x58 0x778 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x790 0x3c0 0x7d0 (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0x5b0 0xb90 (by decide))
  have ha168 : (e.ab 0 + 0x160#64) + 8#64 = e.ab 0 + 0x168#64 := by rw [BitVec.add_assoc]; rfl
  sep_apply (show (ptsToU64 (e.ab 0 + 0x160#64) .full vecNoneNicheWord ∗
      ptsTo (e.ab 0 + 0x168#64) .full curVnTail) ⊢
      OptVnWordOwn m.Block (e.ab 0 + 0x160#64) vecNoneNicheWord none by
    unfold OptVnWordOwn; dsimp only
    refine Entails.trans ?_ (sepExists_intro _ curVnTail)
    refine pure_sepConj_intro_left ⟨e.ab0_off_bnd 0x160 48 (by decide), hcurVnTail, rfl⟩ ?_
    rw [ha168]; exact Entails.rfl)
  sep_apply (show (OptVnWordOwn m.Block (e.ab 0) preVnWord (some vn) ∗
      ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full pb) ⊢
      PreResidualOwn m.Block (e.ab 0) 1#64 preVnWord (some vn) pb by
    simp only [PreResidualOwn, show (1#64 = 0#64) ↔ False by decide, ↓reduceIte]
    exact pure_sepConj_intro_left trivial Entails.rfl)
  have hch_opt : ChainPBOwn m.Block (e.ab 0 + 0x190#64) .full ch'.intoPb ⊢
      OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full (some ch'.intoPb) := Entails.rfl
  sep_apply hch_opt
  exact Entails.trans (by sep_frame)
    (cleanup_b35 e (curVnWord := vecNoneNicheWord) (dropFlag := 1#64) (preVnWord := preVnWord)
      (curVn := none) (preVn := some vn) (curCh := some ch'.intoPb) (preV1 := pb)
      (pa := pa3) (sa := sa3) hrecv (by omega) (by omega))

set_option maxHeartbeats 800000 in
private theorem neg_b52 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB} {pb : V1State}
    {remPtr preVnWord innerW0 : BitVec 64} {pa sa : Nat}
    (hmp : msgPreamble e.msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) e.stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hv0 : mp.version = 0#8)
    (hinnerW : innerW0 = nicheMinus3Word ↔ (some (.v1 pb) : Option PqRatchetState.Inner) = none)
    (hpa_less : e.physAvail - d.decodePhys e.stateBs ≤ pa) (hsa_less : e.slotsAvail - d.decodeSlots e.stateBs ≤ sa)
    (hpa_le : pa ≤ e.physAvail) :
    (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some vn) ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full pre.chain ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
    TopApiWP e 52
      [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
       .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
       .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
       .int .w64 (BitVec.zeroExtend 64 mp.version), .int .w64 preVnWord,
       .int .w64 innerW0, .int .w64 (e.ab 0 + 0x790#64)] := by
  have hrecv := recv_eq_less F K hmp hdec hvn hinner hmin hv0
  have hphys_eq : recvPhysNeed d e.stateBs e.msgBs = _ :=
    recvBranchCost_eq_less F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
      d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys d.chainNewPhys
      d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys hmp hdec hvn hinner hmin hv0
  have hslots_eq : recvSlotsNeed d e.stateBs e.msgBs = _ :=
    recvBranchCost_eq_less F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
      d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots d.chainNewSlots
      d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots hmp hdec hvn hinner hmin hv0
  have hpa_need := e.hphys; have hsa_need := e.hslots
  rw [hphys_eq] at hpa_need; rw [hslots_eq] at hsa_need
  prog_enter
  dsimp only [TopApiVDecEnv.ctxBlock]
  sep_apply (uninit_split_off (e.ab 0) 0x160 0x210 0xfb0 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x370 0x1 0xfaf (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x371 0xf7f 0x30 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x12f0 0x4 0x2c (by decide))
  rw [hv0]
  prog_steps_block
  v5_branch hbr0
  swap; · exfalso; exact absurd hbr0 (by decide)
  prog_enter
  sep_apply e.frame_max_log_off
  prog_steps_block
  prog_enter
  v5_sep_apply (forget_u8 (e.ab 0 + 0x370#64) 0#8)
  sep_apply (uninit_merge_off (e.ab 0) 0x370 0x1 0xf7f (by decide))
  sep_apply (uninit_merge_off (e.ab 0) 0x160 0x210 0xf80 (by decide))
  sep_apply (optVnSome_unpack_fields m.Block (e.ab 0) preVnWord vn)
  v5_exists cap; v5_exists buf; v5_exists pad; v5_pure_left hvn_p
  prog_steps_block
  v5_branch hbr_dir
  · have ⟨dir, hdir⟩ := (u32_lt2_iff_dir vn.direction).mp (by simpa [BitVec.ult, BitVec.lt_def] using hbr_dir)
    prog_enter
    let H_ak : SepProp := if cap = 0 then emp else ptsTo buf .full vn.authKey ∗
      ptsToUninit (buf + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗ m.Block buf cap
    have hbuf_split : H_ak ⊢
        ptsTo buf (.own Qp.half) vn.authKey ∗ (ptsTo buf (.own Qp.half) vn.authKey -∗ H_ak) := by
      dsimp only [H_ak]; by_cases hc0 : cap = 0
      · subst hc0
        have hnil : vn.authKey = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [↓reduceIte, hnil, AtomSep.ptsTo_nil]
        exact Entails.trans (by rw [emp_sepConj]; exact Entails.rfl)
          (sepConj_mono_right _ (AtomSep.sepImp_intro (by rw [emp_sepConj]; exact Entails.rfl)))
      · simp only [hc0, ↓reduceIte]
        have hsp : ptsTo buf .full vn.authKey =
            (ptsTo buf (.own Qp.half) vn.authKey ∗ ptsTo buf (.own Qp.half) vn.authKey) := by
          rw [show Dfrac.full = .own (Qp.half + Qp.half) from congrArg Dfrac.own Qp.full_eq_half_add_half,
            AtomSep.ptsTo_split_own]
        rw [hsp]
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo buf (.own Qp.half) vn.authKey ∗ _)
          (sepConj_mono_right _ (AtomSep.sepImp_intro (by sep_perm)))
    sep_apply hbuf_split
    sep_apply (uninit_split_off (e.ab 0) 0x160 0x630 0xb60 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0x790 0xe0 0xa80 (by decide))
    prog_steps_block
    have hdir_t : BitVec.truncate 32 (BitVec.zeroExtend 64 vn.direction) = dir.toI32 := by
      have hd := dir_toNat_of_fromI32 hdir
      cases dir <;> simp only [Direction.toI32] at hd ⊢ <;> rw [hd] <;> rfl
    have hak_lt : vn.authKey.length < 2 ^ 62 := decodeState_vn_authKey_lt62 e.hstate_lt32 hdec hvn
    rw [hdir] at hpa_need hsa_need hrecv
    have hpa_need' : d.decodePhys e.stateBs +
        (d.initInnerPhys .v0 dir vn.authKey + d.chainFromPhys pre.chain (some vn) +
          match chainFrom (spqrHkdfWith F) pre.chain (some vn) with
          | .error _ => 0 | .ok ch' => d.chainIntoPbPhys ch') ≤ e.physAvail := hpa_need
    have hsa_need' : d.decodeSlots e.stateBs +
        (d.initInnerSlots .v0 dir vn.authKey + d.chainFromSlots pre.chain (some vn) +
          match chainFrom (spqrHkdfWith F) pre.chain (some vn) with
          | .error _ => 0 | .ok ch' => d.chainIntoPbSlots ch') ≤ e.slotsAvail := hsa_need
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [_, _, _, _, _]) rfl
      (topApiExt_initInner (e.ab 0 + 0x790#64) buf (.own Qp.half) .v0 dir vn.authKey pa sa
        (Or.inr (le_trans hpa_le e.hmax))) rfl rfl
    · dsimp only [TopApiVDecBase.topApiRegsOf, spqrInitInnerSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      apply call_pre_intro
      · sep_cancel; exact Entails.rfl
      · exact ⟨rfl, rfl, hdir_t, rfl, rfl,
          e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide),
          e.ab0_off_bnd 0x790 0xe0 (by decide),
          hvn_p.2.2.2.2.2.1, hak_lt, by omega, by omega, by omega⟩
    dsimp only [TopApiVDecBase.topApiRegsOf, spqrInitInnerSpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    v5_exists pa1; v5_exists sa1; v5_pure_left ⟨hpa1, hsa1⟩
    sep_apply (sepImp_mp_symm (ptsTo buf (.own Qp.half) vn.authKey) H_ak)
    dsimp only [H_ak]
    sep_apply (optVnSome_repack_fields m.Block (e.ab 0) preVnWord vn cap buf pad hvn_p)
    v5_sep_apply (forget_u32 (e.ab 0 + 0x12f0#64) 0#32)
    sep_apply (uninit_merge_off (e.ab 0) 0x12f0 0x4 0x2c (by decide))
    sep_apply (uninit_merge_off (e.ab 0) 0x870 0xa80 0x30 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0x870 0x2e0 0x7d0 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0xb50 0x58 0x778 (by decide))
    sep_apply (optVnWordOwn_split_ref m.Block (e.ab 0) preVnWord (some vn)
      (e.ab0_ok.1) (e.ab0_ok.2.1))
    v5_exists optVnPtr; v5_pure_left ⟨hvn_ne, hoptVnPtr⟩
    have hvn_ptr_eq : optVnPtr = e.ab 0 := by
      rw [hoptVnPtr]; have : preVnWord ≠ vecNoneNicheWord := fun h => by cases hvn_ne.mp h
      simp [this]
    sep_apply (sepImp_mp_symm (ptsToU64 (e.ab 0) (.own Qp.half) preVnWord)
      (OptVnRefOwn m.Block optVnPtr (.own Qp.half) (some vn) ∗
        OptVnHalfResidualOwn m.Block (e.ab 0) preVnWord (some vn)))
    rw [hvn_ptr_eq]
    prog_steps_block
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [_, _, _]) rfl
      (topApiExt_chainFrom (e.ab 0 + 0xb50#64) (e.ab 0 + 0x30#64) (e.ab 0)
        (.own Qp.half) pre.chain (some vn) pa1 sa1) rfl rfl
    · dsimp only [TopApiVDecBase.topApiRegsOf, chainFromSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      apply call_pre_intro
      · sep_cancel; exact Entails.rfl
      · exact ⟨rfl, rfl, rfl, e.ab0_off_nz 0xb50 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide),
          e.ab0_off_bnd 0xb50 0x58 (by decide), e.ab0_off_nz 0x30 (by decide),
          e.ab0_off_al8 0x30 (by decide) (by decide), e.ab0_off_bnd 0x30 0x50 (by decide),
          by omega, by omega⟩
    dsimp only [TopApiVDecBase.topApiRegsOf, chainFromSpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    v5_exists pa2; v5_exists sa2; v5_pure_left ⟨hpa2, hsa2⟩
    sep_apply (optVnWordOwn_rejoin_ref m.Block (e.ab 0) (e.ab 0) preVnWord (some vn)
      (by simpa [hvn_ptr_eq] using hoptVnPtr))
    sep_apply (uninit_split_off (e.ab 0) 0x160 0x210 0x420 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0x370 0x10 0x410 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0x380 0x8 0x408 (by decide))
    cases hcf : chainFrom (spqrHkdfWith F) pre.chain (some vn) with
    | error err =>
      sep_apply (show ChainResultOwn m.Block (e.ab 0 + 0xb50#64) .full (.error err) ⊢
          ∃ₛ pad56 : List (BitVec 8), ⌜(e.ab 0 + 0xb50#64).toNat + 88 ≤ 2 ^ 64 ∧ pad56.length = 56⌝ ∗
            ptsToU64 (e.ab 0 + 0xb50#64) .full vecNoneNicheWord ∗
            SpqrErrorOwn (e.ab 0 + 0xb50#64 + 8#64) .full err ∗
            ptsTo (e.ab 0 + 0xb50#64 + 32#64) .full pad56 from Entails.rfl)
      v5_exists pad56; v5_pure_left ⟨_, hpad56⟩
      sep_apply (spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0xb50#64 + 8#64) err
        (by rw [BitVec.add_assoc]; exact e.ab0_off_bnd 0xb58 24 (by decide)))
      v5_exists w16; v5_exists w8; v5_exists H_err; v5_pure_left hpack
      simp only [BitVec.add_assoc]
      prog_steps_block
      v5_branch hbr_cf
      swap; · exfalso; exact absurd hbr_cf (by decide)
      sep_apply (optPqInner_unpack_word0 m.Block (e.ab 0 + 0x790#64) none (e.ab0_off_bnd 0x790 0xe0 (by decide)))
      v5_exists iW0; v5_exists iTail; v5_exists H_in; v5_pure_left ⟨hiTail, hiW0, hiRepack⟩
      have hiW0_eq : iW0 = nicheMinus3Word := hiW0.mpr rfl
      subst hiW0_eq
      sep_apply (uninit_split e.sretPtr 0x8 0x28 (by decide))
      sep_apply (uninit_split_off e.sretPtr 0x8 0x10 0x18 (by decide))
      sep_apply (uninit_split_off e.sretPtr 0x18 0x8 0x10 (by decide))
      prog_enter
      prog_steps_block
      v5_branch hbr_in
      swap; · exfalso; exact absurd hbr_in (by decide)
      change _ ⊢ TopApiWP e 87 _
      prog_materialize (e.sretPtr + 0x20#64)
      intro resTail hresTail
      sep_apply (show ptsToU64 (e.sretPtr + 0x18#64) .full w8 ⊢ ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 w8) from Entails.rfl)
      sep_apply (pack_sret_err_16_8 m.Block e.sretPtr err w16 w8 resTail H_err e.hsret_bnd hresTail hpack)
      have hforget_in : (ptsToU64 (e.ab 0 + 0x790#64) .full nicheMinus3Word ∗
          ptsTo ((e.ab 0 + 0x790#64) + 8#64) .full iTail ∗ H_in) ⊢
          |==> ptsToUninit (e.ab 0 + 0x790#64) 0xe0 := by
        refine Entails.trans (hiRepack (e.ab 0 + 0x790#64) (e.ab0_off_bnd 0x790 0xe0 (by decide))) ?_
        unfold OptPqRatchetInnerPBOwn
        refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
        have h2 : ptsTo (e.ab 0 + 0x790#64 + 8#64) .full t ⊢ |==> ptsToUninit (e.ab 0 + 0x798#64) 216 := by
          rw [BitVec.add_assoc]; exact forget_ptsTo ht
        exact Entails.trans (sepConj_mono (forget_u64 _ _) h2)
          (Entails.trans (bupd_sepConj _ _) (bupd_mono (uninit_merge_off (e.ab 0) 0x790 8 216 (by decide))))
      v5_sep_apply hforget_in
      v5_sep_apply (forget_q128 (e.ab 0 + 0x370#64) w16)
      v5_sep_apply (forget_u64 (e.ab 0 + 0x380#64) w8)
      v5_sep_apply (forget_u64 (e.ab 0 + 0xb50#64) vecNoneNicheWord)
      v5_sep_apply (forget_q128 (e.ab 0 + 0xb58#64) w16)
      v5_sep_apply (forget_u64 (e.ab 0 + 0xb68#64) w8)
      v5_sep_apply (forget_ptsTo hpad56 (p := e.ab 0 + 0xb70#64))
      sep_apply (uninit_merge_off (e.ab 0) 0x370 0x10 0x8 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x370 0x18 0x408 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x160 0x210 0x420 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0xe0 0x2e0 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0xb58 0x10 0x8 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x8 0x18 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x20 0x38 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x58 0x778 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x3c0 0x7d0 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0xb90 (by decide))
      rw [hcf] at hrecv; dsimp only at hrecv; rw [← hrecv]
      have hphys_err : recvPhysNeed d e.stateBs e.msgBs =
          d.decodePhys e.stateBs + (d.initInnerPhys .v0 dir vn.authKey + d.chainFromPhys pre.chain (some vn) + 0) := by
        rw [hphys_eq, hdir, hcf]
      have hslots_err : recvSlotsNeed d e.stateBs e.msgBs =
          d.decodeSlots e.stateBs + (d.initInnerSlots .v0 dir vn.authKey + d.chainFromSlots pre.chain (some vn) + 0) := by
        rw [hslots_eq, hdir, hcf]
      exact Entails.trans (by sep_cancel)
        (cleanup_b87 e (pa := pa2) (sa := sa2) (by rw [hphys_err]; omega) (by rw [hslots_err]; omega))
    | ok ch' =>
      dsimp only [ChainResultOwn]
      sep_apply (chainOwn_unpack_word0 m.Block (e.ab 0 + 0xb50#64) ch')
      v5_exists cW0; v5_exists cTail; v5_exists H_ch; v5_pure_left ⟨_, hcW0_ne, hcTail, hcRepack⟩
      simp only [BitVec.add_assoc]
      sep_rw [ptsTo_80_split5_off (e.ab 0) 0xb58 cTail hcTail]
      prog_steps_block
      v5_branch hbr_cf
      · exfalso; exact hcW0_ne ((add1_beq_zero_iff cW0).mp hbr_cf)
      · rw [hcf] at hpa_need hsa_need hrecv; dsimp only at hrecv
        have hphys_ok : recvPhysNeed d e.stateBs e.msgBs =
            d.decodePhys e.stateBs + (d.initInnerPhys .v0 dir vn.authKey + d.chainFromPhys pre.chain (some vn) + d.chainIntoPbPhys ch') := by
          rw [hphys_eq, hdir, hcf]
        have hslots_ok : recvSlotsNeed d e.stateBs e.msgBs =
            d.decodeSlots e.stateBs + (d.initInnerSlots .v0 dir vn.authKey + d.chainFromSlots pre.chain (some vn) + d.chainIntoPbSlots ch') := by
          rw [hslots_eq, hdir, hcf]
        have hpa_need'' : d.decodePhys e.stateBs +
            (d.initInnerPhys .v0 dir vn.authKey + d.chainFromPhys pre.chain (some vn) + d.chainIntoPbPhys ch') ≤ e.physAvail := hpa_need
        have hsa_need'' : d.decodeSlots e.stateBs +
            (d.initInnerSlots .v0 dir vn.authKey + d.chainFromSlots pre.chain (some vn) + d.chainIntoPbSlots ch') ≤ e.slotsAvail := hsa_need
        have hch_max : 112 * ch'.links.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ :=
          opt_req_le_max_of_phys_avail (pa := e.physAvail)
            (le_trans (d.chainIntoPb_phys_ge ch') (by omega)) e.hmax
        exact Entails.trans (by sep_cancel)
          (neg_b61 e (mp := mp) (remPtr := remPtr) hrecv hcTail hcRepack hch_max (by omega) (by omega)
            (by rw [hphys_ok]; omega) (by rw [hslots_ok]; omega))
  · have hdir_none : Direction.fromI32? vn.direction = none := by
      cases hd : Direction.fromI32? vn.direction with
      | none => rfl
      | some d' =>
        exfalso
        have h1 := (u32_lt2_iff_dir vn.direction).mpr ⟨d', hd⟩
        have h2 : BitVec.ult vn.direction 2#32 = true := by simpa [BitVec.ult, BitVec.lt_def] using h1
        rw [hbr_dir] at h2; exact absurd h2 (by decide)
    sep_apply (optVnSome_repack_fields m.Block (e.ab 0) preVnWord vn cap buf pad hvn_p)
    prog_enter
    v5_sep_apply (forget_u32 (e.ab 0 + 0x12f0#64) 0#32)
    sep_apply (uninit_merge_off (e.ab 0) 0x12f0 0x4 0x2c (by decide))
    sep_apply (uninit_merge_off (e.ab 0) 0x160 0x1190 0x30 (by decide))
    sep_apply (uninit_split e.sretPtr 0x8 0x28 (by decide))
    sep_apply (uninit_split_off e.sretPtr 0x8 0x1 0x27 (by decide))
    sep_apply (uninit_split_off e.sretPtr 0x9 0x17 0x10 (by decide))
    prog_steps_block
    rw [hdir_none] at hrecv; dsimp only at hrecv
    have h4344 := cleanup_b43_or_b44 e (vnWord := preVnWord) (innerWord := innerW0)
      (optVn := some vn) (optCh := pre.chain) (optInner := some (.v1 pb)) (pa := pa) (sa := sa)
      hinnerW (by rw [hphys_eq, hdir_none]; dsimp only; omega) (by rw [hslots_eq, hdir_none]; dsimp only; omega)
    have hcap_slt : BitVec.slt preVnWord 1#64 = true ↔ preVnWord = 0#64 := by
      rw [hvn_p.2.2.1]; constructor
      · intro hs
        have hlt : cap < 1 := by
          simp only [BitVec.slt, decide_eq_true_eq] at hs
          have h1 : (BitVec.ofNat 64 cap).toInt = cap := by
            rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
            rw [BitVec.toNat_ofNat]; omega
          rw [h1] at hs; simp at hs; omega
        have : cap = 0 := by omega
        subst this; rfl
      · intro h0; rw [h0]; decide
    v5_branch hbr_vn
    · have hne0 : preVnWord ≠ 0#64 := fun h => by rw [h] at hbr_vn; exact absurd hbr_vn (by decide)
      have hslt_f : BitVec.slt preVnWord 1#64 = false := by
        cases hs : BitVec.slt preVnWord 1#64 with
        | false => rfl
        | true => exact absurd (hcap_slt.mp hs) hne0
      change _ ⊢ TopApiWP e 43 _
      prog_materialize (e.sretPtr + 0x9#64)
      intro errTail herrTail
      prog_materialize (e.sretPtr + 0x20#64)
      intro resTail hresTail
      sep_apply (pack_recvResult_err_tag m.Block e.sretPtr .stateDecode errTail resTail
        e.hsret_bnd herrTail hresTail trivial)
      rw [← hrecv]
      exact Entails.trans (by dsimp only [OptPqRatchetInnerPBOwn]; sep_cancel) (h4344.2 hslt_f)
    · have h0 : preVnWord = 0#64 := eq_of_beq (by simpa using hbr_vn)
      prog_enter
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
      change _ ⊢ TopApiWP e 44 _
      prog_materialize (e.sretPtr + 0x9#64)
      intro errTail herrTail
      prog_materialize (e.sretPtr + 0x20#64)
      intro resTail hresTail
      sep_apply (pack_recvResult_err_tag m.Block e.sretPtr .stateDecode errTail resTail
        e.hsret_bnd herrTail hresTail trivial)
      rw [← hrecv]
      exact Entails.trans (by dsimp only [OptPqRatchetInnerPBOwn]; sep_cancel) (h4344.1 (hcap_slt.mpr h0))

set_option maxHeartbeats 1200000 in
/-- **Public Negotiation Entry (`B17`)**: calls `decode_state`, handles `.error` via `B18`,
relocates `PqRatchetStatePBOwn` to `0x0` in `B19`, executes the version-negotiation matrix
(`B20..B23`, `B29..B34`), and dispatches to `neg_b52` (Less), `neg_b24` (Greater), `v1_b62`
(Equal V1), or `TopApiVDecCleanup` (`B30/B40/B42`). -/
public theorem negotiate_b17 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {remPtr : BitVec 64} {msgRest : SepProp}
    (hmp : msgPreamble e.msgBs = .ok mp)
    (hrem_lt : mp.remaining.length < 2 ^ 63)
    (hrem_ne : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hrepack_msg : (ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs) :
    TopApiReaches e 17
      [.int .w64 e.stateVecPtr, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
       .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
       .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
       .int .w64 (BitVec.zeroExtend 64 mp.version)]
      (frameNoMsg e ∗ ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
        ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ m.Heap e.physAvail e.slotsAvail) := by
  have hrepack_frame : (ptsTo remPtr e.dqMsg mp.remaining ∗ (frameNoMsg e ∗ msgRest)) ⊢ e.frame := by
    unfold frameNoMsg TopApiVDecEnv.frame
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hrepack_msg) ?_
    sep_perm
  have hunpack_st : frameNoMsg e ⊢
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗ (ctx ∗ e.extraPre) := by
    unfold frameNoMsg; sep_frame
  have hrepack_st : (SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗ (ctx ∗ e.extraPre)) ⊢
      frameNoMsg e := by
    unfold frameNoMsg; sep_frame
  unfold TopApiReaches
  prog_enter
  dsimp only [TopApiVDecEnv.ctxBlock]
  sep_apply hunpack_st
  sep_apply (uninit_split (e.ab 0) 0x790 0xb90 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x790 0x160 0xa30 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0x8f0 0x260 0x7d0 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0xb50 0x10 0x7c0 (by decide))
  sep_apply (uninit_split_off (e.ab 0) 0xb60 0x8 0x7b8 (by decide))
  prog_steps_block
  have hpa_dec : d.decodePhys e.stateBs ≤ e.physAvail := le_trans (decodeCost_le_recvPhysNeed d hmp) e.hphys
  have hsa_dec : d.decodeSlots e.stateBs ≤ e.slotsAvail := le_trans (decodeCost_le_recvSlotsNeed d hmp) e.hslots
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (xs := [_]) rfl
    (topApiExt_decodeState e.stateVecPtr (e.ab 0 + 0x790#64) e.dqSt e.stateBs e.physAvail e.slotsAvail) rfl rfl
  · dsimp only [TopApiVDecBase.topApiRegsOf, spqrDecodeStateSpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    apply call_pre_intro
    · sep_cancel; exact Entails.rfl
    · exact ⟨rfl, rfl, e.hst_bnd, e.hst_al, e.ab0_off_bnd 0x790 0x160 (by decide),
        e.ab0_off_al8 0x790 (by decide) (by decide), Nat.lt_trans e.hstate_lt32 (by decide), hpa_dec, hsa_dec⟩
  dsimp only [TopApiVDecBase.topApiRegsOf, spqrDecodeStateSpec, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  v5_exists pa1; v5_exists sa1; v5_pure_left ⟨hpa1, hsa1⟩
  rw [spqrDecodeState_eq_map F K e.stateBs]
  cases hdec : decodeState (spqrDeps F K) e.stateBs with
  | error err =>
    dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
    v5_exists tail320; v5_pure_left ⟨_, htail320⟩
    sep_apply hrepack_st
    sep_apply (spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0x790#64 + 8#64) err
      (by rw [BitVec.add_assoc]; exact e.ab0_off_bnd 0x798 24 (by decide)))
    v5_exists w16; v5_exists w8; v5_exists H_err; v5_pure_left hpack
    simp only [BitVec.add_assoc]
    prog_steps_block
    v5_branch hbr
    · exfalso; exact absurd hbr (by decide)
    · change _ ⊢ TopApiWP e 18 _
      sep_apply (show (ptsTo remPtr e.dqMsg mp.remaining ∗ (frameNoMsg e ∗ msgRest)) ⊢ e.frame from hrepack_frame)
      have ha_b60 : (e.ab 0 + 0xb50#64) + 16#64 = e.ab 0 + 0xb60#64 := by bv_solve
      sep_apply (show (ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 w16) ∗
          ptsToU64 (e.ab 0 + 0xb60#64) .full w8 ∗ H_err) ⊢
          SpqrErrorOwn (e.ab 0 + 0xb50#64) .full err by
        have hj : (ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 w16) ∗ ptsToU64 (e.ab 0 + 0xb60#64) .full w8) =
            ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 w16 ++ leBytes64 w8) := by
          unfold ptsToU64; rw [ptsTo_append (by simp [leBytes128_length, leBytes64_length]),
            leBytes128_length, ha_b60]
        rw [← sepConj_assoc, hj]; exact hpack (e.ab 0 + 0xb50#64) (e.ab0_off_bnd 0xb50 24 (by decide)))
      v5_sep_apply (forget_u64 (e.ab 0 + 0x790#64) nicheMinus2Word)
      v5_sep_apply (forget_q128 (e.ab 0 + 0x798#64) w16)
      v5_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) w8)
      v5_sep_apply (forget_ptsTo htail320 (p := e.ab 0 + 0x7b0#64))
      sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0x140 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x160 0x260 (by decide))
      sep_apply (uninit_merge (e.ab 0) 0x790 0x3c0 (by decide))
      have hrecv_err := recv_eq_dec_err F K hmp hdec
      have hphys_err : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs :=
        recvCost_eq_dec_err F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
          d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys d.chainNewPhys
          d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys hmp hdec
      have hslots_err : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs :=
        recvCost_eq_dec_err F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
          d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots d.chainNewSlots
          d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots hmp hdec
      exact Entails.trans (by sep_frame)
        (cleanup_b18 e hrecv_err (pa := pa1) (sa := sa1) (by rw [hphys_err]; omega) (by rw [hslots_err]; omega))
  | ok pre =>
    dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
    sep_apply hrepack_st
    let stPb : PqRatchetState := pbToPqRatchetState pre
    sep_apply (pqRatchetState_split_3 m.Block (e.ab 0 + 0x790#64) stPb)
    simp only [stPb, pbToPqRatchetState, BitVec.add_assoc]
    sep_apply (optVnPB_unpack_b17 m.Block (e.ab 0 + 0x790#64) pre.versionNegotiation (e.ab0_off_bnd 0x790 48 (by decide)))
    v5_exists vnW0; v5_exists vnW16; v5_exists vnW8; v5_exists vnTail16; v5_exists H_vn
    v5_pure_left ⟨hvnW0_ne2, hvnW0_none, hvnTail16, hvnRepack⟩
    sep_apply (e.hrel.reloc_opt_chain_pb pre.chain (e.ab 0 + 0x7c0#64) (e.ab0_off_bnd 0x7c0 0x50 (by decide)))
    v5_exists chBs; v5_exists H_ch; v5_pure_left ⟨hchLen, hchRepack⟩
    sep_apply (e.hrel.reloc_opt_inner_pb (pre.inner.map PqRatchetState.Inner.v1)
      (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0 (by decide)))
    v5_exists inBs; v5_exists H_in; v5_pure_left ⟨hinLen, hinRepack⟩
    simp only [BitVec.add_assoc]
    prog_steps_block
    v5_branch hbr
    swap
    · exfalso
      have heq2 : vnW0 = nicheMinus2Word := by
        have h0 : vnW0 + 2#64 = 0#64 := eq_of_beq (by simpa using hbr)
        unfold nicheMinus2Word; bv_omega
      exact hvnW0_ne2 heq2
    let tail320 : List (BitVec 8) := vnTail16 ++ chBs ++ inBs
    have htail320 : tail320.length = 320 := by simp [tail320, hvnTail16, hchLen, hinLen]
    have hjoin_src : (ptsTo (e.ab 0 + 0x7b0#64) .full vnTail16 ∗ ptsTo (e.ab 0 + 0x7c0#64) .full chBs ∗
        ptsTo (e.ab 0 + 0x810#64) .full inBs) = ptsTo (e.ab 0 + 0x7b0#64) .full tail320 := by
      have ha1 : (e.ab 0 + 0x7b0#64) + BitVec.ofNat 64 16 = e.ab 0 + 0x7c0#64 := by bv_solve
      have ha2 : (e.ab 0 + 0x7b0#64) + BitVec.ofNat 64 96 = e.ab 0 + 0x810#64 := by bv_solve
      dsimp only [tail320]
      rw [ptsTo_append (by simp [hvnTail16, hchLen, hinLen]),
        ptsTo_append (by simp [hvnTail16, hchLen]),
        List.length_append, hvnTail16, hchLen, ha1, ha2, sepConj_assoc]
    have hsplit_dst : ptsTo (e.ab 0 + 0x20#64) .full tail320 =
        (ptsTo (e.ab 0 + 0x20#64) .full vnTail16 ∗ ptsTo (e.ab 0 + 0x30#64) .full chBs ∗
          ptsTo (e.ab 0 + 0x80#64) .full inBs) := by
      have ha1 : (e.ab 0 + 0x20#64) + BitVec.ofNat 64 16 = e.ab 0 + 0x30#64 := by bv_solve
      have ha2 : (e.ab 0 + 0x20#64) + BitVec.ofNat 64 96 = e.ab 0 + 0x80#64 := by bv_solve
      dsimp only [tail320]
      rw [ptsTo_append (by simp [hvnTail16, hchLen, hinLen]),
        ptsTo_append (by simp [hvnTail16, hchLen]),
        List.length_append, hvnTail16, hchLen, ha1, ha2, sepConj_assoc]
    sep_apply (show (ptsTo (e.ab 0 + 0x7b0#64) .full vnTail16 ∗ ptsTo (e.ab 0 + 0x7c0#64) .full chBs ∗
        ptsTo (e.ab 0 + 0x810#64) .full inBs) ⊢ ptsTo (e.ab 0 + 0x7b0#64) .full tail320 by rw [hjoin_src]; exact Entails.rfl)
    prog_enter
    sep_apply (uninit_split (e.ab 0) 0x20 0x770 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0x20 0x140 0x630 (by decide))
    prog_steps_block
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [_, _, _]) rfl
      (topApiExt_memcpy .full tail320) rfl rfl
    · dsimp only [TopApiVDecBase.topApiRegsOf, memcpyUninitSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [htail320]
      apply call_pre_intro
      · sep_cancel; exact Entails.rfl
      · exact ⟨rfl, e.ab0_off_bnd 0x20 320 (by decide), e.ab0_off_bnd 0x7b0 320 (by decide)⟩
    intro _
    dsimp only [TopApiVDecBase.topApiRegsOf, memcpyUninitSpec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    sep_rw [hsplit_dst]
    sep_apply (hchRepack (e.ab 0 + 0x30#64) (e.ab0_off_bnd 0x30 0x50 (by decide)))
    sep_apply (hinRepack (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0 (by decide)))
    sep_apply (optPqInner_unpack_word0 m.Block (e.ab 0 + 0x80#64) (pre.inner.map PqRatchetState.Inner.v1)
      (e.ab0_off_bnd 0x80 0xe0 (by decide)))
    v5_exists innerW0; v5_exists inTail216; v5_exists H_in2; v5_pure_left ⟨_, hinnerW, hinRepack2⟩
    sep_apply (uninit_split (e.ab 0) 0x8 0x18 (by decide))
    sep_apply (uninit_split_off (e.ab 0) 0x8 0x10 0x8 (by decide))
    v5_sep_apply (forget_u64 (e.ab 0 + 0x790#64) vnW0)
    v5_sep_apply (forget_q128 (e.ab 0 + 0x798#64) vnW16)
    v5_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) vnW8)
    v5_sep_apply (forget_ptsTo htail320 (p := e.ab 0 + 0x7b0#64))
    prog_steps_block
    let pa := e.physAvail - d.decodePhys e.stateBs
    let sa := e.slotsAvail - d.decodeSlots e.stateBs
    have hpa_le : pa ≤ e.physAvail := Nat.sub_le _ _
    have hstVer_eq : (if (innerW0 + 3#64 == 0#64) = true then 0#32 else 1#32) =
        (if pre.inner = none then 0#32 else 1#32) := by
      have hcond : (innerW0 + 3#64 == 0#64) = true ↔ pre.inner = none := by
        rw [add3_beq_zero_iff, hinnerW]; cases pre.inner <;> simp [Option.map]
      by_cases h : pre.inner = none
      · simp [h, hcond.mpr h]
      · have hf : (innerW0 + 3#64 == 0#64) = false := by
          cases hc : (innerW0 + 3#64 == 0#64) with
          | false => rfl | true => exact absurd (hcond.mp hc) h
        simp [h, hf]
    have htr8 : ∀ v : BitVec 8, (BitVec.truncate 32 (BitVec.zeroExtend 64 v)).toNat = v.toNat := fun v => by
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 8 < 2 ^ 64)),
        Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 8 < 2 ^ 32))]
    have hze8 : ∀ v : BitVec 8, (BitVec.zeroExtend 32 v).toNat = v.toNat := fun v => by
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 8 < 2 ^ 32))
    v5_branch hbr_vn
    all_goals
      sep_apply (hvnRepack (e.ab 0) (by have h := e.ab0_bnd; dsimp only [TopApiVDecEnv.ab0] at h; omega))
      sep_apply (hinRepack2 (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0 (by decide)))
      sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0x140 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x160 0x260 (by decide))
      sep_apply (m.Heap_mono hpa1 hsa1)
      rw [hstVer_eq]
    · -- `B29`: `pre.versionNegotiation = none`
      have hvn_none : pre.versionNegotiation = none := hvnW0_none.mp ((add1_beq_zero_iff vnW0).mp hbr_vn)
      prog_enter
      prog_steps_block
      v5_branch hbr_cs
      · -- `B32`: `mp.version ≥ stVer`
        prog_enter
        prog_steps_block
        v5_branch hbr_eq
        · -- `B33`: `mp.version = stVer`
          prog_enter
          prog_steps_block
          v5_branch hbr_in
          · -- `B42`: `inner = none` -> `Ok {[], none}`
            change _ ⊢ TopApiWP e 42 _
            v5_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) vnW16)
            v5_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) vnW8)
            sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
            sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
            sep_apply (uninit_merge_off (e.ab 0) 0x790 0x3c0 0x7d0 (by decide))
            sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0xb90 (by decide))
            have hi : pre.inner = none := by
              have h := hinnerW.mp ((add3_beq_zero_iff innerW0).mp hbr_in)
              cases h0 : pre.inner with | none => rfl | some _ => simp [h0, Option.map] at h
            sep_apply (show (ptsTo remPtr e.dqMsg mp.remaining ∗ (frameNoMsg e ∗ msgRest)) ⊢ e.frame from hrepack_frame)
            have hrecv_ok := recv_eq_v0_novn F K hmp hdec hvn_none hi
            have hphys_ok : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs :=
              recvCost_eq_v0_novn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn_none hi
            have hslots_ok : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs :=
              recvCost_eq_v0_novn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn_none hi
            exact Entails.trans (by sep_frame)
              (cleanup_b42 e hrecv_ok hinnerW (by rw [hphys_ok]) (by rw [hslots_ok]))
          · -- `B34`: `inner = some pb`, `mp.version = 1#8`
            have ⟨pb, hi⟩ : ∃ pb, pre.inner = some pb := by
              cases h0 : pre.inner with
              | some pb => exact ⟨pb, rfl⟩
              | none => exfalso; exact absurd ((add3_beq_zero_iff innerW0).mpr (hinnerW.mpr (by simp [h0, Option.map]))) (by rw [hbr_in]; decide)
            simp only [hi, reduceCtorEq, ↓reduceIte] at hbr_eq
            have hv1 : mp.version = 1#8 := by
              rcases bv8_trichotomy mp.version with h0 | h1 | hgt
              · rw [h0] at hbr_eq; exact absurd hbr_eq (by decide)
              · exact h1
              · exfalso; change 1#8 < mp.version at hgt; rw [BitVec.lt_def] at hgt
                have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 mp.version) = 1#32 := eq_of_beq hbr_eq
                have := congrArg BitVec.toNat h1
                rw [htr8] at this; simp only [BitVec.toNat_ofNat] at this hgt; omega
            rw [hi]; dsimp only [Option.map, OptPqRatchetInnerPBOwn]
            change _ ⊢ TopApiWP e 34 _
            v5_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) vnW16)
            v5_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) vnW8)
            sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
            sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
            sep_apply (uninit_merge_off (e.ab 0) 0x790 0x3c0 0x7d0 (by decide))
            sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0xb90 (by decide))
            exact Entails.trans (by sep_frame)
              (neg_b34 e hmp hdec hi hv1 (fun vn h => by rw [hvn_none] at h; cases h)
                hrem_lt hrem_ne hrepack_frame le_rfl le_rfl hpa_le)
        · -- `B40`: `mp.version ≠ stVer`
          change _ ⊢ TopApiWP e 40 _
          v5_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) vnW16)
          v5_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) vnW8)
          sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
          sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
          sep_apply (uninit_merge_off (e.ab 0) 0x790 0x3c0 0x7d0 (by decide))
          sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0xb90 (by decide))
          sep_apply (show (ptsTo remPtr e.dqMsg mp.remaining ∗ (frameNoMsg e ∗ msgRest)) ⊢ e.frame from hrepack_frame)
          rw [hvn_none]
          have hrecv_n : pre.inner.map PqRatchetState.Inner.v1 = none →
              recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok { state := [], key := none } := fun hn => by
            have hi : pre.inner = none := by cases h : pre.inner with | none => rfl | some _ => simp [h, Option.map] at hn
            exact recv_eq_v0_novn F K hmp hdec hvn_none hi
          have hrecv_s : pre.inner.map PqRatchetState.Inner.v1 ≠ none →
              recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err .versionMismatch) := fun hs => by
            cases hi : pre.inner with
            | none => exact absurd (by simp [hi, Option.map]) hs
            | some pb =>
              simp only [hi, reduceCtorEq, ↓reduceIte] at hbr_cs hbr_eq
              have hgt : mp.version > 1#8 := by
                rcases bv8_trichotomy mp.version with h0 | h1 | hgt
                · rw [h0] at hbr_cs; exact absurd hbr_cs (by decide)
                · rw [h1] at hbr_eq; exact absurd hbr_eq (by decide)
                · exact hgt
              exact recv_eq_mismatch_novn F K hmp hdec hvn_none hi hgt
          have hpa_ok : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa := by
            cases hi : pre.inner with
            | none =>
              rw [show recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs from
                recvCost_eq_v0_novn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn_none hi]
            | some pb =>
              simp only [hi, reduceCtorEq, ↓reduceIte] at hbr_cs hbr_eq
              have hgt : mp.version > 1#8 := by
                rcases bv8_trichotomy mp.version with h0 | h1 | hgt
                · rw [h0] at hbr_cs; exact absurd hbr_cs (by decide)
                · rw [h1] at hbr_eq; exact absurd hbr_eq (by decide)
                · exact hgt
              rw [show recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs from
                recvCost_eq_mismatch_novn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn_none hi hgt]
          have hsa_ok : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa := by
            cases hi : pre.inner with
            | none =>
              rw [show recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs from
                recvCost_eq_v0_novn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn_none hi]
            | some pb =>
              simp only [hi, reduceCtorEq, ↓reduceIte] at hbr_cs hbr_eq
              have hgt : mp.version > 1#8 := by
                rcases bv8_trichotomy mp.version with h0 | h1 | hgt
                · rw [h0] at hbr_cs; exact absurd hbr_cs (by decide)
                · rw [h1] at hbr_eq; exact absurd hbr_eq (by decide)
                · exact hgt
              rw [show recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs from
                recvCost_eq_mismatch_novn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn_none hi hgt]
          exact Entails.trans (by sep_frame) (cleanup_b40 e hinnerW hrecv_n hrecv_s hpa_ok hsa_ok)
      · -- `B30`: `mp.version < stVer`
        have ⟨pb, hi⟩ : ∃ pb, pre.inner = some pb := by
          cases h0 : pre.inner with
          | some pb => exact ⟨pb, rfl⟩
          | none =>
            simp only [h0, ↓reduceIte, BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbr_cs; omega
        simp only [hi, reduceCtorEq, ↓reduceIte, BitVec.ule, decide_eq_false_iff_not, htr8, BitVec.toNat_ofNat] at hbr_cs
        have hv0 : mp.version = 0#8 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
        change _ ⊢ TopApiWP e 30 _
        v5_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) vnW16)
        v5_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) vnW8)
        sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x790 0x3c0 0x7d0 (by decide))
        sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0xb90 (by decide))
        sep_apply (show (ptsTo remPtr e.dqMsg mp.remaining ∗ (frameNoMsg e ∗ msgRest)) ⊢ e.frame from hrepack_frame)
        have hrecv_mv := recv_eq_minVer_novn F K hmp hdec hvn_none hi hv0
        have hphys_mv : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs :=
          recvCost_eq_minVer_novn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn_none hi hv0
        have hslots_mv : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs :=
          recvCost_eq_minVer_novn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn_none hi hv0
        exact Entails.trans (by sep_frame)
          (neg_b30 e hrecv_mv hinnerW (by rw [hphys_mv]) (by rw [hslots_mv]))
    · -- `B20`: `pre.versionNegotiation = some vn`
      have ⟨vn, hvn⟩ : ∃ vn, pre.versionNegotiation = some vn := by
        cases h0 : pre.versionNegotiation with
        | some vn => exact ⟨vn, rfl⟩
        | none => exfalso; exact absurd ((add1_beq_zero_iff vnW0).mpr (hvnW0_none.mpr h0)) (by rw [hbr_vn]; decide)
      rw [hvn]
      prog_enter
      v5_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) vnW16)
      v5_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) vnW8)
      sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x790 0x3c0 0x7d0 (by decide))
      sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0xb90 (by decide))
      sep_apply (optVnSome_unpack_fields m.Block (e.ab 0) vnW0 vn)
      v5_exists cap; v5_exists buf; v5_exists pad; v5_pure_left hvn_p
      sep_rw [ptsToU32_split_b0 (e.ab 0 + 40#64) vn.minVersion]
      prog_steps_block
      v5_branch hbr_min
      · -- `B30`: `mp.version < vn.minVersion.truncate 8`
        have hmin_lt : mp.version < vn.minVersion.truncate 8 := by
          simp only [BitVec.ult, decide_eq_true_eq, htr8, hze8] at hbr_min
          rw [BitVec.lt_def]; exact hbr_min
        sep_rw [← ptsToU32_split_b0 (e.ab 0 + 40#64) vn.minVersion]
        sep_apply (optVnSome_repack_fields m.Block (e.ab 0) vnW0 vn cap buf pad hvn_p)
        rw [← hvn]
        sep_apply (show (ptsTo remPtr e.dqMsg mp.remaining ∗ (frameNoMsg e ∗ msgRest)) ⊢ e.frame from hrepack_frame)
        have hrecv_mv := recv_eq_minVer_vn F K hmp hdec hvn hmin_lt
        have hphys_mv : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs :=
          recvCost_eq_minVer_vn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn hmin_lt
        have hslots_mv : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs :=
          recvCost_eq_minVer_vn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn hmin_lt
        exact Entails.trans (by sep_frame)
          (neg_b30 e hrecv_mv hinnerW (by rw [hphys_mv]) (by rw [hslots_mv]))
      · -- `B21`: `¬ (mp.version < vn.minVersion.truncate 8)`
        have hmin_ok : ¬ (mp.version < vn.minVersion.truncate 8) := by
          simp only [BitVec.ult, decide_eq_false_iff_not, htr8, hze8] at hbr_min
          rw [BitVec.lt_def]; exact hbr_min
        sep_rw [← ptsToU32_split_b0 (e.ab 0 + 40#64) vn.minVersion]
        sep_apply (optVnSome_repack_fields m.Block (e.ab 0) vnW0 vn cap buf pad hvn_p)
        prog_enter
        prog_steps_block
        v5_branch hbr_in
        · -- `B42`: `pre.inner = none`
          have hi : pre.inner = none := by
            have h := hinnerW.mp ((add3_beq_zero_iff innerW0).mp hbr_in)
            cases h0 : pre.inner with | none => rfl | some _ => simp [h0, Option.map] at h
          sep_apply (show (ptsTo remPtr e.dqMsg mp.remaining ∗ (frameNoMsg e ∗ msgRest)) ⊢ e.frame from hrepack_frame)
          have hrecv_ok := recv_eq_v0_vn F K hmp hdec hvn hmin_ok hi
          have hphys_ok : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs :=
            recvCost_eq_v0_vn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn hmin_ok hi
          have hslots_ok : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs :=
            recvCost_eq_v0_vn F K _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hdec hvn hmin_ok hi
          exact Entails.trans (by sep_frame)
            (cleanup_b42 e hrecv_ok hinnerW (by rw [hphys_ok]) (by rw [hslots_ok]))
        · -- `B22`: `pre.inner = some pb`, `stVer = 1#32`
          have ⟨pb, hi⟩ : ∃ pb : V1State, pre.inner = some pb := by
            cases h0 : pre.inner with
            | some pb => exact ⟨pb, rfl⟩
            | none => exfalso; exact absurd ((add3_beq_zero_iff innerW0).mpr (hinnerW.mpr (by simp [h0, Option.map]))) (by rw [hbr_in]; decide)
          simp only [hi, reduceCtorEq, ↓reduceIte]
          rw [hi] at hinnerW; dsimp only [Option.map, OptPqRatchetInnerPBOwn] at hinnerW ⊢
          rcases bv8_trichotomy mp.version with hv0 | hv1 | hgt
          · -- `mp.version = 0#8` -> `B22` (NE) -> `B23` (NE) -> `B52`
            prog_enter
            rw [hv0]
            prog_steps_block
            v5_branch hbr22
            · exfalso; exact absurd hbr22 (by decide)
            · prog_enter
              prog_steps_block
              v5_branch hbr23
              swap; · exfalso; exact absurd hbr23 (by decide)
              sep_apply (show (ptsTo remPtr e.dqMsg mp.remaining ∗ (frameNoMsg e ∗ msgRest)) ⊢ e.frame from hrepack_frame)
              rw [← hv0]
              exact Entails.trans (by sep_frame)
                (neg_b52 e hmp hdec hvn hi hmin_ok hv0 hinnerW le_rfl le_rfl hpa_le)
          · -- `mp.version = 1#8` -> `B22` (EQ) -> `B34`
            prog_enter
            rw [hv1]
            prog_steps_block
            v5_branch hbr22
            swap; · exfalso; exact absurd hbr22 (by decide)
            rw [← hvn]
            exact Entails.trans (by sep_frame)
              (neg_b34 e hmp hdec hi hv1 (fun vn' h => by rw [hvn] at h; injection h with heq; subst heq; rwa [← hv1])
                hrem_lt hrem_ne hrepack_frame le_rfl le_rfl hpa_le)
          · -- `mp.version > 1#8` -> `B22` (NE) -> `B23` (EQ) -> `B24`
            have hgt1 : 1 < mp.version.toNat := by
              change 1#8 < mp.version at hgt; rw [BitVec.lt_def] at hgt
              simp only [BitVec.toNat_ofNat] at hgt; omega
            have hcs : BitVec.ule 1#32 (BitVec.truncate 32 (BitVec.zeroExtend 64 mp.version)) = true := by
              simp only [BitVec.ule, htr8, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
            have hls : BitVec.ule (BitVec.truncate 32 (BitVec.zeroExtend 64 mp.version)) 1#32 = false := by
              simp only [BitVec.ule, htr8, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
            prog_enter
            prog_steps_block
            rw [hcs, hls]
            v5_branch hbr22
            · exfalso; exact absurd hbr22 (by decide)
            · prog_enter
              prog_steps_block
              v5_branch hbr23
              · exfalso; exact absurd hbr23 (by decide)
              · sep_apply (show (ptsTo remPtr e.dqMsg mp.remaining ∗ (frameNoMsg e ∗ msgRest)) ⊢ e.frame from hrepack_frame)
                exact Entails.trans (by sep_frame)
                  (neg_b24 e hmp hdec hvn hi hmin_ok hgt le_rfl le_rfl hpa_le)

end V5Helpers

end LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate
