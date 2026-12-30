/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.TablesHonest -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.ClampsLossless
public import Computational.Proofs.SpqrV1Sync.TopStateTight -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCodec
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal
import Computational.Proofs.E2E.ComposedBinaryLinkV1

/-!
# SPQR V1 `ReductionDsl` Primitives and Send-Chain Helpers

Provides `Comp` wrappers for SPQR V1 cryptographic operations, `TopStateTight` state split/join
and chain round-trip bridges, bounded list combinators (`listDropExpr`, `listGetExpr`,
`listSetExpr`), and `ReductionDsl` programs for chain resolution, `addEpoch`, and `Chain.sendKey`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.SpqrSimChain

open Computational.Proofs.E2E.Dsl.ClampsLossless (bRecvClosed_encodeRaw_take64000
  bSendClosed_encodeRaw_take64000 spqrChainNextKeyEval_take32_lossless spqrChainNextKeyRaw
  spqrChain_roundtrip spqrSplitJoin_topStateTight spqrVn_roundtrip
  v1State_encodeRaw_take64000_of_bOkTight)
open Computational.Proofs.E2E.Dsl.TablesHonest (cost_e2ePureOp e2eCryptoOp e2ePureOp
  eval_e2ePureOp)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.LibsignalSession (Crypto PublicKey ShaCompress)
open CryptoVerification.E2E (Bytes keyToBytes32_bytesToKey32)
open CryptoVerification.E2E.Costed (B BV256 BV512 E2EPureOp U32 U64 U8 e2eOps e2eSig
  splitSpqrPrev spqrBraidRecvEval spqrBraidSendEval spqrChainAddEpochEval spqrChainFromVnEval
  spqrChainNextKeyEval spqrChainOfV spqrChainT spqrChainToV spqrDirToV spqrEpochLinkT spqrJoinEval
  spqrMsgPayloadSuffix spqrNegotiateInitEval spqrParamsToV spqrSplitEval spqrVnOfV spqrVnT
  spqrVnToV)
open CryptoVerification.LibsignalSpqrV1 (Chain ChainEpoch ChainEpochDirection ChainPB ChainResult
  Direction EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH EpochSecret Message MlKem States StatesPanic
  StatesResult V1Recv V1Send V1State VersionNegotiationPB chainNextInfo coinBytes
  hkdfToSliceUnchecked hkdfToVecUnchecked pbToPqRatchetState spqrHkdfWith spqrPolyApi)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived (send_ct1_chunk)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received (recv_ct2_chunk)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeKey encodeMessage encodeOptMessage
  encodeState spqrDecodeState)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived (send_ct1)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received (recv_ct2)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk)
open CryptoVerification.SpqrV1Sync.InSync (St)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight RecvSmallTight TopStateTightW TopWitness
  topStateTightW_length_le)
open CryptoVerification.SpqrV1Sync.TopSync (SendPrevNil topBytes topPb vnOf)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain (chain_fromPb_intoPb length_nextAt
  length_seedAt)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCodec (decode_v1State spqrDecodeState_encodeState)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal (chainCur_le_phiB st_bCodec)
open ReductionDsl (Comp Env Expr Iface Ops Ty bits)

/-! ## SPQR primitive wrappers -/

@[expose] def spqrNegotiateInitC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod U8 (.prod U32 (B 32)))) :
    Comp (e2eOps ℓ P C K decT encT) I Γ (.prod .bool (.opt (.opt (B 32)))) :=
  .ret (e2eCryptoOp .spqrNegotiateInit a)

@[expose] def spqrBraidSendC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) BV512)) :
    Comp (e2eOps ℓ P C K decT encT) I Γ
      (.prod .bool (.opt (.prod (B 32) (.prod U64 (.prod (.opt (.prod U64 BV256)) (B 64)))))) :=
  .ret (e2eCryptoOp .spqrBraidSend a)

@[expose] def spqrBraidRecvC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) (.prod U64 (B 32)))) :
    Comp (e2eOps ℓ P C K decT encT) I Γ
      (.prod .bool (.prod .bool (.opt (.prod (.opt (.prod U64 BV256)) (B 32))))) :=
  .ret (e2eCryptoOp .spqrBraidRecv a)

@[expose] def spqrChainFromVnC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ spqrVnT) :
    Comp (e2eOps ℓ P C K decT encT) I Γ (.opt spqrChainT) :=
  .ret (e2eCryptoOp .spqrChainFromVn a)

@[expose] def spqrChainAddEpochC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod spqrChainT (.prod U64 BV256))) :
    Comp (e2eOps ℓ P C K decT encT) I Γ (.prod .bool (.opt spqrChainT)) :=
  .ret (e2eCryptoOp .spqrChainAddEpoch a)

@[expose] def spqrChainNextKeyC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) U32)) :
    Comp (e2eOps ℓ P C K decT encT) I Γ (.prod .bool (.opt (.prod (B 32) (.prod U32 BV256)))) :=
  .ret (e2eCryptoOp .spqrChainNextKey a)

@[simp] theorem cost_spqrNegotiateInitC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod U8 (.prod U32 (B 32)))) :
    (spqrNegotiateInitC I a).cost = a.cost + 1601 := rfl

@[simp] theorem cost_spqrBraidSendC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) BV512)) :
    (spqrBraidSendC I a).cost = a.cost + 3073 := rfl

@[simp] theorem cost_spqrBraidRecvC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) (.prod U64 (B 32)))) :
    (spqrBraidRecvC I a).cost = a.cost + 3073 := rfl

@[simp] theorem cost_spqrChainFromVnC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ spqrVnT) :
    (spqrChainFromVnC I a).cost = a.cost + 17 := rfl

@[simp] theorem cost_spqrChainAddEpochC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod spqrChainT (.prod U64 BV256))) :
    (spqrChainAddEpochC I a).cost = a.cost + 25 := rfl

@[simp] theorem cost_spqrChainNextKeyC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) U32)) :
    (spqrChainNextKeyC I a).cost = a.cost + 13 := rfl

@[simp] theorem queries_spqrNegotiateInitC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod U8 (.prod U32 (B 32)))) :
    (spqrNegotiateInitC I a).queries w ws = 0 := rfl

@[simp] theorem queries_spqrBraidSendC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) BV512)) :
    (spqrBraidSendC I a).queries w ws = 0 := rfl

@[simp] theorem queries_spqrBraidRecvC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) (.prod U64 (B 32)))) :
    (spqrBraidRecvC I a).queries w ws = 0 := rfl

@[simp] theorem queries_spqrChainFromVnC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ spqrVnT) :
    (spqrChainFromVnC I a).queries w ws = 0 := rfl

@[simp] theorem queries_spqrChainAddEpochC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod spqrChainT (.prod U64 BV256))) :
    (spqrChainAddEpochC I a).queries w ws = 0 := rfl

@[simp] theorem queries_spqrChainNextKeyC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) U32)) :
    (spqrChainNextKeyC I a).queries w ws = 0 := rfl

@[simp] theorem eval_spqrNegotiateInitC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod U8 (.prod U32 (B 32)))) (ρ : Env Γ) :
    (spqrNegotiateInitC I a).eval ρ =
      pure (spqrNegotiateInitEval C.F K (a.eval ρ).1 (a.eval ρ).2.1 (a.eval ρ).2.2) := rfl

@[simp] theorem eval_spqrBraidSendC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) BV512)) (ρ : Env Γ) :
    (spqrBraidSendC I a).eval ρ =
      pure (spqrBraidSendEval C.F K (a.eval ρ).1 (a.eval ρ).2) := rfl

@[simp] theorem eval_spqrBraidRecvC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) (.prod U64 (B 32)))) (ρ : Env Γ) :
    (spqrBraidRecvC I a).eval ρ =
      pure (spqrBraidRecvEval C.F K (a.eval ρ).1 (a.eval ρ).2.1 (a.eval ρ).2.2) := rfl

@[simp] theorem eval_spqrChainFromVnC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ spqrVnT) (ρ : Env Γ) :
    (spqrChainFromVnC I a).eval ρ = pure (spqrChainFromVnEval C.F (a.eval ρ)) := rfl

@[simp] theorem eval_spqrChainAddEpochC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod spqrChainT (.prod U64 BV256))) (ρ : Env Γ) :
    (spqrChainAddEpochC I a).eval ρ =
      pure (spqrChainAddEpochEval C.F (a.eval ρ).1 (a.eval ρ).2.1 (a.eval ρ).2.2) := rfl

@[simp] theorem eval_spqrChainNextKeyC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) U32)) (ρ : Env Γ) :
    (spqrChainNextKeyC I a).eval ρ =
      pure (spqrChainNextKeyEval C.F (a.eval ρ).1 (a.eval ρ).2) := rfl

/-! ## `TopStateTight` split/join and chain bridges -/

theorem topBytes_ne_nil (F : ShaCompress) (K : MlKem) (st : St F)
    (vn? : Option VersionNegotiationPB) (ch? : Option Chain) :
    topBytes F K st vn? ch? ≠ [] := by
  intro hnil
  have hlen : 0 < (topBytes F K st vn? ch?).length := by
    have hk : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
    change 0 < (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 vn? ++
      encodeOptMessage ChainPB.encodeRaw 2#32 (ch?.map Chain.intoPb) ++
      encodeMessage V1State.encodeRaw 3#32 st.into_pb).length
    simp only [encodeMessage, hk, List.length_append, List.length_singleton]
    omega
  rw [hnil] at hlen
  exact Nat.lt_irrefl 0 hlen

theorem spqrSplitEval_topStateTightW {ℓ : ℕ} (F : ShaCompress) (K : MlKem)
    {bytes : Bytes} {w : TopWitness F} (hw : TopStateTightW F K bytes w) :
    spqrSplitEval (ℓ := ℓ) bytes =
      some (some (V1State.encodeRaw w.st.into_pb),
        (w.vn?.map (spqrVnToV (ℓ := ℓ)),
         (w.ch?.map Chain.intoPb).map (spqrChainToV (ℓ := ℓ)))) := by
  have hlen : bytes.length ≤ 286196 := topStateTightW_length_le F K hw
  have henc : bytes = encodeState (pbToPqRatchetState (topPb w.st w.vn? w.ch?)) := hw.htop.hbytes
  have hdec : spqrDecodeState bytes = .ok (pbToPqRatchetState (topPb w.st w.vn? w.ch?)) := by
    rw [henc]
    exact spqrDecodeState_encodeState _ (henc ▸ by omega)
  unfold spqrSplitEval
  rw [hdec]
  dsimp only [pbToPqRatchetState, topPb, Option.map]
  rw [v1State_encodeRaw_take64000_of_bOkTight F K w.st hw.hbok]

theorem spqrJoinEval_topStateTightW {ℓ : ℕ} (F : ShaCompress) (K : MlKem)
    {bytes : Bytes} {w : TopWitness F} (hw : TopStateTightW F K bytes w) :
    spqrJoinEval (ℓ := ℓ)
      (some (V1State.encodeRaw w.st.into_pb),
        (w.vn?.map (spqrVnToV (ℓ := ℓ)),
         (w.ch?.map Chain.intoPb).map (spqrChainToV (ℓ := ℓ)))) = bytes := by
  obtain ⟨-, hrt⟩ := spqrSplitJoin_topStateTight (ℓ := ℓ) F K ⟨w, hw⟩
  rw [spqrSplitEval_topStateTightW (ℓ := ℓ) F K hw, Option.map_some, Option.some.injEq] at hrt
  exact hrt

theorem chainOk_send_next_le_64 (F : ShaCompress)
    (authKey : Bytes) (dir : Direction) (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ)
    (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch) :
    ∀ l ∈ ch.links, l.send.next.length ≤ 64 := by
  intro l hl_mem
  obtain ⟨i, hi_lt, hl_get⟩ := List.mem_iff_getElem.mp hl_mem
  have hl_opt : ch.links[i]? = some l := by
    simp [hi_lt, hl_get]
  let e := ch.sendEpoch.toNat - 1 + i
  have hlen := hok.hlen
  have hsend_le := hok.hsend_le
  by_cases hold : i = 0 ∧ 1 ≤ ch.sendEpoch.toNat
  · rcases hold with ⟨rfl, hpos⟩
    rw [hok.hsendOld l hpos hl_opt]
    decide
  · obtain ⟨l', hl', hsok⟩ := hok.hsendDir e (by omega) (by omega)
    rw [Nat.add_sub_cancel_left, hl_opt] at hl'
    injection hl' with hl'_eq
    subst hl'_eq
    rw [hsok.hnext, length_nextAt F _ (length_seedAt F authKey secret dir e)]
    decide

theorem spqrChain_roundtrip_chainOk {ℓ : ℕ} (F : ShaCompress)
    (authKey : Bytes) (dir : Direction) (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ)
    (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch)
    (hsp : SendPrevNil ch) (hsmall : RecvSmallTight ch)
    (hlen4 : ch.links.length ≤ 4) :
    spqrChainOfV (spqrChainToV (ℓ := ℓ) ch.intoPb) = ch.intoPb := by
  refine spqrChain_roundtrip ch.intoPb (by simpa [Chain.intoPb] using hlen4) ?_ ?_
  · dsimp only [Chain.intoPb]
    rw [hok.hroot]
    exact Nat.le_trans (List.length_take_le 32 _) (by decide)
  · intro lk hlk_mem
    dsimp only [Chain.intoPb] at hlk_mem
    rcases List.mem_map.mp hlk_mem with ⟨l, hl_mem, rfl⟩
    obtain ⟨i, hi_lt, hl_get⟩ := List.mem_iff_getElem.mp hl_mem
    have hl_opt : ch.links[i]? = some l := by
      simp [hi_lt, hl_get]
    let e := ch.sendEpoch.toNat - 1 + i
    have hlen := hok.hlen
    have hsend_le := hok.hsend_le
    refine ⟨?_, ?_⟩
    · intro s hs
      simp only [Option.mem_def, Option.some.injEq] at hs
      subst hs
      refine ⟨chainOk_send_next_le_64 F authKey dir secret sendCtr recvSet ch hok l hl_mem, ?_⟩
      dsimp only [ChainEpochDirection.intoPb]
      rw [hsp l hl_mem]
      decide
    · intro r hr
      simp only [Option.mem_def, Option.some.injEq] at hr
      subst hr
      obtain ⟨l', hl', hrok⟩ := hok.hrecvDir e (Nat.le_add_right _ _) (by omega)
      rw [Nat.add_sub_cancel_left, hl_opt] at hl'
      injection hl' with hl'_eq
      subst hl'_eq
      refine ⟨?_, Nat.le_trans (hsmall l hl_mem) (by decide)⟩
      dsimp only [ChainEpochDirection.intoPb]
      rw [hrok.hnext, length_nextAt F _ (length_seedAt F authKey secret dir.switch e)]
      decide

theorem topStateTightW_links_le_three (F : ShaCompress) (K : MlKem)
    {bytes : Bytes} {w : TopWitness F} (hw : TopStateTightW F K bytes w) :
    w.chE.links.length ≤ 3 := by
  have hlen := hw.htop.hok.hlen
  have hcur := hw.htop.hcur
  have hsendEp := hw.htop.hsendEp
  have hcur_le := chainCur_le_phiB w.st
  have hphi := hw.hphi
  omega

/-- Unpacks an `Except` bind equality `(x >>= f) = .ok b` into an existential witness. -/
theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ =>
    simp [bind, Except.bind]
  | ok a =>
    simp [bind, Except.bind]

private theorem statesOfPanic_eq_ok {α : Type}
    {x : Except StatesPanic α} {a : α} :
    StatesResult.ofPanic x = .ok a ↔ x = .ok a := by
  cases x with
  | error _ =>
    simp [StatesResult.ofPanic]
  | ok _ =>
    simp [StatesResult.ofPanic]

theorem states_send_secret_len (F : ShaCompress) (K : MlKem) {st st' : St F}
    {tape tape' : Bytes} {m : Message spqrPolyApi} {es : EpochSecret}
    (h : st.send K tape = .ok ({ msg := m, key := some es, state := st' }, tape')) :
    es.secret.length = 32 := by
  cases st with
  | headerReceived state =>
    simp only [States.send, except_bind_eq_ok, statesOfPanic_eq_ok, send_ct1_chunk, send_ct1,
      Except.ok.injEq, Prod.mk.injEq, V1Send.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨⟨_, _, _, _⟩, ⟨⟨_, _, _, _⟩, ⟨_, _, _, hsec1, _, _, hucEq⟩, _, _, _, _, hchEq⟩,
      ⟨_, rfl, _⟩, _⟩
    cases hchEq
    cases hucEq
    change Except.ok (hkdfToVecUnchecked F _ _ _ 32) = Except.ok _ at hsec1
    cases hsec1
    simp [hkdfToVecUnchecked, hkdfToSliceUnchecked]
  | _ =>
    simp only [States.send, except_bind_eq_ok, Except.ok.injEq, Prod.mk.injEq, V1Send.mk.injEq,
      reduceCtorEq, false_and, and_false, exists_false] at h

theorem states_recv_secret_len (F : ShaCompress) (K : MlKem) {st st' : St F}
    {m : Message spqrPolyApi} {es : EpochSecret}
    (h : st.recv K m = .ok { key := some es, state := st' }) :
    es.secret.length = 32 := by
  cases st with
  | ekSentCt1Received state =>
    simp only [States.recv] at h
    split_ifs at h
    · cases h
    · cases hp : m.payload with
      | ct2 chunk =>
        rw [hp, except_bind_eq_ok] at h
        rcases h with ⟨res, hres, hret⟩
        cases res with
        | stillReceiving _ => cases hret
        | done p =>
          cases hret
          unfold recv_ct2_chunk at hres
          split_ifs at hres
          simp only [except_bind_eq_ok] at hres
          rcases hres with ⟨_, _, _ | _, _, hres3⟩
          · cases hres3
          · dsimp only at hres3
            split_ifs at hres3
            simp only [except_bind_eq_ok, recv_ct2] at hres3
            rcases hres3 with ⟨⟨_, _⟩, ⟨_, _, ss1, hss1, _, _, _ | _, _, huc5⟩, _, _, hres5⟩
            · cases huc5
            · cases hres5
              dsimp only at huc5
              split_ifs at huc5
              cases huc5
              change Except.ok (hkdfToVecUnchecked F _ _ _ 32) = Except.ok ss1 at hss1
              cases hss1
              simp [hkdfToVecUnchecked, hkdfToSliceUnchecked]
      | _ =>
        rw [hp] at h
        cases h
  | _ =>
    simp only [States.recv] at h
    split_ifs at h
    all_goals
      first
      | cases h
      | simp only [except_bind_eq_ok, Except.ok.injEq, V1Recv.mk.injEq, reduceCtorEq,
          false_and, and_false, exists_false] at h
      | (cases hp : m.payload
         all_goals
           rw [hp] at h
           simp only [except_bind_eq_ok, Except.ok.injEq, V1Recv.mk.injEq, reduceCtorEq,
             false_and, and_false, exists_false] at h
         all_goals
           rcases h with ⟨res, _, hret⟩
           cases res <;> cases hret)

theorem decode_v1State_of_bOkTight (F : ShaCompress) (K : MlKem) (st : St F)
    (hbok : BOkTight st) :
    V1State.decode (V1State.encodeRaw st.into_pb) = .ok st.into_pb := by
  have htk := v1State_encodeRaw_take64000_of_bOkTight F K st hbok
  have hle : (V1State.encodeRaw st.into_pb).length ≤ 64000 := by
    rw [← htk]
    exact List.length_take_le 64000 _
  exact decode_v1State st.into_pb (Nat.lt_of_le_of_lt hle (by decide))

theorem spqrBraidSendEval_of_bOkTight {ℓ : ℕ} (F : ShaCompress) (K : MlKem)
    (st : St F) (hbok : BOkTight st) (coins : BitVec 512) :
    spqrBraidSendEval (ℓ := ℓ) F K (V1State.encodeRaw st.into_pb) coins =
      match st.send K (coinBytes coins) with
      | .error (.panic _) => (true, none)
      | .error (.err _) => (false, none)
      | .ok (sOut, _) =>
        (false, some (V1State.encodeRaw sOut.state.into_pb,
          (sOut.msg.epoch,
           (sOut.key.map (fun es => (es.epoch, bytesToKey32 es.secret)),
            spqrMsgPayloadSuffix sOut.msg)))) := by
  unfold spqrBraidSendEval
  rw [decode_v1State_of_bOkTight F K st hbok]
  dsimp only
  rw [st_bCodec F st hbok.1]
  dsimp only
  cases hs : st.send K (coinBytes coins) with
  | error err =>
    cases err <;> rfl
  | ok p =>
    rcases p with ⟨⟨m, key, st'⟩, tape'⟩
    dsimp only
    rw [bSendClosed_encodeRaw_take64000 F K hbok hs]

theorem spqrBraidRecvEval_of_bOkTight {ℓ : ℕ} (F : ShaCompress) (K : MlKem)
    (st : St F) (hbok : BOkTight st) (msgEpoch : BitVec 64) (remaining : Bytes) :
    spqrBraidRecvEval (ℓ := ℓ) F K (V1State.encodeRaw st.into_pb) msgEpoch remaining =
      match Message.deserialize spqrPolyApi msgEpoch remaining with
      | .error e => (false, e.isStateDecode, none)
      | .ok sckaMsg =>
        match st.recv K sckaMsg with
        | .error (.panic _) => (true, false, none)
        | .error (.err e) => (false, e.isStateDecode, none)
        | .ok rOut =>
          (false, false, some (rOut.key.map (fun es => (es.epoch, bytesToKey32 es.secret)),
            V1State.encodeRaw rOut.state.into_pb)) := by
  unfold spqrBraidRecvEval
  cases hd : Message.deserialize spqrPolyApi msgEpoch remaining with
  | error e => rfl
  | ok sckaMsg =>
    dsimp only
    rw [decode_v1State_of_bOkTight F K st hbok]
    dsimp only
    rw [st_bCodec F st hbok.1]
    dsimp only
    cases hr : st.recv K sckaMsg with
    | error err =>
      cases err <;> rfl
    | ok rOut =>
      rcases rOut with ⟨key, st'⟩
      dsimp only
      rw [bRecvClosed_encodeRaw_take64000 F K hbok hr]

/-! ## Bounded list combinators -/

/-- Indexed right fold applying `step (off + k) ys[k]` from right to left starting at `init`. -/
@[expose] def foldrIdx {α β : Type} (step : ℕ → α → β → β) : ℕ → List α → β → β
  | _, [], init => init
  | off, y :: rest, init => step off y (foldrIdx step (off + 1) rest init)

private theorem foldr_idx_aux {α β : Type} (step : ℕ → α → β → β) (init : β) :
    ∀ (ys : List α) (off : ℕ),
      ys.foldr (fun y (p : ℕ × β) => (p.1 - 1, step (p.1 - 1) y p.2)) (off + ys.length, init) =
        (off, foldrIdx step off ys init)
  | [], _ => rfl
  | y :: rest, off => by
    have hlen : off + (y :: rest).length = (off + 1) + rest.length := by
      simp only [List.length_cons]
      omega
    rw [List.foldr_cons, hlen, foldr_idx_aux step init rest (off + 1), Nat.add_sub_cancel]
    rfl

/-- Evaluates a counter-decrementing `List.foldr` from `(xs.length, init)` via `foldrIdx`. -/
theorem foldr_idx_snd {α β : Type} (step : ℕ → α → β → β) (init : β) (xs : List α) :
    (xs.foldr (fun y (p : ℕ × β) => (p.1 - 1, step (p.1 - 1) y p.2)) (xs.length, init)).2 =
      foldrIdx step 0 xs init := by
  have h := congrArg Prod.snd (foldr_idx_aux step init xs 0)
  simpa using h

private theorem foldrIdx_cons_length {α β : Type} (g : ℕ → α → β) :
    ∀ (ys : List α) (off : ℕ),
      (foldrIdx (fun k y acc => g k y :: acc) off ys []).length = ys.length
  | [], _ => rfl
  | _ :: rest, off => by simp [foldrIdx, foldrIdx_cons_length g rest (off + 1)]

private theorem foldrIdx_cons_getElem {α β : Type} (g : ℕ → α → β) :
    ∀ (ys : List α) (off j : ℕ) (hj : j < ys.length),
      (foldrIdx (fun k y acc => g k y :: acc) off ys [])[j]'(by
        rw [foldrIdx_cons_length]
        exact hj) = g (off + j) ys[j]
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => by simp [foldrIdx]
  | _ :: rest, off, j + 1, hj => by
    have ih := foldrIdx_cons_getElem g rest (off + 1) j (Nat.lt_of_succ_lt_succ hj)
    simpa [foldrIdx, Nat.add_assoc, Nat.add_comm 1 j] using ih

/-- Proves equality between a cons-based `foldrIdx` and a list `zs` via length and elements. -/
theorem foldrIdx_cons_ext {α β : Type} (g : ℕ → α → β) (ys : List α) (zs : List β)
    (hlen : ys.length = zs.length)
    (hget : ∀ (j : ℕ) (hj : j < ys.length), g j ys[j] = zs[j]'(hlen ▸ hj)) :
    foldrIdx (fun k y acc => g k y :: acc) 0 ys [] = zs := by
  apply List.ext_getElem
  · rw [foldrIdx_cons_length, hlen]
  · intro j hj1 _
    rw [foldrIdx_cons_length] at hj1
    exact (foldrIdx_cons_getElem g ys 0 j hj1).trans (by simpa using hget j hj1)

/-- Computes `l.drop n` in `Expr` on lists of length at most `K`. -/
@[expose] def listDropExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (n : Expr O Γ .nat) (l : Expr O Γ (.list t)) :
    Expr O Γ (.list t) :=
  .letE (.pair n l)
    (.snd (.foldrB K (.snd .v0)
      (.pair (.len (.take (.nat K) (.snd .v0))) .nil)
      (.letE (.sub (.fst .v1) (.nat 1))
        (.pair .v0 (.ite (.not (.lt .v0 (.fst .v3))) (.cons .v1 (.snd .v2)) (.snd .v2))))))

theorem eval_listDropExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (n : Expr O Γ .nat) (l : Expr O Γ (.list t)) (ρ : Env Γ)
    (hlen : (l.eval ρ).length ≤ K) :
    (listDropExpr K n l).eval ρ = (l.eval ρ).drop (n.eval ρ) := by
  simp only [listDropExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
    List.take_of_length_le hlen, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  rw [foldr_idx_snd (step := fun k (y : t.denote) acc => if n.eval ρ ≤ k then y :: acc else acc)]
  suffices ∀ (m : ℕ) (ys : List t.denote) (off : ℕ),
      foldrIdx (fun k y acc => if m ≤ k then y :: acc else acc) off ys [] =
        ys.drop (m - off) by
    simpa using this (n.eval ρ) (l.eval ρ) 0
  intro m ys off
  induction ys generalizing off with
  | nil => simp [foldrIdx]
  | cons y rest ih =>
    simp only [foldrIdx, ih (off + 1)]
    by_cases hle : m ≤ off
    · simp [hle, Nat.sub_eq_zero_of_le hle, Nat.sub_eq_zero_of_le (by omega : m ≤ off + 1)]
    · simp [hle, show m - off = (m - (off + 1)) + 1 by omega]

/-- Computes `l[idx]?` in `Expr` on lists of length at most `K`. -/
@[expose] def listGetExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (idx : Expr O Γ .nat) (l : Expr O Γ (.list t)) :
    Expr O Γ (.opt t) :=
  .letE (.pair idx l)
    (.snd (.foldrB K (.snd .v0)
      (.pair (.len (.take (.nat K) (.snd .v0))) .none)
      (.letE (.sub (.fst .v1) (.nat 1))
        (.pair .v0 (.ite (.eqN .v0 (.fst .v3)) (.some .v1) (.snd .v2))))))

theorem eval_listGetExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (idx : Expr O Γ .nat) (l : Expr O Γ (.list t)) (ρ : Env Γ)
    (hlen : (l.eval ρ).length ≤ K) :
    (listGetExpr K idx l).eval ρ = (l.eval ρ)[idx.eval ρ]? := by
  simp only [listGetExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
    List.take_of_length_le hlen, decide_eq_true_eq]
  rw [foldr_idx_snd (step := fun k (y : t.denote) acc => if k = idx.eval ρ then some y else acc)]
  suffices ∀ (m : ℕ) (ys : List t.denote) (off : ℕ),
      foldrIdx (fun k y acc => if k = m then some y else acc) off ys none =
        if off ≤ m then ys[m - off]? else none by
    simpa using this (idx.eval ρ) (l.eval ρ) 0
  intro m ys off
  induction ys generalizing off with
  | nil => simp [foldrIdx]
  | cons y rest ih =>
    simp only [foldrIdx, ih (off + 1)]
    by_cases heq : off = m
    · subst heq
      simp
    · by_cases hle : off ≤ m
      · simp [heq, hle, show off + 1 ≤ m by omega, show m - off = (m - (off + 1)) + 1 by omega]
      · simp [heq, hle, show ¬ (off + 1 ≤ m) by omega]

/-- Computes `l.set idx val` in `Expr` on lists of length at most `K`. -/
@[expose] def listSetExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (idx : Expr O Γ .nat) (val : Expr O Γ t)
    (l : Expr O Γ (.list t)) : Expr O Γ (.list t) :=
  .letE (.pair idx (.pair val l))
    (.snd (.foldrB K (.snd (.snd .v0))
      (.pair (.len (.take (.nat K) (.snd (.snd .v0)))) .nil)
      (.letE (.sub (.fst .v1) (.nat 1))
        (.pair .v0 (.cons (.ite (.eqN .v0 (.fst .v3)) (.fst (.snd .v3)) .v1) (.snd .v2))))))

theorem eval_listSetExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (idx : Expr O Γ .nat) (val : Expr O Γ t)
    (l : Expr O Γ (.list t)) (ρ : Env Γ)
    (hlen : (l.eval ρ).length ≤ K) :
    (listSetExpr K idx val l).eval ρ = (l.eval ρ).set (idx.eval ρ) (val.eval ρ) := by
  simp only [listSetExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
    List.take_of_length_le hlen, decide_eq_true_eq]
  rw [foldr_idx_snd (step := fun k (y : t.denote) acc =>
    (if k = idx.eval ρ then val.eval ρ else y) :: acc)]
  refine foldrIdx_cons_ext _ _ _ (by simp) fun j hj => ?_
  rw [List.getElem_set]
  by_cases hji : j = idx.eval ρ
  · subst hji
    simp
  · simp [hji, Ne.symm hji]

/-! ## Chain resolution, `addEpoch`, and `Chain.sendKey` -/

@[expose] def spqrEpochIdxExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (curEp : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (linksLen : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (epoch : Expr (e2eOps ℓ P C K decT encT) Γ U64) :
    Expr (e2eOps ℓ P C K decT encT) Γ (.opt .nat) :=
  .letE (.pair curEp (.pair linksLen epoch))
    (.ite (e2ePureOp .u64Lt (.pair (.fst .v0) (.snd (.snd .v0))))
      .none
      (.letE (e2ePureOp .u64ToNat (e2ePureOp .u64Sub (.pair (.fst .v0) (.snd (.snd .v0)))))
        (.ite (.lt .v0 (.fst (.snd .v1)))
          (.some (.sub (.sub (.fst (.snd .v1)) (.nat 1)) .v0))
          .none)))

theorem eval_spqrEpochIdxExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (curEp : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (linksLen : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (epoch : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (ρ : Env Γ) (ch : Chain)
    (hcur : curEp.eval ρ = ch.currentEpoch)
    (hlen : linksLen.eval ρ = ch.links.length) :
    (spqrEpochIdxExpr curEp linksLen epoch).eval ρ =
      (ch.epochIdx (epoch.eval ρ)).toOption := by
  simp only [spqrEpochIdxExpr, Expr.eval, eval_e2ePureOp,
    Expr.v0, Expr.v1, Env.get, hcur, hlen, Chain.epochIdx, gt_iff_lt]
  dsimp only [E2EPureOp.eval]
  by_cases hgt : ch.currentEpoch < epoch.eval ρ
  · simp [hgt, Except.toOption]
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : (ch.currentEpoch - epoch.eval ρ).toNat < ch.links.length
    · simp only [hlt, decide_true, ↓reduceIte,
        show ¬ ((ch.currentEpoch - epoch.eval ρ).toNat ≥ ch.links.length) by omega,
        Except.toOption]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
        show (ch.currentEpoch - epoch.eval ρ).toNat ≥ ch.links.length by omega, Except.toOption]

@[expose] def spqrResolveChainComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (vn? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt spqrVnT))
    (ch? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt spqrChainT)) :
    Comp (e2eOps ℓ P C K decT encT) I Γ (.opt spqrChainT) :=
  .caseOpt ch?
    (.caseOpt vn? (.ret .none) (spqrChainFromVnC I .v0))
    (.ret (.some .v0))

theorem queries_spqrResolveChainComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (vn? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt spqrVnT))
    (ch? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt spqrChainT)) :
    (spqrResolveChainComp I vn? ch?).queries w ws = 0 := by
  simp [spqrResolveChainComp, Comp.queries]

theorem eval_spqrResolveChainComp_topStateTightW {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (vnExpr : Expr (e2eOps ℓ P C K decT encT) Γ (.opt spqrVnT))
    (chExpr : Expr (e2eOps ℓ P C K decT encT) Γ (.opt spqrChainT))
    (ρ : Env Γ) {bytes : Bytes} {w : TopWitness C.F} (hw : TopStateTightW C.F K bytes w)
    (hvn : vnExpr.eval ρ = w.vn?.map (spqrVnToV (ℓ := ℓ)))
    (hch : chExpr.eval ρ = (w.ch?.map Chain.intoPb).map (spqrChainToV (ℓ := ℓ))) :
    (spqrResolveChainComp I vnExpr chExpr).eval ρ =
      pure (some (spqrChainToV (ℓ := ℓ) w.chE.intoPb)) := by
  simp only [spqrResolveChainComp]
  rcases hw.htop.hch with hch_some | ⟨hch_none, hvn_some, hcf⟩
  · simp only [Comp.eval, hch, hch_some, Option.map_some, Expr.eval, Expr.v0, Env.get]
  · simp only [Comp.eval, hch, hch_none, Option.map_none, hvn, hvn_some, Option.map_some,
      eval_spqrChainFromVnC, Expr.eval, Expr.v0, Env.get, spqrChainFromVnEval]
    have hrt : spqrVnOfV (spqrVnToV (ℓ := ℓ) (vnOf w.dir w.authKey)) = vnOf w.dir w.authKey := by
      apply spqrVn_roundtrip
      simp [vnOf, hw.hauth]
    rw [hrt, hcf]

@[expose] def spqrAddEpochOptComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ch : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epSec? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.prod U64 BV256))) :
    Comp (e2eOps ℓ P C K decT encT) I Γ (.opt spqrChainT) :=
  .bind (.ret (.pair ch epSec?))
    (.caseOpt (.snd .v0)
      (.ret (.some (.fst .v0)))
      (.bind (spqrChainAddEpochC I (.pair (.fst .v1) .v0))
        (.ret (.snd .v0))))

theorem queries_spqrAddEpochOptComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (ch : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epSec? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.prod U64 BV256))) :
    (spqrAddEpochOptComp I ch epSec?).queries w ws = 0 := by
  simp [spqrAddEpochOptComp, Comp.queries]

theorem eval_spqrAddEpochOptComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (chExpr : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epSecExpr : Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.prod U64 BV256)))
    (ρ : Env Γ) (authKey : Bytes) (dir : Direction) (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ)
    (recvSet : ℕ → Finset ℕ) (chE : Chain) (key : Option EpochSecret)
    (hok : ChainOk C.F authKey dir secret sendCtr recvSet chE)
    (hsp : SendPrevNil chE) (hsmall : RecvSmallTight chE)
    (hlen3 : chE.links.length ≤ 3)
    (hch : chExpr.eval ρ = spqrChainToV (ℓ := ℓ) chE.intoPb)
    (hkey : epSecExpr.eval ρ = key.map (fun es => (es.epoch, bytesToKey32 es.secret)))
    (hsec_len : ∀ es, key = some es → es.secret.length = 32) :
    (spqrAddEpochOptComp I chExpr epSecExpr).eval ρ =
      pure (match key with
        | none => some (spqrChainToV (ℓ := ℓ) chE.intoPb)
        | some es =>
          match chE.addEpoch (spqrHkdfWith C.F) es with
          | .ok ch1 => some (spqrChainToV (ℓ := ℓ) ch1.intoPb)
          | .error _ => none) := by
  simp only [spqrAddEpochOptComp]
  cases key with
  | none =>
    simp [Comp.eval, Expr.eval, Expr.v0, Env.get, hkey, hch]
  | some es =>
    have hes32 : es.secret.length = 32 := hsec_len es rfl
    have hrt : spqrChainOfV (spqrChainToV (ℓ := ℓ) chE.intoPb) = chE.intoPb :=
      spqrChain_roundtrip_chainOk C.F authKey dir secret sendCtr recvSet chE hok hsp hsmall
        (by omega)
    have hfpb := chain_fromPb_intoPb C.F authKey dir secret sendCtr recvSet chE hok
    simp only [Comp.eval, hkey, Option.map_some, eval_spqrChainAddEpochC, Expr.eval,
      Expr.v0, Expr.v1, Env.get, hch, pure_bind, spqrChainAddEpochEval, hrt, hfpb,
      keyToBytes32_bytesToKey32 es.secret hes32]
    cases es
    cases chE.addEpoch (spqrHkdfWith C.F) _ <;> rfl

@[expose] def clearLinkSendNext {ℓ : ℕ} (lk : (spqrEpochLinkT (ℓ := ℓ)).denote) :
    (spqrEpochLinkT (ℓ := ℓ)).denote :=
  (lk.1.map (fun s => (s.1, ([], s.2.2))), lk.2)

@[expose] def clearLinkSendNextExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (lk : Expr (e2eOps ℓ P C K decT encT) Γ spqrEpochLinkT) :
    Expr (e2eOps ℓ P C K decT encT) Γ spqrEpochLinkT :=
  .letE lk
    (.pair
      (.caseOpt (.fst .v0)
        .none
        (.some (.pair (.fst .v0) (.pair (e2ePureOp (.bytesLit 32 []) .unit) (.snd (.snd .v0))))))
      (.snd .v0))

theorem eval_clearLinkSendNextExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (lk : Expr (e2eOps ℓ P C K decT encT) Γ spqrEpochLinkT) (ρ : Env Γ) :
    (clearLinkSendNextExpr lk).eval ρ = clearLinkSendNext (lk.eval ρ) := by
  rcases h : lk.eval ρ with ⟨s?, r?⟩
  simp only [clearLinkSendNextExpr, clearLinkSendNext, h, Expr.eval, eval_e2ePureOp,
    Expr.v0, Env.get]
  dsimp only [E2EPureOp.eval]
  cases s? <;> rfl

@[expose] def clearSendPrefixV {ℓ : ℕ} :
    ℕ → List (spqrEpochLinkT (ℓ := ℓ)).denote → List (spqrEpochLinkT (ℓ := ℓ)).denote
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, x :: xs => clearLinkSendNext x :: clearSendPrefixV n xs

@[expose] def linksClearSendPrefixExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (n : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (links : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrEpochLinkT)) :
    Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrEpochLinkT) :=
  .letE (.pair n links)
    (.snd (.foldrB 4 (.snd .v0)
      (.pair (.len (.take (.nat 4) (.snd .v0))) .nil)
      (.letE (.sub (.fst .v1) (.nat 1))
        (.pair .v0
          (.cons (.ite (.lt .v0 (.fst .v3)) (clearLinkSendNextExpr .v1) .v1) (.snd .v2))))))

private theorem clearSendPrefixV_map_intoPb {ℓ : ℕ} :
    ∀ (n : ℕ) (lks : List ChainEpoch),
      clearSendPrefixV n
        (lks.map (fun lk =>
          (some (spqrDirToV (ℓ := ℓ) lk.send.intoPb),
           some (spqrDirToV (ℓ := ℓ) lk.recv.intoPb)))) =
      (Chain.clearSendNextPrefix n lks).map (fun lk =>
        (some (spqrDirToV (ℓ := ℓ) lk.send.intoPb),
         some (spqrDirToV (ℓ := ℓ) lk.recv.intoPb)))
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, lk :: rest => by
    simp only [List.map_cons, Chain.clearSendNextPrefix, clearSendPrefixV,
      clearSendPrefixV_map_intoPb n rest, List.cons.injEq, and_true]
    simp [clearLinkSendNext, ChainEpochDirection.clearNext, ChainEpochDirection.intoPb, spqrDirToV]

theorem eval_linksClearSendPrefixExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (n : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (links : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrEpochLinkT))
    (ρ : Env Γ) (hlen : (links.eval ρ).length ≤ 4) :
    (linksClearSendPrefixExpr n links).eval ρ =
      clearSendPrefixV (n.eval ρ) (links.eval ρ) := by
  simp only [linksClearSendPrefixExpr, Expr.eval, eval_clearLinkSendNextExpr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get, List.take_of_length_le hlen, decide_eq_true_eq]
  rw [foldr_idx_snd (step := fun k (y : (spqrEpochLinkT (ℓ := ℓ)).denote) acc =>
    (if k < n.eval ρ then clearLinkSendNext y else y) :: acc)]
  suffices ∀ (m : ℕ) (ys : List (spqrEpochLinkT (ℓ := ℓ)).denote) (off : ℕ),
      foldrIdx (fun k y acc => (if k < m then clearLinkSendNext y else y) :: acc)
        off ys [] = clearSendPrefixV (m - off) ys by
    simpa using this (n.eval ρ) (links.eval ρ) 0
  intro m ys off
  induction ys generalizing off with
  | nil =>
    cases m - off with
    | zero => rfl
    | succ _ => rfl
  | cons y rest ih =>
    simp only [foldrIdx, ih (off + 1)]
    by_cases hlt : off < m
    · simp [hlt, show m - off = (m - (off + 1)) + 1 by omega, clearSendPrefixV]
    · simp [hlt, show m - off = 0 by omega, show m - (off + 1) = 0 by omega, clearSendPrefixV]

/-- Simulates `Chain.sendKey` on `(ch, epoch)` in `ReductionDsl`. -/
@[expose] def spqrChainSendKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ch : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epoch : Expr (e2eOps ℓ P C K decT encT) Γ U64) :
    Comp (e2eOps ℓ P C K decT encT) I Γ
      (.opt (.prod spqrChainT (.prod U32 BV256))) :=
  .bind (.ret (.pair ch epoch))
    (.ite (e2ePureOp .u64Lt
        (.pair (.snd .v0) (.fst (.snd (.snd (.snd (.snd (.fst .v0))))))))
      (.ret .none)
      (.caseOpt
        (spqrEpochIdxExpr
          (.fst (.snd (.fst .v0)))
          (.len (.fst (.snd (.snd (.fst .v0)))))
          (.snd .v0))
        (.ret .none)
        (.bind (.ret
          (.ite (e2ePureOp .u64Eq
              (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))) (.snd .v1)))
            (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v1))))))
              (.pair (.fst (.snd (.snd (.fst .v1)))) .v0))
            (.letE (.sub .v0 (.nat 1))
              (.letE (.sub .v1 .v0)
                (.pair (.snd .v3)
                  (.pair
                    (linksClearSendPrefixExpr .v0
                      (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3))))))
                    .v0))))))
          (.caseOpt (listGetExpr 4 (.snd (.snd .v0)) (.fst (.snd .v0)))
            (.ret .none)
            (.caseOpt (.fst .v0)
              (.ret .none)
              (.bind (spqrChainNextKeyC I (.pair (.fst (.snd .v0)) (.fst .v0)))
                (.caseOpt (.snd .v0)
                  (.ret .none)
                  (.ret (.some (.pair
                    (.pair (.fst (.fst .v6))
                      (.pair (.fst (.snd (.fst .v6)))
                        (.pair
                          (listSetExpr 4 (.snd (.snd .v4))
                            (.pair (.some (.pair (.fst (.snd .v0))
                              (.pair (.fst .v0) (.snd (.snd .v2)))))
                              (.snd .v3))
                            (.fst (.snd .v4)))
                          (.pair (.fst (.snd (.snd (.snd (.fst .v6)))))
                            (.pair (.fst .v4)
                              (.snd (.snd (.snd (.snd (.snd (.fst .v6)))))))))))
                    (.snd .v0)))))))))))

theorem queries_spqrChainSendKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (ch : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epoch : Expr (e2eOps ℓ P C K decT encT) Γ U64) :
    (spqrChainSendKeyComp I ch epoch).queries w ws = 0 := by
  simp [spqrChainSendKeyComp, Comp.queries]

/-- Projects the links field of `spqrChainToV ch.intoPb` when `ch.links.length ≤ 4`. -/
theorem spqrChainToV_links_eq {ℓ : ℕ} (ch : Chain) (hlen4 : ch.links.length ≤ 4) :
    (spqrChainToV (ℓ := ℓ) ch.intoPb).2.2.1 =
      ch.links.map (fun lk =>
        (some (spqrDirToV (ℓ := ℓ) lk.send.intoPb),
         some (spqrDirToV (ℓ := ℓ) lk.recv.intoPb))) := by
  dsimp only [spqrChainToV, Chain.intoPb]
  rw [List.take_of_length_le (by simpa using hlen4), List.map_map]
  rfl

/-- Extracts counter and byte-length invariants from a successful `nextKeyInternal` step. -/
theorem nextKeyInternal_spqrHkdf_props (F : ShaCompress) {next next' mk : Bytes}
    {ctr ctr' idx : BitVec 32}
    (h : ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) next ctr =
      .ok (next', ctr', idx, mk)) :
    ctr' = ctr + 1#32 ∧ idx = ctr' ∧ next'.length = 32 ∧ mk.length = 32 := by
  unfold ChainEpochDirection.nextKeyInternal at h
  split_ifs at h
  injection h with h'
  rcases Prod.mk.inj h' with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
  rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
  have h64 : (spqrHkdfWith F (List.replicate 32 0#8) next
      (toBEBytes 4 (ctr + 1#32) ++ chainNextInfo) 64).length = 64 := by
    simp [spqrHkdfWith]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [List.length_take, h64]
    decide
  · rw [List.length_take, List.length_drop, h64]
    decide

private theorem clearSendNextPrefix_props :
    ∀ (m : ℕ) (xs : List ChainEpoch),
      (Chain.clearSendNextPrefix m xs).length = xs.length ∧
      ((∀ x ∈ xs, x.send.next.length ≤ 64) →
        ∀ x ∈ Chain.clearSendNextPrefix m xs, x.send.next.length ≤ 64)
  | 0, _ => ⟨rfl, id⟩
  | _ + 1, [] => ⟨rfl, fun _ _ hx => nomatch hx⟩
  | m + 1, _ :: ys => by
    obtain ⟨ihLen, ihNext⟩ := clearSendNextPrefix_props m ys
    refine ⟨?_, ?_⟩
    · simp [Chain.clearSendNextPrefix, ihLen]
    · intro hy x hx
      simp only [Chain.clearSendNextPrefix, List.mem_cons] at hx
      rcases hx with rfl | hx_tail
      · simp [ChainEpochDirection.clearNext]
      · exact ihNext (fun z hz => hy z (List.mem_cons_of_mem _ hz)) x hx_tail

theorem eval_spqrChainSendKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (chExpr : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epExpr : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (ρ : Env Γ) (ch : Chain)
    (hlen4 : ch.links.length ≤ 4)
    (hnext : ∀ lk ∈ ch.links, lk.send.next.length ≤ 64)
    (hch : chExpr.eval ρ = spqrChainToV (ℓ := ℓ) ch.intoPb) :
    (spqrChainSendKeyComp I chExpr epExpr).eval ρ =
      pure (match ch.sendKey (spqrHkdfWith C.F) (epExpr.eval ρ) with
        | .ok (ch', (idx, mkBytes)) =>
          some (spqrChainToV (ℓ := ℓ) ch'.intoPb, (idx, bytesToKey32 mkBytes))
        | .error _ => none) := by
  have hlks_eq := spqrChainToV_links_eq (ℓ := ℓ) ch hlen4
  have hlks_len : ((spqrChainToV (ℓ := ℓ) ch.intoPb).2.2.1).length = ch.links.length := by
    rw [hlks_eq, List.length_map]
  have hse_eq : (spqrChainToV (ℓ := ℓ) ch.intoPb).2.2.2.2.1 = ch.sendEpoch := rfl
  have hU64Lt : ∀ p, E2EPureOp.eval ℓ .u64Lt p = decide (p.1 < p.2) := fun _ => rfl
  have hU64Eq : ∀ p, E2EPureOp.eval ℓ .u64Eq p = (p.1 == p.2) := fun _ => rfl
  simp only [spqrChainSendKeyComp, Comp.eval, Expr.eval, eval_e2ePureOp, hU64Lt, hU64Eq,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v6, Env.get, hch, pure_bind]
  generalize epExpr.eval ρ = ep
  unfold Chain.sendKey
  change (if decide (ep < ch.sendEpoch) = true then _ else _) = _
  by_cases hlt : ep < ch.sendEpoch
  · simp [hlt]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [eval_spqrEpochIdxExpr (ch := ch) (hcur := rfl)
      (hlen := by simpa [Expr.eval, Env.get] using hlks_len)]
    simp only [Expr.eval, Env.get]
    cases hepIdx : ch.epochIdx ep with
    | error _ =>
      simp [Except.toOption, ChainResult.ofError, Bind.bind, Except.bind]
    | ok epochIndex0 =>
      dsimp only [Except.toOption, ChainResult.ofError, Bind.bind, Except.bind]
      let fLink : ChainEpoch → (spqrEpochLinkT (ℓ := ℓ)).denote := fun lk =>
        (some (spqrDirToV (ℓ := ℓ) lk.send.intoPb),
         some (spqrDirToV (ℓ := ℓ) lk.recv.intoPb))
      simp only [hse_eq]
      by_cases heq_ep : ch.sendEpoch == ep
      on_goal 1 =>
        have hne_ep : (ch.sendEpoch != ep) = false := by simp [bne, heq_ep]
        simp only [hne_ep, heq_ep, Bool.false_eq_true, ↓reduceIte, hlks_eq]
        let self1 := ch
        let ei := epochIndex0
        have hdir1 : self1.dir = ch.dir := rfl
        have hcur1 : self1.currentEpoch = ch.currentEpoch := rfl
        have hroot1 : self1.nextRoot = ch.nextRoot := rfl
        have hpar1 : self1.params = ch.params := rfl
        have hlen1 : self1.links.length ≤ 4 := hlen4
        have hnext1 : ∀ lk ∈ self1.links, lk.send.next.length ≤ 64 := hnext
      on_goal 2 =>
        have hne_ep : (ch.sendEpoch != ep) = true := by simp [bne, heq_ep]
        simp only [hne_ep, heq_ep, Bool.false_eq_true, ↓reduceIte,
          EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH]
        let dc := epochIndex0 - 1
        let ei := epochIndex0 - dc
        let links1 := ch.links.drop dc
        obtain ⟨hclrLen, hclrNext⟩ := clearSendNextPrefix_props ei links1
        let self1 : Chain :=
          { ch with
            sendEpoch := ep
            links := Chain.clearSendNextPrefix ei links1 }
        have hdir1 : self1.dir = ch.dir := rfl
        have hcur1 : self1.currentEpoch = ch.currentEpoch := rfl
        have hroot1 : self1.nextRoot = ch.nextRoot := rfl
        have hpar1 : self1.params = ch.params := rfl
        have hlen1 : self1.links.length ≤ 4 := by
          simp only [self1, hclrLen, links1, List.length_drop]
          omega
        have hnext1 : ∀ lk ∈ self1.links, lk.send.next.length ≤ 64 :=
          hclrNext (fun z hz => hnext z (List.mem_of_mem_drop hz))
        rw [eval_linksClearSendPrefixExpr (hlen := by
          rw [eval_listDropExpr (hlen := by simpa [Expr.eval, Env.get, hlks_len] using hlen4)]
          simp only [Expr.eval, Env.get, hlks_eq, List.length_drop, List.length_map]
          omega)]
        rw [eval_listDropExpr (hlen := by simpa [Expr.eval, Env.get, hlks_len] using hlen4)]
        simp only [Expr.eval, Env.get, hlks_eq, ← List.map_drop]
        rw [clearSendPrefixV_map_intoPb (ℓ := ℓ) ei links1]
      all_goals
        rw [eval_listGetExpr (hlen := by simpa [Expr.eval, Env.get, List.length_map] using hlen1)]
        simp only [Expr.eval, Env.get, List.getElem?_map]
        cases hlk : self1.links[ei]? with
        | none => rfl
        | some link =>
          have hnext_take : link.send.next.take 64 = link.send.next :=
            List.take_of_length_le (hnext1 link (List.mem_of_getElem? hlk))
          have hdir_eq : spqrDirToV (ℓ := ℓ) link.send.intoPb =
              (link.send.ctr, (link.send.next, splitSpqrPrev 2201 link.send.prev.data)) := by
            simp [ChainEpochDirection.intoPb, spqrDirToV, hnext_take]
          dsimp only [Option.map]
          rw [hdir_eq]
          rw [eval_spqrChainNextKeyC]
          simp only [Expr.eval, Env.get, spqrChainNextKeyEval_take32_lossless,
            spqrChainNextKeyRaw, ChainEpochDirection.nextKey]
          cases hnk : ChainEpochDirection.nextKeyInternal (spqrHkdfWith C.F) link.send.next
              link.send.ctr with
          | error _ =>
            simp only [ChainResult.ofPanic, Bind.bind, Except.bind]
            rfl
          | ok nkOut =>
            rcases nkOut with ⟨next', ctr', idx, mkBytes⟩
            obtain ⟨_, rfl, hnext'32, _⟩ := nextKeyInternal_spqrHkdf_props C.F hnk
            simp only [ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]
            dsimp only [PFunctor.FreeM.bind]
            apply congrArg PFunctor.FreeM.pure
            apply congrArg some
            refine Prod.ext ?_ rfl
            rw [eval_listSetExpr (hlen := by
              simp only [Expr.eval, Env.get, List.length_map]
              exact hlen1)]
            simp only [Expr.eval, Env.get]
            have hdir_upd :
                (some (idx, (next', splitSpqrPrev 2201 link.send.prev.data)),
                 some (spqrDirToV (ℓ := ℓ) link.recv.intoPb)) =
                fLink { link with
                  send := { link.send with
                    next := next'
                    ctr := idx } } := by
              simp [fLink, ChainEpochDirection.intoPb, spqrDirToV,
                List.take_of_length_le (Nat.le_trans (le_of_eq hnext'32) (by decide : 32 ≤ 64))]
            rw [hdir_upd, ← List.map_set]
            let linksOut := self1.links.set ei
              { link with
                send := { link.send with
                  next := next'
                  ctr := idx } }
            have hlks_out := spqrChainToV_links_eq (ℓ := ℓ) { self1 with links := linksOut }
              (by simpa [linksOut] using hlen1)
            refine Prod.ext (congrArg Direction.toI32 hdir1.symm)
              (Prod.ext hcur1.symm
                (Prod.ext hlks_out.symm
                  (Prod.ext (congrArg (·.take 64) hroot1.symm)
                    (Prod.ext rfl (congrArg (fun p => some (spqrParamsToV p)) hpar1.symm)))))

/-! ## Cost bounds -/

theorem cost_listGetExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (idx : Expr O Γ .nat) (l : Expr O Γ (.list t)) :
    (listGetExpr K idx l).cost ≤ idx.cost + l.cost + 20 * K + bits K + 15 := by
  have hb1 : bits 1 = 1 := by decide
  have hm : max 2 2 = 2 := rfl
  simp only [listGetExpr, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, hb1,
    Nat.reduceAdd, hm]
  omega

theorem cost_listSetExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (idx : Expr O Γ .nat) (val : Expr O Γ t)
    (l : Expr O Γ (.list t)) :
    (listSetExpr K idx val l).cost ≤ idx.cost + val.cost + l.cost + 22 * K + bits K + 20 := by
  have hb1 : bits 1 = 1 := by decide
  have hm : max 3 1 = 3 := rfl
  simp only [listSetExpr, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, hb1,
    Nat.reduceAdd, hm]
  omega

theorem cost_spqrEpochIdxExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (curEp : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (linksLen : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (epoch : Expr (e2eOps ℓ P C K decT encT) Γ U64) :
    (spqrEpochIdxExpr curEp linksLen epoch).cost ≤
      curEp.cost + linksLen.cost + epoch.cost + 100 := by
  have hb1 : bits 1 = 1 := by decide
  simp only [spqrEpochIdxExpr, Expr.cost, cost_e2ePureOp, E2EPureOp.cost, Expr.v0, Expr.v1, hb1]
  omega

theorem cost_spqrResolveChainComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (vn? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt spqrVnT))
    (ch? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt spqrChainT)) :
    (spqrResolveChainComp I vn? ch?).cost ≤ vn?.cost + ch?.cost + 25 := by
  simp only [spqrResolveChainComp, Comp.cost, cost_spqrChainFromVnC, Expr.cost, Expr.v0]
  omega

theorem cost_spqrAddEpochOptComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ch : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epSec? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.prod U64 BV256))) :
    (spqrAddEpochOptComp I ch epSec?).cost ≤ ch.cost + epSec?.cost + 40 := by
  simp only [spqrAddEpochOptComp, Comp.cost, cost_spqrChainAddEpochC, Expr.cost, Expr.v0, Expr.v1]
  omega

theorem cost_spqrChainSendKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ch : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epoch : Expr (e2eOps ℓ P C K decT encT) Γ U64) :
    (spqrChainSendKeyComp I ch epoch).cost ≤ ch.cost + epoch.cost + 1200 := by
  have hb1 : bits 1 = 1 := by decide
  have hb4 : bits 4 = 3 := by decide
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hmax : ∀ a b : ℕ, max a b = if a ≤ b then b else a := fun _ _ => rfl
  simp only [spqrChainSendKeyComp, linksClearSendPrefixExpr, clearLinkSendNextExpr,
    listDropExpr, listGetExpr, listSetExpr, spqrEpochIdxExpr, Comp.cost, cost_spqrChainNextKeyC,
    Expr.cost, cost_e2ePureOp, E2EPureOp.cost, hp32, List.length_nil, Expr.v0, Expr.v1, Expr.v2,
    Expr.v3, Expr.v4, Expr.v6, hb1, hb4, hmax, Nat.reduceLeDiff, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceMul]
  omega

end Computational.Proofs.E2E.Dsl.SpqrSimChain
