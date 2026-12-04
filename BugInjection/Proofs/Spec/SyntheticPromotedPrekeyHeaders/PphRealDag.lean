/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagData
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyber
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Real-Primitive `PphSafeMemo`, `PphTermAt`, and 157-Node DAG Walk (`PphRealDag.lean`)

Establishes real-primitive `PphSafeMemo`, `PphTermAt`, `not_memoCollisionOn_of_pphSafeMemo`,
Row-1 Kyber-1024 and SPQR V1 (`RealSpqrMatch`) evaluation bridges, and walks the 157-node DAG
(`pphOp`, `pphBytes`) for `oClean`, `stA0Clean..stA2Clean`, `storedSecrets (tr3Clean 64 0)`, and
`bobTrials` on `c2`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

@[expose] public section

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (canonicalVariation x25519PublicKeySymbol x25519AgreementSymbol aesCbcEncryptSymbol)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields kyberEncapsSymbol kyberDecapsSymbol)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain TRSignalMsg trHonestWireMsg messageVersion spqrA2B spqrB2A lit litByte
   hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 trMsgKeys kdfCk computeMac)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberPk compKyberPk_length compKyberSk compKyberE0 compKyberE1
   compKyberCt0 compKyberCt1 compKyberCt1_length compKyberSs1 compKyberSs1_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber
  (kyberEncapsHybrid kyberDecapsHybrid kyberEncapsHybrid_eq kyberDecapsHybrid_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits
  (mlkemSeed0 mlkemSeed1 mlkemDk0 mlkemDk1 mlkemDk1_length mlkemDk2)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem
  (mlkem768Hybrid mlkem768Hybrid_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast aesCbcEncryptFast x25519PubBytesFast x25519PubBytesFast_length
   x25519DhBytesFast interp_x25519Pub_real interp_x25519Dh_real sha256CompressFast_eq_spqr
   gamma'_randTerm_nz gamma'_randTerm_zero gamma_randTerm_nz
   gamma'_literalToBytes gamma'_litOf gamma'_concat gamma_concat
   gamma'_dhPk_real gamma_dhPk_real gamma'_dh_pack_real
   gamma'_kdfExtract_real gamma_hmac_real gamma'_symEnc_real gamma'_trunc8 gamma'_trWireMsg)
open Symbolic.BugInjection.Proofs.RealPrims.Mlkem768Eval (mlkem768ValidPkFast_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics realSpqrInit_eq_spqrInitB realSpqrChainKey_eq_spqrChainKeyB
   realSpqrSendState_eq_spqrSendStateB realSpqrSendKey_eq_spqrSendKeyB realSpqrSendMsg_eq_spqrSendMsgB
   spqrInitFast spqrInitFast_eq_real spqrChainKeyFast spqrChainKeyFast_eq_real)
open Symbolic.Swarm.SHARED.HookAuth (hmacFnOfSha spqrDepsWithMac_hmacFnOfSha spqrV1WithMac)
open Symbolic.Swarm.SHARED.SpqrBytes
  (spqrSendB spqrSendStateB spqrSendKeyB spqrSendMsgB)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open CryptoGames.MLKEM (mlkem768Incremental)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. Row-1 Real Kyber-1024 and SPQR V1 Evaluation Bridges -/

theorem interp_kyberEncaps_row1 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    interp kyberEncapsSymbol [compKyberPk, compKyberE1] =
      some (compKyberCt1 ++ compKyberSs1) := by
  have he1_len : compKyberE1.length = 32 := by decide
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE1, he1_len⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp kyberEncapsSymbol [compKyberPk, compKyberE1] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  rw [← kyberEncapsHybrid_eq] at henc
  have hhyb : kyberEncapsHybrid pkV eV =
      (⟨compKyberCt1, compKyberCt1_length⟩, ⟨compKyberSs1, compKyberSs1_length⟩) := by
    unfold kyberEncapsHybrid
    have h1 : (pkV.toList == compKyberPk) = true := beq_self_eq_true _
    have h2 : (eV.toList == compKyberE0) = false := by
      change (compKyberE1 == compKyberE0) = false; decide +kernel
    have h3 : (eV.toList == compKyberE1) = true := beq_self_eq_true _
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  rw [hhyb] at henc
  exact henc

theorem interp_kyberDecaps_row1 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    interp kyberDecapsSymbol [compKyberSk, compKyberCt1] =
      some compKyberSs1 := by
  have hsk_len : compKyberSk.length = 3168 := by decide
  let skV : List.Vector (BitVec 8) 3168 := ⟨compKyberSk, hsk_len⟩
  let ctV : List.Vector (BitVec 8) 1568 := ⟨compKyberCt1, compKyberCt1_length⟩
  have hdec := hReal.2.2.2.2.2.2 skV ctV
  change interp kyberDecapsSymbol [compKyberSk, compKyberCt1] =
    some (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList at hdec
  rw [← kyberDecapsHybrid_eq] at hdec
  have hhyb : kyberDecapsHybrid skV ctV =
      ⟨compKyberSs1, compKyberSs1_length⟩ := by
    unfold kyberDecapsHybrid
    have h1 : (skV.toList == compKyberSk) = true := beq_self_eq_true _
    have h2 : (ctV.toList == compKyberCt0) = false := by
      change (compKyberCt1 == compKyberCt0) = false; decide +kernel
    have h3 : (ctV.toList == compKyberCt1) = true := beq_self_eq_true _
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hhyb] at hdec
  exact hdec

private theorem mlkem768FastRow1_validPk_eq :
    mlkem768FastRow1.validPk = mlkem768Incremental.validPk := by
  funext hdr ek
  unfold mlkem768FastRow1
  dsimp only
  by_cases h1 : (hdr == (mlkemDk1.drop 2304).take 64 && ek == (mlkemDk1.drop 1152).take 1152) = true
  · simp only [h1, ↓reduceIte]
    have hhyb : mlkem768Hybrid.validPk hdr ek = true := by
      unfold mlkem768Hybrid
      dsimp only
      have hor :
          ((hdr == (mlkemDk0.drop 2304).take 64 && ek == (mlkemDk0.drop 1152).take 1152) ||
           (hdr == (mlkemDk1.drop 2304).take 64 && ek == (mlkemDk1.drop 1152).take 1152) ||
           (hdr == (mlkemDk2.drop 2304).take 64 && ek == (mlkemDk2.drop 1152).take 1152)) = true := by
        simp [h1]
      simp only [hor, ↓reduceIte]
    rw [← mlkem768Hybrid_eq]
    exact hhyb.symm
  · simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact mlkem768ValidPkFast_eq hdr ek

private theorem mlkem768FastRow1_fromSeed_seed1 (seed : List.Vector (BitVec 8) 64)
    (hs : seed.toList = mlkemSeed1) :
    mlkem768FastRow1.fromSeed seed = mlkem768Incremental.fromSeed seed := by
  have hkp : mlkem768FastRow1.keyPair seed = mlkem768Incremental.keyPair seed := by
    rw [← mlkem768Hybrid_eq]
    unfold mlkem768FastRow1 mlkem768Hybrid
    dsimp only
    have hs1 : (seed.toList == mlkemSeed1) = true := beq_iff_eq.mpr hs
    have hs0 : (seed.toList == mlkemSeed0) = false := by
      rw [hs]; decide +kernel
    simp only [hs0, hs1, Bool.false_eq_true, ↓reduceIte]
    rfl
  apply Prod.ext
  · apply List.Vector.eq
    rw [CryptoVerification.LibsignalSpqrV1.MlKem.fromSeed_hdr,
        CryptoVerification.LibsignalSpqrV1.MlKem.fromSeed_hdr, hkp]
  · apply Prod.ext
    · apply List.Vector.eq
      rw [CryptoVerification.LibsignalSpqrV1.MlKem.fromSeed_ek,
          CryptoVerification.LibsignalSpqrV1.MlKem.fromSeed_ek, hkp]
    · rw [CryptoVerification.LibsignalSpqrV1.MlKem.fromSeed_dk,
          CryptoVerification.LibsignalSpqrV1.MlKem.fromSeed_dk, hkp]

def isKeysUnsampledSt (st : HwBytes) : Bool :=
  match CryptoVerification.LibsignalSpqrV1.decodeState
      (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768FastRow1) st with
  | .ok statePb =>
    match statePb.inner with
    | some pb =>
      match CryptoVerification.LibsignalSpqrV1.States.from_pb
          CryptoVerification.LibsignalSpqrV1.spqrPolyApi
          (CryptoVerification.LibsignalSpqrV1.spqrAuthApi sha256CompressFast) pb with
      | .ok (.keysUnsampled _) => true
      | _ => false
    | none => false
  | .error _ => false

theorem st0_isKeysUnsampled :
    isKeysUnsampledSt (spqrInitFast (dagBytes 86) [0x00#8]) = true := by rfl_kernel

private theorem spqrSendRow1Fast_eq_real_seed1 {st : HwBytes}
    (huns : isKeysUnsampledSt st = true) :
    spqrSendRow1Fast st mlkemSeed1 =
      spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st mlkemSeed1 := by
  have hF : spqrSendB sha256CompressFast mlkem768Incremental (hmacFnOfSha sha256CompressFast) st mlkemSeed1 =
      spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st mlkemSeed1 :=
    congrArg (fun F => spqrSendB F mlkem768Incremental (hmacFnOfSha F) st mlkemSeed1)
      sha256CompressFast_eq_spqr
  refine Eq.trans ?_ hF
  unfold spqrSendRow1Fast spqrSendB spqrV1WithMac
  rw [spqrDepsWithMac_hmacFnOfSha, spqrDepsWithMac_hmacFnOfSha]
  suffices hsend :
      (CryptoVerification.LibsignalSpqrV1.send
        (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768FastRow1)
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith sha256CompressFast) st mlkemSeed1).1 =
      (CryptoVerification.LibsignalSpqrV1.send
        (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768Incremental)
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith sha256CompressFast) st mlkemSeed1).1 by
    unfold CryptoVerification.LibsignalSpqrV1.toSpqrModel; dsimp only; rw [hsend]
  unfold CryptoVerification.LibsignalSpqrV1.send
  have hdec :
      CryptoVerification.LibsignalSpqrV1.decodeState
        (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768FastRow1) st =
      CryptoVerification.LibsignalSpqrV1.decodeState
        (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768Incremental) st := by
    unfold CryptoVerification.LibsignalSpqrV1.decodeState CryptoVerification.LibsignalSpqrV1.spqrDeps
    dsimp only
    cases st.isEmpty
    · rcases CryptoVerification.LibsignalSpqrV1.Proto.decodeState st with _ | _ <;> rfl
    · rfl
  rcases hd : CryptoVerification.LibsignalSpqrV1.decodeState
      (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768FastRow1) st with _ | statePb
  · rw [← hdec, hd]
  · rw [← hdec, hd]
    dsimp only
    rcases hinner : statePb.inner with _ | pb
    · rfl
    · dsimp only [CryptoVerification.LibsignalSpqrV1.spqrDeps]
      have huns_pb :
          (match CryptoVerification.LibsignalSpqrV1.States.from_pb
              CryptoVerification.LibsignalSpqrV1.spqrPolyApi
              (CryptoVerification.LibsignalSpqrV1.spqrAuthApi sha256CompressFast) pb with
           | .ok (.keysUnsampled _) => true
           | _ => false) = true := by
        unfold isKeysUnsampledSt at huns
        rw [hd] at huns; dsimp only at huns
        rw [hinner] at huns; exact huns
      change CryptoVerification.LibsignalSpqrV1.V1State at pb
      rcases hst : CryptoVerification.LibsignalSpqrV1.States.from_pb
          CryptoVerification.LibsignalSpqrV1.spqrPolyApi
          (CryptoVerification.LibsignalSpqrV1.spqrAuthApi sha256CompressFast) pb with err | st0
      · cases err <;> rfl
      · dsimp only [CryptoVerification.LibsignalSpqrV1.liftStatesResult]
        suffices hst_send :
            st0.send mlkem768FastRow1 mlkemSeed1 = st0.send mlkem768Incremental mlkemSeed1 by
          rw [hst_send]
          rcases st0.send mlkem768Incremental mlkemSeed1 with (_ | _) | ⟨_, _⟩ <;> rfl
        cases st0 with
        | keysUnsampled s =>
          unfold CryptoVerification.LibsignalSpqrV1.States.send
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header
            CryptoVerification.LibsignalSpqrV1.generate
            CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE
          dsimp only
          rcases hvec : CryptoVerification.LibsignalSpqrV1.bytesToVector? 64 (mlkemSeed1.take 64) with _ | seed
          · rfl
          · have hveq : seed.toList = mlkemSeed1 := by
              unfold CryptoVerification.LibsignalSpqrV1.bytesToVector? at hvec
              split_ifs at hvec with hlen
              injection hvec with hs
              rw [← hs]
              change mlkemSeed1.take 64 = mlkemSeed1
              decide +kernel
            dsimp only
            rw [mlkem768FastRow1_fromSeed_seed1 seed hveq]
        | _ => rw [hst] at huns_pb; cases huns_pb

private theorem spqrSendRow1Fast_eq_real_nil (st : HwBytes) :
    spqrSendRow1Fast st [] =
      spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st [] := by
  have hF : spqrSendB sha256CompressFast mlkem768Incremental (hmacFnOfSha sha256CompressFast) st [] =
      spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st [] :=
    congrArg (fun F => spqrSendB F mlkem768Incremental (hmacFnOfSha F) st [])
      sha256CompressFast_eq_spqr
  refine Eq.trans ?_ hF
  unfold spqrSendRow1Fast spqrSendB spqrV1WithMac
  rw [spqrDepsWithMac_hmacFnOfSha, spqrDepsWithMac_hmacFnOfSha]
  suffices hsend :
      (CryptoVerification.LibsignalSpqrV1.send
        (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768FastRow1)
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith sha256CompressFast) st []).1 =
      (CryptoVerification.LibsignalSpqrV1.send
        (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768Incremental)
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith sha256CompressFast) st []).1 by
    unfold CryptoVerification.LibsignalSpqrV1.toSpqrModel; dsimp only; rw [hsend]
  unfold CryptoVerification.LibsignalSpqrV1.send
  have hdec :
      CryptoVerification.LibsignalSpqrV1.decodeState
        (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768FastRow1) st =
      CryptoVerification.LibsignalSpqrV1.decodeState
        (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768Incremental) st := by
    unfold CryptoVerification.LibsignalSpqrV1.decodeState CryptoVerification.LibsignalSpqrV1.spqrDeps
    dsimp only
    cases st.isEmpty
    · rcases CryptoVerification.LibsignalSpqrV1.Proto.decodeState st with _ | _ <;> rfl
    · rfl
  rcases hd : CryptoVerification.LibsignalSpqrV1.decodeState
      (CryptoVerification.LibsignalSpqrV1.spqrDeps sha256CompressFast mlkem768FastRow1) st with _ | statePb
  · rw [← hdec, hd]
  · rw [← hdec, hd]
    dsimp only
    rcases hinner : statePb.inner with _ | pb
    · rfl
    · dsimp only [CryptoVerification.LibsignalSpqrV1.spqrDeps]
      rcases hst : CryptoVerification.LibsignalSpqrV1.States.from_pb
          CryptoVerification.LibsignalSpqrV1.spqrPolyApi
          (CryptoVerification.LibsignalSpqrV1.spqrAuthApi sha256CompressFast) pb with err | st0
      · cases err <;> rfl
      · dsimp only [CryptoVerification.LibsignalSpqrV1.liftStatesResult]
        suffices hst_send : st0.send mlkem768FastRow1 [] = st0.send mlkem768Incremental [] by
          rw [hst_send]
          rcases st0.send mlkem768Incremental [] with (_ | _) | ⟨_, _⟩ <;> rfl
        cases st0 with
        | keysUnsampled s =>
          unfold CryptoVerification.LibsignalSpqrV1.States.send
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header
            CryptoVerification.LibsignalSpqrV1.generate
            CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE
            CryptoVerification.LibsignalSpqrV1.bytesToVector?
          simp
        | headerReceived s =>
          unfold CryptoVerification.LibsignalSpqrV1.States.send
            CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1
            CryptoVerification.LibsignalSpqrV1.encaps1
            CryptoVerification.LibsignalSpqrV1.SHARED_SECRET_SIZE
            CryptoVerification.LibsignalSpqrV1.bytesToVector?
          simp
        | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _
        | noHeaderReceived _ | ct1Sampled _ | ekReceivedCt1Sampled _ | ct1Acknowledged _
        | ct2Sampled _ => rfl

/-! ## 1b. Clean Symbolic Setup, Alice Prefix States, and Traces -/

def gClean (g : Ghost) : Ghost where
  σ t n :=
    if t < 22 then g.σ t n
    else if t = 22 ∧ n = 32 then dagBytes 67
    else if t = 23 ∧ n = 32 then dagBytes 69
    else if t = 24 ∧ n = 32 then dagBytes 72
    else if t = 31 ∧ n = 32 then ev1.input
    else if t = 32 then ev1.coins.take n
    else if t = 38 ∧ n = 32 then ev2.input
    else if t = 39 then ev2.coins.take n
    else if t = 45 ∧ n = 32 then dagBytes 127
    else List.replicate n 0
  addr _ := cleanAddrBs

theorem gClean_σ_lt22 (g : Ghost) {t n : Nat} (ht : t < 22) :
    (gClean g).σ t n = g.σ t n := by
  unfold gClean; simp [ht]

theorem agree_dhPk (pkSk sk : DY.Bytes) :
    DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk pkSk) sk =
      DY.DiffieHellman.dh (DY.DiffieHellman.dhPk pkSk) sk := by
  unfold DY.Libsignal.PQXDH.agree DY.X25519.normalizeX25519Key
  dsimp only [DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk]
  rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]

section SetupR0

open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs registerIdentityTr genSignedPrekeyTr genPQPrekeyTr)

theorem setupRandomsAt_r0_eq :
    setupRandomsAt r0 = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] :=
  Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable.compRecordsI0_randomsAt setup

noncomputable abbrev setupTr1 : ExecTrace := registerIdentityTr DY.Trace.nil "alice"
noncomputable abbrev setupTr2 : ExecTrace := registerIdentityTr setupTr1 "bob"
noncomputable abbrev setupTr3 : ExecTrace := genSignedPrekeyTr setupTr2 "bob" (randTerm 5 32)
noncomputable abbrev setupTr0 : ExecTrace := genPQPrekeyTr setupTr3 "bob" (randTerm 5 32)

theorem at?_append_of_some_pph {E E' : Type} [DY.ExecTraceTypes.Has E] [DY.ExecTraceTypes.Has E']
    {tr : ExecTrace} {e : E'} {i : Nat} {res : E} (h : tr.at? i = some res) :
    (tr.append e).at? i = some res := by
  have hle := DY.Trace.at?_le (EntryT := E) tr (tr.append e) i (DY.Trace.append_le tr e)
  rw [h] at hle; exact hle

theorem setupTrace_r0_eq : setupTrace r0 = setupTr0 := by
  have hunregA : (!DY.Libsignal.PQXDH.isRegisteredB DY.Trace.nil "alice") = true := by
    unfold DY.Libsignal.PQXDH.isRegisteredB
    rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?]
    simp [DY.Trace.length_eq_1]
  have hunregB : (!DY.Libsignal.PQXDH.isRegisteredB setupTr1 "bob") = true := by
    have h0 : setupTr1.length = 5 := by
      simp [setupTr1, registerIdentityTr, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2]
    have hat0 : (setupTr1.at? 0 : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none := by
      simp [setupTr1, registerIdentityTr, DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2,
        DY.Trace.at_eq_2]; rfl
    have hat1 : (setupTr1.at? 1 : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) =
        some (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP
          (.IdentityRegistered "alice" (DY.DiffieHellman.dhPk (randTerm 0 32))
            (DY.Signature.vk (randTerm 0 32)) true)) := by
      simp [setupTr1, registerIdentityTr, Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd,
        randTerm, DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2,
        DY.Trace.at_eq_2]; rfl
    have hat2 : (setupTr1.at? 2 : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none := by
      simp [setupTr1, registerIdentityTr, DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2,
        DY.Trace.at_eq_2]; rfl
    have hat3 : (setupTr1.at? 3 : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none := by
      simp [setupTr1, registerIdentityTr, DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2,
        DY.Trace.at_eq_2]; rfl
    have hat4 : (setupTr1.at? 4 : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none := by
      simp [setupTr1, registerIdentityTr, DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2,
        DY.Trace.at_eq_2]; rfl
    unfold DY.Libsignal.PQXDH.isRegisteredB
    rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, h0]
    simp [List.range_succ, hat0, hat1, hat2, hat3, hat4]
  have hidB2 : setupTr2.at? 9 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP "bob" { kind := .identity, sk := randTerm 5 32 }) := by
    have hlen1 : setupTr1.length = 5 := by
      simp [setupTr1, registerIdentityTr, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2]
    unfold setupTr2 registerIdentityTr; dsimp only; rw [hlen1]
    exact at?_append_eq_of_eq _ _ (by simp [hlen1])
  have hidB3 : setupTr3.at? 9 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP "bob" { kind := .identity, sk := randTerm 5 32 }) := by
    unfold setupTr3 genSignedPrekeyTr
    exact at?_append_of_some_pph (at?_append_of_some_pph (at?_append_of_some_pph
      (at?_append_of_some_pph (at?_append_of_some_pph (at?_append_of_some_pph hidB2)))))
  have hruns : Runs (setupAct r0.alice r0.bob r0.withOpk) DY.Trace.nil () setupTr0 := by
    unfold setupAct
    dsimp only [r0, Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable.compRecordsI0, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.registerIdentity hunregA) ?_
    have hrB := Runs.registerIdentity (p := "bob") hunregB
    have hlen1 : setupTr1.length + 4 = 9 := by
      simp [setupTr1, registerIdentityTr, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2]
    rw [hlen1] at hrB
    refine Runs.bind hrB ?_
    refine Runs.bind (Runs.genSignedPrekey hidB2) ?_
    refine Runs.bind (Runs.genPQPrekey hidB3) ?_
    exact Runs.pure () _
  exact hruns.2

theorem setupTrace_r0_len : (setupTrace r0).length = 22 := by
  rw [setupTrace_r0_eq]
  simp [setupTr0, setupTr3, setupTr2, setupTr1,
    genPQPrekeyTr, genSignedPrekeyTr, registerIdentityTr,
    DY.Trace.append_eq_1, DY.Trace.length_eq_1,
    DY.Trace.length_eq_2]

theorem setupSent_r0_eq :
    setupSent r0 =
      [DY.DiffieHellman.dhPk (randTerm 0 32),
       DY.Signature.vk (randTerm 0 32),
       DY.DiffieHellman.dhPk (randTerm 5 32),
       DY.Signature.vk (randTerm 5 32),
       DY.DiffieHellman.dhPk (randTerm 10 32),
       DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
         (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))),
       DY.PQKem.kemPk (randTerm 16 64),
       DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
         (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))] := by
  have hstep : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E),
      (newIndices DY.Trace.nil (tr.append e)).filterMap (fun i => (tr.append e).getMessageSentAt i) =
        (newIndices DY.Trace.nil tr).filterMap (fun i => tr.getMessageSentAt i) ++
          match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
              Option DY.Network.ExecEntryT) with
          | none => []
          | some entry => [entry.msg] := by
    intro E _ tr e
    have hcongr : ∀ (l : List Nat) (f g : Nat → Option DY.Bytes),
        (∀ i ∈ l, f i = g i) → l.filterMap f = l.filterMap g := by
      intro l f g hfg
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filterMap_cons, hfg x (.head _), ih (fun i hi => hfg i (.tail _ hi))]
    have hni : newIndices DY.Trace.nil (tr.append e) = newIndices DY.Trace.nil tr ++ [tr.length] := by
      unfold newIndices
      simp only [DY.Trace.length_eq_1, Nat.sub_zero,
        DY.Trace.append_eq_1, DY.Trace.length_eq_2,
        List.range'_concat, Nat.zero_add, Nat.one_mul]
    rw [hni, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    congr 1
    · refine hcongr _ _ _ fun i hi => ?_
      unfold newIndices at hi
      simp only [DY.Trace.length_eq_1, Nat.sub_zero, List.mem_range'_1, Nat.zero_add] at hi
      have hi2 : i < (tr.append e).length := by
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
      simp only [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?, hi.2, hi2,
        ↓reduceDIte, DY.Trace.at_le tr (tr.append e) i hi.2 (DY.Trace.append_le tr e)]
    · simp only [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?,
        DY.Trace.append_eq_1, DY.Trace.length_eq_2,
        Nat.lt_succ_self, ↓reduceDIte, DY.Trace.at_eq_2]
      cases (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option DY.Network.ExecEntryT) <;> rfl
  have hnil : (newIndices DY.Trace.nil (DY.Trace.nil : ExecTrace)).filterMap
      (fun i => (DY.Trace.nil : ExecTrace).getMessageSentAt i) = [] := by
    simp [newIndices, DY.Trace.length_eq_1]
  have hnet := fun (tr : ExecTrace) (m : DY.Bytes) => hstep tr (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE m)
  have hrnd : ∀ (tr : ExecTrace) (n : Nat),
      (newIndices DY.Trace.nil (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.RndE n))).filterMap
        (fun i => (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.RndE n)).getMessageSentAt i) =
      (newIndices DY.Trace.nil tr).filterMap (fun i => tr.getMessageSentAt i) := by
    intro tr n; rw [hstep]; exact List.append_nil _
  have hev : ∀ (tr : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent),
      (newIndices DY.Trace.nil (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP ev))).filterMap
        (fun i => (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP ev)).getMessageSentAt i) =
      (newIndices DY.Trace.nil tr).filterMap (fun i => tr.getMessageSentAt i) := by
    intro tr ev; rw [hstep]; exact List.append_nil _
  have hst : ∀ (tr : ExecTrace) (me : DY.Participant) (s : DY.Libsignal.PQXDH.PQXDHState),
      (newIndices DY.Trace.nil (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP me s))).filterMap
        (fun i => (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP me s)).getMessageSentAt i) =
      (newIndices DY.Trace.nil tr).filterMap (fun i => tr.getMessageSentAt i) := by
    intro tr me s; rw [hstep]; exact List.append_nil _
  have hl1 : setupTr1.length = 5 := by
    simp [setupTr1, registerIdentityTr, DY.Trace.append_eq_1,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2]
  have hl2 : setupTr2.length = 10 := by
    unfold setupTr2 registerIdentityTr
    simp [hl1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hl3 : setupTr3.length = 16 := by
    unfold setupTr3 genSignedPrekeyTr
    simp [hl2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [setupSent, setupTrace_r0_eq]
  unfold setupTr0 genPQPrekeyTr; dsimp only; rw [hl3]
  unfold setupTr3 genSignedPrekeyTr; dsimp only; rw [hl2]
  unfold setupTr2 registerIdentityTr; dsimp only; rw [hl1]
  unfold setupTr1 registerIdentityTr; dsimp only
  simp only [DY.Trace.length_eq_1, hnet, hrnd, hev, hst, hnil,
    List.nil_append]
  rfl

theorem setupPublic_r0_5 :
    setupPublic r0 5 =
      DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
        (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) := by
  rw [setupPublic, setupSent_r0_eq]; rfl

theorem setupPublic_r0_6 :
    setupPublic r0 6 = DY.PQKem.kemPk (randTerm 16 64) := by
  rw [setupPublic, setupSent_r0_eq]; rfl

theorem setupPublic_r0_7 :
    setupPublic r0 7 =
      DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
        (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) := by
  rw [setupPublic, setupSent_r0_eq]; rfl

theorem setupRandoms_r0_eq :
    setupRandoms r0 =
      [randTerm 0 32, randTerm 5 32, randTerm 10 32, randTerm 11 64, randTerm 16 64, randTerm 17 64] := by
  have hstep : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E),
      (newRandoms DY.Trace.nil (tr.append e)).map (·.1) =
        (newRandoms DY.Trace.nil tr).map (·.1) ++
          match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
              Option DY.Random.ExecEntryT) with
          | none => []
          | some entry => [randTerm tr.length entry.length] := by
    intro E _ tr e
    have hcongr : ∀ (l : List Nat) (f g : Nat → Option (DY.Bytes × Nat)),
        (∀ i ∈ l, f i = g i) → l.filterMap f = l.filterMap g := by
      intro l f g hfg
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filterMap_cons, hfg x (.head _), ih (fun i hi => hfg i (.tail _ hi))]
    have hni : newIndices DY.Trace.nil (tr.append e) = newIndices DY.Trace.nil tr ++ [tr.length] := by
      unfold newIndices
      simp only [DY.Trace.length_eq_1, Nat.sub_zero,
        DY.Trace.append_eq_1, DY.Trace.length_eq_2,
        List.range'_concat, Nat.zero_add, Nat.one_mul]
    unfold newRandoms
    rw [hni, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.map_append]
    congr 1
    · congr 1
      refine hcongr _ _ _ fun i hi => ?_
      unfold newIndices at hi
      simp only [DY.Trace.length_eq_1, Nat.sub_zero, List.mem_range'_1, Nat.zero_add] at hi
      have hi2 : i < (tr.append e : ExecTrace).length := by
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
      simp only [DY.Trace.at?, hi.2, hi2, ↓reduceDIte,
        DY.Trace.at_le tr (tr.append e) i hi.2 (DY.Trace.append_le tr e)]
    · simp only [DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_2, Nat.lt_succ_self, ↓reduceDIte,
        DY.Trace.at_eq_2]
      cases (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option DY.Random.ExecEntryT) <;> rfl
  have hnil : (newRandoms DY.Trace.nil (DY.Trace.nil : ExecTrace)).map (·.1) = [] := by
    simp [newRandoms, newIndices, DY.Trace.length_eq_1]
  have hrnd := fun (tr : ExecTrace) (n : Nat) => hstep tr (Symbolic.Proofs.Tests.Shared.Composed.Runs.RndE n)
  have hnet : ∀ (tr : ExecTrace) (m : DY.Bytes),
      (newRandoms DY.Trace.nil (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE m))).map (·.1) =
        (newRandoms DY.Trace.nil tr).map (·.1) := by
    intro tr m; rw [hstep]; exact List.append_nil _
  have hevp : ∀ (tr : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent),
      (newRandoms DY.Trace.nil (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP ev))).map (·.1) =
        (newRandoms DY.Trace.nil tr).map (·.1) := by
    intro tr ev; rw [hstep]; exact List.append_nil _
  have hstp : ∀ (tr : ExecTrace) (me : DY.Participant) (s : DY.Libsignal.PQXDH.PQXDHState),
      (newRandoms DY.Trace.nil (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP me s))).map (·.1) =
        (newRandoms DY.Trace.nil tr).map (·.1) := by
    intro tr me s; rw [hstep]; exact List.append_nil _
  have hl1 : setupTr1.length = 5 := by
    simp [setupTr1, registerIdentityTr, DY.Trace.append_eq_1,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2]
  have hl2 : setupTr2.length = 10 := by
    unfold setupTr2 registerIdentityTr
    simp [hl1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hl3 : setupTr3.length = 16 := by
    unfold setupTr3 genSignedPrekeyTr
    simp [hl2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [setupRandoms, setupTrace_r0_eq]
  unfold setupTr0 genPQPrekeyTr; dsimp only; rw [hl3]
  unfold setupTr3 genSignedPrekeyTr; dsimp only; rw [hl2]
  unfold setupTr2 registerIdentityTr; dsimp only; rw [hl1]
  unfold setupTr1 registerIdentityTr; dsimp only
  simp only [hrnd, hnet, hevp, hstp]
  rw [hnil]
  simp only [DY.Trace.length_eq_1, DY.Trace.append_eq_1,
    DY.Trace.length_eq_2]
  rfl

abbrev ikASkClean : DY.Bytes := randTerm 0 32
abbrev ikAPkClean : DY.Bytes := DY.DiffieHellman.dhPk ikASkClean
abbrev ikBSkClean : DY.Bytes := randTerm 5 32
abbrev ikBPkClean : DY.Bytes := DY.DiffieHellman.dhPk ikBSkClean
abbrev spkBSkClean : DY.Bytes := randTerm 10 32
abbrev spkBPkClean : DY.Bytes := DY.DiffieHellman.dhPk spkBSkClean
abbrev pqskBClean : DY.Bytes := randTerm 16 64
abbrev pqpkBClean : DY.Bytes := DY.PQKem.kemPk pqskBClean

noncomputable def oClean : DY.Libsignal.PQXDH.AliceHandshakeOut :=
  Symbolic.Swarm.COMPOSED.CompTrace.aliceOut (setupTrace r0) ikASkClean ikBPkClean spkBPkClean pqpkBClean none

noncomputable def stA0Clean : TRState :=
  localAliceStartState (setupTrace r0) "bob" oClean

abbrev coins1Clean (cl1 : Nat) : DY.Bytes := randTerm 32 cl1
noncomputable def spqrA1Clean (cl1 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend stA0Clean.spqr (coins1Clean cl1)).1
noncomputable def salt1Clean (cl1 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend stA0Clean.spqr (coins1Clean cl1)).2.1
noncomputable def pqm1Clean (cl1 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend stA0Clean.spqr (coins1Clean cl1)).2.2
noncomputable def stA1Clean (cl1 : Nat) : TRState :=
  localEncState stA0Clean (coins1Clean cl1)
noncomputable def m1Clean (cl1 : Nat) : DY.Bytes :=
  localEncMsg stA0Clean (coins1Clean cl1) (salt1Clean cl1) (randTerm 31 32)

abbrev coins2Clean (cl2 : Nat) : DY.Bytes := randTerm 39 cl2
noncomputable def spqrA2Clean (cl1 cl2 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend (spqrA1Clean cl1) (coins2Clean cl2)).1
noncomputable def salt2Clean (cl1 cl2 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend (spqrA1Clean cl1) (coins2Clean cl2)).2.1
noncomputable def pqm2Clean (cl1 cl2 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend (spqrA1Clean cl1) (coins2Clean cl2)).2.2
noncomputable def stA2Clean (cl1 cl2 : Nat) : TRState :=
  localEncState (stA1Clean cl1) (coins2Clean cl2)
noncomputable def m2Clean (cl1 cl2 : Nat) : DY.Bytes :=
  localEncMsg (stA1Clean cl1) (coins2Clean cl2) (salt2Clean cl1 cl2) (randTerm 38 32)

noncomputable def msg1Clean (cl1 : Nat) : TRSignalMsg :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig stA0Clean (coins1Clean cl1) (salt1Clean cl1) (randTerm 31 32)

noncomputable def msg2Clean (cl1 cl2 : Nat) : TRSignalMsg :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig (stA1Clean cl1) (coins2Clean cl2) (salt2Clean cl1 cl2) (randTerm 38 32)

theorem parse_m1Clean (cl1 : Nat) :
    DY.Libsignal.TripleRatchet.parseTrSignalMsg (m1Clean cl1) = some (msg1Clean cl1) :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.parse_honest _ _ _ _ _ _ _ _

theorem parse_m2Clean (cl1 cl2 : Nat) :
    DY.Libsignal.TripleRatchet.parseTrSignalMsg (m2Clean cl1 cl2) = some (msg2Clean cl1 cl2) :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.parse_honest _ _ _ _ _ _ _ _

noncomputable def tr1Clean : ExecTrace :=
  localAliceStartTr (setupTrace r0) "alice" "bob" oClean

noncomputable def tr2Clean (cl1 : Nat) : ExecTrace :=
  localEncTr tr1Clean "alice" 30 cl1 stA0Clean (salt1Clean cl1)

noncomputable def tr3Clean (cl1 cl2 : Nat) : ExecTrace :=
  localEncTr (tr2Clean cl1) "alice" 36 cl2 (stA1Clean cl1) (salt2Clean cl1 cl2)

theorem tr1Clean_len : tr1Clean.length = 31 := by
  have h := setupTrace_r0_len
  simp only [tr1Clean, localAliceStartTr, length_append_entry]; omega

theorem tr2Clean_len (cl1 : Nat) : (tr2Clean cl1).length = 38 := by
  have h := tr1Clean_len
  simp only [tr2Clean, localEncTr, length_append_entry]; omega

theorem tr3Clean_len (cl1 cl2 : Nat) : (tr3Clean cl1 cl2).length = 45 := by
  have h := tr2Clean_len cl1
  simp only [tr3Clean, localEncTr, length_append_entry]; omega

private theorem filterMap_range_pqSt_append_pph {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) :
    (List.range (tr.append e : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append e) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) ++
      match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry) with
      | none => []
      | some entry => [DY.Comparse.serialize entry.st] := by
  have hcongr : ∀ (l : List Nat) (f g : Nat → Option DY.Bytes),
      (∀ i ∈ l, f i = g i) → l.filterMap f = l.filterMap g := by
    intro l f g hfg
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, hfg x (.head _), ih (fun i hi => hfg i (.tail _ hi))]
  have hlen : (tr.append e : ExecTrace).length = tr.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  congr 1
  · refine hcongr _ _ _ fun i hi => ?_
    have hlt : i < tr.length := List.mem_range.mp hi
    have hlt2 : i < (tr.append e : ExecTrace).length := by omega
    unfold ExecTrace.getLocalStateAt
    simp only [DY.Trace.at?, hlt, hlt2, ↓reduceDIte,
      DY.Trace.at_le tr (tr.append e) i hlt (DY.Trace.append_le tr e)]
  · unfold ExecTrace.getLocalStateAt
    simp only [DY.Trace.at?, DY.Trace.append_eq_1,
      DY.Trace.length_eq_2, Nat.lt_succ_self, ↓reduceDIte,
      DY.Trace.at_eq_2]
    cases (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry) <;> rfl

theorem storedSecrets_tr3Clean_eq (cl1 cl2 : Nat) :
    storedSecrets (tr3Clean cl1 cl2) =
      [DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := ikASkClean }⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState),
       DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := ikBSkClean }⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState),
       DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := spkBSkClean }⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState),
       DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := pqskBClean }⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)] := by
  have hrnd : ∀ (tr : ExecTrace) (n : Nat),
      (List.range (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE n) : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE n)) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) := by
    intro tr n; rw [filterMap_range_pqSt_append_pph]; exact List.append_nil _
  have hnet : ∀ (tr : ExecTrace) (m : DY.Bytes),
      (List.range (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.NetE m) : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.NetE m)) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) := by
    intro tr m; rw [filterMap_range_pqSt_append_pph]; exact List.append_nil _
  have hevp : ∀ (tr : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent),
      (List.range (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.PQEvE ev) : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.PQEvE ev)) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) := by
    intro tr ev; rw [filterMap_range_pqSt_append_pph]; exact List.append_nil _
  have hevt : ∀ (tr : ExecTrace) (ev : DY.Libsignal.TripleRatchet.TREvent),
      (List.range (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.TREvE ev) : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.TREvE ev)) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) := by
    intro tr ev; rw [filterMap_range_pqSt_append_pph]; exact List.append_nil _
  have hevc : ∀ (tr : ExecTrace) (ev : DY.Libsignal.Composed.ComposedEvent),
      (List.range (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.CEvE ev) : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.CEvE ev)) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) := by
    intro tr ev; rw [filterMap_range_pqSt_append_pph]; exact List.append_nil _
  have hstt : ∀ (tr : ExecTrace) (me : DY.Participant) (s : TRState),
      (List.range (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE me s) : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE me s)) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) := by
    intro tr me s; rw [filterMap_range_pqSt_append_pph]; exact List.append_nil _
  have hrndR : ∀ (tr : ExecTrace) (n : Nat),
      (List.range (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.RndE n) : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.RndE n)) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) := by
    intro tr n; rw [filterMap_range_pqSt_append_pph]; exact List.append_nil _
  have hnetR : ∀ (tr : ExecTrace) (m : DY.Bytes),
      (List.range (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE m) : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE m)) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) := by
    intro tr m; rw [filterMap_range_pqSt_append_pph]; exact List.append_nil _
  have hevpR : ∀ (tr : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent),
      (List.range (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP ev) : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP ev)) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) := by
    intro tr ev; rw [filterMap_range_pqSt_append_pph]; exact List.append_nil _
  have hstpR : ∀ (tr : ExecTrace) (me : DY.Participant) (s : DY.Libsignal.PQXDH.PQXDHState),
      (List.range (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP me s) : ExecTrace).length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP me s)) i).map DY.Comparse.serialize) =
      (List.range tr.length).filterMap
        (fun i => (ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i).map DY.Comparse.serialize) ++
        [DY.Comparse.serialize (⟨me, s⟩ : DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)] :=
    fun tr me s => filterMap_range_pqSt_append_pph tr (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP me s)
  have hl1 : setupTr1.length = 5 := by
    simp [setupTr1, registerIdentityTr, DY.Trace.append_eq_1,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2]
  have hl2 : setupTr2.length = 10 := by
    unfold setupTr2 registerIdentityTr
    simp [hl1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hl3 : setupTr3.length = 16 := by
    unfold setupTr3 genSignedPrekeyTr
    simp [hl2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  unfold storedSecrets tr3Clean tr2Clean tr1Clean
    localEncTr localAliceStartTr
  dsimp only
  simp only [hrnd, hnet, hevp, hevt, hevc, hstt, setupTrace_r0_eq]
  unfold setupTr0 genPQPrekeyTr; dsimp only; rw [hl3]
  unfold setupTr3 genSignedPrekeyTr; dsimp only; rw [hl2]
  unfold setupTr2 registerIdentityTr; dsimp only; rw [hl1]
  unfold setupTr1 registerIdentityTr; dsimp only
  simp only [DY.Trace.length_eq_1, hrndR, hnetR, hevpR, hstpR]
  rfl

end SetupR0

/-- Concrete SPQR Row-1 (`cl1 = 64, cl2 = 0`) pins derived directly from `RealSpqrMatch S` and
`gamma interp S (gClean g) oClean.keys.pqr = dagBytes 86` (zero `compTag4` fake HMAC). -/
theorem spqr_pins_64_0_of_realSpqr {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (hSpqr : RealSpqrMatch S)
    (hpqr : gamma interp S (gClean g) oClean.keys.pqr = dagBytes 86) :
    gamma interp S (gClean g) (salt1Clean 64) = dagBytes 21 ∧
    gamma interp S (gClean g) (pqm1Clean 64) = dagBytes 22 ∧
    gamma interp S (gClean g) (salt2Clean 64 0) = dagBytes 23 ∧
    gamma interp S (gClean g) (pqm2Clean 64 0) = dagBytes 24 ∧
    gamma interp S (gClean g)
      (DY.Spqr.spqrChainKey oClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 2)) = dagBytes 23 := by
  have hSpqr' : RealSpqrSemantics S := hSpqr
  have hcert := pph_spqr_row1_cert
  rw [forceListBV8_eq] at hcert
  set st0 := spqrInitFast (dagBytes 86) [0x00#8]
  rcases hsend1 : spqrSendRow1Fast st0 mlkemSeed1 with _ | ⟨st1, k1, m1⟩
  · rw [hsend1] at hcert; cases hcert
  · rw [hsend1] at hcert; dsimp only at hcert; rw [forceListBV8_eq] at hcert
    rcases hsend2 : spqrSendRow1Fast st1 [] with _ | ⟨st2, k2, m2⟩
    · rw [hsend2] at hcert; cases hcert
    · rw [hsend2] at hcert
      simp only [Bool.and_eq_true, beq_iff_eq] at hcert
      obtain ⟨⟨⟨⟨⟨hcoins1, hck1⟩, hm1⟩, hk2⟩, hm2⟩, hck2⟩ := hcert
      have hdir : gamma interp S (gClean g) spqrA2B = [0x00#8] := by
        unfold spqrA2B DY.Spqr.encodeSpqrDirectionParams gamma
        rw [gamma'_literalToBytes]; decide +kernel
      have hidx1 : gamma interp S (gClean g) (DY.Spqr.encodeSpqrIndexTerm 1) =
          [0x01#8, 0x00#8, 0x00#8, 0x00#8] := by
        unfold DY.Spqr.encodeSpqrIndexTerm gamma
        rw [gamma'_literalToBytes]; decide +kernel
      have hidx2 : gamma interp S (gClean g) (DY.Spqr.encodeSpqrIndexTerm 2) =
          [0x02#8, 0x00#8, 0x00#8, 0x00#8] := by
        unfold DY.Spqr.encodeSpqrIndexTerm gamma
        rw [gamma'_literalToBytes]; decide +kernel
      have hst0_g : gamma interp S (gClean g) stA0Clean.spqr = st0 := by
        change gamma interp S (gClean g) (DY.Spqr.spqrInit oClean.keys.pqr spqrA2B) = st0
        unfold gamma gamma' DY.Spqr.spqrInit
        rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S (gClean g))]
        dsimp only [concretizeSpqrInit, opaqueNode]
        change S.init (gamma interp S (gClean g) oClean.keys.pqr) (gamma interp S (gClean g) spqrA2B) = st0
        rw [hpqr, hdir, hSpqr'.1, realSpqrInit_eq_spqrInitB, ← spqrInitFast_eq_real]
      have hc1_g : gamma interp S (gClean g) (coins1Clean 64) = mlkemSeed1 := by
        rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
        exact hcoins1
      have hc2_g : gamma interp S (gClean g) (coins2Clean 0) = [] := by
        unfold gamma coins2Clean
        rw [gamma'_randTerm_zero]
      have hsend1_real := (spqrSendRow1Fast_eq_real_seed1 st0_isKeysUnsampled).symm.trans hsend1
      have hsend2_real := (spqrSendRow1Fast_eq_real_nil st1).symm.trans hsend2
      have hst1_g : gamma interp S (gClean g) (spqrA1Clean 64) = st1 := by
        unfold spqrA1Clean DY.Spqr.spqrSend gamma gamma'
        dsimp only
        rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S (gClean g))]
        dsimp only [concretizeSpqrSendState, opaqueNode]
        change S.sendState (gamma interp S (gClean g) stA0Clean.spqr)
          (gamma interp S (gClean g) (coins1Clean 64)) = st1
        rw [hst0_g, hc1_g, hSpqr'.2.2.1, realSpqrSendState_eq_spqrSendStateB]
        unfold spqrSendStateB; rw [hsend1_real]
      have hsalt1_eq : salt1Clean 64 =
          DY.Spqr.spqrChainKey oClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
        unfold salt1Clean stA0Clean localAliceStartState DY.Spqr.spqrSend DY.Spqr.spqrInit
        dsimp only
        rw [DY.BytesView.view_pack]
      have hsalt2_eq : salt2Clean 64 0 =
          ({ st := spqrA1Clean 64, coins := coins2Clean 0 } : DY.Spqr.SendKey.SubF DY.Bytes).pack := by
        unfold salt2Clean DY.Spqr.spqrSend
        dsimp only
        have hv : (spqrA1Clean 64).view? DY.Spqr.InitState.SubF = none :=
          DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF
            ({ st := stA0Clean.spqr, coins := coins1Clean 64 } : DY.Spqr.SendState.SubF DY.Bytes)
        rw [hv]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hsalt1_eq]
        unfold gamma gamma' DY.Spqr.spqrChainKey
        rw [DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S (gClean g))]
        dsimp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode]
        change spqrKeyBytes (S.chainKey (gamma interp S (gClean g) oClean.keys.pqr)
          (gamma interp S (gClean g) spqrA2B)
          (gamma interp S (gClean g) (DY.Spqr.encodeSpqrIndexTerm 1))) = dagBytes 21
        rw [hpqr, hdir, hidx1, hSpqr'.2.1, realSpqrChainKey_eq_spqrChainKeyB,
            ← spqrChainKeyFast_eq_real, hck1]
      · unfold pqm1Clean DY.Spqr.spqrSend gamma gamma'
        dsimp only
        rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S (gClean g))]
        dsimp only [concretizeSpqrSendMsg, opaqueNode]
        change S.sendMsg (gamma interp S (gClean g) stA0Clean.spqr)
          (gamma interp S (gClean g) (coins1Clean 64)) = dagBytes 22
        rw [hst0_g, hc1_g, hSpqr'.2.2.2.2.1, realSpqrSendMsg_eq_spqrSendMsgB]
        unfold spqrSendMsgB; rw [hsend1_real, hm1]
      · rw [hsalt2_eq]
        unfold gamma gamma'
        rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S (gClean g))]
        dsimp only [concretizeSpqrSendKey, spqrKeyNode, opaqueNode]
        change spqrKeyBytes (S.sendKey (gamma interp S (gClean g) (spqrA1Clean 64))
          (gamma interp S (gClean g) (coins2Clean 0))) = dagBytes 23
        rw [hst1_g, hc2_g, hSpqr'.2.2.2.1, realSpqrSendKey_eq_spqrSendKeyB]
        unfold spqrSendKeyB; rw [hsend2_real, hk2]
      · unfold pqm2Clean DY.Spqr.spqrSend gamma gamma'
        dsimp only
        rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S (gClean g))]
        dsimp only [concretizeSpqrSendMsg, opaqueNode]
        change S.sendMsg (gamma interp S (gClean g) (spqrA1Clean 64))
          (gamma interp S (gClean g) (coins2Clean 0)) = dagBytes 24
        rw [hst1_g, hc2_g, hSpqr'.2.2.2.2.1, realSpqrSendMsg_eq_spqrSendMsgB]
        unfold spqrSendMsgB; rw [hsend2_real, hm2]
      · unfold gamma gamma' DY.Spqr.spqrChainKey
        rw [DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S (gClean g))]
        dsimp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode]
        change spqrKeyBytes (S.chainKey (gamma interp S (gClean g) oClean.keys.pqr)
          (gamma interp S (gClean g) spqrA2B)
          (gamma interp S (gClean g) (DY.Spqr.encodeSpqrIndexTerm 2))) = dagBytes 23
        rw [hpqr, hdir, hidx2, hSpqr'.2.1, realSpqrChainKey_eq_spqrChainKeyB,
            ← spqrChainKeyFast_eq_real, hck2]

/-! ## 2. Real-Primitive `PphSafeMemo`, `PphTermAt`, and `not_memoCollisionOn_of_pphSafeMemo` -/

def PphSafeEntry (pts : List DY.Bytes) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2.length < 8) ∨
  (assumedInjective x.1 = false ∧
    (x.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ x.2.2)) ∨
  (∃ id < pphDagSize, x.2.1 = dagShape pphOp pphDagSize id ∧ x.2.2 = pphBytes id ∧
    (assumedInjective x.1 = true → (pphOp id).isAI = true))

def PphSafeMemo (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (b : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g b).memo, PphSafeEntry pts x

def PphTermAt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (b : DY.Bytes) (id : Nat) : Prop :=
  id < pphDagSize ∧
  (gamma' interp S g b).bytes = pphBytes id ∧
  (gamma' interp S g b).shape = dagShape pphOp pphDagSize id ∧
  PphSafeMemo interp S g pts b

theorem PphTermAt.safeMemo {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {b : DY.Bytes} {id : Nat}
    (h : PphTermAt interp S g pts b id) : PphSafeMemo interp S g pts b :=
  h.2.2.2

theorem PphTermAt.gamma_eq {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {b : DY.Bytes} {id : Nat}
    (h : PphTermAt interp S g pts b id) : gamma interp S g b = pphBytes id :=
  h.2.1

theorem not_memoCollisionOn_of_pphSafeMemo
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {newTerms newPts : List DY.Bytes}
    (hPref : ∀ t ∈ prefixTerms r tr vis, PphSafeMemo interp S g (plaintextTerms vis ++ newPts) t)
    (hNew : ∀ t ∈ newTerms, PphSafeMemo interp S g (plaintextTerms vis ++ newPts) t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  rintro ⟨x₁, hx₁_raw, x₂, hx₂_raw, hsh, hinj, hpt₁, hpt₂, hbytes⟩
  set pts := plaintextTerms vis ++ newPts
  have hs₁ : PphSafeEntry pts x₁ := by
    obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw
    exact hNew t₁ ht₁ x₁ hmx₁
  have hs₂ : PphSafeEntry pts x₂ := by
    rcases List.mem_append.mp hx₂_raw with hx₂_p | hx₂_n
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_p
      exact hPref t₂ ht₂ x₂ hmx₂
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_n
      exact hNew t₂ ht₂ x₂ hmx₂
  rcases hs₁ with ⟨hm₁, hlen₁⟩ | ⟨hnai₁, hni₁⟩ | ⟨id₁, hid₁, hsh₁, hb₁, hai₁⟩
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩
    · exact (hpt₁ hm₁).1 hm₂
    · have := (hpt₁ hm₁).2.1; rw [hnai₂] at this; cases this
    · have h8 := pph_ai_len8 hid₂ (hai₂ (hpt₁ hm₁).2.1)
      rw [hbytes, hb₂] at hlen₁; omega
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩
    · have := (hpt₂ hm₂).2.1; rw [hnai₁] at this; cases this
    · rcases hinj with h | h <;> simp_all
    · have hai₂' : (pphOp id₂).isAI = true := by
        rcases hinj with h | h
        · rw [hnai₁] at h; cases h
        · exact hai₂ h
      rcases hni₁ with hlt₁ | hsfx₁
      · have h8 := pph_ai_len8 hid₂ hai₂'; rw [hbytes, hb₂] at hlt₁; omega
      · rw [hbytes, hb₂] at hsfx₁; exact pph_no_ai_0100 hid₂ hai₂' hsfx₁
  · rcases hs₂ with ⟨hm₂, hlen₂⟩ | ⟨hnai₂, hni₂⟩ | ⟨id₂, hid₂, hsh₂, hb₂, hai₂⟩
    · have h8 := pph_ai_len8 hid₁ (hai₁ (hpt₂ hm₂).2.1)
      rw [← hbytes, hb₁] at hlen₂; omega
    · have hai₁' : (pphOp id₁).isAI = true := by
        rcases hinj with h | h
        · exact hai₁ h
        · rw [hnai₂] at h; cases h
      rcases hni₂ with hlt₂ | hsfx₂
      · have h8 := pph_ai_len8 hid₁ hai₁'; rw [← hbytes, hb₁] at hlt₂; omega
      · rw [← hbytes, hb₁] at hsfx₂; exact pph_no_ai_0100 hid₁ hai₁' hsfx₂
    · have hor : (pphOp id₁).isAI = true ∨ (pphOp id₂).isAI = true := by
        rcases hinj with h | h
        · exact Or.inl (hai₁ h)
        · exact Or.inr (hai₂ h)
      have hideq := pph_no_collision id₁ hid₁ id₂ hid₂ hor (hb₁.symm.trans (hbytes.trans hb₂))
      subst hideq
      exact hsh (hsh₁.trans hsh₂.symm)

/-! ## 3. Real-Primitive `PphTermAt` & `PphSafeMemo` Combinators -/

theorem pphSafeMemo_plaintext {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {ts : Nat}
    (hmem : randTerm ts 32 ∈ pts) (hlen : (g.σ ts 32).length < 8) :
    PphSafeMemo interp S g pts (randTerm ts 32) := by
  intro x hx
  rw [gamma'_randTerm_nz interp S g (by decide), node] at hx
  simp only [List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  exact Or.inl ⟨hmem, hlen⟩

theorem pphSafeMemo_lit_short {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {ba : ByteArray} (hlen : ba.size < 8) :
    PphSafeMemo interp S g pts (DY.Literal.literalToBytes ba) := by
  intro x hx
  rw [gamma'_literalToBytes interp S g ba, node] at hx
  simp only [List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  have hai : assumedInjective (DY.Literal.literalToBytes ba) = false := by
    unfold DY.Literal.literalToBytes; exact assumedInjective_lit { lit := ba }
  refine Or.inr (Or.inl ⟨hai, Or.inl ?_⟩)
  dsimp only [ofByteArray]
  rw [List.length_map, Array.length_toList]
  exact hlen

theorem pphSafeMemo_randTerm_zero {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (ts : Nat) :
    PphSafeMemo interp S g pts (randTerm ts 0) := by
  intro x hx
  rw [gamma'_randTerm_zero interp S g ts] at hx
  cases hx

theorem pphTermAt_of_node {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {b : DY.Bytes} {id : Nat}
    {cs : List ConcretizedTerm}
    (hid : id < pphDagSize)
    (hg : gamma' interp S g b = node (pphBytes id) b (dagShape pphOp pphDagSize id) cs)
    (hai : assumedInjective b = true → (pphOp id).isAI = true)
    (hcs : ∀ c ∈ cs, ∀ x ∈ c.memo, PphSafeEntry pts x) :
    PphTermAt interp S g pts b id := by
  refine ⟨hid, by rw [hg]; rfl, by rw [hg]; rfl, ?_⟩
  intro x hx
  rw [hg] at hx
  simp only [node, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | ⟨c, hc, hxc⟩
  · exact Or.inr (Or.inr ⟨id, hid, rfl, rfl, hai⟩)
  · exact hcs c hc x hxc

private theorem pphNodeBody_of_id {id : Nat} (hid : id < pphDagSize) :
    (match pphOp id with
    | .rand _ sz => !Nat.beq sz 0
    | .lit bs => pphBytes id == bs
    | .concat l r => pphBytes id == pphBytes l ++ pphBytes r
    | .dhPk s => Nat.beq (pphBytes s).length 32 && pphBytes id == x25519PubBytesFast443 (pphBytes s)
    | .dh pk sk =>
        Nat.beq (pphBytes sk).length 32 && Nat.beq (pphBytes pk).length 32 &&
        pphBytes id == x25519DhBytesFast443 (pphBytes sk) (pphBytes pk)
    | .kdf a b => pphBytes id == hmacSha256Fast (pphBytes a) (pphBytes b)
    | .symEncPt k iv _ ptBs =>
        Nat.beq (pphBytes k).length 32 && Nat.ble 16 (pphBytes iv).length &&
        pphBytes id == aesCbcEncryptFast (pphBytes k) (pphBytes iv) ptBs
    | .trunc8 a => pphBytes id == (pphBytes a).take 8
    | .trWire ver rk cnt prev ct pq addr =>
        pphBytes id == trWireBytes addr canonicalVariation
          { version := ver.toNat, ratchetKey := pphBytes rk, counter := cnt.toNat,
            previousCounter := prev.toNat, ciphertext := pphBytes ct } (pphBytes pq)
    | .kemEncap p e =>
        pphBytes p == compKyberPk && pphBytes e == compKyberE1 && pphBytes id == compKyberCt1
    | .kemSS p e =>
        pphBytes p == compKyberPk && pphBytes e == compKyberE1 && pphBytes id == compKyberSs1) = true := by
  have h := pph_nodes_ok id hid
  unfold realNodeOk157 at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem pphOp_lit_eq {id : Nat} {bs₀ bs₁ : HwBytes}
    (hop : pphOp id = .lit bs₀) (hbs : bs₀ = bs₁) : pphOp id = .lit bs₁ :=
  hbs ▸ hop

private theorem pphDagShape_eq {n : Nat}
    (hTopo : ∀ i < n, (pphOp i).childrenLt i = true) {id : Nat} (hid : id < n) :
    dagShape pphOp n id =
      match pphOp id with
      | .lit v => litOf v
      | .rand ts sz => randTerm ts sz
      | .concat l r => DY.Concat.concat (dagShape pphOp n l) (dagShape pphOp n r)
      | .dhPk s => DY.DiffieHellman.dhPk (dagShape pphOp n s)
      | .dh p s => DY.DiffieHellman.dh (dagShape pphOp n p) (dagShape pphOp n s)
      | .kdf a b => DY.KdfExtract.kdfExtract (dagShape pphOp n a) (dagShape pphOp n b)
      | .trunc8 a => DY.Trunc.trunc8 (dagShape pphOp n a)
      | .symEncPt k iv ptTs _ =>
        DY.SymEnc.symEnc (dagShape pphOp n k) (dagShape pphOp n iv) (randTerm ptTs 32)
      | .trWire ver rk cnt prev ct pq addr =>
        DY.TrWire.trWireMsg ver (dagShape pphOp n rk) cnt prev (dagShape pphOp n ct) (dagShape pphOp n pq)
          { canonicalVariation with fields := .extra 6 (.bytes addr) 0 0 :: canonicalVariation.fields }
      | .kemEncap p e =>
        ({ pk := dagShape pphOp n p, entropy := dagShape pphOp n e } : DY.PQKem.Encap.SubF DY.Bytes).pack
      | .kemSS p e =>
        ({ pk := dagShape pphOp n p, entropy := dagShape pphOp n e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack := by
  have hu := dagShape_unfold hTopo hid
  unfold evalDagShapeAux at hu
  change _ = _ at hu
  cases h : pphOp id <;> rw [h] at hu <;> exact hu

theorem pphTermAt_lit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {ba : ByteArray} {id : Nat}
    (hid : id < pphDagSize) (hop : pphOp id = .lit (ofByteArray ba)) :
    PphTermAt interp S g pts (DY.Literal.literalToBytes ba) id := by
  have hbok := pphNodeBody_of_id hid
  rw [hop] at hbok; simp only [beq_iff_eq] at hbok
  have hsh : dagShape pphOp pphDagSize id = litOf (ofByteArray ba) := by
    rw [pphDagShape_eq pph_topo hid, hop]
  have hba : DY.Literal.literalToBytes ba = litOf (ofByteArray ba) := by
    unfold litOf DY.Literal.literalToBytes
    congr 1; apply ByteArray.ext
    change ba.data = ((ofByteArray ba).map UInt8.ofBitVec).toArray
    rw [← Array.toList_inj, List.toList_toArray]
    change ba.data.toList = (ba.data.toList.map UInt8.toBitVec).map UInt8.ofBitVec
    induction ba.data.toList with
    | nil => rfl
    | cons u us ih => exact congrArg (u :: ·) ih
  apply pphTermAt_of_node hid (cs := [])
  · rw [gamma'_literalToBytes interp S g ba, ← hbok, hsh, ← hba]
  · intro h
    rw [show DY.Literal.literalToBytes ba = ({ lit := ba } : DY.Literal.Literal.SubF DY.Bytes).pack from rfl,
        assumedInjective_lit] at h
    cases h
  · intro _ hc; cases hc

theorem pphTermAt_litOf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {v : HwBytes} {id : Nat}
    (hid : id < pphDagSize) (hop : pphOp id = .lit v) :
    PphTermAt interp S g pts (litOf v) id := by
  have hv_aux : ∀ l : HwBytes, (l.map UInt8.ofBitVec).map UInt8.toBitVec = l := by
    intro l; induction l with
    | nil => rfl
    | cons b bs ih => exact congrArg (b :: ·) ih
  let ba := ByteArray.mk (v.map UInt8.ofBitVec).toArray
  have hv : ofByteArray ba = v := hv_aux v
  exact pphTermAt_lit hid (hop.trans (congrArg DagOp.lit hv.symm))

theorem pphTermAt_strLit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {s : String} {id : Nat} {v : HwBytes}
    (hid : id < pphDagSize) (hop : pphOp id = .lit v)
    (heq : v = ofByteArray s.toList.utf8Encode) :
    PphTermAt interp S g pts (DY.Literal.literalToBytes s.toUTF8) id :=
  pphTermAt_lit (ba := s.toUTF8) hid (by rw [toUTF8_eq_utf8Encode]; exact pphOp_lit_eq hop heq)

theorem pphRandTerm_eq_dagShape {ts sz id : Nat} (hid : id < pphDagSize) (hop : pphOp id = .rand ts sz) :
    randTerm ts sz = dagShape pphOp pphDagSize id := by
  rw [pphDagShape_eq pph_topo hid, hop]

theorem pphTermAt_rand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {ts sz id : Nat}
    (hid : id < pphDagSize) (hop : pphOp id = .rand ts sz) (hσ : g.σ ts sz = pphBytes id) :
    PphTermAt interp S g pts (randTerm ts sz) id := by
  have hbok := pphNodeBody_of_id hid
  rw [hop] at hbok
  have hsz : sz ≠ 0 := by
    intro h; subst h; cases hbok
  have hsh : dagShape pphOp pphDagSize id = randTerm ts sz := by
    rw [pphDagShape_eq pph_topo hid, hop]
  apply pphTermAt_of_node hid (cs := [])
  · rw [gamma'_randTerm_nz interp S g hsz, hσ, hsh]
  · intro _; rw [hop]; rfl
  · intro _ hc; cases hc

theorem pphTermAt_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {a b : DY.Bytes} {l r id : Nat}
    (hid : id < pphDagSize) (hop : pphOp id = .concat l r)
    (ha : PphTermAt interp S g pts a l) (hb : PphTermAt interp S g pts b r) :
    PphTermAt interp S g pts (DY.Concat.concat a b) id := by
  have hbok := pphNodeBody_of_id hid
  rw [hop] at hbok; simp only [beq_iff_eq] at hbok
  have hsh : dagShape pphOp pphDagSize id =
      DY.Concat.concat (dagShape pphOp pphDagSize l) (dagShape pphOp pphDagSize r) := by
    rw [pphDagShape_eq pph_topo hid, hop]
  apply pphTermAt_of_node hid (cs := [gamma' interp S g a, gamma' interp S g b])
  · rw [gamma'_concat interp S g a b]
    dsimp only
    rw [ha.2.1, hb.2.1, ← hbok, ha.2.2.1, hb.2.2.1, hsh]
  · intro h
    rw [show DY.Concat.concat a b = ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack from rfl,
        assumedInjective_concat] at h
    cases h
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha.2.2.2 x hxc
    · exact hb.2.2.2 x hxc

theorem pphTermAt_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {sk : DY.Bytes} {s id : Nat} (hid : id < pphDagSize) (hop : pphOp id = .dhPk s)
    (hs : PphTermAt interp S g pts sk s) :
    PphTermAt interp S g pts (DY.DiffieHellman.dhPk sk) id := by
  have hbok := pphNodeBody_of_id hid
  rw [hop] at hbok
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hbok
  rw [x25519PubBytesFast443_eq] at hbok
  have hsh : dagShape pphOp pphDagSize id = DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s) := by
    rw [pphDagShape_eq pph_topo hid, hop]
  have hsk_len : (gamma interp S g sk).length = 32 := by
    unfold gamma; rw [hs.2.1]; exact hbok.1
  apply pphTermAt_of_node hid (cs := [gamma' interp S g sk])
  · rw [gamma'_dhPk_real S g hReal hsk_len]
    dsimp only
    rw [hs.2.1, ← hbok.2, hs.2.2.1, hsh]
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_singleton] at hc; subst hc
    exact hs.2.2.2 x hxc

theorem pphTermAt_dh {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {sk1 sk2 : DY.Bytes} {s1_id pk1_id s2_id pk2_id id : Nat}
    (hid : id < pphDagSize) (hop : pphOp id = .dh pk1_id s2_id)
    (hop_pk1 : pphOp pk1_id = .dhPk s1_id)
    (hop_pk2 : pphOp pk2_id = .dhPk s2_id)
    (hsh1 : sk1 = dagShape pphOp pphDagSize s1_id)
    (hsh2 : sk2 = dagShape pphOp pphDagSize s2_id)
    (hs1 : PphTermAt interp S g pts sk1 s1_id)
    (hp1 : PphTermAt interp S g pts (DY.DiffieHellman.dhPk sk1) pk1_id)
    (hs2 : PphTermAt interp S g pts sk2 s2_id)
    (hp2 : PphTermAt interp S g pts (DY.DiffieHellman.dhPk sk2) pk2_id) :
    PphTermAt interp S g pts (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk sk1) sk2) id := by
  subst hsh1 hsh2
  have hbok := pphNodeBody_of_id hid
  rw [hop] at hbok
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hbok
  rw [x25519DhBytesFast443_eq] at hbok
  have hbpk1 := pphNodeBody_of_id hp1.1
  rw [hop_pk1] at hbpk1
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hbpk1
  rw [x25519PubBytesFast443_eq] at hbpk1
  have hbpk2 := pphNodeBody_of_id hp2.1
  rw [hop_pk2] at hbpk2
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hbpk2
  rw [x25519PubBytesFast443_eq] at hbpk2
  have hsh_pk1 : dagShape pphOp pphDagSize pk1_id = DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s1_id) := by
    rw [pphDagShape_eq pph_topo hp1.1, hop_pk1]
  have hsh_pk2 : dagShape pphOp pphDagSize pk2_id = DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s2_id) := by
    rw [pphDagShape_eq pph_topo hp2.1, hop_pk2]
  have hsh_id : dagShape pphOp pphDagSize id =
      DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s1_id))
        (dagShape pphOp pphDagSize s2_id) := by
    rw [pphDagShape_eq pph_topo hid, hop]
    dsimp only
    rw [hsh_pk1]
  have hpk1_len : (gamma interp S g (DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s1_id))).length = 32 := by
    unfold gamma; rw [hp1.2.1]; exact hbok.1.2
  have hs2_len : (gamma interp S g (dagShape pphOp pphDagSize s2_id)).length = 32 := by
    unfold gamma; rw [hs2.2.1]; exact hbok.1.1
  have hpk2_len : (gamma interp S g (DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s2_id))).length = 32 := by
    unfold gamma; rw [hp2.2.1, hbpk2.2, x25519PubBytesFast_length]
  have hs1_len : (gamma interp S g (dagShape pphOp pphDagSize s1_id)).length = 32 := by
    unfold gamma; rw [hs1.2.1]; exact hbpk1.1
  by_cases hge : dagShape pphOp pphDagSize s2_id ≤ dagShape pphOp pphDagSize s1_id
  · have heq : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s1_id))
        (dagShape pphOp pphDagSize s2_id) =
        ({ pk := DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s1_id),
           sk := dagShape pphOp pphDagSize s2_id } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
      simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
        DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk,
        _root_.DY.BytesView.view_pack, hge, ↓reduceIte]
    have hsh := hsh_id.trans heq
    rw [heq]
    apply pphTermAt_of_node hid
      (cs := [gamma' interp S g (DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s1_id)),
              gamma' interp S g (dagShape pphOp pphDagSize s2_id)])
    · rw [gamma'_dh_pack_real S g hReal hpk1_len hs2_len]
      dsimp only
      rw [hp1.2.1, hs2.2.1, ← hbok.2, hp1.2.2.1, hs2.2.2.1, hsh_pk1, hsh]
    · intro _; rw [hop]; rfl
    · intro c hcm x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with rfl | rfl
      · exact hp1.2.2.2 x hxc
      · exact hs2.2.2.2 x hxc
  · have heq : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s1_id))
        (dagShape pphOp pphDagSize s2_id) =
        ({ pk := DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s2_id),
           sk := dagShape pphOp pphDagSize s1_id } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
      simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
        DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk,
        _root_.DY.BytesView.view_pack, hge, ↓reduceIte]
    have hsh := hsh_id.trans heq
    rw [heq]
    have hcomm : x25519DhBytesFast (pphBytes s1_id) (pphBytes pk2_id) = pphBytes id := by
      rw [hbpk2.2, hbok.2, hbpk1.2,
          ← interp_x25519Dh_real hReal hbpk1.1 (x25519PubBytesFast_length _),
          ← interp_x25519Pub_real hReal hbok.1.1,
          hc.1.x25519_agreement_commutes (clamp (pphBytes s1_id)) (clamp (pphBytes s2_id)),
          interp_x25519Pub_real hReal hbpk1.1,
          interp_x25519Dh_real hReal hbok.1.1 (x25519PubBytesFast_length _)]
    apply pphTermAt_of_node hid
      (cs := [gamma' interp S g (DY.DiffieHellman.dhPk (dagShape pphOp pphDagSize s2_id)),
              gamma' interp S g (dagShape pphOp pphDagSize s1_id)])
    · rw [gamma'_dh_pack_real S g hReal hpk2_len hs1_len]
      dsimp only
      rw [hp2.2.1, hs1.2.1, hcomm, hp2.2.2.1, hs1.2.2.1, hsh_pk2, hsh]
    · intro _; rw [hop]; rfl
    · intro c hcm x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with rfl | rfl
      · exact hp2.2.2.2 x hxc
      · exact hs1.2.2.2 x hxc

theorem pphTermAt_dh_symm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {sk1 sk2 : DY.Bytes} {s1_id pk1_id s2_id pk2_id id : Nat}
    (hid : id < pphDagSize) (hop : pphOp id = .dh pk1_id s2_id)
    (hop_pk1 : pphOp pk1_id = .dhPk s1_id)
    (hop_pk2 : pphOp pk2_id = .dhPk s2_id)
    (hsh1 : sk1 = dagShape pphOp pphDagSize s1_id)
    (hsh2 : sk2 = dagShape pphOp pphDagSize s2_id)
    (hs1 : PphTermAt interp S g pts sk1 s1_id)
    (hp1 : PphTermAt interp S g pts (DY.DiffieHellman.dhPk sk1) pk1_id)
    (hs2 : PphTermAt interp S g pts sk2 s2_id)
    (hp2 : PphTermAt interp S g pts (DY.DiffieHellman.dhPk sk2) pk2_id) :
    PphTermAt interp S g pts (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk sk2) sk1) id := by
  rw [DY.DiffieHellman.dh_commutes]
  exact pphTermAt_dh hc hReal hid hop hop_pk1 hop_pk2 hsh1 hsh2 hs1 hp1 hs2 hp2

theorem pphTermAt_kdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {a b : DY.Bytes} {a_id b_id id : Nat} (hid : id < pphDagSize) (hop : pphOp id = .kdf a_id b_id)
    (ha : PphTermAt interp S g pts a a_id) (hb : PphTermAt interp S g pts b b_id) :
    PphTermAt interp S g pts (DY.KdfExtract.kdfExtract a b) id := by
  have hbok := pphNodeBody_of_id hid
  rw [hop] at hbok; simp only [beq_iff_eq] at hbok
  have hsh : dagShape pphOp pphDagSize id =
      DY.KdfExtract.kdfExtract (dagShape pphOp pphDagSize a_id) (dagShape pphOp pphDagSize b_id) := by
    rw [pphDagShape_eq pph_topo hid, hop]
  apply pphTermAt_of_node hid (cs := [gamma' interp S g a, gamma' interp S g b])
  · rw [gamma'_kdfExtract_real S g hReal a b]
    dsimp only
    rw [ha.2.1, hb.2.1, ← hbok, ha.2.2.1, hb.2.2.1, hsh]
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha.2.2.2 x hxc
    · exact hb.2.2.2 x hxc

theorem pphTermAt_trunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {a : DY.Bytes} {a_id id : Nat}
    (hid : id < pphDagSize) (hop : pphOp id = .trunc8 a_id)
    (ha : PphTermAt interp S g pts a a_id) :
    PphTermAt interp S g pts (DY.Trunc.trunc8 a) id := by
  have hbok := pphNodeBody_of_id hid
  rw [hop] at hbok; simp only [beq_iff_eq] at hbok
  have hsh : dagShape pphOp pphDagSize id = DY.Trunc.trunc8 (dagShape pphOp pphDagSize a_id) := by
    rw [pphDagShape_eq pph_topo hid, hop]
  apply pphTermAt_of_node hid (cs := [gamma' interp S g a])
  · rw [gamma'_trunc8 interp S g a]
    dsimp only
    rw [ha.2.1, ← hbok, ha.2.2.1, hsh]
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_singleton] at hc; subst hc
    exact ha.2.2.2 x hxc

theorem pphTermAt_symEncPt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {k iv : DY.Bytes} {k_id iv_id ptTs id : Nat} {ptBs : HwBytes}
    (hid : id < pphDagSize) (hop : pphOp id = .symEncPt k_id iv_id ptTs ptBs)
    (hk : PphTermAt interp S g pts k k_id) (hiv : PphTermAt interp S g pts iv iv_id)
    (hpt_mem : randTerm ptTs 32 ∈ pts) (hσ : g.σ ptTs 32 = ptBs) (hlen : ptBs.length < 8) :
    PphTermAt interp S g pts (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) id := by
  have hbok := pphNodeBody_of_id hid
  rw [hop] at hbok
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq] at hbok
  have hsh : dagShape pphOp pphDagSize id =
      DY.SymEnc.symEnc (dagShape pphOp pphDagSize k_id) (dagShape pphOp pphDagSize iv_id) (randTerm ptTs 32) := by
    rw [pphDagShape_eq pph_topo hid, hop]
  have hk_len : (gamma interp S g k).length = 32 := by unfold gamma; rw [hk.2.1]; exact hbok.1.1
  have hiv_len : 16 ≤ (gamma interp S g iv).length := by unfold gamma; rw [hiv.2.1]; exact hbok.1.2
  have hgpt := gamma'_randTerm_nz interp S g (ts := ptTs) (sz := 32) (by decide)
  have hpt_bs : (gamma' interp S g (randTerm ptTs 32)).bytes = ptBs := by rw [hgpt]; exact hσ
  have hpt_sh : (gamma' interp S g (randTerm ptTs 32)).shape = randTerm ptTs 32 := by rw [hgpt]; rfl
  have hpt_sm : PphSafeMemo interp S g pts (randTerm ptTs 32) :=
    pphSafeMemo_plaintext hpt_mem (by rw [hσ]; exact hlen)
  apply pphTermAt_of_node hid
    (cs := [gamma' interp S g k, gamma' interp S g iv, gamma' interp S g (randTerm ptTs 32)])
  · rw [gamma'_symEnc_real S g hReal hk_len hiv_len]
    dsimp only
    rw [hk.2.1, hiv.2.1, hpt_bs, ← hbok.2, hk.2.2.1, hiv.2.2.1, hpt_sh, hsh]
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hk.2.2.2 x hxc
    · exact hiv.2.2.2 x hxc
    · exact hpt_sm x hxc

theorem pphTermAt_trWire {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {rk ct pq : DY.Bytes} {cnt prev : UInt32}
    {rk_id ct_id pq_id id : Nat} {addr : HwBytes}
    (hid : id < pphDagSize) (hop : pphOp id = .trWire messageVersion rk_id cnt prev ct_id pq_id addr)
    (hrk : PphTermAt interp S g pts rk rk_id)
    (hct : PphTermAt interp S g pts ct ct_id)
    (hpq : PphTermAt interp S g pts pq pq_id)
    (haddr : g.addr (trHonestWireMsg rk cnt prev ct pq) = addr) :
    PphTermAt interp S g pts (trHonestWireMsg rk cnt prev ct pq) id := by
  have hbok := pphNodeBody_of_id hid
  rw [hop] at hbok; simp only [beq_iff_eq] at hbok
  have hsh : dagShape pphOp pphDagSize id =
      DY.TrWire.trWireMsg messageVersion (dagShape pphOp pphDagSize rk_id) cnt prev
        (dagShape pphOp pphDagSize ct_id) (dagShape pphOp pphDagSize pq_id)
        { canonicalVariation with fields := .extra 6 (.bytes addr) 0 0 :: canonicalVariation.fields } := by
    rw [pphDagShape_eq pph_topo hid, hop]
  apply pphTermAt_of_node hid
    (cs := [gamma' interp S g rk, gamma' interp S g ct, gamma' interp S g pq])
  · unfold trHonestWireMsg at haddr ⊢
    rw [gamma'_trWireMsg interp S g messageVersion rk cnt prev ct pq DY.TrWire.canonicalVariation]
    dsimp only
    rw [haddr, hrk.2.1, hct.2.1, hpq.2.1, hrk.2.2.1, hct.2.2.1, hpq.2.2.1]
    change node (trWireBytes addr canonicalVariation _ (pphBytes pq_id)) _ _ _ = _
    rw [← hbok, hsh]
  · intro h
    have hw := assumedInjective_trWire'
      { version := messageVersion, senderRatchetKey := rk, counter := cnt,
        previousCounter := prev, ciphertext := ct, pqRatchet := pq,
        encodingVariation := DY.TrWire.canonicalVariation }
    change assumedInjective (trHonestWireMsg rk cnt prev ct pq) = false at hw
    rw [hw] at h; cases h
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hrk.2.2.2 x hxc
    · exact hct.2.2.2 x hxc
    · exact hpq.2.2.2 x hxc

theorem pphTermAt_kemEncap {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {pk e : DY.Bytes} {p_id e_id id1 id2 : Nat}
    (hid1 : id1 < pphDagSize) (hop1 : pphOp id1 = .kemEncap p_id e_id)
    (hid2 : id2 < pphDagSize) (hop2 : pphOp id2 = .kemSS p_id e_id)
    (hp : PphTermAt interp S g pts pk p_id) (he : PphTermAt interp S g pts e e_id) :
    PphTermAt interp S g pts (DY.PQKem.kemEncap pk e).1 id1 ∧
      PphTermAt interp S g pts (DY.PQKem.kemEncap pk e).2 id2 := by
  have hbok1 := pphNodeBody_of_id hid1
  rw [hop1] at hbok1; simp only [Bool.and_eq_true, beq_iff_eq] at hbok1
  have hbok2 := pphNodeBody_of_id hid2
  rw [hop2] at hbok2; simp only [Bool.and_eq_true, beq_iff_eq] at hbok2
  have hsh1 : dagShape pphOp pphDagSize id1 =
      ({ pk := dagShape pphOp pphDagSize p_id, entropy := dagShape pphOp pphDagSize e_id } :
        DY.PQKem.Encap.SubF DY.Bytes).pack := by
    rw [pphDagShape_eq pph_topo hid1, hop1]
  have hsh2 : dagShape pphOp pphDagSize id2 =
      ({ pk := dagShape pphOp pphDagSize p_id, entropy := dagShape pphOp pphDagSize e_id } :
        DY.PQKem.SharedSecret.SubF DY.Bytes).pack := by
    rw [pphDagShape_eq pph_topo hid2, hop2]
  have he1_len : compKyberE1.length = 32 := by decide
  have henc_row1 := interp_kyberEncaps_row1 hReal
  constructor
  · have hg1 : gamma' interp S g (DY.PQKem.kemEncap pk e).1 =
        concretizeKemEncap interp { pk := pk, entropy := e } (fun y _ => gamma' interp S g y) :=
      DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g) { pk := pk, entropy := e }
    apply pphTermAt_of_node hid1 (cs := [gamma' interp S g pk, gamma' interp S g e])
    · rw [hg1]; unfold concretizeKemEncap; dsimp only
      rw [hp.2.1, he.2.1, hbok1.1.1, hbok1.1.2]
      simp only [he1_len, ↓reduceIte, henc_row1, Option.getD_some,
        List.take_left' compKyberCt1_length, hp.2.2.1, he.2.2.1, hsh1]
      rw [← hbok1.2]
      rfl
    · intro _; rw [hop1]; rfl
    · intro c hc x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp.2.2.2 x hxc
      · exact he.2.2.2 x hxc
  · have hg2 : gamma' interp S g (DY.PQKem.kemEncap pk e).2 =
        concretizeKemSS interp S { pk := pk, entropy := e } (fun y _ => gamma' interp S g y) :=
      DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g) { pk := pk, entropy := e }
    apply pphTermAt_of_node hid2 (cs := [gamma' interp S g pk, gamma' interp S g e])
    · rw [hg2]; unfold concretizeKemSS; dsimp only
      rw [hp.2.1, he.2.1, hbok2.1.1, hbok2.1.2]
      simp only [he1_len, ↓reduceIte, henc_row1, Option.getD_some,
        List.drop_left' compKyberCt1_length, hp.2.2.1, he.2.2.1, hsh2]
      rw [← hbok2.2]
      rfl
    · intro _; rw [hop2]; rfl
    · intro c hc x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp.2.2.2 x hxc
      · exact he.2.2.2 x hxc

structure PphOpaqueAt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (b : DY.Bytes) (id : Nat) : Prop where
  bytes_eq : (gamma' interp S g b).bytes = pphBytes id
  shape_eq : (gamma' interp S g b).shape = litOf (pphBytes id)
  safe : PphSafeMemo interp S g pts b

theorem pphTermAt_of_opaqueAt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {b : DY.Bytes} {id : Nat}
    (hid : id < pphDagSize) (hop : pphOp id = .lit (pphBytes id))
    (ho : PphOpaqueAt interp S g pts b id) : PphTermAt interp S g pts b id := by
  have hsh : dagShape pphOp pphDagSize id = litOf (pphBytes id) := by
    rw [dagShape_unfold pph_topo hid]; simp only [evalDagShapeAux, hop]
  exact ⟨hid, ho.bytes_eq, ho.shape_eq.trans hsh.symm, ho.safe⟩

theorem pphOpaqueAt_of_termAt_lit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {b : DY.Bytes} {id : Nat}
    (hid : id < pphDagSize) (hop : pphOp id = .lit (pphBytes id))
    (ht : PphTermAt interp S g pts b id) : PphOpaqueAt interp S g pts b id := by
  refine ⟨ht.2.1, ?_, ht.2.2.2⟩
  rw [ht.2.2.1, dagShape_unfold pph_topo hid]; simp only [evalDagShapeAux, hop]

theorem pphOpaqueAt_litOf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {id : Nat}
    (hid : id < pphDagSize) (hop : pphOp id = .lit (pphBytes id)) :
    PphOpaqueAt interp S g pts (litOf (pphBytes id)) id :=
  pphOpaqueAt_of_termAt_lit hid hop (pphTermAt_litOf hid hop)

theorem pphOpaqueAt_zeroKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} :
    PphOpaqueAt interp S g pts DY.Spqr.zeroKey 7 :=
  pphOpaqueAt_of_termAt_lit (by decide) (pphOp_lit_eq rfl (by decide +kernel))
    (pphTermAt_lit (ba := ⟨Array.replicate 32 0⟩) (by decide) (pphOp_lit_eq rfl (by decide +kernel)))

theorem pphSafeMemo_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sk : DY.Bytes}
    (hsk : PphSafeMemo interp S g pts sk) :
    PphSafeMemo interp S g pts (DY.PQKem.kemPk sk) := by
  intro x hx
  unfold gamma' at hx
  rw [show DY.PQKem.kemPk sk = ({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S g)] at hx
  simp only [concretizeKemPk, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  exact hsk x hx

theorem pphOpaqueAt_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sk : DY.Bytes} {id : Nat}
    (hbs : gamma interp S g (DY.PQKem.kemPk sk) = pphBytes id)
    (hsk : PphSafeMemo interp S g pts sk) :
    PphOpaqueAt interp S g pts (DY.PQKem.kemPk sk) id := by
  refine ⟨hbs, ?_, pphSafeMemo_kemPk hsk⟩
  rw [← hbs]; unfold gamma gamma'
  rw [show DY.PQKem.kemPk sk = ({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S g)]
  rfl

theorem pphSafeMemo_spqrInit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {k p : DY.Bytes}
    (hk : PphSafeMemo interp S g pts k) (hp : PphSafeMemo interp S g pts p) :
    PphSafeMemo interp S g pts (DY.Spqr.spqrInit k p) := by
  intro x hx
  unfold gamma' DY.Spqr.spqrInit at hx
  rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g)] at hx
  simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
  exact hx.elim (hk x) (hp x)

theorem pphSafeMemo_spqrInit_elim {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {k p : DY.Bytes}
    (h : PphSafeMemo interp S g pts (DY.Spqr.spqrInit k p)) :
    PphSafeMemo interp S g pts k ∧ PphSafeMemo interp S g pts p := by
  have hg : gamma' interp S g (DY.Spqr.spqrInit k p) =
      concretizeSpqrInit S { authKey := k, params := p } (fun y _ => gamma' interp S g y) :=
    DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g) _
  refine ⟨fun x hx => h x ?_, fun x hx => h x ?_⟩ <;>
    (rw [hg]; simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]; tauto)

theorem pphSafeMemo_spqrChainKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {k p idx : DY.Bytes}
    (hk : PphSafeMemo interp S g pts k) (hp : PphSafeMemo interp S g pts p)
    (hi : PphSafeMemo interp S g pts idx) :
    PphSafeMemo interp S g pts (DY.Spqr.spqrChainKey k p idx) := by
  intro x hx
  unfold gamma' DY.Spqr.spqrChainKey at hx
  rw [DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S g)] at hx
  simp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
  rcases hx with h1 | h2 | h3
  · exact hk x h1
  · exact hp x h2
  · exact hi x h3

theorem pphSafeMemo_spqrSend {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {st coins : DY.Bytes}
    (hst : PphSafeMemo interp S g pts st) (hc : PphSafeMemo interp S g pts coins) :
    PphSafeMemo interp S g pts (DY.Spqr.spqrSend st coins).1 ∧
      PphSafeMemo interp S g pts (DY.Spqr.spqrSend st coins).2.1 ∧
      PphSafeMemo interp S g pts (DY.Spqr.spqrSend st coins).2.2 := by
  have hs1 : PphSafeMemo interp S g pts (DY.Spqr.spqrSend st coins).1 := by
    intro x hx
    unfold gamma' DY.Spqr.spqrSend at hx; dsimp only at hx
    rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)] at hx
    simp only [concretizeSpqrSendState, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
    exact hx.elim (hst x) (hc x)
  have hs3 : PphSafeMemo interp S g pts (DY.Spqr.spqrSend st coins).2.2 := by
    intro x hx
    unfold gamma' DY.Spqr.spqrSend at hx; dsimp only at hx
    rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)] at hx
    simp only [concretizeSpqrSendMsg, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
    exact hx.elim (hst x) (hc x)
  refine ⟨hs1, ?_, hs3⟩
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold DY.Spqr.spqrSend; dsimp only
  split
  · next authKey params hx =>
    have hst' := hst
    rw [hx] at hpv; rw [← hpv] at hst'
    obtain ⟨ha, hp⟩ := pphSafeMemo_spqrInit_elim hst'
    refine pphSafeMemo_spqrChainKey ha hp ?_
    cases DY.Spqr.spqrParamsDir? params with
    | none => exact pphSafeMemo_lit_short (by decide)
    | some d => cases d <;> exact pphSafeMemo_lit_short (by decide)
  · intro x hx
    unfold gamma' at hx
    rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S g)] at hx
    simp only [concretizeSpqrSendKey, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
    exact hx.elim (hst x) (hc x)

theorem shape_eq_litOf_spqrSend_key_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (st coins : DY.Bytes) :
    (gamma' interp S g (DY.Spqr.spqrSend st coins).2.1).shape =
      litOf (gamma interp S g (DY.Spqr.spqrSend st coins).2.1) := by
  unfold DY.Spqr.spqrSend; dsimp only
  split
  · unfold gamma gamma' DY.Spqr.spqrChainKey
    rw [DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S g)]; rfl
  · unfold gamma gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S g)]; rfl

theorem shape_eq_litOf_spqrSend_msg_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (st coins : DY.Bytes) :
    (gamma' interp S g (DY.Spqr.spqrSend st coins).2.2).shape =
      litOf (gamma interp S g (DY.Spqr.spqrSend st coins).2.2) := by
  unfold DY.Spqr.spqrSend gamma gamma'; dsimp only
  rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)]; rfl

theorem pphSafeMemo_symDec {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {k iv ct pt : DY.Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some pt)
    (hct : PphSafeMemo interp S g pts ct) :
    PphSafeMemo interp S g pts pt := by
  rw [local_symDec_eq_some k iv ct pt hdec] at hct
  intro x hx
  apply hct x
  unfold gamma' at hx ⊢
  rw [show DY.SymEnc.symEnc k iv pt = ({ key := k, iv := iv, msg := pt } : DY.SymEnc.Enc.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S g)]
  simp only [concretizeSym, node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (Or.inr hx))

theorem pphTermAt_computeMac {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {mk pIk mIk w : DY.Bytes} {mk_id pIk_id mIk_id w_id c1_id c2_id h_id t_id : Nat}
    (hc1 : c1_id < pphDagSize ∧ pphOp c1_id = .concat mIk_id w_id)
    (hc2 : c2_id < pphDagSize ∧ pphOp c2_id = .concat pIk_id c1_id)
    (hh : h_id < pphDagSize ∧ pphOp h_id = .kdf mk_id c2_id)
    (ht : t_id < pphDagSize ∧ pphOp t_id = .trunc8 h_id)
    (hmk : PphTermAt interp S g pts mk mk_id)
    (hpIk : PphTermAt interp S g pts pIk pIk_id)
    (hmIk : PphTermAt interp S g pts mIk mIk_id)
    (hw : PphTermAt interp S g pts w w_id) :
    PphTermAt interp S g pts (computeMac mk pIk mIk w) t_id := by
  unfold computeMac hmac
  exact pphTermAt_trunc8 ht.1 ht.2
    (pphTermAt_kdf hReal hh.1 hh.2 hmk
      (pphTermAt_concat hc2.1 hc2.2 hpIk
        (pphTermAt_concat hc1.1 hc1.2 hmIk hw)))

theorem pphTermAt_trMsgKeys {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {salt seed : DY.Bytes}
    {info1_id info2_id info3_id salt_id seed_id prk_id ck_id c2_id mk_id c3_id iv_id : Nat}
    (hi1 : PphTermAt interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) info1_id)
    (hi2 : PphTermAt interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) info2_id)
    (hi3 : PphTermAt interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) info3_id)
    (hprk : prk_id < pphDagSize ∧ pphOp prk_id = .kdf salt_id seed_id)
    (hck : ck_id < pphDagSize ∧ pphOp ck_id = .kdf prk_id info1_id)
    (hc2 : c2_id < pphDagSize ∧ pphOp c2_id = .concat ck_id info2_id)
    (hmk : mk_id < pphDagSize ∧ pphOp mk_id = .kdf prk_id c2_id)
    (hc3 : c3_id < pphDagSize ∧ pphOp c3_id = .concat mk_id info3_id)
    (hiv : iv_id < pphDagSize ∧ pphOp iv_id = .kdf prk_id c3_id)
    (hsalt : PphTermAt interp S g pts salt salt_id)
    (hseed : PphTermAt interp S g pts seed seed_id) :
    PphTermAt interp S g pts (trMsgKeys salt seed).cipherKey ck_id ∧
      PphTermAt interp S g pts (trMsgKeys salt seed).macKey mk_id ∧
      PphTermAt interp S g pts (trMsgKeys salt seed).iv iv_id := by
  unfold trMsgKeys hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac; dsimp only
  have tprk := pphTermAt_kdf hReal hprk.1 hprk.2 hsalt hseed
  have tck := pphTermAt_kdf hReal hck.1 hck.2 tprk hi1
  have tmk := pphTermAt_kdf hReal hmk.1 hmk.2 tprk (pphTermAt_concat hc2.1 hc2.2 tck hi2)
  have tiv := pphTermAt_kdf hReal hiv.1 hiv.2 tprk (pphTermAt_concat hc3.1 hc3.2 tmk hi3)
  exact ⟨tck, tmk, tiv⟩

theorem pphSafeMemo_trialTerms {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ t ∈ ctx.extra, PphSafeMemo interp S g pts t)
    (hct : PphSafeMemo interp S g pts msg.ciphertext)
    (hbody : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      PphSafeMemo interp S g pts (trMsgKeys salt seed).cipherKey ∧
      PphSafeMemo interp S g pts (trMsgKeys salt seed).macKey ∧
      PphSafeMemo interp S g pts (trMsgKeys salt seed).iv ∧
      PphSafeMemo interp S g pts (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, PphSafeMemo interp S g pts t := by
  intro t ht
  unfold trialTerms at ht
  rw [List.mem_append] at ht
  rcases ht with ht | ht
  · exact hextra t ht
  · cases hs : ctx.seed? with
    | none => rw [hs] at ht; cases ht
    | some seed =>
      rw [hs, List.mem_flatMap] at ht
      rcases ht with ⟨salt, hsalt, ht⟩
      obtain ⟨hck, hmk, hiv, hmac_ok⟩ := hbody seed hs salt hsalt
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact hck
        · exact hmk
        · exact hiv
        · exact hmac_ok
      · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv msg.ciphertext with
        | none => rw [hdec] at ht; cases ht
        | some pt =>
          rw [hdec] at ht; simp only [Option.toList, List.mem_singleton] at ht; subst ht
          exact pphSafeMemo_symDec hdec hct

/-! ## 4. Comparse `TRState` Serialization `PphSafeMemo` -/

private theorem pphSafeMemo_bool_serialize {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (b : Bool) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b,
      PphSafeMemo interp S g pts u := by
  obtain ⟨ba, hsz, heq⟩ := bool_serialize_singleton b
  rw [heq]; intro u hu; rw [List.mem_singleton] at hu; subst hu
  exact pphSafeMemo_lit_short (by omega)

private theorem pphSafeMemo_slowNat_serialize {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} :
    ∀ (n : Nat) (u : DY.Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      PphSafeMemo interp S g pts u
  | 0, u, hu => by rw [slowNat_serialize_zero] at hu; exact pphSafeMemo_bool_serialize false u hu
  | n + 1, u, hu => by
    rw [slowNat_serialize_succ, List.mem_append] at hu
    exact hu.elim (pphSafeMemo_bool_serialize true u) (pphSafeMemo_slowNat_serialize n u)

private theorem pphSafeMemo_slowString_party {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {p : String} (hp : p = "alice" ∨ p = "bob") :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize p,
      PphSafeMemo interp S g pts u := by
  rw [slowString_serialize_eq]
  intro u hu; rw [List.mem_append] at hu
  rcases hu with hu | hu
  · exact pphSafeMemo_slowNat_serialize p.utf8ByteSize u hu
  · rw [List.mem_singleton] at hu; subst hu
    rcases hp with rfl | rfl
    · exact pphSafeMemo_lit_short (by rw [alice_utf8_size]; omega)
    · exact pphSafeMemo_lit_short (by rw [bob_utf8_size]; omega)

private theorem pphSafeMemo_uint32_serialize {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (x : UInt32) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x,
      PphSafeMemo interp S g pts u := by
  obtain ⟨ba, hsz, heq⟩ := uint32_serialize_singleton x
  rw [heq]; intro u hu; rw [List.mem_singleton] at hu; subst hu
  exact pphSafeMemo_lit_short (by omega)

private theorem pphMemo_concat_cases {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {a b : DY.Bytes} {x : DY.Bytes × DY.Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Concat.concat a b)).memo) :
    (x.1 = DY.Concat.concat a b ∧ x.2.2 = gamma interp S g a ++ gamma interp S g b) ∨
    x ∈ (gamma' interp S g a).memo ∨
    x ∈ (gamma' interp S g b).memo := by
  rw [gamma'_concat interp S g a b] at hx
  dsimp only [node] at hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxa | hxb
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl hxa)
  · exact Or.inr (Or.inr hxb)

private theorem pphSafeMemo_concatPrefixes_suffix {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} :
    ∀ (ps : List DY.Bytes) {s : DY.Bytes},
      (∀ p ∈ ps, PphSafeMemo interp S g pts p) →
      PphSafeMemo interp S g pts s →
      [0x01#8, 0x00#8] <:+ gamma interp S g s →
      PphSafeMemo interp S g pts (_root_.Comparse.concatPrefixes ps s) ∧
        [0x01#8, 0x00#8] <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s)
  | [], s, _, hs, hsfx => by rw [concatPrefixes_nil]; exact ⟨hs, hsfx⟩
  | p :: ps, s, hps, hs, hsfx => by
    rw [concatPrefixes_cons]
    obtain ⟨ih_sm, pfx, hpfx⟩ := pphSafeMemo_concatPrefixes_suffix ps
      (fun q hq => hps q (List.mem_cons_of_mem p hq)) hs hsfx
    have hsfx_new :
        [0x01#8, 0x00#8] <:+ gamma interp S g (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps s)) := by
      rw [gamma_concat interp S g]
      exact ⟨gamma interp S g p ++ pfx, by rw [List.append_assoc, hpfx]⟩
    refine ⟨?_, hsfx_new⟩
    intro x hx
    rcases pphMemo_concat_cases hx with ⟨hx1, hx2⟩ | hxp | hxr
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr ?_⟩)
      rw [hx2, ← gamma_concat interp S g]
      exact hsfx_new
    · exact hps p List.mem_cons_self x hxp
    · exact ih_sm x hxr

private theorem pphSafeMemo_recvTail {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {c : RecvChain} (hr : 1 ≤ c.rIdx) :
    PphSafeMemo interp S g pts (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.recvTailTerm c) ∧
      [0x01#8, 0x00#8] <:+ gamma interp S g (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.recvTailTerm c) := by
  have hr_eq : c.rIdx = (c.rIdx - 1) + 1 := by omega
  obtain ⟨mid, hmid⟩ := slowNat_pos_split (c.rIdx - 1)
  have temp : PphTermAt interp S g pts (_root_.Comparse.BytesLike.empty : DY.Bytes) 0 :=
    pphTermAt_lit (ba := ByteArray.empty) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
  have tb0 : PphTermAt interp S g pts (litByte 0) 1 :=
    pphTermAt_lit (ba := ⟨#[0]⟩) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
  have tb1 : PphTermAt interp S g pts (litByte 1) 2 :=
    pphTermAt_lit (ba := ⟨#[1]⟩) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
  set s0 := DY.Concat.concat (litByte 0) _root_.Comparse.BytesLike.empty
  set s1 := DY.Concat.concat (litByte 1) s0
  have hs0_g : gamma interp S g s0 = [0x00#8] := by
    dsimp only [s0]; rw [gamma_concat interp S g, tb0.gamma_eq, temp.gamma_eq]; decide +kernel
  have hs0_sm : PphSafeMemo interp S g pts s0 := by
    intro x hx
    rcases pphMemo_concat_cases hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inl ?_⟩)
      rw [hx2, ← gamma_concat interp S g, hs0_g]; decide
    · exact tb0.safeMemo x hxa
    · exact temp.safeMemo x hxb
  have hs1_g : gamma interp S g s1 = [0x01#8, 0x00#8] := by
    dsimp only [s1]; rw [gamma_concat interp S g, tb1.gamma_eq, hs0_g]; decide +kernel
  have hs1_sfx : [0x01#8, 0x00#8] <:+ gamma interp S g s1 :=
    ⟨[], by rw [List.nil_append, hs1_g]⟩
  have hs1_sm : PphSafeMemo interp S g pts s1 := by
    intro x hx
    rcases pphMemo_concat_cases hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr ?_⟩)
      rw [hx2, ← gamma_concat interp S g]; exact hs1_sfx
    · exact tb1.safeMemo x hxa
    · exact hs0_sm x hxb
  have htail_eq : Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.recvTailTerm c =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize c.index ++ mid) s1 := by
    unfold Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.recvTailTerm
    rw [hr_eq, hmid, ← List.append_assoc, concatPrefixes_append_eq]
    simp only [concatPrefixes_cons, concatPrefixes_nil, s1, s0]
  rw [htail_eq]
  refine pphSafeMemo_concatPrefixes_suffix _ (fun u hu => ?_) hs1_sm hs1_sfx
  rcases List.mem_append.mp hu with hu32 | hmid_u
  · exact pphSafeMemo_uint32_serialize c.index u hu32
  · have hsn : u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize c.rIdx := by
      rw [hr_eq, hmid]; exact List.mem_append_left _ hmid_u
    exact pphSafeMemo_slowNat_serialize c.rIdx u hsn

theorem pphSafeMemo_trState_of_dr {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState}
    {cLast : RecvChain}
    (hpart : ls.participant = ls₀.participant)
    (hdr : ls.state.toDRState = ls₀.state.toDRState)
    (hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob")
    (hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob")
    (hspqr : PphSafeMemo interp S g pts ls.state.spqr)
    (hcore : ∀ u ∈ [ls₀.state.myIk, ls₀.state.peerIk, ls₀.state.rk,
                     ls₀.state.dhs, ls₀.state.cks, ls₀.state.sid],
      PphSafeMemo interp S g pts u)
    (hrecv : ∀ c ∈ ls₀.state.recv,
      PphSafeMemo interp S g pts c.ratchetKey ∧ PphSafeMemo interp S g pts c.chainKey)
    (hlast : ls₀.state.recv.getLast? = some cLast)
    (hrIdx : 1 ≤ cLast.rIdx) :
    PphSafeMemo interp S g pts (DY.Comparse.serialize ls) := by
  have hrecv_eq : ls.state.recv = ls₀.state.recv := congrArg (·.recv) hdr
  have hanchor : Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.stateAnchorPair ls =
      (cLast.chainKey, Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.recvTailTerm cLast) := by
    unfold Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.stateAnchorPair
    rw [hrecv_eq, hlast]
  obtain ⟨htail_sm, pfx_tail, htail_sfx⟩ := pphSafeMemo_recvTail (interp := interp) (S := S) (g := g) (pts := pts) hrIdx
  have hck_sm : PphSafeMemo interp S g pts cLast.chainKey :=
    (hrecv cLast (mem_of_getLast? hlast)).2
  intro x hx
  rcases Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.serialize_localTR_memo interp S g ls hx with
    ⟨u, hu, hmx⟩ | ⟨hnai, pfx_sp, hsp⟩
  · have hu_sm : PphSafeMemo interp S g pts u := by
      unfold Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.trStateProxyRoots at hu
      rw [hanchor, hpart] at hu
      dsimp only at hu
      have hpeer : ls.state.peer = ls₀.state.peer := congrArg (·.peer) hdr
      have hmyIk : ls.state.myIk = ls₀.state.myIk := congrArg (·.myIk) hdr
      have hpeerIk : ls.state.peerIk = ls₀.state.peerIk := congrArg (·.peerIk) hdr
      have hrk : ls.state.rk = ls₀.state.rk := congrArg (·.rk) hdr
      have hdhs : ls.state.dhs = ls₀.state.dhs := congrArg (·.dhs) hdr
      have hcks : ls.state.cks = ls₀.state.cks := congrArg (·.cks) hdr
      have hsid : ls.state.sid = ls₀.state.sid := congrArg (·.sid) hdr
      rw [hpeer, hmyIk, hpeerIk, hrk, hdhs, hcks, hsid, hrecv_eq] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hu
      rcases hu with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
      · exact pphSafeMemo_bool_serialize true u h1
      · exact pphSafeMemo_bool_serialize false u h2
      · exact pphSafeMemo_slowString_party hp_party u h3
      · exact pphSafeMemo_slowString_party hp_peer u h4
      · rcases h5 with rfl | rfl | rfl | rfl | rfl <;> exact hcore _ (by simp)
      · exact pphSafeMemo_uint32_serialize ls.state.ns u h6
      · exact pphSafeMemo_uint32_serialize ls.state.pn u h7
      · subst h8; exact hcore _ (by simp)
      · exact pphSafeMemo_slowNat_serialize ls.state.rIdx u h9
      · rcases h10 with rfl | rfl | rfl | rfl
        · exact hspqr
        · exact pphSafeMemo_lit_short (ba := ByteArray.empty) (by decide)
        · exact hck_sm
        · exact htail_sm
      · obtain ⟨c, hc_mem, hc_u⟩ := h11
        rcases hc_u with ((rfl | rfl) | hidx) | hridx
        · exact (hrecv c hc_mem).1
        · exact (hrecv c hc_mem).2
        · exact pphSafeMemo_uint32_serialize c.index u hidx
        · exact pphSafeMemo_slowNat_serialize c.rIdx u hridx
    exact hu_sm x hmx
  · rw [hanchor] at hsp
    dsimp only at hsp
    refine Or.inr (Or.inl ⟨hnai, Or.inr ⟨pfx_sp ++ gamma interp S g cLast.chainKey ++ pfx_tail, ?_⟩⟩)
    rw [List.append_assoc, List.append_assoc, htail_sfx, hsp]

/-! ## 5. 157-Node Real-Primitive DAG Walk (`0..126` and `141..156`) -/

structure PphCleanHyp (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (pqpkT salt1T pqm1T salt2T pqm2T : DY.Bytes) : Prop where
  hc : ExternContractsHoldCli interp
  hReal : RealPrimsMatch interp
  hσ_0_32 : g.σ 0 32 = pphBytes 26
  hσ_5_32 : g.σ 5 32 = pphBytes 29
  hσ_10_32 : g.σ 10 32 = pphBytes 32
  hσ_11_64 : g.σ 11 64 = pphBytes 34
  hσ_16_64 : g.σ 16 64 = pphBytes 35
  hσ_17_64 : g.σ 17 64 = pphBytes 36
  hσ_22_32 : g.σ 22 32 = pphBytes 67
  hσ_23_32 : g.σ 23 32 = pphBytes 69
  hσ_24_32 : g.σ 24 32 = pphBytes 72
  hσ_32_32 : g.σ 32 32 = pphBytes 93
  hσ_32_64 : g.σ 32 64 = pphBytes 94
  hσ_39_32 : g.σ 39 32 = pphBytes 95
  hσ_39_64 : g.σ 39 64 = pphBytes 96
  hσ_pt1 : g.σ 31 32 = ev1.input
  hpt1_mem : randTerm 31 32 ∈ pts
  hσ_pt2 : g.σ 38 32 = ev2.input
  hpt2_mem : randTerm 38 32 ∈ pts
  haddr : ∀ w : DY.Bytes, g.addr w = cleanAddrBs
  hzero : PphOpaqueAt interp S g pts DY.Spqr.zeroKey 7
  hpqpk : PphOpaqueAt interp S g pts pqpkT 25
  hsalt1 : PphOpaqueAt interp S g pts salt1T 21
  hpqm1 : PphOpaqueAt interp S g pts pqm1T 22
  hsalt2 : PphOpaqueAt interp S g pts salt2T 23
  hpqm2 : PphOpaqueAt interp S g pts pqm2T 24

section PphNodes

variable {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
  {pts : List DY.Bytes} {pqpkT salt1T pqm1T salt2T pqm2T : DY.Bytes}

theorem pphN_0 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_0 0 :=
  pphTermAt_lit (ba := ByteArray.empty) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
theorem pphN_1 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_1 1 :=
  pphTermAt_lit (ba := ⟨#[0]⟩) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
theorem pphN_2 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_2 2 :=
  pphTermAt_lit (ba := ⟨#[1]⟩) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
theorem pphN_3 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_3 3 :=
  pphTermAt_lit (ba := ⟨#[2]⟩) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
theorem pphN_4 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_4 4 :=
  pphTermAt_lit (ba := ⟨#[3]⟩) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
theorem pphN_5 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_5 5 :=
  pphTermAt_lit (ba := ⟨#[5]⟩) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
theorem pphN_6 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_6 6 :=
  pphTermAt_lit (ba := ⟨Array.replicate 32 0xff⟩) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
theorem pphN_7 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_7 7 :=
  pphTermAt_lit (ba := ⟨Array.replicate 32 0⟩) (by decide) (pphOp_lit_eq rfl (by decide +kernel))
theorem pphN_8 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_8 8 :=
  pphTermAt_strLit (s := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024") (by decide) rfl (by decide +kernel)
theorem pphN_9 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_9 9 :=
  pphTermAt_strLit (s := "WhisperRatchet") (by decide) rfl (by decide +kernel)
theorem pphN_10 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_10 10 :=
  pphTermAt_strLit (s := "WhisperMessageKeys") (by decide) rfl (by decide +kernel)
theorem pphN_11 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_11 11 :=
  pphTermAt_strLit (s := "alice") (by decide) rfl (by decide +kernel)
theorem pphN_12 (_hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_12 12 :=
  pphTermAt_strLit (s := "bob") (by decide) rfl (by decide +kernel)
theorem pphN_13 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_13 13 :=
  pphTermAt_concat (by decide) rfl (pphN_9 hw) (pphN_2 hw)
theorem pphN_14 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_14 14 :=
  pphTermAt_concat (by decide) rfl (pphN_9 hw) (pphN_3 hw)
theorem pphN_15 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_15 15 :=
  pphTermAt_concat (by decide) rfl (pphN_10 hw) (pphN_2 hw)
theorem pphN_16 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_16 16 :=
  pphTermAt_concat (by decide) rfl (pphN_10 hw) (pphN_3 hw)
theorem pphN_17 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_17 17 :=
  pphTermAt_concat (by decide) rfl (pphN_10 hw) (pphN_4 hw)
theorem pphN_18 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_18 18 :=
  pphTermAt_concat (by decide) rfl (pphN_8 hw) (pphN_2 hw)
theorem pphN_19 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_19 19 :=
  pphTermAt_concat (by decide) rfl (pphN_8 hw) (pphN_3 hw)
theorem pphN_20 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_20 20 :=
  pphTermAt_concat (by decide) rfl (pphN_8 hw) (pphN_4 hw)
theorem pphN_21 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts (dagT_21 salt1T) 21 :=
  pphTermAt_of_opaqueAt (by decide) (pphOp_lit_eq rfl (by decide +kernel)) hw.hsalt1
theorem pphN_22 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts (dagT_22 pqm1T) 22 :=
  pphTermAt_of_opaqueAt (by decide) (pphOp_lit_eq rfl (by decide +kernel)) hw.hpqm1
theorem pphN_23 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts (dagT_23 salt2T) 23 :=
  pphTermAt_of_opaqueAt (by decide) (pphOp_lit_eq rfl (by decide +kernel)) hw.hsalt2
theorem pphN_24 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts (dagT_24 pqm2T) 24 :=
  pphTermAt_of_opaqueAt (by decide) (pphOp_lit_eq rfl (by decide +kernel)) hw.hpqm2
theorem pphN_25 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts (dagT_25 pqpkT) 25 :=
  pphTermAt_of_opaqueAt (by decide) (pphOp_lit_eq rfl (by decide +kernel)) hw.hpqpk
theorem pphN_zeroKey (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts DY.Spqr.zeroKey 7 :=
  pphTermAt_of_opaqueAt (by decide) (pphOp_lit_eq rfl (by decide +kernel)) hw.hzero

theorem pphN_26 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_26 26 :=
  pphTermAt_rand (by decide) rfl hw.hσ_0_32
theorem pphSh_26 : randTerm 0 32 = dagShape pphOp pphDagSize 26 := pphRandTerm_eq_dagShape (by decide) rfl
theorem pphN_27 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_27 27 :=
  pphTermAt_dhPk hw.hReal (by decide) rfl (pphN_26 hw)
theorem pphN_28 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_28 28 :=
  pphTermAt_concat (by decide) rfl (pphN_5 hw) (pphN_27 hw)
theorem pphN_29 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_29 29 :=
  pphTermAt_rand (by decide) rfl hw.hσ_5_32
theorem pphSh_29 : randTerm 5 32 = dagShape pphOp pphDagSize 29 := pphRandTerm_eq_dagShape (by decide) rfl
theorem pphN_30 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_30 30 :=
  pphTermAt_dhPk hw.hReal (by decide) rfl (pphN_29 hw)
theorem pphN_31 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_31 31 :=
  pphTermAt_concat (by decide) rfl (pphN_5 hw) (pphN_30 hw)
theorem pphN_32 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_32 32 :=
  pphTermAt_rand (by decide) rfl hw.hσ_10_32
theorem pphSh_32 : randTerm 10 32 = dagShape pphOp pphDagSize 32 := pphRandTerm_eq_dagShape (by decide) rfl
theorem pphN_33 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_33 33 :=
  pphTermAt_dhPk hw.hReal (by decide) rfl (pphN_32 hw)
theorem pphN_35 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_35 35 :=
  pphTermAt_rand (by decide) rfl hw.hσ_16_64

theorem pphN_45 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_45 45 :=
  pphTermAt_concat (id := 45) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 44) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 43) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 42) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 41) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 40) (by decide) rfl (pphN_1 hw) <|
  pphTermAt_concat (id := 39) (by decide) rfl (pphN_11 hw) <|
  pphTermAt_concat (id := 38) (by decide) rfl (pphN_1 hw) <|
  pphTermAt_concat (id := 37) (by decide) rfl (pphN_1 hw) (pphN_26 hw)

theorem pphN_52 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_52 52 :=
  pphTermAt_concat (id := 52) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 51) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 50) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 49) (by decide) rfl (pphN_1 hw) <|
  pphTermAt_concat (id := 48) (by decide) rfl (pphN_12 hw) <|
  pphTermAt_concat (id := 47) (by decide) rfl (pphN_1 hw) <|
  pphTermAt_concat (id := 46) (by decide) rfl (pphN_1 hw) (pphN_29 hw)

theorem pphN_59 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_59 59 :=
  pphTermAt_concat (id := 59) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 58) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 57) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 56) (by decide) rfl (pphN_1 hw) <|
  pphTermAt_concat (id := 55) (by decide) rfl (pphN_12 hw) <|
  pphTermAt_concat (id := 54) (by decide) rfl (pphN_1 hw) <|
  pphTermAt_concat (id := 53) (by decide) rfl (pphN_2 hw) (pphN_32 hw)

theorem pphN_66 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_66 66 :=
  pphTermAt_concat (id := 66) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 65) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 64) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 63) (by decide) rfl (pphN_1 hw) <|
  pphTermAt_concat (id := 62) (by decide) rfl (pphN_12 hw) <|
  pphTermAt_concat (id := 61) (by decide) rfl (pphN_2 hw) <|
  pphTermAt_concat (id := 60) (by decide) rfl (pphN_1 hw) (pphN_35 hw)

theorem pphN_67 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_67 67 :=
  pphTermAt_rand (by decide) rfl hw.hσ_22_32
theorem pphSh_67 : randTerm 22 32 = dagShape pphOp pphDagSize 67 := pphRandTerm_eq_dagShape (by decide) rfl
theorem pphN_68 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_68 68 :=
  pphTermAt_dhPk hw.hReal (by decide) rfl (pphN_67 hw)
theorem pphN_69 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_69 69 :=
  pphTermAt_rand (by decide) rfl hw.hσ_23_32
theorem pphN_70 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts (dagT_70 pqpkT) 70 :=
  (pphTermAt_kemEncap hw.hReal (id1 := 70) (id2 := 71) (by decide) rfl (by decide) rfl (pphN_25 hw) (pphN_69 hw)).1
theorem pphN_71 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts (dagT_71 pqpkT) 71 :=
  (pphTermAt_kemEncap hw.hReal (id1 := 70) (id2 := 71) (by decide) rfl (by decide) rfl (pphN_25 hw) (pphN_69 hw)).2
theorem pphN_72 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_72 72 :=
  pphTermAt_rand (by decide) rfl hw.hσ_24_32
theorem pphSh_72 : randTerm 24 32 = dagShape pphOp pphDagSize 72 := pphRandTerm_eq_dagShape (by decide) rfl
theorem pphN_73 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_73 73 :=
  pphTermAt_dhPk hw.hReal (by decide) rfl (pphN_72 hw)
theorem pphN_74 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_74 74 :=
  pphTermAt_dh hw.hc hw.hReal (by decide) rfl rfl rfl pphSh_32 pphSh_26 (pphN_32 hw) (pphN_33 hw) (pphN_26 hw) (pphN_27 hw)
theorem pphN_75_symm (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts (DY.DiffieHellman.dh dagT_30 dagT_67) 75 :=
  pphTermAt_dh_symm hw.hc hw.hReal (by decide) rfl rfl rfl pphSh_67 pphSh_29 (pphN_67 hw) (pphN_68 hw) (pphN_29 hw) (pphN_30 hw)
theorem pphN_76_symm (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts (DY.DiffieHellman.dh dagT_33 dagT_67) 76 :=
  pphTermAt_dh_symm hw.hc hw.hReal (by decide) rfl rfl rfl pphSh_67 pphSh_32 (pphN_67 hw) (pphN_68 hw) (pphN_32 hw) (pphN_33 hw)
theorem pphN_87_symm (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts (DY.DiffieHellman.dh dagT_33 dagT_72) 87 :=
  pphTermAt_dh_symm hw.hc hw.hReal (by decide) rfl rfl rfl pphSh_72 pphSh_32 (pphN_72 hw) (pphN_73 hw) (pphN_32 hw) (pphN_33 hw)
theorem pphN_93 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_93 93 :=
  pphTermAt_rand (by decide) rfl hw.hσ_32_32
theorem pphN_94 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_94 94 :=
  pphTermAt_rand (by decide) rfl hw.hσ_32_64
theorem pphN_95 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_95 95 :=
  pphTermAt_rand (by decide) rfl hw.hσ_39_32
theorem pphN_96 (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) : PphTermAt interp S g pts dagT_96 96 :=
  pphTermAt_rand (by decide) rfl hw.hσ_39_64

end PphNodes

theorem pphTermAt_oClean {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {salt1T pqm1T salt2T pqm2T : DY.Bytes}
    (hw : PphCleanHyp interp S g pts pqpkBClean salt1T pqm1T salt2T pqm2T) :
    PphTermAt interp S g pts oClean.ek 68 ∧
    PphTermAt interp S g pts oClean.ct 70 ∧
    PphTermAt interp S g pts oClean.keys.rk 82 ∧
    PphTermAt interp S g pts oClean.keys.ck 84 ∧
    PphTermAt interp S g pts oClean.keys.pqr 86 := by
  have hlen := setupTrace_r0_len
  unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement
  dsimp only
  rw [hlen]
  have hdh1 : PphTermAt interp S g pts (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean) 74 := by
    rw [agree_dhPk]; exact pphN_74 hw
  have hdh2 : PphTermAt interp S g pts (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32)) 75 := by
    rw [agree_dhPk]; exact pphN_75_symm hw
  have hdh3 : PphTermAt interp S g pts (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) 76 := by
    rw [agree_dhPk]; exact pphN_76_symm hw
  have hss : PphTermAt interp S g pts (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 71 := pphN_71 hw
  have hc3 := pphTermAt_concat (id := 77) (by decide) rfl hdh3 hss
  have hc2 := pphTermAt_concat (id := 78) (by decide) rfl hdh2 hc3
  have hc1 := pphTermAt_concat (id := 79) (by decide) rfl hdh1 hc2
  have hikm : PphTermAt interp S g pts
      (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
        (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32))
        (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32))
        none
        (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2) 80 :=
    pphTermAt_concat (id := 80) (by decide) rfl (pphN_6 hw) hc1
  have hprk := pphTermAt_kdf hw.hReal (id := 81) (by decide) rfl (pphN_7 hw) hikm
  have hb1 := pphTermAt_kdf hw.hReal (id := 82) (by decide) rfl hprk (pphN_18 hw)
  have hkc2 := pphTermAt_concat (id := 83) (by decide) rfl hb1 (pphN_19 hw)
  have hb2 := pphTermAt_kdf hw.hReal (id := 84) (by decide) rfl hprk hkc2
  have hkc3 := pphTermAt_concat (id := 85) (by decide) rfl hb2 (pphN_20 hw)
  have hb3 := pphTermAt_kdf hw.hReal (id := 86) (by decide) rfl hprk hkc3
  exact ⟨pphN_68 hw, pphN_70 hw, hb1, hb2, hb3⟩

theorem pphSafeMemo_coinsClean {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {pqpkT salt1T pqm1T salt2T pqm2T : DY.Bytes}
    (hw : PphCleanHyp interp S g pts pqpkT salt1T pqm1T salt2T pqm2T) :
    (∀ cl1, (cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64) → PphSafeMemo interp S g pts (coins1Clean cl1)) ∧
    (∀ cl2, (cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) → PphSafeMemo interp S g pts (coins2Clean cl2)) := by
  refine ⟨?_, ?_⟩
  · rintro cl1 (rfl | rfl | rfl)
    · exact pphSafeMemo_randTerm_zero 32
    · exact (pphN_93 hw).safeMemo
    · exact (pphN_94 hw).safeMemo
  · rintro cl2 (rfl | rfl | rfl)
    · exact pphSafeMemo_randTerm_zero 39
    · exact (pphN_95 hw).safeMemo
    · exact (pphN_96 hw).safeMemo

theorem pphTermAt_aliceRatchetAndMsgs {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {cl1 cl2 : Nat}
    (hw : PphCleanHyp interp S g pts pqpkBClean (salt1Clean cl1) (pqm1Clean cl1)
      (salt2Clean cl1 cl2) (pqm2Clean cl1 cl2)) :
    PphTermAt interp S g pts stA0Clean.rk 89 ∧
    PphTermAt interp S g pts stA0Clean.dhs 72 ∧
    PphTermAt interp S g pts stA0Clean.cks 91 ∧
    PphTermAt interp S g pts stA0Clean.sid 92 ∧
    PphTermAt interp S g pts (stA1Clean cl1).cks 98 ∧
    PphTermAt interp S g pts (m1Clean cl1) 111 ∧
    PphTermAt interp S g pts (stA2Clean cl1 cl2).cks 113 ∧
    PphTermAt interp S g pts (m2Clean cl1 cl2) 126 := by
  obtain ⟨_, _, hrk0, _, _⟩ := pphTermAt_oClean hw
  have hlen := setupTrace_r0_len
  have hdhsA : PphTermAt interp S g pts stA0Clean.dhs 72 := by
    unfold stA0Clean localAliceStartState; dsimp only; rw [hlen]; exact pphN_72 hw
  have hdhsPk : PphTermAt interp S g pts (DY.DiffieHellman.dhPk stA0Clean.dhs) 73 := by
    unfold stA0Clean localAliceStartState; dsimp only; rw [hlen]; exact pphN_73 hw
  have hdhInit : PphTermAt interp S g pts (DY.Libsignal.PQXDH.agree oClean.spk stA0Clean.dhs) 87 := by
    unfold stA0Clean localAliceStartState oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut
    dsimp only; rw [hlen, agree_dhPk]; exact pphN_87_symm hw
  have hprk0 := pphTermAt_kdf hw.hReal (id := 88) (by decide) rfl hrk0 hdhInit
  have hrkA0 : PphTermAt interp S g pts stA0Clean.rk 89 :=
    pphTermAt_kdf hw.hReal (id := 89) (by decide) rfl hprk0 (pphN_13 hw)
  have hc2_0 := pphTermAt_concat (id := 90) (by decide) rfl hrkA0 (pphN_14 hw)
  have hcks0 : PphTermAt interp S g pts stA0Clean.cks 91 :=
    pphTermAt_kdf hw.hReal (id := 91) (by decide) rfl hprk0 hc2_0
  have hsid0 : PphTermAt interp S g pts stA0Clean.sid 92 :=
    pphTermAt_concat (id := 92) (by decide) rfl hdhsPk hrk0
  have hseed1 : PphTermAt interp S g pts (kdfCk stA0Clean.cks).2 97 :=
    pphTermAt_kdf hw.hReal (id := 97) (by decide) rfl hcks0 (pphN_2 hw)
  have hcks1 : PphTermAt interp S g pts (stA1Clean cl1).cks 98 :=
    pphTermAt_kdf hw.hReal (id := 98) (by decide) rfl hcks0 (pphN_3 hw)
  obtain ⟨tck1, tmk1, tiv1⟩ := pphTermAt_trMsgKeys hw.hReal
    (prk_id := 99) (ck_id := 100) (c2_id := 101) (mk_id := 102) (c3_id := 103) (iv_id := 104)
    (pphN_15 hw) (pphN_16 hw) (pphN_17 hw)
    ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
    ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
    (pphN_21 hw) hseed1
  have hct1 := pphTermAt_symEncPt hw.hReal (id := 105) (by decide)
    (congrArg (DagOp.symEncPt 100 104 31) (by decide +kernel) : pphOp 105 = .symEncPt 100 104 31 ev1.input)
    tck1 tiv1 hw.hpt1_mem hw.hσ_pt1 (by decide +kernel)
  have hwire1 := pphTermAt_trWire (id := 106) (by decide)
    (congrArg (DagOp.trWire messageVersion 73 0 0 105 22) (by decide +kernel) :
      pphOp 106 = .trWire messageVersion 73 0 0 105 22 cleanAddrBs)
    hdhsPk hct1 (pphN_22 hw) (hw.haddr _)
  have hmac1 := pphTermAt_computeMac hw.hReal
    (c1_id := 107) (c2_id := 108) (h_id := 109) (t_id := 110)
    ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
    tmk1 (pphN_28 hw) (pphN_31 hw) hwire1
  have hm1 : PphTermAt interp S g pts (m1Clean cl1) 111 :=
    pphTermAt_concat (id := 111) (by decide) rfl hwire1 hmac1
  have hseed2 : PphTermAt interp S g pts (kdfCk (stA1Clean cl1).cks).2 112 :=
    pphTermAt_kdf hw.hReal (id := 112) (by decide) rfl hcks1 (pphN_2 hw)
  have hcks2 : PphTermAt interp S g pts (stA2Clean cl1 cl2).cks 113 :=
    pphTermAt_kdf hw.hReal (id := 113) (by decide) rfl hcks1 (pphN_3 hw)
  obtain ⟨tck2, tmk2, tiv2⟩ := pphTermAt_trMsgKeys hw.hReal
    (prk_id := 114) (ck_id := 115) (c2_id := 116) (mk_id := 117) (c3_id := 118) (iv_id := 119)
    (pphN_15 hw) (pphN_16 hw) (pphN_17 hw)
    ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
    ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
    (pphN_23 hw) hseed2
  have hct2 := pphTermAt_symEncPt hw.hReal (id := 120) (by decide)
    (congrArg (DagOp.symEncPt 115 119 38) (by decide +kernel) : pphOp 120 = .symEncPt 115 119 38 ev2.input)
    tck2 tiv2 hw.hpt2_mem hw.hσ_pt2 (by decide +kernel)
  have hwire2 := pphTermAt_trWire (id := 121) (by decide)
    (congrArg (DagOp.trWire messageVersion 73 1 0 120 24) (by decide +kernel) :
      pphOp 121 = .trWire messageVersion 73 1 0 120 24 cleanAddrBs)
    hdhsPk hct2 (pphN_24 hw) (hw.haddr _)
  have hmac2 := pphTermAt_computeMac hw.hReal
    (c1_id := 122) (c2_id := 123) (h_id := 124) (t_id := 125)
    ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
    tmk2 (pphN_28 hw) (pphN_31 hw) hwire2
  have hm2 : PphTermAt interp S g pts (m2Clean cl1 cl2) 126 :=
    pphTermAt_concat (id := 126) (by decide) rfl hwire2 hmac2
  exact ⟨hrkA0, hdhsA, hcks0, hsid0, hcks1, hm1, hcks2, hm2⟩

theorem pphSafeMemo_aliceStates {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {cl1 cl2 : Nat}
    (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64)
    (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64)
    (hw : PphCleanHyp interp S g pts pqpkBClean (salt1Clean cl1) (pqm1Clean cl1)
      (salt2Clean cl1 cl2) (pqm2Clean cl1 cl2)) :
    PphSafeMemo interp S g pts (DY.Comparse.serialize (⟨"alice", stA0Clean⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    PphSafeMemo interp S g pts (DY.Comparse.serialize (⟨"alice", stA1Clean cl1⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    PphSafeMemo interp S g pts (DY.Comparse.serialize (⟨"alice", stA2Clean cl1 cl2⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  obtain ⟨_, _, _, hck0, hpqr0⟩ := pphTermAt_oClean hw
  obtain ⟨hrkA0, hdhsA, hcks0, hsid0, hcks1, _, hcks2, _⟩ := pphTermAt_aliceRatchetAndMsgs hw
  obtain ⟨hc1_safe, hc2_safe⟩ := pphSafeMemo_coinsClean hw
  have hspqr0 : PphSafeMemo interp S g pts stA0Clean.spqr :=
    pphSafeMemo_spqrInit hpqr0.safeMemo (pphSafeMemo_lit_short (by decide))
  have hspqr1 : PphSafeMemo interp S g pts (stA1Clean cl1).spqr :=
    (pphSafeMemo_spqrSend hspqr0 (hc1_safe cl1 hcl1)).1
  have hspqr2 : PphSafeMemo interp S g pts (stA2Clean cl1 cl2).spqr :=
    (pphSafeMemo_spqrSend hspqr1 (hc2_safe cl2 hcl2)).1
  have hmyIk : PphSafeMemo interp S g pts stA0Clean.myIk := (pphN_28 hw).safeMemo
  have hpeerIk : PphSafeMemo interp S g pts stA0Clean.peerIk := (pphN_31 hw).safeMemo
  have hspkPk : PphSafeMemo interp S g pts oClean.spk := (pphN_33 hw).safeMemo
  have hs0 : PphSafeMemo interp S g pts (DY.Comparse.serialize (⟨"alice", stA0Clean⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    refine pphSafeMemo_trState_of_dr (ls₀ := ⟨"alice", stA0Clean⟩)
      (cLast := { ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr rfl) hspqr0 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmyIk
      · exact hpeerIk
      · exact hrkA0.safeMemo
      · exact hdhsA.safeMemo
      · exact hcks0.safeMemo
      · exact hsid0.safeMemo
    · intro c hc; simp only [stA0Clean, localAliceStartState, List.mem_singleton] at hc
      subst hc; exact ⟨hspkPk, hck0.safeMemo⟩
  have hs1 : PphSafeMemo interp S g pts (DY.Comparse.serialize (⟨"alice", stA1Clean cl1⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    refine pphSafeMemo_trState_of_dr (ls₀ := ⟨"alice", stA1Clean cl1⟩)
      (cLast := { ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr rfl) hspqr1 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmyIk
      · exact hpeerIk
      · exact hrkA0.safeMemo
      · exact hdhsA.safeMemo
      · exact hcks1.safeMemo
      · exact hsid0.safeMemo
    · intro c hc; simp only [stA1Clean, localEncState, stA0Clean, localAliceStartState, List.mem_singleton] at hc
      subst hc; exact ⟨hspkPk, hck0.safeMemo⟩
  have hs2 : PphSafeMemo interp S g pts (DY.Comparse.serialize (⟨"alice", stA2Clean cl1 cl2⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    refine pphSafeMemo_trState_of_dr (ls₀ := ⟨"alice", stA2Clean cl1 cl2⟩)
      (cLast := { ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr rfl) hspqr2 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmyIk
      · exact hpeerIk
      · exact hrkA0.safeMemo
      · exact hdhsA.safeMemo
      · exact hcks2.safeMemo
      · exact hsid0.safeMemo
    · intro c hc; simp only [stA2Clean, stA1Clean, localEncState, stA0Clean, localAliceStartState, List.mem_singleton] at hc
      subst hc; exact ⟨hspkPk, hck0.safeMemo⟩
  exact ⟨hs0, hs1, hs2⟩

theorem pphSafeMemo_storedSecrets_tr3Clean {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {cl1 cl2 : Nat}
    (hw : PphCleanHyp interp S g pts pqpkBClean (salt1Clean cl1) (pqm1Clean cl1)
      (salt2Clean cl1 cl2) (pqm2Clean cl1 cl2)) :
    ∀ u ∈ storedSecrets (tr3Clean cl1 cl2), PphSafeMemo interp S g pts u := by
  rw [storedSecrets_tr3Clean_eq]
  obtain ⟨baF, _, hbaF, hserF⟩ := bool_serialize_singleton_head false
  obtain ⟨baT, _, hbaT, hserT⟩ := bool_serialize_singleton_head true
  subst hbaF; subst hbaT
  have h1 : DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := ikASkClean }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) = dagT_45 := by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "alice".utf8ByteSize = 5 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    rfl
  have h2 : DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := ikBSkClean }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) = dagT_52 := by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    rfl
  have h3 : DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := spkBSkClean }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) = dagT_59 := by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    rfl
  have h4 : DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := pqskBClean }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) = dagT_66 := by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    rfl
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · rw [h1]; exact (pphN_45 hw).safeMemo
  · rw [h2]; exact (pphN_52 hw).safeMemo
  · rw [h3]; exact (pphN_59 hw).safeMemo
  · rw [h4]; exact (pphN_66 hw).safeMemo

theorem bobTrials_r0_c2_eq {tr : ExecTrace} {cl1 cl2 : Nat} :
    ∃ b : Bool,
      bobTrials r0 tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean cl1 cl2⟩ (msg2Clean cl1 cl2) =
        if b then
          []
        else
          [{ peerIk := stA0Clean.myIk,
             myIk := stA0Clean.peerIk,
             extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                       stA0Clean.cks, (stA2Clean cl1 cl2).cks,
                       (kdfCk stA0Clean.cks).2],
             ownSalts := [DY.Spqr.spqrChainKey oClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 2)],
             seed? := some (kdfCk (stA1Clean cl1).cks).2 }] := by
  have hp_pre : p_c2.preKeyId = none := by decide
  have hikA : r0.ikAPubTerm = ikAPkClean := by unfold ProtocolSetup.ikAPubTerm; simp [setupPublic, setupSent_r0_eq]
  have hikBPub : r0.ikBPubTerm = ikBPkClean := by unfold ProtocolSetup.ikBPubTerm; simp [setupPublic, setupSent_r0_eq]
  have hikBSec : r0.ikBSecTerm = ikBSkClean := by unfold ProtocolSetup.ikBSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hspkSec : r0.spkSecTerm = spkBSkClean := by unfold ProtocolSetup.spkSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hpqskSec : r0.pqskSecTerm = pqskBClean := by unfold ProtocolSetup.pqskSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hkeys :
      (let ss := (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqskBClean oClean.ct)).getD
        (DY.PQKem.kemRejKey pqskBClean oClean.ct)
       DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
         (DY.Libsignal.PQXDH.agree ikAPkClean spkBSkClean)
         (DY.Libsignal.PQXDH.agree oClean.ek ikBSkClean)
         (DY.Libsignal.PQXDH.agree oClean.ek spkBSkClean)
         none ss)) = oClean.keys := by
    have hba := Symbolic.Proofs.Tests.Shared.Composed.Runs.bobAgreement_honest
      ikASkClean (randTerm 22 32) ikBSkClean spkBSkClean pqskBClean (randTerm 23 32)
    have hlen := setupTrace_r0_len
    unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut; dsimp only; rw [hlen]
    unfold DY.Libsignal.PQXDH.bobAgreement at hba
    exact Option.some.inj hba
  have hcc :
      (DY.Libsignal.TripleRatchet.createChain oClean.keys.rk (msg2Clean cl1 cl2).ratchetKey spkBSkClean).2 =
        stA0Clean.cks := by
    change (DY.Libsignal.TripleRatchet.createChain oClean.keys.rk
      (DY.DiffieHellman.dhPk stA0Clean.dhs) spkBSkClean).2 = stA0Clean.cks
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm]
    rfl
  have hrecv :
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit oClean.keys.pqr spqrB2A)
        (msg2Clean cl1 cl2).pqRatchet 2 =
      some (({ st := DY.Spqr.spqrInit oClean.keys.pqr spqrB2A,
               msg := (msg2Clean cl1 cl2).pqRatchet } : DY.Spqr.RecvState.SubF DY.Bytes).pack,
            DY.Spqr.spqrChainKey oClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 2)) := by
    unfold DY.Spqr.spqrRecv DY.Spqr.spqrInit
    have hne0 : (2 : UInt32) ≠ 0 := by decide
    have hnep : ¬ DY.Spqr.spqrEmptyMsg (msg2Clean cl1 cl2).pqRatchet = true := by
      unfold DY.Spqr.spqrEmptyMsg msg2Clean Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig
        DY.Spqr.spqrSend
      simp only [DY.Literal.bytesToLiteral]
      rw [DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF]
      decide
    simp only [hne0, hnep, ↓reduceIte, DY.BytesView.view_pack]
    have hdir? : DY.Spqr.spqrParamsDir? spqrB2A = some .b2a := by
      unfold spqrB2A DY.Spqr.encodeSpqrDirectionParams DY.Spqr.spqrParamsDir?
      rw [DY.Literal.bytesToLiteral_literalToBytes]
      simp [DY.Spqr.Direction.toByte]
    rw [hdir?]
    rfl
  unfold bobTrials
  rw [hp_pre, hikA, hikBPub, hikBSec, hspkSec, hpqskSec]
  dsimp only [Option.map]
  split
  · exact ⟨true, rfl⟩
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hkeys, hcc]
    have hcnt : (msg2Clean cl1 cl2).counter = 1 := rfl
    have hidx : preKeySpqrIndex p_c2 = 2 := by decide +kernel
    rw [hcnt, hidx, hrecv]
    rfl

theorem pphSafeMemo_bobTrials_c2 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {cl1 cl2 : Nat} {tr : ExecTrace}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (hw : PphCleanHyp interp S g pts pqpkBClean (salt1Clean cl1) (pqm1Clean cl1)
      (salt2Clean cl1 cl2) (pqm2Clean cl1 cl2)) :
    let x : PreKeyRep := ⟨oClean.ek, oClean.ct, m2Clean cl1 cl2⟩
    let msg := msg2Clean cl1 cl2
    let salts := [DY.Spqr.zeroKey, salt1Clean cl1, salt2Clean cl1 cl2]
    ∀ t ∈ (bobTrials r tr p_c2 x msg).flatMap (trialTerms salts msg),
      PphSafeMemo interp S g pts t := by
  dsimp only
  obtain ⟨b, hb_eq⟩ := bobTrials_r0_c2_eq (tr := tr) (cl1 := cl1) (cl2 := cl2)
  rw [bobTrials_eq_of_parties ha hb hopk tr _ _ _ (by decide), hb_eq]
  cases b with
  | true =>
    intro t ht; simp at ht
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, _, hrk0, hck0, hpqr0⟩ := pphTermAt_oClean hw
    obtain ⟨_, _, hcks0, _, hcks1, _, hcks2, _⟩ := pphTermAt_aliceRatchetAndMsgs hw
    have hdhsPk : PphTermAt interp S g pts (msg2Clean cl1 cl2).ratchetKey 73 := by
      change PphTermAt interp S g pts (DY.DiffieHellman.dhPk stA0Clean.dhs) 73
      unfold stA0Clean localAliceStartState; dsimp only; rw [setupTrace_r0_len]
      exact pphN_73 hw
    have hseed2 : PphTermAt interp S g pts (kdfCk (stA1Clean cl1).cks).2 112 :=
      pphTermAt_kdf hw.hReal (id := 112) (by decide) rfl hcks1 (pphN_2 hw)
    obtain ⟨tck2, tmk2, tiv2⟩ := pphTermAt_trMsgKeys hw.hReal
      (prk_id := 114) (ck_id := 115) (c2_id := 116) (mk_id := 117) (c3_id := 118) (iv_id := 119)
      (pphN_15 hw) (pphN_16 hw) (pphN_17 hw)
      ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
      ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
      (pphN_23 hw) hseed2
    have hct2 := pphTermAt_symEncPt hw.hReal (id := 120) (by decide)
      (congrArg (DagOp.symEncPt 115 119 38) (by decide +kernel) : pphOp 120 = .symEncPt 115 119 38 ev2.input)
      tck2 tiv2 hw.hpt2_mem hw.hσ_pt2 (by decide +kernel)
    have hwire2 : PphTermAt interp S g pts (msg2Clean cl1 cl2).wire 121 :=
      pphTermAt_trWire (id := 121) (by decide)
        (congrArg (DagOp.trWire messageVersion 73 1 0 120 24) (by decide +kernel) :
          pphOp 121 = .trWire messageVersion 73 1 0 120 24 cleanAddrBs)
        hdhsPk hct2 (pphN_24 hw) (hw.haddr _)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    intro t ht
    refine pphSafeMemo_trialTerms ?_ hct2.safeMemo ?_ t ht
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrk0.safeMemo
      · exact hck0.safeMemo
      · exact hpqr0.safeMemo
      · exact hcks0.safeMemo
      · exact hcks2.safeMemo
      · exact (pphTermAt_kdf hw.hReal (id := 97) (by decide) rfl hcks0 (pphN_2 hw)).safeMemo
    · intro seed hseed salt hsalt
      injection hseed with hseed_eq; subst hseed_eq
      have hmyIk : PphTermAt interp S g pts stA0Clean.myIk 28 := pphN_28 hw
      have hpeerIk : PphTermAt interp S g pts stA0Clean.peerIk 31 := pphN_31 hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
      rcases hsalt with rfl | rfl | rfl
      · obtain ⟨tck, tmk, tiv⟩ := pphTermAt_trMsgKeys hw.hReal
          (prk_id := 141) (ck_id := 142) (c2_id := 143) (mk_id := 144) (c3_id := 145) (iv_id := 146)
          (pphN_15 hw) (pphN_16 hw) (pphN_17 hw)
          ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
          ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
          (pphN_zeroKey hw) hseed2
        have tmac := pphTermAt_computeMac hw.hReal
          (c1_id := 122) (c2_id := 123) (h_id := 147) (t_id := 148)
          ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
          tmk hmyIk hpeerIk hwire2
        exact ⟨tck.safeMemo, tmk.safeMemo, tiv.safeMemo, tmac.safeMemo⟩
      · obtain ⟨tck, tmk, tiv⟩ := pphTermAt_trMsgKeys hw.hReal
          (prk_id := 149) (ck_id := 150) (c2_id := 151) (mk_id := 152) (c3_id := 153) (iv_id := 154)
          (pphN_15 hw) (pphN_16 hw) (pphN_17 hw)
          ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
          ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
          (pphN_21 hw) hseed2
        have tmac := pphTermAt_computeMac hw.hReal
          (c1_id := 122) (c2_id := 123) (h_id := 155) (t_id := 156)
          ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
          tmk hmyIk hpeerIk hwire2
        exact ⟨tck.safeMemo, tmk.safeMemo, tiv.safeMemo, tmac.safeMemo⟩
      · have tmac := pphTermAt_computeMac hw.hReal
          (c1_id := 122) (c2_id := 123) (h_id := 124) (t_id := 125)
          ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
          tmk2 hmyIk hpeerIk hwire2
        exact ⟨tck2.safeMemo, tmk2.safeMemo, tiv2.safeMemo, tmac.safeMemo⟩

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
