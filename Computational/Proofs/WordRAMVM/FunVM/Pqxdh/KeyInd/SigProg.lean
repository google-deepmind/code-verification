/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveConstants -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Game
public import Computational.Specifications.Pqxdh.Security.AbstractInSec

/-!
# Pure `FunVM` Program for PQXDH `KeyInd` One-Key `GapSigEufCma` Reduction

VM-state-free `FunVM` specification of the 1-stage `GapSigEufCma` reduction
`sigReductionKeyInd1KeyActiveAt`:
* Uniform 20-field `FVal.tuple` state with the single AVL RO tree at index `9` (`sigAvlIdx`) and
  all other 19 fields `FValSmall`.
* Reuses `avlFns 0` (`0..4`), `primSigDdhCryptoFns 5` (`5..35`), and `ShcrProg`'s shared lookup,
  KOSK, and partner helpers (`36..47`) verbatim at their exact `ShcrProg` IDs.
* Three 1-stage entry functions (`sigInitFn`, `sigHandleFn`, `sigFinishFn`) with guarded DDH
  queries (`guardDdhOracleFn`) and shadow-AVL split random-oracle lookup.
* Zero-`omega` static well-formedness (`sigFProg_wf`), constant AST size (`sigFProg_size`),
  `nLocals`/`body.size` bounds, and `Fits w` preconditions under `RAMWidthOK`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg

public section

open MainSecurity (Fits RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (F_X25519 QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (pqxdhAddrBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FFunc FProg FStmt FVar listVarBound)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (HasAvlFns avlFns avlFns_wf_of_hasAvlFns
  avlGetId avlInsertId avlMaxLocals)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (idCheckBundleSigs idEncodeEC idEncodeKEM
  idPrimIsCanonical idPrimKemDecaps idPrimKemEncaps idPrimPow8 idPrimSigSign idPrimSigVerify
  idPrimX25519 idPrimX25519Base idSampleDRKey96 idSampleKemKeyGen seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (PrimSigDdhInstalled
  idGuardDdhOracle idSigSignOracle primSigDdhCryptoFns primSigDdhCryptoFnsCount
  primSigDdhCryptoFns_size primSigDdhCryptoFns_wf_in)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId
  findHonestPrinFn findOpkByKeyFn findPartnerFn findPrinByIdFn findSpkByKeyFn
  fits_qTotal_succ_of_ramWidthOK hasBytesFn hasSeenKyberFn hasTripleFn idFindHonestPrin
  idFindOpkByKey idFindPartner idFindSpkByKey idHasBytes idHasSeenKyber idHasTriple idIsAdvReg
  idIsGameOpk idIsGameSpk idKoskBundleOk idSessionPartner isAdvRegFn isGameOpkFn isGameSpkFn
  koskBundleOkFn mkRespNone revListFn sessionPartnerFn sidEqFn)

/-! ## 1. Function IDs & Parameter Clamping -/

@[expose] def sigStateArity : Nat := 20
@[expose] def sigAvlIdx : Nat := 9

@[expose] def idSigSign : Nat := cryptoBaseId + idSigSignOracle
@[expose] def idSigGuardDdh : Nat := cryptoBaseId + idGuardDdhOracle

@[expose] def idSigRevList : Nat := 48
@[expose] def idSigSidEq : Nat := 49
@[expose] def idSigFindPrinById : Nat := 50
@[expose] def idSigFindSessBySid : Nat := 51
@[expose] def idSigMapCorruptPrin : Nat := 52
@[expose] def idSigMapConsumeOpk : Nat := 53
@[expose] def idSigMapMarkSess : Nat := 54
@[expose] def idSigLookupSpkSk : Nat := 55
@[expose] def idSigSpkMinted : Nat := 56
@[expose] def idSigMkSecretPos : Nat := 57
@[expose] def idSigMkPairPos : Nat := 58
@[expose] def idSigComputePos : Nat := 59
@[expose] def idSigDdhEq : Nat := 60
@[expose] def idSigFgEntryMatches : Nat := 61
@[expose] def idSigFgPatchOnline : Nat := 62
@[expose] def idSigExtractForgery : Nat := 63
@[expose] def idSigHandleInitPrin : Nat := 64
@[expose] def idSigHandleCorruptIK : Nat := 65
@[expose] def idSigHandleGenSPK : Nat := 66
@[expose] def idSigHandleGenOPK : Nat := 67
@[expose] def idSigInitiateFinish : Nat := 68
@[expose] def idSigHandleInitiate : Nat := 69
@[expose] def idSigAcceptFinish : Nat := 70
@[expose] def idSigHandleAccept : Nat := 71
@[expose] def idSigHandleTestSess : Nat := 72
@[expose] def idSigHandleRevealSess : Nat := 73
@[expose] def idSigHandleRegisterKey : Nat := 74
@[expose] def idSigHandleRevealSpkSk : Nat := 75
@[expose] def idSigHandleRoQuery : Nat := 76
@[expose] def idSigInit : Nat := 77
@[expose] def idSigHandle : Nat := 78
@[expose] def idSigFinish : Nat := 79
@[expose] def sigFProgCount : Nat := 80

/-- Clamped target principal creation ordinal `min targetOrd (b.q_total + 1)`. -/
@[expose] def effTargetOrd (targetOrd : Nat) (b : QueryBudget) : Nat :=
  min targetOrd (b.q_total + 1)

theorem effTargetOrd_le (targetOrd : Nat) (b : QueryBudget) :
    effTargetOrd targetOrd b ≤ b.q_total + 1 := Nat.min_le_right _ _

theorem activeSigBudget_le_qTotal (S : Setup) (b : QueryBudget) :
    activeSigBudget S b ≤ b.q_total := Nat.min_le_left _ _

/-! ## 2. Pure & Crypto Helpers (`51..63`) -/

/-- Find a session entry in `xs` matching `sid` (calls `idSigSidEq`). -/
@[expose] def sigFindSessBySidFn : FFunc := ⟨2, 8, seqList [
  .mov 2 0, .constUnit 7, .mkTag 0 0 7, .isNil 3 2, .boolNot 3 3,
  .whileTrue 3 (seqList [
    .head 4 2, .tail 2 2, .getField 5 4 0, .call 6 idSigSidEq [5, 1],
    .ifTrue 6 (seqList [.mkTag 0 1 4, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3]) ]) ]⟩

/-- Mark principal `u` as corrupted in `principals` (calls `idSigRevList`). -/
@[expose] def sigMapCorruptPrinFn : FFunc := ⟨2, 9, seqList [
  .mov 2 0, .mkNil 3, .isNil 4 2, .boolNot 4 4,
  .whileTrue 4 (seqList [
    .head 5 2, .tail 2 2, .getField 6 5 0, .natOp 7 .eq 6 1,
    .ifTrue 7 (seqList [.constBool 8 true, .setField 5 5 3 8]) .skip,
    .mkCons 3 5 3, .isNil 4 2, .boolNot 4 4 ]),
  .call 0 idSigRevList [3] ]⟩

/-- Mark OPK `(u, j, o)` as consumed in `opkEntries` (calls `idSigRevList`). -/
@[expose] def sigMapConsumeOpkFn : FFunc := ⟨4, 11, seqList [
  .mov 4 0, .mkNil 5, .isNil 6 4, .boolNot 6 6,
  .whileTrue 6 (seqList [
    .head 7 4, .tail 4 4, .getField 8 7 0, .natOp 9 .eq 8 1,
    .ifTrue 9 (seqList [.getField 8 7 1, .natOp 9 .eq 8 2]) .skip,
    .ifTrue 9 (seqList [.getField 8 7 2, .natOp 9 .eq 8 3]) .skip,
    .ifTrue 9 (seqList [.constBool 10 true, .setField 7 7 5 10]) .skip,
    .mkCons 5 7 5, .isNil 6 4, .boolNot 6 6 ]),
  .call 0 idSigRevList [5] ]⟩

/-- Mark session `sid` as tested (`isTest = true`) or revealed (`false`). -/
@[expose] def sigMapMarkSessFn : FFunc := ⟨3, 10, seqList [
  .mov 3 0, .mkNil 4, .isNil 5 3, .boolNot 5 5,
  .whileTrue 5 (seqList [
    .head 6 3, .tail 3 3, .getField 7 6 0, .call 8 idSigSidEq [7, 1],
    .ifTrue 8 (seqList [.constBool 9 true, .ifTrue 2 (.setField 6 6 11 9) (.setField 6 6 12 9)]) .skip,
    .mkCons 4 6 4, .isNil 5 3, .boolNot 5 5 ]),
  .call 0 idSigRevList [4] ]⟩

/-- Lookup secret key `spkSk` for `spkPk` in `spkBundles` then `advKeyPows` (`lookupSpkSkPrim`). -/
@[expose] def sigLookupSpkSkFn : FFunc := ⟨3, 11, seqList [
  .call 3 (cryptoBaseId + idPrimPow8) [2],
  .mov 4 0, .constBytesLit 0 [], .constBool 5 false, .isNil 6 4, .boolNot 6 6,
  .whileTrue 6 (seqList [
    .head 7 4, .tail 4 4, .getField 8 7 3, .call 9 (cryptoBaseId + idPrimPow8) [8],
    .bytesEq 10 9 3,
    .ifTrue 10 (seqList [.getField 0 7 2, .constBool 5 true, .constBool 6 false])
      (seqList [.isNil 6 4, .boolNot 6 6]) ]),
  .boolNot 5 5,
  .ifTrue 5 (seqList [
    .mov 4 1, .isNil 6 4, .boolNot 6 6,
    .whileTrue 6 (seqList [
      .head 7 4, .tail 4 4, .getField 8 7 1, .bytesEq 10 8 3,
      .ifTrue 10 (seqList [.getField 0 7 0, .constBool 6 false])
        (seqList [.isNil 6 4, .boolNot 6 6]) ]) ]) .skip ]⟩

/-- Check whether `spkBundles` has an entry for principal `k` with `spkPk` (`!isPq`) or `pqspkPk` (`isPq`). -/
@[expose] def sigSpkMintedFn : FFunc := ⟨4, 10, seqList [
  .mov 4 0, .constBool 0 false, .isNil 5 4, .boolNot 5 5,
  .whileTrue 5 (seqList [
    .head 6 4, .tail 4 4, .getField 7 6 0, .natOp 8 .eq 7 1,
    .ifTrue 8 (seqList [.ifTrue 3 (.getField 9 6 5) (.getField 9 6 3), .bytesEq 8 9 2]) .skip,
    .ifTrue 8 (seqList [.constBool 0 true, .constBool 5 false])
      (seqList [.isNil 5 4, .boolNot 5 5]) ]) ]⟩

/-- Construct `FgPoS.secret z (isCanonical z)`. -/
@[expose] def sigMkSecretPosFn : FFunc := ⟨1, 3, seqList [
  .call 1 (cryptoBaseId + idPrimIsCanonical) [0], .mkTuple 2 [0, 1], .mkTag 0 0 2 ]⟩

/-- Construct `FgPoS.pair pk1 pk2 (pow8 pk1) (pow8 pk2)`. -/
@[expose] def sigMkPairPosFn : FFunc := ⟨2, 5, seqList [
  .call 2 (cryptoBaseId + idPrimPow8) [0], .call 3 (cryptoBaseId + idPrimPow8) [1],
  .mkTuple 4 [0, 1, 2, 3], .mkTag 0 1 4 ]⟩

/-- Compute `computeTwoSideOrPairPos sk1 sk2 pk1 pk2`. -/
@[expose] def sigComputePosFn : FFunc := ⟨4, 7, seqList [
  .bytesLen 4 0, .constNat 5 0, .natOp 6 .eq 4 5,
  .ifTrue 6 (seqList [
    .bytesLen 4 1, .natOp 6 .eq 4 5,
    .ifTrue 6 (.call 0 idSigMkPairPos [2, 3])
      (seqList [.call 4 (cryptoBaseId + idPrimX25519) [1, 2], .call 0 idSigMkSecretPos [4]]) ])
    (seqList [.call 4 (cryptoBaseId + idPrimX25519) [0, 3], .call 0 idSigMkSecretPos [4]]) ]⟩

/-- Guarded DDH equality `ddhEqGdh pos1 pos2` using `guardDdhOracleFn`. -/
@[expose] def sigDdhEqFn : FFunc := ⟨2, 11, seqList [
  .getTag 2 0, .getTag 3 1, .constNat 4 0, .natOp 5 .eq 2 4, .natOp 6 .eq 3 4,
  .getPay 7 0, .getPay 8 1,
  .ifTrue 5
    (.ifTrue 6
      (seqList [.getField 9 7 0, .getField 10 8 0, .bytesEq 0 9 10])
      (seqList [.getField 9 7 1,
        .ifTrue 9 (seqList [.getField 9 8 0, .getField 10 8 1, .getField 7 7 0,
          .call 0 idSigGuardDdh [9, 10, 7]]) (.constBool 0 false)]))
    (.ifTrue 6
      (seqList [.getField 9 8 1,
        .ifTrue 9 (seqList [.getField 9 7 0, .getField 10 7 1, .getField 8 8 0,
          .call 0 idSigGuardDdh [9, 10, 8]]) (.constBool 0 false)])
      (seqList [
        .getField 2 7 2, .getField 3 7 3, .getField 4 8 2, .getField 5 8 3,
        .bytesEq 6 2 4, .ifTrue 6 (.bytesEq 6 3 5) .skip,
        .ifTrue 6 (.constBool 0 true)
          (seqList [.bytesEq 9 2 5, .ifTrue 9 (.bytesEq 9 3 4) .skip, .mov 0 9]) ])) ]⟩

/-- Guarded `fgEntryMatches pos1 pos2 pos3 pos4? ss entry`. -/
@[expose] def sigFgEntryMatchesFn : FFunc := ⟨6, 13, seqList [
  .getField 6 5 4, .bytesEq 7 4 6,
  .ifTrue 7 (seqList [
    .getField 8 5 0, .call 9 idSigDdhEq [0, 8],
    .getField 8 5 1, .call 10 idSigDdhEq [1, 8],
    .getField 8 5 2, .call 11 idSigDdhEq [2, 8],
    .getField 8 5 3, .getTag 6 3, .getTag 7 8, .natOp 12 .eq 6 7,
    .ifTrue 12 (seqList [
      .constNat 7 0, .natOp 12 .eq 6 7,
      .ifTrue 12 (.constBool 12 true)
        (seqList [.getPay 6 3, .getPay 7 8, .call 12 idSigDdhEq [6, 7]]) ])
      (.constBool 12 false),
    .ifTrue 9 (.mov 9 10) .skip,
    .ifTrue 9 (.mov 9 11) .skip,
    .ifTrue 9 (.mov 9 12) .skip,
    .mov 0 9 ])
    (.constBool 0 false) ]⟩

/-- Online `fgPatch`: scans `fgL`, and on miss samples `DRKey`, prepends to `fgL` & `fgSess`,
    and increments `fgCtr`. Returns `.tuple [dk, fgL', fgSess', fgCtr']`. -/
@[expose] def sigFgPatchOnlineFn : FFunc := ⟨8, 15, seqList [
  .mov 8 5, .constBool 9 false, .constUnit 10, .isNil 11 8, .boolNot 11 11,
  .whileTrue 11 (seqList [
    .head 12 8, .tail 8 8, .call 13 idSigFgEntryMatches [0, 1, 2, 3, 4, 12],
    .ifTrue 13 (seqList [.getField 10 12 5, .constBool 9 true, .constBool 11 false])
      (seqList [.isNil 11 8, .boolNot 11 11]) ]),
  .ifTrue 9
    (.mkTuple 0 [10, 5, 6, 7])
    (seqList [
      .call 10 (cryptoBaseId + idSampleDRKey96) [],
      .mkTuple 12 [0, 1, 2, 3, 4, 10],
      .mkCons 5 12 5,
      .mkTuple 13 [7, 12],
      .mkCons 6 13 6,
      .constNat 14 1, .natOp 7 .add 7 14,
      .mkTuple 0 [10, 5, 6, 7] ]) ]⟩

/-- `extractBundleForgeryActivePrim` with `prevForgery = none`. Slices `encodeEC` (33 B) and
    `encodeKEM` (1569 B) to preserve `.smallBytes` for `StaticSafety`. -/
@[expose] def sigExtractForgeryFn : FFunc := ⟨5, 20, seqList [
  .getField 5 4 0, .getField 6 4 1, .getField 6 6 1, .getField 7 6 0,
  .getField 6 6 1, .getField 8 6 0, .getField 6 6 1, .getField 6 6 1,
  .getField 6 6 1, .getField 9 6 0, .getField 10 6 1,
  .bytesLen 11 5, .constNat 12 32, .natOp 13 .eq 11 12,
  .ifTrue 13 (seqList [.bytesLen 11 7, .natOp 13 .eq 11 12]) .skip,
  .ifTrue 13 (seqList [.bytesLen 11 9, .constNat 12 1568, .natOp 13 .eq 11 12]) .skip,
  .ifTrue 13 (seqList [.bytesLen 11 8, .constNat 12 64, .natOp 13 .eq 11 12]) .skip,
  .ifTrue 13 (seqList [.bytesLen 11 10, .constNat 12 64, .natOp 13 .eq 11 12]) .skip,
  .ifTrue 13 (seqList [
    .call 11 idFindHonestPrin [2, 5],
    .call 12 (cryptoBaseId + idEncodeEC) [7],
    .constNat 16 0, .constNat 17 33, .bytesSlice 12 12 16 17,
    .call 13 (cryptoBaseId + idPrimSigVerify) [1, 12, 8],
    .call 14 (cryptoBaseId + idEncodeKEM) [9],
    .constNat 17 1569, .bytesSlice 14 14 16 17,
    .call 15 (cryptoBaseId + idPrimSigVerify) [1, 14, 10],
    .getTag 16 11, .constNat 17 1, .natOp 18 .eq 16 17,
    .ifTrue 18 (seqList [
      .getPay 16 11, .getField 19 16 3, .boolNot 18 19,
      .ifTrue 18 (seqList [
        .getField 16 16 0,
        .getTag 19 0, .natOp 18 .eq 19 17,
        .ifTrue 18 (seqList [.getPay 19 0, .natOp 18 .eq 16 19]) .skip,
        .ifTrue 18 (seqList [
          .constBool 19 false, .call 17 idSigSpkMinted [3, 16, 7, 19], .boolNot 17 17,
          .ifTrue 13 (.mov 13 17) .skip,
          .ifTrue 13 (seqList [.mkTuple 18 [12, 8], .mkTag 0 1 18])
            (seqList [
              .constBool 19 true, .call 17 idSigSpkMinted [3, 16, 9, 19], .boolNot 17 17,
              .ifTrue 15 (.mov 15 17) .skip,
              .ifTrue 15 (seqList [.mkTuple 18 [14, 10], .mkTag 0 1 18])
                (seqList [.constUnit 18, .mkTag 0 0 18]) ]) ])
          (seqList [.constUnit 18, .mkTag 0 0 18]) ])
        (seqList [.constUnit 18, .mkTag 0 0 18]) ])
      (seqList [.constUnit 18, .mkTag 0 0 18]) ])
    (seqList [.constUnit 18, .mkTag 0 0 18]) ]⟩

/-! ## 3. Query Handlers (`64..74`) -/

/-- `.initPrin u`: installs `targetPk` with empty secret key at creation ordinal `targetOrdEff`. -/
@[expose] def sigHandleInitPrinFn (targetOrdEff : Nat) : FFunc := ⟨2, 14, seqList [
  .getField 2 0 1, .call 3 idSigFindPrinById [2, 1], .getTag 4 3, .constNat 5 1, .natOp 6 .eq 4 5,
  .ifTrue 6 (mkRespNone 0 0 12 13) (seqList [
    .randBytes 7 32, .call 8 (cryptoBaseId + idPrimX25519Base) [7],
    .getField 9 0 15, .constNat 10 targetOrdEff, .natOp 11 .eq 9 10,
    .ifTrue 11
      (seqList [.constBytesLit 7 [], .getField 8 0 17, .mkTag 12 1 1, .setField 0 0 16 12]) .skip,
    .constBool 12 false, .mkTuple 13 [1, 7, 8, 12], .mkCons 2 13 2,
    .setField 0 0 1 2, .natOp 9 .add 9 5, .setField 0 0 15 9,
    .mkTuple 12 [8, 8], .mkTag 12 1 12, .mkTuple 0 [0, 12] ]) ]⟩

/-- `.corruptIK u`. -/
@[expose] def sigHandleCorruptIKFn : FFunc := ⟨2, 10, seqList [
  .getField 2 0 1, .call 3 idSigFindPrinById [2, 1], .getTag 4 3, .constNat 5 1, .natOp 6 .eq 4 5,
  .ifTrue 6 (seqList [
    .getPay 3 3, .getField 7 3 1, .call 2 idSigMapCorruptPrin [2, 1], .setField 0 0 1 2,
    .mkTuple 8 [7, 7], .mkTag 8 3 8, .mkTuple 0 [0, 8] ])
    (mkRespNone 0 0 8 9) ]⟩

/-- `.genSPK u j`: calls `sigSignOracleFn` when `u` is the resolved target principal, else `primSigSign`. -/
@[expose] def sigHandleGenSPKFn : FFunc := ⟨3, 22, seqList [
  .getField 3 0 2, .call 4 idFindSpkByKey [3, 1, 2], .getTag 5 4, .constNat 6 1, .natOp 7 .eq 5 6,
  .ifTrue 7 (mkRespNone 0 0 20 21) (seqList [
    .getField 8 0 1, .call 9 idSigFindPrinById [8, 1], .getTag 5 9, .natOp 7 .eq 5 6,
    .ifTrue 7 (seqList [
      .getPay 9 9,
      .getField 10 0 16, .getTag 5 10, .natOp 7 .eq 5 6,
      .ifTrue 7 (seqList [.getPay 10 10, .natOp 7 .eq 1 10]) .skip,
      .ifTrue 7 (seqList [
        .getField 10 0 18, .constNat 11 0, .natOp 12 .eq 10 11,
        .ifTrue 12 (mkRespNone 0 0 20 21) (seqList [
          .natOp 10 .sub 10 6, .setField 0 0 18 10,
          .randBytes 11 32, .call 12 (cryptoBaseId + idPrimX25519Base) [11],
          .call 13 (cryptoBaseId + idEncodeEC) [12], .call 14 idSigSign [13],
          .call 15 (cryptoBaseId + idSampleKemKeyGen) [],
          .getField 16 15 0, .getField 17 15 1,
          .call 18 (cryptoBaseId + idEncodeKEM) [16], .call 19 idSigSign [18],
          .mkTuple 20 [1, 2, 11, 12, 17, 16], .mkCons 3 20 3, .setField 0 0 2 3,
          .constUnit 20, .mkTag 20 0 20, .getField 21 9 2,
          .mkTuple 18 [16, 19], .mkTuple 18 [2, 18], .mkTuple 18 [20, 18],
          .mkTuple 18 [14, 18], .mkTuple 18 [12, 18], .mkTuple 18 [2, 18],
          .mkTuple 18 [21, 18], .mkTag 18 4 18, .mkTuple 0 [0, 18] ]) ])
        (seqList [
          .getField 10 9 1,
          .randBytes 11 32, .call 12 (cryptoBaseId + idPrimX25519Base) [11],
          .randBytes 13 64, .call 14 (cryptoBaseId + idEncodeEC) [12],
          .call 14 (cryptoBaseId + idPrimSigSign) [10, 14, 13],
          .call 15 (cryptoBaseId + idSampleKemKeyGen) [],
          .getField 16 15 0, .getField 17 15 1,
          .randBytes 18 64, .call 19 (cryptoBaseId + idEncodeKEM) [16],
          .call 19 (cryptoBaseId + idPrimSigSign) [10, 19, 18],
          .mkTuple 20 [1, 2, 11, 12, 17, 16], .mkCons 3 20 3, .setField 0 0 2 3,
          .constUnit 20, .mkTag 20 0 20, .getField 21 9 2,
          .mkTuple 18 [16, 19], .mkTuple 18 [2, 18], .mkTuple 18 [20, 18],
          .mkTuple 18 [14, 18], .mkTuple 18 [12, 18], .mkTuple 18 [2, 18],
          .mkTuple 18 [21, 18], .mkTag 18 4 18, .mkTuple 0 [0, 18] ]) ])
      (mkRespNone 0 0 20 21) ]) ]⟩

/-- `.genOPK u j o`. -/
@[expose] def sigHandleGenOPKFn : FFunc := ⟨4, 12, seqList [
  .getField 4 0 3, .call 5 idFindOpkByKey [4, 1, 2, 3], .getTag 6 5, .constNat 7 1, .natOp 8 .eq 6 7,
  .ifTrue 8 (mkRespNone 0 0 10 11) (seqList [
    .randBytes 9 32, .call 10 (cryptoBaseId + idPrimX25519Base) [9],
    .constBool 11 false, .mkTuple 11 [1, 2, 3, 9, 10, 11], .mkCons 4 11 4,
    .setField 0 0 3 4, .mkTag 10 2 10, .mkTuple 0 [0, 10] ]) ]⟩

/-- Post-validation phase of `.initiateOPK`/`.initiateNoOPK`: computes DH positions, calls
    `sigFgPatchOnline`, records the initiator session, and returns `.tuple [st', resp]`.
    Args: `0=st`, `1=sid`, `2=uEntry`, `3=bundle`, `4=peer?`, `5=(ekASk, ss, kemCt)`. -/
@[expose] def sigInitiateFinishFn : FFunc := ⟨6, 26, .seq (seqList [
  .getField 6 3 0, .getField 7 3 1, .getField 8 7 0, .getField 7 7 1,
  .getField 9 7 0, .getField 7 7 1, .getField 7 7 1,
  .getField 10 7 0, .getField 7 7 1, .getField 11 7 0, .getField 7 7 1,
  .getField 12 7 0,
  -- 6=ikB, 8=spkId, 9=spkB, 10=opkB?, 11=pqspkId, 12=pqspkB
  .getField 13 5 0, .getField 14 5 1, .getField 15 5 2,
  -- 13=ekASk, 14=ss, 15=kemCt
  .call 16 (cryptoBaseId + idPrimX25519Base) [13],
  .getField 17 0 2, .getField 18 0 11, .call 19 idSigLookupSpkSk [17, 18, 9],
  .getField 20 2 1, .getField 21 2 2,
  .call 20 idSigComputePos [20, 19, 21, 9],
  .call 22 (cryptoBaseId + idPrimX25519) [13, 6], .call 22 idSigMkSecretPos [22],
  .call 23 (cryptoBaseId + idPrimX25519) [13, 9], .call 23 idSigMkSecretPos [23],
  .getTag 17 10, .constNat 18 1, .natOp 19 .eq 17 18,
  .ifTrue 19 (seqList [
    .getPay 17 10, .getField 24 17 1,
    .call 24 (cryptoBaseId + idPrimX25519) [13, 24],
    .call 24 idSigMkSecretPos [24], .mkTag 24 1 24 ])
    (seqList [.constUnit 24, .mkTag 24 0 24]) ]) (seqList [
  .getField 13 0 12, .getField 25 0 13, .getField 17 0 14,
  .call 13 idSigFgPatchOnline [20, 22, 23, 24, 14, 13, 25, 17],
  .getField 14 13 0, .getField 25 13 1, .getField 17 13 2, .getField 20 13 3,
  .setField 0 0 12 25, .setField 0 0 13 17, .setField 0 0 14 20,
  .ifTrue 19 (seqList [
    .getPay 17 10, .getField 22 17 0, .mkTag 22 1 22,
    .getField 23 17 1, .mkTag 23 1 23 ])
    (seqList [.constUnit 22, .mkTag 22 0 22, .mov 23 22]),
  -- Build hdr (24): ikAPk=21, ekAPk=16, spkId=8, opkId?=22, pqspkId=11, kemCt=15
  .mkTuple 24 [11, 15], .mkTuple 24 [22, 24], .mkTuple 24 [8, 24],
  .mkTuple 24 [16, 24], .mkTuple 24 [21, 24],
  .getTag 17 4, .natOp 19 .eq 17 18,
  .ifTrue 19 (seqList [.getPay 17 4, .getField 17 17 3, .boolNot 17 17]) (.constBool 17 false),
  .constBool 20 false,
  .mkTuple 22 [1, 6, 9, 23, 12, 21, 16, 15, 17, 14, 14, 20, 20],
  .getField 25 0 5, .call 25 idFindPartner [25, 22],
  .getTag 17 25, .natOp 17 .eq 17 18,
  .ifTrue 17 (seqList [.getPay 25 25, .getField 25 25 10])
    (.call 25 (cryptoBaseId + idSampleDRKey96) []),
  .setField 22 22 10 25,
  .getField 25 0 4, .mkCons 25 22 25, .setField 0 0 4 25,
  .ifTrue 19
    (seqList [.mkTag 25 5 24, .mkTuple 0 [0, 25]])
    (seqList [.mkTuple 25 [14, 24], .mkTag 25 6 25, .mkTuple 0 [0, 25]]) ])⟩

/-- `.initiateOPK` (`isOpk = true`) and `.initiateNoOPK` (`isOpk = false`): runs forgery extraction
    first, validates inputs and bundle signatures, then delegates to `sigInitiateFinishFn`. -/
@[expose] def sigHandleInitiateFn : FFunc := ⟨5, 29, .seq (seqList [
  .getField 5 0 16, .getField 6 0 17, .getField 7 0 1, .getField 8 0 2,
  .call 9 idSigExtractForgery [5, 6, 7, 8, 4],
  .getTag 10 9, .constNat 11 1, .natOp 12 .eq 10 11 ])
  (.ifTrue 12 (seqList [.setField 0 0 19 9, mkRespNone 0 0 27 28]) (.seq (seqList [
    .getField 13 4 0, .getField 21 4 1, .getField 21 21 1,
    .getField 15 21 0, .getField 21 21 1, .getField 16 21 0, .getField 21 21 1,
    .getField 17 21 0, .getField 21 21 1, .getField 21 21 1,
    .getField 19 21 0, .getField 20 21 1,
    .getTag 22 17, .natOp 23 .eq 22 11,
    .ifTrue 1 (.mov 24 23) (.boolNot 24 23) ])
    (.ifTrue 24 (.seq (seqList [
      .mkTuple 25 [2, 3], .ifTrue 1 (.mkTag 25 0 25) (.mkTag 25 1 25),
      .getField 26 0 4, .call 27 idSigFindSessBySid [26, 25], .getTag 22 27, .natOp 23 .eq 22 11 ])
      (.ifTrue 23 (mkRespNone 0 0 27 28) (seqList [
        .call 27 idSigFindPrinById [7, 2], .getTag 22 27, .natOp 23 .eq 22 11,
        .ifTrue 23 (seqList [
          .getPay 27 27,
          .getField 21 0 3, .getField 22 0 10,
          .call 24 idKoskBundleOk [7, 8, 21, 22, 4],
          .ifTrue 24 (.seq (seqList [
            .randBytes 5 32, .randBytes 6 32,
            .call 9 idFindHonestPrin [7, 13], .getTag 10 9, .natOp 12 .eq 10 11,
            .ifTrue 12 (seqList [.getPay 21 9, .getField 21 21 2]) (.mov 21 13),
            .call 22 (cryptoBaseId + idCheckBundleSigs) [21, 15, 16, 19, 20] ])
            (.ifTrue 22 (seqList [
              .call 23 (cryptoBaseId + idPrimKemEncaps) [19, 6],
              .getTag 10 23, .natOp 12 .eq 10 11,
              .ifTrue 12 (seqList [
                .getPay 23 23, .getField 16 23 0, .getField 20 23 1,
                .mkTuple 23 [5, 16, 20],
                .call 0 idSigInitiateFinish [0, 25, 27, 4, 9, 23] ])
                (mkRespNone 0 0 27 28) ])
              (mkRespNone 0 0 27 28)))
            (mkRespNone 0 0 27 28) ])
          (mkRespNone 0 0 27 28) ])))
      (mkRespNone 0 0 27 28))))⟩

/-- Post-validation phase of `.acceptOPK`/`.acceptNoOPK`: computes DH positions, calls
    `sigFgPatchOnline`, marks OPK/replay state, records responder session, returns `.tuple [st', resp]`.
    Args: `0=st`, `1=isOpk`, `2=(k,j,oOrL)`, `3=hdr`, `4=(kEntry,bEntry,oEntry)`, `5=senderHonest`,
    `6=(dh4Check, ss)`. -/
@[expose] def sigAcceptFinishFn : FFunc := ⟨7, 26, .seq (seqList [
  .getField 7 2 0, .getField 8 2 1, .getField 9 2 2,
  .getField 10 3 0, .getField 11 3 1, .getField 12 11 0, .getField 11 11 1,
  .getField 13 11 0, .getField 11 11 1, .getField 11 11 1,
  .getField 14 11 0, .getField 15 11 1,
  -- 7=k, 8=j, 9=oOrL; 10=ikAPk, 12=ekAPk, 13=spkId, 14=pqspkId, 15=kemCt
  .getField 16 4 0, .getField 17 4 1, .getField 18 4 2,
  .getField 19 6 0, .getField 20 6 1,
  -- 16=kEntry, 17=bEntry, 18=oEntry, 19=dh4Check, 20=ss
  .constBytesLit 21 [],
  .getField 22 17 2, .getField 23 17 3,
  .call 24 idSigComputePos [21, 22, 10, 23],
  .getField 25 16 1, .getField 16 16 2,
  .call 25 idSigComputePos [21, 25, 12, 16],
  .call 22 idSigComputePos [21, 22, 12, 23],
  .ifTrue 1 (seqList [.call 19 idSigMkSecretPos [19], .mkTag 19 1 19])
    (seqList [.constUnit 19, .mkTag 19 0 19]) ]) (seqList [
  -- 24=pos1, 25=pos2, 22=pos3, 19=pos4?, 20=ss; 16=respIkPk, 23=spkPk
  .getField 21 0 12, .getField 11 0 13, .getField 6 0 14,
  .call 24 idSigFgPatchOnline [24, 25, 22, 19, 20, 21, 11, 6],
  .getField 20 24 0, .getField 21 24 1, .getField 11 24 2, .getField 6 24 3,
  .setField 0 0 12 21, .setField 0 0 13 11, .setField 0 0 14 6,
  -- 20=drKeyReal; mark consumed OPK & usedRecv & seenKyber
  .ifTrue 1 (seqList [
    .getField 21 0 3, .call 21 idSigMapConsumeOpk [21, 7, 8, 9], .setField 0 0 3 21,
    .mkTuple 21 [7, 8, 9], .getField 11 0 6, .mkCons 11 21 11, .setField 0 0 6 11,
    .getField 18 18 4, .mkTag 18 1 18 ])
    (seqList [
      .mkTuple 21 [7, 8, 9], .getField 11 0 7, .mkCons 11 21 11, .setField 0 0 7 11,
      .constUnit 18, .mkTag 18 0 18 ]),
  -- 18=opkPk?; mark seenKyber (slot 8)
  .getField 21 0 8, .mkTuple 11 [7, 14, 13, 12], .mkCons 21 11 21, .setField 0 0 8 21,
  -- Build sid (22) & rInit (24)
  .mkTuple 22 [8, 9], .mkTuple 22 [7, 22],
  .ifTrue 1 (.mkTag 22 2 22) (.mkTag 22 3 22),
  .getField 17 17 5, .constBool 25 false,
  .mkTuple 24 [22, 16, 23, 18, 17, 10, 12, 15, 5, 20, 20, 25, 25],
  .getField 21 0 4, .call 21 idFindPartner [21, 24],
  .getTag 11 21, .constNat 6 1, .natOp 11 .eq 11 6,
  .ifTrue 11 (seqList [.getPay 21 21, .getField 21 21 10])
    (.call 21 (cryptoBaseId + idSampleDRKey96) []),
  .setField 24 24 10 21,
  .getField 21 0 5, .mkCons 21 24 21, .setField 0 0 5 21,
  .ifTrue 5
    (seqList [.constUnit 21, .mkTag 21 7 21, .mkTuple 0 [0, 21]])
    (seqList [.mkTag 21 8 20, .mkTuple 0 [0, 21]]) ])⟩

/-- `.acceptOPK` (`isOpk = true`) and `.acceptNoOPK` (`isOpk = false`): validates header, replay,
    sender KOSK, and DH/KEM checks, then delegates to `sigAcceptFinishFn`. -/
@[expose] def sigHandleAcceptFn : FFunc := ⟨6, 29, .seq (seqList [
  .getField 6 5 0, .getField 12 5 1, .getField 7 12 0, .getField 12 12 1,
  .getField 8 12 0, .getField 12 12 1, .getField 9 12 0, .getField 12 12 1,
  .getField 10 12 0, .getField 11 12 1,
  .natOp 13 .eq 8 3,
  .ifTrue 13 (.natOp 13 .eq 10 3) .skip,
  .ifTrue 13 (seqList [
    .getTag 14 9, .constNat 15 1, .natOp 16 .eq 14 15,
    .ifTrue 1 (seqList [.ifTrue 16 (seqList [.getPay 14 9, .natOp 13 .eq 14 4]) (.constBool 13 false)])
      (.boolNot 13 16) ]) .skip,
  .ifTrue 13 (seqList [.bytesLen 14 6, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
  .ifTrue 13 (seqList [.bytesLen 14 7, .constNat 15 32, .natOp 13 .eq 14 15]) .skip ])
  (.ifTrue 13 (.seq (seqList [
    .ifTrue 1 (.getField 14 0 6) (.getField 14 0 7),
    .call 15 idHasTriple [14, 2, 3, 4], .boolNot 15 15 ])
    (.ifTrue 15 (.seq (seqList [
      .getField 16 0 1, .call 17 idFindHonestPrin [16, 6],
      .getTag 18 17, .constNat 19 1, .natOp 20 .eq 18 19,
      .ifTrue 20 (.constBool 21 true) (seqList [.getField 22 0 10, .call 21 idIsAdvReg [22, 6]]) ])
      (.ifTrue 21 (seqList [
        .call 22 idSigFindPrinById [16, 2], .getTag 18 22, .natOp 23 .eq 18 19,
        .ifTrue 23 (seqList [
          .getPay 22 22,
          .getField 16 0 2, .call 24 idFindSpkByKey [16, 2, 3], .getTag 18 24, .natOp 23 .eq 18 19,
          .ifTrue 23 (.seq (seqList [
            .getPay 24 24,
            .ifTrue 1 (seqList [
              .getField 16 0 3, .call 25 idFindOpkByKey [16, 2, 3, 4],
              .getTag 18 25, .natOp 23 .eq 18 19,
              .ifTrue 23 (seqList [.getPay 25 25, .getField 18 25 5, .boolNot 23 18]) .skip ])
              (.constUnit 25) ])
            (.ifTrue 23 (.seq (seqList [
              .getField 16 0 8, .call 26 idHasSeenKyber [16, 2, 10, 8, 7], .boolNot 26 26,
              .call 27 (cryptoBaseId + idPrimIsCanonical) [7],
              .constNat 18 32, .constZeroBytes 18 18,
              .call 28 (cryptoBaseId + idPrimX25519) [18, 6], .bytesEq 28 28 18, .boolNot 28 28,
              .ifTrue 26 (.mov 26 27) .skip,
              .ifTrue 26 (.mov 26 28) .skip,
              .call 28 (cryptoBaseId + idPrimX25519) [18, 7], .bytesEq 28 28 18, .boolNot 28 28,
              .ifTrue 26 (.mov 26 28) .skip,
              .ifTrue 1 (seqList [
                .getField 27 25 3, .call 27 (cryptoBaseId + idPrimX25519) [27, 7],
                .bytesEq 28 27 18, .boolNot 28 28, .ifTrue 26 (.mov 26 28) .skip ])
                (.constBytesLit 27 []),
              .getField 18 24 4, .call 28 (cryptoBaseId + idPrimKemDecaps) [18, 11] ])
              (.ifTrue 26 (seqList [
                .getTag 18 28, .natOp 18 .eq 18 19,
                .ifTrue 18 (seqList [
                  .getPay 28 28,
                  .mkTuple 12 [2, 3, 4], .mkTuple 14 [22, 24, 25], .mkTuple 15 [27, 28],
                  .call 0 idSigAcceptFinish [0, 1, 12, 5, 14, 20, 15] ])
                  (mkRespNone 0 0 27 28) ])
                (mkRespNone 0 0 27 28)))
              (mkRespNone 0 0 27 28)))
            (mkRespNone 0 0 27 28) ])
          (mkRespNone 0 0 27 28) ])
        (mkRespNone 0 0 27 28)))
      (mkRespNone 0 0 27 28)))
    (mkRespNone 0 0 27 28))⟩

/-- `.testSession sid`. -/
@[expose] def sigHandleTestSessFn : FFunc := ⟨2, 14, seqList [
  .getField 2 0 4, .call 3 idSigFindSessBySid [2, 1], .getTag 4 3, .constNat 5 1, .natOp 6 .eq 4 5,
  .ifTrue 6 (seqList [
    .getPay 3 3, .getField 7 3 8, .getField 8 3 11, .boolNot 8 8, .ifTrue 7 (.mov 7 8) .skip,
    .getField 8 3 12, .boolNot 8 8, .ifTrue 7 (.mov 7 8) .skip,
    .ifTrue 7 (seqList [.constBool 9 true, .call 2 idSigMapMarkSess [2, 1, 9], .setField 0 0 4 2,
      .getField 10 0 0, .ifTrue 10 (.getField 11 3 9) (.getField 11 3 10), .mkTag 11 8 11,
      .mkTuple 0 [0, 11]])
      (mkRespNone 0 0 12 13)])
    (seqList [
      .getField 2 0 5, .call 3 idSigFindSessBySid [2, 1], .getTag 4 3, .natOp 6 .eq 4 5,
      .ifTrue 6 (seqList [
        .getPay 3 3, .getField 7 3 8, .getField 8 3 11, .boolNot 8 8, .ifTrue 7 (.mov 7 8) .skip,
        .getField 8 3 12, .boolNot 8 8, .ifTrue 7 (.mov 7 8) .skip,
        .ifTrue 7 (seqList [.constBool 9 true, .call 2 idSigMapMarkSess [2, 1, 9], .setField 0 0 5 2,
          .getField 10 0 0, .ifTrue 10 (.getField 11 3 9) (.getField 11 3 10), .mkTag 11 8 11,
          .mkTuple 0 [0, 11]])
          (mkRespNone 0 0 12 13)]) (mkRespNone 0 0 12 13)]) ]⟩

/-- `.revealSessionKey sid`. -/
@[expose] def sigHandleRevealSessFn : FFunc := ⟨2, 14, seqList [
  .getField 2 0 4, .call 3 idSigFindSessBySid [2, 1], .getTag 4 3, .constNat 5 1, .natOp 6 .eq 4 5,
  .ifTrue 6 (seqList [.getPay 3 3, .getField 7 3 11,
    .ifTrue 7 (mkRespNone 0 0 12 13) (seqList [.constBool 9 false,
      .call 2 idSigMapMarkSess [2, 1, 9], .setField 0 0 4 2, .getField 11 3 9,
      .mkTag 11 8 11, .mkTuple 0 [0, 11]])])
    (seqList [.getField 2 0 5, .call 3 idSigFindSessBySid [2, 1], .getTag 4 3, .natOp 6 .eq 4 5,
      .ifTrue 6 (seqList [.getPay 3 3, .getField 7 3 11,
        .ifTrue 7 (mkRespNone 0 0 12 13) (seqList [.constBool 9 false,
          .call 2 idSigMapMarkSess [2, 1, 9], .setField 0 0 5 2, .getField 11 3 9,
          .mkTag 11 8 11, .mkTuple 0 [0, 11]])])
        (mkRespNone 0 0 12 13)]) ]⟩

/-- `.registerKey sk`: records both `wPk` in `advWKeys` (slot 10) and `(sk, wPk)` in `advKeyPows` (slot 11). -/
@[expose] def sigHandleRegisterKeyFn : FFunc := ⟨2, 10, seqList [
  .bytesLen 2 1, .constNat 3 32, .natOp 4 .eq 2 3,
  .ifTrue 4 (seqList [
    .call 5 (cryptoBaseId + idPrimX25519Base) [1],
    .call 6 (cryptoBaseId + idPrimPow8) [5],
    .getField 7 0 10, .mkCons 7 6 7, .setField 0 0 10 7,
    .getField 7 0 11, .mkTuple 8 [1, 6], .mkCons 7 8 7, .setField 0 0 11 7,
    .mkTag 8 2 5, .mkTuple 0 [0, 8] ])
    (mkRespNone 0 0 8 9) ]⟩

/-- `.revealSpkSk u j`. -/
@[expose] def sigHandleRevealSpkSkFn : FFunc := ⟨3, 10, seqList [
  .getField 3 0 2, .call 4 idFindSpkByKey [3, 1, 2], .getTag 5 4, .constNat 6 1, .natOp 7 .eq 5 6,
  .ifTrue 7 (seqList [.getPay 4 4, .getField 8 4 2, .mkTag 8 10 8, .mkTuple 0 [0, 8]])
    (mkRespNone 0 0 8 9) ]⟩

/-- `.roQuery secrets`: shadow-AVL lookup + restricted `fgSess` scan (`O(log(mOff+mOn+1) + mOn)` on
    parsed secrets; `0` oracle queries & `O(log(mOff+mOn+1))` on unparsed secrets). -/
@[expose] def sigHandleRoQueryFn : FFunc := ⟨2, 26, .seq (seqList [
  .bytesLen 2 1, .constNat 3 160, .natOp 4 .eq 2 3,
  .ifTrue 4 .skip (seqList [.constNat 3 192, .natOp 4 .eq 2 3]),
  .ifTrue 4 (seqList [
    .constNat 5 0, .constNat 6 32, .bytesSlice 7 1 5 6,
    .constBytesLit 8 F_X25519, .bytesEq 4 7 8 ]) .skip ])
  (.ifTrue 4
    -- Branch B: parsed RO secret (160 or 192 bytes starting with F_X25519)
    (.seq (seqList [
      .constNat 5 32, .constNat 6 32, .bytesSlice 7 1 5 6,
      .constNat 5 64, .bytesSlice 8 1 5 6,
      .constNat 5 96, .bytesSlice 9 1 5 6,
      .call 10 idSigMkSecretPos [7],
      .call 11 idSigMkSecretPos [8],
      .call 12 idSigMkSecretPos [9],
      .constNat 3 160, .natOp 5 .eq 2 3,
      .ifTrue 5
        (seqList [.constUnit 7, .mkTag 13 0 7, .constNat 7 128, .bytesSlice 14 1 7 6])
        (seqList [.constNat 7 128, .bytesSlice 8 1 7 6, .call 9 idSigMkSecretPos [8],
          .mkTag 13 1 9, .constNat 7 160, .bytesSlice 14 1 7 6]),
      .getField 15 0 9, .call 16 (avlGetId avlBaseId) [15, 1],
      .getTag 17 16, .constNat 18 1, .natOp 17 .eq 17 18,
      .ifTrue 17
        (seqList [.getPay 18 16, .getField 19 18 0, .getField 20 18 1])
        (seqList [.constNat 19 0, .constUnit 20]) ])
      (seqList [
      .getField 21 0 13, .constBool 22 false, .constUnit 23, .isNil 24 21, .boolNot 24 24,
      .whileTrue 24 (seqList [
        .head 7 21, .tail 21 21, .getField 8 7 0, .getField 9 7 1,
        .constBool 25 false,
        .ifTrue 17 (.natOp 25 .lt 8 19) .skip,
        .ifTrue 25
          (seqList [.mov 23 20, .constBool 22 true, .constBool 24 false])
          (seqList [
            .call 25 idSigFgEntryMatches [10, 11, 12, 13, 14, 9],
            .ifTrue 25 (seqList [.getField 23 9 5, .constBool 22 true, .constBool 24 false])
              (seqList [.isNil 24 21, .boolNot 24 24]) ]) ]),
      .ifTrue 22 .skip (.ifTrue 17 (seqList [.mov 23 20, .constBool 22 true]) .skip),
      .ifTrue 22
        (seqList [.mkTag 7 8 23, .mkTuple 0 [0, 7]])
        (seqList [
          .call 23 (cryptoBaseId + idSampleDRKey96) [],
          .getField 7 0 14, .mkTuple 8 [7, 23],
          .call 15 (avlInsertId avlBaseId) [15, 1, 8],
          .mkTuple 9 [10, 11, 12, 13, 14, 23],
          .getField 21 0 12, .mkCons 21 9 21,
          .constNat 22 1, .natOp 7 .add 7 22,
          .setField 0 0 9 15, .setField 0 0 12 21, .setField 0 0 14 7,
          .mkTag 7 8 23, .mkTuple 0 [0, 7] ]) ]))
    -- Branch A: unparsed RO secret (0 oracle queries, pure AVL lookup/insert)
    (seqList [
      .getField 15 0 9, .call 16 (avlGetId avlBaseId) [15, 1],
      .getTag 17 16, .constNat 18 1, .natOp 17 .eq 17 18,
      .ifTrue 17
        (seqList [.getPay 18 16, .getField 23 18 1, .mkTag 7 8 23, .mkTuple 0 [0, 7]])
        (seqList [
          .call 23 (cryptoBaseId + idSampleDRKey96) [],
          .constNat 7 0, .mkTuple 8 [7, 23],
          .call 15 (avlInsertId avlBaseId) [15, 1, 8],
          .setField 0 0 9 15,
          .mkTag 7 8 23, .mkTuple 0 [0, 7] ]) ]))⟩

/-! ## 4. The 3 One-Stage Entry Functions (`75..77`) & `sigFProg` -/

/-- Entry 1 (`init`): takes `targetPk : Bytes` (decoded via `sigInSchema`), builds the 20-field
    `SigVMState` with random `secb`, empty AVL `roTree`, and `signBudget := signBudget0`. -/
@[expose] def sigInitFn (signBudget0 : Nat) : FFunc := ⟨1, 10, seqList [
  .randBytes 1 1, .constNat 2 0, .bytesAt 3 1 2, .constNat 4 2, .natOp 3 .mod 3 4,
  .constNat 4 1, .natOp 5 .eq 3 4,
  .mkNil 6, .constUnit 7, .mkTag 8 0 7, .constNat 9 signBudget0,
  .mkTuple 0 [5, 6, 6, 6, 6, 6, 6, 6, 6, 8, 6, 6, 6, 6, 2, 2, 8, 0, 9, 8] ]⟩

/-- Entry 2 (`handle`): takes `(st, gq)`, freezes once `forgery.isSome`, else dispatches all 14
    `KeyIndQuery` tags, returning `.tuple [st', resp]`. -/
@[expose] def sigHandleFn : FFunc := ⟨2, 14, seqList [
  .getField 2 0 19, .getTag 3 2, .constNat 4 1, .natOp 5 .eq 3 4,
  .ifTrue 5 (mkRespNone 0 0 12 13) (seqList [
    .getTag 3 1, .getPay 6 1,
    .constNat 4 9, .natOp 5 .eq 3 4,
    .ifTrue 5 (.call 0 idSigHandleRoQuery [0, 6]) (seqList [
      .constNat 4 6, .natOp 5 .lt 3 4,
      .ifTrue 5
        (seqList [
          .constNat 4 0, .natOp 5 .eq 3 4,
          .ifTrue 5 (.call 0 idSigHandleInitPrin [0, 6]) (seqList [
          .constNat 4 1, .natOp 5 .eq 3 4,
          .ifTrue 5 (.call 0 idSigHandleCorruptIK [0, 6]) (seqList [
          .constNat 4 2, .natOp 5 .eq 3 4,
          .ifTrue 5 (seqList [.getField 7 6 0, .getField 8 6 1, .call 0 idSigHandleGenSPK [0, 7, 8]]) (seqList [
          .constNat 4 3, .natOp 5 .eq 3 4,
          .ifTrue 5 (seqList [.getField 7 6 0, .getField 8 6 1, .getField 9 8 0, .getField 10 8 1,
            .call 0 idSigHandleGenOPK [0, 7, 9, 10]]) (seqList [
          .constNat 4 4, .natOp 5 .eq 3 4,
          .ifTrue 5 (seqList [.constBool 7 true, .getField 8 6 0, .getField 9 6 1, .getField 10 9 0,
            .getField 11 9 1, .call 0 idSigHandleInitiate [0, 7, 8, 10, 11]])
            (seqList [.constBool 7 false, .getField 8 6 0, .getField 9 6 1, .getField 10 9 0,
              .getField 11 9 1, .call 0 idSigHandleInitiate [0, 7, 8, 10, 11]]) ]) ]) ]) ]) ])
        (seqList [
          .constNat 4 6, .natOp 5 .eq 3 4,
          .ifTrue 5 (seqList [.constBool 7 true, .getField 8 6 0, .getField 9 6 1, .getField 10 9 0,
            .getField 9 9 1, .getField 11 9 0, .getField 12 9 1,
            .call 0 idSigHandleAccept [0, 7, 8, 10, 11, 12]]) (seqList [
          .constNat 4 7, .natOp 5 .eq 3 4,
          .ifTrue 5 (seqList [.constBool 7 false, .getField 8 6 0, .getField 9 6 1, .getField 10 9 0,
            .getField 9 9 1, .getField 11 9 0, .getField 12 9 1,
            .call 0 idSigHandleAccept [0, 7, 8, 10, 11, 12]]) (seqList [
          .constNat 4 8, .natOp 5 .eq 3 4,
          .ifTrue 5 (.call 0 idSigHandleTestSess [0, 6]) (seqList [
          .constNat 4 10, .natOp 5 .eq 3 4,
          .ifTrue 5 (mkRespNone 0 0 12 13) (seqList [
          .constNat 4 11, .natOp 5 .eq 3 4,
          .ifTrue 5 (.call 0 idSigHandleRevealSess [0, 6]) (seqList [
          .constNat 4 12, .natOp 5 .eq 3 4,
          .ifTrue 5 (.call 0 idSigHandleRegisterKey [0, 6])
            (seqList [.getField 7 6 0, .getField 8 6 1, .call 0 idSigHandleRevealSpkSk [0, 7, 8]])
          ]) ]) ]) ]) ]) ]) ]) ]) ]⟩

/-- Entry 3 (`finish`): takes `(st, advOut : Bool)`, extracts `forgery.getD ([], [])` matching
    `sigOutSchema := .pair .bytes .bytes`. -/
@[expose] def sigFinishFn : FFunc := ⟨2, 6, seqList [
  .getField 2 0 19, .getTag 3 2, .constNat 4 1, .natOp 5 .eq 3 4,
  .ifTrue 5 (.getPay 0 2) (seqList [.constBytesLit 3 [], .mkTuple 0 [3, 3]]) ]⟩

/-- Tail of `sigFProg` starting at function ID `36` (`44` functions: `12` shared `ShcrProg`
    helpers `36..47` + `32` `Sig` helpers/handlers/entries `48..79`). -/
@[expose] def sigTailFns (targetOrd : Nat) (S : Setup) (b : QueryBudget) : Array FFunc :=
  Array.mk [
    findSpkByKeyFn, findOpkByKeyFn, hasTripleFn, hasSeenKyberFn,
    hasBytesFn, findHonestPrinFn, isGameSpkFn, isGameOpkFn, isAdvRegFn, koskBundleOkFn,
    sessionPartnerFn, findPartnerFn,
    revListFn, sidEqFn, findPrinByIdFn, sigFindSessBySidFn, sigMapCorruptPrinFn,
    sigMapConsumeOpkFn, sigMapMarkSessFn, sigLookupSpkSkFn, sigSpkMintedFn,
    sigMkSecretPosFn, sigMkPairPosFn, sigComputePosFn, sigDdhEqFn, sigFgEntryMatchesFn,
    sigFgPatchOnlineFn, sigExtractForgeryFn,
    sigHandleInitPrinFn (effTargetOrd targetOrd b), sigHandleCorruptIKFn, sigHandleGenSPKFn,
    sigHandleGenOPKFn, sigInitiateFinishFn, sigHandleInitiateFn, sigAcceptFinishFn,
    sigHandleAcceptFn, sigHandleTestSessFn, sigHandleRevealSessFn, sigHandleRegisterKeyFn,
    sigHandleRevealSpkSkFn, sigHandleRoQueryFn,
    sigInitFn (activeSigBudget S b), sigHandleFn, sigFinishFn]

/-- Complete `80`-function `FunVM` program for the one-key PQXDH `KeyInd` `GapSigEufCma` reduction. -/
@[expose] def sigFProg (targetOrd : Nat) (S : Setup) (b : QueryBudget) : FProg :=
  avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId ++ sigTailFns targetOrd S b

/-! ## 5. Static Structural & Well-Formedness Theorems (Zero `omega`) -/

private theorem array_append_size_aux {α : Type} (a b c : Array α) :
    Array.size (a ++ b ++ c) = Array.size a + Array.size b + Array.size c := by
  simp only [Array.size_append]

private theorem array_getElem?_append3_l {α : Type} {a b c : Array α} {i : Nat}
    (hi : i < Array.size a) : (a ++ b ++ c)[i]? = a[i]? := by
  rw [Array.getElem?_append_left (by rw [Array.size_append]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)),
      Array.getElem?_append_left hi]

private theorem array_getElem?_append3_m {α : Type} {a b c : Array α} {i : Nat}
    (hi : i < Array.size b) : (a ++ b ++ c)[Array.size a + i]? = b[i]? := by
  rw [Array.getElem?_append_left (by rw [Array.size_append]; exact Nat.add_lt_add_left hi _),
      Array.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private theorem array_getElem?_append3_r {α : Type} {a b c : Array α} {i : Nat} :
    (a ++ b ++ c)[Array.size a + Array.size b + i]? = c[i]? := by
  rw [Array.getElem?_append_right (by rw [Array.size_append]; exact Nat.le_add_right _ _)]
  rw [Array.size_append, Nat.add_sub_cancel_left]

theorem sigFProg_array_size (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    Array.size (sigFProg targetOrd S b) = sigFProgCount := by
  unfold sigFProg; rw [array_append_size_aux]; rfl

theorem sigFProg_hasAvlFns (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    HasAvlFns (sigFProg targetOrd S b) avlBaseId := by
  intro i hi
  unfold sigFProg
  change (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId ++ sigTailFns targetOrd S b)[0 + i]? = _
  rw [Nat.zero_add, array_getElem?_append3_l hi]
  exact Array.getElem?_eq_getElem hi

theorem sigFProg_primSigDdhInstalled (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    PrimSigDdhInstalled cryptoBaseId (sigFProg targetOrd S b) := by
  intro i hi
  unfold sigFProg
  change (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId ++ sigTailFns targetOrd S b)[Array.size (avlFns avlBaseId) + i]? = _
  rw [array_getElem?_append3_m hi]
  exact Array.getElem?_eq_getElem hi

theorem sigFProg_getElem_tail (targetOrd : Nat) (S : Setup) (b : QueryBudget) {k : Nat}
    (hk : k < 44) :
    (sigFProg targetOrd S b)[36 + k]? = some ((sigTailFns targetOrd S b)[k]'hk) := by
  unfold sigFProg
  change (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId ++ sigTailFns targetOrd S b)[
      Array.size (avlFns avlBaseId) + Array.size (primSigDdhCryptoFns cryptoBaseId) + k]? = _
  rw [array_getElem?_append3_r]
  exact Array.getElem?_eq_getElem hk

private theorem fprog_size_append (a b : Array FFunc) :
    FProg.size (a ++ b) = FProg.size a + FProg.size b := by
  unfold FProg.size
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
      Array.toList_append, List.foldl_append]
  suffices h : ∀ (l : List FFunc) (acc : Nat),
      l.foldl (fun s f => s + f.body.size) acc = acc + l.foldl (fun s f => s + f.body.size) 0 from
    h b.toList _
  intro l
  induction l with
  | nil => intro acc; exact (Nat.add_zero acc).symm
  | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + x.body.size), ih x.body.size, Nat.add_assoc]

/-- Constant AST size of `sigFProg` (independent of `targetOrd`, `S`, `b`). -/
@[expose] def sigFProgSizeConst : Nat :=
  FProg.size (avlFns avlBaseId) + FProg.size (primSigDdhCryptoFns cryptoBaseId) +
    FProg.size (sigTailFns 0 ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩)

private theorem sigHandleInitPrinFn_size_eq (k : Nat) :
    (sigHandleInitPrinFn k).body.size = (sigHandleInitPrinFn 0).body.size := rfl

private theorem sigInitFn_size_eq (k : Nat) :
    (sigInitFn k).body.size = (sigInitFn 0).body.size := rfl

private theorem sigTailFns_size_eq (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    FProg.size (sigTailFns targetOrd S b) =
      FProg.size (sigTailFns 0 ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩) := by
  unfold FProg.size sigTailFns
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, sigHandleInitPrinFn_size_eq, sigInitFn_size_eq]

theorem sigFProg_size (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    FProg.size (sigFProg targetOrd S b) = sigFProgSizeConst := by
  unfold sigFProg sigFProgSizeConst
  rw [fprog_size_append, fprog_size_append, sigTailFns_size_eq]

/-- Explicit literal `80`-entry arity table of `sigFProg` (independent of `targetOrd`, `S`, `b`). -/
@[expose] def sigFProgArities : Array Nat :=
  #[1, 4, 4, 2, 3,
    2, 1, 1, 1, 1, 3, 3, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2, 3, 3,
    1, 1, 2, 5, 1, 2, 0, 0, 5,
    1, 3, 3,
    3, 4, 4, 5, 2, 2, 2, 2, 2, 5, 2, 2,
    1, 2, 2, 2, 2, 4, 3, 3, 4, 1, 2, 4, 2, 6, 8, 5,
    2, 2, 3, 4, 6, 5, 7, 6, 2, 2, 2, 3, 2,
    1, 2, 2]

private theorem array_map_eq_of_toList {α β : Type} {a : Array α} {f : α → β} {l : List β}
    (h : a.toList.map f = l) : a.map f = l.toArray :=
  Array.toList_inj.mp (by rw [Array.toList_map]; exact h)

private theorem avlFns_arities :
    (avlFns avlBaseId).map FFunc.arity = #[1, 4, 4, 2, 3] :=
  array_map_eq_of_toList rfl

private theorem primSigDdh_arities :
    (primSigDdhCryptoFns cryptoBaseId).map FFunc.arity =
      #[2, 1, 1, 1, 1, 3, 3, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2, 3, 3,
        1, 1, 2, 5, 1, 2, 0, 0, 5, 1, 3, 3] :=
  array_map_eq_of_toList rfl

private theorem sigTailFns_arities (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    (sigTailFns targetOrd S b).map FFunc.arity =
      #[3, 4, 4, 5, 2, 2, 2, 2, 2, 5, 2, 2,
        1, 2, 2, 2, 2, 4, 3, 3, 4, 1, 2, 4, 2, 6, 8, 5,
        2, 2, 3, 4, 6, 5, 7, 6, 2, 2, 2, 3, 2, 1, 2, 2] :=
  array_map_eq_of_toList rfl

theorem sigFProg_map_arity (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    (sigFProg targetOrd S b).map FFunc.arity = sigFProgArities := by
  unfold sigFProg
  rw [Array.map_append, Array.map_append, avlFns_arities, primSigDdh_arities, sigTailFns_arities]
  exact Array.toList_inj.mp rfl

private theorem array_all_getElem {α : Type} {a : Array α} {p : α → Bool}
    (hAll : a.toList.all p = true) {i : Nat} (hi : i < a.size) : p a[i] = true :=
  List.all_eq_true.mp hAll a[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

private theorem sigFProg_all_prop (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (P : FFunc → Prop)
    (hAvl : ∀ i (hi : i < 5), P ((avlFns avlBaseId)[i]'hi))
    (hCr : ∀ i (hi : i < 31), P ((primSigDdhCryptoFns cryptoBaseId)[i]'hi))
    (hTail : ∀ i (hi : i < 44), P ((sigTailFns targetOrd S b)[i]'hi)) :
    ∀ i (hi : i < Array.size (sigFProg targetOrd S b)), P (sigFProg targetOrd S b)[i] := by
  intro i hi
  have hi80 : i < 80 := by rw [sigFProg_array_size] at hi; exact hi
  by_cases h5 : i < 5
  · have h := sigFProg_hasAvlFns targetOrd S b i h5
    rw [avlBaseId, Nat.zero_add, Array.getElem?_eq_getElem hi] at h
    rw [Option.some.inj h]; exact hAvl i h5
  · by_cases h36 : i < 36
    · have hge : 5 ≤ i := Nat.le_of_not_lt h5
      have hlt : i - 5 < 31 := Nat.sub_lt_left_of_lt_add hge h36
      have h := sigFProg_primSigDdhInstalled targetOrd S b (i - 5) hlt
      rw [cryptoBaseId, Nat.add_sub_of_le hge, Array.getElem?_eq_getElem hi] at h
      rw [Option.some.inj h]; exact hCr (i - 5) hlt
    · have hge : 36 ≤ i := Nat.le_of_not_lt h36
      have hk : i - 36 < 44 := Nat.sub_lt_left_of_lt_add hge hi80
      have h := sigFProg_getElem_tail targetOrd S b hk
      rw [Nat.add_sub_of_le hge, Array.getElem?_eq_getElem hi] at h
      rw [Option.some.inj h]; exact hTail (i - 36) hk

private theorem avlFns_nLocals_ok :
    (avlFns avlBaseId).toList.all (fun f => Nat.ble f.nLocals 29) = true := rfl
private theorem primSigDdh_nLocals_ok :
    (primSigDdhCryptoFns cryptoBaseId).toList.all (fun f => Nat.ble f.nLocals 29) = true := rfl
private theorem sigTailFns_nLocals_ok (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    (sigTailFns targetOrd S b).toList.all (fun f => Nat.ble f.nLocals 29) = true := rfl

/-- Uniform upper bound on `nLocals` across all `80` functions of `sigFProg`. -/
theorem sigFProg_nLocals_le (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    ∀ i (hi : i < Array.size (sigFProg targetOrd S b)),
      (sigFProg targetOrd S b)[i].nLocals ≤ 29 :=
  sigFProg_all_prop targetOrd S b (fun f => f.nLocals ≤ 29)
    (fun _ hi => Nat.le_of_ble_eq_true (array_all_getElem avlFns_nLocals_ok hi))
    (fun _ hi => Nat.le_of_ble_eq_true (array_all_getElem primSigDdh_nLocals_ok hi))
    (fun _ hi => Nat.le_of_ble_eq_true (array_all_getElem (sigTailFns_nLocals_ok targetOrd S b) hi))

private theorem avlFns_bodySize_ok :
    (avlFns avlBaseId).toList.all (fun f => Nat.ble f.body.size 400) = true := rfl
private theorem primSigDdhQuerySchema_size :
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.primSigDdhQuerySchema.size = 67 := by
  simp [Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.primSigDdhQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primQueryBranches,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.sigAndDdhQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.sigQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.ddhQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.messageKeysSchema,
    Computational.Proofs.WordRAMVM.FunVM.Syntax.WireSchema.size,
    Computational.Proofs.WordRAMVM.FunVM.Syntax.WireSchema.sizeList]
private theorem primSigDdhRespSchema_size :
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.primSigDdhRespSchema.size = 136 := by
  simp [Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.primSigDdhRespSchema,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primRespSchema,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primQueryBranches,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primAnsBranches,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.sigAndDdhRespSchema,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.sigRespSchema,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.ddhRespSchema,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.sigQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.ddhQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.drKeySchema,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.messageKeysSchema,
    Computational.Proofs.WordRAMVM.FunVM.Syntax.WireSchema.size,
    Computational.Proofs.WordRAMVM.FunVM.Syntax.WireSchema.sizeList]
private theorem primSigDdh_bodySize_ok :
    (primSigDdhCryptoFns cryptoBaseId).toList.all (fun f => Nat.ble f.body.size 400) = true := by
  simp only [primSigDdhCryptoFns, List.all_cons, List.all_nil,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.liftPrimOracleFn,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.liftPrimOracleStmt,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primX25519Fn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primX25519BaseFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primIsCanonicalFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primPow8Fn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primSigPkGenFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primSigSignFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primSigVerifyFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primKemKeyGenFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primKemEncapsFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primKemDecapsFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primHkdfDerive96Fn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primRootCreateChainFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primChainKdfSeedFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primChainKdfNextFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primSpqrInitSendFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primSpqrInitRecvFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primDeriveMsgKeysFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primAeadEncFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primAeadDecFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.encodeECFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.encodeKEMFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.fitBytesFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.buildSecretsFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.dhOptNonZeroFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.pow8EqFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.sampleDRKey96Fn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.sampleKemKeyGenFn,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.checkBundleSigsFn,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.sigSignOracleFn,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.ddhOracleFn,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.guardDdhOracleFn,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.sigSignOraclePre,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.ddhOraclePre,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.mkOracleWrap,
    seqList, FStmt.size, primSigDdhQuerySchema_size, primSigDdhRespSchema_size]
  rfl
private theorem sigTailFns_bodySize_ok (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    (sigTailFns targetOrd S b).toList.all (fun f => Nat.ble f.body.size 400) = true := by
  unfold sigTailFns
  simp only [List.all_cons, List.all_nil, sigHandleInitPrinFn_size_eq, sigInitFn_size_eq]
  rfl

/-- Uniform upper bound on `body.size` across all `80` functions of `sigFProg`. -/
theorem sigFProg_body_size_le (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    ∀ i (hi : i < Array.size (sigFProg targetOrd S b)),
      (sigFProg targetOrd S b)[i].body.size ≤ 400 :=
  sigFProg_all_prop targetOrd S b (fun f => f.body.size ≤ 400)
    (fun _ hi => Nat.le_of_ble_eq_true (array_all_getElem avlFns_bodySize_ok hi))
    (fun _ hi => Nat.le_of_ble_eq_true (array_all_getElem primSigDdh_bodySize_ok hi))
    (fun _ hi => Nat.le_of_ble_eq_true (array_all_getElem (sigTailFns_bodySize_ok targetOrd S b) hi))

/-- O(1) arity oracle for `sigFProgArities` (avoids deep unary list indexing in `rfl`). -/
private def sigArityAt : Nat → Option Nat
  | 0 | 6 | 7 | 8 | 9 | 12 | 15 | 17 | 18 | 24 | 25 | 28 | 33 | 48 | 57 | 77 => some 1
  | 3 | 5 | 13 | 14 | 16 | 19 | 20 | 21 | 26 | 29 | 40 | 41 | 42 | 43 | 44 | 46 | 47
  | 49 | 50 | 51 | 52 | 58 | 60 | 64 | 65 | 72 | 73 | 74 | 76 | 78 | 79 => some 2
  | 4 | 10 | 11 | 22 | 23 | 34 | 35 | 36 | 54 | 55 | 66 | 75 => some 3
  | 1 | 2 | 37 | 38 | 53 | 56 | 59 | 67 => some 4
  | 27 | 32 | 39 | 45 | 63 | 69 => some 5
  | 61 | 68 | 71 => some 6
  | 70 => some 7
  | 62 => some 8
  | 30 | 31 => some 0
  | _ => none

private theorem sigArityAt_eq (i : Nat) : sigArityAt i = sigFProgArities[i]? := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39
  | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59
  | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 =>
      rfl
  | k + 80 =>
      rw [Array.getElem?_eq_none (Nat.le_add_left 80 k)]; rfl

/-- Decidable `FStmt.wfMeta` checker for non-oracle `sigTailFns` (`constNat ≤ maxNat`). -/
private def checkNoOracleMeta (maxNat : Nat) : FStmt → Bool
  | .constNat _ n | .getField _ _ n | .setField _ _ n _ | .mkTag _ n _ | .randBytes _ n =>
      Nat.ble n maxNat
  | .constBytesLit _ bs => Nat.ble bs.length maxNat
  | .mkTuple _ args => Nat.ble args.length maxNat
  | .call _ fnId args =>
      match sigArityAt fnId with | some ar => Nat.beq args.length ar | none => false
  | .oracle .. => false
  | .seq s1 s2 => checkNoOracleMeta maxNat s1 && checkNoOracleMeta maxNat s2
  | .ifTrue _ sT sE => checkNoOracleMeta maxNat sT && checkNoOracleMeta maxNat sE
  | .whileTrue _ body => checkNoOracleMeta maxNat body
  | _ => true

private theorem fits_of_ble {w maxNat n : Nat} (hMax : Fits w maxNat) (hLe : Nat.ble n maxNat = true) :
    Fits w n := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hLe) hMax

private theorem checkNoOracleMeta_sound {w maxNat : Nat} (hMax : Fits w maxNat)
    {s : FStmt} (h : checkNoOracleMeta maxNat s = true) : s.wfMeta sigFProgArities w := by
  induction s with
  | constNat _ _ | getField _ _ _ | setField _ _ _ _ | mkTag _ _ _
  | randBytes _ _ | constBytesLit _ _ | mkTuple _ _ => exact fits_of_ble hMax h
  | call _ fnId _ =>
      simp only [checkNoOracleMeta] at h
      cases hAr : sigArityAt fnId with
      | none => rw [hAr] at h; cases h
      | some ar =>
          rw [hAr] at h
          exact ⟨ar, by rw [← sigArityAt_eq]; exact hAr, Nat.beq_eq.mp h⟩
  | oracle _ _ _ _ _ _ => cases h
  | seq _ _ ih1 ih2 =>
      simp only [checkNoOracleMeta, Bool.and_eq_true] at h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | ifTrue _ _ _ ih1 ih2 =>
      simp only [checkNoOracleMeta, Bool.and_eq_true] at h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | whileTrue _ _ ih => exact ih h
  | _ => trivial

private def checkFuncWf (maxNat : Nat) (fn : FFunc) : Bool :=
  Nat.ble 1 fn.nLocals && Nat.ble fn.arity fn.nLocals &&
    Nat.ble fn.nLocals maxNat && Nat.ble fn.body.maxVar fn.nLocals &&
    checkNoOracleMeta maxNat fn.body

private theorem checkFuncWf_sound {w maxNat : Nat}
    (hMax : Fits w maxNat) {fn : FFunc} (h : checkFuncWf maxNat fn = true) :
    fn.wf sigFProgArities w := by
  simp only [checkFuncWf, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1.1.1, Nat.le_of_ble_eq_true h.1.1.1.2,
    fits_of_ble hMax h.1.1.2, Nat.le_of_ble_eq_true h.1.2, checkNoOracleMeta_sound hMax h.2⟩

private theorem sigTail_dummy_wf_ok :
    (sigTailFns 0 ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩).toList.all (checkFuncWf 1600) = true := by
  unfold sigTailFns
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sigTailFns_eq_dummy_of_ne (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    {k : Nat} (hk : k < 44) (h28 : k ≠ 28) (h41 : k ≠ 41) :
    (sigTailFns targetOrd S b)[k]'hk = (sigTailFns 0 ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩)[k]'hk := by
  match k, hk, h28, h41 with
  | 28, _, h, _ => exact absurd rfl h
  | 41, _, _, h => exact absurd rfl h
  | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ | 3, _, _, _ | 4, _, _, _ | 5, _, _, _ | 6, _, _, _
  | 7, _, _, _ | 8, _, _, _ | 9, _, _, _ | 10, _, _, _ | 11, _, _, _ | 12, _, _, _ | 13, _, _, _
  | 14, _, _, _ | 15, _, _, _ | 16, _, _, _ | 17, _, _, _ | 18, _, _, _ | 19, _, _, _ | 20, _, _, _
  | 21, _, _, _ | 22, _, _, _ | 23, _, _, _ | 24, _, _, _ | 25, _, _, _ | 26, _, _, _ | 27, _, _, _
  | 29, _, _, _ | 30, _, _, _ | 31, _, _, _ | 32, _, _, _ | 33, _, _, _ | 34, _, _, _ | 35, _, _, _
  | 36, _, _, _ | 37, _, _, _ | 38, _, _, _ | 39, _, _, _ | 40, _, _, _ | 42, _, _, _ | 43, _, _, _ => rfl
  | k + 44, hk, _, _ => exact nomatch Nat.not_lt_of_ge (Nat.le_add_left 44 k) hk

private theorem sigHandleInitPrinFn_wf {w : Nat} (hw : 64 ≤ w) {k : Nat} (hk : Fits w k) :
    (sigHandleInitPrinFn k).wf sigFProgArities w := by
  have h1600 : Fits w 1600 :=
    Nat.lt_of_lt_of_le (Nat.lt_of_sub_ne_zero (by decide : 2 ^ 64 - 1600 ≠ 0))
      (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hw)
  have hf : ∀ n, Nat.ble n 1600 = true → Fits w n := fun _ hn => fits_of_ble h1600 hn
  have hMaxV : (sigHandleInitPrinFn k).body.maxVar ≤ 14 := Nat.le_of_ble_eq_true rfl
  refine ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, hf 14 rfl, hMaxV, ?_⟩
  unfold sigHandleInitPrinFn seqList mkRespNone
  simp only [FStmt.wfMeta]
  exact ⟨hf 1 rfl, ⟨2, rfl, rfl⟩, trivial, hf 1 rfl, trivial,
    ⟨trivial, hf 0 rfl, hf 2 rfl⟩,
    hf 32 rfl, ⟨1, rfl, rfl⟩, hf 15 rfl, hk, trivial,
    ⟨⟨hf 0 rfl, hf 17 rfl, hf 1 rfl, hf 16 rfl⟩, trivial⟩,
    trivial, hf 4 rfl, trivial, hf 1 rfl, trivial, hf 15 rfl, hf 2 rfl, hf 1 rfl, hf 2 rfl⟩

private theorem sigInitFn_wf {w : Nat} (hw : 64 ≤ w) {k : Nat} (hk : Fits w k) :
    (sigInitFn k).wf sigFProgArities w := by
  have h1600 : Fits w 1600 :=
    Nat.lt_of_lt_of_le (Nat.lt_of_sub_ne_zero (by decide : 2 ^ 64 - 1600 ≠ 0))
      (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hw)
  have hf : ∀ n, Nat.ble n 1600 = true → Fits w n := fun _ hn => fits_of_ble h1600 hn
  have hMaxV : (sigInitFn k).body.maxVar ≤ 10 := Nat.le_of_ble_eq_true rfl
  refine ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, hf 10 rfl, hMaxV, ?_⟩
  unfold sigInitFn seqList
  simp only [FStmt.wfMeta]
  exact ⟨hf 1 rfl, hf 0 rfl, trivial, hf 2 rfl, trivial, hf 1 rfl, trivial,
    trivial, trivial, hf 0 rfl, hk, hf 20 rfl⟩

/-- `sigFProg` is statically well-formed whenever `64 ≤ w` and `Fits w (b.q_total + 1)`. -/
theorem sigFProg_wf {w : Nat} (hw : 64 ≤ w) (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (hQ : Fits w (b.q_total + 1)) :
    FProg.wf w (sigFProg targetOrd S b) := by
  have hFit1600 : Fits w 1600 :=
    Nat.lt_of_lt_of_le (Nat.lt_of_sub_ne_zero (by decide : 2 ^ 64 - 1600 ≠ 0))
      (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hw)
  have hFit20 : 20 ≤ w := Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 20 ≤ 64) hw
  refine ⟨by rw [sigFProg_array_size]; exact fits_of_ble hFit1600 rfl, ?_⟩
  refine sigFProg_all_prop targetOrd S b (fun f => f.wf ((sigFProg targetOrd S b).map FFunc.arity) w)
    (fun i hi => avlFns_wf_of_hasAvlFns (sigFProg_hasAvlFns targetOrd S b) (fits_of_ble hFit1600 rfl) i hi)
    (fun i hi => primSigDdhCryptoFns_wf_in hFit20 (sigFProg_primSigDdhInstalled targetOrd S b) i hi)
    (fun k hk => ?_)
  rw [sigFProg_map_arity]
  by_cases h28 : k = 28
  · subst h28
    exact sigHandleInitPrinFn_wf hw (Nat.lt_of_le_of_lt (effTargetOrd_le targetOrd b) hQ)
  · by_cases h41 : k = 41
    · subst h41
      exact sigInitFn_wf hw
        (Nat.lt_of_le_of_lt (Nat.le_trans (activeSigBudget_le_qTotal S b) (Nat.le_succ _)) hQ)
    · rw [sigTailFns_eq_dummy_of_ne targetOrd S b hk h28 h41]
      exact checkFuncWf_sound hFit1600 (array_all_getElem sigTail_dummy_wf_ok hk)

/-- `sigFProg` well-formedness directly from `RAMWordWindow` and `RAMWidthOK`. -/
theorem sigFProg_wf_of_ramWidthOK {S : Setup} {b : QueryBudget} {w T_A nIO : Nat}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO)
    (targetOrd : Nat) :
    FProg.wf w (sigFProg targetOrd S b) :=
  sigFProg_wf hWin.1 targetOrd S b (fits_qTotal_succ_of_ramWidthOK hWin hOK)

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg
