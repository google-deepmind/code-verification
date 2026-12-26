/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import

/-!
# Pure `FunVM` Program for PQXDH `KeyInd` `GapDhWithSign` Reduction

VM-state-free `FunVM` specification of the 1-stage `GapDhWithSign` reduction matching
`fgKeyInd1KeyActiveRunWithParams` / `fgKeyInd1KeyGapDhActiveAdv4`:
* Discrete parameter configuration `GdhCfg` (mapping `idx` via `GdhCfg.ofFlat` to exact
  `activeParamsFlat` for all `(U, V)`).
* `gdhFProg cfg S b : FProg` (`81` functions) combining:
  - `0..4`: `avlFns 0` (`HasAvlFns _ 0`)
  - `5..35`: `primSigDdhCryptoFns 5` (`PrimSigDdhInstalled 5 _`)
  - `36..52`: reused & call-remapped `ShcrProg` helpers (preserving `idSessionPartner = 46`,
    `idFindPartner = 47`, and `evalRoFn` at `52`)
  - `53..64`: GDH-specific helpers (`findSkByPow`, `gdhKoskBundleOk`, `lookupSpkSk`, `computePos`,
    `ddhEq`, `fgEntryMatches`, `fgFindMatch`, `extractSlice32`, `spkPows`, `findDdhCand`,
    `scanInitDh1`, `scanRespDh1`)
  - `65..77`: `KeyInd` query handlers (with split AVL + `fgSessL` handling for `.roQuery`)
  - `78..80`: 3 entry functions (`gdhInitFn`, `gdhHandleFn`, `gdhFinishFn`) for `Driver1`.
* Static well-formedness (`gdhFProg_wf`), constant AST size (`gdhFProg_size`), and `nLocals`/
  `arity`/`body.size` bounds independent of `cfg, S, b`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg

public section

open MainSecurity (Fits RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (Bytes F_X25519 QueryBudget Setup activeIdCount activeOpkCount
  activeSendCount activeSpkCount)
open _root_.SignalPqxdh.Security.Abstract (pqxdhAddrBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget
  fgActiveTotalIndexCount)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (FgActiveParams
  activeParamsDh1 activeParamsDh2 activeParamsDh3 activeParamsDh4 activeParamsFlat activeParamsZero)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FFunc FProg FStmt FVal FVar WireSchema)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (HasAvlFns avlFns avlGetId avlInsertId
  avlMaxLocals avlFns_wf_of_hasAvlFns seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (idCheckBundleSigs idEncodeEC idEncodeKEM
  idPow8Eq idPrimIsCanonical idPrimKemEncaps idPrimKemDecaps idPrimPow8 idPrimSigSign
  idPrimX25519 idPrimX25519Base idSampleDRKey96 idSampleKemKeyGen)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (PrimSigDdhInstalled
  idDdhOracle idGuardDdhOracle idSigSignOracle primSigDdhCryptoFns primSigDdhCryptoFnsCount
  primSigDdhCryptoFns_size primSigDdhCryptoFns_wf_in)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId evalRoFn
  findHonestPrinFn findOpkByKeyFn findPartnerFn findPrinByIdFn findSessBySidFn findSpkByKeyFn
  fits_qTotal_succ_of_ramWidthOK hasSeenKyberFn hasTripleFn idRevList idSidEq isGameOpkFn
  isGameSpkFn mapConsumeOpkFn mapCorruptPrinFn mapMarkSessFn revListFn sessionPartnerFn sidEqFn)

/-! ## 1. Discrete `GapDhWithSign` Parameter Configuration -/

/-- Discrete (input-independent) parameters of `FgActiveParams`. -/
structure GdhCfg where
  swapUV   : Bool
  prinFlag : Bool
  prinIdx  : Nat
  dhFlag   : Bool
  ephIdx   : Nat
  spkIdx   : Nat
  opkMode  : Bool
  opkIdx   : Nat
  mode     : Nat
  deriving DecidableEq

@[expose] def GdhCfg.toParams (cfg : GdhCfg) (U V : Bytes) : FgActiveParams :=
  { U := if cfg.swapUV then V else U, V := if cfg.swapUV then U else V, Up := U,
    prinFlag := cfg.prinFlag, prinIdx := cfg.prinIdx, dhFlag := cfg.dhFlag,
    ephIdx := cfg.ephIdx, spkIdx := cfg.spkIdx, opkMode := cfg.opkMode,
    opkIdx := cfg.opkIdx, mode := cfg.mode }

@[expose] def GdhCfg.ofDh1 (b : QueryBudget) (p s : Nat) : GdhCfg :=
  ⟨false, true, p, true, b.q_total + 1, s, false, b.q_total + 1, 0⟩
@[expose] def GdhCfg.ofDh3 (b : QueryBudget) (e s : Nat) : GdhCfg :=
  ⟨false, false, b.q_total + 1, false, e, s, false, b.q_total + 1, 1⟩
@[expose] def GdhCfg.ofDh2 (b : QueryBudget) (e p : Nat) : GdhCfg :=
  ⟨true, true, p, false, e, b.q_total + 1, false, b.q_total + 1, 2⟩
@[expose] def GdhCfg.ofDh4 (b : QueryBudget) (eo o : Nat) : GdhCfg :=
  ⟨false, false, b.q_total + 1, false, eo, b.q_total + 1, true, o, 3⟩
@[expose] def GdhCfg.ofZero (b : QueryBudget) : GdhCfg :=
  ⟨false, false, b.q_total + 1, true, b.q_total + 1, b.q_total + 1, false, b.q_total + 1, 0⟩

/-- Discrete flat-index decoding matching `activeParamsFlat S b U V idx`. -/
@[expose] def GdhCfg.ofFlat (S : Setup) (b : QueryBudget) (idx : Nat) : GdhCfg :=
  let n_id := activeIdCount S b.q_on; let n_spk := activeSpkCount S b.q_on
  let n_opk := activeOpkCount S b.q_on; let n_send := activeSendCount S b.q_on
  let nA := n_id * n_spk; let nC := n_send * n_spk; let nB := n_send * n_id
  if fgActiveTotalIndexCount S b.q_on = 0 then GdhCfg.ofZero b
  else if idx < nA then GdhCfg.ofDh1 b (idx / n_spk) (idx % n_spk)
  else if idx < nA + nC then let r := idx - nA; GdhCfg.ofDh3 b (r / n_spk) (r % n_spk)
  else if idx < nA + nC + nB then let r := idx - (nA + nC); GdhCfg.ofDh2 b (r / n_id) (r % n_id)
  else let r := idx - (nA + nC + nB); GdhCfg.ofDh4 b (r / n_opk) (r % n_opk)

theorem GdhCfg.ofDh1_toParams (b : QueryBudget) (U V : Bytes) (p s : Nat) :
    (GdhCfg.ofDh1 b p s).toParams U V = activeParamsDh1 b U V p s := rfl
theorem GdhCfg.ofDh3_toParams (b : QueryBudget) (U V : Bytes) (e s : Nat) :
    (GdhCfg.ofDh3 b e s).toParams U V = activeParamsDh3 b U V e s := rfl
theorem GdhCfg.ofDh2_toParams (b : QueryBudget) (U V : Bytes) (e p : Nat) :
    (GdhCfg.ofDh2 b e p).toParams U V = activeParamsDh2 b U V e p := rfl
theorem GdhCfg.ofDh4_toParams (b : QueryBudget) (U V : Bytes) (eo o : Nat) :
    (GdhCfg.ofDh4 b eo o).toParams U V = activeParamsDh4 b U V eo o := rfl
theorem GdhCfg.ofZero_toParams (b : QueryBudget) (U V : Bytes) :
    (GdhCfg.ofZero b).toParams U V = activeParamsZero b U V := rfl
theorem GdhCfg.ofFlat_toParams (S : Setup) (b : QueryBudget) (U V : Bytes) (idx : Nat) :
    (GdhCfg.ofFlat S b idx).toParams U V = activeParamsFlat S b U V idx := by
  unfold GdhCfg.ofFlat activeParamsFlat; dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- Clamp a creation ordinal to `≤ b.q_total + 1` so `.constNat` literals always fit in `w`. -/
@[expose] def effIdx (idx : Nat) (b : QueryBudget) : Nat := min idx (b.q_total + 1)
theorem effIdx_le (idx : Nat) (b : QueryBudget) : effIdx idx b ≤ b.q_total + 1 := Nat.min_le_right _ _
theorem effIdx_eq_iff {len idx : Nat} {b : QueryBudget} (hLen : len ≤ b.q_total) :
    (len == effIdx idx b) = (len == idx) := by
  unfold effIdx
  cases Nat.le_total idx (b.q_total + 1) with
  | inl hle => rw [Nat.min_eq_left hle]
  | inr hge =>
    rw [Nat.min_eq_right hge]
    have h1 : len ≠ b.q_total + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hLen)
    have h2 : len ≠ idx := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hLen) hge)
    simp [h1, h2]

/-- Clamp mode to `{0, 1, 2, 3}` (matching `if mode == 0 ... else if mode == 1 ... else if mode == 2 ... else`). -/
@[expose] def effMode (mode : Nat) : Nat := if mode < 4 then mode else 3
theorem effMode_le (mode : Nat) : effMode mode ≤ 3 := by
  unfold effMode; split
  · next h => exact Nat.le_of_lt_succ h
  · exact Nat.le_refl 3
theorem effMode_eq_zero_iff : ∀ mode : Nat, (effMode mode == 0) = (mode == 0)
  | 0 | 1 | 2 | 3 => rfl
  | m + 4 => by simp [effMode, Nat.not_lt_of_ge (Nat.le_add_left 4 m)]

/-- Byte offset into `secrets` for extracting the target DH value of `mode`. -/
@[expose] def modeOffset : Nat → Nat | 0 => 32 | 1 => 96 | 2 => 64 | _ => 128
theorem modeOffset_effMode : ∀ mode : Nat, modeOffset (effMode mode) = modeOffset mode
  | 0 | 1 | 2 | 3 => rfl
  | m + 4 => by simp [effMode, modeOffset, Nat.not_lt_of_ge (Nat.le_add_left 4 m)]
theorem modeOffset_le : ∀ mode : Nat, modeOffset mode ≤ 128
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | _ + 3 => Nat.le_refl 128

/-! ## 2. Function ID Table (`81` Functions) -/

@[expose] def idGdhSigSign : Nat := cryptoBaseId + idSigSignOracle
@[expose] def idGdhDdh : Nat := cryptoBaseId + idDdhOracle
@[expose] def idGdhGuardDdh : Nat := cryptoBaseId + idGuardDdhOracle
@[expose] def idGdhFindSpkByKey : Nat := 36
@[expose] def idGdhFindOpkByKey : Nat := 37
@[expose] def idGdhHasTriple : Nat := 38
@[expose] def idGdhHasSeenKyber : Nat := 39
@[expose] def idGdhFindPrinById : Nat := 40
@[expose] def idGdhFindHonestPrin : Nat := 41
@[expose] def idGdhIsGameSpk : Nat := 42
@[expose] def idGdhIsGameOpk : Nat := 43
@[expose] def idGdhRevList : Nat := 44
@[expose] def idGdhSidEq : Nat := 45
@[expose] def idGdhSessionPartner : Nat := 46
@[expose] def idGdhFindPartner : Nat := 47
@[expose] def idGdhFindSessBySid : Nat := 48
@[expose] def idGdhMapCorruptPrin : Nat := 49
@[expose] def idGdhMapConsumeOpk : Nat := 50
@[expose] def idGdhMapMarkSess : Nat := 51
@[expose] def idGdhEvalRo : Nat := 52
@[expose] def idFindSkByPow : Nat := 53
@[expose] def idGdhKoskBundleOk : Nat := 54
@[expose] def idLookupSpkSk : Nat := 55
@[expose] def idComputePos : Nat := 56
@[expose] def idDdhEq : Nat := 57
@[expose] def idFgEntryMatches : Nat := 58
@[expose] def idFgFindMatch : Nat := 59
@[expose] def idExtractSlice32 : Nat := 60
@[expose] def idSpkPows : Nat := 61
@[expose] def idFindDdhCand : Nat := 62
@[expose] def idScanInitDh1 : Nat := 63
@[expose] def idScanRespDh1 : Nat := 64
@[expose] def idGdhHandleInitPrin : Nat := 65
@[expose] def idGdhHandleCorruptIK : Nat := 66
@[expose] def idGdhHandleGenSPK : Nat := 67
@[expose] def idGdhHandleGenOPK : Nat := 68
@[expose] def idGdhInitFinish : Nat := 69
@[expose] def idGdhHandleInitiate : Nat := 70
@[expose] def idGdhAcceptFinish : Nat := 71
@[expose] def idGdhHandleAccept : Nat := 72
@[expose] def idGdhHandleTestSess : Nat := 73
@[expose] def idGdhHandleRevealSess : Nat := 74
@[expose] def idGdhHandleRoQuery : Nat := 75
@[expose] def idGdhHandleRegisterKey : Nat := 76
@[expose] def idGdhHandleRevealSpkSk : Nat := 77
@[expose] def idGdhInit : Nat := 78
@[expose] def idGdhHandle : Nat := 79
@[expose] def idGdhFinish : Nat := 80
@[expose] def gdhFProgCount : Nat := 81

/-! ## 3. Call-Target Remapping for Reused `ShcrProg` Helpers -/

/-- Remap `ShcrProg.idRevList` (`33`) → `idGdhRevList` (`44`) and
    `ShcrProg.idSidEq` (`34`) → `idGdhSidEq` (`45`) inside pure `ShcrProg` helpers. -/
@[expose] def remapCallId (fnId : Nat) : Nat :=
  if fnId = idRevList then idGdhRevList
  else if fnId = idSidEq then idGdhSidEq
  else fnId

@[expose] def remapCallStmt : FStmt → FStmt
  | .seq s1 s2 => .seq (remapCallStmt s1) (remapCallStmt s2)
  | .ifTrue c sT sE => .ifTrue c (remapCallStmt sT) (remapCallStmt sE)
  | .whileTrue c body => .whileTrue c (remapCallStmt body)
  | .call dst fnId args => .call dst (remapCallId fnId) args
  | s => s

@[expose] def remapCallFn (fn : FFunc) : FFunc :=
  { fn with body := remapCallStmt fn.body }

@[expose] def gdhFindSessBySidFn : FFunc := remapCallFn findSessBySidFn
@[expose] def gdhMapCorruptPrinFn : FFunc := remapCallFn mapCorruptPrinFn
@[expose] def gdhMapConsumeOpkFn : FFunc := remapCallFn mapConsumeOpkFn
@[expose] def gdhMapMarkSessFn : FFunc := remapCallFn mapMarkSessFn

/-! ## 4. GDH Helper Functions (`53..64`) -/

/-- Build `.tuple [st, .tagged 0 .unit]` (returning `.noneResp`). -/
@[expose] def mkGdhNone (stV dstV tmp1 tmp2 : FVar) : FStmt :=
  seqList [.constUnit tmp1, .mkTag tmp2 0 tmp1, .mkTuple dstV [stV, tmp2]]

/-- `53`: Scan `xs : List (Bytes × Bytes)` for `(sk, w)` with `w == wPk`, returning `Option Bytes`. -/
@[expose] def findSkByPowFn : FFunc := ⟨2, 8, seqList [
  .mov 2 0, .constUnit 3, .mkTag 4 0 3, .isNil 3 2, .boolNot 3 3,
  .whileTrue 3 (seqList [.head 5 2, .tail 2 2, .getField 6 5 1, .bytesEq 7 6 1,
    .ifTrue 7 (seqList [.getField 6 5 0, .mkTag 4 1 6, .constBool 3 false])
      (seqList [.isNil 3 2, .boolNot 3 3])]), .mov 0 4]⟩

/-- `54`: Check `koskBundleOkPrim` against `(principals, spkBundles, opkEntries, advKeyPows, bundle)`. -/
@[expose] def gdhKoskBundleOkFn : FFunc := ⟨5, 13, seqList [
  .getField 5 4 0, .getField 6 4 1, .getField 6 6 1, .getField 7 6 0,
  .getField 6 6 1, .getField 6 6 1, .getField 8 6 0,
  .call 9 idGdhFindHonestPrin [0, 5], .getTag 10 9, .constNat 11 1, .natOp 9 .eq 10 11,
  .ifTrue 9 .skip (seqList [.call 10 (cryptoBaseId + idPrimPow8) [5],
    .call 10 idFindSkByPow [3, 10], .getTag 10 10, .natOp 9 .eq 10 11]),
  .ifTrue 9 (seqList [.call 9 idGdhIsGameSpk [1, 7],
    .ifTrue 9 .skip (seqList [.call 10 (cryptoBaseId + idPrimPow8) [7],
      .call 10 idFindSkByPow [3, 10], .getTag 10 10, .natOp 9 .eq 10 11]),
    .ifTrue 9 (seqList [.getTag 10 8, .natOp 12 .eq 10 11,
      .ifTrue 12 (seqList [.getPay 10 8, .getField 10 10 1, .call 9 idGdhIsGameOpk [2, 10],
        .ifTrue 9 .skip (seqList [.call 10 (cryptoBaseId + idPrimPow8) [10],
          .call 10 idFindSkByPow [3, 10], .getTag 10 10, .natOp 9 .eq 10 11])]) .skip]) .skip]) .skip,
  .mov 0 9]⟩

/-- `55`: `lookupSpkSkPrim` against `(spkBundles, advKeyPows, spkPk)`. -/
@[expose] def lookupSpkSkFn : FFunc := ⟨3, 11, seqList [
  .call 3 (cryptoBaseId + idPrimPow8) [2], .mov 4 0, .constUnit 5, .mkTag 6 0 5, .isNil 5 4, .boolNot 5 5,
  .whileTrue 5 (seqList [.head 7 4, .tail 4 4, .getField 8 7 3,
    .call 9 (cryptoBaseId + idPrimPow8) [8], .bytesEq 10 9 3,
    .ifTrue 10 (seqList [.getField 8 7 2, .mkTag 6 1 8, .constBool 5 false])
      (seqList [.isNil 5 4, .boolNot 5 5])]),
  .getTag 7 6, .constNat 8 1, .natOp 9 .eq 7 8,
  .ifTrue 9 (.getPay 0 6) (seqList [.call 6 idFindSkByPow [1, 3], .getTag 7 6, .natOp 9 .eq 7 8,
    .ifTrue 9 (.getPay 0 6) (.constBytesLit 0 [])])]⟩

/-- `56`: `computeTwoSideOrPairPos (sk1, sk2, pk1, pk2) → FgPoS`. -/
@[expose] def computePosFn : FFunc := ⟨4, 9, seqList [
  .bytesLen 4 0, .constNat 5 0, .natOp 6 .eq 4 5, .boolNot 6 6,
  .ifTrue 6 (seqList [.call 7 (cryptoBaseId + idPrimX25519) [0, 3],
    .call 8 (cryptoBaseId + idPrimIsCanonical) [7], .mkTuple 7 [7, 8], .mkTag 0 0 7])
    (seqList [.bytesLen 4 1, .natOp 6 .eq 4 5, .boolNot 6 6,
      .ifTrue 6 (seqList [.call 7 (cryptoBaseId + idPrimX25519) [1, 2],
        .call 8 (cryptoBaseId + idPrimIsCanonical) [7], .mkTuple 7 [7, 8], .mkTag 0 0 7])
        (seqList [.call 7 (cryptoBaseId + idPrimPow8) [2], .call 8 (cryptoBaseId + idPrimPow8) [3],
          .mkTuple 7 [2, 3, 7, 8], .mkTag 0 1 7])])]⟩

/-- `57`: `ddhEqGdh (p1, p2)` using guarded DDH oracle `idGdhGuardDdh`. -/
@[expose] def ddhEqFn : FFunc := ⟨2, 13, seqList [
  .getTag 2 0, .getTag 3 1, .constNat 4 0, .natOp 5 .eq 2 4, .natOp 6 .eq 3 4,
  .ifTrue 5 (.ifTrue 6
      (seqList [.getPay 7 0, .getPay 8 1, .getField 7 7 0, .getField 8 8 0, .bytesEq 0 7 8])
      (seqList [.getPay 7 0, .getField 8 7 1,
        .ifTrue 8 (seqList [.getField 7 7 0, .getPay 9 1, .getField 10 9 0, .getField 11 9 1,
          .call 0 idGdhGuardDdh [10, 11, 7]]) (.constBool 0 false)]))
    (.ifTrue 6
      (seqList [.getPay 7 1, .getField 8 7 1,
        .ifTrue 8 (seqList [.getField 7 7 0, .getPay 9 0, .getField 10 9 0, .getField 11 9 1,
          .call 0 idGdhGuardDdh [10, 11, 7]]) (.constBool 0 false)])
      (seqList [.getPay 7 0, .getPay 8 1, .getField 9 7 2, .getField 10 7 3, .getField 11 8 2,
        .getField 12 8 3, .bytesEq 5 9 11, .ifTrue 5 (.bytesEq 5 10 12) .skip,
        .ifTrue 5 (.constBool 0 true)
          (seqList [.bytesEq 6 9 12, .ifTrue 6 (.bytesEq 6 10 11) .skip, .mov 0 6])]))]⟩

/-- `58`: `fgEntryMatches (pos1, pos2, pos3, pos4?, ss, entry)`. -/
@[expose] def fgEntryMatchesFn : FFunc := ⟨6, 15, seqList [
  .getField 6 5 4, .bytesEq 7 4 6,
  .ifTrue 7 (seqList [.getField 8 5 0, .call 9 idDdhEq [0, 8],
    .getField 8 5 1, .call 10 idDdhEq [1, 8], .getField 8 5 2, .call 11 idDdhEq [2, 8],
    .getField 8 5 3, .getTag 12 3, .getTag 13 8, .constNat 14 0, .natOp 7 .eq 12 14,
    .ifTrue 7 (.natOp 12 .eq 13 14) (seqList [.constNat 14 1, .natOp 7 .eq 13 14,
      .ifTrue 7 (seqList [.getPay 13 3, .getPay 14 8, .call 12 idDdhEq [13, 14]]) (.constBool 12 false)]),
    .ifTrue 9 (.ifTrue 10 (.ifTrue 11 (.mov 0 12) (.constBool 0 false)) (.constBool 0 false))
      (.constBool 0 false)]) (.constBool 0 false)]⟩

/-- `59`: Scan `L : List FgPatchEntry` with `fgEntryMatches`, returning `Option DRKey`. -/
@[expose] def fgFindMatchFn : FFunc := ⟨6, 11, seqList [
  .mov 6 5, .constUnit 7, .mkTag 8 0 7, .isNil 7 6, .boolNot 7 7,
  .whileTrue 7 (seqList [.head 9 6, .tail 6 6, .call 10 idFgEntryMatches [0, 1, 2, 3, 4, 9],
    .ifTrue 10 (seqList [.getField 9 9 5, .mkTag 8 1 9, .constBool 7 false])
      (seqList [.isNil 7 6, .boolNot 7 7])]), .mov 0 8]⟩

/-- `60`: Total slice `(bs.drop off).take 32` without out-of-bounds `.bytesSlice`. -/
@[expose] def extractSlice32Fn : FFunc := ⟨2, 7, seqList [
  .bytesLen 2 0, .natOp 3 .le 2 1,
  .ifTrue 3 (.constBytesLit 0 []) (seqList [.constNat 4 32, .natOp 5 .add 1 4, .natOp 6 .le 5 2,
    .ifTrue 6 (.bytesSlice 0 0 1 4) (seqList [.natOp 5 .sub 2 1, .bytesSlice 0 0 1 5])])]⟩

/-- `61`: `spkPowsGdh spkBundles → List (Bytes × Bytes)` preserving input order. -/
@[expose] def spkPowsFn : FFunc := ⟨1, 7, seqList [
  .mov 1 0, .mkNil 2, .isNil 3 1, .boolNot 3 3,
  .whileTrue 3 (seqList [.head 4 1, .tail 1 1, .getField 5 4 3,
    .call 5 (cryptoBaseId + idPrimPow8) [5], .getField 6 4 2, .mkTuple 5 [6, 5], .mkCons 2 5 2,
    .isNil 3 1, .boolNot 3 3]), .call 0 idGdhRevList [2]]⟩

/-- `62`: `findMGdh (guardDdh U V) cands → Option Bytes`. -/
@[expose] def findDdhCandFn : FFunc := ⟨3, 8, seqList [
  .mov 3 2, .constUnit 4, .mkTag 5 0 4, .isNil 4 3, .boolNot 4 4,
  .whileTrue 4 (seqList [.head 6 3, .tail 3 3, .call 7 idGdhGuardDdh [0, 1, 6],
    .ifTrue 7 (seqList [.mkTag 5 1 6, .constBool 4 false])
      (seqList [.isNil 4 3, .boolNot 4 4])]), .mov 0 5]⟩

/-- `63`: `findMapMGdh (initDh1CandWithPowsGdh spkPows advKeyPows) U V sessions`. -/
@[expose] def scanInitDh1Fn : FFunc := ⟨5, 13, seqList [
  .mov 5 4, .constUnit 6, .mkTag 7 0 6, .isNil 6 5, .boolNot 6 6,
  .whileTrue 6 (seqList [.head 8 5, .tail 5 5, .getField 9 8 2,
    .call 9 (cryptoBaseId + idPrimPow8) [9], .call 10 idFindSkByPow [2, 9],
    .getTag 11 10, .constNat 12 1, .natOp 11 .eq 11 12,
    .ifTrue 11 (.getPay 10 10) (seqList [.call 10 idFindSkByPow [3, 9], .getTag 11 10,
      .natOp 11 .eq 11 12, .ifTrue 11 (.getPay 10 10) (.constBytesLit 10 [])]),
    .getField 9 8 5, .call 10 (cryptoBaseId + idPrimX25519) [10, 9],
    .call 11 idGdhGuardDdh [0, 1, 10],
    .ifTrue 11 (seqList [.mkTag 7 1 10, .constBool 6 false])
      (seqList [.isNil 6 5, .boolNot 6 6])]), .mov 0 7]⟩

/-- `64`: `findMapMGdh (respDh1CandGdh S spkBundles) U V respSessions`. -/
@[expose] def scanRespDh1Fn : FFunc := ⟨4, 14, seqList [
  .mov 4 3, .constUnit 5, .mkTag 6 0 5, .isNil 5 4, .boolNot 5 5,
  .whileTrue 5 (seqList [.head 7 4, .tail 4 4, .getField 8 7 0, .getTag 9 8, .getPay 8 8,
    .getField 10 8 0, .constNat 11 2, .natOp 12 .lt 9 11,
    .ifTrue 12 (.constNat 11 0) (seqList [.getField 11 8 1, .getField 11 11 0]),
    .call 8 idGdhFindSpkByKey [2, 10, 11], .getTag 9 8, .constNat 12 1, .natOp 13 .eq 9 12,
    .ifTrue 13 (seqList [.getPay 8 8, .getField 8 8 2]) (.constBytesLit 8 []),
    .getField 9 7 5, .call 10 (cryptoBaseId + idPrimX25519) [8, 9],
    .call 11 idGdhGuardDdh [0, 1, 10],
    .ifTrue 11 (seqList [.mkTag 6 1 10, .constBool 5 false])
      (seqList [.isNil 5 4, .boolNot 5 5])]), .mov 0 6]⟩

/-! ## 5. Query Handlers (`65..77`) -/

/-- `65`: `.initPrin u` (`fgInitPrin1KeyActiveGdh`). -/
@[expose] def gdhHandleInitPrinFn (prinFlag : Bool) (prinIdxEff : Nat) : FFunc := ⟨2, 15, seqList [
  .getField 2 0 1, .call 3 idGdhFindPrinById [2, 1], .getTag 4 3, .constNat 5 1, .natOp 6 .eq 4 5,
  .ifTrue 6 (mkGdhNone 0 0 7 8) (seqList [.getField 7 0 14, .getField 8 7 0, .constBool 9 prinFlag,
    .ifTrue 9 (seqList [.constNat 10 prinIdxEff, .natOp 9 .eq 8 10]) .skip,
    .randBytes 10 32, .call 11 (cryptoBaseId + idPrimX25519Base) [10],
    .ifTrue 9 (seqList [.constBytesLit 10 [], .getField 12 0 15, .getField 11 12 2]) .skip,
    .constBool 12 false, .mkTuple 13 [1, 10, 11, 12], .mkCons 2 13 2, .setField 0 0 1 2,
    .natOp 8 .add 8 5, .setField 7 7 0 8,
    .ifTrue 9 (seqList [.mkTag 14 1 1, .setField 7 7 6 14]) .skip,
    .setField 0 0 14 7, .mkTuple 13 [11, 11], .mkTag 13 1 13, .mkTuple 0 [0, 13]])]⟩

/-- `66`: `.corruptIK u`. -/
@[expose] def gdhHandleCorruptIKFn : FFunc := ⟨2, 10, seqList [
  .getField 2 0 1, .call 3 idGdhFindPrinById [2, 1], .getTag 4 3, .constNat 5 0, .natOp 6 .eq 4 5,
  .ifTrue 6 (mkGdhNone 0 0 7 8) (seqList [.getPay 3 3, .getField 7 3 1,
    .call 8 idGdhMapCorruptPrin [2, 1], .setField 0 0 1 8,
    .mkTuple 9 [7, 7], .mkTag 9 3 9, .mkTuple 0 [0, 9]])]⟩

/-- `67`: `.genSPK u j` (`fgGenSPK1KeyActiveGdh`). -/
@[expose] def gdhHandleGenSPKFn (spkIdxEff : Nat) : FFunc := ⟨3, 24, seqList [
  .getField 3 0 2, .call 4 idGdhFindSpkByKey [3, 1, 2], .getTag 5 4, .constNat 6 1, .natOp 7 .eq 5 6,
  .ifTrue 7 (mkGdhNone 0 0 8 9) (seqList [
    .getField 4 0 1, .call 5 idGdhFindPrinById [4, 1], .getTag 7 5, .constNat 8 0, .natOp 9 .eq 7 8,
    .ifTrue 9 (mkGdhNone 0 0 10 11) (seqList [
      .getField 10 0 14, .getField 11 10 6, .getTag 12 11, .natOp 13 .eq 12 6,
      .ifTrue 13 (seqList [.getPay 12 11, .natOp 13 .eq 12 1]) .skip, .getField 14 10 5,
      .ifTrue 13 (.natOp 9 .eq 14 8) (.constBool 9 false),
      .ifTrue 9 (mkGdhNone 0 0 15 16) (seqList [
        .getPay 5 5, .getField 15 5 1, .getField 16 5 2, .getField 17 10 1,
        .constNat 18 spkIdxEff, .natOp 19 .eq 17 18,
        .randBytes 18 32, .call 20 (cryptoBaseId + idPrimX25519Base) [18],
        .ifTrue 19 (seqList [.constBytesLit 18 [], .getField 21 0 15, .getField 20 21 1]) .skip,
        .call 21 (cryptoBaseId + idEncodeEC) [20],
        .ifTrue 13 (.call 22 idGdhSigSign [21])
          (seqList [.randBytes 23 64, .call 22 (cryptoBaseId + idPrimSigSign) [15, 21, 23]]),
        .call 21 (cryptoBaseId + idSampleKemKeyGen) [], .getField 11 21 0, .getField 12 21 1,
        .call 21 (cryptoBaseId + idEncodeKEM) [11],
        .ifTrue 13 (.call 23 idGdhSigSign [21])
          (seqList [.randBytes 23 64, .call 23 (cryptoBaseId + idPrimSigSign) [15, 21, 23]]),
        .mkTuple 21 [1, 2, 18, 20, 12, 11], .mkCons 3 21 3, .setField 0 0 2 3,
        .natOp 17 .add 17 6, .setField 10 10 1 17,
        .ifTrue 13 (seqList [.natOp 14 .sub 14 6, .setField 10 10 5 14]) .skip,
        .setField 0 0 14 10, .constNat 21 (2 ^ 32), .natOp 19 .mod 2 21, .constUnit 21, .mkTag 21 0 21,
        .mkTuple 18 [11, 23], .mkTuple 18 [19, 18], .mkTuple 18 [21, 18], .mkTuple 18 [22, 18],
        .mkTuple 18 [20, 18], .mkTuple 18 [19, 18], .mkTuple 18 [16, 18],
        .mkTag 18 4 18, .mkTuple 0 [0, 18]])])])]⟩

/-- `68`: `.genOPK u j o` (`fgGenOPKActiveGdh`). -/
@[expose] def gdhHandleGenOPKFn (opkMode : Bool) (opkIdxEff : Nat) : FFunc := ⟨4, 15, seqList [
  .getField 4 0 3, .call 5 idGdhFindOpkByKey [4, 1, 2, 3], .getTag 6 5, .constNat 7 1, .natOp 8 .eq 6 7,
  .ifTrue 8 (mkGdhNone 0 0 9 10) (seqList [.getField 9 0 14, .getField 10 9 2, .constBool 11 opkMode,
    .ifTrue 11 (seqList [.constNat 12 opkIdxEff, .natOp 11 .eq 10 12]) .skip,
    .randBytes 12 32, .call 13 (cryptoBaseId + idPrimX25519Base) [12],
    .ifTrue 11 (seqList [.constBytesLit 12 [], .getField 14 0 15, .getField 13 14 1]) .skip,
    .constBool 14 false, .mkTuple 6 [1, 2, 3, 12, 13, 14], .mkCons 4 6 4, .setField 0 0 3 4,
    .natOp 10 .add 10 7, .setField 9 9 2 10, .setField 0 0 14 9,
    .mkTag 6 2 13, .mkTuple 0 [0, 6]])]⟩

/-- `69`: Second half of `.initiateOPK`/`.initiateNoOPK` (`fgPatch`, session & counter updates).
    Args: `0=st, 1=hasOpk, 2=pack` where
    `pack = [0:sid, 1:uEntry, 2:bundle, 3:ekASk, 4:ekAPk, 5:ss, 6:kemCt, 7:isHonest, 8:fresh]`. -/
@[expose] def gdhInitFinishFn : FFunc := ⟨3, 24, seqList [
  .getField 3 2 0, .getField 4 2 1, .getField 5 2 2,
  .getField 6 2 3, .getField 7 2 4, .getField 8 2 5,
  .getField 9 4 1, .getField 10 4 2,
  .getField 11 5 0, .getField 12 5 1, .getField 13 12 0, .getField 12 12 1,
  .getField 14 12 0, .getField 12 12 1, .getField 12 12 1,
  .getField 15 12 0, .getField 12 12 1, .getField 16 12 0, .getField 12 12 1, .getField 17 12 0,
  .getField 18 0 2, .getField 19 0 10, .call 18 idLookupSpkSk [18, 19, 14],
  .call 19 idComputePos [9, 18, 10, 14],
  .constBytesLit 20 [],
  .call 21 idComputePos [6, 20, 7, 11],
  .call 22 idComputePos [6, 20, 7, 14],
  .getTag 23 15, .constNat 18 1, .natOp 9 .eq 23 18,
  .ifTrue 9
    (seqList [.getPay 23 15, .getField 23 23 1,
      .call 23 idComputePos [6, 20, 7, 23], .mkTag 23 1 23])
    (seqList [.constUnit 23, .mkTag 23 0 23]),
  .getField 12 0 11, .call 6 idFgFindMatch [19, 21, 22, 23, 8, 12],
  .getTag 9 6, .natOp 9 .eq 9 18,
    .ifTrue 9 (.getPay 6 6) (seqList [
      .call 6 (cryptoBaseId + idSampleDRKey96) [], .mkTuple 20 [19, 21, 22, 23, 8, 6],
      .mkCons 12 20 12, .setField 0 0 11 12, .getField 12 0 12, .mkCons 12 20 12, .setField 0 0 12 12]),
  .getTag 9 15, .natOp 9 .eq 9 18,
  .ifTrue 9 (seqList [.getPay 19 15, .getField 20 19 0, .mkTag 20 1 20, .getField 21 19 1, .mkTag 21 1 21])
    (seqList [.constUnit 20, .mkTag 20 0 20, .mov 21 20]),
  .getField 19 2 6, .mkTuple 22 [16, 19], .mkTuple 22 [20, 22], .mkTuple 22 [13, 22],
  .mkTuple 22 [7, 22], .mkTuple 22 [10, 22], .getField 23 2 8, .constBool 12 false,
  .mkTuple 20 [3, 11, 14, 21, 17, 10, 7, 19, 23, 6, 6, 12, 12],
  .getField 12 0 5, .call 19 idGdhFindPartner [12, 20], .getTag 9 19, .natOp 9 .eq 9 18,
  .ifTrue 9 (seqList [.getPay 19 19, .getField 19 19 10]) (.call 19 (cryptoBaseId + idSampleDRKey96) []),
  .setField 20 20 10 19, .getField 12 0 4, .mkCons 12 20 12, .setField 0 0 4 12,
  .getField 12 0 14, .getField 19 12 3, .natOp 19 .add 19 18, .setField 12 12 3 19,
  .ifTrue 1 (seqList [.getField 19 12 4, .natOp 19 .add 19 18, .setField 12 12 4 19]) .skip,
  .setField 0 0 14 12, .getField 23 2 7,
  .ifTrue 23 (seqList [.mkTag 21 5 22, .mkTuple 0 [0, 21]])
    (seqList [.mkTuple 21 [6, 22], .mkTag 21 6 21, .mkTuple 0 [0, 21]]) ]⟩

/-- `70`: `.initiateOPK`/`.initiateNoOPK` (`fgInitiateActiveGdh`).
    Args: `0=st, 1=hasOpk, 2=sid, 3=u, 4=bundle`. -/
@[expose] def gdhHandleInitiateFn (dhFlag opkMode : Bool) (ephIdxEff : Nat) : FFunc :=
  ⟨5, 24, seqList [
    .getField 5 4 0, .getField 6 4 1, .getField 6 6 1, .getField 7 6 0,
    .getField 6 6 1, .getField 8 6 0, .getField 6 6 1, .getField 9 6 0,
    .getField 6 6 1, .getField 6 6 1, .getField 10 6 0, .getField 11 6 1,
    .getTag 12 9, .constNat 13 1, .constNat 14 0,
    .ifTrue 1 (.natOp 15 .eq 12 13) (.natOp 15 .eq 12 14),
    .ifTrue 15 (seqList [
      .getField 16 0 4, .call 17 idGdhFindSessBySid [16, 2],
      .getTag 12 17, .natOp 15 .eq 12 14,
      .ifTrue 15 (seqList [
        .getField 16 0 1, .call 17 idGdhFindPrinById [16, 3],
        .getTag 12 17, .natOp 15 .eq 12 13,
        .ifTrue 15 (seqList [
          .getPay 17 17,
          .getField 18 0 2, .getField 19 0 3, .getField 20 0 10,
          .call 15 idGdhKoskBundleOk [16, 18, 19, 20, 4],
          .ifTrue 15 (seqList [
            .constBool 18 dhFlag, .boolNot 18 18,
            .ifTrue 18 (seqList [
              .getField 19 0 14, .constBool 20 opkMode, .constNat 21 ephIdxEff,
              .ifTrue 20
                (.ifTrue 1 (seqList [.getField 22 19 4, .natOp 18 .eq 22 21]) (.constBool 18 false))
                (seqList [.getField 22 19 3, .natOp 18 .eq 22 21]) ]) .skip,
            .randBytes 19 32, .randBytes 20 32,
            .call 21 idGdhFindHonestPrin [16, 5], .getTag 12 21, .natOp 12 .eq 12 13,
            .ifTrue 12
              (seqList [.getPay 21 21, .getField 22 21 2, .getField 23 21 3, .boolNot 23 23])
              (seqList [.mov 22 5, .constBool 23 false]),
            .call 15 (cryptoBaseId + idCheckBundleSigs) [22, 7, 8, 10, 11],
            .ifTrue 15 (seqList [
              .call 21 (cryptoBaseId + idPrimKemEncaps) [10, 20],
              .getTag 22 21, .natOp 15 .eq 22 13,
              .ifTrue 15 (seqList [
                .getPay 21 21, .getField 20 21 0, .getField 21 21 1,
                .call 22 (cryptoBaseId + idPrimX25519Base) [19],
                .ifTrue 18
                  (seqList [.constBytesLit 19 [], .getField 16 0 15, .getField 22 16 0])
                  .skip,
                .mkTuple 16 [2, 17, 4, 19, 22, 20, 21, 12, 23],
                .call 0 idGdhInitFinish [0, 1, 16] ])
                (mkGdhNone 0 0 22 23) ])
              (mkGdhNone 0 0 22 23) ])
            (mkGdhNone 0 0 22 23) ])
          (mkGdhNone 0 0 22 23) ])
        (mkGdhNone 0 0 22 23) ])
      (mkGdhNone 0 0 22 23) ]⟩

/-- `71`: Second half of `.acceptOPK`/`.acceptNoOPK` (`computePos`, `fgPatch`, partner, state update).
    Args: `0=st, 1=isOpk, 2=pack` where
    `pack = [0:k, 1:j, 2:oOrL, 3:kEntry, 4:bEntry, 5:oEntry, 6:hdr, 7:ss, 8:dh4Check, 9:senderHonest]`. -/
@[expose] def gdhAcceptFinishFn (opkMode : Bool) : FFunc := ⟨3, 24, seqList [
  .getField 3 2 0, .getField 4 2 1, .getField 5 2 2,
  .getField 6 2 3, .getField 7 2 4, .getField 8 2 5,
  .getField 9 2 6, .getField 10 2 7,
  .getField 11 9 0, .getField 12 9 1, .getField 13 12 0, .getField 12 12 1,
  .getField 14 12 0, .getField 12 12 1, .getField 12 12 1,
  .getField 15 12 0, .getField 16 12 1,
  .constBytesLit 17 [],
  .getField 18 7 2, .getField 19 7 3, .call 20 idComputePos [17, 18, 11, 19],
  .getField 21 6 1, .getField 22 6 2, .call 21 idComputePos [17, 21, 13, 22],
  .call 18 idComputePos [17, 18, 13, 19],
  .ifTrue 1
    (seqList [.constBool 23 opkMode,
      .ifTrue 23
        (seqList [.getField 12 8 3, .getField 23 8 4, .call 23 idComputePos [17, 12, 13, 23],
          .mkTag 23 1 23])
        (seqList [.getField 12 2 8, .call 23 (cryptoBaseId + idPrimIsCanonical) [12],
          .mkTuple 23 [12, 23], .mkTag 23 0 23, .mkTag 23 1 23])])
    (seqList [.constUnit 23, .mkTag 23 0 23]),
  .getField 12 0 11, .call 17 idFgFindMatch [20, 21, 18, 23, 10, 12],
  .getTag 9 17, .constNat 6 1, .natOp 9 .eq 9 6,
  .ifTrue 9 (.getPay 17 17) (seqList [
    .call 17 (cryptoBaseId + idSampleDRKey96) [], .mkTuple 20 [20, 21, 18, 23, 10, 17],
    .mkCons 12 20 12, .setField 0 0 11 12, .getField 12 0 12, .mkCons 12 20 12, .setField 0 0 12 12]),
  .ifTrue 1 (seqList [
    .getField 12 0 3, .call 12 idGdhMapConsumeOpk [12, 3, 4, 5], .setField 0 0 3 12,
    .mkTuple 12 [3, 4, 5], .getField 18 0 6, .mkCons 18 12 18, .setField 0 0 6 18,
    .mkTuple 18 [4, 5], .mkTuple 18 [3, 18], .mkTag 18 2 18, .getField 20 8 4, .mkTag 20 1 20])
    (seqList [.mkTuple 12 [3, 4, 5], .getField 18 0 7, .mkCons 18 12 18, .setField 0 0 7 18,
      .mkTuple 18 [4, 5], .mkTuple 18 [3, 18], .mkTag 18 3 18, .constUnit 20, .mkTag 20 0 20]),
  .mkTuple 12 [3, 15, 14, 13], .getField 21 0 8, .mkCons 21 12 21, .setField 0 0 8 21,
  .getField 21 7 5, .getField 23 2 9, .constBool 12 false,
  .mkTuple 18 [18, 22, 19, 20, 21, 11, 13, 16, 23, 17, 17, 12, 12],
  .getField 12 0 4, .call 19 idGdhFindPartner [12, 18], .getTag 9 19, .natOp 9 .eq 9 6,
  .ifTrue 9 (seqList [.getPay 19 19, .getField 19 19 10]) (.call 19 (cryptoBaseId + idSampleDRKey96) []),
  .setField 18 18 10 19, .getField 12 0 5, .mkCons 12 18 12, .setField 0 0 5 12,
  .ifTrue 23 (seqList [.constUnit 20, .mkTag 20 7 20, .mkTuple 0 [0, 20]])
    (seqList [.mkTag 20 8 17, .mkTuple 0 [0, 20]]) ]⟩

/-- `72`: `.acceptOPK`/`.acceptNoOPK` (`fgRunAcceptOPKGdh`, `fgRunAcceptOPKGdhOpk`, `fgRunAcceptNoOPKGdh`).
    Args: `0=st, 1=isOpk, 2=k, 3=j, 4=oOrL, 5=hdr`. -/
@[expose] def gdhHandleAcceptFn (opkMode : Bool) : FFunc := ⟨6, 24, seqList [
  .getField 6 5 0, .getField 15 5 1, .getField 7 15 0, .getField 15 15 1,
  .getField 8 15 0, .getField 15 15 1, .getField 9 15 0, .getField 15 15 1,
  .getField 10 15 0, .getField 16 15 1,
  .constNat 11 (2 ^ 32), .natOp 12 .mod 3 11, .natOp 13 .eq 8 12,
  .ifTrue 13 (.natOp 13 .eq 10 12) .skip,
  .ifTrue 13 (seqList [.bytesLen 14 6, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
  .ifTrue 13 (seqList [.bytesLen 14 7, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
  .ifTrue 13 (.ifTrue 1
    (seqList [.getTag 14 9, .constNat 15 1, .natOp 13 .eq 14 15,
      .ifTrue 13 (seqList [.getPay 14 9, .natOp 15 .mod 4 11, .natOp 13 .eq 14 15]) .skip])
    (seqList [.getTag 14 9, .constNat 15 0, .natOp 13 .eq 14 15])) .skip,
  .ifTrue 13 (seqList [.ifTrue 1 (.getField 14 0 6) (.getField 14 0 7),
    .call 15 idGdhHasTriple [14, 2, 3, 4], .boolNot 13 15,
    .ifTrue 13 (seqList [.getField 14 0 1, .call 15 idGdhFindHonestPrin [14, 6],
      .getTag 17 15, .constNat 11 1, .natOp 17 .eq 17 11, .mov 13 17,
      .ifTrue 13 .skip (seqList [.call 15 (cryptoBaseId + idPrimPow8) [6],
        .getField 12 0 10, .call 15 idFindSkByPow [12, 15], .getTag 15 15, .natOp 13 .eq 15 11]),
      .ifTrue 13 (seqList [.call 18 idGdhFindPrinById [14, 2], .getTag 15 18, .natOp 13 .eq 15 11,
        .ifTrue 13 (seqList [.getPay 18 18, .getField 15 0 2, .call 19 idGdhFindSpkByKey [15, 2, 3],
          .getTag 15 19, .natOp 13 .eq 15 11,
          .ifTrue 13 (seqList [.getPay 19 19,
            .ifTrue 1 (seqList [.getField 15 0 3, .call 20 idGdhFindOpkByKey [15, 2, 3, 4],
              .getTag 15 20, .natOp 13 .eq 15 11,
              .ifTrue 13 (seqList [.getPay 20 20, .getField 15 20 5, .boolNot 13 15]) .skip])
              (seqList [.constUnit 20, .constBool 13 true]),
            .ifTrue 13 (seqList [.getField 15 0 8, .call 15 idGdhHasSeenKyber [15, 2, 10, 8, 7], .boolNot 13 15,
              .ifTrue 13 (seqList [.call 13 (cryptoBaseId + idPrimIsCanonical) [7],
                .ifTrue 13 (seqList [.constNat 15 32, .constZeroBytes 15 15,
                  .call 12 (cryptoBaseId + idPrimX25519) [15, 6], .bytesEq 13 12 15, .boolNot 13 13,
                  .ifTrue 13 (seqList [.call 12 (cryptoBaseId + idPrimX25519) [15, 7], .bytesEq 13 12 15, .boolNot 13 13,
                    .ifTrue 13 (seqList [.constBytesLit 21 [],
                      .ifTrue 1 (seqList [.constBool 12 opkMode, .boolNot 12 12,
                        .ifTrue 12 (seqList [.getField 14 20 3, .call 21 (cryptoBaseId + idPrimX25519) [14, 7],
                          .bytesEq 13 21 15, .boolNot 13 13]) .skip]) .skip,
                      .ifTrue 13 (seqList [.getField 14 19 4, .call 22 (cryptoBaseId + idPrimKemDecaps) [14, 16],
                        .getTag 14 22, .natOp 13 .eq 14 11,
                        .ifTrue 13 (seqList [.getPay 22 22, .mkTuple 23 [2, 3, 4, 18, 19, 20, 5, 22, 21, 17],
                          .call 0 idGdhAcceptFinish [0, 1, 23]]) (mkGdhNone 0 0 22 23)])
                        (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)])
                  (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)])
            (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)])
    (mkGdhNone 0 0 22 23)]⟩

/-- `73`: `.testSession sid`. -/
@[expose] def gdhHandleTestSessFn : FFunc := ⟨2, 13, seqList [
  .getField 2 0 4, .call 3 idGdhFindSessBySid [2, 1], .getTag 4 3, .constNat 5 1, .natOp 6 .eq 4 5,
  .ifTrue 6 (seqList [
    .getPay 3 3, .getField 7 3 8, .getField 8 3 11, .boolNot 8 8, .getField 9 3 12, .boolNot 9 9,
    .ifTrue 7 (.ifTrue 8 (.mov 10 9) (.constBool 10 false)) (.constBool 10 false),
    .ifTrue 10 (seqList [
      .constBool 11 true, .call 2 idGdhMapMarkSess [2, 1, 11], .setField 0 0 4 2,
      .getField 11 0 0, .ifTrue 11 (.getField 12 3 9) (.getField 12 3 10),
      .mkTag 12 8 12, .mkTuple 0 [0, 12] ]) (mkGdhNone 0 0 11 12) ])
    (seqList [
      .getField 2 0 5, .call 3 idGdhFindSessBySid [2, 1], .getTag 4 3, .natOp 6 .eq 4 5,
      .ifTrue 6 (seqList [
        .getPay 3 3, .getField 7 3 8, .getField 8 3 11, .boolNot 8 8, .getField 9 3 12, .boolNot 9 9,
        .ifTrue 7 (.ifTrue 8 (.mov 10 9) (.constBool 10 false)) (.constBool 10 false),
        .ifTrue 10 (seqList [
          .constBool 11 true, .call 2 idGdhMapMarkSess [2, 1, 11], .setField 0 0 5 2,
          .getField 11 0 0, .ifTrue 11 (.getField 12 3 9) (.getField 12 3 10),
          .mkTag 12 8 12, .mkTuple 0 [0, 12] ]) (mkGdhNone 0 0 11 12) ])
        (mkGdhNone 0 0 11 12) ]) ]⟩

/-- `74`: `.revealSessionKey sid`. -/
@[expose] def gdhHandleRevealSessFn : FFunc := ⟨2, 11, seqList [
  .getField 2 0 4, .call 3 idGdhFindSessBySid [2, 1], .getTag 4 3, .constNat 5 1, .natOp 6 .eq 4 5,
  .ifTrue 6 (seqList [
    .getPay 3 3, .getField 7 3 11,
    .ifTrue 7 (mkGdhNone 0 0 8 9) (seqList [
      .constBool 8 false, .call 2 idGdhMapMarkSess [2, 1, 8], .setField 0 0 4 2,
      .getField 9 3 9, .mkTag 9 8 9, .mkTuple 0 [0, 9] ]) ])
    (seqList [
      .getField 2 0 5, .call 3 idGdhFindSessBySid [2, 1], .getTag 4 3, .natOp 6 .eq 4 5,
      .ifTrue 6 (seqList [
        .getPay 3 3, .getField 7 3 11,
        .ifTrue 7 (mkGdhNone 0 0 8 9) (seqList [
          .constBool 8 false, .call 2 idGdhMapMarkSess [2, 1, 8], .setField 0 0 5 2,
          .getField 9 3 9, .mkTag 9 8 9, .mkTuple 0 [0, 9] ]) ])
        (mkGdhNone 0 0 8 9) ]) ]⟩

/-- `75`: `.roQuery secrets` (`fgRoQueryGdh` with AVL `roTree` + `fgSessL` split!).
    Unparsed secrets & repeat parsed secrets run in `O(log(mOff + 1))` with `0` oracle queries;
    novel parsed secrets scan only `fgSessL` (`≤ M_sess`) instead of all of `fgL`. -/
@[expose] def gdhHandleRoQueryFn (modeEff : Nat) : FFunc := ⟨2, 22, seqList [
  .constNat 2 (modeOffset modeEff), .call 3 idExtractSlice32 [1, 2],
  .getField 4 0 13, .mkCons 4 3 4, .setField 0 0 13 4,
  .bytesLen 5 1, .constNat 6 160, .constNat 7 192, .natOp 8 .eq 5 6, .natOp 9 .eq 5 7,
  .ifTrue 8 (.constBool 10 true) (.mov 10 9),
  .ifTrue 10 (seqList [.constNat 11 0, .constNat 12 32, .bytesSlice 11 1 11 12,
    .constBytesLit 12 F_X25519, .bytesEq 10 11 12]) .skip,
  .ifTrue 10 (seqList [
      .getField 11 0 9, .call 12 (avlGetId avlBaseId) [11, 1],
      .getTag 13 12, .constNat 14 1, .natOp 15 .eq 13 14,
      .ifTrue 15 (seqList [.getPay 16 12, .mkTag 16 8 16, .mkTuple 0 [0, 16]])
        (seqList [.constNat 12 32, .constNat 13 64, .constNat 14 96, .constNat 15 128,
          .bytesSlice 16 1 12 12, .call 17 (cryptoBaseId + idPrimIsCanonical) [16],
          .mkTuple 16 [16, 17], .mkTag 16 0 16,
          .bytesSlice 17 1 13 12, .call 18 (cryptoBaseId + idPrimIsCanonical) [17],
          .mkTuple 17 [17, 18], .mkTag 17 0 17,
          .bytesSlice 18 1 14 12, .call 19 (cryptoBaseId + idPrimIsCanonical) [18],
          .mkTuple 18 [18, 19], .mkTag 18 0 18,
          .ifTrue 9 (seqList [.bytesSlice 19 1 15 12, .call 20 (cryptoBaseId + idPrimIsCanonical) [19],
              .mkTuple 19 [19, 20], .mkTag 19 0 19, .mkTag 19 1 19, .bytesSlice 20 1 6 12])
            (seqList [.constUnit 19, .mkTag 19 0 19, .bytesSlice 20 1 15 12]),
          .getField 21 0 12, .call 13 idFgFindMatch [16, 17, 18, 19, 20, 21],
          .getTag 14 13, .constNat 15 1, .natOp 14 .eq 14 15,
          .ifTrue 14 (seqList [.getPay 13 13, .mkTag 13 8 13, .mkTuple 0 [0, 13]])
            (seqList [.call 13 (cryptoBaseId + idSampleDRKey96) [],
              .call 11 (avlInsertId avlBaseId) [11, 1, 13], .setField 0 0 9 11,
              .mkTuple 21 [16, 17, 18, 19, 20, 13], .getField 14 0 11, .mkCons 14 21 14,
              .setField 0 0 11 14, .mkTag 13 8 13, .mkTuple 0 [0, 13]])])])
    (seqList [.getField 11 0 9, .call 12 idGdhEvalRo [11, 1], .getField 13 12 0,
      .getField 14 12 1, .setField 0 0 9 14, .mkTag 13 8 13, .mkTuple 0 [0, 13]])]⟩

/-- `76`: `.registerKey sk`. -/
@[expose] def gdhHandleRegisterKeyFn : FFunc := ⟨2, 9, seqList [
  .bytesLen 2 1, .constNat 3 32, .natOp 4 .eq 2 3,
  .ifTrue 4 (seqList [.call 5 (cryptoBaseId + idPrimX25519Base) [1],
    .call 6 (cryptoBaseId + idPrimPow8) [5], .mkTuple 7 [1, 6],
    .getField 8 0 10, .mkCons 8 7 8, .setField 0 0 10 8, .mkTag 5 2 5, .mkTuple 0 [0, 5]])
    (mkGdhNone 0 0 5 6)]⟩

/-- `77`: `.revealSpkSk u j`. -/
@[expose] def gdhHandleRevealSpkSkFn : FFunc := ⟨3, 9, seqList [
  .getField 3 0 2, .call 4 idGdhFindSpkByKey [3, 1, 2], .getTag 5 4, .constNat 6 1, .natOp 7 .eq 5 6,
  .ifTrue 7 (seqList [.getPay 4 4, .getField 8 4 2, .mkTag 8 10 8, .mkTuple 0 [0, 8]])
    (mkGdhNone 0 0 7 8)]⟩

/-! ## 6. Top-Level Entry Points (`78..80`) -/

/-- `78`: Entry 1 (`init`): takes `(U_in, V_in)` via `gdhInSchema`, samples `secb`, returns
    initial 16-field `GdhVMState` tuple with `roTree` at index `9`. -/
@[expose] def gdhInitFn (swapUV : Bool) (sigBudget0 : Nat) : FFunc := ⟨1, 13, seqList [
  .getField 1 0 0, .getField 2 0 1, .constBool 3 swapUV,
  .ifTrue 3 (seqList [.mov 4 2, .mov 5 1]) (seqList [.mov 4 1, .mov 5 2]), .mkTuple 6 [4, 5, 1],
  .randBytes 7 1, .constNat 8 0, .bytesAt 7 7 8, .constNat 9 2, .natOp 7 .mod 7 9,
  .constNat 9 1, .natOp 7 .eq 7 9, .mkNil 9, .constUnit 10, .mkTag 10 0 10,
  .constNat 11 sigBudget0, .mkTuple 12 [8, 8, 8, 8, 8, 11, 10],
  .mkTuple 0 [7, 9, 9, 9, 9, 9, 9, 9, 9, 10, 9, 9, 9, 9, 12, 6]]⟩

/-- `79`: Entry 2 (`handle`): dispatches `gq : KeyIndQuery S` (`tag == 9` `.roQuery` first,
    then balanced split at `tag < 6`). -/
@[expose] def gdhHandleFn : FFunc := ⟨2, 12, seqList [
  .getTag 2 1, .getPay 3 1, .constNat 4 9, .natOp 5 .eq 2 4,
  .ifTrue 5 (.call 0 idGdhHandleRoQuery [0, 3]) (seqList [
    .constNat 4 6, .natOp 5 .lt 2 4,
    .ifTrue 5 (seqList [.constNat 4 3, .natOp 5 .lt 2 4,
      .ifTrue 5 (seqList [.constNat 4 0, .natOp 5 .eq 2 4,
        .ifTrue 5 (.call 0 idGdhHandleInitPrin [0, 3]) (seqList [.constNat 4 1, .natOp 5 .eq 2 4,
        .ifTrue 5 (.call 0 idGdhHandleCorruptIK [0, 3])
          (seqList [.getField 6 3 0, .getField 7 3 1, .call 0 idGdhHandleGenSPK [0, 6, 7]])])])
      (seqList [.constNat 4 3, .natOp 5 .eq 2 4,
        .ifTrue 5 (seqList [.getField 6 3 0, .getField 7 3 1, .getField 8 7 0, .getField 9 7 1,
          .call 0 idGdhHandleGenOPK [0, 6, 8, 9]]) (seqList [.constNat 4 4, .natOp 5 .eq 2 4,
        .ifTrue 5 (seqList [.getField 6 3 0, .getField 7 3 1, .getField 8 7 0, .getField 9 7 1,
          .mkTuple 10 [6, 8], .mkTag 10 0 10, .constBool 11 true, .call 0 idGdhHandleInitiate [0, 11, 10, 6, 9]])
        (seqList [.getField 6 3 0, .getField 7 3 1, .getField 8 7 0, .getField 9 7 1,
          .mkTuple 10 [6, 8], .mkTag 10 1 10, .constBool 11 false, .call 0 idGdhHandleInitiate [0, 11, 10, 6, 9]])])])])
    (seqList [.constNat 4 10, .natOp 5 .lt 2 4,
      .ifTrue 5 (seqList [.constNat 4 6, .natOp 5 .eq 2 4,
        .ifTrue 5 (seqList [.getField 6 3 0, .getField 7 3 1, .getField 8 7 0, .getField 7 7 1,
          .getField 9 7 0, .getField 10 7 1, .constBool 11 true, .call 0 idGdhHandleAccept [0, 11, 6, 8, 9, 10]])
        (seqList [.constNat 4 7, .natOp 5 .eq 2 4,
        .ifTrue 5 (seqList [.getField 6 3 0, .getField 7 3 1, .getField 8 7 0, .getField 7 7 1,
          .getField 9 7 0, .getField 10 7 1, .constBool 11 false, .call 0 idGdhHandleAccept [0, 11, 6, 8, 9, 10]])
        (.call 0 idGdhHandleTestSess [0, 3])])])
      (seqList [.constNat 4 10, .natOp 5 .eq 2 4,
        .ifTrue 5 (mkGdhNone 0 0 6 7) (seqList [.constNat 4 11, .natOp 5 .eq 2 4,
        .ifTrue 5 (.call 0 idGdhHandleRevealSess [0, 3]) (seqList [.constNat 4 12, .natOp 5 .eq 2 4,
        .ifTrue 5 (.call 0 idGdhHandleRegisterKey [0, 3])
          (seqList [.getField 6 3 0, .getField 7 3 1, .call 0 idGdhHandleRevealSpkSk [0, 6, 7]])])])])])])]⟩

/-- `80`: Entry 3 (`finish`): extracts DH solution `Z : Bytes` matching `fgKeyInd1KeyActiveFinish`. -/
@[expose] def gdhFinishFn (modeEff : Nat) : FFunc := ⟨2, 12, seqList [
  .getField 2 0 15, .getField 3 2 0, .getField 4 2 1, .getField 5 0 13,
  .call 6 idFindDdhCand [3, 4, 5], .getTag 7 6, .constNat 8 1, .natOp 9 .eq 7 8,
  .ifTrue 9 (.getPay 0 6) (seqList [.constNat 7 modeEff, .constNat 9 0, .natOp 7 .eq 7 9,
    .ifTrue 7 (seqList [.getField 9 0 2, .call 10 idSpkPows [9], .getField 11 0 10,
      .getField 6 0 4, .call 6 idScanInitDh1 [3, 4, 10, 11, 6], .getTag 7 6, .natOp 7 .eq 7 8,
      .ifTrue 7 (.getPay 0 6) (seqList [.getField 6 0 5, .call 6 idScanRespDh1 [3, 4, 9, 6],
        .getTag 7 6, .natOp 7 .eq 7 8,
        .ifTrue 7 (.getPay 0 6) (seqList [.constNat 10 32, .constZeroBytes 0 10])])])
      (seqList [.constNat 10 32, .constZeroBytes 0 10])])]⟩

/-! ## 7. Full `gdhFProg` Assembly & Structural Properties -/

@[expose] def gdhTailFnsRaw (swapUV prinFlag dhFlag opkMode : Bool)
    (prinIdxEff spkIdxEff opkIdxEff ephIdxEff modeEff sigB : Nat) : Array FFunc :=
  #[ findSpkByKeyFn, findOpkByKeyFn, hasTripleFn, hasSeenKyberFn, findPrinByIdFn,
     findHonestPrinFn, isGameSpkFn, isGameOpkFn, revListFn, sidEqFn, sessionPartnerFn,
     findPartnerFn, gdhFindSessBySidFn, gdhMapCorruptPrinFn, gdhMapConsumeOpkFn,
     gdhMapMarkSessFn, evalRoFn, findSkByPowFn, gdhKoskBundleOkFn, lookupSpkSkFn,
     computePosFn, ddhEqFn, fgEntryMatchesFn, fgFindMatchFn, extractSlice32Fn, spkPowsFn,
     findDdhCandFn, scanInitDh1Fn, scanRespDh1Fn, gdhHandleInitPrinFn prinFlag prinIdxEff,
     gdhHandleCorruptIKFn, gdhHandleGenSPKFn spkIdxEff, gdhHandleGenOPKFn opkMode opkIdxEff,
     gdhInitFinishFn, gdhHandleInitiateFn dhFlag opkMode ephIdxEff, gdhAcceptFinishFn opkMode,
     gdhHandleAcceptFn opkMode, gdhHandleTestSessFn, gdhHandleRevealSessFn,
     gdhHandleRoQueryFn modeEff, gdhHandleRegisterKeyFn, gdhHandleRevealSpkSkFn,
     gdhInitFn swapUV sigB, gdhHandleFn, gdhFinishFn modeEff ]

@[expose] def gdhTailFns (cfg : GdhCfg) (S : Setup) (b : QueryBudget) : Array FFunc :=
  gdhTailFnsRaw cfg.swapUV cfg.prinFlag cfg.dhFlag cfg.opkMode
    (effIdx cfg.prinIdx b) (effIdx cfg.spkIdx b) (effIdx cfg.opkIdx b)
    (effIdx cfg.ephIdx b) (effMode cfg.mode) (activeSigBudget S b)

/-- Complete `81`-function pure `FunVM` program for the `KeyInd` `GapDhWithSign` reduction. -/
@[expose] def gdhFProg (cfg : GdhCfg) (S : Setup) (b : QueryBudget) : FProg :=
  avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId ++ gdhTailFns cfg S b

private theorem avlFns_size_eq : (avlFns avlBaseId).size = 5 := rfl
private theorem gdhTailFns_size_eq (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    (gdhTailFns cfg S b).size = 45 := rfl
private theorem gdhPre_size_eq :
    (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId).size = 36 := by
  rw [Array.size_append, avlFns_size_eq, primSigDdhCryptoFns_size]; rfl

theorem gdhFProg_array_size (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    Array.size (gdhFProg cfg S b) = gdhFProgCount := by
  unfold gdhFProg
  rw [Array.size_append, gdhPre_size_eq, gdhTailFns_size_eq]; rfl

theorem gdhFProg_hasAvlFns (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    HasAvlFns (gdhFProg cfg S b) avlBaseId := by
  intro i hi
  have hi5 : i < 5 := hi
  have hPre : i < (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId).size := by
    rw [gdhPre_size_eq]; exact Nat.lt_trans hi5 (by decide)
  rw [show avlBaseId + i = i from Nat.zero_add i, gdhFProg,
    Array.getElem?_append_left hPre, Array.getElem?_append_left hi,
    Array.getElem?_eq_getElem hi]

theorem gdhFProg_primSigDdhInstalled (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    PrimSigDdhInstalled cryptoBaseId (gdhFProg cfg S b) := by
  intro i hi
  have hPre : cryptoBaseId + i < (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId).size := by
    rw [gdhPre_size_eq]; exact Nat.add_lt_add_left hi 5
  have hGe : (avlFns avlBaseId).size ≤ cryptoBaseId + i := by
    rw [avlFns_size_eq]; exact Nat.le_add_right 5 i
  have hiSz : i < Array.size (primSigDdhCryptoFns cryptoBaseId) := by
    rw [primSigDdhCryptoFns_size]; exact hi
  rw [gdhFProg, Array.getElem?_append_left hPre, Array.getElem?_append_right hGe,
    avlFns_size_eq, show cryptoBaseId + i - 5 = i from Nat.add_sub_cancel_left 5 i,
    Array.getElem?_eq_getElem hiSz]

theorem gdhFProg_getElem_tail (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {k : Nat} (hk : k < 45) :
    (gdhFProg cfg S b)[36 + k]? = some ((gdhTailFns cfg S b)[k]'(by rw [gdhTailFns_size_eq]; exact hk)) := by
  have hGe : (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId).size ≤ 36 + k := by
    rw [gdhPre_size_eq]; exact Nat.le_add_right 36 k
  have hkSz : k < (gdhTailFns cfg S b).size := by rw [gdhTailFns_size_eq]; exact hk
  rw [gdhFProg, Array.getElem?_append_right hGe, gdhPre_size_eq,
    Nat.add_sub_cancel_left, Array.getElem?_eq_getElem hkSz]

/-! ## 8. Constant Size, `nLocals`, `arity`, and Static Well-Formedness -/

private def eraseConsts : FStmt → FStmt
  | .seq s1 s2 => .seq (eraseConsts s1) (eraseConsts s2)
  | .ifTrue c sT sE => .ifTrue c (eraseConsts sT) (eraseConsts sE)
  | .whileTrue c body => .whileTrue c (eraseConsts body)
  | .constNat d _ => .constNat d 0
  | .constBool d _ => .constBool d false
  | s => s

private def eraseConstsFn (fn : FFunc) : FFunc :=
  { fn with body := eraseConsts fn.body }

private theorem eraseConsts_size : ∀ s : FStmt, (eraseConsts s).size = s.size
  | .seq s1 s2 => by simp only [eraseConsts, FStmt.size, eraseConsts_size s1, eraseConsts_size s2]
  | .ifTrue _ sT sE => by simp only [eraseConsts, FStmt.size, eraseConsts_size sT, eraseConsts_size sE]
  | .whileTrue _ body => by simp only [eraseConsts, FStmt.size, eraseConsts_size body]
  | .skip | .mov _ _ | .constUnit _ | .constBool _ _ | .constNat _ _ | .constZeroBytes _ _
  | .constBytesLit _ _ | .natOp _ _ _ _ | .boolNot _ _ | .mkTuple _ _ | .getField _ _ _
  | .setField _ _ _ _ | .mkTag _ _ _ | .getTag _ _ | .getPay _ _ | .mkNil _ | .mkCons _ _ _
  | .isNil _ _ | .head _ _ | .tail _ _ | .bytesLen _ _ | .bytesEq _ _ _ | .bytesLt _ _ _
  | .bytesConcat _ _ _ | .bytesSlice _ _ _ _ | .bytesXor _ _ _ | .bytesAt _ _ _
  | .bytesOfByte _ _ | .randBytes _ _ | .call _ _ _ | .oracle _ _ _ _ _ _ => rfl

private theorem eraseConsts_maxVar : ∀ s : FStmt, (eraseConsts s).maxVar = s.maxVar
  | .seq s1 s2 => by simp only [eraseConsts, FStmt.maxVar, eraseConsts_maxVar s1, eraseConsts_maxVar s2]
  | .ifTrue _ sT sE => by simp only [eraseConsts, FStmt.maxVar, eraseConsts_maxVar sT, eraseConsts_maxVar sE]
  | .whileTrue _ body => by simp only [eraseConsts, FStmt.maxVar, eraseConsts_maxVar body]
  | .skip | .mov _ _ | .constUnit _ | .constBool _ _ | .constNat _ _ | .constZeroBytes _ _
  | .constBytesLit _ _ | .natOp _ _ _ _ | .boolNot _ _ | .mkTuple _ _ | .getField _ _ _
  | .setField _ _ _ _ | .mkTag _ _ _ | .getTag _ _ | .getPay _ _ | .mkNil _ | .mkCons _ _ _
  | .isNil _ _ | .head _ _ | .tail _ _ | .bytesLen _ _ | .bytesEq _ _ _ | .bytesLt _ _ _
  | .bytesConcat _ _ _ | .bytesSlice _ _ _ _ | .bytesXor _ _ _ | .bytesAt _ _ _
  | .bytesOfByte _ _ | .randBytes _ _ | .call _ _ _ | .oracle _ _ _ _ _ _ => rfl

private def AllConstNat (P : Nat → Prop) : FStmt → Prop
  | .seq s1 s2 => AllConstNat P s1 ∧ AllConstNat P s2
  | .ifTrue _ sT sE => AllConstNat P sT ∧ AllConstNat P sE
  | .whileTrue _ body => AllConstNat P body
  | .constNat _ n => P n
  | _ => True

private def tailSkeletonsList : List FFunc :=
  (gdhTailFnsRaw false false false false 0 0 0 0 0 0).toList.map eraseConstsFn

private def gdhAritiesList : List Nat :=
  ((avlFns avlBaseId).toList ++ (primSigDdhCryptoFns cryptoBaseId).toList ++
    tailSkeletonsList).map FFunc.arity

private def checkTailMeta : FStmt → Bool
  | .seq s1 s2 => checkTailMeta s1 && checkTailMeta s2
  | .ifTrue _ sT sE => checkTailMeta sT && checkTailMeta sE
  | .whileTrue _ body => checkTailMeta body
  | .constNat _ _ => true
  | .getField _ _ n | .setField _ _ n _ | .mkTag _ n _ | .randBytes _ n => Nat.ble n 256
  | .constBytesLit _ bs => Nat.ble bs.length 256
  | .mkTuple _ args => Nat.ble args.length 256
  | .call _ fnId args =>
      match gdhAritiesList[fnId]? with
      | some ar => Nat.beq args.length ar
      | none => false
  | .oracle _ _ _ _ _ _ => false
  | _ => true

private theorem fits_of_le {w n m : Nat} (hle : n ≤ m) (hm : Fits w m) : Fits w n :=
  Nat.lt_of_le_of_lt hle hm

private theorem fits_256 {w : Nat} (hw : 64 ≤ w) : Fits w 256 :=
  Nat.lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right Nat.zero_lt_two hw)

private theorem fits_pow32 {w : Nat} (hw : 64 ≤ w) : Fits w (2 ^ 32) :=
  Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right Nat.one_lt_two (by decide))
    (Nat.pow_le_pow_right Nat.zero_lt_two hw)

private theorem checkTailMeta_sound {w : Nat} (hw : 64 ≤ w) {arities : Array Nat}
    (hArEq : arities.toList = gdhAritiesList) :
    ∀ (s : FStmt), checkTailMeta (eraseConsts s) = true →
      AllConstNat (Fits w) s → s.wfMeta arities w
  | .seq s1 s2, hc, hcn => by
      simp only [eraseConsts, checkTailMeta, Bool.and_eq_true] at hc
      exact ⟨checkTailMeta_sound hw hArEq s1 hc.1 hcn.1, checkTailMeta_sound hw hArEq s2 hc.2 hcn.2⟩
  | .ifTrue _ sT sE, hc, hcn => by
      simp only [eraseConsts, checkTailMeta, Bool.and_eq_true] at hc
      exact ⟨checkTailMeta_sound hw hArEq sT hc.1 hcn.1, checkTailMeta_sound hw hArEq sE hc.2 hcn.2⟩
  | .whileTrue _ body, hc, hcn => by
      simp only [eraseConsts, checkTailMeta] at hc
      exact checkTailMeta_sound hw hArEq body hc hcn
  | .constNat _ _, _, hcn => hcn
  | .getField _ _ n, hc, _ => fits_of_le (Nat.le_of_ble_eq_true hc) (fits_256 hw)
  | .setField _ _ n _, hc, _ => fits_of_le (Nat.le_of_ble_eq_true hc) (fits_256 hw)
  | .mkTag _ n _, hc, _ => fits_of_le (Nat.le_of_ble_eq_true hc) (fits_256 hw)
  | .randBytes _ n, hc, _ => fits_of_le (Nat.le_of_ble_eq_true hc) (fits_256 hw)
  | .constBytesLit _ bs, hc, _ => fits_of_le (Nat.le_of_ble_eq_true hc) (fits_256 hw)
  | .mkTuple _ args, hc, _ => fits_of_le (Nat.le_of_ble_eq_true hc) (fits_256 hw)
  | .call _ fnId args, hc, _ => by
      simp only [eraseConsts, checkTailMeta] at hc
      cases hAr : gdhAritiesList[fnId]? with
      | none => rw [hAr] at hc; exact nomatch hc
      | some ar =>
        rw [hAr] at hc
        refine ⟨ar, ?_, Nat.beq_eq.mp hc⟩
        rw [← Array.getElem?_toList, hArEq, hAr]
  | .oracle _ _ _ _ _ _, hc, _ => nomatch hc
  | .skip, _, _ | .mov _ _, _, _ | .constUnit _, _, _ | .constBool _ _, _, _
  | .constZeroBytes _ _, _, _ | .natOp _ _ _ _, _, _ | .boolNot _ _, _, _
  | .getTag _ _, _, _ | .getPay _ _, _, _ | .mkNil _, _, _ | .mkCons _ _ _, _, _
  | .isNil _ _, _, _ | .head _ _, _, _ | .tail _ _, _, _ | .bytesLen _ _, _, _
  | .bytesEq _ _ _, _, _ | .bytesLt _ _ _, _, _ | .bytesConcat _ _ _, _, _
  | .bytesSlice _ _ _ _, _, _ | .bytesXor _ _ _, _, _ | .bytesAt _ _ _, _, _
  | .bytesOfByte _ _, _, _ => trivial

private theorem gdhTailFns_toList_eraseConsts (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    (gdhTailFns cfg S b).toList.map eraseConstsFn = tailSkeletonsList := rfl

private theorem gdhFProg_arities_toList (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    ((gdhFProg cfg S b).map FFunc.arity).toList = gdhAritiesList := by
  have h1 : (gdhTailFns cfg S b).toList.map FFunc.arity = tailSkeletonsList.map FFunc.arity := by
    rw [← gdhTailFns_toList_eraseConsts cfg S b, List.map_map]; rfl
  simp only [gdhFProg, gdhAritiesList, Array.toList_map, Array.toList_append, List.map_append, h1]

/-- Exact constant AST size of `gdhFProg cfg S b` (independent of `cfg, S, b`). -/
@[expose] def gdhFProgSizeConst : Nat :=
  FProg.size (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId ++
    gdhTailFnsRaw false false false false 0 0 0 0 0 0)

private theorem list_foldl_size_map_eraseConsts (l : List FFunc) (init : Nat) :
    l.foldl (fun acc f => acc + f.body.size) init =
    (l.map eraseConstsFn).foldl (fun acc f => acc + f.body.size) init := by
  induction l generalizing init with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.foldl_cons, eraseConstsFn, eraseConsts_size]
    exact ih (init + f.body.size)

theorem gdhFProg_size (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    FProg.size (gdhFProg cfg S b) = gdhFProgSizeConst := by
  unfold gdhFProgSizeConst gdhFProg
  unfold FProg.size
  simp only [← Array.foldl_toList, Array.toList_append, List.foldl_append]
  rw [list_foldl_size_map_eraseConsts (gdhTailFns cfg S b).toList,
    gdhTailFns_toList_eraseConsts,
    list_foldl_size_map_eraseConsts (gdhTailFnsRaw false false false false 0 0 0 0 0 0).toList]
  rfl

private def checkTailFnStruct (f : FFunc) : Bool :=
  Nat.ble 1 f.nLocals && Nat.ble f.arity f.nLocals && Nat.ble f.nLocals 256 &&
  Nat.ble f.body.maxVar f.nLocals && checkTailMeta f.body

set_option maxRecDepth 2048 in
private theorem tailSkeletons_struct_ok :
    tailSkeletonsList.all checkTailFnStruct = true := rfl

private def checkConstExcept (extra : Nat) : FStmt → Bool
  | .seq s1 s2 => checkConstExcept extra s1 && checkConstExcept extra s2
  | .ifTrue _ sT sE => checkConstExcept extra sT && checkConstExcept extra sE
  | .whileTrue _ body => checkConstExcept extra body
  | .constNat _ n => Nat.ble n 256 || Nat.beq n (2 ^ 32) || Nat.beq n extra
  | _ => true

private theorem allConstNat_of_except {w extra : Nat} (hw : 64 ≤ w) (hEx : Fits w extra) :
    ∀ s : FStmt, checkConstExcept extra s = true → AllConstNat (Fits w) s
  | .seq s1 s2, h => by
      simp only [checkConstExcept, Bool.and_eq_true] at h
      exact ⟨allConstNat_of_except hw hEx s1 h.1, allConstNat_of_except hw hEx s2 h.2⟩
  | .ifTrue _ sT sE, h => by
      simp only [checkConstExcept, Bool.and_eq_true] at h
      exact ⟨allConstNat_of_except hw hEx sT h.1, allConstNat_of_except hw hEx sE h.2⟩
  | .whileTrue _ body, h => allConstNat_of_except hw hEx body h
  | .constNat _ n, h => by
      simp only [checkConstExcept, Bool.or_eq_true] at h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl hle => exact fits_of_le (Nat.le_of_ble_eq_true hle) (fits_256 hw)
        | inr heq => rw [Nat.beq_eq.mp heq]; exact fits_pow32 hw
      | inr heq => rw [Nat.beq_eq.mp heq]; exact hEx
  | .skip, _ | .mov _ _, _ | .constUnit _, _ | .constBool _ _, _
  | .constZeroBytes _ _, _ | .constBytesLit _ _, _ | .natOp _ _ _ _, _ | .boolNot _ _, _
  | .mkTuple _ _, _ | .getField _ _ _, _ | .setField _ _ _ _, _ | .mkTag _ _ _, _
  | .getTag _ _, _ | .getPay _ _, _ | .mkNil _, _ | .mkCons _ _ _, _ | .isNil _ _, _
  | .head _ _, _ | .tail _ _, _ | .bytesLen _ _, _ | .bytesEq _ _ _, _ | .bytesLt _ _ _, _
  | .bytesConcat _ _ _, _ | .bytesSlice _ _ _ _, _ | .bytesXor _ _ _, _ | .bytesAt _ _ _, _
  | .bytesOfByte _ _, _ | .randBytes _ _, _ | .call _ _ _, _ | .oracle _ _ _ _ _ _, _ => trivial

private def staticTailPrefixList : List FFunc :=
  (gdhTailFnsRaw false false false false 0 0 0 0 0 0).toList.take 29

private theorem staticTailPrefix_const_ok :
    staticTailPrefixList.all (fun f => checkConstExcept 0 f.body) = true := rfl

private theorem staticOther_const_ok :
    ([gdhHandleCorruptIKFn, gdhInitFinishFn, gdhHandleTestSessFn, gdhHandleRevealSessFn,
      gdhHandleRegisterKeyFn, gdhHandleRevealSpkSkFn, gdhHandleFn].all
      (fun f => checkConstExcept 0 f.body)) = true := rfl

private theorem list_all_get {α : Type} {p : α → Bool} {l : List α}
    (hall : l.all p = true) {i : Nat} (hi : i < l.length) : p l[i] = true :=
  List.all_eq_true.mp hall l[i] (List.getElem_mem hi)

private theorem tailFns_allConstNat {w : Nat} (hw : 64 ≤ w) (cfg : GdhCfg) (S : Setup)
    (b : QueryBudget) (hQ : Fits w (b.q_total + 1)) :
    ∀ k (hk : k < 45), AllConstNat (Fits w) ((gdhTailFns cfg S b)[k]'(by rw [gdhTailFns_size_eq]; exact hk)).body := by
  intro k hk
  have h0 : Fits w 0 := fits_of_le (Nat.zero_le 256) (fits_256 hw)
  by_cases h29 : k < 29
  · have hEq : (gdhTailFns cfg S b)[k]'(by rw [gdhTailFns_size_eq]; exact hk) =
        staticTailPrefixList[k]'(by exact h29) := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | rfl | exact absurd h29 (Nat.not_lt_of_ge (Nat.le_add_left 29 _))
    rw [hEq]
    exact allConstNat_of_except hw h0 _ (list_all_get staticTailPrefix_const_ok h29)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h29)
    have hm : m < 16 := Nat.lt_of_add_lt_add_left (show 29 + m < 29 + 16 from hk)
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · exact allConstNat_of_except hw (fits_of_le (effIdx_le cfg.prinIdx b) hQ) _ (by
        simp [gdhTailFns, gdhTailFnsRaw, gdhHandleInitPrinFn, checkConstExcept, seqList, mkGdhNone])
    · exact allConstNat_of_except hw h0 _ (list_all_get staticOther_const_ok (i := 0) (by decide))
    · exact allConstNat_of_except hw (fits_of_le (effIdx_le cfg.spkIdx b) hQ) _ (by
        simp [gdhTailFns, gdhTailFnsRaw, gdhHandleGenSPKFn, checkConstExcept, seqList, mkGdhNone])
    · exact allConstNat_of_except hw (fits_of_le (effIdx_le cfg.opkIdx b) hQ) _ (by
        simp [gdhTailFns, gdhTailFnsRaw, gdhHandleGenOPKFn, checkConstExcept, seqList, mkGdhNone])
    · exact allConstNat_of_except hw h0 _ (list_all_get staticOther_const_ok (i := 1) (by decide))
    · exact allConstNat_of_except hw (fits_of_le (effIdx_le cfg.ephIdx b) hQ) _ (by
        simp [gdhTailFns, gdhTailFnsRaw, gdhHandleInitiateFn, checkConstExcept, seqList, mkGdhNone])
    · exact allConstNat_of_except hw h0 _ (by cases cfg.opkMode <;> rfl)
    · exact allConstNat_of_except hw h0 _ (by cases cfg.opkMode <;> rfl)
    · exact allConstNat_of_except hw h0 _ (list_all_get staticOther_const_ok (i := 2) (by decide))
    · exact allConstNat_of_except hw h0 _ (list_all_get staticOther_const_ok (i := 3) (by decide))
    · have hoff : Nat.ble (modeOffset (effMode cfg.mode)) 256 = true :=
        Nat.ble_eq.mpr (Nat.le_trans (modeOffset_le _) (by decide))
      exact allConstNat_of_except hw h0 _ (by
        simp [gdhTailFns, gdhTailFnsRaw, gdhHandleRoQueryFn, checkConstExcept, seqList, hoff])
    · exact allConstNat_of_except hw h0 _ (list_all_get staticOther_const_ok (i := 4) (by decide))
    · exact allConstNat_of_except hw h0 _ (list_all_get staticOther_const_ok (i := 5) (by decide))
    · have hSig : activeSigBudget S b ≤ b.q_total + 1 :=
        Nat.le_trans (Nat.min_le_left _ _) (Nat.le_succ _)
      exact allConstNat_of_except hw (fits_of_le hSig hQ) _ (by
        simp [gdhTailFns, gdhTailFnsRaw, gdhInitFn, checkConstExcept, seqList])
    · exact allConstNat_of_except hw h0 _ (list_all_get staticOther_const_ok (i := 6) (by decide))
    · have hme : Nat.ble (effMode cfg.mode) 256 = true :=
        Nat.ble_eq.mpr (Nat.le_trans (effMode_le _) (by decide))
      exact allConstNat_of_except hw h0 _ (by
        simp [gdhTailFns, gdhTailFnsRaw, gdhFinishFn, checkConstExcept, seqList, hme])
    · exact absurd hm (Nat.not_lt_of_ge (Nat.le_add_left 16 _))

private theorem tailSkeletons_get (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {k : Nat} (hk : k < 45) :
    tailSkeletonsList[k]'(by exact hk) =
      eraseConstsFn ((gdhTailFns cfg S b)[k]'(by rw [gdhTailFns_size_eq]; exact hk)) := by
  have hkLen : k < (gdhTailFns cfg S b).toList.length := by
    rw [Array.length_toList, gdhTailFns_size_eq]; exact hk
  have hkMap : k < ((gdhTailFns cfg S b).toList.map eraseConstsFn).length := by
    rw [List.length_map]; exact hkLen
  have hM : tailSkeletonsList = (gdhTailFns cfg S b).toList.map eraseConstsFn :=
    (gdhTailFns_toList_eraseConsts cfg S b).symm
  calc tailSkeletonsList[k]'hk
      = ((gdhTailFns cfg S b).toList.map eraseConstsFn)[k]'hkMap := by
          cases hM; rfl
    _ = eraseConstsFn ((gdhTailFns cfg S b).toList[k]'hkLen) := List.getElem_map _
    _ = eraseConstsFn ((gdhTailFns cfg S b)[k]'(by rw [gdhTailFns_size_eq]; exact hk)) := rfl

private theorem array_lt_of_getElem?_eq_some {α : Type} {xs : Array α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.size := by
  by_contra hge
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  exact nomatch h

private theorem gdhFProg_elem_cases (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {i : Nat} {fn : FFunc} (hfn : (gdhFProg cfg S b)[i]? = some fn) :
    (∃ (h5 : i < 5), fn = (avlFns avlBaseId)[i]'(by rw [avlFns_size_eq]; exact h5)) ∨
    (∃ (j : Nat) (hj : j < primSigDdhCryptoFnsCount),
      fn = (primSigDdhCryptoFns cryptoBaseId)[j]'(by rw [primSigDdhCryptoFns_size]; exact hj)) ∨
    (∃ (k : Nat) (hk : k < 45),
      fn = (gdhTailFns cfg S b)[k]'(by rw [gdhTailFns_size_eq]; exact hk)) := by
  have hi81 : i < 81 := by
    have hi := array_lt_of_getElem?_eq_some hfn
    rw [gdhFProg_array_size] at hi; exact hi
  by_cases h5 : i < 5
  · left; refine ⟨h5, ?_⟩
    have hL := (gdhFProg_hasAvlFns cfg S b) i h5
    rw [show avlBaseId + i = i from Nat.zero_add i, hfn] at hL
    exact Option.some.inj hL
  · by_cases h36 : i < 36
    · right; left
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h5)
      have hj : j < primSigDdhCryptoFnsCount :=
        Nat.lt_of_add_lt_add_left (show 5 + j < 5 + 31 from h36)
      refine ⟨j, hj, ?_⟩
      have hL := (gdhFProg_primSigDdhInstalled cfg S b) j hj
      dsimp only [cryptoBaseId] at hL
      rw [hfn] at hL; exact Option.some.inj hL
    · right; right
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h36)
      have hk : k < 45 := Nat.lt_of_add_lt_add_left (show 36 + k < 36 + 45 from hi81)
      refine ⟨k, hk, ?_⟩
      have hL := gdhFProg_getElem_tail cfg S b hk
      rw [hfn] at hL; exact Option.some.inj hL

theorem gdhFProg_wf {w : Nat} (hw : 64 ≤ w) (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (hQ : Fits w (b.q_total + 1)) : FProg.wf w (gdhFProg cfg S b) := by
  refine ⟨?_, ?_⟩
  · rw [gdhFProg_array_size]; exact fits_of_le (by decide : 81 ≤ 256) (fits_256 hw)
  · intro i hi
    rcases gdhFProg_elem_cases cfg S b (Array.getElem?_eq_getElem hi) with
      ⟨h5, hEq⟩ | ⟨j, hj, hEq⟩ | ⟨k, hk, hEq⟩
    · rw [hEq]
      exact avlFns_wf_of_hasAvlFns (gdhFProg_hasAvlFns cfg S b)
        (fits_of_le (by decide : avlMaxLocals ≤ 256) (fits_256 hw)) i h5
    · rw [hEq]
      exact primSigDdhCryptoFns_wf_in (Nat.le_trans (by decide : 20 ≤ 64) hw)
        (gdhFProg_primSigDdhInstalled cfg S b) j (by rw [primSigDdhCryptoFns_size]; exact hj)
    · rw [hEq]
      have hSt := list_all_get tailSkeletons_struct_ok (i := k) hk
      rw [tailSkeletons_get cfg S b hk] at hSt
      simp only [checkTailFnStruct, eraseConstsFn, Bool.and_eq_true] at hSt
      refine ⟨Nat.le_of_ble_eq_true hSt.1.1.1.1, Nat.le_of_ble_eq_true hSt.1.1.1.2,
        fits_of_le (Nat.le_of_ble_eq_true hSt.1.1.2) (fits_256 hw), ?_, ?_⟩
      · rw [← eraseConsts_maxVar]; exact Nat.le_of_ble_eq_true hSt.1.2
      · exact checkTailMeta_sound hw (gdhFProg_arities_toList cfg S b) _ hSt.2
          (tailFns_allConstNat hw cfg S b hQ k hk)

theorem gdhFProg_wf_of_ramWidthOK {S : Setup} {b : QueryBudget} {w T_A nIO : Nat}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO)
    (cfg : GdhCfg) : FProg.wf w (gdhFProg cfg S b) :=
  gdhFProg_wf hWin.1 cfg S b (fits_qTotal_succ_of_ramWidthOK hWin hOK)

/-! ## 9. Uniform `nLocals`, `arity`, and `body.size` Bounds -/

private def checkFnStats (f : FFunc) : Bool :=
  Nat.ble f.nLocals 29 && Nat.ble f.arity 6 && Nat.ble f.body.size 512

private theorem avlFns_stats_ok : (avlFns avlBaseId).toList.all checkFnStats = true := rfl
private theorem primSigDdhQuerySchema_size :
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.primSigDdhQuerySchema.size = 67 := by
  simp [Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.primSigDdhQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primQueryBranches,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.sigAndDdhQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.sigQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib.ddhQuerySchema,
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.messageKeysSchema,
    WireSchema.size, WireSchema.sizeList]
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
    WireSchema.size, WireSchema.sizeList]
private theorem primSigDdhFns_stats_ok :
    (primSigDdhCryptoFns cryptoBaseId).toList.all checkFnStats = true := by
  simp only [primSigDdhCryptoFns, checkFnStats, List.all_cons, List.all_nil,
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
    Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.seqList,
    FStmt.size, primSigDdhQuerySchema_size, primSigDdhRespSchema_size]
  rfl
set_option maxRecDepth 2048 in
private theorem tailSkeletons_stats_ok : tailSkeletonsList.all checkFnStats = true := rfl

theorem gdhFProg_fn_stats (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {i : Nat} {fn : FFunc} (hfn : (gdhFProg cfg S b)[i]? = some fn) :
    fn.nLocals ≤ 29 ∧ fn.arity ≤ 6 ∧ fn.body.size ≤ 512 := by
  have ofCheck : ∀ f : FFunc, checkFnStats f = true →
      f.nLocals ≤ 29 ∧ f.arity ≤ 6 ∧ f.body.size ≤ 512 := fun f h => by
    simp only [checkFnStats, Bool.and_eq_true] at h
    exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2, Nat.le_of_ble_eq_true h.2⟩
  rcases gdhFProg_elem_cases cfg S b hfn with ⟨h5, hEq⟩ | ⟨j, hj, hEq⟩ | ⟨k, hk, hEq⟩
  · rw [hEq]
    exact ofCheck _ (list_all_get avlFns_stats_ok (i := i) (by rw [Array.length_toList, avlFns_size_eq]; exact h5))
  · rw [hEq]
    exact ofCheck _ (list_all_get primSigDdhFns_stats_ok (i := j)
      (by rw [Array.length_toList, primSigDdhCryptoFns_size]; exact hj))
  · rw [hEq]
    have hSt := ofCheck _ (list_all_get tailSkeletons_stats_ok (i := k) hk)
    rw [tailSkeletons_get cfg S b hk] at hSt
    simp only [eraseConstsFn, eraseConsts_size] at hSt
    exact hSt

theorem gdhFProg_nLocals_le (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {i : Nat} {fn : FFunc} (hfn : (gdhFProg cfg S b)[i]? = some fn) :
    fn.nLocals ≤ 29 := (gdhFProg_fn_stats cfg S b hfn).1

theorem gdhFProg_arity_le (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {i : Nat} {fn : FFunc} (hfn : (gdhFProg cfg S b)[i]? = some fn) :
    fn.arity ≤ 6 := (gdhFProg_fn_stats cfg S b hfn).2.1

theorem gdhFProg_body_size_le (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {i : Nat} {fn : FFunc} (hfn : (gdhFProg cfg S b)[i]? = some fn) :
    fn.body.size ≤ 512 := (gdhFProg_fn_stats cfg S b hfn).2.2

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg
