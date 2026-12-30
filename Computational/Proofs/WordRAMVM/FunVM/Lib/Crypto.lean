/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Specifications.Assumptions.Assumptions
public import Computational.Specifications.Pqxdh.Security.NativeCodecs
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
import VCVio.OracleComp.Support

/-!
# Pure `FunVM` PQXDH Primitive-Oracle & Reference Crypto Library (`WordRAMVM.FunVM.Lib.Crypto`)

VM-state-free `FunVM` library shared by PQXDH reductions (`Shcr`, `Sig`, `Gdh`, `Auth`):
* Canonical `primQuerySchema` / `primRespSchema` matching `instBitCodecPrimQuery` /
  `instBitCodecPrimSigma`, `FVal` codecs, wire-length bounds, and `primOracleHandler`.
* `cryptoFns baseFnId` (28 functions): all 19 `PrimQuery` wrappers (`0..18`), pure helpers
  (`19..23`), and composite `PrimBaseSpec` helpers (`24..27`), with `cryptoFns_wf` / `cryptoFns_wf_in`.
* Pure functional `evalFStmt` equivalences (literal `OracleComp` equality, exact `FCost`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto

open MainSecurity (BitCodec Fits ShortAnsAt)
open OracleComp OracleSpec
open SignalPqxdh (Bytes DRKey F_X25519 MessageKeys PrimBaseSpec PrimQuery TAG_EC_DJB
  TAG_KYBER_1024 buildSecrets dhOptNonZero encodeEC encodeKEM fitBytesRef primSpec)
open SignalPqxdh.Security.Abstract (primAnsBudget)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FFunc FProg FStmt FVal FVar
  OracleHandler WireSchema evalFStmt evalFStmt_call evalFStmt_ifTrue_false evalFStmt_ifTrue_true
  evalFStmt_seq evalFStmt_skip fOptBind fOptMap mkCalleeEnv sampleBytes)

/-! ## 1. Statement & Structural Helpers -/

@[expose] def seqList : List FStmt → FStmt | [] => .skip | [s] => s | s :: ss => .seq s (seqList ss)

mutual
/-- Structural boolean equality on `WireSchema`. -/
@[expose] def wireSchemaEqb : WireSchema → WireSchema → Bool
  | .unit, .unit | .bool, .bool | .nat, .nat | .uint8, .uint8 | .uint32, .uint32 | .bytes, .bytes => true
  | .fin a, .fin b | .fixedBytes a, .fixedBytes b => decide (a = b)
  | .opt a, .opt b | .list a, .list b => wireSchemaEqb a b
  | .sum a1 b1, .sum a2 b2 | .pair a1 b1, .pair a2 b2 => wireSchemaEqb a1 a2 && wireSchemaEqb b1 b2
  | .natTagged bs1, .natTagged bs2 => wireSchemaListEqb bs1 bs2
  | _, _ => false
/-- Elementwise structural equality on `List WireSchema`. -/
@[expose] def wireSchemaListEqb : List WireSchema → List WireSchema → Bool
  | [], [] => true | a :: as, b :: bs => wireSchemaEqb a b && wireSchemaListEqb as bs | _, _ => false
end

theorem wireSchemaEqb_refl (s : WireSchema) : wireSchemaEqb s s = true := by
  induction s using WireSchema.rec (motive_2 := fun ss => wireSchemaListEqb ss ss = true) with
  | unit | bool | nat | uint8 | uint32 | bytes | nil => rfl
  | fin _ | fixedBytes _ => simp [wireSchemaEqb]
  | opt _ ih | list _ ih | natTagged _ ih => simpa [wireSchemaEqb] using ih
  | sum _ _ ih1 ih2 | pair _ _ ih1 ih2 => simp [wireSchemaEqb, ih1, ih2]
  | cons _ _ ih1 ih2 => simp [wireSchemaListEqb, ih1, ih2]

/-! ## 2. Value Conversions and `PrimQuery` / `PrimResp` `WireSchema`s -/

@[expose] def optToFVal {α : Type} (f : α → FVal) : Option α → FVal | none => .tagged 0 .unit | some a => .tagged 1 (f a)
@[expose] def fvalToOpt {α : Type} (g : FVal → Option α) : FVal → Option (Option α) | .tagged 0 .unit => some none | .tagged 1 v => (g v).map some | _ => none
@[expose] def fvalToBytes : FVal → Option Bytes | .bytes bs => some bs | _ => none
@[expose] def bytesPairToFVal (p : Bytes × Bytes) : FVal := .tuple [.bytes p.1, .bytes p.2]
@[expose] def fvalToBytesPair : FVal → Option (Bytes × Bytes) | .tuple [.bytes a, .bytes b] => some (a, b) | _ => none
@[expose] def drKeySchema : WireSchema := .pair .bytes (.pair .bytes .bytes)
@[expose] def messageKeysSchema : WireSchema := .pair .bytes (.pair .bytes .bytes)
@[expose] def drKeyToFVal (k : DRKey) : FVal := .tuple [.bytes k.rootKey, .tuple [.bytes k.chainKey, .bytes k.pqrKey]]
@[expose] def fvalToDrKey : FVal → Option DRKey | .tuple [.bytes rk, .tuple [.bytes ck, .bytes pk]] => some ⟨rk, ck, pk⟩ | _ => none
@[expose] def messageKeysToFVal (mk : MessageKeys) : FVal := .tuple [.bytes mk.cipherKey, .tuple [.bytes mk.macKey, .bytes mk.iv]]
@[expose] def fvalToMessageKeys : FVal → Option MessageKeys | .tuple [.bytes ck, .tuple [.bytes mk, .bytes iv]] => some ⟨ck, mk, iv⟩ | _ => none

@[expose] def primQueryTag : PrimQuery → Nat
  | .x25519 _ _ => 0 | .x25519Base _ => 1 | .isCanonical _ => 2 | .pow8 _ => 3 | .sigPkGen _ => 4
  | .sigSign _ _ _ => 5 | .sigVerify _ _ _ => 6 | .kemKeyGen _ => 7 | .kemEncaps _ _ => 8
  | .kemDecaps _ _ => 9 | .hkdfDerive96 _ => 10 | .rootCreateChain _ _ => 11 | .chainKdfSeed _ => 12
  | .chainKdfNext _ => 13 | .spqrInitSend _ _ => 14 | .spqrInitRecv _ _ => 15
  | .deriveMsgKeys _ _ => 16 | .aeadEnc _ _ _ => 17 | .aeadDec _ _ _ => 18

@[expose] def primQueryBranches : List WireSchema :=
  [ .pair .bytes .bytes, .bytes, .bytes, .bytes, .bytes, .pair .bytes (.pair .bytes .bytes),
    .pair .bytes (.pair .bytes .bytes), .bytes, .pair .bytes .bytes, .pair .bytes .bytes, .bytes,
    .pair .bytes .bytes, .bytes, .bytes, .pair .bytes .bytes, .pair .bytes .bytes,
    .pair .bytes (.opt .bytes), .pair messageKeysSchema (.pair .bytes .bytes),
    .pair messageKeysSchema (.pair .bytes .bytes) ]

@[expose] def primAnsBranches : List WireSchema :=
  [ .bytes, .bytes, .bool, .bytes, .bytes, .bytes, .bool, .pair .bytes .bytes,
    .opt (.pair .bytes .bytes), .opt .bytes, drKeySchema, .pair .bytes .bytes, .bytes, .bytes,
    .opt (.pair .bytes (.pair (.opt .bytes) .bytes)), .opt (.pair .bytes (.opt .bytes)),
    messageKeysSchema, .bytes, .opt .bytes ]

/-- `WireSchema` for `PrimQuery`, matching `SignalPqxdh.NativeCodecs.instBitCodecPrimQuery`. -/
@[expose] def primQuerySchema : WireSchema := .natTagged primQueryBranches
/-- `WireSchema` for `Σ q : primSpec.Domain, primSpec.Range q`, matching `instBitCodecPrimSigma`. -/
@[expose] def primRespSchema : WireSchema := .natTagged (List.zipWith .pair primQueryBranches primAnsBranches)

theorem primQuerySchema_fitsW {w : Nat} (hw : Fits w 19) : primQuerySchema.fitsW w := by
  simpa [primQuerySchema, primQueryBranches, messageKeysSchema, WireSchema.fitsW, WireSchema.fitsWList] using hw
theorem primRespSchema_fitsW {w : Nat} (hw : Fits w 19) : primRespSchema.fitsW w := by
  simpa [primRespSchema, primQueryBranches, primAnsBranches, drKeySchema, messageKeysSchema, WireSchema.fitsW, WireSchema.fitsWList] using hw

@[expose] def primQueryPayToFVal : PrimQuery → FVal
  | .x25519 a b | .kemEncaps a b | .kemDecaps a b | .rootCreateChain a b | .spqrInitSend a b | .spqrInitRecv a b => .tuple [.bytes a, .bytes b]
  | .x25519Base a | .isCanonical a | .pow8 a | .sigPkGen a | .kemKeyGen a | .hkdfDerive96 a | .chainKdfSeed a | .chainKdfNext a => .bytes a
  | .sigSign a b c | .sigVerify a b c => .tuple [.bytes a, .tuple [.bytes b, .bytes c]]
  | .deriveMsgKeys s salt? => .tuple [.bytes s, optToFVal .bytes salt?]
  | .aeadEnc mk a p | .aeadDec mk a p => .tuple [messageKeysToFVal mk, .tuple [.bytes a, .bytes p]]

@[expose] def primQueryToFVal (q : PrimQuery) : FVal := .tagged (primQueryTag q) (primQueryPayToFVal q)

@[expose] def fvalToPrimQuery : FVal → Option PrimQuery
  | .tagged 0 (.tuple [.bytes a, .bytes b]) => some (.x25519 a b)
  | .tagged 1 (.bytes a) => some (.x25519Base a)
  | .tagged 2 (.bytes a) => some (.isCanonical a)
  | .tagged 3 (.bytes a) => some (.pow8 a)
  | .tagged 4 (.bytes a) => some (.sigPkGen a)
  | .tagged 5 (.tuple [.bytes a, .tuple [.bytes b, .bytes c]]) => some (.sigSign a b c)
  | .tagged 6 (.tuple [.bytes a, .tuple [.bytes b, .bytes c]]) => some (.sigVerify a b c)
  | .tagged 7 (.bytes a) => some (.kemKeyGen a)
  | .tagged 8 (.tuple [.bytes a, .bytes b]) => some (.kemEncaps a b)
  | .tagged 9 (.tuple [.bytes a, .bytes b]) => some (.kemDecaps a b)
  | .tagged 10 (.bytes a) => some (.hkdfDerive96 a)
  | .tagged 11 (.tuple [.bytes a, .bytes b]) => some (.rootCreateChain a b)
  | .tagged 12 (.bytes a) => some (.chainKdfSeed a)
  | .tagged 13 (.bytes a) => some (.chainKdfNext a)
  | .tagged 14 (.tuple [.bytes a, .bytes b]) => some (.spqrInitSend a b)
  | .tagged 15 (.tuple [.bytes a, .bytes b]) => some (.spqrInitRecv a b)
  | .tagged 16 (.tuple [.bytes s, sv]) => (fvalToOpt fvalToBytes sv).map (.deriveMsgKeys s)
  | .tagged 17 (.tuple [mv, .tuple [.bytes a, .bytes p]]) => (fvalToMessageKeys mv).map fun mk => .aeadEnc mk a p
  | .tagged 18 (.tuple [mv, .tuple [.bytes a, .bytes c]]) => (fvalToMessageKeys mv).map fun mk => .aeadDec mk a c
  | _ => none

theorem fvalToPrimQuery_toFVal (q : PrimQuery) : fvalToPrimQuery (primQueryToFVal q) = some q := by
  cases q with
  | deriveMsgKeys _ s? => cases s? <;> rfl
  | aeadEnc mk _ _ | aeadDec mk _ _ => cases mk; rfl
  | _ => rfl

@[expose] def primAnsToFVal : (q : PrimQuery) → primSpec.Range q → FVal
  | .x25519 _ _, bs | .x25519Base _, bs | .pow8 _, bs | .sigPkGen _, bs | .sigSign _ _ _, bs
  | .chainKdfSeed _, bs | .chainKdfNext _, bs | .aeadEnc _ _ _, bs => .bytes bs
  | .isCanonical _, b | .sigVerify _ _ _, b => .bool b
  | .kemKeyGen _, p | .rootCreateChain _ _, p => bytesPairToFVal p
  | .kemEncaps _ _, p? => optToFVal bytesPairToFVal p?
  | .kemDecaps _ _, bs? | .aeadDec _ _ _, bs? => optToFVal .bytes bs?
  | .hkdfDerive96 _, dk => drKeyToFVal dk
  | .spqrInitSend _ _, r? => optToFVal (fun t => .tuple [.bytes t.1, .tuple [optToFVal .bytes t.2.1, .bytes t.2.2]]) r?
  | .spqrInitRecv _ _, r? => optToFVal (fun t => .tuple [.bytes t.1, optToFVal .bytes t.2]) r?
  | .deriveMsgKeys _ _, mk => messageKeysToFVal mk

@[expose] def fvalToPrimAns : (q : PrimQuery) → FVal → Option (primSpec.Range q)
  | .x25519 _ _, v | .x25519Base _, v | .pow8 _, v | .sigPkGen _, v | .sigSign _ _ _, v
  | .chainKdfSeed _, v | .chainKdfNext _, v | .aeadEnc _ _ _, v => fvalToBytes v
  | .isCanonical _, .bool b | .sigVerify _ _ _, .bool b => some b
  | .isCanonical _, _ | .sigVerify _ _ _, _ => none
  | .kemKeyGen _, v | .rootCreateChain _ _, v => fvalToBytesPair v
  | .kemEncaps _ _, v => fvalToOpt fvalToBytesPair v
  | .kemDecaps _ _, v | .aeadDec _ _ _, v => fvalToOpt fvalToBytes v
  | .hkdfDerive96 _, v => fvalToDrKey v
  | .spqrInitSend _ _, v => fvalToOpt (fun | .tuple [.bytes stA, .tuple [sv, .bytes msg]] => (fvalToOpt fvalToBytes sv).map fun s? => (stA, s?, msg) | _ => none) v
  | .spqrInitRecv _ _, v => fvalToOpt (fun | .tuple [.bytes stB, sv] => (fvalToOpt fvalToBytes sv).map fun s? => (stB, s?) | _ => none) v
  | .deriveMsgKeys _ _, v => fvalToMessageKeys v

theorem fvalToPrimAns_toFVal (q : PrimQuery) (a : primSpec.Range q) : fvalToPrimAns q (primAnsToFVal q a) = some a := by
  cases q with
  | kemKeyGen _ | rootCreateChain _ _ | hkdfDerive96 _ | deriveMsgKeys _ _ => cases a; rfl
  | kemEncaps _ _ => cases a with | none => rfl | some p => cases p; rfl
  | kemDecaps _ _ | aeadDec _ _ _ => cases a <;> rfl
  | spqrInitSend _ _ => cases a with | none => rfl | some t => rcases t with ⟨_, s?, _⟩; cases s? <;> rfl
  | spqrInitRecv _ _ => cases a with | none => rfl | some t => rcases t with ⟨_, s?⟩; cases s? <;> rfl
  | _ => rfl

@[expose] def primRespToFVal (q : PrimQuery) (a : primSpec.Range q) : FVal :=
  .tagged (primQueryTag q) (.tuple [primQueryPayToFVal q, primAnsToFVal q a])
@[expose] def fvalToPrimResp (q : PrimQuery) : FVal → Option (primSpec.Range q)
  | .tagged t (.tuple [_, aVal]) => if t = primQueryTag q then fvalToPrimAns q aVal else none | _ => none
theorem fvalToPrimResp_toFVal (q : PrimQuery) (a : primSpec.Range q) : fvalToPrimResp q (primRespToFVal q a) = some a := by
  simp only [fvalToPrimResp, primRespToFVal, ↓reduceIte, fvalToPrimAns_toFVal]

/-! ## 3. Wire Bit-Length Capacities and `primOracleHandler` -/

@[expose] def primQueryCap : PrimQuery → Nat
  | .x25519Base a | .isCanonical a | .pow8 a | .sigPkGen a | .kemKeyGen a
  | .hkdfDerive96 a | .chainKdfSeed a | .chainKdfNext a => 9 * a.length + 16
  | .x25519 a b | .kemEncaps a b | .kemDecaps a b | .rootCreateChain a b
  | .spqrInitSend a b | .spqrInitRecv a b => 9 * (a.length + b.length) + 16
  | .sigSign a b c | .sigVerify a b c => 9 * (a.length + b.length + c.length) + 16
  | .deriveMsgKeys s salt? => 9 * (s.length + (salt?.map List.length).getD 0) + 16
  | .aeadEnc mk ad p | .aeadDec mk ad p =>
      9 * (mk.cipherKey.length + mk.macKey.length + mk.iv.length + ad.length + p.length) + 24

@[expose] def primAnsCap (q : PrimQuery) : Nat :=
  match q with
  | .spqrInitSend _ _ | .spqrInitRecv _ _ | .aeadEnc _ _ _ | .aeadDec _ _ _ => 3 * primQueryCap q + 262144
  | _ => primQueryCap q + 131072

private theorem encode_bytes_length (bs : Bytes) : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      show (true :: (BitCodec.encode b ++ BitCodec.encode bs)).length = 9 * (bs.length + 1) + 1
      have hb : (BitCodec.encode b).length = 8 := by
        show (List.ofFn fun (i : Fin 8) => b.toBitVec.getLsbD i.val).length = 8; simp
      simp only [List.length_cons, List.length_append, hb, ih]; omega

private theorem encode_nat_length_le_12 {t : Nat} (ht : t < 32) : (BitCodec.encode t).length ≤ 12 := by
  have hnb : ∀ k n, k < 2 ^ n → (MainSecurity.natToBits k).length ≤ n := by
    intro k n; induction n generalizing k with
    | zero => intro hk; have : k = 0 := by omega
              subst this; simp [MainSecurity.natToBits]
    | succ n ih => intro hk; cases k with
        | zero => simp [MainSecurity.natToBits]
        | succ m =>
            simp only [MainSecurity.natToBits, List.length_cons]
            have := ih ((m + 1) / 2) (by rw [Nat.pow_succ] at hk; omega); omega
  show (((MainSecurity.natToBits t).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 12
  have hfm : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
  simp only [List.length_append, hfm, List.length_cons, List.length_nil]
  have := hnb t 5 (by omega); omega

theorem encode_primQuery_length_le (q : PrimQuery) : (BitCodec.encode q).length ≤ primQueryCap q := by
  have hT : ∀ t : Nat, t < 32 → (SignalPqxdh.NativeCodecs.enc t).length ≤ 12 :=
    fun _ h => encode_nat_length_le_12 h
  cases q with
  | x25519 a b | kemEncaps a b | kemDecaps a b | rootCreateChain a b | spqrInitSend a b | spqrInitRecv a b =>
      change (_ ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
      simp only [List.length_append, encode_bytes_length, primQueryCap]
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (hT _ ?_) _) _) (by omega); omega
  | x25519Base a | isCanonical a | pow8 a | sigPkGen a | kemKeyGen a | hkdfDerive96 a | chainKdfSeed a | chainKdfNext a =>
      change (_ ++ BitCodec.encode a).length ≤ _
      simp only [List.length_append, encode_bytes_length, primQueryCap]
      refine Nat.le_trans (Nat.add_le_add_right (hT _ ?_) _) (by omega); omega
  | sigSign a b c | sigVerify a b c =>
      change (_ ++ BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c).length ≤ _
      simp only [List.length_append, encode_bytes_length, primQueryCap]
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hT _ ?_) _) _) _) (by omega); omega
  | deriveMsgKeys s salt? =>
      have := hT 16 (by omega); cases salt? with
      | none =>
          change (SignalPqxdh.NativeCodecs.enc (16 : Nat) ++ BitCodec.encode s ++ [false]).length ≤ _
          simp only [List.length_append, encode_bytes_length, List.length_singleton, primQueryCap, Option.map_none, Option.getD_none]; omega
      | some bs =>
          change (SignalPqxdh.NativeCodecs.enc (16 : Nat) ++ BitCodec.encode s ++ (true :: BitCodec.encode bs)).length ≤ _
          simp only [List.length_append, List.length_cons, encode_bytes_length, primQueryCap, Option.map_some, Option.getD_some]; omega
  | aeadEnc mk a p | aeadDec mk a p =>
      change (_ ++ (BitCodec.encode mk.cipherKey ++ BitCodec.encode mk.macKey ++ BitCodec.encode mk.iv) ++ BitCodec.encode a ++ BitCodec.encode p).length ≤ _
      simp only [List.length_append, encode_bytes_length, primQueryCap]
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hT _ ?_) _) _) _) (by omega); omega

theorem encode_primSigma_length_le {q : PrimQuery} {a : primSpec.Range q}
    (hS : ShortAnsAt primSpec primAnsBudget q a) :
    (BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q')).length ≤ primAnsCap q := by
  have hQ := encode_primQuery_length_le q
  have hB : (BitCodec.encode q).length + primAnsBudget q ≤ primAnsCap q := by
    cases q <;> simp only [primAnsBudget, primAnsCap] <;> omega
  exact Nat.le_trans hS hB

@[expose] def primQueryOp (q : PrimQuery) : OracleComp PrimBaseSpec (primSpec.Range q) := query (spec := PrimBaseSpec) (.inr q)
@[expose] def primOracleDefaultCost (qCap aCap : Nat) : FCost := { steps := 1, bulk := qCap + aCap, q := 1, heap := qCap + aCap }
@[expose] def primOracleHandlerWith (costFn : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost) : OracleHandler primSpec :=
  fun qS aS qV qCap aCap =>
    if wireSchemaEqb qS primQuerySchema && wireSchemaEqb aS primRespSchema then
      match fvalToPrimQuery qV with
      | some q => if primQueryCap q ≤ qCap ∧ primAnsCap q ≤ aCap then
            primQueryOp q >>= fun ans => pure (some (primRespToFVal q ans, costFn q ans qCap aCap))
          else pure none
      | none => pure none
    else pure none
/-- Standard `OracleHandler primSpec` routing `(primQuerySchema, primRespSchema)` to `PrimBaseSpec`. -/
@[expose] def primOracleHandler : OracleHandler primSpec := primOracleHandlerWith (fun _ _ qCap aCap => primOracleDefaultCost qCap aCap)
@[expose] def qCostAt (qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost) (q : PrimQuery) (a : primSpec.Range q) : FCost :=
  qCost q a (primQueryCap q) (primAnsCap q)

@[expose] def HandlesPrimOracle {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (oracleSem : OracleHandler W) (qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost) : Prop :=
  ∀ (q : PrimQuery) (qCap aCap : Nat), primQueryCap q ≤ qCap → primAnsCap q ≤ aCap →
    oracleSem primQuerySchema primRespSchema (primQueryToFVal q) qCap aCap =
      emitPrim q >>= fun ans => pure (some (primRespToFVal q ans, qCost q ans qCap aCap))

theorem handlesPrimOracle_with (costFn : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost) :
    HandlesPrimOracle primQueryOp (primOracleHandlerWith costFn) costFn := by
  intro q qCap aCap hQ hA
  simp only [primOracleHandlerWith, wireSchemaEqb_refl, Bool.and_self, ↓reduceIte, fvalToPrimQuery_toFVal, hQ, hA, and_self]
theorem handlesPrimOracle_primOracleHandler :
    HandlesPrimOracle primQueryOp primOracleHandler (fun _ _ qCap aCap => primOracleDefaultCost qCap aCap) :=
  handlesPrimOracle_with _

/-! ## 4. Pure `FunVM` Function Definitions (`cryptoFns`) -/

@[expose] def idPrimX25519 : Nat := 0
@[expose] def idPrimX25519Base : Nat := 1
@[expose] def idPrimIsCanonical : Nat := 2
@[expose] def idPrimPow8 : Nat := 3
@[expose] def idPrimSigPkGen : Nat := 4
@[expose] def idPrimSigSign : Nat := 5
@[expose] def idPrimSigVerify : Nat := 6
@[expose] def idPrimKemKeyGen : Nat := 7
@[expose] def idPrimKemEncaps : Nat := 8
@[expose] def idPrimKemDecaps : Nat := 9
@[expose] def idPrimHkdfDerive96 : Nat := 10
@[expose] def idPrimRootCreateChain : Nat := 11
@[expose] def idPrimChainKdfSeed : Nat := 12
@[expose] def idPrimChainKdfNext : Nat := 13
@[expose] def idPrimSpqrInitSend : Nat := 14
@[expose] def idPrimSpqrInitRecv : Nat := 15
@[expose] def idPrimDeriveMsgKeys : Nat := 16
@[expose] def idPrimAeadEnc : Nat := 17
@[expose] def idPrimAeadDec : Nat := 18
@[expose] def idEncodeEC : Nat := 19
@[expose] def idEncodeKEM : Nat := 20
@[expose] def idFitBytes : Nat := 21
@[expose] def idBuildSecrets : Nat := 22
@[expose] def idDhOptNonZero : Nat := 23
@[expose] def idPow8Eq : Nat := 24
@[expose] def idSampleDRKey96 : Nat := 25
@[expose] def idSampleKemKeyGen : Nat := 26
@[expose] def idCheckBundleSigs : Nat := 27
@[expose] def cryptoFnsCount : Nat := 28

@[expose] def mkOracleWrap (pre : FStmt) (dst qV qcV acV : FVar) : FStmt :=
  .seq pre (.seq (.oracle dst primQuerySchema primRespSchema qV qcV acV)
    (.seq (.getPay dst dst) (.getField 0 dst 1)))

@[expose] def mkPrim1Fn (tag : Nat) : FFunc := ⟨1, 7, mkOracleWrap (seqList
  [ .mkTag 1 tag 0, .bytesLen 2 0, .constNat 3 9, .natOp 2 .mul 3 2,
    .constNat 4 16, .natOp 2 .add 2 4, .constNat 5 131072, .natOp 3 .add 2 5 ]) 6 1 2 3⟩
@[expose] def mkPrim2Fn (tag : Nat) (varAns : Bool) : FFunc := ⟨2, 8, mkOracleWrap (seqList
  ([ .mkTuple 2 [0, 1], .mkTag 2 tag 2, .bytesLen 3 0, .bytesLen 4 1,
     .natOp 3 .add 3 4, .constNat 5 9, .natOp 3 .mul 5 3,
     .constNat 5 16, .natOp 3 .add 3 5 ] ++
   (if varAns then [ .constNat 5 3, .natOp 4 .mul 5 3, .constNat 6 262144, .natOp 4 .add 4 6 ]
    else [ .constNat 5 131072, .natOp 4 .add 3 5 ]))) 7 2 3 4⟩
@[expose] def mkPrim3Fn (tag : Nat) : FFunc := ⟨3, 8, mkOracleWrap (seqList
  [ .mkTuple 3 [1, 2], .mkTuple 3 [0, 3], .mkTag 3 tag 3,
    .bytesLen 4 0, .bytesLen 5 1, .natOp 4 .add 4 5,
    .bytesLen 5 2, .natOp 4 .add 4 5, .constNat 5 9, .natOp 4 .mul 5 4,
    .constNat 5 16, .natOp 4 .add 4 5, .constNat 6 131072, .natOp 5 .add 4 6 ]) 7 3 4 5⟩
@[expose] def primDeriveMsgKeysFn : FFunc := ⟨2, 9, mkOracleWrap (seqList
  [ .mkTuple 2 [0, 1], .mkTag 2 16 2, .bytesLen 3 0, .getTag 4 1, .constNat 5 0,
    .natOp 6 .eq 4 5, .ifTrue 6 (.constNat 4 0) (.seq (.getPay 7 1) (.bytesLen 4 7)),
    .natOp 3 .add 3 4, .constNat 5 9, .natOp 3 .mul 5 3,
    .constNat 5 16, .natOp 3 .add 3 5, .constNat 6 131072, .natOp 4 .add 3 6 ]) 8 2 3 4⟩
@[expose] def mkPrimAeadFn (tag : Nat) : FFunc := ⟨3, 10, mkOracleWrap (seqList
  [ .mkTuple 3 [1, 2], .mkTuple 3 [0, 3], .mkTag 3 tag 3,
    .getField 4 0 0, .bytesLen 4 4, .getField 5 0 1,
    .getField 6 5 0, .bytesLen 6 6, .natOp 4 .add 4 6,
    .getField 6 5 1, .bytesLen 6 6, .natOp 4 .add 4 6,
    .bytesLen 6 1, .natOp 4 .add 4 6, .bytesLen 6 2, .natOp 4 .add 4 6,
    .constNat 6 9, .natOp 4 .mul 6 4, .constNat 6 24, .natOp 4 .add 4 6,
    .constNat 6 3, .natOp 5 .mul 6 4, .constNat 7 262144, .natOp 5 .add 5 7 ]) 9 3 4 5⟩

@[expose] def primX25519Fn : FFunc := mkPrim2Fn 0 false
@[expose] def primX25519BaseFn : FFunc := mkPrim1Fn 1
@[expose] def primIsCanonicalFn : FFunc := mkPrim1Fn 2
@[expose] def primPow8Fn : FFunc := mkPrim1Fn 3
@[expose] def primSigPkGenFn : FFunc := mkPrim1Fn 4
@[expose] def primSigSignFn : FFunc := mkPrim3Fn 5
@[expose] def primSigVerifyFn : FFunc := mkPrim3Fn 6
@[expose] def primKemKeyGenFn : FFunc := mkPrim1Fn 7
@[expose] def primKemEncapsFn : FFunc := mkPrim2Fn 8 false
@[expose] def primKemDecapsFn : FFunc := mkPrim2Fn 9 false
@[expose] def primHkdfDerive96Fn : FFunc := mkPrim1Fn 10
@[expose] def primRootCreateChainFn : FFunc := mkPrim2Fn 11 false
@[expose] def primChainKdfSeedFn : FFunc := mkPrim1Fn 12
@[expose] def primChainKdfNextFn : FFunc := mkPrim1Fn 13
@[expose] def primSpqrInitSendFn : FFunc := mkPrim2Fn 14 true
@[expose] def primSpqrInitRecvFn : FFunc := mkPrim2Fn 15 true
@[expose] def primAeadEncFn : FFunc := mkPrimAeadFn 17
@[expose] def primAeadDecFn : FFunc := mkPrimAeadFn 18

@[expose] def encodeECFn : FFunc := ⟨1, 2, seqList [ .constBytesLit 1 [TAG_EC_DJB], .bytesConcat 0 1 0 ]⟩
@[expose] def encodeKEMFn : FFunc := ⟨1, 2, seqList [ .constBytesLit 1 [TAG_KYBER_1024], .bytesConcat 0 1 0 ]⟩
@[expose] def fitBytesFn : FFunc := ⟨2, 6, seqList [ .bytesLen 2 1, .natOp 3 .le 2 0,
  .ifTrue 3 (seqList [ .natOp 4 .sub 0 2, .constZeroBytes 5 4, .bytesConcat 0 1 5 ]) (seqList [ .constNat 4 0, .bytesSlice 0 1 4 0 ]) ]⟩
@[expose] def buildSecretsFn : FFunc := ⟨5, 9, seqList [ .constBytesLit 5 F_X25519, .bytesConcat 5 5 0, .bytesConcat 5 5 1, .bytesConcat 5 5 2,
  .getTag 6 3, .constNat 7 0, .natOp 8 .eq 6 7, .ifTrue 8 .skip (.seq (.getPay 6 3) (.bytesConcat 5 5 6)), .bytesConcat 0 5 4 ]⟩
@[expose] def dhOptNonZeroFn : FFunc := ⟨1, 5, seqList [ .getTag 1 0, .constNat 2 0, .natOp 3 .eq 1 2,
  .ifTrue 3 (.constBool 0 true) (seqList [ .getPay 1 0, .constNat 2 32, .constZeroBytes 3 2, .bytesEq 4 1 3, .boolNot 0 4 ]) ]⟩
@[expose] def pow8EqFn (baseFnId : Nat) : FFunc := ⟨2, 4, seqList [ .call 2 (baseFnId + idPrimPow8) [0], .call 3 (baseFnId + idPrimPow8) [1], .bytesEq 0 2 3 ]⟩
@[expose] def sampleDRKey96Fn : FFunc := ⟨0, 5, seqList [ .randBytes 1 32, .randBytes 2 32, .randBytes 3 32, .mkTuple 4 [2, 3], .mkTuple 0 [1, 4] ]⟩
@[expose] def sampleKemKeyGenFn (baseFnId : Nat) : FFunc := ⟨0, 2, seqList [ .randBytes 1 64, .call 0 (baseFnId + idPrimKemKeyGen) [1] ]⟩
@[expose] def checkBundleSigsFn (baseFnId : Nat) : FFunc := ⟨5, 8, seqList [ .call 5 (baseFnId + idEncodeEC) [1],
  .call 6 (baseFnId + idPrimSigVerify) [0, 5, 2], .call 5 (baseFnId + idEncodeKEM) [3], .call 7 (baseFnId + idPrimSigVerify) [0, 5, 4], .ifTrue 6 (.mov 0 7) (.constBool 0 false) ]⟩

/-- Complete 28-function PQXDH `FunVM` crypto library table rooted at `baseFnId`. -/
@[expose] def cryptoFns (baseFnId : Nat) : FProg :=
  #[ primX25519Fn, primX25519BaseFn, primIsCanonicalFn, primPow8Fn, primSigPkGenFn, primSigSignFn,
     primSigVerifyFn, primKemKeyGenFn, primKemEncapsFn, primKemDecapsFn, primHkdfDerive96Fn,
     primRootCreateChainFn, primChainKdfSeedFn, primChainKdfNextFn, primSpqrInitSendFn,
     primSpqrInitRecvFn, primDeriveMsgKeysFn, primAeadEncFn, primAeadDecFn, encodeECFn, encodeKEMFn,
     fitBytesFn, buildSecretsFn, dhOptNonZeroFn, pow8EqFn baseFnId, sampleDRKey96Fn,
     sampleKemKeyGenFn baseFnId, checkBundleSigsFn baseFnId ]

theorem cryptoFns_size (baseFnId : Nat) : Array.size (cryptoFns baseFnId) = cryptoFnsCount := rfl
/-- Predicate asserting `cryptoFns baseFnId` is installed verbatim at `p[baseFnId ..]`. -/
@[expose] def CryptoInstalled (baseFnId : Nat) (p : FProg) : Prop :=
  ∀ i (hi : i < Array.size (cryptoFns baseFnId)), p[baseFnId + i]? = some ((cryptoFns baseFnId)[i])
theorem cryptoInstalled_self : CryptoInstalled 0 (cryptoFns 0) := by intro i hi; simp [hi]
theorem cryptoInstalled_lookup {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) {i : Nat} (hi : i < cryptoFnsCount) :
    p[baseFnId + i]? = some ((cryptoFns baseFnId)[i]'(by simpa [cryptoFns_size] using hi)) := hInst i (by simpa [cryptoFns_size] using hi)

/-! ## 5. Well-Formedness (`cryptoFns_wf_in` and `cryptoFns_wf`) -/

private theorem fits_of_le_pow {w n : Nat} (hw : 20 ≤ w) (hn : n < 2 ^ 20) : Fits w n := by
  dsimp only [Fits]; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega

private theorem fits_20 {w n : Nat} (hw : 20 ≤ w) (h : Nat.ble n 1048575 = true) : Fits w n :=
  fits_of_le_pow hw (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h))

private theorem wf_mkOracleWrap {ar : Array Nat} {w n dst qV qcV acV : Nat} {pre : FStmt}
    (hw : 20 ≤ w) (hPre : pre.wf ar w n) (hD : dst < n) (hQ : qV < n) (hQC : qcV < n) (hAC : acV < n) (_ : 0 < n) :
    (mkOracleWrap pre dst qV qcV acV).wf ar w n :=
  ⟨by have := hPre.1; simp [mkOracleWrap, FStmt.maxVar]; omega,
   ⟨hPre.2, ⟨primQuerySchema_fitsW (fits_20 hw rfl), primRespSchema_fitsW (fits_20 hw rfl)⟩, trivial, fits_20 hw rfl⟩⟩

private theorem wf_primWrapFn {ar : Array Nat} {w a n dst qV qcV acV : Nat} {pre : FStmt}
    (hw : 20 ≤ w) (h1 : Nat.ble 1 n = true) (h2 : Nat.ble a n = true) (h3 : Nat.ble n 1048575 = true)
    (hV : Nat.ble pre.maxVar n = true) (hM : pre.wfMeta ar w)
    (hD : Nat.ble (dst + 1) n = true) (hQ : Nat.ble (qV + 1) n = true)
    (hQC : Nat.ble (qcV + 1) n = true) (hAC : Nat.ble (acV + 1) n = true) :
    (FFunc.mk a n (mkOracleWrap pre dst qV qcV acV)).wf ar w :=
  ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, fits_20 hw h3,
   wf_mkOracleWrap hw ⟨Nat.le_of_ble_eq_true hV, hM⟩ (Nat.le_of_ble_eq_true hD) (Nat.le_of_ble_eq_true hQ)
     (Nat.le_of_ble_eq_true hQC) (Nat.le_of_ble_eq_true hAC) (Nat.le_of_ble_eq_true h1)⟩

private theorem mkPrim1Fn_wf {ar : Array Nat} {w tag : Nat} (hw : 20 ≤ w) (ht : Nat.ble tag 1048575 = true) : (mkPrim1Fn tag).wf ar w :=
  wf_primWrapFn hw rfl rfl rfl rfl ⟨fits_20 hw ht, trivial, fits_20 hw rfl, trivial, fits_20 hw rfl, trivial, fits_20 hw rfl, trivial⟩ rfl rfl rfl rfl
private theorem mkPrim2Fn_wf {ar : Array Nat} {w tag : Nat} {va : Bool} (hw : 20 ≤ w) (ht : Nat.ble tag 1048575 = true) : (mkPrim2Fn tag va).wf ar w := by
  cases va with
  | false => exact wf_primWrapFn hw rfl rfl rfl rfl ⟨fits_20 hw rfl, fits_20 hw ht, trivial, trivial, trivial, fits_20 hw rfl, trivial, fits_20 hw rfl, trivial, fits_20 hw rfl, trivial⟩ rfl rfl rfl rfl
  | true => exact wf_primWrapFn hw rfl rfl rfl rfl ⟨fits_20 hw rfl, fits_20 hw ht, trivial, trivial, trivial, fits_20 hw rfl, trivial, fits_20 hw rfl, trivial, fits_20 hw rfl, trivial, fits_20 hw rfl, trivial⟩ rfl rfl rfl rfl
private theorem mkPrim3Fn_wf {ar : Array Nat} {w tag : Nat} (hw : 20 ≤ w) (ht : Nat.ble tag 1048575 = true) : (mkPrim3Fn tag).wf ar w :=
  wf_primWrapFn hw rfl rfl rfl rfl ⟨fits_20 hw rfl, fits_20 hw rfl, fits_20 hw ht, trivial, trivial, trivial, trivial, trivial, fits_20 hw rfl, trivial, fits_20 hw rfl, trivial, fits_20 hw rfl, trivial⟩ rfl rfl rfl rfl
private theorem mkPrimAeadFn_wf {ar : Array Nat} {w tag : Nat} (hw : 20 ≤ w) (ht : Nat.ble tag 1048575 = true) : (mkPrimAeadFn tag).wf ar w :=
  wf_primWrapFn hw rfl rfl rfl rfl ⟨fits_20 hw rfl, fits_20 hw rfl, fits_20 hw ht, fits_20 hw rfl, trivial, fits_20 hw rfl, fits_20 hw rfl, trivial, trivial,
    fits_20 hw rfl, trivial, trivial, trivial, trivial, trivial, trivial, fits_20 hw rfl, trivial, fits_20 hw rfl, trivial,
    fits_20 hw rfl, trivial, fits_20 hw rfl, trivial⟩ rfl rfl rfl rfl

private theorem wf_plainFn {ar : Array Nat} {w a n : Nat} {b : FStmt}
    (hw : 20 ≤ w) (h1 : Nat.ble 1 n = true) (h2 : Nat.ble a n = true) (h3 : Nat.ble n 1048575 = true)
    (hV : Nat.ble b.maxVar n = true) (hM : b.wfMeta ar w) : (FFunc.mk a n b).wf ar w :=
  ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, fits_20 hw h3, Nat.le_of_ble_eq_true hV, hM⟩

private theorem array_wf_of_forall {α : Type} {P : α → Prop} {l : List α} (h : l.Forall P) :
    ∀ i (hi : i < Array.size l.toArray), P (l.toArray[i]) := fun _ _ => List.forall_iff_forall_mem.mp h _ (List.getElem_mem _)

theorem cryptoFns_wf_in {baseFnId w : Nat} {p : FProg} (hw : 20 ≤ w) (hInst : CryptoInstalled baseFnId p) :
    ∀ i (hi : i < Array.size (cryptoFns baseFnId)), ((cryptoFns baseFnId)[i]).wf (p.map FFunc.arity) w := by
  have hCall : ∀ (k : Nat) (hk : Nat.ble k 27 = true), (p.map FFunc.arity)[baseFnId + k]? =
      some ((cryptoFns baseFnId)[k]'(by simp only [cryptoFns_size, cryptoFnsCount]; have := Nat.le_of_ble_eq_true hk; omega)).arity := by
    intro k hk; rw [Array.getElem?_map, cryptoInstalled_lookup hInst (by simp only [cryptoFnsCount]; have := Nat.le_of_ble_eq_true hk; omega)]; rfl
  have F : ∀ {n}, Nat.ble n 1048575 = true → Fits w n := fun h => fits_20 hw h
  dsimp only [cryptoFns]; refine array_wf_of_forall ?_
  refine ⟨mkPrim2Fn_wf hw rfl, mkPrim1Fn_wf hw rfl, mkPrim1Fn_wf hw rfl, mkPrim1Fn_wf hw rfl, mkPrim1Fn_wf hw rfl,
    mkPrim3Fn_wf hw rfl, mkPrim3Fn_wf hw rfl, mkPrim1Fn_wf hw rfl, mkPrim2Fn_wf hw rfl, mkPrim2Fn_wf hw rfl,
    mkPrim1Fn_wf hw rfl, mkPrim2Fn_wf hw rfl, mkPrim1Fn_wf hw rfl, mkPrim1Fn_wf hw rfl, mkPrim2Fn_wf hw rfl,
    mkPrim2Fn_wf hw rfl, ?_, mkPrimAeadFn_wf hw rfl, mkPrimAeadFn_wf hw rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wf_primWrapFn hw rfl rfl rfl rfl ⟨F rfl, F rfl, trivial, trivial, F rfl, trivial, ⟨F rfl, trivial, trivial⟩, trivial, F rfl, trivial, F rfl, trivial, F rfl, trivial⟩ rfl rfl rfl rfl
  · exact wf_plainFn hw rfl rfl rfl rfl ⟨F rfl, trivial⟩
  · exact wf_plainFn hw rfl rfl rfl rfl ⟨F rfl, trivial⟩
  · exact wf_plainFn hw rfl rfl rfl rfl ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩, F rfl, trivial⟩
  · exact wf_plainFn hw rfl rfl rfl rfl ⟨F rfl, trivial, trivial, trivial, trivial, F rfl, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  · exact wf_plainFn hw rfl rfl rfl rfl ⟨trivial, F rfl, trivial, trivial, trivial, F rfl, trivial, trivial, trivial⟩
  · exact wf_plainFn hw rfl rfl rfl rfl ⟨⟨_, hCall 3 rfl, rfl⟩, ⟨_, hCall 3 rfl, rfl⟩, trivial⟩
  · exact wf_plainFn hw rfl rfl rfl rfl ⟨F rfl, F rfl, F rfl, F rfl, F rfl⟩
  · exact wf_plainFn hw rfl rfl rfl rfl ⟨F rfl, ⟨_, hCall 7 rfl, rfl⟩⟩
  · exact wf_plainFn hw rfl rfl rfl rfl ⟨⟨_, hCall 19 rfl, rfl⟩, ⟨_, hCall 6 rfl, rfl⟩, ⟨_, hCall 20 rfl, rfl⟩, ⟨_, hCall 6 rfl, rfl⟩, trivial, trivial⟩

theorem cryptoFns_wf {w : Nat} (hw : 20 ≤ w) : FProg.wf w (cryptoFns 0) := ⟨fits_20 hw rfl, cryptoFns_wf_in hw cryptoInstalled_self⟩

/-! ## 6. Pure-Block Evaluator & All 19 `PrimQuery` Wrapper Equivalences -/

private theorem fcost_add_mk (s1 b1 q1 h1 s2 b2 q2 h2 : Nat) :
    ({ steps := s1, bulk := b1, q := q1, heap := h1 } : FCost) + { steps := s2, bulk := b2, q := q2, heap := h2 } =
      { steps := s1 + s2, bulk := b1 + b2, q := q1 + q2, heap := h1 + h2 } := rfl

private def evalPureStmt : FStmt → FEnv → Option (FEnv × FCost)
  | .skip, env => some (env, {})
  | .seq s1 s2, env => match evalPureStmt s1 env with
      | none => none | some (e1, c1) => (evalPureStmt s2 e1).map fun (e2, c2) => (e2, c1 + c2)
  | .ifTrue c sT sE, env => match env c with
      | .bool true => (evalPureStmt sT env).map fun (e', c') => (e', { steps := 1 } + c')
      | .bool false => (evalPureStmt sE env).map fun (e', c') => (e', { steps := 1 } + c')
      | _ => none
  | .whileTrue _ _, _ | .call _ _ _, _ | .randBytes _ _, _ | .oracle _ _ _ _ _ _, _ => none
  | s, env => Syntax.evalPureAtom s env

private theorem fOptBind_pure_some {ι : Type} {W : OracleSpec ι} {α β : Type} (a : α)
    (k : α → OracleComp (unifSpec + W) (Option β)) : fOptBind (pure (some a)) k = k a := by simp [fOptBind]
private theorem fOptMap_pure_some {ι : Type} {W : OracleSpec ι} {α β : Type} (f : α → β) (a : α) :
    fOptMap f (pure (some a) : OracleComp (unifSpec + W) (Option α)) = pure (some (f a)) := by simp [fOptMap]
private theorem fOptBind_bind {ι : Type} {W : OracleSpec ι} {α β γ : Type}
    (m : OracleComp (unifSpec + W) α) (g : α → OracleComp (unifSpec + W) (Option β))
    (k : β → OracleComp (unifSpec + W) (Option γ)) : fOptBind (m >>= g) k = m >>= fun x => fOptBind (g x) k := by simp [fOptBind, bind_assoc]
private theorem fOptMap_bind {ι : Type} {W : OracleSpec ι} {α β γ : Type} (f : β → γ)
    (m : OracleComp (unifSpec + W) α) (g : α → OracleComp (unifSpec + W) (Option β)) :
    fOptMap f (m >>= g) = m >>= fun x => fOptMap f (g x) := by simp [fOptMap, bind_assoc]

private theorem evalFStmt_of_evalPureStmt {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) (p : FProg) (fuel : Nat)
    {s : FStmt} {env env' : FEnv} {c : FCost} (h : evalPureStmt s env = some (env', c)) :
    evalFStmt oracleSem p fuel s env = pure (some (env', c)) := by
  induction s generalizing env env' c with
  | skip => simp only [evalPureStmt, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact evalFStmt_skip _ _ _ _
  | seq s1 s2 ih1 ih2 =>
      dsimp only [evalPureStmt] at h; cases h1 : evalPureStmt s1 env with
      | none => simp [h1] at h
      | some ec1 =>
          rcases ec1 with ⟨e1, c1⟩; rw [h1] at h; dsimp only at h
          rcases Option.map_eq_some_iff.mp h with ⟨⟨e2, c2⟩, h2, hEq⟩; cases hEq
          rw [evalFStmt_seq, ih1 h1, fOptBind_pure_some]; dsimp only; rw [ih2 h2, fOptMap_pure_some]
  | ifTrue cond sT sE ihT ihE =>
      dsimp only [evalPureStmt] at h; cases hc : env cond with
      | bool b =>
          rw [hc] at h; cases b <;> dsimp only at h
          · rcases Option.map_eq_some_iff.mp h with ⟨⟨e', c'⟩, hE, hEq⟩; cases hEq
            rw [evalFStmt_ifTrue_false _ _ _ _ _ _ _ hc, ihE hE, fOptMap_pure_some]
          · rcases Option.map_eq_some_iff.mp h with ⟨⟨e', c'⟩, hT, hEq⟩; cases hEq
            rw [evalFStmt_ifTrue_true _ _ _ _ _ _ _ hc, ihT hT, fOptMap_pure_some]
      | _ => simp [hc] at h
  | whileTrue _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ => simp [evalPureStmt] at h
  | _ => cases fuel <;> exact congrArg pure h

private theorem pure_body_match {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) (p : FProg) (fuel : Nat)
    {s : FStmt} {env : FEnv} {c : FCost} {v : FVal}
    (hCheck : match evalPureStmt s env with | some (env', c') => env' 0 = v ∧ c' = c | none => False) :
    ∃ env', env' 0 = v ∧ evalFStmt oracleSem p fuel s env = pure (some (env', c)) := by
  cases hE : evalPureStmt s env with
  | none => rw [hE] at hCheck; exact hCheck.elim
  | some ec => rcases ec with ⟨env', c'⟩; rw [hE] at hCheck; rcases hCheck with ⟨h0, rfl⟩; exact ⟨env', h0, evalFStmt_of_evalPureStmt oracleSem p fuel hE⟩
private theorem evalFStmt_seq_pure {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) (p : FProg) (fuel : Nat)
    {s1 : FStmt} {env env1 : FEnv} {c1 : FCost} (h1 : evalPureStmt s1 env = some (env1, c1)) (s2 : FStmt) :
    evalFStmt oracleSem p fuel (.seq s1 s2) env = fOptMap (fun (e2, c2) => (e2, c1 + c2)) (evalFStmt oracleSem p fuel s2 env1) := by
  rw [evalFStmt_seq, evalFStmt_of_evalPureStmt oracleSem p fuel h1, fOptBind_pure_some]
private theorem evalFStmt_seq_call_bind {ι : Type} {W : OracleSpec ι} {α : Type}
    (oracleSem : OracleHandler W) (p : FProg) (fuel : Nat) {dst fnId : Nat} {args : List FVar} {s2 : FStmt} {env : FEnv} {fn : FFunc}
    (hfn : p[fnId]? = some fn) (har : args.length = fn.arity) {m : OracleComp (unifSpec + W) α} {envK : α → FEnv} {cK : α → FCost}
    (hEval : evalFStmt oracleSem p fuel fn.body (mkCalleeEnv (args.map env)) = m >>= fun a => pure (some (envK a, cK a))) :
    evalFStmt oracleSem p (fuel + 1) (.seq (.call dst fnId args) s2) env = m >>= fun a =>
      fOptMap (fun (e2, c2) => (e2, { steps := args.length + 2 } + cK a + c2))
        (evalFStmt oracleSem p (fuel + 1) s2 (Function.update env dst (envK a 0))) := by
  rw [evalFStmt_seq, evalFStmt_call _ _ _ _ _ _ _ hfn har, hEval, fOptMap_bind, fOptBind_bind]; congr 1
private theorem evalFStmt_seq_call_pure {ι : Type} {W : OracleSpec ι}
    (oracleSem : OracleHandler W) (p : FProg) (fuel : Nat) {dst fnId : Nat} {args : List FVar} {s2 : FStmt} {env env' : FEnv} {c' : FCost} {fn : FFunc}
    (hfn : p[fnId]? = some fn) (har : args.length = fn.arity)
    (hEval : evalFStmt oracleSem p fuel fn.body (mkCalleeEnv (args.map env)) = pure (some (env', c'))) :
    evalFStmt oracleSem p (fuel + 1) (.seq (.call dst fnId args) s2) env =
      fOptMap (fun (e2, c2) => (e2, { steps := args.length + 2 } + c' + c2))
        (evalFStmt oracleSem p (fuel + 1) s2 (Function.update env dst (env' 0))) := by
  rw [evalFStmt_seq, evalFStmt_call _ _ _ _ _ _ _ hfn har, hEval, fOptMap_pure_some, fOptBind_pure_some]
private theorem evalFStmt_oracle {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) (p : FProg) (fuel : Nat)
    (dst : FVar) (qS aS : WireSchema) (qV qcV acV : FVar) (env : FEnv) {qCap aCap : Nat}
    (hqc : env qcV = .nat qCap) (hac : env acV = .nat aCap) :
    evalFStmt oracleSem p fuel (.oracle dst qS aS qV qcV acV) env =
      fOptMap (fun (ansVal, c) => (Function.update env dst ansVal, c)) (oracleSem qS aS (env qV) qCap aCap) := by
  cases fuel <;> simp only [evalFStmt, Syntax.evalFStmtStep, hqc, hac]
private theorem evalFStmt_randBytes {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) (p : FProg) (fuel : Nat)
    (dst nBytes : Nat) (env : FEnv) :
    evalFStmt oracleSem p fuel (.randBytes dst nBytes) env =
      (sampleBytes (W := W) nBytes) >>= fun bs => pure (some (Function.update env dst (.bytes bs), { steps := nBytes + 1, heap := 2 + nBytes })) := by
  cases fuel <;> rfl

@[expose] def prim1Overhead : FCost := { steps := 10, bulk := 0, q := 0, heap := 17 }
@[expose] def prim2Overhead (varAns : Bool) : FCost := if varAns then { steps := 17, bulk := 0, q := 0, heap := 29 } else { steps := 15, bulk := 0, q := 0, heap := 25 }
@[expose] def prim3Overhead : FCost := { steps := 20, bulk := 0, q := 0, heap := 33 }
@[expose] def primDeriveMsgKeysOverhead : Option Bytes → FCost | none => { steps := 19, bulk := 0, q := 0, heap := 31 } | some _ => { steps := 20, bulk := 0, q := 0, heap := 31 }
@[expose] def primAeadOverhead : FCost := { steps := 30, bulk := 0, q := 0, heap := 45 }

@[expose] def primOverhead : PrimQuery → FCost
  | .x25519Base _ | .isCanonical _ | .pow8 _ | .sigPkGen _ | .kemKeyGen _ | .hkdfDerive96 _ | .chainKdfSeed _ | .chainKdfNext _ => prim1Overhead
  | .x25519 _ _ | .kemEncaps _ _ | .kemDecaps _ _ | .rootCreateChain _ _ => prim2Overhead false
  | .spqrInitSend _ _ | .spqrInitRecv _ _ => prim2Overhead true
  | .sigSign _ _ _ | .sigVerify _ _ _ => prim3Overhead
  | .deriveMsgKeys _ s? => primDeriveMsgKeysOverhead s?
  | .aeadEnc _ _ _ | .aeadDec _ _ _ => primAeadOverhead

@[expose] def primQueryArgs : PrimQuery → List FVal
  | .x25519 a b | .kemEncaps a b | .kemDecaps a b | .rootCreateChain a b | .spqrInitSend a b | .spqrInitRecv a b => [.bytes a, .bytes b]
  | .x25519Base a | .isCanonical a | .pow8 a | .sigPkGen a | .kemKeyGen a | .hkdfDerive96 a | .chainKdfSeed a | .chainKdfNext a => [.bytes a]
  | .sigSign a b c | .sigVerify a b c => [.bytes a, .bytes b, .bytes c]
  | .deriveMsgKeys s s? => [.bytes s, optToFVal .bytes s?]
  | .aeadEnc mk a p | .aeadDec mk a p => [messageKeysToFVal mk, .bytes a, .bytes p]

@[expose] def primFnOf : PrimQuery → FFunc
  | .x25519 _ _ => primX25519Fn | .x25519Base _ => primX25519BaseFn | .isCanonical _ => primIsCanonicalFn
  | .pow8 _ => primPow8Fn | .sigPkGen _ => primSigPkGenFn | .sigSign _ _ _ => primSigSignFn
  | .sigVerify _ _ _ => primSigVerifyFn | .kemKeyGen _ => primKemKeyGenFn | .kemEncaps _ _ => primKemEncapsFn
  | .kemDecaps _ _ => primKemDecapsFn | .hkdfDerive96 _ => primHkdfDerive96Fn | .rootCreateChain _ _ => primRootCreateChainFn
  | .chainKdfSeed _ => primChainKdfSeedFn | .chainKdfNext _ => primChainKdfNextFn | .spqrInitSend _ _ => primSpqrInitSendFn
  | .spqrInitRecv _ _ => primSpqrInitRecvFn | .deriveMsgKeys _ _ => primDeriveMsgKeysFn
  | .aeadEnc _ _ _ => primAeadEncFn | .aeadDec _ _ _ => primAeadDecFn

theorem cryptoInstalled_primFn {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) (q : PrimQuery) :
    p[baseFnId + primQueryTag q]? = some (primFnOf q) := by
  cases q <;> (dsimp only [primQueryTag, primFnOf]; exact cryptoInstalled_lookup hInst (by decide))

/-- Transparent evaluation contract for any `PrimQuery` wrapper function. -/
@[expose] def PrimWrapSpec {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (oracleSem : OracleHandler W) (qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost)
    (p : FProg) (fuel : Nat) (fn : FFunc) (args : List FVal) (q : PrimQuery) (over : FCost) : Prop :=
  ∃ envK : primSpec.Range q → FEnv, (∀ ans, envK ans 0 = primAnsToFVal q ans) ∧
    evalFStmt oracleSem p fuel fn.body (mkCalleeEnv args) =
      emitPrim q >>= fun ans => pure (some (envK ans, over + qCostAt qCost q ans))

section PrimWrapperEval

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {oracleSem : OracleHandler W} {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}

private theorem eval_mkOracleWrap (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (p : FProg) (fuel : Nat) {pre : FStmt} {dst qV qcV acV : FVar} {env env1 : FEnv}
    {c1 over : FCost} {q : PrimQuery} (hPre : evalPureStmt pre env = some (env1, c1))
    (hQ : env1 qV = primQueryToFVal q) (hQC : env1 qcV = .nat (primQueryCap q))
    (hAC : env1 acV = .nat (primAnsCap q)) (hOver : c1 + { steps := 2 } = over) :
    ∃ envK : primSpec.Range q → FEnv, (∀ ans, envK ans 0 = primAnsToFVal q ans) ∧
      evalFStmt oracleSem p fuel (mkOracleWrap pre dst qV qcV acV) env =
        emitPrim q >>= fun ans => pure (some (envK ans, over + qCostAt qCost q ans)) := by
  dsimp only [mkOracleWrap]
  rw [evalFStmt_seq_pure oracleSem p fuel hPre, evalFStmt_seq,
    evalFStmt_oracle oracleSem p fuel dst _ _ qV qcV acV env1 hQC hAC,
    hQ, hO q (primQueryCap q) (primAnsCap q) (Nat.le_refl _) (Nat.le_refl _)]
  simp only [fOptMap_bind, fOptBind_bind, fOptMap_pure_some, fOptBind_pure_some]
  refine ⟨fun ans => Function.update (Function.update env1 dst (.tuple [primQueryPayToFVal q, primAnsToFVal q ans]))
      0 (primAnsToFVal q ans), fun _ => by simp, ?_⟩
  congr 1; funext ans
  have hPost : evalPureStmt (.seq (.getPay dst dst) (.getField 0 dst 1)) (Function.update env1 dst (primRespToFVal q ans)) =
      some (Function.update (Function.update env1 dst (.tuple [primQueryPayToFVal q, primAnsToFVal q ans]))
        0 (primAnsToFVal q ans), { steps := 2 }) := by simp [evalPureStmt, Syntax.evalPureAtom, primRespToFVal, fcost_add_mk]
  rw [evalFStmt_of_evalPureStmt oracleSem p fuel hPost]; simp only [fOptMap_pure_some]; congr 2; ext
  · rfl
  · rw [← hOver]; dsimp only [qCostAt]; cases c1; cases qCost q ans (primQueryCap q) (primAnsCap q)
    simp only [fcost_add_mk, FCost.mk.injEq]; omega

private theorem eval_mkOracleWrap_pure (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (p : FProg) (fuel : Nat) {pre : FStmt} {dst qV qcV acV : FVar} {env : FEnv} {over : FCost} {q : PrimQuery}
    (hCheck : match evalPureStmt pre env with
      | some (env1, c1) =>
          env1 qV = primQueryToFVal q ∧ env1 qcV = .nat (primQueryCap q) ∧
          env1 acV = .nat (primAnsCap q) ∧ c1 + { steps := 2 } = over
      | none => False) :
    ∃ envK : primSpec.Range q → FEnv, (∀ ans, envK ans 0 = primAnsToFVal q ans) ∧
      evalFStmt oracleSem p fuel (mkOracleWrap pre dst qV qcV acV) env =
        emitPrim q >>= fun ans => pure (some (envK ans, over + qCostAt qCost q ans)) := by
  cases hP : evalPureStmt pre env with
  | none => rw [hP] at hCheck; exact hCheck.elim
  | some ec =>
      rcases ec with ⟨env1, c1⟩; rw [hP] at hCheck
      exact eval_mkOracleWrap hO p fuel hP hCheck.1 hCheck.2.1 hCheck.2.2.1 hCheck.2.2.2

theorem eval_mkPrim1Fn (hO : HandlesPrimOracle emitPrim oracleSem qCost) (p : FProg) (fuel : Nat) (q : PrimQuery) (a : Bytes)
    (hTag : primQueryToFVal q = .tagged (primQueryTag q) (.bytes a)) (hQCap : primQueryCap q = 9 * a.length + 16)
    (hACap : primAnsCap q = 9 * a.length + 16 + 131072) :
    PrimWrapSpec emitPrim oracleSem qCost p fuel (mkPrim1Fn (primQueryTag q)) [.bytes a] q prim1Overhead := by
  apply eval_mkOracleWrap_pure hO p fuel
  exact ⟨hTag.symm, congrArg FVal.nat hQCap.symm, congrArg FVal.nat hACap.symm, rfl⟩

theorem eval_mkPrim2Fn (hO : HandlesPrimOracle emitPrim oracleSem qCost) (p : FProg) (fuel : Nat) (q : PrimQuery) (va : Bool) (a b : Bytes)
    (hTag : primQueryToFVal q = .tagged (primQueryTag q) (.tuple [.bytes a, .bytes b]))
    (hQCap : primQueryCap q = 9 * (a.length + b.length) + 16)
    (hACap : primAnsCap q = if va then 3 * (9 * (a.length + b.length) + 16) + 262144 else 9 * (a.length + b.length) + 16 + 131072) :
    PrimWrapSpec emitPrim oracleSem qCost p fuel (mkPrim2Fn (primQueryTag q) va) [.bytes a, .bytes b] q (prim2Overhead va) := by
  cases va <;>
    ( apply eval_mkOracleWrap_pure hO p fuel
      exact ⟨hTag.symm, congrArg FVal.nat hQCap.symm, congrArg FVal.nat hACap.symm, rfl⟩ )

theorem eval_mkPrim3Fn (hO : HandlesPrimOracle emitPrim oracleSem qCost) (p : FProg) (fuel : Nat) (q : PrimQuery) (a b c : Bytes)
    (hTag : primQueryToFVal q = .tagged (primQueryTag q) (.tuple [.bytes a, .tuple [.bytes b, .bytes c]]))
    (hQCap : primQueryCap q = 9 * (a.length + b.length + c.length) + 16)
    (hACap : primAnsCap q = 9 * (a.length + b.length + c.length) + 16 + 131072) :
    PrimWrapSpec emitPrim oracleSem qCost p fuel (mkPrim3Fn (primQueryTag q)) [.bytes a, .bytes b, .bytes c] q prim3Overhead := by
  apply eval_mkOracleWrap_pure hO p fuel
  exact ⟨hTag.symm, congrArg FVal.nat hQCap.symm, congrArg FVal.nat hACap.symm, rfl⟩

theorem eval_primDeriveMsgKeysFn (hO : HandlesPrimOracle emitPrim oracleSem qCost) (p : FProg) (fuel : Nat) (s : Bytes) (salt? : Option Bytes) :
    PrimWrapSpec emitPrim oracleSem qCost p fuel primDeriveMsgKeysFn [.bytes s, optToFVal .bytes salt?] (.deriveMsgKeys s salt?) (primDeriveMsgKeysOverhead salt?) := by
  cases salt? <;> (apply eval_mkOracleWrap_pure hO p fuel; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem eval_mkPrimAeadFn (hO : HandlesPrimOracle emitPrim oracleSem qCost) (p : FProg) (fuel : Nat) (q : PrimQuery) (mk : MessageKeys) (ad payload : Bytes)
    (hTag : primQueryToFVal q = .tagged (primQueryTag q) (.tuple [messageKeysToFVal mk, .tuple [.bytes ad, .bytes payload]]))
    (hQCap : primQueryCap q = 9 * (mk.cipherKey.length + mk.macKey.length + mk.iv.length + ad.length + payload.length) + 24)
    (hACap : primAnsCap q = 3 * primQueryCap q + 262144) :
    PrimWrapSpec emitPrim oracleSem qCost p fuel (mkPrimAeadFn (primQueryTag q)) [messageKeysToFVal mk, .bytes ad, .bytes payload] q primAeadOverhead := by
  apply eval_mkOracleWrap_pure hO p fuel
  exact ⟨hTag.symm, congrArg FVal.nat hQCap.symm, congrArg FVal.nat (by rw [hACap, hQCap]; rfl), rfl⟩

/-- Unified `evalFStmt` equivalence for all 19 `PrimQuery` wrapper functions in `cryptoFns`. -/
theorem eval_primFn (hO : HandlesPrimOracle emitPrim oracleSem qCost) (p : FProg) (fuel : Nat) (q : PrimQuery) :
    PrimWrapSpec emitPrim oracleSem qCost p fuel (primFnOf q) (primQueryArgs q) q (primOverhead q) := by
  cases q with
  | x25519Base a | isCanonical a | pow8 a | sigPkGen a | kemKeyGen a | hkdfDerive96 a | chainKdfSeed a | chainKdfNext a =>
      exact eval_mkPrim1Fn hO p fuel _ a rfl rfl rfl
  | x25519 a b | kemEncaps a b | kemDecaps a b | rootCreateChain a b => exact eval_mkPrim2Fn hO p fuel _ false a b rfl rfl rfl
  | spqrInitSend a b | spqrInitRecv a b => exact eval_mkPrim2Fn hO p fuel _ true a b rfl rfl rfl
  | sigSign a b c | sigVerify a b c => exact eval_mkPrim3Fn hO p fuel _ a b c rfl rfl rfl
  | deriveMsgKeys s s? => exact eval_primDeriveMsgKeysFn hO p fuel s s?
  | aeadEnc mk a c | aeadDec mk a c => exact eval_mkPrimAeadFn hO p fuel _ mk a c rfl rfl rfl

end PrimWrapperEval

/-! ## 7. Pure Derived Protocol Helper Equivalences -/

section PureDerivedEval

variable {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) (p : FProg)

@[expose] def encodeTagKeyCost (n : Nat) : FCost := { steps := 3, bulk := n + 1, q := 0, heap := n + 6 }

theorem eval_encodeECFn (fuel : Nat) (pk : Bytes) :
    ∃ env', env' 0 = .bytes (encodeEC pk) ∧
      evalFStmt oracleSem p fuel encodeECFn.body (mkCalleeEnv [.bytes pk]) = pure (some (env', encodeTagKeyCost pk.length)) := by
  apply pure_body_match oracleSem p fuel
  refine ⟨rfl, ?_⟩; simp only [encodeTagKeyCost, List.length_cons, List.length_nil, fcost_add_mk]; congr 1 <;> omega
theorem eval_encodeKEMFn (fuel : Nat) (pk : Bytes) :
    ∃ env', env' 0 = .bytes (encodeKEM pk) ∧
      evalFStmt oracleSem p fuel encodeKEMFn.body (mkCalleeEnv [.bytes pk]) = pure (some (env', encodeTagKeyCost pk.length)) := by
  apply pure_body_match oracleSem p fuel
  refine ⟨rfl, ?_⟩; simp only [encodeTagKeyCost, List.length_cons, List.length_nil, fcost_add_mk]; congr 1 <;> omega
@[expose] def fitBytesCost (n len : Nat) : FCost :=
  if len ≤ n then { steps := (n - len) + 6, bulk := n, q := 0, heap := 2 * n - len + 10 } else { steps := 5, bulk := n, q := 0, heap := n + 8 }
theorem eval_fitBytesFn (fuel n : Nat) (bs : Bytes) :
    ∃ env', env' 0 = .bytes (fitBytesRef n bs) ∧
      evalFStmt oracleSem p fuel fitBytesFn.body (mkCalleeEnv [.nat n, .bytes bs]) = pure (some (env', fitBytesCost n bs.length)) := by
  apply pure_body_match oracleSem p fuel
  by_cases hle : bs.length ≤ n
  · simp [fitBytesFn, seqList, evalPureStmt, Syntax.evalPureAtom, FBinOp.eval, MainSecurity.RAMBinOp.eval,
      mkCalleeEnv, hle, fitBytesCost, fitBytesRef, List.take_of_length_le hle, fcost_add_mk]; omega
  · have hlt : n ≤ bs.length := by omega
    have hsub : n - bs.length = 0 := by omega
    simp [fitBytesFn, seqList, evalPureStmt, Syntax.evalPureAtom, FBinOp.eval, mkCalleeEnv,
      hle, hlt, fitBytesCost, fitBytesRef, hsub, fcost_add_mk]; omega
@[expose] def buildSecretsCost (l1 l2 l3 : Nat) (dh4? : Option Bytes) (lss : Nat) : FCost :=
  let b1 := 32 + l1; let b2 := b1 + l2; let b3 := b2 + l3
  match dh4? with
  | none => { steps := 41, bulk := b1 + b2 + b3 + (b3 + lss), q := 0, heap := 34 + (2 + b1) + (2 + b2) + (2 + b3) + 6 + (2 + b3 + lss) }
  | some d4 => let b4 := b3 + d4.length; { steps := 43, bulk := b1 + b2 + b3 + b4 + (b4 + lss), q := 0, heap := 34 + (2 + b1) + (2 + b2) + (2 + b3) + 6 + (2 + b4) + (2 + b4 + lss) }
theorem eval_buildSecretsFn (fuel : Nat) (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) (ss : Bytes) :
    ∃ env', env' 0 = .bytes (buildSecrets dh1 dh2 dh3 dh4? ss) ∧
      evalFStmt oracleSem p fuel buildSecretsFn.body (mkCalleeEnv [.bytes dh1, .bytes dh2, .bytes dh3, optToFVal .bytes dh4?, .bytes ss]) =
        pure (some (env', buildSecretsCost dh1.length dh2.length dh3.length dh4? ss.length)) := by
  have hFLen : F_X25519.length = 32 := rfl
  cases dh4? <;>
    ( apply pure_body_match oracleSem p fuel
      refine ⟨congrArg FVal.bytes (by simp [buildSecrets, List.append_assoc]), ?_⟩
      simp only [buildSecretsCost, List.length_append, hFLen, fcost_add_mk]; congr 1 <;> omega )
@[expose] def dhOptNonZeroCost : Option Bytes → FCost
  | none => { steps := 5, bulk := 0, q := 0, heap := 8 }
  | some dh => { steps := 41, bulk := min dh.length 32, q := 0, heap := 46 }
theorem eval_dhOptNonZeroFn (fuel : Nat) (dh? : Option Bytes) :
    ∃ env', env' 0 = .bool (dhOptNonZero dh?) ∧
      evalFStmt oracleSem p fuel dhOptNonZeroFn.body (mkCalleeEnv [optToFVal .bytes dh?]) = pure (some (env', dhOptNonZeroCost dh?)) := by
  cases dh? with
  | none => apply pure_body_match oracleSem p fuel; exact ⟨rfl, rfl⟩
  | some dh =>
      apply pure_body_match oracleSem p fuel
      refine ⟨congrArg FVal.bool (by simp only [dhOptNonZero, bne]; exact Bool.eq_iff_iff.mpr (by simp)), ?_⟩
      simp only [dhOptNonZeroCost, List.length_replicate, fcost_add_mk]; congr 1; omega

@[expose] def sampleDRKey96VM : OracleComp (unifSpec + W) DRKey := do
  let rk ← sampleBytes (W := W) 32; let ck ← sampleBytes (W := W) 32; let pk ← sampleBytes (W := W) 32; pure ⟨rk, ck, pk⟩
@[expose] def sampleDRKey96Cost : FCost := { steps := 105, bulk := 0, q := 0, heap := 110 }

theorem eval_sampleDRKey96Fn (fuel : Nat) :
    ∃ envK : DRKey → FEnv, (∀ dk, envK dk 0 = drKeyToFVal dk) ∧
      evalFStmt oracleSem p fuel sampleDRKey96Fn.body (mkCalleeEnv []) =
        sampleDRKey96VM (W := W) >>= fun dk => pure (some (envK dk, sampleDRKey96Cost)) := by
  refine ⟨fun dk => Function.update (Function.update (Function.update (Function.update
      (Function.update (mkCalleeEnv []) 1 (.bytes dk.rootKey)) 2 (.bytes dk.chainKey))
      3 (.bytes dk.pqrKey)) 4 (.tuple [.bytes dk.chainKey, .bytes dk.pqrKey])) 0 (drKeyToFVal dk), fun _ => by simp, ?_⟩
  dsimp only [sampleDRKey96Fn, seqList, sampleDRKey96VM]
  rw [evalFStmt_seq, evalFStmt_randBytes, fOptBind_bind]; simp only [bind_assoc]; congr 1; funext rk
  rw [fOptBind_pure_some]; dsimp only; rw [evalFStmt_seq, evalFStmt_randBytes, fOptBind_bind, fOptMap_bind]; congr 1; funext ck
  rw [fOptBind_pure_some]; dsimp only; rw [evalFStmt_seq, evalFStmt_randBytes, fOptBind_bind, fOptMap_bind, fOptMap_bind]; congr 1; funext pk
  rw [fOptBind_pure_some]; dsimp only
  rw [evalFStmt_of_evalPureStmt oracleSem p fuel (by simp [evalPureStmt, Syntax.evalPureAtom, fcost_add_mk]; exact ⟨rfl, rfl⟩)]
  simp only [fOptMap_pure_some, pure_bind, fcost_add_mk, sampleDRKey96Cost, drKeyToFVal]

theorem sampleBytes_add (m n : Nat) :
    sampleBytes (W := W) (m + n) = (sampleBytes (W := W) m >>= fun a => sampleBytes (W := W) n >>= fun b => pure (a ++ b)) := by
  induction m with
  | zero => simp [sampleBytes]
  | succ m ih => rw [Nat.succ_add]; simp only [sampleBytes, bind_assoc, pure_bind, ih, List.cons_append]

end PureDerivedEval

/-! ## 8. Composite `CryptoInstalled` Helper Equivalences -/

section CompositeEval

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {oracleSem : OracleHandler W} {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}

@[expose] def pow8EqSpec (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (a b : Bytes) : OracleComp (unifSpec + W) Bool := do
  let pa ← emitPrim (.pow8 a); let pb ← emitPrim (.pow8 b); pure (decide (pa = pb))

theorem eval_pow8EqFn (hO : HandlesPrimOracle emitPrim oracleSem qCost) {baseFnId : Nat} {p : FProg}
    (hInst : CryptoInstalled baseFnId p) (fuel : Nat) (hFuel : 1 ≤ fuel) (a b : Bytes) :
    ∃ envK : Bytes → Bytes → FEnv, (∀ pa pb, envK pa pb 0 = .bool (decide (pa = pb))) ∧
      evalFStmt oracleSem p fuel (pow8EqFn baseFnId).body (mkCalleeEnv [.bytes a, .bytes b]) =
        (emitPrim (.pow8 a) >>= fun pa => emitPrim (.pow8 b) >>= fun pb =>
          pure (some (envK pa pb, { steps := 27, bulk := min pa.length pb.length, q := 0, heap := 36 } +
            qCostAt qCost (.pow8 a) pa + qCostAt qCost (.pow8 b) pb))) := by
  cases fuel with | zero => omega | succ fuel' =>
  have hPow : p[baseFnId + idPrimPow8]? = some primPow8Fn := cryptoInstalled_primFn hInst (.pow8 a)
  obtain ⟨eA, heA0, heA⟩ := eval_primFn hO p fuel' (.pow8 a)
  obtain ⟨eB, heB0, heB⟩ := eval_primFn hO p fuel' (.pow8 b)
  dsimp only [primFnOf, primQueryArgs, primOverhead, primAnsToFVal] at heA0 heA heB0 heB
  dsimp only [pow8EqFn, seqList]
  rw [evalFStmt_seq_call_bind oracleSem p fuel' hPow rfl (by simpa [mkCalleeEnv] using heA)]
  refine ⟨fun pa pb => Function.update (Function.update (Function.update (mkCalleeEnv [.bytes a, .bytes b]) 2 (.bytes pa)) 3 (.bytes pb)) 0 (.bool (decide (pa = pb))), fun _ _ => by simp, ?_⟩
  congr 1; funext pa; rw [heA0]
  rw [evalFStmt_seq_call_bind oracleSem p fuel' hPow rfl (by simpa [mkCalleeEnv] using heB), fOptMap_bind]
  congr 1; funext pb; rw [heB0]
  rw [evalFStmt_of_evalPureStmt oracleSem p _ (by simp [evalPureStmt, Syntax.evalPureAtom]; exact ⟨rfl, rfl⟩)]
  simp only [fOptMap_pure_some]; congr 2; ext
  · rfl
  · dsimp only [qCostAt]; cases qCost (.pow8 a) pa (primQueryCap (.pow8 a)) (primAnsCap (.pow8 a))
    cases qCost (.pow8 b) pb (primQueryCap (.pow8 b)) (primAnsCap (.pow8 b))
    simp only [prim1Overhead, List.length_cons, List.length_nil, fcost_add_mk, FCost.mk.injEq]; omega

theorem eval_sampleKemKeyGenFn (hO : HandlesPrimOracle emitPrim oracleSem qCost) {baseFnId : Nat} {p : FProg}
    (hInst : CryptoInstalled baseFnId p) (fuel : Nat) (hFuel : 1 ≤ fuel) :
    ∃ envK : Bytes → (Bytes × Bytes) → FEnv, (∀ seed kp, envK seed kp 0 = bytesPairToFVal kp) ∧
      evalFStmt oracleSem p fuel (sampleKemKeyGenFn baseFnId).body (mkCalleeEnv []) =
        (sampleBytes (W := W) 64 >>= fun seed => emitPrim (.kemKeyGen seed) >>= fun kp =>
          pure (some (envK seed kp, { steps := 78, bulk := 0, q := 0, heap := 83 } + qCostAt qCost (.kemKeyGen seed) kp))) := by
  cases fuel with | zero => omega | succ fuel' =>
  have hKg : p[baseFnId + idPrimKemKeyGen]? = some primKemKeyGenFn := cryptoInstalled_primFn hInst (.kemKeyGen [])
  dsimp only [sampleKemKeyGenFn, seqList]; rw [evalFStmt_seq, evalFStmt_randBytes, fOptBind_bind]
  refine ⟨fun seed kp => Function.update (Function.update (mkCalleeEnv []) 1 (.bytes seed)) 0 (bytesPairToFVal kp), fun _ _ => by simp, ?_⟩
  congr 1; funext seed; rw [fOptBind_pure_some]; dsimp only; rw [evalFStmt_call _ _ _ _ _ _ _ hKg rfl]
  obtain ⟨eK, heK0, heK⟩ := eval_primFn hO p fuel' (.kemKeyGen seed)
  dsimp only [primFnOf, primQueryArgs, primOverhead, primAnsToFVal] at heK0 heK
  simp only [List.map, Function.update_self]; rw [heK, fOptMap_bind, fOptMap_bind]
  congr 1; funext kp; rw [fOptMap_pure_some, fOptMap_pure_some]; dsimp only; rw [heK0]; congr 2; ext
  · rfl
  · dsimp only [qCostAt]; cases qCost (.kemKeyGen seed) kp (primQueryCap (.kemKeyGen seed)) (primAnsCap (.kemKeyGen seed))
    simp only [prim1Overhead, List.length_cons, List.length_nil, fcost_add_mk, FCost.mk.injEq]; omega

theorem eval_checkBundleSigsFn (hO : HandlesPrimOracle emitPrim oracleSem qCost) {baseFnId : Nat} {p : FProg}
    (hInst : CryptoInstalled baseFnId p) (fuel : Nat) (hFuel : 1 ≤ fuel) (sigPkB spkB spkSig pqspkB pqspkSig : Bytes) :
    let q1 := PrimQuery.sigVerify sigPkB (encodeEC spkB) spkSig
    let q2 := PrimQuery.sigVerify sigPkB (encodeKEM pqspkB) pqspkSig
    ∃ envK : Bool → Bool → FEnv, (∀ v1 v2, envK v1 v2 0 = .bool (v1 && v2)) ∧
      evalFStmt oracleSem p fuel (checkBundleSigsFn baseFnId).body
          (mkCalleeEnv [.bytes sigPkB, .bytes spkB, .bytes spkSig, .bytes pqspkB, .bytes pqspkSig]) =
        (emitPrim q1 >>= fun v1 => emitPrim q2 >>= fun v2 =>
          pure (some (envK v1 v2,
            { steps := 64, bulk := spkB.length + pqspkB.length + 2, q := 0,
              heap := spkB.length + pqspkB.length + 78 + (if v1 then 0 else 2) } +
              qCostAt qCost q1 v1 + qCostAt qCost q2 v2))) := by
  intro q1 q2; cases fuel with | zero => omega | succ fuel' =>
  have hEC : p[baseFnId + idEncodeEC]? = some encodeECFn := cryptoInstalled_lookup hInst (by decide)
  have hKM : p[baseFnId + idEncodeKEM]? = some encodeKEMFn := cryptoInstalled_lookup hInst (by decide)
  have hSV : p[baseFnId + idPrimSigVerify]? = some primSigVerifyFn := cryptoInstalled_primFn hInst q1
  obtain ⟨e1, he10, he1⟩ := eval_encodeECFn oracleSem p fuel' spkB
  obtain ⟨e2, he20, he2⟩ := eval_encodeKEMFn oracleSem p fuel' pqspkB
  obtain ⟨eV1, heV10, heV1⟩ := eval_primFn hO p fuel' q1
  obtain ⟨eV2, heV20, heV2⟩ := eval_primFn hO p fuel' q2
  dsimp only [q1, q2, primFnOf, primQueryArgs, primOverhead, primAnsToFVal] at heV10 heV1 heV20 heV2
  dsimp only [checkBundleSigsFn, seqList]
  rw [evalFStmt_seq_call_pure oracleSem p fuel' hEC rfl (by simpa [mkCalleeEnv] using he1), he10]
  rw [evalFStmt_seq_call_bind oracleSem p fuel' hSV rfl (by simpa [mkCalleeEnv] using heV1), fOptMap_bind]
  refine ⟨fun v1 v2 => Function.update (Function.update (Function.update (Function.update
      (Function.update (mkCalleeEnv [.bytes sigPkB, .bytes spkB, .bytes spkSig, .bytes pqspkB, .bytes pqspkSig])
        5 (.bytes (encodeEC spkB))) 6 (.bool v1)) 5 (.bytes (encodeKEM pqspkB))) 7 (.bool v2)) 0 (.bool (v1 && v2)), fun _ _ => by simp, ?_⟩
  congr 1; funext v1; rw [heV10]
  rw [evalFStmt_seq_call_pure oracleSem p fuel' hKM rfl (by simpa [mkCalleeEnv] using he2), he20]
  rw [evalFStmt_seq_call_bind oracleSem p fuel' hSV rfl (by simpa [mkCalleeEnv] using heV2)]
  simp only [fOptMap_bind]; congr 1; funext v2; rw [heV20]; dsimp only [qCostAt]
  cases qCost q1 v1 (primQueryCap q1) (primAnsCap q1); cases qCost q2 v2 (primQueryCap q2) (primAnsCap q2)
  cases v1 <;>
    ( rw [evalFStmt_of_evalPureStmt oracleSem p _ (by simp [evalPureStmt, Syntax.evalPureAtom, fcost_add_mk]; exact ⟨rfl, rfl⟩)]
      simp only [fOptMap_pure_some]; congr 2; ext
      · simp
      · simp only [encodeTagKeyCost, prim3Overhead, List.length_cons, List.length_nil, fcost_add_mk, FCost.mk.injEq, ↓reduceIte, Bool.false_eq_true]; omega )

end CompositeEval

end Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
