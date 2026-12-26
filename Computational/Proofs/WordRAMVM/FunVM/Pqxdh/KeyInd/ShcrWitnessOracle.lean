/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stdlib.Transducer
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.DriverBase
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers

import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAMVM.FunVM.WireCodec
import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
import Computational.Proofs.WordRAMVM.FunVM.StaticSafety

/-!
# FunVM PQXDH `KemShCr` Oracle Handler, Prefix Lifting, & Transfer Safety (`ShcrWitnessOracle`)

Provides:
1. The constant-cost bounded oracle handler `shcrOracleHandler n` (`OracleHandlerSoundOnAns` at
   `stepMult = 32` and `shcrMaxAnsWords n`), together with `primOracleHandlerZero` and `emitPrimShort`.
2. Prefix lifting `evalFStmt_append_prefix` (`shcrFProg` inside `shcrWitnessProg`).
3. Instantiation of `FunVM.StaticSafety` (`shcrStaticCfg`) on `shcrWitnessProg` and the unified
   monoid-homomorphism transfer + `FExecSafe` theorem `funCallOk_of_evalOk_zero` plus
   `evalOk_shcrInner_ret`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessOracle

open _root_.SignalPqxdh (Bytes Setup QueryBudget PrimQuery primSpec)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget)
open _root_.MainSecurity (BitCodec LawfulBitCodec Fits ShortAnsAt specAnsAt restrictAnsAt
  ramWireMax)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_list lawfulBitCodec_uint8
  lawfulBitCodec_option lawfulBitCodec_nat)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal WireSchema FStmt FFunc FProg
  FCost FEnv mkCalleeEnv evalFStmt OracleHandler)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (encode bitCodec_encode_bytes_length)
open Computational.Proofs.WordRAMVM.FunVM.Compile (OracleHandlerSoundOnAns restrictOracleHandler)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (costLe)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (FunCallOk)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (CoupledOnAns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (optToFVal primQueryTag primQuerySchema
  primRespSchema primQueryPayToFVal primQueryToFVal primAnsToFVal primRespToFVal fvalToPrimQuery
  fvalToPrimQuery_toFVal wireSchemaEqb wireSchemaEqb_refl primQueryCap primAnsCap
  encode_primQuery_length_le encode_primSigma_length_le primQueryOp primOracleHandlerWith
  HandlesPrimOracle cryptoFns cryptoFns_size seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns avlFns)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId
  idEvalRo effHasTb effTbVal effSIdx effTbVal_le effSIdx_le shcrTailFns shcrFProg_hasAvlFns
  shcrFProg_cryptoInstalled shcrFProg_getElem_tail handleGenSPKFn handleInitiateFn
  extractCollidingFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  shortAns_pow8_len shortAns_x25519_len shortAns_x25519Base_len shortAns_sigSign_len
  shortAns_kemKeyGen_len shortAns_kemEncaps_len shortAns_kemDecaps_len)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg (shcrMaxB shcrQMax shcrAMax
  shcrStepPerQ shcrBulkPerQ shcrHeapPerQ shcrMaxAnsWords guardRespFn wInitFn wHandle1Fn wOnHalt1Fn
  wResumeFn wHandle2Fn wFinishFn shcrWitnessProg shcrWitnessProg_size shcrWitnessProg_get_lt
  shcrWitnessProg_get_73 shcrWitnessProg_get_74 shcrWitnessProg_get_75 shcrWitnessProg_get_76
  shcrWitnessProg_get_77 shcrWitnessProg_get_78 shcrWitnessProg_get_79 idGuardResp idWInit
  idWHandle1 idWOnHalt1 idWResume idWHandle2 idWFinish)
open Computational.Proofs.WordRAMVM.FunVM.StaticSafety (StaticCfg VKind AReg optNatLe
  checkGenericFn checkListAux checkListAux_sound VKindOk ValRegOk valRegOk_ofKind valRegOk_defSmall
  vkindOk_mono StmtRefines FFuncRefines ffuncRefines_refl OracleTransferOk ProgStaticOk
  needCallDepth mkZeroOracleHandler mkConstCostOracleHandler restrict_mkConstCost_eq_mapAddQ_mkZero
  oracleHandlerSoundOnAns_mkConstCost_noNat ceilDiv_mul_ge fits_add_sub_one_of_lt_pow
  evalOk_ret_typed FValStateFields FValOracleResp1)

public section

/-! ## 1. Bounded Constant-Cost Oracle Handler & Prefix Lifting -/

mutual
private theorem wireSchemaEqb_eq : ∀ s1 s2, wireSchemaEqb s1 s2 = true → s1 = s2
  | .unit, s2, h => by cases s2 <;> simp [wireSchemaEqb] at h ⊢
  | .bool, s2, h => by cases s2 <;> simp [wireSchemaEqb] at h ⊢
  | .nat, s2, h => by cases s2 <;> simp [wireSchemaEqb] at h ⊢
  | .uint8, s2, h => by cases s2 <;> simp [wireSchemaEqb] at h ⊢
  | .uint32, s2, h => by cases s2 <;> simp [wireSchemaEqb] at h ⊢
  | .bytes, s2, h => by cases s2 <;> simp [wireSchemaEqb] at h ⊢
  | .fin a, s2, h => by cases s2 <;> simp [wireSchemaEqb] at h ⊢; exact h
  | .fixedBytes a, s2, h => by cases s2 <;> simp [wireSchemaEqb] at h ⊢; exact h
  | .opt a, s2, h => by cases s2 <;> simp [wireSchemaEqb] at h ⊢; exact wireSchemaEqb_eq a _ h
  | .list a, s2, h => by cases s2 <;> simp [wireSchemaEqb] at h ⊢; exact wireSchemaEqb_eq a _ h
  | .sum a1 b1, s2, h => by
      cases s2 <;> simp [wireSchemaEqb] at h ⊢
      exact ⟨wireSchemaEqb_eq a1 _ h.1, wireSchemaEqb_eq b1 _ h.2⟩
  | .pair a1 b1, s2, h => by
      cases s2 <;> simp [wireSchemaEqb] at h ⊢
      exact ⟨wireSchemaEqb_eq a1 _ h.1, wireSchemaEqb_eq b1 _ h.2⟩
  | .natTagged bs1, s2, h => by
      cases s2 <;> simp [wireSchemaEqb] at h ⊢
      exact wireSchemaListEqb_eq bs1 _ h

private theorem wireSchemaListEqb_eq :
    ∀ bs1 bs2,
      Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.wireSchemaListEqb bs1 bs2 = true → bs1 = bs2
  | [], bs2, h => by cases bs2 <;> simp [Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.wireSchemaListEqb] at h ⊢
  | x :: xs, bs2, h => by
      cases bs2 with
      | nil => simp [Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.wireSchemaListEqb] at h
      | cons y ys =>
          simp only [Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.wireSchemaListEqb,
            Bool.and_eq_true] at h
          exact congrArg₂ List.cons (wireSchemaEqb_eq x y h.1) (wireSchemaListEqb_eq xs ys h.2)
end

private theorem cryptoWireSchemaEqb_eq_static (s1 s2 : WireSchema) :
    wireSchemaEqb s1 s2 = Computational.Proofs.WordRAMVM.FunVM.StaticSafety.wireSchemaEqb s1 s2 := by
  cases h1 : wireSchemaEqb s1 s2 with
  | true =>
      cases wireSchemaEqb_eq s1 s2 h1
      exact (Computational.Proofs.WordRAMVM.FunVM.StaticSafety.wireSchemaEqb_refl s1).symm
  | false =>
      cases h2 : Computational.Proofs.WordRAMVM.FunVM.StaticSafety.wireSchemaEqb s1 s2 with
      | false => rfl
      | true =>
          cases Computational.Proofs.WordRAMVM.FunVM.StaticSafety.wireSchemaEqb_eq s1 s2 h2
          rw [wireSchemaEqb_refl] at h1; cases h1

private theorem fvalToOptBytes_eq {v : FVal} {o : Option Bytes}
    (h : Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.fvalToOpt
           Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.fvalToBytes v = some o) :
    v = optToFVal .bytes o := by
  cases v with
  | tagged t p =>
      match t with
      | 0 => cases p with | unit => cases h; rfl | _ => cases h
      | 1 => cases p with | bytes _ => cases h; rfl | _ => cases h
      | _ + 2 => cases h
  | _ => cases h

private theorem fval_is_bytes {α : Type} (f : FVal → Option α) {v : FVal} {x : α}
    (hu : f .unit = none) (hb : ∀ b, f (.bool b) = none) (hn : ∀ n, f (.nat n) = none)
    (ht : ∀ l, f (.tuple l) = none) (hg : ∀ t p, f (.tagged t p) = none) (hl : ∀ l, f (.list l) = none)
    (h : f v = some x) : ∃ a, v = .bytes a ∧ f (.bytes a) = some x := by
  cases v with
  | bytes a => exact ⟨a, rfl, h⟩
  | unit => rw [hu] at h; cases h
  | bool _ => rw [hb] at h; cases h
  | nat _ => rw [hn] at h; cases h
  | tuple _ => rw [ht] at h; cases h
  | tagged _ _ => rw [hg] at h; cases h
  | list _ => rw [hl] at h; cases h

private theorem fval_is_tuple {α : Type} (f : FVal → Option α) {v : FVal} {x : α}
    (hu : f .unit = none) (hb : ∀ b, f (.bool b) = none) (hn : ∀ n, f (.nat n) = none)
    (hby : ∀ b, f (.bytes b) = none) (hg : ∀ t p, f (.tagged t p) = none) (hl : ∀ l, f (.list l) = none)
    (h : f v = some x) : ∃ l, v = .tuple l ∧ f (.tuple l) = some x := by
  cases v with
  | tuple l => exact ⟨l, rfl, h⟩
  | unit => rw [hu] at h; cases h
  | bool _ => rw [hb] at h; cases h
  | nat _ => rw [hn] at h; cases h
  | bytes _ => rw [hby] at h; cases h
  | tagged _ _ => rw [hg] at h; cases h
  | list _ => rw [hl] at h; cases h

private theorem fval_is_bytes2 {α : Type} (f : FVal → Option α) {v : FVal} {x : α}
    (hu : f .unit = none) (hb : ∀ b, f (.bool b) = none) (hn : ∀ n, f (.nat n) = none)
    (hby : ∀ b, f (.bytes b) = none) (hg : ∀ t p, f (.tagged t p) = none) (hl : ∀ l, f (.list l) = none)
    (ht0 : f (.tuple []) = none)
    (haU : ∀ l, f (.tuple (.unit :: l)) = none) (haB : ∀ a l, f (.tuple (.bool a :: l)) = none)
    (haN : ∀ a l, f (.tuple (.nat a :: l)) = none) (haT : ∀ a l, f (.tuple (.tuple a :: l)) = none)
    (haG : ∀ t p l, f (.tuple (.tagged t p :: l)) = none) (haL : ∀ a l, f (.tuple (.list a :: l)) = none)
    (ht1 : ∀ a, f (.tuple [.bytes a]) = none)
    (hbU : ∀ a l, f (.tuple (.bytes a :: .unit :: l)) = none)
    (hbB : ∀ a b l, f (.tuple (.bytes a :: .bool b :: l)) = none)
    (hbN : ∀ a b l, f (.tuple (.bytes a :: .nat b :: l)) = none)
    (hbT : ∀ a b l, f (.tuple (.bytes a :: .tuple b :: l)) = none)
    (hbG : ∀ a t p l, f (.tuple (.bytes a :: .tagged t p :: l)) = none)
    (hbL : ∀ a b l, f (.tuple (.bytes a :: .list b :: l)) = none)
    (ht3 : ∀ a b c l, f (.tuple (.bytes a :: .bytes b :: c :: l)) = none)
    (h : f v = some x) : ∃ a b, v = .tuple [.bytes a, .bytes b] ∧ f (.tuple [.bytes a, .bytes b]) = some x := by
  obtain ⟨l, rfl, h⟩ := fval_is_tuple f hu hb hn hby hg hl h
  cases l with
  | nil => rw [ht0] at h; cases h
  | cons va l1 =>
      obtain ⟨a, rfl, h⟩ := fval_is_bytes (fun u => f (.tuple (u :: l1)))
        (haU l1) (fun a => haB a l1) (fun a => haN a l1) (fun a => haT a l1) (fun t p => haG t p l1) (fun a => haL a l1) h
      cases l1 with
      | nil => rw [ht1] at h; cases h
      | cons vb l2 =>
          obtain ⟨b, rfl, h⟩ := fval_is_bytes (fun u => f (.tuple (.bytes a :: u :: l2)))
            (hbU a l2) (fun b => hbB a b l2) (fun b => hbN a b l2) (fun b => hbT a b l2) (fun t p => hbG a t p l2) (fun b => hbL a b l2) h
          cases l2 with
          | nil => exact ⟨a, b, rfl, h⟩
          | cons c l3 => rw [ht3] at h; cases h

private theorem fval_is_bytes3 {α : Type} (f : FVal → Option α) {v : FVal} {x : α}
    (hu : f .unit = none) (hb : ∀ b, f (.bool b) = none) (hn : ∀ n, f (.nat n) = none)
    (hby : ∀ b, f (.bytes b) = none) (hg : ∀ t p, f (.tagged t p) = none) (hl : ∀ l, f (.list l) = none)
    (ht0 : f (.tuple []) = none)
    (haU : ∀ l, f (.tuple (.unit :: l)) = none) (haB : ∀ a l, f (.tuple (.bool a :: l)) = none)
    (haN : ∀ a l, f (.tuple (.nat a :: l)) = none) (haT : ∀ a l, f (.tuple (.tuple a :: l)) = none)
    (haG : ∀ t p l, f (.tuple (.tagged t p :: l)) = none) (haL : ∀ a l, f (.tuple (.list a :: l)) = none)
    (ht1 : ∀ a, f (.tuple [.bytes a]) = none)
    (hpU : ∀ a l, f (.tuple (.bytes a :: .unit :: l)) = none)
    (hpB : ∀ a b l, f (.tuple (.bytes a :: .bool b :: l)) = none)
    (hpN : ∀ a b l, f (.tuple (.bytes a :: .nat b :: l)) = none)
    (hpBy : ∀ a b l, f (.tuple (.bytes a :: .bytes b :: l)) = none)
    (hpG : ∀ a t p l, f (.tuple (.bytes a :: .tagged t p :: l)) = none)
    (hpL : ∀ a b l, f (.tuple (.bytes a :: .list b :: l)) = none)
    (hp0 : ∀ a l, f (.tuple (.bytes a :: .tuple [] :: l)) = none)
    (h1U : ∀ a l1 l, f (.tuple (.bytes a :: .tuple (.unit :: l1) :: l)) = none)
    (h1B : ∀ a b l1 l, f (.tuple (.bytes a :: .tuple (.bool b :: l1) :: l)) = none)
    (h1N : ∀ a b l1 l, f (.tuple (.bytes a :: .tuple (.nat b :: l1) :: l)) = none)
    (h1T : ∀ a b l1 l, f (.tuple (.bytes a :: .tuple (.tuple b :: l1) :: l)) = none)
    (h1G : ∀ a t p l1 l, f (.tuple (.bytes a :: .tuple (.tagged t p :: l1) :: l)) = none)
    (h1L : ∀ a b l1 l, f (.tuple (.bytes a :: .tuple (.list b :: l1) :: l)) = none)
    (hp1 : ∀ a b l, f (.tuple (.bytes a :: .tuple [.bytes b] :: l)) = none)
    (h2U : ∀ a b l1 l, f (.tuple (.bytes a :: .tuple (.bytes b :: .unit :: l1) :: l)) = none)
    (h2B : ∀ a b c l1 l, f (.tuple (.bytes a :: .tuple (.bytes b :: .bool c :: l1) :: l)) = none)
    (h2N : ∀ a b c l1 l, f (.tuple (.bytes a :: .tuple (.bytes b :: .nat c :: l1) :: l)) = none)
    (h2T : ∀ a b c l1 l, f (.tuple (.bytes a :: .tuple (.bytes b :: .tuple c :: l1) :: l)) = none)
    (h2G : ∀ a b t p l1 l, f (.tuple (.bytes a :: .tuple (.bytes b :: .tagged t p :: l1) :: l)) = none)
    (h2L : ∀ a b c l1 l, f (.tuple (.bytes a :: .tuple (.bytes b :: .list c :: l1) :: l)) = none)
    (hp3 : ∀ a b c d l1 l, f (.tuple (.bytes a :: .tuple (.bytes b :: .bytes c :: d :: l1) :: l)) = none)
    (ht3 : ∀ a b c d l, f (.tuple (.bytes a :: .tuple [.bytes b, .bytes c] :: d :: l)) = none)
    (h : f v = some x) :
    ∃ a b c, v = .tuple [.bytes a, .tuple [.bytes b, .bytes c]] ∧
      f (.tuple [.bytes a, .tuple [.bytes b, .bytes c]]) = some x := by
  obtain ⟨l, rfl, h⟩ := fval_is_tuple f hu hb hn hby hg hl h
  cases l with
  | nil => rw [ht0] at h; cases h
  | cons va l1 =>
      obtain ⟨a, rfl, h⟩ := fval_is_bytes (fun u => f (.tuple (u :: l1)))
        (haU l1) (fun a => haB a l1) (fun a => haN a l1) (fun a => haT a l1) (fun t p => haG t p l1) (fun a => haL a l1) h
      cases l1 with
      | nil => rw [ht1] at h; cases h
      | cons vp l2 =>
          obtain ⟨b, c, rfl, h⟩ := fval_is_bytes2 (fun u => f (.tuple (.bytes a :: u :: l2)))
            (hpU a l2) (fun b => hpB a b l2) (fun b => hpN a b l2) (fun b => hpBy a b l2) (fun t p => hpG a t p l2) (fun b => hpL a b l2)
            (hp0 a l2) (fun l => h1U a l l2) (fun b l => h1B a b l l2) (fun b l => h1N a b l l2) (fun b l => h1T a b l l2)
            (fun t p l => h1G a t p l l2) (fun b l => h1L a b l l2) (fun b => hp1 a b l2)
            (fun b l => h2U a b l l2) (fun b c l => h2B a b c l l2) (fun b c l => h2N a b c l l2)
            (fun b c l => h2T a b c l l2) (fun b t p l => h2G a b t p l l2) (fun b c l => h2L a b c l l2)
            (fun b c d l => hp3 a b c d l l2) h
          cases l2 with
          | nil => exact ⟨a, b, c, rfl, h⟩
          | cons d l3 => rw [ht3] at h; cases h

private theorem fvalToMessageKeys_eq {v : FVal} {mk : _root_.SignalPqxdh.MessageKeys}
    (h : Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.fvalToMessageKeys v = some mk) :
    v = Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.messageKeysToFVal mk := by
  obtain ⟨ck, m, iv, rfl, h⟩ := fval_is_bytes3 Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.fvalToMessageKeys
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h
  cases h; rfl

private theorem fvalToPrimQuery_eq {v : FVal} {q : PrimQuery}
    (h : fvalToPrimQuery v = some q) : v = primQueryToFVal q := by
  cases v with
  | tagged t pay =>
      match t with
      | 1 | 2 | 3 | 4 | 7 | 10 | 12 | 13 =>
          obtain ⟨a, rfl, h⟩ := fval_is_bytes (fun p => fvalToPrimQuery (.tagged _ p))
            rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) h
          cases h; rfl
      | 0 | 8 | 9 | 11 | 14 | 15 =>
          obtain ⟨a, b, rfl, h⟩ := fval_is_bytes2 (fun p => fvalToPrimQuery (.tagged _ p))
            rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl
            (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun _ _ _ _ => rfl) h
          cases h; rfl
      | 5 | 6 =>
          obtain ⟨a, b, c, rfl, h⟩ := fval_is_bytes3 (fun p => fvalToPrimQuery (.tagged _ p))
            rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl
            (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
            (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
            (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
            (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h
          cases h; rfl
      | 16 =>
          obtain ⟨l, rfl, h⟩ := fval_is_tuple (fun p => fvalToPrimQuery (.tagged 16 p))
            rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) h
          cases l with
          | nil => cases h
          | cons va l1 =>
              obtain ⟨s, rfl, h⟩ := fval_is_bytes (fun u => fvalToPrimQuery (.tagged 16 (.tuple (u :: l1))))
                rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) h
              cases l1 with
              | nil => cases h
              | cons o l2 =>
                  cases l2 with
                  | nil =>
                      change (Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.fvalToOpt
                        Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.fvalToBytes o).map
                        (.deriveMsgKeys s) = some q at h
                      rw [Option.map_eq_some_iff] at h
                      rcases h with ⟨salt?, hs, rfl⟩
                      rw [fvalToOptBytes_eq hs]; rfl
                  | cons _ _ => cases h
      | 17 | 18 =>
          obtain ⟨l, rfl, h⟩ := fval_is_tuple (fun p => fvalToPrimQuery (.tagged _ p))
            rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) h
          cases l with
          | nil => cases h
          | cons m l1 =>
              cases l1 with
              | nil => cases h
              | cons vp l2 =>
                  obtain ⟨a, b, rfl, h⟩ := fval_is_bytes2 (fun u => fvalToPrimQuery (.tagged _ (.tuple (m :: u :: l2))))
                    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl
                    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
                    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
                    (fun _ _ _ _ => rfl) h
                  cases l2 with
                  | nil =>
                      change (Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.fvalToMessageKeys m).map _ = some q at h
                      rw [Option.map_eq_some_iff] at h
                      rcases h with ⟨mk, hmk, rfl⟩
                      rw [fvalToMessageKeys_eq hmk]; rfl
                  | cons _ _ => cases h
      | _ + 19 => cases h
  | _ => cases h

private theorem app_r3 (t a b c : List Bool) : t ++ (a ++ (b ++ c)) = t ++ a ++ b ++ c := by
  simp only [List.append_assoc]

private theorem app_aead (t ck mk iv a p : List Bool) :
    t ++ ((ck ++ (mk ++ iv)) ++ (a ++ p)) = t ++ (ck ++ mk ++ iv) ++ a ++ p := by
  simp only [List.append_assoc]

private theorem encode_primQuery (q : PrimQuery) :
    encode primQuerySchema (primQueryToFVal q) = some (BitCodec.encode q) := by
  cases q with
  | x25519Base _ | isCanonical _ | pow8 _ | sigPkGen _ | kemKeyGen _
  | hkdfDerive96 _ | chainKdfSeed _ | chainKdfNext _ => rfl
  | x25519 _ _ | kemEncaps _ _ | kemDecaps _ _ | rootCreateChain _ _
  | spqrInitSend _ _ | spqrInitRecv _ _ =>
      exact congrArg some (List.append_assoc _ _ _).symm
  | sigSign _ _ _ | sigVerify _ _ _ =>
      exact congrArg some (app_r3 _ _ _ _)
  | deriveMsgKeys _ salt? =>
      cases salt? <;> exact congrArg some (List.append_assoc _ _ _).symm
  | aeadEnc mk _ _ | aeadDec mk _ _ =>
      rcases mk with ⟨_, _, _⟩
      exact congrArg some (app_aead _ _ _ _ _ _)

private theorem encode_primAns (q : PrimQuery) (a : primSpec.Range q) :
    ∃ sa, Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primAnsBranches[primQueryTag q]? = some sa ∧
      encode sa (primAnsToFVal q a) = some (BitCodec.encode a) := by
  cases q with
  | x25519 _ _ | x25519Base _ | pow8 _ | sigPkGen _ | sigSign _ _ _
  | chainKdfSeed _ | chainKdfNext _ | aeadEnc _ _ _ =>
      exact ⟨.bytes, rfl, rfl⟩
  | isCanonical _ | sigVerify _ _ _ =>
      exact ⟨.bool, rfl, rfl⟩
  | kemKeyGen _ | rootCreateChain _ _ =>
      exact ⟨.pair .bytes .bytes, rfl, rfl⟩
  | kemEncaps _ _ =>
      exact ⟨.opt (.pair .bytes .bytes), rfl, by cases a <;> rfl⟩
  | kemDecaps _ _ | aeadDec _ _ _ =>
      exact ⟨.opt .bytes, rfl, by cases a <;> rfl⟩
  | hkdfDerive96 _ =>
      exact ⟨Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.drKeySchema, rfl,
        by rcases a with ⟨_, _, _⟩; exact congrArg some (List.append_assoc _ _ _).symm⟩
  | deriveMsgKeys _ _ =>
      exact ⟨Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.messageKeysSchema, rfl,
        by rcases a with ⟨_, _, _⟩; exact congrArg some (List.append_assoc _ _ _).symm⟩
  | spqrInitSend _ _ =>
      exact ⟨.opt (.pair .bytes (.pair (.opt .bytes) .bytes)), rfl, by
        cases a with
        | none => rfl
        | some t =>
            rcases t with ⟨_, s?, _⟩
            cases s? <;> rfl⟩
  | spqrInitRecv _ _ =>
      exact ⟨.opt (.pair .bytes (.opt .bytes)), rfl, by
        cases a with
        | none => rfl
        | some t => rcases t with ⟨_, s?⟩; cases s? <;> rfl⟩

private theorem encode_primResp (q : PrimQuery) (a : primSpec.Range q) :
    encode primRespSchema (primRespToFVal q a) =
      some (BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q')) := by
  have hQ := encode_primQuery q
  simp only [primQuerySchema, primQueryToFVal, encode,
    Computational.Proofs.WordRAMVM.FunVM.WireCodec.encodeBranch_eq, Option.map_eq_some_iff] at hQ
  rcases hQ with ⟨qb, hqb, hqEq⟩
  cases hSq : Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primQueryBranches[primQueryTag q]? with
  | none => rw [hSq] at hqb; cases hqb
  | some sq =>
      rw [hSq] at hqb
      obtain ⟨sa, hSa, hEncA⟩ := encode_primAns q a
      have hZip : (List.zipWith WireSchema.pair
          Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primQueryBranches
          Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.primAnsBranches)[primQueryTag q]? =
          some (.pair sq sa) := by
        rw [List.getElem?_zipWith, hSq, hSa]
      simp only [primRespSchema, primRespToFVal, encode,
        Computational.Proofs.WordRAMVM.FunVM.WireCodec.encodeBranch_eq, hZip, hqb, hEncA,
        Option.map_some]
      change some (BitCodec.encode (primQueryTag q) ++ (qb ++ BitCodec.encode a)) =
        some (BitCodec.encode q ++ BitCodec.encode a)
      rw [← List.append_assoc, hqEq]

private theorem shortAnsAt_of_eq {q : PrimQuery} {a : primSpec.Range q} {l : List Bool}
    (heq : BitCodec.encode (⟨q, a⟩ : Σ q', primSpec.Range q') = BitCodec.encode q ++ l)
    (h : l.length ≤ 2 ^ 17) : ShortAnsAt primSpec primAnsBudget q a := by
  unfold ShortAnsAt; dsimp only [primAnsBudget]
  rw [heq, List.length_append]
  have h17 : 2 ^ 17 ≤ (match q with
      | .spqrInitSend _ _ | .spqrInitRecv _ _ | .aeadEnc _ _ _ | .aeadDec _ _ _ =>
          2 * (BitCodec.encode q).length + 2 ^ 18
      | _ => 2 ^ 17) := by
    cases q <;> first | exact Nat.le_refl _ | exact Nat.le_trans (by decide : 2 ^ 17 ≤ 2 ^ 18) (Nat.le_add_left _ _)
  exact Nat.add_le_add_left (Nat.le_trans h h17) _

theorem primSpec_shortAnsAt_nonempty (q : PrimQuery) :
    ∃ a : primSpec.Range q, ShortAnsAt primSpec primAnsBudget q a := by
  have hEmpty : (BitCodec.encode ([] : Bytes)).length ≤ 2 ^ 17 := by
    rw [bitCodec_encode_bytes_length]; decide
  have hPair : (BitCodec.encode ([] : Bytes) ++ BitCodec.encode ([] : Bytes)).length ≤ 2 ^ 17 := by
    rw [List.length_append, bitCodec_encode_bytes_length]; decide
  have hMK : ((BitCodec.encode ([] : Bytes) ++ BitCodec.encode ([] : Bytes)) ++ BitCodec.encode ([] : Bytes)).length ≤ 2 ^ 17 := by
    rw [List.length_append, List.length_append, bitCodec_encode_bytes_length]; decide
  have h1 : ([false] : List Bool).length ≤ 2 ^ 17 := by decide
  cases q with
  | x25519 _ _ | x25519Base _ | pow8 _ | sigPkGen _ | sigSign _ _ _
  | chainKdfSeed _ | chainKdfNext _ | aeadEnc _ _ _ =>
      exact ⟨[], shortAnsAt_of_eq rfl hEmpty⟩
  | isCanonical _ | sigVerify _ _ _ =>
      exact ⟨false, shortAnsAt_of_eq rfl h1⟩
  | kemKeyGen _ | rootCreateChain _ _ =>
      exact ⟨([], []), shortAnsAt_of_eq rfl hPair⟩
  | kemEncaps _ _ | kemDecaps _ _ | spqrInitSend _ _ | spqrInitRecv _ _ | aeadDec _ _ _ =>
      exact ⟨none, shortAnsAt_of_eq rfl h1⟩
  | hkdfDerive96 _ | deriveMsgKeys _ _ =>
      exact ⟨⟨[], [], []⟩, shortAnsAt_of_eq rfl hMK⟩

@[expose] def shcrConstCost (n : Nat) : FCost :=
  { steps := shcrStepPerQ n, bulk := shcrBulkPerQ n, q := 1, heap := shcrHeapPerQ n }

@[expose] def shcrOracleHandler (n : Nat) : OracleHandler primSpec :=
  fun qS aS qV qCap aCap =>
    if wireSchemaEqb qS primQuerySchema && wireSchemaEqb aS primRespSchema then
      match fvalToPrimQuery qV with
      | some q =>
          if primQueryCap q ≤ qCap ∧ primAnsCap q ≤ aCap ∧
             qCap ≤ shcrQMax n ∧ aCap ≤ shcrAMax n then
            primQueryOp q >>= fun ans =>
              pure (some (primRespToFVal q ans, shcrConstCost n))
          else pure none
      | none => pure none
    else pure none

@[expose] def addQCost (n : Nat) (c : FCost) : FCost :=
  { steps := c.steps + c.q * shcrStepPerQ n
    bulk  := c.bulk  + c.q * shcrBulkPerQ n
    q     := c.q
    heap  := c.heap  + c.q * shcrHeapPerQ n }

theorem addQCost_zero (n : Nat) : addQCost n {} = {} :=
  Computational.Proofs.WordRAMVM.FunVM.StaticSafety.addQCost_zero _ _ _

theorem addQCost_add (n : Nat) (a b : FCost) :
    addQCost n (a + b) = addQCost n a + addQCost n b :=
  Computational.Proofs.WordRAMVM.FunVM.StaticSafety.addQCost_add _ _ _ a b

theorem addQCost_noQ (n : Nat) {c : FCost} (hq : c.q = 0) : addQCost n c = c :=
  Computational.Proofs.WordRAMVM.FunVM.StaticSafety.addQCost_noQ _ _ _ hq

theorem addQCost_unitQ (n : Nat) : addQCost n { q := 1 } = shcrConstCost n :=
  Computational.Proofs.WordRAMVM.FunVM.StaticSafety.addQCost_unitQ _ _ _

private theorem shcrOracleHandler_eq_mkConstCost (n : Nat) :
    shcrOracleHandler n =
      mkConstCostOracleHandler primSpec primQuerySchema primRespSchema
        fvalToPrimQuery primRespToFVal primQueryCap primAnsCap
        (shcrQMax n) (shcrAMax n) (shcrStepPerQ n) (shcrBulkPerQ n) (shcrHeapPerQ n) := by
  funext qS aS qV qCap aCap
  simp only [shcrOracleHandler, mkConstCostOracleHandler, cryptoWireSchemaEqb_eq_static,
    primQueryOp, shcrConstCost, Computational.Proofs.WordRAMVM.FunVM.StaticSafety.constCost]
  split_ifs
  · cases fvalToPrimQuery qV with
    | none => rfl
    | some q => dsimp only; split_ifs <;> rfl
  · rfl

private theorem decode_encode_primQuery (q : PrimQuery) :
    BitCodec.decode (α := PrimQuery) (BitCodec.encode q) = some (q, []) := by
  have hB : LawfulBitCodec Bytes := lawfulBitCodec_list lawfulBitCodec_uint8
  have hO : LawfulBitCodec (Option Bytes) := lawfulBitCodec_option hB
  have hN := lawfulBitCodec_nat
  have hBind : ∀ {α β : Type} (a : α) (f : α → Option β), (some a >>= f) = f a := fun _ _ => rfl
  have hMK : ∀ (mk : _root_.SignalPqxdh.MessageKeys) (r : List Bool),
      BitCodec.decode (α := _root_.SignalPqxdh.MessageKeys) (BitCodec.encode mk ++ r) = some (mk, r) := by
    intro ⟨ck, mk', iv⟩ r
    change (BitCodec.decode (α := Bytes) ((BitCodec.encode ck ++ BitCodec.encode mk') ++ BitCodec.encode iv ++ r) >>= _) = _
    rw [List.append_assoc, List.append_assoc, hB, hBind]
    change (BitCodec.decode (α := Bytes) _ >>= _) = _
    rw [hB, hBind]; change (BitCodec.decode (α := Bytes) _ >>= _) = _; rw [hB]; rfl
  cases q with
  | x25519Base a | isCanonical a | pow8 a | sigPkGen a | kemKeyGen a
  | hkdfDerive96 a | chainKdfSeed a | chainKdfNext a =>
      change (BitCodec.decode (α := Nat) (BitCodec.encode _ ++ BitCodec.encode a) >>= _) = _
      rw [hN, hBind]; change (BitCodec.decode (α := Bytes) _ >>= _) = _
      rw [show BitCodec.encode a = BitCodec.encode a ++ [] from (List.append_nil _).symm, hB]; rfl
  | x25519 a b | kemEncaps a b | kemDecaps a b | rootCreateChain a b
  | spqrInitSend a b | spqrInitRecv a b =>
      change (BitCodec.decode (α := Nat) (BitCodec.encode _ ++ BitCodec.encode a ++ BitCodec.encode b) >>= _) = _
      rw [List.append_assoc, hN, hBind]; change (BitCodec.decode (α := Bytes) _ >>= _) = _
      rw [hB, hBind]; change (BitCodec.decode (α := Bytes) _ >>= _) = _
      rw [show BitCodec.encode b = BitCodec.encode b ++ [] from (List.append_nil _).symm, hB]; rfl
  | sigSign a b c | sigVerify a b c =>
      change (BitCodec.decode (α := Nat) (BitCodec.encode _ ++ BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c) >>= _) = _
      rw [List.append_assoc, List.append_assoc, hN, hBind]
      change (BitCodec.decode (α := Bytes) _ >>= _) = _
      rw [hB, hBind]; change (BitCodec.decode (α := Bytes) _ >>= _) = _
      rw [hB, hBind]; change (BitCodec.decode (α := Bytes) _ >>= _) = _
      rw [show BitCodec.encode c = BitCodec.encode c ++ [] from (List.append_nil _).symm, hB]; rfl
  | deriveMsgKeys s salt? =>
      change (BitCodec.decode (α := Nat) (BitCodec.encode (16 : Nat) ++ BitCodec.encode s ++ BitCodec.encode salt?) >>= _) = _
      rw [List.append_assoc, hN, hBind]; change (BitCodec.decode (α := Bytes) _ >>= _) = _
      rw [hB, hBind]; change (BitCodec.decode (α := Option Bytes) _ >>= _) = _
      rw [show BitCodec.encode salt? = BitCodec.encode salt? ++ [] from (List.append_nil _).symm, hO]; rfl
  | aeadEnc mk a p | aeadDec mk a p =>
      change (BitCodec.decode (α := Nat) (BitCodec.encode _ ++ BitCodec.encode mk ++ BitCodec.encode a ++ BitCodec.encode p) >>= _) = _
      rw [List.append_assoc, List.append_assoc, hN, hBind]
      change (BitCodec.decode (α := _root_.SignalPqxdh.MessageKeys) _ >>= _) = _
      rw [hMK, hBind]; change (BitCodec.decode (α := Bytes) _ >>= _) = _
      rw [hB, hBind]; change (BitCodec.decode (α := Bytes) _ >>= _) = _
      rw [show BitCodec.encode p = BitCodec.encode p ++ [] from (List.append_nil _).symm, hB]; rfl

theorem oracleHandlerSoundOnAns_shcrOracleHandler {w n : Nat}
    (hw : 64 ≤ w) (hn : n ≤ ramWireMax) :
    OracleHandlerSoundOnAns primAnsBudget w (shcrMaxAnsWords n) 32 (shcrOracleHandler n) := by
  rw [shcrOracleHandler_eq_mkConstCost]
  have hAMaxLt : shcrAMax n < 2 ^ 25 := by
    have hB : shcrMaxB n ≤ 2 ^ 20 / 9 :=
      Nat.max_le.mpr ⟨by decide, Nat.div_le_div_right hn⟩
    have hQ : shcrQMax n ≤ 45 * (2 ^ 20 / 9 + 1) + 320 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 45 (Nat.add_le_add_right hB 1)) 320
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hQ (2 ^ 17)) (by decide)
  have h25w : 25 + 1 ≤ w := Nat.le_trans (by decide : 25 + 1 ≤ 64) hw
  have hFitA : Fits w (shcrAMax n + (w - 1)) := fits_add_sub_one_of_lt_pow h25w hAMaxLt
  have hFitQ : Fits w (shcrQMax n + (w - 1)) :=
    fits_add_sub_one_of_lt_pow h25w (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hAMaxLt)
  exact oracleHandlerSoundOnAns_mkConstCost_noNat hw (rfl) fvalToPrimQuery_eq encode_primQuery
    encode_primQuery_length_le decode_encode_primQuery primSpec_shortAnsAt_nonempty encode_primResp
    (fun _ _ hS => encode_primSigma_length_le hS) hFitQ hFitA (Nat.le_refl _)
    (ceilDiv_mul_ge _ 32 (by decide)) (Nat.le_refl _) (Nat.le_refl _)

@[expose] def primOracleHandlerZero : OracleHandler primSpec :=
  primOracleHandlerWith (fun _ _ _ _ => { q := 1 })

private theorem primOracleHandlerZero_eq_mkZero :
    primOracleHandlerZero =
      mkZeroOracleHandler primSpec primQuerySchema primRespSchema
        fvalToPrimQuery primRespToFVal primQueryCap primAnsCap := by
  funext qS aS qV qCap aCap
  simp only [primOracleHandlerZero, primOracleHandlerWith, mkZeroOracleHandler,
    cryptoWireSchemaEqb_eq_static, primQueryOp]
  split_ifs
  · cases fvalToPrimQuery qV with
    | none => rfl
    | some q => dsimp only; split_ifs <;> rfl
  · rfl

@[expose] def emitPrimShort (q : PrimQuery) :
    OracleComp (unifSpec + specAnsAt primSpec primAnsBudget) (primSpec.Range q) :=
  simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (primQueryOp q)

theorem emitShort_emitPrimShort : EmitShort emitPrimShort := by
  intro q a ha
  simpa [emitPrimShort, primQueryOp, restrictAnsAt] using ha

theorem handlesPrimOracle_zero_restrict :
    HandlesPrimOracle emitPrimShort
      (restrictOracleHandler primAnsBudget primOracleHandlerZero)
      (fun _ _ _ _ => { q := 1 }) := by
  intro q qCap aCap hQ hA
  simp only [restrictOracleHandler, primOracleHandlerZero, primOracleHandlerWith,
    wireSchemaEqb_refl, Bool.and_self, ↓reduceIte, fvalToPrimQuery_toFVal, hQ, hA, and_self,
    simulateQ_bind, simulateQ_pure, emitPrimShort]

theorem primCostBounded_zero :
    PrimCostBounded (fun _ _ _ _ => ({ q := 1 } : FCost)) 0 0 0 :=
  fun _ _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, Nat.zero_le _⟩

theorem coupledOnAns_of_restrict_joint {α β : Type}
    {m1 : OracleComp (unifSpec + primSpec) α} {m2 : OracleComp (unifSpec + primSpec) β}
    {R : α → β → Prop}
    (j : OracleComp (unifSpec + specAnsAt primSpec primAnsBudget) (α × β))
    (h1 : simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) m1 = Prod.fst <$> j)
    (h2 : simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) m2 = Prod.snd <$> j)
    (hR : ∀ p ∈ support j, R p.1 p.2) :
    CoupledOnAns primAnsBudget m1 m2 R :=
  Computational.Proofs.WordRAMVM.FunVM.StaticSafety.coupledOnAns_of_restrict_joint
    primSpec_shortAnsAt_nonempty j h1 h2 hR

@[expose] def stmtCallsLt (n : Nat) : FStmt → Bool
  | .seq s1 s2 => stmtCallsLt n s1 && stmtCallsLt n s2
  | .ifTrue _ sT sE => stmtCallsLt n sT && stmtCallsLt n sE
  | .whileTrue _ body => stmtCallsLt n body
  | .call _ fnId _ => decide (fnId < n)
  | _ => true

private theorem stmtCallsLt_eq_static (n : Nat) :
    ∀ s : FStmt, stmtCallsLt n s = Computational.Proofs.WordRAMVM.FunVM.StaticSafety.stmtCallsLt n s
  | .seq s1 s2 => congrArg₂ Bool.and (stmtCallsLt_eq_static n s1) (stmtCallsLt_eq_static n s2)
  | .ifTrue _ sT sE => congrArg₂ Bool.and (stmtCallsLt_eq_static n sT) (stmtCallsLt_eq_static n sE)
  | .whileTrue _ body => stmtCallsLt_eq_static n body
  | .call _ _ _ | .skip | .mov .. | .constUnit _ | .constBool .. | .constNat ..
  | .constBytesLit .. | .constZeroBytes .. | .natOp .. | .boolNot .. | .mkTuple ..
  | .getField .. | .setField .. | .mkTag .. | .getTag .. | .getPay .. | .mkNil _
  | .mkCons .. | .isNil .. | .head .. | .tail .. | .bytesLen .. | .bytesEq ..
  | .bytesLt .. | .bytesConcat .. | .bytesSlice .. | .bytesXor .. | .bytesAt ..
  | .bytesOfByte .. | .randBytes .. | .oracle .. => rfl

theorem stmtCallsLt_of_wf {arities : Array Nat} {w nLocals : Nat}
    {s : FStmt} (h : s.wf arities w nLocals) : stmtCallsLt arities.size s = true := by
  rw [stmtCallsLt_eq_static]
  exact Computational.Proofs.WordRAMVM.FunVM.StaticSafety.stmtCallsLt_of_wf h

theorem evalFStmt_append_prefix {ι : Type} {W : OracleSpec ι}
    (oracleSem : OracleHandler W) {p1 p2 : FProg}
    (hWF : ∀ (i : Nat) (hi : i < Array.size p1), stmtCallsLt (Array.size p1) (p1[i]'hi).body = true) :
    ∀ (fuel : Nat) (s : FStmt) (env : FEnv),
      stmtCallsLt (Array.size p1) s = true →
      evalFStmt oracleSem (p1 ++ p2) fuel s env = evalFStmt oracleSem p1 fuel s env :=
  fun fuel s env hs =>
    Computational.Proofs.WordRAMVM.FunVM.StaticSafety.evalFStmt_append_prefix oracleSem
      (fun i hi => (stmtCallsLt_eq_static _ _).symm.trans (hWF i hi))
      fuel s env ((stmtCallsLt_eq_static _ _).symm.trans hs)

/-! ## 2. Value-Typing Predicates & `FunVM.StaticSafety` Instantiation -/

mutual
@[expose] def FValNatOnly (B : Nat) : FVal → Prop
  | .unit | .bool _ | .bytes _ => True
  | .nat k => k ≤ B
  | .tuple vs => FValNatOnlyList B vs
  | .tagged t v => t ≤ B ∧ FValNatOnly B v
  | .list xs => FValNatOnlyList B xs

@[expose] def FValNatOnlyList (B : Nat) : List FVal → Prop
  | [] => True
  | v :: vs => FValNatOnly B v ∧ FValNatOnlyList B vs
end

mutual
@[expose] def FValSmall (B M : Nat) : FVal → Prop
  | .unit | .bool _ => True
  | .nat k => k ≤ B
  | .bytes bs => bs.length ≤ M
  | .tagged t v => t ≤ B ∧ FValSmall B M v
  | .list xs => FValSmallList B M xs
  | .tuple vs => FValSmallList B M vs

@[expose] def FValSmallList (B M : Nat) : List FVal → Prop
  | [] => True
  | v :: vs => FValSmall B M v ∧ FValSmallList B M vs
end

@[expose] def AvlValOk (B M H : Nat) (v : FVal) : Prop :=
  ∃ t : AvlTree, v = t.toFVal ∧ t.wf ∧ t.height ≤ H ∧ t.height ≤ B ∧
    t.AllKV (fun _ val => FValSmall B M val)

@[expose] def FValTree15 (B M H : Nat) : Nat → List FVal → Prop
  | _, [] => True
  | i, v :: vs =>
      (if i = 9 then AvlValOk B M H v else FValSmall B M v) ∧ FValTree15 B M H (i + 1) vs

@[expose] def FValVmState (B M H : Nat) (v : FVal) : Prop :=
  ∃ vs, v = .tuple vs ∧ vs.length = 15 ∧ FValTree15 B M H 0 vs

@[expose] def FValPairVmSmall (B M H : Nat) (v : FVal) : Prop :=
  ∃ vs s, v = .tuple [vs, s] ∧ FValVmState B M H vs ∧ FValSmall B M s

@[expose] def FValTaggedPairVm (B M H : Nat) (v : FVal) : Prop :=
  ∃ t p, t ≤ B ∧ v = .tagged t p ∧ FValPairVmSmall B M H p

@[expose] def FValResumeRet (B M H : Nat) (v : FVal) : Prop :=
  ∃ t p, t ≤ B ∧ v = .tagged t p ∧
    (t = 0 → FValPairVmSmall B M H p) ∧ (t ≠ 0 → FValSmall B M p)

@[expose] def FValRoPair (B M H : Nat) (v : FVal) : Prop :=
  ∃ k t, v = .tuple [k, t] ∧ FValSmall B M k ∧ AvlValOk B M H t

mutual
private theorem fvalSmall_iff_static {B M : Nat} :
    ∀ v : FVal, FValSmall B M v ↔ Computational.Proofs.WordRAMVM.FunVM.StaticSafety.FValSmall B M v
  | .unit | .bool _ | .nat _ | .bytes _ => Iff.rfl
  | .tagged _ v => and_congr_right fun _ => fvalSmall_iff_static v
  | .list xs | .tuple xs => fvalSmallList_iff_static xs

private theorem fvalSmallList_iff_static {B M : Nat} :
    ∀ vs : List FVal,
      FValSmallList B M vs ↔ Computational.Proofs.WordRAMVM.FunVM.StaticSafety.FValSmallList B M vs
  | [] => Iff.rfl
  | v :: vs => and_congr (fvalSmall_iff_static v) (fvalSmallList_iff_static vs)
end

private theorem avlValOk_iff_static {B M H : Nat} {v : FVal} :
    AvlValOk B M H v ↔ Computational.Proofs.WordRAMVM.FunVM.StaticSafety.AvlValOk B M H v := by
  constructor
  · rintro ⟨t, rfl, hwf, hH, hB, hAll⟩
    exact ⟨t, rfl, hwf, hH, hB, hAll.mono fun _ _ hv => (fvalSmall_iff_static _).mp hv⟩
  · rintro ⟨t, rfl, hwf, hH, hB, hAll⟩
    exact ⟨t, rfl, hwf, hH, hB, hAll.mono fun _ _ hv => (fvalSmall_iff_static _).mpr hv⟩

private theorem fvalTree15_iff_static {B M H : Nat} :
    ∀ (i : Nat) (vs : List FVal),
      FValTree15 B M H i vs ↔ FValStateFields (fun j => Nat.beq j 9) B M H i vs
  | _, [] => Iff.rfl
  | i, v :: vs => by
      dsimp only [FValTree15, FValStateFields]
      refine and_congr ?_ (fvalTree15_iff_static (i + 1) vs)
      by_cases hi : i = 9
      · subst hi; simp only [↓reduceIte, Nat.beq_refl]
        exact avlValOk_iff_static
      · have hne : Nat.beq i 9 = false := by
          cases h : Nat.beq i 9 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) hi
        simp only [hi, hne, Bool.false_eq_true, ↓reduceIte]
        exact fvalSmall_iff_static v

private theorem fvalVmState_iff_static {B M H : Nat} {v : FVal} :
    FValVmState B M H v ↔
      Computational.Proofs.WordRAMVM.FunVM.StaticSafety.FValVmState 15 (fun j => Nat.beq j 9) B M H v := by
  constructor <;> (
    rintro ⟨vs, rfl, hLen, hT⟩
    exact ⟨vs, rfl, hLen, by first | exact (fvalTree15_iff_static 0 vs).mp hT | exact (fvalTree15_iff_static 0 vs).mpr hT⟩)

private theorem fvalPairVmSmall_iff_static {B M H : Nat} {v : FVal} :
    FValPairVmSmall B M H v ↔
      Computational.Proofs.WordRAMVM.FunVM.StaticSafety.FValPairVmSmall 15 (fun j => Nat.beq j 9) B M H v := by
  constructor
  · rintro ⟨vs, s, rfl, hVm, hS⟩
    exact ⟨vs, s, rfl, fvalVmState_iff_static.mp hVm, (fvalSmall_iff_static s).mp hS⟩
  · rintro ⟨vs, s, rfl, hVm, hS⟩
    exact ⟨vs, s, rfl, fvalVmState_iff_static.mpr hVm, (fvalSmall_iff_static s).mpr hS⟩

private theorem fvalTaggedPairVm_of_static {B M H : Nat} {v : FVal}
    (h : Computational.Proofs.WordRAMVM.FunVM.StaticSafety.FValTaggedPairVm 15 (fun j => Nat.beq j 9) B M H v) :
    FValTaggedPairVm B M H v := by
  rcases h with ⟨t, p, ht, rfl, hp⟩
  exact ⟨t, p, ht, rfl, fvalPairVmSmall_iff_static.mpr hp⟩

private theorem fvalResumeRet_of_static {B M H : Nat} {v : FVal}
    (h : Computational.Proofs.WordRAMVM.FunVM.StaticSafety.FValResumeRet 15 (fun j => Nat.beq j 9) B M H v) :
    FValResumeRet B M H v := by
  rcases h with ⟨t, p, ht, rfl, h0, hnz⟩
  exact ⟨t, p, ht, rfl, fun hz => fvalPairVmSmall_iff_static.mpr (h0 hz),
    fun hne => (fvalSmall_iff_static p).mpr (hnz hne)⟩

noncomputable section StaticCheckerInst

private def shcrFnArgKind (fnId i : Nat) : VKind :=
  if Nat.beq fnId idEvalRo then
    if Nat.beq i 0 then .avl else if Nat.beq i 1 then .big else .small
  else if Nat.ble 5 fnId && Nat.ble fnId 14 then .plus1
  else if Nat.ble 54 fnId && Nat.ble fnId 72 && !Nat.beq fnId 67 then
    if Nat.beq i 0 then .vmState else .small
  else if Nat.ble 75 fnId && Nat.ble fnId 79 then
    if Nat.beq i 0 then .pairVmSmall else .small
  else .small

private def shcrFnArgReg (fnId i : Nat) : AReg :=
  { kind := shcrFnArgKind fnId i
    isBytes := Nat.beq fnId idEvalRo && Nat.beq i 1
    bytesTagIsBytes := (Nat.beq fnId 66 || Nat.beq fnId 68 || Nat.beq fnId 71 ||
      Nat.beq fnId 75 || Nat.beq fnId 78) && Nat.beq i 1 }

private def shcrFnRetReg (fnId : Nat) : AReg :=
  if Nat.beq fnId 24 || Nat.beq fnId 25 then AReg.ofKind .plus1
  else if Nat.beq fnId 27 then AReg.bigBytes
  else if Nat.beq fnId idEvalRo then AReg.ofKind .roPair
  else if Nat.beq fnId 67 then AReg.ofKind .vmState
  else if Nat.beq fnId 59 || Nat.beq fnId 66 || Nat.beq fnId 68 then AReg.ofKind .taggedPairVm
  else if Nat.beq fnId 70 then AReg.ofKind .resumeRet
  else if (Nat.ble 54 fnId && Nat.ble fnId 71) || Nat.beq fnId 74 then AReg.ofKind .pairVmSmall
  else if Nat.ble 75 fnId && Nat.ble fnId 78 then AReg.defBig
  else AReg.defSmall

private def shcrStaticCfg : StaticCfg :=
  { stateArity := 15
    isAvlField := fun i => Nat.beq i 9
    hasAvl := true
    avlBaseId := avlBaseId
    bytesTag := 9
    maxTag := 16
    maxSmallAdd := 2
    constNatMax := 4294967296
    constBytesMax := 32
    randBytesMax := 64
    constLinCapMax := 131072
    maxLinA := 45
    maxLinB := 131392
    oracleMaxAQ := 45
    oracleMaxBQ := 320
    oracleMaxAA := 45
    oracleMaxBA := 131392
    oracleRetReg := fun qs rs rq =>
      if Computational.Proofs.WordRAMVM.FunVM.StaticSafety.wireSchemaEqb qs primQuerySchema &&
         Computational.Proofs.WordRAMVM.FunVM.StaticSafety.wireSchemaEqb rs primRespSchema &&
         optNatLe rq.tagMax (some 9) then
        some (AReg.ofKind .oracleResp1)
      else none
    isGenericFnId := fun fnId =>
      (Nat.ble 5 fnId && Nat.ble fnId 14) || Nat.beq fnId 24 || Nat.beq fnId 25 ||
      (Nat.ble 27 fnId && Nat.ble fnId 79)
    isLeafFnId := fun _ => false
    fnArgReg := shcrFnArgReg
    fnRetReg := shcrFnRetReg
    fnRoBudget := fun fnId =>
      if Nat.beq fnId idEvalRo || Nat.beq fnId 54 || Nat.beq fnId 59 || Nat.beq fnId 60 ||
         Nat.beq fnId 61 || Nat.beq fnId 66 || Nat.beq fnId 68 || Nat.beq fnId 70 ||
         Nat.beq fnId 71 || Nat.beq fnId 75 || Nat.beq fnId 77 || Nat.beq fnId 78 then 1 else 0
    fnStaticDepth := fun fnId =>
      if Nat.ble fnId 28 || Nat.beq fnId 30 || (Nat.ble 33 fnId && Nat.ble fnId 40) ||
         Nat.beq fnId 67 || Nat.beq fnId 69 || Nat.beq fnId 73 then 0
      else if Nat.beq fnId 29 || Nat.beq fnId 31 || Nat.beq fnId 32 || Nat.beq fnId 44 ||
              (Nat.ble 48 fnId && Nat.ble fnId 51) || Nat.beq fnId 53 || Nat.beq fnId 74 || Nat.beq fnId 76 then 1
      else if (Nat.ble 41 fnId && Nat.ble fnId 43) || Nat.beq fnId 46 || (Nat.ble 55 fnId && Nat.ble fnId 58) ||
              (Nat.ble 62 fnId && Nat.ble fnId 65) || Nat.beq fnId 72 then 2
      else if Nat.beq fnId 45 || Nat.beq fnId 47 || Nat.beq fnId 79 then 3
      else if Nat.beq fnId idEvalRo then 4
      else if Nat.beq fnId 54 || Nat.beq fnId 60 then 5
      else if Nat.beq fnId 59 || Nat.beq fnId 61 || Nat.beq fnId 70 then 6
      else if Nat.beq fnId 66 || Nat.beq fnId 77 then 7
      else if Nat.beq fnId 68 || Nat.beq fnId 71 then 8
      else 9 }

private def shcrTailList0 (hasTb : Bool) : List FFunc :=
  [ ShcrProg.revListFn, ShcrProg.sidEqFn, ShcrProg.findPrinByIdFn, ShcrProg.findSpkByKeyFn,
    ShcrProg.findOpkByKeyFn, ShcrProg.hasTripleFn, ShcrProg.hasSeenKyberFn, ShcrProg.hasBytesFn,
    ShcrProg.findHonestPrinFn, ShcrProg.isGameSpkFn, ShcrProg.isGameOpkFn, ShcrProg.isAdvRegFn,
    ShcrProg.koskBundleOkFn, ShcrProg.sessionPartnerFn, ShcrProg.findPartnerFn, ShcrProg.findSessBySidFn,
    ShcrProg.mapCorruptPrinFn, ShcrProg.mapConsumeOpkFn, ShcrProg.mapMarkSessFn, ShcrProg.evalRoFn,
    extractCollidingFn 131073, ShcrProg.finishInitiateFn, ShcrProg.handleInitPrinFn, ShcrProg.handleCorruptIKFn,
    handleGenSPKFn hasTb 131073, ShcrProg.handleGenOPKFn, handleInitiateFn 131073, ShcrProg.acceptFinishFn,
    ShcrProg.handleAcceptFn, ShcrProg.handleTestSessFn, ShcrProg.handleRevealSessFn,
    ShcrProg.handleRegisterKeyFn, ShcrProg.handleRevealSpkSkFn, ShcrProg.dispatchFn,
    ShcrProg.initFn, ShcrProg.handle1Fn, ShcrProg.onHalt1Fn, ShcrProg.resumeFn,
    ShcrProg.handle2Fn, ShcrProg.finishFn ]

private def shcrWitnessList0 (hasTb : Bool) : List FFunc :=
  (avlFns avlBaseId).toList ++ (cryptoFns cryptoBaseId).toList ++ shcrTailList0 hasTb ++
  [ guardRespFn, wInitFn, wHandle1Fn 131073 131073, wOnHalt1Fn, wResumeFn, wHandle2Fn 131073 131073, wFinishFn ]

end StaticCheckerInst

section CheckerTest
set_option maxRecDepth 16384

private theorem shcrWitnessList0_false_ok :
    checkListAux shcrStaticCfg 0 (shcrWitnessList0 false) = true := (rfl)

private theorem handleGenSPKFn_true_ok :
    checkGenericFn shcrStaticCfg 57 (handleGenSPKFn true 131073) = true := (rfl)

private theorem shcrWitnessList0_generic_ok (hasTb : Bool) (i : Nat) (f : FFunc)
    (hMem : (shcrWitnessList0 hasTb)[i]? = some f) (hGen : shcrStaticCfg.isGenericFnId i = true) :
    checkGenericFn shcrStaticCfg i f = true := by
  have hFalse : ∀ j g, (shcrWitnessList0 false)[j]? = some g → shcrStaticCfg.isGenericFnId j = true →
      checkGenericFn shcrStaticCfg j g = true := fun j g hM hG => by
    have h := checkListAux_sound shcrStaticCfg 0 (shcrWitnessList0 false) j g
      shcrWitnessList0_false_ok hM (by rw [Nat.zero_add]; exact hG)
    rw [Nat.zero_add] at h; exact h
  cases hasTb with
  | false => exact hFalse i f hMem hGen
  | true =>
      by_cases hi : i = 57
      · subst hi
        have h57 : (shcrWitnessList0 true)[57]? = some (handleGenSPKFn true 131073) := rfl
        rw [h57] at hMem; cases hMem; exact handleGenSPKFn_true_ok
      · have hEq : (shcrWitnessList0 true)[i]? = (shcrWitnessList0 false)[i]? := by
          have hSplit : ∀ b, shcrWitnessList0 b =
              (shcrWitnessList0 b).take 57 ++ [handleGenSPKFn b 131073] ++ (shcrWitnessList0 b).drop 58 := by
            intro b; cases b <;> rfl
          have hT : (shcrWitnessList0 true).take 57 = (shcrWitnessList0 false).take 57 := rfl
          have hD : (shcrWitnessList0 true).drop 58 = (shcrWitnessList0 false).drop 58 := rfl
          have hLt : ((shcrWitnessList0 false).take 57).length = 57 := rfl
          rw [hSplit true, hSplit false, hT, hD]
          by_cases h1 : i < 57
          · simp [List.getElem?_append_left, hLt, h1]
          · have h2 : 58 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm hi))
            have hLen1 : (List.take 57 (shcrWitnessList0 false)).length ≤ i := by rw [hLt]; exact Nat.le_of_not_lt h1
            simp only [List.append_assoc, List.getElem?_append_right hLen1, hLt]
            have hk : i - 57 = (i - 58) + 1 := by
              have h1' : 1 ≤ i - 57 := Nat.le_sub_of_add_le h2
              rw [show (58 : Nat) = 57 + 1 from rfl, ← Nat.sub_sub, Nat.sub_add_cancel h1']
            rw [hk]; rfl
        rw [hEq] at hMem; exact hFalse i f hMem hGen

end CheckerTest

private abbrev shcrB0 (b : QueryBudget) (n : Nat) : Nat :=
  max (2 ^ 32) (max (b.q_total + 1) (shcrAMax n))

private theorem shcrAMax_eq (n : Nat) : shcrAMax n = 45 * (shcrMaxB n + 1) + 131392 := by
  dsimp only [shcrAMax, shcrQMax]
  rw [Nat.add_assoc, show (320 : Nat) + 2 ^ 17 = 131392 by decide]

private theorem shcrWitnessProg_hasAvlFns (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    HasAvlFns (shcrWitnessProg tb? sIdx S b) avlBaseId := by
  intro i hi
  have hLt : avlBaseId + i < 73 := by
    change 0 + i < 73; rw [Nat.zero_add]; exact Nat.lt_trans hi (by decide)
  rw [shcrWitnessProg_get_lt tb? sIdx S b hLt]; exact shcrFProg_hasAvlFns tb? sIdx S b i hi

private theorem primAns_fvalSmall_static {B M : Nat} (hB : 1 ≤ B) (hM : 16384 ≤ M)
    {q : PrimQuery} {a : primSpec.Range q} (hTag : primQueryTag q ≤ 9)
    (hS : ShortAnsAt primSpec primAnsBudget q a) :
    Computational.Proofs.WordRAMVM.FunVM.StaticSafety.FValSmall B M (primAnsToFVal q a) := by
  cases q with
  | x25519 _ _ => exact Nat.le_trans (shortAns_x25519_len hS) hM
  | x25519Base _ => exact Nat.le_trans (shortAns_x25519Base_len hS) hM
  | isCanonical _ | sigVerify _ _ _ => trivial
  | pow8 _ => exact Nat.le_trans (shortAns_pow8_len hS) hM
  | sigPkGen sk =>
      have hL : (BitCodec.encode (⟨PrimQuery.sigPkGen sk, a⟩ : Σ q', primSpec.Range q')).length =
          (BitCodec.encode (PrimQuery.sigPkGen sk)).length + (BitCodec.encode a).length := by
        change (BitCodec.encode (PrimQuery.sigPkGen sk) ++ BitCodec.encode a).length = _; exact List.length_append
      have hLe : (BitCodec.encode a).length ≤ 2 ^ 17 := by
        unfold ShortAnsAt at hS; dsimp only [primAnsBudget] at hS; rw [hL] at hS
        exact Nat.le_of_add_le_add_left hS
      rw [bitCodec_encode_bytes_length] at hLe
      have haLen : a.length ≤ 16384 :=
        Nat.le_of_mul_le_mul_left
          (Nat.le_trans (Nat.mul_le_mul_right a.length (by decide : 8 ≤ 9))
            (Nat.le_trans (Nat.le_add_right _ 1) hLe))
          (by decide : 0 < 8)
      exact Nat.le_trans haLen hM
  | sigSign _ _ _ => exact Nat.le_trans (shortAns_sigSign_len hS) hM
  | kemKeyGen _ =>
      obtain ⟨h1, h2⟩ := shortAns_kemKeyGen_len hS
      exact ⟨Nat.le_trans h1 hM, Nat.le_trans h2 hM, trivial⟩
  | kemEncaps _ _ =>
      cases a with
      | none => exact ⟨Nat.zero_le _, trivial⟩
      | some p =>
          obtain ⟨h1, h2⟩ := shortAns_kemEncaps_len hS
          exact ⟨hB, Nat.le_trans h1 hM, Nat.le_trans h2 hM, trivial⟩
  | kemDecaps _ _ =>
      cases a with
      | none => exact ⟨Nat.zero_le _, trivial⟩
      | some ss => exact ⟨hB, Nat.le_trans (shortAns_kemDecaps_len hS) hM⟩
  | _ => simp [primQueryTag] at hTag

private theorem primQueryPay_natOnly_static {B : Nat} (hB : 1 ≤ B) (q : PrimQuery) :
    Computational.Proofs.WordRAMVM.FunVM.StaticSafety.FValNatOnly B (primQueryPayToFVal q) := by
  cases q with
  | x25519Base _ | isCanonical _ | pow8 _ | sigPkGen _ | kemKeyGen _
  | hkdfDerive96 _ | chainKdfSeed _ | chainKdfNext _ => trivial
  | x25519 _ _ | kemEncaps _ _ | kemDecaps _ _ | rootCreateChain _ _
  | spqrInitSend _ _ | spqrInitRecv _ _ => exact ⟨trivial, trivial, trivial⟩
  | sigSign _ _ _ | sigVerify _ _ _ => exact ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  | deriveMsgKeys _ s? =>
      cases s? with
      | none => exact ⟨trivial, ⟨Nat.zero_le _, trivial⟩, trivial⟩
      | some _ => exact ⟨trivial, ⟨hB, trivial⟩, trivial⟩
  | aeadEnc mk _ _ | aeadDec mk _ _ =>
      rcases mk with ⟨_, _, _⟩
      exact ⟨⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩

private theorem shcrOracleTransferOk (n : Nat) :
    OracleTransferOk shcrStaticCfg (shcrMaxB n)
      (shcrStepPerQ n) (shcrBulkPerQ n) (shcrHeapPerQ n)
      (restrictOracleHandler primAnsBudget primOracleHandlerZero)
      (restrictOracleHandler primAnsBudget (shcrOracleHandler n)) := by
  intro qs rs rq retReg qV qCap aCap B H hRet hB hRq hq ha
  dsimp only [shcrStaticCfg] at hRet
  by_cases hCond : (Computational.Proofs.WordRAMVM.FunVM.StaticSafety.wireSchemaEqb qs primQuerySchema &&
      Computational.Proofs.WordRAMVM.FunVM.StaticSafety.wireSchemaEqb rs primRespSchema &&
      optNatLe rq.tagMax (some 9)) = true
  · simp only [hCond, ↓reduceIte, Option.some.injEq] at hRet
    subst hRet
    simp only [Bool.and_eq_true] at hCond
    rcases hCond with ⟨⟨hQs, hRs⟩, hTagMax⟩
    cases Computational.Proofs.WordRAMVM.FunVM.StaticSafety.wireSchemaEqb_eq _ _ hQs
    cases Computational.Proofs.WordRAMVM.FunVM.StaticSafety.wireSchemaEqb_eq _ _ hRs
    have hq' : qCap ≤ shcrQMax n := hq
    have ha' : aCap ≤ shcrAMax n := by rw [shcrAMax_eq]; exact ha
    refine ⟨?_, ?_⟩
    · rw [shcrOracleHandler_eq_mkConstCost, primOracleHandlerZero_eq_mkZero]
      exact restrict_mkConstCost_eq_mapAddQ_mkZero primSpec primAnsBudget
        primQuerySchema primRespSchema
        fvalToPrimQuery primRespToFVal primQueryCap primAnsCap
        (shcrQMax n) (shcrAMax n) (shcrStepPerQ n) (shcrBulkPerQ n) (shcrHeapPerQ n)
        primQuerySchema primRespSchema qV hq' ha'
    · intro ansVal c hMem
      simp only [restrictOracleHandler, primOracleHandlerZero, primOracleHandlerWith,
        wireSchemaEqb_refl, Bool.and_self, ↓reduceIte] at hMem
      cases hfv : fvalToPrimQuery qV with
      | none => simp [hfv] at hMem
      | some q =>
          simp only [hfv] at hMem
          split_ifs at hMem with hCap
          · simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
              mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hMem
            rcases hMem with ⟨a, haMem, rfl, _⟩
            have hShort : ShortAnsAt primSpec primAnsBudget q a :=
              emitShort_emitPrimShort q a haMem
            cases hTm : rq.tagMax with
            | none => simp [hTm, optNatLe] at hTagMax
            | some k =>
                simp only [hTm, optNatLe, Nat.ble_eq] at hTagMax
                obtain ⟨t, p, hqEq, htLe⟩ := hRq.tagMaxOk k hTm
                have hqEq' := fvalToPrimQuery_eq hfv
                rw [hqEq] at hqEq'
                simp only [primQueryToFVal, FVal.tagged.injEq] at hqEq'
                have hTag9 : primQueryTag q ≤ 9 := hqEq'.1 ▸ Nat.le_trans htLe hTagMax
                have hB9 : 9 ≤ B := Nat.le_trans (by decide : 9 ≤ 2 ^ 32)
                  (Nat.le_trans (Nat.le_trans (by decide : 2 ^ 32 ≤ max 255 (max 4294967296 16))
                    (Nat.le_max_left _ _)) hB)
                have hB1 : 1 ≤ B := Nat.le_trans (by decide : 1 ≤ 9) hB9
                have hM16 : 16384 ≤ shcrMaxB n := Nat.le_max_left _ _
                refine valRegOk_ofKind ?_
                exact ⟨primQueryTag q, .tuple [primQueryPayToFVal q, primAnsToFVal q a],
                  Nat.le_trans hTag9 hB9, rfl, primQueryPayToFVal q, primAnsToFVal q a, rfl,
                  primQueryPay_natOnly_static hB1 q,
                  primAns_fvalSmall_static hB1 hM16 hTag9 hShort⟩
          · simp at hMem
  · simp only [hCond] at hRet; cases hRet

private theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {k : Nat} (hk : k < l2.length),
      ∃ a, l1[k]? = some a ∧ R a l2[k]
  | [], [], .nil, _, hk => absurd hk (Nat.not_lt_zero _)
  | a :: _, _ :: _, .cons h _, 0, _ => ⟨a, rfl, h⟩
  | _ :: _, _ :: _, .cons _ htl, _ + 1, hk => forall₂_getElem htl (Nat.lt_of_succ_lt_succ hk)

private theorem shcrWitnessProg_refines (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    {B0 : Nat} (hB0 : b.q_total + 1 ≤ B0) {i : Nat} {fn : FFunc}
    (hGet : (shcrWitnessProg tb? sIdx S b)[i]? = some fn) :
    ∃ fn0, (shcrWitnessList0 (effHasTb tb? b))[i]? = some fn0 ∧
      FFuncRefines shcrStaticCfg B0 fn0 fn := by
  have hQ : b.q_total ≤ B0 := Nat.le_trans (Nat.le_succ _) hB0
  have hTb : effTbVal tb? b ≤ B0 := Nat.le_trans (effTbVal_le tb? b) hQ
  have hSi : effSIdx sIdx b ≤ B0 := Nat.le_trans (effSIdx_le sIdx b) hB0
  have hOn : min b.q_on b.q_total ≤ B0 := Nat.le_trans (Nat.min_le_right _ _) hQ
  have hRo : min b.q_ro b.q_total ≤ B0 := Nat.le_trans (Nat.min_le_right _ _) hQ
  have hPh : shcrStaticCfg.isPlaceholderConst 131073 = true := rfl
  have hSz : i < 80 := by
    by_contra hGe
    rw [Array.getElem?_eq_none (by rw [shcrWitnessProg_size]; exact Nat.le_of_not_lt hGe)] at hGet; cases hGet
  have h5l : (avlFns avlBaseId).toList.length = 5 := rfl
  have hPre33 : ((avlFns avlBaseId).toList ++ (cryptoFns cryptoBaseId).toList).length = 33 := by
    have hC : Array.size (cryptoFns cryptoBaseId) = 28 := cryptoFns_size cryptoBaseId
    rw [List.length_append, h5l, Array.length_toList, hC]
  have hTailLen : (shcrTailList0 (effHasTb tb? b)).length = 40 := rfl
  have h73l : ∀ hasTb, ((avlFns avlBaseId).toList ++ (cryptoFns cryptoBaseId).toList ++ shcrTailList0 hasTb).length = 73 := fun hasTb => by
    rw [List.length_append, hPre33]; rfl
  by_cases h5 : i < 5
  · rw [shcrWitnessProg_get_lt tb? sIdx S b (Nat.lt_trans h5 (by decide : 5 < 73))] at hGet
    have hA := shcrFProg_hasAvlFns tb? sIdx S b i h5
    simp only [avlBaseId, Nat.zero_add] at hA; rw [hA] at hGet; cases hGet
    refine ⟨(avlFns avlBaseId)[i], ?_, ffuncRefines_refl _⟩
    unfold shcrWitnessList0
    rw [List.getElem?_append_left (by rw [h73l]; exact Nat.lt_trans h5 (by decide : 5 < 73)),
      List.getElem?_append_left (by rw [hPre33]; exact Nat.lt_trans h5 (by decide : 5 < 33)),
      List.getElem?_append_left (by rw [h5l]; exact h5)]
    rw [List.getElem?_eq_getElem (by rw [h5l]; exact h5)]; rfl
  · by_cases h33 : i < 33
    · rw [shcrWitnessProg_get_lt tb? sIdx S b (Nat.lt_trans h33 (by decide : 33 < 73))] at hGet
      have hi5 : 5 ≤ i := Nat.le_of_not_lt h5
      have hi28 : i - 5 < Array.size (cryptoFns cryptoBaseId) := by
        rw [cryptoFns_size]; exact Nat.sub_lt_left_of_lt_add hi5 h33
      have hC := shcrFProg_cryptoInstalled tb? sIdx S b (i - 5) hi28
      simp only [cryptoBaseId, Nat.add_sub_of_le hi5] at hC; rw [hC] at hGet; cases hGet
      refine ⟨(cryptoFns cryptoBaseId)[i - 5], ?_, ffuncRefines_refl _⟩
      unfold shcrWitnessList0
      rw [List.getElem?_append_left (by rw [h73l]; exact Nat.lt_trans h33 (by decide : 33 < 73)),
        List.getElem?_append_left (by rw [hPre33]; exact h33),
        List.getElem?_append_right (by rw [h5l]; exact hi5), h5l,
        List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hi28)]
      rfl
    · by_cases h73 : i < 73
      · rw [shcrWitnessProg_get_lt tb? sIdx S b h73] at hGet
        have hi33 : 33 ≤ i := Nat.le_of_not_lt h33
        set k := i - 33
        have hk : k < 40 := Nat.sub_lt_left_of_lt_add hi33 h73
        have hik : 33 + k = i := Nat.add_sub_of_le hi33
        have hT := shcrFProg_getElem_tail tb? sIdx S b hk
        rw [hik] at hT; rw [hT] at hGet; cases hGet
        have hRef20 : FFuncRefines shcrStaticCfg B0 (extractCollidingFn 131073) (extractCollidingFn b.q_total) := by
          refine ⟨rfl, rfl, ?_⟩
          dsimp only [extractCollidingFn, seqList]
          repeat first | exact .refl _ | exact .constNat _ _ _ hQ hPh | apply StmtRefines.seq
        have hRef24 : FFuncRefines shcrStaticCfg B0 (handleGenSPKFn (effHasTb tb? b) 131073)
            (handleGenSPKFn (effHasTb tb? b) (effTbVal tb? b)) := by
          cases effHasTb tb? b <;> (
            refine ⟨rfl, rfl, ?_⟩
            dsimp only [handleGenSPKFn, seqList]
            repeat first | exact .refl _ | exact .constNat _ _ _ hTb hPh | apply StmtRefines.seq | apply StmtRefines.ifTrue)
        have hRef26 : FFuncRefines shcrStaticCfg B0 (handleInitiateFn 131073) (handleInitiateFn (effSIdx sIdx b)) := by
          refine ⟨rfl, rfl, ?_⟩
          dsimp only [handleInitiateFn, seqList]
          repeat first | exact .refl _ | exact .constNat _ _ _ hSi hPh | apply StmtRefines.seq | apply StmtRefines.ifTrue
        have hAll : List.Forall₂ (FFuncRefines shcrStaticCfg B0)
            (shcrTailList0 (effHasTb tb? b)) (shcrTailFns tb? sIdx b).toList := by
          dsimp only [shcrTailList0, shcrTailFns]
          exact .cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons hRef20
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons hRef24 (.cons (ffuncRefines_refl _) (.cons hRef26
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _) (.cons (ffuncRefines_refl _)
            (.cons (ffuncRefines_refl _) .nil)))))))))))))))))))))))))))))))))))))))
        obtain ⟨fn0, hMem0, hRef0⟩ := forall₂_getElem hAll (by simpa [shcrTailFns] using hk)
        refine ⟨fn0, ?_, hRef0⟩
        unfold shcrWitnessList0
        rw [List.append_assoc, List.getElem?_append_right (by rw [hPre33]; exact hi33), hPre33,
          List.getElem?_append_left (by rw [hTailLen]; exact hk)]
        exact hMem0
      · have hW : ∀ hasTb (j : Nat) (hj : j < 7), (shcrWitnessList0 hasTb)[73 + j]? =
            some ([guardRespFn, wInitFn, wHandle1Fn 131073 131073, wOnHalt1Fn, wResumeFn, wHandle2Fn 131073 131073, wFinishFn][j]'hj) := by
          intro hasTb j hj
          unfold shcrWitnessList0
          rw [List.getElem?_append_right (by rw [h73l]; exact Nat.le_add_right 73 j), h73l,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simpa using hj)]
        have hi73 : 73 ≤ i := Nat.le_of_not_lt h73
        have hj : i - 73 < 7 := Nat.sub_lt_left_of_lt_add hi73 hSz
        have hiEq : i = 73 + (i - 73) := (Nat.add_sub_of_le hi73).symm
        generalize hk73 : i - 73 = j at hj hiEq
        subst hiEq
        cases j with
        | zero => change (shcrWitnessProg tb? sIdx S b)[idGuardResp]? = some fn at hGet; rw [shcrWitnessProg_get_73] at hGet; cases hGet; exact ⟨_, hW _ 0 (by decide), ffuncRefines_refl _⟩
        | succ j => cases j with
          | zero => change (shcrWitnessProg tb? sIdx S b)[idWInit]? = some fn at hGet; rw [shcrWitnessProg_get_74] at hGet; cases hGet; exact ⟨_, hW _ 1 (by decide), ffuncRefines_refl _⟩
          | succ j => cases j with
            | zero =>
                change (shcrWitnessProg tb? sIdx S b)[idWHandle1]? = some fn at hGet; rw [shcrWitnessProg_get_75] at hGet; cases hGet
                refine ⟨_, hW _ 2 (by decide), rfl, rfl, ?_⟩
                dsimp only [wHandle1Fn, seqList]
                repeat first | exact .refl _ | exact .constNat _ _ _ hOn hPh | exact .constNat _ _ _ hRo hPh | apply StmtRefines.seq | apply StmtRefines.ifTrue
            | succ j => cases j with
              | zero => change (shcrWitnessProg tb? sIdx S b)[idWOnHalt1]? = some fn at hGet; rw [shcrWitnessProg_get_76] at hGet; cases hGet; exact ⟨_, hW _ 3 (by decide), ffuncRefines_refl _⟩
              | succ j => cases j with
                | zero => change (shcrWitnessProg tb? sIdx S b)[idWResume]? = some fn at hGet; rw [shcrWitnessProg_get_77] at hGet; cases hGet; exact ⟨_, hW _ 4 (by decide), ffuncRefines_refl _⟩
                | succ j => cases j with
                  | zero =>
                      change (shcrWitnessProg tb? sIdx S b)[idWHandle2]? = some fn at hGet; rw [shcrWitnessProg_get_78] at hGet; cases hGet
                      refine ⟨_, hW _ 5 (by decide), rfl, rfl, ?_⟩
                      dsimp only [wHandle2Fn, seqList]
                      repeat first | exact .refl _ | exact .constNat _ _ _ hOn hPh | exact .constNat _ _ _ hRo hPh | apply StmtRefines.seq | apply StmtRefines.ifTrue
                  | succ j => cases j with
                    | zero => change (shcrWitnessProg tb? sIdx S b)[idWFinish]? = some fn at hGet; rw [shcrWitnessProg_get_79] at hGet; cases hGet; exact ⟨_, hW _ 6 (by decide), ffuncRefines_refl _⟩
                    | succ _ => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))))) (Nat.not_lt_zero _)

private theorem shcrWitnessProg_progStaticOk {w n : Nat}
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hWF : FProg.wf w (shcrWitnessProg tb? sIdx S b)) :
    ProgStaticOk shcrStaticCfg w (shcrB0 b n) (shcrMaxB n)
      (shcrStepPerQ n) (shcrBulkPerQ n) (shcrHeapPerQ n)
      (restrictOracleHandler primAnsBudget primOracleHandlerZero)
      (restrictOracleHandler primAnsBudget (shcrOracleHandler n))
      (shcrWitnessProg tb? sIdx S b) := by
  have hB0q : b.q_total + 1 ≤ shcrB0 b n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hMinB0 : shcrStaticCfg.minB0 (shcrMaxB n) ≤ shcrB0 b n := by
    dsimp only [StaticCfg.minB0, shcrStaticCfg]
    rw [← shcrAMax_eq n]
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · exact Nat.le_trans (by decide : max 255 (max 4294967296 16) ≤ 2 ^ 32) (Nat.le_max_left _ _)
    · refine Nat.max_le.mpr ⟨?_, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
      have hMleA : shcrMaxB n + 1 ≤ shcrAMax n := by
        rw [shcrAMax_eq n]
        exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 45)) (Nat.le_add_right _ _)
      exact Nat.le_trans hMleA (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  refine ⟨hWF,
    fun q => let ⟨a, ha⟩ := primSpec_shortAnsAt_nonempty q; ⟨⟨a, ha⟩⟩,
    Nat.le_trans (by decide : shcrStaticCfg.minM ≤ 16384) (Nat.le_max_left _ _),
    hMinB0,
    fun _ => shcrWitnessProg_hasAvlFns tb? sIdx S b,
    shcrOracleTransferOk n,
    fun fnId fn hGet hGen => ?_,
    fun _ _ _ _ _ _ _ _ hLeaf => nomatch hLeaf⟩
  obtain ⟨fn0, hMem0, hRef0⟩ := shcrWitnessProg_refines tb? sIdx S b hB0q hGet
  exact ⟨fn0, hRef0, shcrWitnessList0_generic_ok (effHasTb tb? b) fnId fn0 hMem0 hGen⟩

private theorem cases_range6 {k x : Nat} (h1 : k ≤ x) (h2 : x ≤ k + 5) :
    x = k ∨ x = k + 1 ∨ x = k + 2 ∨ x = k + 3 ∨ x = k + 4 ∨ x = k + 5 := by
  have hd : x - k ≤ 5 := Nat.sub_le_of_le_add (Nat.add_comm k 5 ▸ h2)
  have hx : x = k + (x - k) := (Nat.add_sub_of_le h1).symm
  generalize x - k = d at hd hx
  match d, hd with
  | 0, _ => exact Or.inl hx
  | 1, _ => exact Or.inr (Or.inl hx)
  | 2, _ => exact Or.inr (Or.inr (Or.inl hx))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))

private theorem cases_lt2 {i : Nat} (h : i < 2) : i = 0 ∨ i = 1 :=
  match i, h with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl

private theorem valRegOk_shcrArg {B M H fnId i : Nat} {v : FVal}
    (hSmall : VKindOk shcrStaticCfg B M H (shcrStaticCfg.effFnArgReg fnId i).kind v)
    (hTag9 : (shcrStaticCfg.effFnArgReg fnId i).bytesTagIsBytes = true →
      ∀ p, v = .tagged 9 p → ∃ bs, p = .bytes bs)
    (hNoBytes : (shcrStaticCfg.effFnArgReg fnId i).isBytes = false)
    (hNoAvl : shcrStaticCfg.isAvlGet fnId = false ∧ shcrStaticCfg.isAvlInsert fnId = false) :
    ValRegOk shcrStaticCfg B M H (shcrStaticCfg.effFnArgReg fnId i) v := by
  have hEff : shcrStaticCfg.effFnArgReg fnId i = shcrFnArgReg fnId i := by
    simp only [StaticCfg.effFnArgReg, hNoAvl.1, hNoAvl.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hEff] at hSmall hTag9 hNoBytes ⊢
  exact ⟨hSmall, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
    (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
    (fun h => by rw [hNoBytes] at h; cases h), (fun _ h => nomatch h), (fun _ h => nomatch h),
    hTag9, (fun _ _ h => nomatch h)⟩

private theorem fit6_of_fitAMax {w B0 S n : Nat}
    (hFit : B0 + 2 * S + shcrAMax n < 2 ^ w) :
    B0 + shcrStaticCfg.stepInc * S + 6 < 2 ^ w := by
  have h6 : 6 ≤ shcrAMax n := Nat.le_trans (by decide : 6 ≤ 131072) (Nat.le_add_left _ _)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h6 _) hFit

/-- Unified transfer + `FExecSafe` theorem for the 6 wrapped SH-CR driver entrypoints (`74..79`):
    lifts any `EvalOk` proved at the zero-cost restricted primitive handler `primOracleHandlerZero`
    directly to `FunCallOk` at the constant-cost bounded oracle handler `shcrOracleHandler n`. -/
theorem funCallOk_of_evalOk_zero
    {w n H fuel callDepth fnId : Nat}
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hFn : fnId < Array.size (shcrWitnessProg tb? sIdx S b))
    {fn : FFunc}
    (hFnEq : (shcrWitnessProg tb? sIdx S b)[fnId]? = some fn)
    (hEntry : 74 ≤ fnId ∧ fnId ≤ 79)
    (hWF : FProg.wf w (shcrWitnessProg tb? sIdx S b))
    {argVals : List FVal} {α : Type}
    {comp : OracleComp (unifSpec + primSpec) α}
    {budget : FCost} {Post : α → FVal → Prop}
    {post : α → FEnv → FCost → Prop}
    (hAr : argVals.length = fn.arity)
    (hArgs : ∀ i (hi : i < argVals.length),
      let B0 := max (2 ^ 32) (max (b.q_total + 1) (shcrAMax n))
      (i = 0 → if fnId = idWInit then FValSmall B0 (shcrMaxB n) argVals[i]
               else FValPairVmSmall B0 (shcrMaxB n) H argVals[i]) ∧
      (i = 1 → FValSmall B0 (shcrMaxB n) argVals[i] ∧
               (∀ p, argVals[i] = .tagged 9 p → ∃ bs, p = .bytes bs)))
    (hCD : H + 9 ≤ callDepth)
    (hFit : max (2 ^ 32) (max (b.q_total + 1) (shcrAMax n)) + 2 * budget.steps + shcrAMax n < 2 ^ w)
    (hEv : EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero)
      (shcrWitnessProg tb? sIdx S b) fuel fn.body
      (mkCalleeEnv argVals) (simulateQ (restrictAnsAt primAnsBudget) comp) post)
    (hPost : ∀ y e' c0, post y e' c0 → costLe (addQCost n c0) budget ∧ Post y (e' 0)) :
    FunCallOk w primAnsBudget (shcrOracleHandler n) (shcrWitnessProg tb? sIdx S b)
      hFn fuel callDepth argVals comp budget Post := by
  generalize hp : shcrWitnessProg tb? sIdx S b = p at hFn hFnEq hWF hEv ⊢
  have hGet : p[fnId]'hFn = fn :=
    Option.some.inj ((Array.getElem?_eq_getElem hFn).symm.trans hFnEq)
  have hFnId6 : fnId = 74 ∨ fnId = 75 ∨ fnId = 76 ∨ fnId = 77 ∨ fnId = 78 ∨ fnId = 79 :=
    cases_range6 hEntry.1 hEntry.2
  have hGen : shcrStaticCfg.isGenericFnId fnId = true := by
    rcases hFnId6 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hArLe2 : fn.arity ≤ 2 := by
    rcases hFnId6 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hEq := Option.some.inj (hFnEq.symm.trans (hp ▸ shcrWitnessProg_get_74 tb? sIdx S b)); rw [hEq]; decide
    · have hEq := Option.some.inj (hFnEq.symm.trans (hp ▸ shcrWitnessProg_get_75 tb? sIdx S b)); rw [hEq]; simp [wHandle1Fn]
    · have hEq := Option.some.inj (hFnEq.symm.trans (hp ▸ shcrWitnessProg_get_76 tb? sIdx S b)); rw [hEq]; decide
    · have hEq := Option.some.inj (hFnEq.symm.trans (hp ▸ shcrWitnessProg_get_77 tb? sIdx S b)); rw [hEq]; decide
    · have hEq := Option.some.inj (hFnEq.symm.trans (hp ▸ shcrWitnessProg_get_78 tb? sIdx S b)); rw [hEq]; simp [wHandle2Fn]
    · have hEq := Option.some.inj (hFnEq.symm.trans (hp ▸ shcrWitnessProg_get_79 tb? sIdx S b)); rw [hEq]; decide
  have hCD' : needCallDepth H (shcrStaticCfg.effFnRoBudget fnId) (shcrStaticCfg.effFnStaticDepth fnId) ≤ callDepth := by
    rcases hFnId6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_trans (by decide : 1 ≤ 9) (Nat.le_trans (Nat.le_add_left 9 H) hCD)
    · exact hCD
    · exact Nat.le_trans (by decide : 1 ≤ 9) (Nat.le_trans (Nat.le_add_left 9 H) hCD)
    · exact Nat.le_trans (Nat.add_le_add_left (by decide : 7 ≤ 9) H) hCD
    · exact hCD
    · exact Nat.le_trans (by decide : 3 ≤ 9) (Nat.le_trans (Nat.le_add_left 9 H) hCD)
  have hProg : ProgStaticOk shcrStaticCfg w (shcrB0 b n) (shcrMaxB n)
      (shcrStepPerQ n) (shcrBulkPerQ n) (shcrHeapPerQ n)
      (restrictOracleHandler primAnsBudget primOracleHandlerZero)
      (restrictOracleHandler primAnsBudget (shcrOracleHandler n)) p :=
    hp ▸ shcrWitnessProg_progStaticOk (hp.symm ▸ hWF)
  refine Computational.Proofs.WordRAMVM.FunVM.StaticSafety.funCallOk_of_evalOk_zero
    hProg primSpec_shortAnsAt_nonempty hFn hGen
    (hAr.trans (congrArg FFunc.arity hGet.symm)) ?_ hCD' (fit6_of_fitAMax hFit)
    (hGet.symm ▸ hEv) hPost
  intro i hi
  have hAi := hArgs i hi
  have hNoAvl : shcrStaticCfg.isAvlGet fnId = false ∧ shcrStaticCfg.isAvlInsert fnId = false := by
    rcases hFnId6 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hNoBytes : (shcrStaticCfg.effFnArgReg fnId i).isBytes = false := by
    rcases hFnId6 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine valRegOk_shcrArg ?_ ?_ hNoBytes hNoAvl
  · rcases cases_lt2 (Nat.lt_of_lt_of_le (hAr ▸ hi) hArLe2) with rfl | rfl
    · have h0 := hAi.1 rfl
      rcases hFnId6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (fvalSmall_iff_static _).mp h0
      all_goals exact fvalPairVmSmall_iff_static.mp h0
    · have h1 := (hAi.2 rfl).1
      rcases hFnId6 with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact (fvalSmall_iff_static _).mp h1
  · intro ht9 pv hpv
    rcases cases_lt2 (Nat.lt_of_lt_of_le (hAr ▸ hi) hArLe2) with rfl | rfl
    · rcases hFnId6 with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ht9
    · exact (hAi.2 rfl).2 pv hpv

mutual
/-- Reset the `Nat`/tag cap `B'` down to `B0` inside `FValSmall` given `FValNatOnly B0`. -/
theorem fvalSmall_of_natOnly {B0 B' M : Nat} :
    ∀ {v : FVal}, FValNatOnly B0 v → FValSmall B' M v → FValSmall B0 M v
  | .unit, _, _ | .bool _, _, _ => trivial
  | .nat _, hN, _ => hN
  | .bytes _, _, hS => hS
  | .tagged _ _, hN, hS => ⟨hN.1, fvalSmall_of_natOnly hN.2 hS.2⟩
  | .list _, hN, hS => fvalSmallList_of_natOnly hN hS
  | .tuple _, hN, hS => fvalSmallList_of_natOnly hN hS

theorem fvalSmallList_of_natOnly {B0 B' M : Nat} :
    ∀ {vs : List FVal}, FValNatOnlyList B0 vs → FValSmallList B' M vs → FValSmallList B0 M vs
  | [], _, _ => trivial
  | _ :: _, hN, hS => ⟨fvalSmall_of_natOnly hN.1 hS.1, fvalSmallList_of_natOnly hN.2 hS.2⟩
end

/-- `AvlTree.toFVal` is injective. -/
theorem avlTree_toFVal_inj : ∀ {t1 t2 : AvlTree}, t1.toFVal = t2.toFVal → t1 = t2 :=
  Computational.Proofs.WordRAMVM.FunVM.StaticSafety.avlTree_toFVal_inj

private theorem allKV_reset {B0 B' M : Nat} :
    ∀ {t : AvlTree}, t.AllKV (fun _ val => FValSmall B' M val) →
      t.AllKV (fun _ val => FValNatOnly B0 val) → t.AllKV (fun _ val => FValSmall B0 M val)
  | .empty, _, _ => trivial
  | .node _ _ _ _ _, hS, hN =>
      ⟨fvalSmall_of_natOnly hN.1 hS.1, allKV_reset hS.2.1 hN.2.1, allKV_reset hS.2.2 hN.2.2⟩

/-- Reset `(B', H')` to `(B0, H0)` inside `AvlValOk` while keeping byte cap `M` unchanged. -/
theorem avlValOk_of_natOnly {B0 B' M H0 H' : Nat} {v : FVal}
    (hAvl : AvlValOk B' M H' v)
    (hH : ∀ t : AvlTree, v = t.toFVal →
      t.height ≤ H0 ∧ t.height ≤ B0 ∧ t.AllKV (fun _ val => FValNatOnly B0 val)) :
    AvlValOk B0 M H0 v := by
  rcases hAvl with ⟨t, rfl, hWf, _, _, hAll⟩
  obtain ⟨hh0, hhB, hNat⟩ := hH t rfl
  exact ⟨t, rfl, hWf, hh0, hhB, allKV_reset hAll hNat⟩

private theorem fvalTree15_of_natOnly {B0 B' M H0 H' : Nat} :
    ∀ {i : Nat} {vs : List FVal},
      FValTree15 B' M H' i vs → FValNatOnlyList B0 vs →
      (∀ t : AvlTree, i ≤ 9 → vs[9 - i]? = some t.toFVal →
        t.height ≤ H0 ∧ t.height ≤ B0 ∧ t.AllKV (fun _ val => FValNatOnly B0 val)) →
      FValTree15 B0 M H0 i vs
  | _, [], _, _, _ => trivial
  | i, v :: vs, hT, hN, hH => by
      dsimp only [FValTree15] at hT ⊢
      refine ⟨?_, fvalTree15_of_natOnly hT.2 hN.2 (fun t hle hget => ?_)⟩
      · split_ifs with hi
        · subst hi; simp only [↓reduceIte] at hT
          exact avlValOk_of_natOnly hT.1 (fun t ht => hH t (Nat.le_refl _) (by simpa using ht))
        · simp only [hi, ↓reduceIte] at hT
          exact fvalSmall_of_natOnly hN.1 hT.1
      · have hSub : 9 - i = (9 - (i + 1)) + 1 := by
          rw [Nat.sub_succ]; exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hle))).symm
        exact hH t (Nat.le_trans (Nat.le_succ i) hle) (by rw [hSub]; simpa using hget)

/-- Reset `(B', H')` to `(B0, H0)` inside `FValVmState` while preserving byte cap `M`. -/
theorem fvalVmState_of_natOnly {B0 B' M H0 H' : Nat} {v : FVal}
    (hVm : FValVmState B' M H' v) (hNat : FValNatOnly B0 v)
    (hH : ∀ vs, v = .tuple vs → ∀ t : AvlTree, vs[9]? = some t.toFVal →
      t.height ≤ H0 ∧ t.height ≤ B0 ∧ t.AllKV (fun _ val => FValNatOnly B0 val)) :
    FValVmState B0 M H0 v := by
  rcases hVm with ⟨vs, rfl, hLen, hT⟩
  exact ⟨vs, rfl, hLen, fvalTree15_of_natOnly hT hNat (fun t _ hget => hH vs rfl t (by simpa using hget))⟩

/-- Return-value `FVal*` byte-cap preservation for the 6 inner `shcrFProg` entrypoints (`67..72`):
    strengthens any `EvalOk` at `primOracleHandlerZero` with the static checker's `shcrMaxB n`
    return invariant (`FValVmState` / `FValTaggedPairVm` / `FValPairVmSmall` / `FValResumeRet` /
    `FValSmall`) on `e' 0`. -/
theorem evalOk_shcrInner_ret
    {w n H fuel callDepth fnId : Nat}
    {tb? : Option Nat} {sIdx : Nat} {S : Setup} {b : QueryBudget}
    (hFn : fnId < Array.size (shcrWitnessProg tb? sIdx S b))
    {fn : FFunc}
    (hFnEq : (shcrWitnessProg tb? sIdx S b)[fnId]? = some fn)
    (hEntry : 67 ≤ fnId ∧ fnId ≤ 72)
    (hWF : FProg.wf w (shcrWitnessProg tb? sIdx S b))
    {argVals : List FVal} {α : Type}
    {comp : OracleComp (unifSpec + specAnsAt primSpec primAnsBudget) α}
    {S_lim : Nat} {post : α → FEnv → FCost → Prop}
    (hAr : argVals.length = fn.arity)
    (hArgs : ∀ i (hi : i < argVals.length),
      let B0 := max (2 ^ 32) (max (b.q_total + 1) (shcrAMax n))
      (i = 0 → if fnId = 67 then FValSmall B0 (shcrMaxB n) argVals[i]
               else FValVmState B0 (shcrMaxB n) H argVals[i]) ∧
      (i = 1 → FValSmall B0 (shcrMaxB n) argVals[i] ∧
               (∀ p, argVals[i] = .tagged 9 p → ∃ bs, p = .bytes bs)))
    (hCD : H + 8 ≤ callDepth)
    (hFit : max (2 ^ 32) (max (b.q_total + 1) (shcrAMax n)) + 2 * S_lim + shcrAMax n < 2 ^ w)
    (hEv : EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero)
      (shcrWitnessProg tb? sIdx S b) fuel fn.body (mkCalleeEnv argVals) comp post)
    (hLim : ∀ y e' c0, post y e' c0 → c0.steps ≤ S_lim) :
    EvalOk (restrictOracleHandler primAnsBudget primOracleHandlerZero)
      (shcrWitnessProg tb? sIdx S b) fuel fn.body (mkCalleeEnv argVals) comp
      (fun y e' c0 => post y e' c0 ∧
        let B' := max (2 ^ 32) (max (b.q_total + 1) (shcrAMax n)) + 2 * c0.steps
        let H' := H + 1
        (fnId = 67 → FValVmState B' (shcrMaxB n) H' (e' 0)) ∧
        (fnId = 68 → FValTaggedPairVm B' (shcrMaxB n) H' (e' 0)) ∧
        (fnId = 69 → FValPairVmSmall B' (shcrMaxB n) H' (e' 0)) ∧
        (fnId = 70 → FValResumeRet B' (shcrMaxB n) H' (e' 0)) ∧
        (fnId = 71 → FValPairVmSmall B' (shcrMaxB n) H' (e' 0)) ∧
        (fnId = 72 → FValSmall B' (shcrMaxB n) (e' 0))) := by
  generalize hp : shcrWitnessProg tb? sIdx S b = p at hFn hFnEq hWF hEv ⊢
  have hGet : p[fnId]'hFn = fn :=
    Option.some.inj ((Array.getElem?_eq_getElem hFn).symm.trans hFnEq)
  have hF6 : fnId = 67 ∨ fnId = 68 ∨ fnId = 69 ∨ fnId = 70 ∨ fnId = 71 ∨ fnId = 72 :=
    cases_range6 hEntry.1 hEntry.2
  have hGen : shcrStaticCfg.isGenericFnId fnId = true := by
    rcases hF6 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hArLe2 : fn.arity ≤ 2 := by
    have hLt73 : fnId < 73 := Nat.lt_of_le_of_lt hEntry.2 (by decide : 72 < 73)
    have hGe33 : 33 ≤ fnId := Nat.le_trans (by decide : 33 ≤ 67) hEntry.1
    have hEqT := hFnEq.symm.trans (hp ▸ shcrWitnessProg_get_lt tb? sIdx S b (i := fnId) hLt73)
    have hk : fnId - 33 < 40 := Nat.sub_lt_left_of_lt_add hGe33 hLt73
    have hTail := shcrFProg_getElem_tail tb? sIdx S b hk
    rw [Nat.add_sub_of_le hGe33] at hTail
    have hFnT : fn = (shcrTailFns tb? sIdx b)[fnId - 33] := Option.some.inj (hEqT.trans hTail)
    rw [hFnT]
    rcases hF6 with rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [shcrTailFns, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
      decide)
  have hCD' : needCallDepth H (shcrStaticCfg.effFnRoBudget fnId) (shcrStaticCfg.effFnStaticDepth fnId) ≤ callDepth := by
    rcases hF6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_trans (by decide : 0 ≤ 8) (Nat.le_trans (Nat.le_add_left 8 H) hCD)
    · exact hCD
    · exact Nat.le_trans (by decide : 0 ≤ 8) (Nat.le_trans (Nat.le_add_left 8 H) hCD)
    · exact Nat.le_trans (Nat.add_le_add_left (by decide : 6 ≤ 8) H) hCD
    · exact hCD
    · exact Nat.le_trans (by decide : 2 ≤ 8) (Nat.le_trans (Nat.le_add_left 8 H) hCD)
  have hArgs' : ∀ i (hi : i < argVals.length),
      ValRegOk shcrStaticCfg (shcrB0 b n) (shcrMaxB n) H (shcrStaticCfg.effFnArgReg fnId i) argVals[i] := by
    intro i hi
    have hAi := hArgs i hi
    have hNoAvl : shcrStaticCfg.isAvlGet fnId = false ∧ shcrStaticCfg.isAvlInsert fnId = false := by
      rcases hF6 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    have hNoBytes : (shcrStaticCfg.effFnArgReg fnId i).isBytes = false := by
      rcases hF6 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine valRegOk_shcrArg ?_ ?_ hNoBytes hNoAvl
    · rcases cases_lt2 (Nat.lt_of_lt_of_le (hAr ▸ hi) hArLe2) with rfl | rfl
      · have h0 := hAi.1 rfl
        rcases hF6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (fvalSmall_iff_static _).mp h0
        all_goals exact fvalVmState_iff_static.mp h0
      · have h1 := (hAi.2 rfl).1
        rcases hF6 with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals exact (fvalSmall_iff_static _).mp h1
    · intro ht9 pv hpv
      rcases cases_lt2 (Nat.lt_of_lt_of_le (hAr ▸ hi) hArLe2) with rfl | rfl
      · rcases hF6 with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ht9
      · exact (hAi.2 rfl).2 pv hpv
  have hProg : ProgStaticOk shcrStaticCfg w (shcrB0 b n) (shcrMaxB n)
      (shcrStepPerQ n) (shcrBulkPerQ n) (shcrHeapPerQ n)
      (restrictOracleHandler primAnsBudget primOracleHandlerZero)
      (restrictOracleHandler primAnsBudget (shcrOracleHandler n)) p :=
    hp ▸ shcrWitnessProg_progStaticOk (hp.symm ▸ hWF)
  have hTyped := evalOk_ret_typed hProg hFn hGen
    (hAr.trans (congrArg FFunc.arity hGet.symm)) hArgs' hCD' (fit6_of_fitAMax hFit)
    (hGet.symm ▸ hEv) hLim
  rw [hGet] at hTyped
  rcases hTyped with ⟨m, hmComp, hmPost, hmEv⟩
  refine ⟨m, hmComp, fun t ht => ?_, hmEv⟩
  obtain ⟨hp', hReg⟩ := hmPost t ht
  refine ⟨hp', ?_⟩
  have hB1 : 1 ≤ shcrB0 b n + shcrStaticCfg.stepInc * t.2.2.steps :=
    Nat.le_trans (by decide : 1 ≤ 2 ^ 32) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))
  have hHle : H + shcrStaticCfg.effFnRoBudget fnId ≤ H + 1 := by
    rcases hF6 with rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [StaticCfg.effFnRoBudget, StaticCfg.isAvlGet, StaticCfg.isAvlInsert,
        shcrStaticCfg, avlBaseId, idEvalRo]
      first | exact Nat.le_refl _ | exact Nat.le_succ _)
  have hKind := vkindOk_mono hB1 (Nat.le_refl _) hHle
    (k2 := (shcrStaticCfg.effFnRetReg fnId).kind)
    (by cases (shcrStaticCfg.effFnRetReg fnId).kind <;> rfl) hReg.kindOk
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; exact fvalVmState_iff_static.mpr hKind
  · subst h; exact fvalTaggedPairVm_of_static hKind
  · subst h; exact fvalPairVmSmall_iff_static.mpr hKind
  · subst h; exact fvalResumeRet_of_static hKind
  · subst h; exact fvalPairVmSmall_iff_static.mpr hKind
  · subst h; exact (fvalSmall_iff_static _).mpr hKind

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessOracle
