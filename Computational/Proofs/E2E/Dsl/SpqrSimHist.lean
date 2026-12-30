/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.SpqrSimChain -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendDefs
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
public import Computational.Proofs.E2E.ComposedBinaryLinkV1 -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.ClampsLossless
public import Computational.Proofs.E2E.Dsl.TablesHonest -- proof-setup: allow-public-import

/-!
# SPQR V1 `ReductionDsl` `KeyHistory` and Receive-Chain Helpers

Implements `ReductionDsl` expressions and `Comp` programs for SPQR V1 `KeyHistory.get`,
table-backed `O(K)` list reversal, `KeyHistory.gc`, bounded `keyAdvanceLoop`,
`ChainEpochDirection.key`, and `Chain.recvKey`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.SpqrSimHist

open Computational.Proofs.E2E.Dsl.ClampsLossless (joinSpqrPrev_splitSpqrPrev
  spqrChainNextKeyEval_take32_lossless spqrChainNextKeyRaw toBEBytes4_e2eReadU32BE)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (cost_listGetExpr cost_listSetExpr
  cost_spqrChainNextKeyC cost_spqrEpochIdxExpr eval_listGetExpr eval_listSetExpr
  eval_spqrChainNextKeyC eval_spqrEpochIdxExpr except_bind_eq_ok foldrIdx foldrIdx_cons_ext
  foldr_idx_snd listGetExpr listSetExpr nextKeyInternal_spqrHkdf_props spqrChainNextKeyC
  spqrChainToV_links_eq spqrEpochIdxExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (cost_e2ePureOp e2ePureOp eval_e2ePureOp)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32 toBEBytes)
open CryptoGames.LibsignalSession (Crypto PublicKey ShaCompress)
open CryptoVerification.E2E (Bytes bytesToKey32_keyToBytes32 keyToBytes32_bytesToKey32)
open CryptoVerification.E2E.Costed (B BV256 E2EPureOp U32 U64 e2eOps e2eReadU32BE e2eSig
  joinSpqrPrev splitSpqrPrev spqrChainT spqrChainToV spqrDirT spqrDirToV spqrEpochLinkT
  spqrParamsT spqrParamsToV spqrPrevEntryT)
open CryptoVerification.LibsignalSpqrV1 (Chain ChainEpoch ChainEpochDirection ChainParamsPB
  ChainResult Direction EpochDirectionPB HkdfFn KeyHistory MlKem bytesLt chainNextInfo
  spqrHkdfWith)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk RecvDirOk histEntry keyAt nextAt seedAt
  stepGen)
open CryptoVerification.SpqrV1Sync.SendTotal (RecvSmallTight)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain (bytesLt_toBEBytes4 dparams_maxJump
  dparams_maxOoo length_nextAt length_seedAt toBEBytes4_injective)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal (crcv_epochIdx_eq st_recvPrev_tight)
open ReductionDsl (Comp Env Expr Iface Ops Ty bits iterM)

/-! ## `KeyHistory` entry encoding -/

@[expose] def encodePrevEntries (es : List (BitVec 32 × BitVec 256)) : Bytes :=
  joinSpqrPrev es []

def prevEntryBytes (e : BitVec 32 × BitVec 256) : Bytes :=
  toBEBytes 4 e.1 ++ keyToBytes32 e.2

theorem prevEntryBytes_length (e : BitVec 32 × BitVec 256) :
    (prevEntryBytes e).length = 36 := by
  simp [prevEntryBytes, toBEBytes, keyToBytes32]

@[simp] theorem encodePrevEntries_nil : encodePrevEntries [] = [] := rfl

theorem encodePrevEntries_cons (e : BitVec 32 × BitVec 256)
    (es : List (BitVec 32 × BitVec 256)) :
    encodePrevEntries (e :: es) = prevEntryBytes e ++ encodePrevEntries es := by
  simp [encodePrevEntries, joinSpqrPrev, prevEntryBytes, List.flatMap_cons]

theorem encodePrevEntries_append (xs ys : List (BitVec 32 × BitVec 256)) :
    encodePrevEntries (xs ++ ys) = encodePrevEntries xs ++ encodePrevEntries ys := by
  simp [encodePrevEntries, joinSpqrPrev, List.flatMap_append]

theorem length_encodePrevEntries :
    ∀ es : List (BitVec 32 × BitVec 256), (encodePrevEntries es).length = 36 * es.length
  | [] => rfl
  | e :: es => by
    rw [encodePrevEntries_cons, List.length_append, prevEntryBytes_length,
      length_encodePrevEntries es, List.length_cons]
    omega

theorem encodePrevEntries_drop :
    ∀ (k : ℕ) (es : List (BitVec 32 × BitVec 256)),
      (encodePrevEntries es).drop (36 * k) = encodePrevEntries (es.drop k)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, e :: es => by
    have hmul : 36 * (k + 1) = (prevEntryBytes e).length + 36 * k := by
      rw [prevEntryBytes_length]
      omega
    rw [encodePrevEntries_cons, hmul, ← List.drop_drop, List.drop_left,
      encodePrevEntries_drop k es]
    rfl

theorem encodePrevEntries_take :
    ∀ (k : ℕ) (es : List (BitVec 32 × BitVec 256)),
      (encodePrevEntries es).take (36 * k) = encodePrevEntries (es.take k)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, e :: es => by
    have hlen : (prevEntryBytes e).length = 36 := prevEntryBytes_length e
    rw [encodePrevEntries_cons, List.take_append, hlen,
      List.take_of_length_le (by rw [hlen]; omega),
      show 36 * (k + 1) - 36 = 36 * k by omega,
      encodePrevEntries_take k es]
    rfl

theorem e2eReadU32BE_toBEBytes4 (x : BitVec 32) : e2eReadU32BE (toBEBytes 4 x) = x := by
  have h4 : toBEBytes 4 x =
      [x.extractLsb' 24 8, x.extractLsb' 16 8, x.extractLsb' 8 8, x.extractLsb' 0 8] := rfl
  apply toBEBytes4_injective
  have hrt := toBEBytes4_e2eReadU32BE
    (x.extractLsb' 24 8) (x.extractLsb' 16 8) (x.extractLsb' 8 8) (x.extractLsb' 0 8)
  simpa [h4] using hrt

theorem splitSpqrPrev_encodePrevEntries :
    ∀ {fuel : ℕ} (es : List (BitVec 32 × BitVec 256)),
      es.length ≤ fuel → splitSpqrPrev fuel (encodePrevEntries es) = (es, [])
  | fuel, [], _ => by
    cases fuel with
    | zero => rfl
    | succ _ => simp [splitSpqrPrev]
  | 0, _ :: _, h => by
    simp at h
  | fuel + 1, e :: rest, h => by
    have hrest : rest.length ≤ fuel := by
      simp only [List.length_cons] at h
      omega
    have hge36 : ¬ ((encodePrevEntries (e :: rest)).length < 36) := by
      rw [length_encodePrevEntries, List.length_cons]
      omega
    unfold splitSpqrPrev
    simp only [hge36, ↓reduceIte]
    have hcons : encodePrevEntries (e :: rest) =
        toBEBytes 4 e.1 ++ (keyToBytes32 e.2 ++ encodePrevEntries rest) := by
      rw [encodePrevEntries_cons, prevEntryBytes, List.append_assoc]
    have h4 : (toBEBytes 4 e.1).length = 4 := rfl
    have htake4 : (encodePrevEntries (e :: rest)).take 4 = toBEBytes 4 e.1 := by
      rw [hcons, List.take_left' h4]
    have hdrop4_take32 : ((encodePrevEntries (e :: rest)).drop 4).take 32 = keyToBytes32 e.2 := by
      rw [hcons, List.drop_left' h4, List.take_left' (by simp [keyToBytes32])]
    have hdrop36 : (encodePrevEntries (e :: rest)).drop 36 = encodePrevEntries rest := by
      rw [encodePrevEntries_cons, List.drop_left' (prevEntryBytes_length e)]
    rw [htake4, hdrop4_take32, hdrop36, e2eReadU32BE_toBEBytes4, bytesToKey32_keyToBytes32,
      splitSpqrPrev_encodePrevEntries rest hrest]

theorem splitSpqrPrev_of_mod36 {fuel : ℕ} {bs : Bytes}
    (hlen : bs.length ≤ 36 * fuel) (hmod : bs.length % 36 = 0) :
    ∃ es : List (BitVec 32 × BitVec 256),
      splitSpqrPrev fuel bs = (es, []) ∧
      es.length = bs.length / 36 ∧
      encodePrevEntries es = bs := by
  have haux : ∀ (n : ℕ) (xs : Bytes), xs.length ≤ 36 * n → xs.length % 36 = 0 →
      (splitSpqrPrev n xs).2 = [] ∧ (splitSpqrPrev n xs).1.length = xs.length / 36 := by
    intro n
    induction n with
    | zero =>
      intro xs hx _
      cases List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)
      simp [splitSpqrPrev]
    | succ n ih =>
      intro xs hx hxm
      unfold splitSpqrPrev
      by_cases hlt : xs.length < 36
      · cases List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)
        simp
      · simp only [hlt, ↓reduceIte]
        have hdlen : (xs.drop 36).length = xs.length - 36 := List.length_drop
        obtain ⟨ht, hc⟩ := ih (xs.drop 36) (by omega) (by omega)
        refine ⟨ht, ?_⟩
        simp only [List.length_cons, hc, hdlen]
        omega
  obtain ⟨htail, hcnt⟩ := haux fuel bs hlen hmod
  have hrt := joinSpqrPrev_splitSpqrPrev fuel bs (by omega)
  rw [htail] at hrt
  refine ⟨(splitSpqrPrev fuel bs).1, ?_, hcnt, hrt⟩
  cases hsp : splitSpqrPrev fuel bs with
  | mk a b =>
    rw [hsp] at htail
    dsimp only at htail ⊢
    subst htail
    rfl

theorem spqrDirToV_eq {ℓ : ℕ} (d : EpochDirectionPB) {es : List (BitVec 32 × BitVec 256)}
    {tail : Bytes} (hnext : d.next.length ≤ 64)
    (hsplit : splitSpqrPrev 2201 d.prev = (es, tail)) :
    spqrDirToV (ℓ := ℓ) d = (d.ctr, (d.next, (es, tail))) := by
  unfold spqrDirToV
  rw [hsplit, List.take_of_length_le hnext]

theorem encodePrevEntries_tag (es : List (BitVec 32 × BitVec 256)) (k : ℕ)
    (hk : k < es.length) :
    ((encodePrevEntries es).drop (36 * k)).take 4 = toBEBytes 4 es[k].1 := by
  have h4 : (toBEBytes 4 es[k].1).length = 4 := rfl
  rw [encodePrevEntries_drop, List.drop_eq_getElem_cons hk, encodePrevEntries_cons,
    prevEntryBytes, List.append_assoc, List.take_left' h4]

theorem encodePrevEntries_key (es : List (BitVec 32 × BitVec 256)) (k : ℕ)
    (hk : k < es.length) :
    ((encodePrevEntries es).drop (36 * k + 4)).take 32 = keyToBytes32 es[k].2 := by
  have h4 : (toBEBytes 4 es[k].1).length = 4 := rfl
  rw [← List.drop_drop, encodePrevEntries_drop, List.drop_eq_getElem_cons hk,
    encodePrevEntries_cons, prevEntryBytes, List.append_assoc,
    List.drop_left' h4, List.take_left' (by simp [keyToBytes32])]

private theorem swap_remove_list_eq {α : Type} (es : List α) (k : ℕ)
    (hk : k + 1 < es.length) :
    es.take k ++ [es[es.length - 1]'(by omega)] ++ (es.take (es.length - 1)).drop (k + 1) =
      (es.set k (es[es.length - 1]'(by omega))).take (es.length - 1) := by
  rw [List.append_assoc]
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop,
      List.length_set]
    omega
  · intro i hi1 hi2
    simp only [List.length_take, List.length_set] at hi2
    have hi_lt : i < es.length - 1 := by omega
    rw [List.getElem_take, List.getElem_set]
    by_cases h1 : i < (es.take k).length
    · rw [List.getElem_append_left h1, List.getElem_take]
      have hne : k ≠ i := by simp only [List.length_take] at h1; omega
      simp [hne]
    · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
      have htk_len : (es.take k).length = k := by simp only [List.length_take]; omega
      by_cases h2 : i - (es.take k).length < 1
      · rw [List.getElem_append_left h2]
        have heq : k = i := by omega
        simp [heq]
      · rw [List.getElem_append_right (Nat.le_of_not_lt h2)]
        simp only [List.length_singleton, List.getElem_drop, List.getElem_take]
        have hne : k ≠ i := by omega
        have hidx : k + 1 + (i - k - 1) = i := by omega
        simp [htk_len, hne, hidx]

theorem remove_encodePrevEntries (es : List (BitVec 32 × BitVec 256)) (k : ℕ)
    (hk : k < es.length) (params : ChainParamsPB) :
    ({ data := encodePrevEntries es } : KeyHistory).remove (36 * k) params =
      ({ data := encodePrevEntries ((es.set k es[es.length - 1]).take (es.length - 1)) } :
        KeyHistory) := by
  unfold KeyHistory.remove
  simp only [KeyHistory.KEY_SIZE, length_encodePrevEntries]
  by_cases hlt : 36 * k + (4 + 32) < 36 * es.length
  · have hk1 : k + 1 < es.length := by omega
    simp only [hlt, ↓reduceIte]
    have hend : 36 * es.length - (4 + 32) = 36 * (es.length - 1) := by omega
    have hstep : 36 * k + (4 + 32) = 36 * (k + 1) := by omega
    have hlast_drop : es.drop (es.length - 1) = [es[es.length - 1]] := by
      have hlt_last : es.length - 1 < es.length := by omega
      rw [List.drop_eq_getElem_cons hlt_last, List.drop_eq_nil_of_le (by omega)]
    rw [hend, hstep, encodePrevEntries_drop, hlast_drop, encodePrevEntries_take,
      encodePrevEntries_take, encodePrevEntries_drop, ← encodePrevEntries_append,
      ← encodePrevEntries_append, swap_remove_list_eq es k hk1]
    congr 1
    apply List.take_of_length_le
    rw [length_encodePrevEntries]
    simp only [List.length_take, List.length_set]
    omega
  · simp only [hlt, ↓reduceIte]
    have hk_eq : k = es.length - 1 := by omega
    subst hk_eq
    congr 1
    rw [encodePrevEntries_take]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_take] at hi1
      rw [List.getElem_take, List.getElem_take, List.getElem_set]
      have hne : es.length - 1 ≠ i := by omega
      simp [hne]

/-! ## Table-backed list reversal -/

private def tblSet {α : Type} (m : ℕ → α) (i : ℕ) (v : α) : ℕ → α :=
  fun j => if j = i then v else m j

private theorem foldrIdx_loadTbl {α : Type} (m0 : ℕ → α) :
    ∀ (ys : List α) (off j : ℕ),
      foldrIdx (fun k y acc => tblSet acc k y) off ys m0 j =
        if h : off ≤ j ∧ j < off + ys.length then ys[j - off]'(by omega) else m0 j
  | [], _, _ => by simp [foldrIdx]
  | y :: rest, off, j => by
    simp only [foldrIdx, tblSet]
    by_cases hj : j = off
    · subst hj
      simp
    · simp only [hj, ↓reduceIte, foldrIdx_loadTbl m0 rest (off + 1) j]
      by_cases hcond : off ≤ j ∧ j < off + (y :: rest).length
      · have hcond' : off + 1 ≤ j ∧ j < (off + 1) + rest.length := by
          simp only [List.length_cons] at hcond
          omega
        have hidx : j - off = (j - (off + 1)) + 1 := by omega
        rw [dite_eq_left hcond', dite_eq_left hcond]
        simp [hidx]
      · have hcond' : ¬ (off + 1 ≤ j ∧ j < (off + 1) + rest.length) := by
          simp only [List.length_cons] at hcond
          omega
        rw [dite_eq_right hcond', dite_eq_right hcond]

private theorem foldrIdx_rangeMap {α β : Type} (m : ℕ → α) (curLen : ℕ) :
    ∀ (ys : List β) (off : ℕ),
      curLen ≤ off + ys.length →
      foldrIdx (fun k _ acc => if k < curLen then m k :: acc else acc) off ys [] =
        (List.range' off (curLen - off)).map m
  | [], off, hle => by
    have h0 : curLen - off = 0 := by
      simp only [List.length_nil] at hle
      omega
    simp [foldrIdx, h0]
  | _ :: rest, off, hle => by
    have hle' : curLen ≤ (off + 1) + rest.length := by
      simp only [List.length_cons] at hle
      omega
    simp only [foldrIdx, foldrIdx_rangeMap m curLen rest (off + 1) hle']
    by_cases hlt : off < curLen
    · have hsub : curLen - off = (curLen - (off + 1)) + 1 := by omega
      simp [hlt, hsub, List.range'_succ]
    · have h0 : curLen - off = 0 := by omega
      have h0' : curLen - (off + 1) = 0 := by omega
      simp [hlt, h0, h0']

/-- Table-backed `O(K)` list reversal on lists of length at most `K`. -/
@[expose] def spqrListRevExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (dflt : Expr O Γ t) (l : Expr O Γ (.list t)) :
    Expr O Γ (.list t) :=
  .letE (.pair dflt (.take (.nat K) l))
    (.letE (.len (.snd .v0))
      (.letE (.snd (.foldrB K (.snd .v1)
          (.pair .v0 (.tconst (.fst .v1)))
          (.letE (.sub (.fst .v1) (.nat 1))
            (.pair .v0 (.tset (.snd .v2) .v0 .v1)))))
        (.snd (.foldrB K (.snd .v2)
          (.pair .v1 .nil)
          (.letE (.sub (.fst .v1) (.nat 1))
            (.pair .v0
              (.cons (.tget .v3 (.sub (.sub .v4 (.nat 1)) .v0)) (.snd .v2))))))))

theorem eval_spqrListRevExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (dflt : Expr O Γ t) (l : Expr O Γ (.list t)) (ρ : Env Γ)
    (hlen : (l.eval ρ).length ≤ K) :
    (spqrListRevExpr K dflt l).eval ρ = (l.eval ρ).reverse := by
  simp only [spqrListRevExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Env.get,
    List.take_of_length_le hlen]
  generalize l.eval ρ = xs at hlen ⊢
  generalize dflt.eval ρ = d0
  rw [show (xs.foldr (fun x (acc : ℕ × (ℕ → t.denote)) =>
      (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j)) (xs.length, fun _ => d0)).2 =
      foldrIdx (fun k y acc => tblSet acc k y) 0 xs (fun _ => d0) from
    foldr_idx_snd (fun k y acc => tblSet acc k y) (fun _ => d0) xs]
  set tbl := foldrIdx (fun k y acc => tblSet acc k y) 0 xs (fun _ => d0)
  rw [foldr_idx_snd (step := fun k (_ : t.denote) acc => tbl (xs.length - 1 - k) :: acc)]
  refine foldrIdx_cons_ext _ _ _ (by simp) fun j hj => ?_
  rw [List.getElem_reverse]
  simpa [tbl, show xs.length - 1 - j < xs.length by omega] using
    foldrIdx_loadTbl (fun _ => d0) xs 0 (xs.length - 1 - j)

theorem cost_spqrListRevExpr {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (dflt : Expr O Γ t) (l : Expr O Γ (.list t)) :
    (spqrListRevExpr K dflt l).cost ≤ dflt.cost + l.cost + 230 * K + 2 * bits K + 30 := by
  have hb1 : bits 1 = 1 := by decide
  simp only [spqrListRevExpr, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, hb1,
    Nat.reduceAdd]
  omega

/-! ## `KeyHistory.get` -/

private theorem u32_beq_max_false {ctr : BitVec 32} (h : ctr.toNat < 4294967295) :
    (ctr == 0xffffffff#32) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  rw [heq] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem u32_pos_ite_eq (x d : BitVec 32) :
    (if decide (0#32 < x) = true then x else d) = if x > 0#32 then x else d := by
  by_cases hc : 0#32 < x
  · simp [gt_iff_lt, hc]
  · simp [gt_iff_lt, hc]

private theorem u32_add_ovf_iff (a b : BitVec 32) :
    (0xffffffff#32 - b < a) ↔ a.toNat + b.toNat ≥ 2 ^ 32 := by
  have ha := a.isLt
  have hb := b.isLt
  have hle : b ≤ 0xffffffff#32 := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat]
    omega
  simp only [BitVec.lt_def, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat]
  omega

private def findPrevAt (atIdx : BitVec 32)
    (ys : List (BitVec 32 × BitVec 256)) (off : ℕ) : Option (ℕ × BitVec 256) :=
  foldrIdx (fun k y acc => if y.1 == atIdx then some (k, y.2) else acc) off ys none

private theorem getLoop_encodePrevEntries (es : List (BitVec 32 × BitVec 256))
    (atIdx : BitVec 32) (params : ChainParamsPB) :
    ∀ (rem k : ℕ),
      es.length - k = rem →
      KeyHistory.getLoop { data := encodePrevEntries es } atIdx (toBEBytes 4 atIdx) params (36 * k) =
        (match findPrevAt atIdx (es.drop k) k with
         | some (j, kval) =>
           .ok (({ data := encodePrevEntries es } : KeyHistory).remove (36 * j) params,
             keyToBytes32 kval)
         | none => .error (.err (.keyAlreadyRequested atIdx))) ∧
      ∀ p ∈ findPrevAt atIdx (es.drop k) k, p.1 < es.length
  | 0, k, hrem => by
    have hnlt : ¬ (36 * k < (encodePrevEntries es).length) := by
      rw [length_encodePrevEntries]
      omega
    have hdrop : es.drop k = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨?_, ?_⟩
    · rw [KeyHistory.getLoop, dite_eq_right hnlt, hdrop, findPrevAt, foldrIdx]
    · intro p hp
      rw [hdrop, findPrevAt, foldrIdx] at hp
      cases hp
  | rem + 1, k, hrem => by
    have hk : k < es.length := by omega
    have hk_bytes : 36 * k < (encodePrevEntries es).length := by
      rw [length_encodePrevEntries]
      omega
    have hdrop_cons : es.drop k = es[k] :: es.drop (k + 1) := List.drop_eq_getElem_cons hk
    have htag_beq : (toBEBytes 4 es[k].1 == toBEBytes 4 atIdx) = (es[k].1 == atIdx) := by
      by_cases heq : es[k].1 = atIdx
      · subst heq
        simp
      · have hne_b : toBEBytes 4 es[k].1 ≠ toBEBytes 4 atIdx :=
          fun hb => heq (toBEBytes4_injective hb)
        simp [heq, hne_b]
    rw [KeyHistory.getLoop, dite_eq_left hk_bytes, encodePrevEntries_tag es k hk, htag_beq]
    rw [hdrop_cons]
    rcases hesk : es[k] with ⟨idxK, mkK⟩
    dsimp only [findPrevAt, foldrIdx]
    by_cases hmatch : (idxK == atIdx) = true
    · simp only [hmatch, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · have hkey := encodePrevEntries_key es k hk
        rw [hesk] at hkey
        rw [hkey]
      · intro p hp
        simp only [Option.mem_def] at hp
        injection hp with hp'
        subst hp'
        exact hk
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
      have hstep : 36 * k + KeyHistory.KEY_SIZE = 36 * (k + 1) := by
        simp only [KeyHistory.KEY_SIZE]
        omega
      rw [hstep]
      exact getLoop_encodePrevEntries es atIdx params rem (k + 1) (by omega)

@[expose] def spqrPrevGetFuelExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (cap : ℕ)
    (entries : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (tail : Expr (e2eOps ℓ P C K decT encT) Γ (B 35))
    (atIdx curCtr maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.prod (.list spqrPrevEntryT) BV256)) :=
  .letE (.pair (.pair entries tail) (.pair atIdx (.pair curCtr maxOoo)))
    (.ite (.not (e2ePureOp (.bytesEq 35 35)
        (.pair (.snd (.fst .v0)) (e2ePureOp (.bytesLit 35 []) .unit))))
      .none
      (.ite (e2ePureOp .u32Lt
          (.pair (e2ePureOp .u32Sub
            (.pair (e2ePureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd .v0)))))
            (.fst (.snd .v0))))
        .none
        (.ite (e2ePureOp .u32Lt
            (.pair (e2ePureOp .u32Add (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))))
              (.fst (.snd (.snd .v0)))))
          .none
          (.letE (.snd (.foldrB cap (.fst (.fst .v0))
              (.pair (.len (.take (.nat cap) (.fst (.fst .v0)))) .none)
              (.letE (.sub (.fst .v1) (.nat 1))
                (.pair .v0
                  (.ite (e2ePureOp .u32Eq (.pair (.fst .v1) (.fst (.snd .v3))))
                    (.some (.pair .v0 (.snd .v1)))
                    (.snd .v2))))))
            (.caseOpt .v0
              .none
              (.letE (.sub (.len (.fst (.fst .v2))) (.nat 1))
                (.caseOpt (listGetExpr cap .v0 (.fst (.fst .v3)))
                  .none
                  (.some (.pair
                    (.take .v1 (listSetExpr cap (.fst .v2) .v0 (.fst (.fst .v4))))
                    (.snd .v2))))))))))

/-- Implements `KeyHistory.get` on up to `2201` `(index, key)` entries plus `tail`. -/
@[expose] def spqrPrevGetExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (entries : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (tail : Expr (e2eOps ℓ P C K decT encT) Γ (B 35))
    (atIdx curCtr maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.prod (.list spqrPrevEntryT) BV256)) :=
  spqrPrevGetFuelExpr 2201 entries tail atIdx curCtr maxOoo

private theorem e2ePureOp_eval_bytesLit {ℓ : ℕ} (w : ℕ+) (v : Bytes) (u : Unit) :
    E2EPureOp.eval ℓ (.bytesLit w v) u = v := rfl

private theorem e2ePureOp_eval_bytesLen {ℓ : ℕ} (w : ℕ+) (x : Bytes) :
    E2EPureOp.eval ℓ (.bytesLen w) x = x.length := rfl

private theorem e2ePureOp_eval_bytesEq {ℓ : ℕ} (m n : ℕ+) (x : Bytes × Bytes) :
    E2EPureOp.eval ℓ (.bytesEq m n) x = (x.1 == x.2) := rfl

private theorem e2ePureOp_eval_u32Lit {ℓ : ℕ} (v : BitVec 32) (u : Unit) :
    E2EPureOp.eval ℓ (.u32Lit v) u = v := rfl

private theorem e2ePureOp_eval_u32ToNat {ℓ : ℕ} (v : BitVec 32) :
    E2EPureOp.eval ℓ .u32ToNat v = v.toNat := rfl

private theorem e2ePureOp_eval_u32Eq {ℓ : ℕ} (x : BitVec 32 × BitVec 32) :
    E2EPureOp.eval ℓ .u32Eq x = (x.1 == x.2) := rfl

private theorem e2ePureOp_eval_u32Lt {ℓ : ℕ} (x : BitVec 32 × BitVec 32) :
    E2EPureOp.eval ℓ .u32Lt x = decide (x.1 < x.2) := rfl

private theorem e2ePureOp_eval_u32Add {ℓ : ℕ} (x : BitVec 32 × BitVec 32) :
    E2EPureOp.eval ℓ .u32Add x = x.1 + x.2 := rfl

private theorem e2ePureOp_eval_u32Sub {ℓ : ℕ} (x : BitVec 32 × BitVec 32) :
    E2EPureOp.eval ℓ .u32Sub x = x.1 - x.2 := rfl

private theorem e2ePureOp_eval_u64Lit {ℓ : ℕ} (v : BitVec 64) (u : Unit) :
    E2EPureOp.eval ℓ (.u64Lit v) u = v := rfl

private theorem e2ePureOp_eval_u64Eq {ℓ : ℕ} (x : BitVec 64 × BitVec 64) :
    E2EPureOp.eval ℓ .u64Eq x = (x.1 == x.2) := rfl

private theorem e2ePureOp_eval_bv256Lit {ℓ : ℕ} (v : BitVec 256) (u : Unit) :
    E2EPureOp.eval ℓ (.bv256Lit v) u = v := rfl

theorem eval_spqrPrevGetExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (entries : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (tail : Expr (e2eOps ℓ P C K decT encT) Γ (B 35))
    (atIdx curCtr maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (ρ : Env Γ) (params : ChainParamsPB)
    (hlen : (entries.eval ρ).length ≤ 2201)
    (htail : tail.eval ρ = [])
    (hooo : maxOoo.eval ρ = params.maxOooKeysOrDefault) :
    match ({ data := encodePrevEntries (entries.eval ρ) } : KeyHistory).get
        (atIdx.eval ρ) (curCtr.eval ρ) params with
    | .error _ => (spqrPrevGetExpr entries tail atIdx curCtr maxOoo).eval ρ = none
    | .ok (prev', out) =>
      ∃ entries' : List (BitVec 32 × BitVec 256),
        prev' = { data := encodePrevEntries entries' } ∧
        entries'.length < (entries.eval ρ).length ∧
        out.length = 32 ∧
        (spqrPrevGetExpr entries tail atIdx curCtr maxOoo).eval ρ =
          some (entries', bytesToKey32 out) := by
  generalize hEs : entries.eval ρ = es at hlen ⊢
  generalize hAt : atIdx.eval ρ = atVal
  generalize hCtr : curCtr.eval ρ = ctrVal
  have hal : (({ data := encodePrevEntries es } : KeyHistory).data.length % KeyHistory.KEY_SIZE != 0) =
      false := by
    simp [KeyHistory.KEY_SIZE, length_encodePrevEntries]
  unfold KeyHistory.get
  rw [hal]
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  simp only [spqrPrevGetExpr, spqrPrevGetFuelExpr, Expr.eval, eval_e2ePureOp,
    e2ePureOp_eval_bytesEq, e2ePureOp_eval_bytesLit, e2ePureOp_eval_u32Lt,
    e2ePureOp_eval_u32Sub, e2ePureOp_eval_u32Lit, e2ePureOp_eval_u32Add, e2ePureOp_eval_u32Eq,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Env.get, hEs, htail, hAt, hCtr, hooo,
    beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.take_of_length_le hlen]
  have hovf_iff := u32_add_ovf_iff atVal params.maxOooKeysOrDefault
  by_cases hovf : atVal.toNat + params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32
  · have hovf_bv : 0xffffffff#32 - params.maxOooKeysOrDefault < atVal := hovf_iff.mpr hovf
    rw [ite_eq_left hovf]
    simp [hovf_bv]
  · have hovf_bv : ¬ (0xffffffff#32 - params.maxOooKeysOrDefault < atVal) :=
      fun h => hovf (hovf_iff.mp h)
    rw [ite_eq_right hovf]
    simp only [hovf_bv, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases htrim : atVal + params.maxOooKeysOrDefault < ctrVal
    · rw [ite_eq_left htrim]
      simp [htrim]
    · rw [ite_eq_right htrim]
      simp only [htrim, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hgloop, hbound⟩ := getLoop_encodePrevEntries es atVal params es.length 0 (Nat.sub_zero _)
      simp only [Nat.mul_zero, List.drop_zero] at hgloop hbound
      have hfold :
          (es.foldr (fun x (acc : ℕ × Option (ℕ × BitVec 256)) =>
            (acc.1 - 1, if (x.1 == atVal) = true then some (acc.1 - 1, x.2) else acc.2))
            (es.length, none)).2 = findPrevAt atVal es 0 :=
        foldr_idx_snd (fun k y acc => if y.1 == atVal then some (k, y.2) else acc) none es
      rw [hgloop, hfold]
      cases hfind : findPrevAt atVal es 0 with
      | none => rfl
      | some p =>
        rcases p with ⟨j, mkBv⟩
        have hj : j < es.length := hbound (j, mkBv) hfind
        have hlast_lt : es.length - 1 < es.length := by omega
        dsimp only
        rw [eval_listGetExpr (hlen := by simpa [Expr.eval, Env.get] using hlen)]
        simp only [Expr.eval, Env.get, hlast_lt, getElem?_pos]
        rw [eval_listSetExpr (hlen := by simpa [Expr.eval, Env.get] using hlen)]
        simp only [Expr.eval, Env.get]
        refine ⟨(es.set j es[es.length - 1]).take (es.length - 1),
          remove_encodePrevEntries es j hj params, ?_, ?_, ?_⟩
        · simp only [List.length_take, List.length_set]
          omega
        · simp [keyToBytes32]
        · rw [bytesToKey32_keyToBytes32]

/-! ## `KeyHistory.gc` -/

private def gcStepPure (horizon : BitVec 32)
    (s : ℕ × (ℕ × (ℕ → BitVec 32 × BitVec 256))) :
    ℕ × (ℕ × (ℕ → BitVec 32 × BitVec 256)) :=
  let (i, (curLen, tbl)) := s
  if i < curLen then
    if (tbl i).1 < horizon then
      (i, (curLen - 1, tblSet tbl i (tbl (curLen - 1))))
    else
      (i + 1, (curLen, tbl))
  else
    s

private theorem rangeMap_tblSet_swap {α : Type} (tbl : ℕ → α) (curLen i : ℕ) (hi : i < curLen) :
    (List.range' 0 (curLen - 1)).map (tblSet tbl i (tbl (curLen - 1))) =
      (((List.range' 0 curLen).map tbl).set i
        (((List.range' 0 curLen).map tbl)[curLen - 1]'(by
          simp only [List.length_map, List.length_range']
          omega))).take (curLen - 1) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 _
    simp only [List.length_map, List.length_range'] at hj1
    rw [List.getElem_map, List.getElem_range', List.getElem_take, List.getElem_set]
    simp only [Nat.zero_add, tblSet]
    by_cases hji : j = i
    · cases hji
      simp
    · simp [hji, Ne.symm hji]

private theorem foldr_gcSteps_eq {β : Type} (horizon : BitVec 32) :
    ∀ (ys : List β) (s : ℕ × (ℕ × (ℕ → BitVec 32 × BitVec 256))),
      ys.foldr (fun _ acc => gcStepPure horizon acc) s =
        (gcStepPure horizon)^[ys.length] s
  | [], _ => rfl
  | _ :: rest, s => by
    simp only [List.foldr_cons, List.length_cons, foldr_gcSteps_eq horizon rest s,
      Function.iterate_succ_apply']

private theorem gcLoop_iterate_gcStepPure (horizon : BitVec 32) (params : ChainParamsPB) :
    ∀ (steps : ℕ) (s : ℕ × (ℕ × (ℕ → BitVec 32 × BitVec 256))),
      s.2.1 - s.1 ≤ steps →
      ((gcStepPure horizon)^[steps] s).2.1 ≤ s.2.1 ∧
      KeyHistory.gcLoop { data := encodePrevEntries ((List.range' 0 s.2.1).map s.2.2) }
        (toBEBytes 4 horizon) params (36 * s.1) =
        .ok { data := encodePrevEntries
                ((List.range' 0 ((gcStepPure horizon)^[steps] s).2.1).map
                  ((gcStepPure horizon)^[steps] s).2.2) }
  | 0, ⟨i, curLen, tbl⟩, hrem => by
    dsimp only at hrem ⊢
    have hnlt : ¬ (36 * i < (encodePrevEntries ((List.range' 0 curLen).map tbl)).length) := by
      simp only [length_encodePrevEntries, List.length_map, List.length_range']
      omega
    refine ⟨le_refl _, ?_⟩
    rw [KeyHistory.gcLoop, dite_eq_right hnlt]
    rfl
  | steps + 1, ⟨i, curLen, tbl⟩, hrem => by
    dsimp only at hrem ⊢
    by_cases hlt : i < curLen
    · have hlt_bytes : 36 * i < (encodePrevEntries ((List.range' 0 curLen).map tbl)).length := by
        simp only [length_encodePrevEntries, List.length_map, List.length_range']
        omega
      have hnbounds : ¬ ((encodePrevEntries ((List.range' 0 curLen).map tbl)).length < 36 * i + 4) := by
        simp only [length_encodePrevEntries, List.length_map, List.length_range']
        omega
      have hslice_len : i < ((List.range' 0 curLen).map tbl).length := by
        simp only [List.length_map, List.length_range']
        exact hlt
      have htag : ((encodePrevEntries ((List.range' 0 curLen).map tbl)).drop (36 * i)).take 4 =
          toBEBytes 4 (tbl i).1 := by
        rw [encodePrevEntries_tag _ i hslice_len]
        simp
      have hblt : bytesLt (toBEBytes 4 (tbl i).1) (toBEBytes 4 horizon) =
          decide ((tbl i).1 < horizon) := by
        rw [bytesLt_toBEBytes4]
        exact decide_eq_decide.mpr BitVec.lt_def.symm
      rw [Function.iterate_succ_apply, KeyHistory.gcLoop, dite_eq_left hlt_bytes,
        ite_eq_right hnbounds]
      dsimp only [gcStepPure]
      simp only [hlt, ↓reduceIte, htag, hblt]
      by_cases hkey_lt : (tbl i).1 < horizon
      · simp only [hkey_lt, decide_true, ↓reduceIte]
        have hrem_eq := remove_encodePrevEntries ((List.range' 0 curLen).map tbl) i hslice_len params
        simp only [List.length_map, List.length_range'] at hrem_eq
        rw [hrem_eq, ← rangeMap_tblSet_swap tbl curLen i hlt]
        obtain ⟨ih_le, ih_eq⟩ := gcLoop_iterate_gcStepPure horizon params steps
          (i, (curLen - 1, tblSet tbl i (tbl (curLen - 1))))
          (show curLen - 1 - i ≤ steps by omega)
        exact ⟨Nat.le_trans ih_le (Nat.sub_le _ _), ih_eq⟩
      · simp only [hkey_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hstep : 36 * i + KeyHistory.KEY_SIZE = 36 * (i + 1) := by
          simp only [KeyHistory.KEY_SIZE]
          omega
        rw [hstep]
        exact gcLoop_iterate_gcStepPure horizon params steps (i + 1, (curLen, tbl))
          (show curLen - (i + 1) ≤ steps by omega)
    · have hfix : gcStepPure horizon (i, (curLen, tbl)) = (i, (curLen, tbl)) := by
        simp [gcStepPure, hlt]
      rw [Function.iterate_succ_apply, hfix]
      exact gcLoop_iterate_gcStepPure horizon params steps (i, (curLen, tbl))
        (show curLen - i ≤ steps by omega)

@[expose] def spqrPrevGcFuelExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (cap : ℕ)
    (entries : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (curKey maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.list spqrPrevEntryT)) :=
  .letE (.pair (.take (.nat cap) entries) (.pair curKey (.pair maxOoo trimSize)))
    (.letE (.len (.fst .v0))
      (.ite (.lt .v0 (.snd (.snd (.snd .v1))))
        (.some (.fst .v1))
        (.ite (e2ePureOp .u32Lt (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
          .none
          (.letE (e2ePureOp .u32Sub (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
            (.letE (.snd (.foldrB cap (.fst .v2)
                (.pair .v1 (.tconst (.pair (e2ePureOp (.u32Lit 0#32) .unit)
                  (e2ePureOp (.bv256Lit 0#256) .unit))))
                (.letE (.sub (.fst .v1) (.nat 1))
                  (.pair .v0 (.tset (.snd .v2) .v0 .v1)))))
              (.letE (.foldrB cap (.fst .v3)
                  (.pair (.nat 0) (.pair .v2 .v0))
                  (.ite (.lt (.fst .v1) (.fst (.snd .v1)))
                    (.ite (e2ePureOp .u32Lt
                        (.pair (.fst (.tget (.snd (.snd .v1)) (.fst .v1))) .v3))
                      (.letE (.sub (.fst (.snd .v1)) (.nat 1))
                        (.pair (.fst .v2)
                          (.pair .v0
                            (.tset (.snd (.snd .v2)) (.fst .v2)
                              (.tget (.snd (.snd .v2)) .v0)))))
                      (.pair (.add (.fst .v1) (.nat 1)) (.snd .v1)))
                    .v1))
                (.some (.snd (.foldrB cap (.fst .v4)
                  (.pair .v3 .nil)
                  (.letE (.sub (.fst .v1) (.nat 1))
                    (.pair .v0
                      (.ite (.lt .v0 (.fst (.snd .v3)))
                        (.cons (.tget (.snd (.snd .v3)) .v0) (.snd .v2))
                        (.snd .v2)))))))))))))

/-- Implements `KeyHistory.gc` on up to `4201` `(index, key)` entries. -/
@[expose] def spqrPrevGcExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (entries : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (curKey maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.list spqrPrevEntryT)) :=
  spqrPrevGcFuelExpr 4201 entries curKey maxOoo trimSize

theorem eval_spqrPrevGcExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (entries : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (curKey maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (ρ : Env Γ) (params : ChainParamsPB)
    (hlen : (entries.eval ρ).length ≤ 4201)
    (hooo : maxOoo.eval ρ = params.maxOooKeysOrDefault)
    (htrim : trimSize.eval ρ = params.trimSize) :
    match ({ data := encodePrevEntries (entries.eval ρ) } : KeyHistory).gc
        (curKey.eval ρ) params with
    | .error _ => (spqrPrevGcExpr entries curKey maxOoo trimSize).eval ρ = none
    | .ok prevGc =>
      ∃ entriesGc : List (BitVec 32 × BitVec 256),
        prevGc = { data := encodePrevEntries entriesGc } ∧
        entriesGc.length ≤ (entries.eval ρ).length ∧
        (spqrPrevGcExpr entries curKey maxOoo trimSize).eval ρ = some entriesGc := by
  generalize hEs : entries.eval ρ = es at hlen ⊢
  generalize hCur : curKey.eval ρ = curVal
  unfold KeyHistory.gc
  simp only [KeyHistory.KEY_SIZE, length_encodePrevEntries, spqrPrevGcExpr, spqrPrevGcFuelExpr,
    Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Lt, e2ePureOp_eval_u32Sub, e2ePureOp_eval_u32Lit,
    e2ePureOp_eval_bv256Lit, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Env.get, hEs, hCur, hooo, htrim, List.take_of_length_le hlen]
  by_cases hlt_trim : es.length < params.trimSize
  · have hnge : ¬ (36 * es.length ≥ params.trimSize * (4 + 32)) := by omega
    simp only [hnge, hlt_trim, decide_true, ↓reduceIte]
    exact ⟨es, rfl, le_refl _, rfl⟩
  · have hge : 36 * es.length ≥ params.trimSize * (4 + 32) := by omega
    simp only [hge, hlt_trim, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt_cur : curVal < params.maxOooKeysOrDefault
    · simp [hlt_cur]
    · simp only [hlt_cur, decide_false, Bool.false_eq_true, ↓reduceIte]
      let horizon := curVal - params.maxOooKeysOrDefault
      let d0 : BitVec 32 × BitVec 256 := (0#32, 0#256)
      let tbl0 := foldrIdx (fun k y acc => tblSet acc k y) 0 es (fun _ => d0)
      have hslice0 : (List.range' 0 es.length).map tbl0 = es := by
        apply List.ext_getElem
        · simp
        · intro j _ hj2
          simp only [List.getElem_map, List.getElem_range', Nat.zero_add]
          simpa [tbl0, hj2] using foldrIdx_loadTbl (fun _ => d0) es 0 j
      obtain ⟨hfin_le, hgc_ok⟩ := gcLoop_iterate_gcStepPure horizon params es.length
        (0, (es.length, tbl0)) (Nat.le_of_eq (Nat.sub_zero _))
      dsimp only at hfin_le hgc_ok
      rw [Nat.mul_zero, hslice0] at hgc_ok
      rw [hgc_ok]
      let sFin := (gcStepPure horizon)^[es.length] (0, (es.length, tbl0))
      refine ⟨(List.range' 0 sFin.2.1).map sFin.2.2, rfl, ?_, ?_⟩
      · simpa using hfin_le
      · simp only [decide_eq_true_eq]
        rw [show (es.foldr (fun x (acc : ℕ × (ℕ → BitVec 32 × BitVec 256)) =>
            (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j)) (es.length, fun _ => d0)).2 =
            tbl0 from foldr_idx_snd (fun k y acc => tblSet acc k y) (fun _ => d0) es]
        have hstep_eq :
            es.foldr (fun _ (acc : ℕ × (ℕ × (ℕ → BitVec 32 × BitVec 256))) =>
                gcStepPure horizon acc) (0, (es.length, tbl0)) = sFin :=
          foldr_gcSteps_eq horizon es (0, (es.length, tbl0))
        change some (es.foldr _ (es.length, [])).2 = some ((List.range' 0 sFin.2.1).map sFin.2.2)
        rw [show es.foldr
            (fun _ (acc : ℕ × (ℕ × (ℕ → BitVec 32 × BitVec 256))) =>
              if acc.1 < acc.2.1 then
                if (acc.2.2 acc.1).1 < curVal - params.maxOooKeysOrDefault then
                  (acc.1, (acc.2.1 - 1,
                    fun j => if j = acc.1 then acc.2.2 (acc.2.1 - 1) else acc.2.2 j))
                else (acc.1 + 1, acc.2)
              else acc)
            (0, (es.length, tbl0)) = sFin from hstep_eq]
        rw [foldr_idx_snd (step := fun k (_ : BitVec 32 × BitVec 256) acc =>
            if k < sFin.2.1 then sFin.2.2 k :: acc else acc),
          foldrIdx_rangeMap sFin.2.2 sFin.2.1 es 0 (by simpa using hfin_le), Nat.sub_zero]

/-! ## `keyAdvanceLoop` and `Chain.recvKey` -/

private theorem keyAdvanceLoop_err_of_last_ovf (hkdf : HkdfFn)
    (atIdx : BitVec 32) (params : ChainParamsPB)
    (hovf : (atIdx.toNat - 1) + params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32) :
    ∀ (rem : ℕ) (s : ChainEpochDirection),
      atIdx.toNat - s.ctr.toNat ≤ rem →
      s.ctr.toNat + 1 < atIdx.toNat →
      ∀ sOut, s.keyAdvanceLoop hkdf atIdx params ≠ .ok sOut
  | 0, s, hrem, hlt, _, _ => by omega
  | rem + 1, s, hrem, hlt, sOut, hok => by
    rw [ChainEpochDirection.keyAdvanceLoop, dite_eq_left hlt] at hok
    split at hok
    · cases hok
    · rename_i next' ctr' k hnk
      have hctr' : ctr'.toNat = s.ctr.toNat + 1 :=
        ChainEpochDirection.nextKeyInternal_ctr hkdf s.next next' s.ctr ctr' k hnk
      dsimp only at hok
      by_cases hc : ctr'.toNat + params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32
      · rw [ite_eq_left hc] at hok
        cases hok
      · rw [ite_eq_right hc] at hok
        have hlt' : ctr'.toNat + 1 < atIdx.toNat := by omega
        exact keyAdvanceLoop_err_of_last_ovf hkdf atIdx params hovf rem _
          (by dsimp only; omega) (by dsimp only; exact hlt') sOut hok

private theorem nextKeyInternal_spqrHkdf_ok (F : ShaCompress) (next : Bytes) (ctr : BitVec 32)
    (hnext : next.length = 32) (hctr : ctr.toNat < 4294967295) :
    ∃ next' mkBytes,
      ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) next ctr =
        .ok (next', ctr + 1#32, (ctr + 1#32, mkBytes)) ∧
      next'.length = 32 ∧
      mkBytes.length = 32 ∧
      (ctr + 1#32).toNat = ctr.toNat + 1 := by
  have hne32 : (next.length != 32) = false := by simp [hnext]
  unfold ChainEpochDirection.nextKeyInternal
  rw [hne32, u32_beq_max_false hctr]
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  let genr8r := spqrHkdfWith F (List.replicate 32 0#8) next
    (toBEBytes 4 (ctr + 1#32) ++ chainNextInfo) 64
  have hgen64 : genr8r.length = 64 := by simp [genr8r, spqrHkdfWith]
  refine ⟨genr8r.take 32, (genr8r.drop 32).take 32, rfl, ?_, ?_, ?_⟩
  · simp [hgen64]
  · simp [hgen64]
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

abbrev spqrCatchAccT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod .nat (.prod (.list spqrPrevEntryT) (.prod (B 32) U32))

@[expose] def spqrKeyAdvanceStep {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))} :
    Comp (e2eOps ℓ P C K decT encT) I
      (spqrCatchAccT ℓ :: .prod .nat .nat :: Γ) (spqrCatchAccT ℓ) :=
  .ite (.lt (.nat 0) (.fst .v0))
    (.bind (spqrChainNextKeyC I (.snd (.snd .v0)))
      (.caseOpt (.snd .v0)
        (.ret .v1)
        (.ret
          (.letE (.sub (.fst .v2) (.nat 1))
            (.pair .v0
              (.pair
                (.ite (.lt .v0 (.snd .v4))
                  (.cons (.snd .v1) (.fst (.snd .v3)))
                  (.fst (.snd .v3)))
                (.pair (.fst .v1) (.fst (.snd .v1)))))))))
    (.ret .v0)

@[expose] def spqrKeyAdvanceFuelComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (fuel revCap outCap : ℕ)
    (ctr0 : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (next0 : Expr (e2eOps ℓ P C K decT encT) Γ (B 32))
    (entries0 : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    Comp (e2eOps ℓ P C K decT encT) I Γ
      (.opt (.prod U32 (.prod (B 32) (.list spqrPrevEntryT)))) :=
  .bind (.ret (.pair (.pair ctr0 next0) (.pair entries0 (.pair atIdx maxOoo))))
    (.bind (.ret
        (.pair
          (.sub
            (.sub (e2ePureOp .u32ToNat (.fst (.snd (.snd .v0))))
                  (e2ePureOp .u32ToNat (.fst (.fst .v0))))
            (.nat 1))
          (e2ePureOp .u32ToNat (.snd (.snd (.snd .v0))))))
      (.ite (.lt (.nat 0) (.fst .v0))
        (.ite (.and
            (.eqN (e2ePureOp (.bytesLen 32) (.snd (.fst .v1))) (.nat 32))
            (.not (e2ePureOp .u32Lt
              (.pair
                (e2ePureOp .u32Sub
                  (.pair (e2ePureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd .v1)))))
                (e2ePureOp .u32Sub
                  (.pair (.fst (.snd (.snd .v1))) (e2ePureOp (.u32Lit 1#32) .unit)))))))
          (.bind
            (.iter fuel
              (.pair (.fst .v0) (.pair .nil (.pair (.snd (.fst .v1)) (.fst (.fst .v1)))))
              (spqrKeyAdvanceStep I))
            (.ret (.some
              (.pair (.snd (.snd (.snd .v0)))
                (.pair (.fst (.snd (.snd .v0)))
                  (.appendL outCap (.fst (.snd .v2))
                    (spqrListRevExpr revCap
                      (.pair (e2ePureOp (.u32Lit 0#32) .unit)
                        (e2ePureOp (.bv256Lit 0#256) .unit))
                      (.fst (.snd .v0)))))))))
          (.ret .none))
        (.ret (.some (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) (.fst (.snd .v1))))))))

/-- Simulates `ChainEpochDirection.keyAdvanceLoop` via `Comp.iter 25000`. -/
@[expose] def spqrKeyAdvanceComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ctr0 : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (next0 : Expr (e2eOps ℓ P C K decT encT) Γ (B 32))
    (entries0 : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    Comp (e2eOps ℓ P C K decT encT) I Γ
      (.opt (.prod U32 (.prod (B 32) (.list spqrPrevEntryT)))) :=
  spqrKeyAdvanceFuelComp I 25000 2000 4201 ctr0 next0 entries0 atIdx maxOoo

private def keyAdvanceStepFn {ℓ : ℕ} {ι : Type} {T : OracleSpec ι}
    (F : ShaCompress) (maxOooNat : ℕ)
    (acc : ℕ × (List (BitVec 32 × BitVec 256) × (Bytes × BitVec 32))) :
    OracleComp T (ℕ × (List (BitVec 32 × BitVec 256) × (Bytes × BitVec 32))) :=
  if decide (0 < acc.1) = true then
    match (spqrChainNextKeyRaw (ℓ := ℓ) F acc.2.2.1 acc.2.2.2).2 with
    | none => pure acc
    | some out =>
      pure (acc.1 - 1,
        (if decide (acc.1 - 1 < maxOooNat) = true then out.2 :: acc.2.1 else acc.2.1,
         (out.1, out.2.1)))
  else pure acc

private theorem iterM_keyAdvance_eq {ℓ : ℕ} {ι : Type} {T : OracleSpec ι}
    (F : ShaCompress) (atIdx : BitVec 32) (params : ChainParamsPB)
    (hovf : (atIdx.toNat - 1) + params.maxOooKeysOrDefault.toNat < 2 ^ 32) :
    let maxOooNat := params.maxOooKeysOrDefault.toNat
    ∀ (n rem : ℕ) (rev : List (BitVec 32 × BitVec 256)) (next : Bytes) (ctr : BitVec 32),
      rem ≤ n →
      rem = (atIdx.toNat - 1) - ctr.toNat →
      ctr.toNat < atIdx.toNat →
      next.length = 32 →
      ∃ rev1 next1 ctr1,
        iterM (keyAdvanceStepFn (ℓ := ℓ) (T := T) F maxOooNat) n
            (rem, (rev, (next, ctr))) =
          pure (0, (rev1, (next1, ctr1))) ∧
        rev1.length ≤ rev.length +
          ((atIdx.toNat - 1) - max ctr.toNat (atIdx.toNat - 1 - maxOooNat)) ∧
        next1.length = 32 ∧
        ∀ initBytes : Bytes,
          ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F)
            { ctr := ctr, next := next, prev := { data := initBytes ++ encodePrevEntries rev.reverse } }
            atIdx params =
          .ok { ctr := ctr1, next := next1,
                prev := { data := initBytes ++ encodePrevEntries rev1.reverse } } := by
  intro maxOooNat n
  induction n with
  | zero =>
    intro rem rev next ctr hrem_le hrem_eq hctr_lt hnext
    have hrem0 : rem = 0 := by omega
    subst hrem0
    have hctr_end : ¬ (ctr.toNat + 1 < atIdx.toNat) := by omega
    have hctr_max : ctr.toNat < 4294967295 := by
      have := atIdx.isLt
      omega
    refine ⟨rev, next, ctr, rfl, by omega, hnext, fun initBytes => ?_⟩
    rw [ChainEpochDirection.keyAdvanceLoop, dite_eq_right hctr_end]
    simp [u32_beq_max_false hctr_max]
  | succ n ih =>
    intro rem rev next ctr hrem_le hrem_eq hctr_lt hnext
    by_cases hpos : 0 < rem
    · have hlt1 : ctr.toNat + 1 < atIdx.toNat := by omega
      have hctr_max : ctr.toNat < 4294967295 := by
        have := atIdx.isLt
        omega
      obtain ⟨next', mkBytes, hnk, hnext'32, hmk32, hctr'_nat⟩ :=
        nextKeyInternal_spqrHkdf_ok F next ctr hnext hctr_max
      let ctr' := ctr + 1#32
      let rem' := rem - 1
      have hctr'_eq : ctr'.toNat = ctr.toNat + 1 := hctr'_nat
      let rev' :=
        if decide (rem' < maxOooNat) = true then (ctr', bytesToKey32 mkBytes) :: rev else rev
      have hstep :
          keyAdvanceStepFn (ℓ := ℓ) (T := T) F maxOooNat (rem, (rev, (next, ctr))) =
            pure (rem', (rev', (next', ctr'))) := by
        simp [keyAdvanceStepFn, spqrChainNextKeyRaw, hpos, hnk, ctr', rem', rev']
      rw [iterM, hstep, pure_bind]
      obtain ⟨rev1, next1, ctr1, ih_iter, ih_len, ih_next, ih_loop⟩ :=
        ih rem' rev' next' ctr' (by dsimp only [rem']; omega)
          (by dsimp only [rem']; omega) (by omega) hnext'32
      refine ⟨rev1, next1, ctr1, ih_iter, ?_, ih_next, fun initBytes => ?_⟩
      · dsimp only [rev', rem'] at ih_len
        rw [hctr'_eq] at ih_len
        by_cases hwin : rem - 1 < maxOooNat
        · simp only [hwin, decide_true, ↓reduceIte, List.length_cons] at ih_len
          omega
        · simp only [hwin, decide_false, Bool.false_eq_true, ↓reduceIte] at ih_len
          omega
      · rw [ChainEpochDirection.keyAdvanceLoop, dite_eq_left hlt1]
        dsimp only
        rw [hnk]
        dsimp only
        change (let maxOoo := params.maxOooKeysOrDefault
          if ctr'.toNat + maxOoo.toNat ≥ 2 ^ 32 then _ else _) = _
        dsimp only
        rw [ite_eq_right (show ¬ (ctr'.toNat + params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32) by
          change ¬ (ctr'.toNat + maxOooNat ≥ 2 ^ 32)
          omega)]
        have hwin_iff : (rem' < maxOooNat) ↔ (ctr' + params.maxOooKeysOrDefault ≥ atIdx) := by
          simp only [ge_iff_le, BitVec.le_def, BitVec.toNat_add, rem', maxOooNat, hctr'_eq]
          omega
        by_cases hwin : rem' < maxOooNat
        · have hge : ctr' + params.maxOooKeysOrDefault ≥ atIdx := hwin_iff.mp hwin
          have hrev' : rev' = (ctr', bytesToKey32 mkBytes) :: rev := by
            simp [rev', hwin]
          have hadd_data :
              ({ data := initBytes ++ encodePrevEntries rev.reverse } : KeyHistory).add
                (ctr', mkBytes) params =
              { data := initBytes ++ encodePrevEntries rev'.reverse } := by
            simp only [KeyHistory.add, hrev', List.reverse_cons, encodePrevEntries_append,
              encodePrevEntries_cons, encodePrevEntries_nil, List.append_nil, prevEntryBytes,
              keyToBytes32_bytesToKey32 mkBytes hmk32, List.append_assoc]
          rw [ite_eq_left hge, hadd_data]
          exact ih_loop initBytes
        · have hnge : ¬ (ctr' + params.maxOooKeysOrDefault ≥ atIdx) :=
            fun hg => hwin (hwin_iff.mpr hg)
          have hrev' : rev' = rev := by simp [rev', hwin]
          rw [ite_eq_right hnge, ← hrev']
          exact ih_loop initBytes
    · have hstep : keyAdvanceStepFn (ℓ := ℓ) (T := T) F maxOooNat (rem, (rev, (next, ctr))) =
          pure (rem, (rev, (next, ctr))) := by
        simp [keyAdvanceStepFn, hpos]
      rw [iterM, hstep, pure_bind]
      exact ih rem rev next ctr (by omega) hrem_eq hctr_lt hnext

theorem eval_spqrKeyAdvanceComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ctr0 : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (next0 : Expr (e2eOps ℓ P C K decT encT) Γ (B 32))
    (entries0 : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (ρ : Env Γ) (params : ChainParamsPB)
    (hent : (entries0.eval ρ).length ≤ 2201)
    (hctr_lt : (ctr0.eval ρ).toNat < (atIdx.eval ρ).toNat)
    (hjump : (atIdx.eval ρ).toNat - (ctr0.eval ρ).toNat ≤ 25000)
    (hooo_eq : maxOoo.eval ρ = params.maxOooKeysOrDefault)
    (hooo_le : params.maxOooKeysOrDefault.toNat ≤ 2000) :
    match ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith C.F)
        { ctr := ctr0.eval ρ, next := next0.eval ρ,
          prev := { data := encodePrevEntries (entries0.eval ρ) } }
        (atIdx.eval ρ) params with
    | .error _ => (spqrKeyAdvanceComp I ctr0 next0 entries0 atIdx maxOoo).eval ρ = pure none
    | .ok s1 =>
      ∃ entries1 : List (BitVec 32 × BitVec 256),
        s1.prev = { data := encodePrevEntries entries1 } ∧
        entries1.length ≤ 4201 ∧
        (spqrKeyAdvanceComp I ctr0 next0 entries0 atIdx maxOoo).eval ρ =
          pure (some (s1.ctr, (s1.next, entries1))) := by
  generalize hCtr0 : ctr0.eval ρ = ctrVal at hctr_lt hjump ⊢
  generalize hNext0 : next0.eval ρ = nextVal
  generalize hEs0 : entries0.eval ρ = es0 at hent ⊢
  generalize hAt : atIdx.eval ρ = atVal at hctr_lt hjump ⊢
  simp only [spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp, Comp.eval, Expr.eval, eval_e2ePureOp,
    e2ePureOp_eval_u32ToNat, e2ePureOp_eval_bytesLen, e2ePureOp_eval_u32Lt,
    e2ePureOp_eval_u32Sub, e2ePureOp_eval_u32Lit, Expr.v0, Expr.v1, Expr.v2, Env.get, hCtr0, hNext0,
    hEs0, hAt, hooo_eq, pure_bind]
  by_cases hpos : 0 < atVal.toNat - ctrVal.toNat - 1
  · have hlt1 : ctrVal.toNat + 1 < atVal.toNat := by omega
    have hat_sub1 : (atVal - 1#32).toNat = atVal.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (show (1#32 : BitVec 32) ≤ atVal by
        simp only [BitVec.le_def, BitVec.toNat_ofNat]
        omega)]
      rfl
    simp only [hpos, decide_true, ↓reduceIte]
    by_cases hlen32 : nextVal.length = 32
    · have hovf_iff := u32_add_ovf_iff (atVal - 1#32) params.maxOooKeysOrDefault
      rw [hat_sub1] at hovf_iff
      by_cases hovf : (atVal.toNat - 1) + params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32
      · simp only [hlen32, hovf_iff.mpr hovf, decide_true, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        cases hloop : ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith C.F)
            { ctr := ctrVal, next := nextVal, prev := { data := encodePrevEntries es0 } }
            atVal params with
        | error _ => trivial
        | ok sOut =>
          exact absurd hloop (keyAdvanceLoop_err_of_last_ovf (spqrHkdfWith C.F) atVal params hovf
            (atVal.toNat - ctrVal.toNat) _ (le_refl _) hlt1 sOut)
      · have hovf_bv : ¬ (0xffffffff#32 - params.maxOooKeysOrDefault < atVal - 1#32) :=
          fun h => hovf (hovf_iff.mp h)
        simp only [hlen32, hovf_bv, decide_true, decide_false, Bool.not_false, Bool.and_self,
          ↓reduceIte]
        obtain ⟨rev1, next1, ctr1, hiter_eq, hrev_len, _, hloop_ok⟩ :=
          iterM_keyAdvance_eq (ℓ := ℓ) (T := T) C.F atVal params (by omega)
            25000 (atVal.toNat - ctrVal.toNat - 1) [] nextVal ctrVal
            (by omega) (by omega) hctr_lt hlen32
        have hstep_congr :
            (fun acc : (spqrCatchAccT ℓ).denote =>
              (spqrKeyAdvanceStep (Pt := Pt) (P := P) (C := C) (K := K)
                (decT := decT) (encT := encT) I).eval
                (Env.cons (t := spqrCatchAccT ℓ) acc
                  (Env.cons (t := .prod .nat .nat)
                    (atVal.toNat - ctrVal.toNat - 1, params.maxOooKeysOrDefault.toNat)
                    (Env.cons (t := .prod (.prod U32 (B 32))
                        (.prod (.list spqrPrevEntryT) (.prod U32 U32)))
                      ((ctrVal, nextVal), (es0, (atVal, params.maxOooKeysOrDefault))) ρ)))) =
            keyAdvanceStepFn (ℓ := ℓ) (T := T) C.F params.maxOooKeysOrDefault.toNat := by
          funext acc
          dsimp only [spqrKeyAdvanceStep, keyAdvanceStepFn]
          by_cases ha : 0 < acc.1
          · simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Env.get,
              ha, decide_true, ↓reduceIte, eval_spqrChainNextKeyC,
              spqrChainNextKeyEval_take32_lossless, pure_bind]
            cases (spqrChainNextKeyRaw (ℓ := ℓ) C.F acc.2.2.1 acc.2.2.2).2 with
            | none => rfl
            | some _ => rfl
          · simp [Comp.eval, Expr.eval, Expr.v0, Env.get, ha]
        have hloop_inst := hloop_ok (encodePrevEntries es0)
        simp only [List.reverse_nil, encodePrevEntries_nil, List.append_nil,
          ← encodePrevEntries_append] at hloop_inst
        rw [hloop_inst, hstep_congr, hiter_eq, pure_bind]
        have hrev_cap : rev1.length ≤ 2000 := by
          simp only [List.length_nil, Nat.zero_add] at hrev_len
          omega
        have happ_len : (es0 ++ rev1.reverse).length ≤ 4201 := by
          rw [List.length_append, List.length_reverse]
          omega
        refine ⟨es0 ++ rev1.reverse, rfl, happ_len, ?_⟩
        rw [eval_spqrListRevExpr (hlen := by simpa [Expr.eval, Env.get] using hrev_cap)]
        simp only [Expr.eval, Env.get, List.take_of_length_le happ_len]
    · simp only [hlen32, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hnk_err : ChainEpochDirection.nextKeyInternal (spqrHkdfWith C.F) nextVal ctrVal =
          .error .nextKeyBadLen := by
        unfold ChainEpochDirection.nextKeyInternal
        simp [bne_iff_ne.mpr hlen32]
      rw [ChainEpochDirection.keyAdvanceLoop, dite_eq_left hlt1]
      dsimp only
      rw [hnk_err]
      trivial
  · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hctr_max : ctrVal.toNat < 4294967295 := by
      have := atVal.isLt
      omega
    have hnlt1 : ¬ (ctrVal.toNat + 1 < atVal.toNat) := by omega
    rw [ChainEpochDirection.keyAdvanceLoop, dite_eq_right hnlt1]
    simp only [u32_beq_max_false hctr_max, Bool.false_eq_true, ↓reduceIte]
    exact ⟨es0, rfl, by omega, rfl⟩

@[expose] def spqrDirKeyFwdComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ctr0 : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (next0 : Expr (e2eOps ℓ P C K decT encT) Γ (B 32))
    (entriesInit : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    Comp (e2eOps ℓ P C K decT encT) I Γ (.opt (.prod spqrDirT BV256)) :=
  .bind (.ret (.pair (.pair ctr0 next0) (.pair entriesInit (.pair atIdx (.pair maxOoo trimSize)))))
    (.bind
      (spqrKeyAdvanceComp I
        (.fst (.fst .v0))
        (.snd (.fst .v0))
        (.fst (.snd .v0))
        (.fst (.snd (.snd .v0)))
        (.fst (.snd (.snd (.snd .v0)))))
      (.caseOpt .v0
        (.ret .none)
        (.caseOpt
          (spqrPrevGcExpr
            (.snd (.snd .v0))
            (.fst .v0)
            (.fst (.snd (.snd (.snd .v2))))
            (.snd (.snd (.snd (.snd .v2)))))
          (.ret .none)
          (.bind (spqrChainNextKeyC I (.pair (.fst (.snd .v1)) (.fst .v1)))
            (.caseOpt (.snd .v0)
              (.ret .none)
              (.ret (.some (.pair
                (.pair (.fst (.snd .v0))
                  (.pair (.fst .v0)
                    (.pair .v2 (e2ePureOp (.bytesLit 35 []) .unit))))
                (.snd (.snd .v0))))))))))

theorem comp_eval_ret {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    (e : Expr O Γ a) (ρ : Env Γ) :
    (Comp.ret (I := I) e).eval ρ = pure (e.eval ρ) := rfl

theorem comp_eval_bind {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = (c.eval ρ) >>= fun x => k.eval (Env.cons x ρ) := rfl

theorem comp_eval_bind_ret {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.bind (.ret e) k).eval ρ = k.eval (Env.cons (e.eval ρ) ρ) := by
  simp only [Comp.eval, pure_bind]

theorem comp_eval_bind_pure {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (v : a.denote)
    (hc : c.eval ρ = pure v) :
    (Comp.bind c k).eval ρ = k.eval (Env.cons v ρ) := by
  rw [comp_eval_bind, hc, pure_bind]

theorem comp_eval_ite {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    (c : Expr O Γ .bool) (t f : Comp O I Γ a) (ρ : Env Γ) :
    (Comp.ite c t f).eval ρ = if c.eval ρ then t.eval ρ else f.eval ρ := rfl

theorem comp_eval_ite_true {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    (c : Expr O Γ .bool) (t f : Comp O I Γ a) (ρ : Env Γ) (hc : c.eval ρ = true) :
    (Comp.ite c t f).eval ρ = t.eval ρ := by
  simp only [Comp.eval, hc, ↓reduceIte]

theorem comp_eval_ite_false {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    (c : Expr O Γ .bool) (t f : Comp O I Γ a) (ρ : Env Γ) (hc : c.eval ρ = false) :
    (Comp.ite c t f).eval ρ = f.eval ρ := by
  simp only [Comp.eval, hc, Bool.false_eq_true, ↓reduceIte]

theorem comp_eval_caseOpt {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (e : Expr O Γ (.opt a)) (n : Comp O I Γ b) (s : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.caseOpt e n s).eval ρ =
      match e.eval ρ with
      | none => n.eval ρ
      | some v => s.eval (Env.cons v ρ) := by
  simp only [Comp.eval]
  cases e.eval ρ <;> rfl

theorem comp_eval_caseOpt_none {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (e : Expr O Γ (.opt a)) (n : Comp O I Γ b) (s : Comp O I (a :: Γ) b) (ρ : Env Γ)
    (he : e.eval ρ = none) :
    (Comp.caseOpt e n s).eval ρ = n.eval ρ := by
  simp only [Comp.eval, he]

theorem comp_eval_caseOpt_some {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (e : Expr O Γ (.opt a)) (n : Comp O I Γ b) (s : Comp O I (a :: Γ) b) (ρ : Env Γ)
    {v : a.denote} (he : e.eval ρ = some v) :
    (Comp.caseOpt e n s).eval ρ = s.eval (Env.cons v ρ) := by
  simp only [Comp.eval, he]

/-- Simulates `ChainEpochDirection.key` on `(recvDir, atIdx, params)`. -/
@[expose] def spqrDirKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (recvDir : Expr (e2eOps ℓ P C K decT encT) Γ spqrDirT)
    (atIdx maxJump maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    Comp (e2eOps ℓ P C K decT encT) I Γ (.opt (.prod spqrDirT BV256)) :=
  .bind (.ret (.pair recvDir (.pair atIdx (.pair maxJump (.pair maxOoo trimSize)))))
    (.ite (e2ePureOp .u32Lt (.pair (.fst (.snd .v0)) (.fst (.fst .v0))))
      (.caseOpt
        (spqrPrevGetExpr
          (.fst (.snd (.snd (.fst .v0))))
          (.snd (.snd (.snd (.fst .v0))))
          (.fst (.snd .v0))
          (.fst (.fst .v0))
          (.fst (.snd (.snd (.snd .v0)))))
        (.ret .none)
        (.ret (.some (.pair
          (.pair (.fst (.fst .v1))
            (.pair (.fst (.snd (.fst .v1)))
              (.pair (.fst .v0) (e2ePureOp (.bytesLit 35 []) .unit))))
          (.snd .v0)))))
      (.ite (e2ePureOp .u32Eq (.pair (.fst (.snd .v0)) (.fst (.fst .v0))))
        (.ret .none)
        (.ite (e2ePureOp .u32Lt
            (.pair (.fst (.snd (.snd .v0)))
              (e2ePureOp .u32Sub (.pair (.fst (.snd .v0)) (.fst (.fst .v0))))))
          (.ret .none)
          (.ite (e2ePureOp .u32Lt
              (.pair
                (e2ePureOp .u32Sub
                  (.pair (e2ePureOp (.u32Lit 0xffffffff#32) .unit)
                    (.fst (.snd (.snd (.snd .v0))))))
                (.fst (.fst .v0))))
            (.ret .none)
            (spqrDirKeyFwdComp I
              (.fst (.fst .v0))
              (.fst (.snd (.fst .v0)))
              (.ite (e2ePureOp .u32Lt
                  (.pair
                    (e2ePureOp .u32Add
                      (.pair (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0))))))
                    (.fst (.snd .v0))))
                .nil
                (.fst (.snd (.snd (.fst .v0)))))
              (.fst (.snd .v0))
              (.fst (.snd (.snd (.snd .v0))))
              (.snd (.snd (.snd (.snd .v0)))))))))

theorem eval_spqrDirKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (recvDir : Expr (e2eOps ℓ P C K decT encT) Γ spqrDirT)
    (atIdx maxJump maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (ρ : Env Γ) (d : ChainEpochDirection) (params : ChainParamsPB)
    (hnext64 : d.next.length ≤ 64)
    (hprev_le : d.prev.data.length ≤ 79236)
    (hprev_mod : d.prev.data.length % 36 = 0)
    (hd : recvDir.eval ρ = spqrDirToV (ℓ := ℓ) d.intoPb)
    (hmj : maxJump.eval ρ = params.maxJumpOrDefault)
    (hmj_le : params.maxJumpOrDefault.toNat ≤ 25000)
    (hooo : maxOoo.eval ρ = params.maxOooKeysOrDefault)
    (hooo_le : params.maxOooKeysOrDefault.toNat ≤ 2000)
    (htrim : trimSize.eval ρ = params.trimSize) :
    match d.key (spqrHkdfWith C.F) (atIdx.eval ρ) params with
    | .error _ => (spqrDirKeyComp I recvDir atIdx maxJump maxOoo trimSize).eval ρ = pure none
    | .ok (d', out) =>
      ∃ entriesOut : List (BitVec 32 × BitVec 256),
        d'.prev = { data := encodePrevEntries entriesOut } ∧
        d'.next.length ≤ 64 ∧
        out.length = 32 ∧
        (spqrDirKeyComp I recvDir atIdx maxJump maxOoo trimSize).eval ρ =
          pure (some ((d'.ctr, (d'.next, (entriesOut, []))), bytesToKey32 out)) := by
  obtain ⟨es, hsplit, hent_div, henc_es⟩ :=
    splitSpqrPrev_of_mod36 (fuel := 2201) (bs := d.prev.data) (by omega) hprev_mod
  have hes_le : es.length ≤ 2201 := by omega
  have hd_prev : d.prev = { data := encodePrevEntries es } := by
    rcases hp : d.prev with ⟨pdata⟩
    rw [show encodePrevEntries es = pdata by simpa [hp] using henc_es]
  have hd_val : spqrDirToV (ℓ := ℓ) d.intoPb = (d.ctr, (d.next, (es, []))) :=
    spqrDirToV_eq d.intoPb hnext64 hsplit
  generalize hAt : atIdx.eval ρ = idxVal
  set lhs := (spqrDirKeyComp I recvDir atIdx maxJump maxOoo trimSize).eval ρ with hlhs
  unfold spqrDirKeyComp at hlhs
  rw [comp_eval_bind_ret] at hlhs
  let argsVal : (spqrDirT.prod (U32.prod (U32.prod (U32.prod .nat)))).denote :=
    ((d.ctr, (d.next, (es, ([] : Bytes)))),
     (idxVal, (params.maxJumpOrDefault, (params.maxOooKeysOrDefault, params.trimSize))))
  conv_rhs at hlhs =>
    arg 2
    arg 1
    simp only [Expr.eval, hd, hd_val, hAt, hmj, hooo, htrim]
  unfold ChainEpochDirection.key
  by_cases hlt : idxVal < d.ctr
  · rw [ite_eq_left hlt, hd_prev]
    rw [comp_eval_ite_true _ _ _ _ (by
      simp [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Lt, Expr.v0, Env.get, hlt])] at hlhs
    have hget := eval_spqrPrevGetExpr (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT)
      (.fst (.snd (.snd (.fst .v0)))) (.snd (.snd (.snd (.fst .v0))))
      (.fst (.snd .v0)) (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0))))
      (Env.cons (t := .prod spqrDirT (.prod U32 (.prod U32 (.prod U32 .nat)))) argsVal ρ) params
      (by simpa [argsVal, Expr.eval, Expr.v0, Env.get] using hes_le) rfl rfl
    dsimp only [argsVal, Expr.eval, Expr.v0] at hget
    simp only [Env.get] at hget
    dsimp only [Expr.v0] at hlhs
    cases hg : ({ data := encodePrevEntries es } : KeyHistory).get idxVal d.ctr params with
    | error _ =>
      rw [hg] at hget
      rw [comp_eval_caseOpt_none _ _ _ _ hget, comp_eval_ret] at hlhs
      exact hlhs
    | ok gOut =>
      rcases gOut with ⟨prev', out⟩
      rw [hg] at hget
      obtain ⟨entries', hprev'_eq, _, hout32, hget_eval⟩ := hget
      rw [comp_eval_caseOpt_some _ _ _ _ hget_eval, comp_eval_ret] at hlhs
      exact ⟨entries', hprev'_eq, hnext64, hout32, hlhs⟩
  · rw [ite_eq_right hlt]
    rw [comp_eval_ite_false _ _ _ _ (by
      simp [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Lt, Expr.v0, Env.get, hlt])] at hlhs
    by_cases heq : (idxVal == d.ctr) = true
    · rw [ite_eq_left heq]
      rw [comp_eval_ite_true _ _ _ _ (by
        simp [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Eq, Expr.v0, Env.get, heq]),
        comp_eval_ret] at hlhs
      exact hlhs
    · rw [ite_eq_right heq]
      rw [comp_eval_ite_false _ _ _ _ (by
        simp [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Eq, Expr.v0, Env.get,
          Bool.eq_false_iff.mpr heq])] at hlhs
      have hne_ctr : idxVal ≠ d.ctr := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heq)
      have hctr_lt_idx : d.ctr.toNat < idxVal.toNat := by
        have hnot : ¬ (idxVal.toNat < d.ctr.toNat) := fun h => hlt (BitVec.lt_def.mpr h)
        have hne_n : idxVal.toNat ≠ d.ctr.toNat := fun h => hne_ctr (BitVec.eq_of_toNat_eq h)
        omega
      by_cases hjump : idxVal - d.ctr > params.maxJumpOrDefault
      · rw [ite_eq_left hjump]
        rw [comp_eval_ite_true _ _ _ _ (by
          simp [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Lt, e2ePureOp_eval_u32Sub,
            Expr.v0, Env.get, gt_iff_lt.mp hjump]), comp_eval_ret] at hlhs
        exact hlhs
      · rw [ite_eq_right hjump]
        have hjump' : ¬ (params.maxJumpOrDefault < idxVal - d.ctr) := hjump
        rw [comp_eval_ite_false _ _ _ _ (by
          simp [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Lt, e2ePureOp_eval_u32Sub,
            Expr.v0, Env.get, hjump'])] at hlhs
        have hdiff_le : idxVal.toNat - d.ctr.toNat ≤ 25000 := by
          have hsub : (idxVal - d.ctr).toNat = idxVal.toNat - d.ctr.toNat :=
            BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega)
          simp only [BitVec.lt_def, hsub] at hjump'
          omega
        have hovf_iff := u32_add_ovf_iff d.ctr params.maxOooKeysOrDefault
        by_cases hovf : d.ctr.toNat + params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32
        · rw [ite_eq_left hovf]
          rw [comp_eval_ite_true _ _ _ _ (by
            simp [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Lt, e2ePureOp_eval_u32Sub,
              e2ePureOp_eval_u32Lit, Expr.v0, Env.get, hovf_iff.mpr hovf]), comp_eval_ret] at hlhs
          exact hlhs
        · rw [ite_eq_right hovf]
          have hovf_bv : ¬ (0xffffffff#32 - params.maxOooKeysOrDefault < d.ctr) :=
            fun h => hovf (hovf_iff.mp h)
          rw [comp_eval_ite_false _ _ _ _ (by
            simp [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Lt, e2ePureOp_eval_u32Sub,
              e2ePureOp_eval_u32Lit, Expr.v0, Env.get, hovf_bv])] at hlhs
          let esInit := if idxVal > d.ctr + params.maxOooKeysOrDefault then [] else es
          have hself0_eq :
              (if idxVal > d.ctr + params.maxOooKeysOrDefault then
                 { d with prev := d.prev.clear }
               else d) =
              { ctr := d.ctr, next := d.next, prev := { data := encodePrevEntries esInit } } := by
            dsimp only [esInit]
            by_cases hc : idxVal > d.ctr + params.maxOooKeysOrDefault
            · simp [hc, KeyHistory.clear]
            · rw [ite_eq_right hc, ite_eq_right hc]
              cases d
              dsimp only at hd_prev ⊢
              subst hd_prev
              rfl
          rw [hself0_eq]
          dsimp +zetaHave only
          unfold spqrDirKeyFwdComp at hlhs
          rw [comp_eval_bind_ret] at hlhs
          let fwdVal : ((U32.prod (B 32)).prod
              ((Ty.list spqrPrevEntryT).prod (U32.prod (U32.prod .nat)))).denote :=
            ((d.ctr, d.next),
             (esInit, (idxVal, (params.maxOooKeysOrDefault, params.trimSize))))
          conv_rhs at hlhs =>
            arg 2
            arg 1
            simp only [esInit, gt_iff_lt, Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Lt,
              e2ePureOp_eval_u32Add, Expr.v0, Env.get, decide_eq_true_eq]
          have hesInit_le : esInit.length ≤ 2201 := by
            dsimp only [esInit]
            split_ifs
            · exact Nat.zero_le _
            · exact hes_le
          let ρFwd := Env.cons (t := .prod (.prod U32 (B 32))
              (.prod (.list spqrPrevEntryT) (.prod U32 (.prod U32 .nat)))) fwdVal
            (Env.cons (t := .prod spqrDirT (.prod U32 (.prod U32 (.prod U32 .nat)))) argsVal ρ)
          have hadv := eval_spqrKeyAdvanceComp (Pt := Pt) (P := P) (C := C) (K := K)
            (decT := decT) (encT := encT) I
            (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0))
            (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))
            ρFwd params
            (by simpa [ρFwd, fwdVal, Expr.eval, Expr.v0, Env.get] using hesInit_le)
            (by simpa [ρFwd, fwdVal, Expr.eval, Expr.v0, Env.get] using hctr_lt_idx)
            (by simpa [ρFwd, fwdVal, Expr.eval, Expr.v0, Env.get] using hdiff_le)
            rfl hooo_le
          dsimp only [ρFwd, fwdVal, argsVal, esInit, gt_iff_lt, Expr.eval, Expr.v0] at hadv
          simp only [Env.get] at hadv
          dsimp only [Expr.v0] at hlhs
          cases hloop : ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith C.F)
              { ctr := d.ctr
                next := d.next
                prev := { data := encodePrevEntries esInit } }
              idxVal params with
          | error _ =>
            rw [hloop] at hadv
            dsimp only [Bind.bind, Except.bind]
            rw [comp_eval_bind_pure _ _ _ _ hadv, comp_eval_caseOpt_none _ _ _ _ rfl,
              comp_eval_ret] at hlhs
            exact hlhs
          | ok s1 =>
            rw [hloop] at hadv
            obtain ⟨entries1, hs1_prev, hent1_le, hadv_eval⟩ := hadv
            dsimp only [Bind.bind, Except.bind]
            rw [hs1_prev]
            rw [comp_eval_bind_pure _ _ _ _ hadv_eval, comp_eval_caseOpt_some _ _ _ _ rfl] at hlhs
            let ρAdv := Env.cons (t := .prod U32 (.prod (B 32) (.list spqrPrevEntryT)))
              (s1.ctr, (s1.next, entries1))
              (Env.cons (t := .opt (.prod U32 (.prod (B 32) (.list spqrPrevEntryT))))
                (some (s1.ctr, (s1.next, entries1))) ρFwd)
            have hgc := eval_spqrPrevGcExpr (Pt := Pt) (P := P) (C := C) (K := K)
              (decT := decT) (encT := encT)
              (.snd (.snd .v0)) (.fst .v0)
              (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2))))
              ρAdv params
              (by simpa [ρAdv, Expr.eval, Expr.v0, Env.get] using hent1_le) rfl rfl
            dsimp only [ρAdv, ρFwd, fwdVal, argsVal, esInit, gt_iff_lt, Expr.eval, Expr.v0] at hgc
            simp only [Env.get] at hgc
            cases hgc_res : ({ data := encodePrevEntries entries1 } : KeyHistory).gc s1.ctr params with
            | error _ =>
              rw [hgc_res] at hgc
              dsimp only [ChainResult.ofPanic, Bind.bind, Except.bind]
              rw [comp_eval_caseOpt_none _ _ _ _ hgc, comp_eval_ret] at hlhs
              exact hlhs
            | ok prevGc =>
              rw [hgc_res] at hgc
              obtain ⟨entriesGc, hgc_eq, _, hgc_eval⟩ := hgc
              dsimp only [ChainResult.ofPanic, Bind.bind, Except.bind]
              rw [comp_eval_caseOpt_some _ _ _ _ hgc_eval, comp_eval_bind,
                eval_spqrChainNextKeyC] at hlhs
              dsimp only [Expr.eval, Expr.v1] at hlhs
              simp only [Env.get] at hlhs
              rw [spqrChainNextKeyEval_take32_lossless] at hlhs
              dsimp only [spqrChainNextKeyRaw] at hlhs
              cases hnk : ChainEpochDirection.nextKeyInternal (spqrHkdfWith C.F) s1.next s1.ctr with
              | error _ =>
                rw [hnk, pure_bind, comp_eval_caseOpt] at hlhs
                exact hlhs
              | ok nkOut =>
                rcases nkOut with ⟨next2, ctr2, kIdx, outKey⟩
                obtain ⟨_, rfl, hnext2_32, hout32⟩ := nextKeyInternal_spqrHkdf_props C.F hnk
                rw [hnk, pure_bind, comp_eval_caseOpt] at hlhs
                exact ⟨entriesGc, hgc_eq, Nat.le_trans (le_of_eq hnext2_32) (by decide),
                  hout32, hlhs⟩

/-- Simulates `Chain.recvKey` on `(ch, epoch, index)`. -/
@[expose] def spqrChainRecvKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ch : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epoch : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (index : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    Comp (e2eOps ℓ P C K decT encT) I Γ (.opt (.prod spqrChainT (.opt BV256))) :=
  .bind (.ret (.pair ch (.pair epoch index)))
    (.ite (.and
        (e2ePureOp .u64Eq (.pair (.fst (.snd .v0)) (e2ePureOp (.u64Lit 0#64) .unit)))
        (e2ePureOp .u32Eq (.pair (.snd (.snd .v0)) (e2ePureOp (.u32Lit 0#32) .unit))))
      (.ret (.some (.pair (.fst .v0) .none)))
      (.caseOpt
        (spqrEpochIdxExpr
          (.fst (.snd (.fst .v0)))
          (.len (.fst (.snd (.snd (.fst .v0)))))
          (.fst (.snd .v0)))
        (.ret .none)
        (.caseOpt (listGetExpr 4 .v0 (.fst (.snd (.snd (.fst .v1)))))
          (.ret .none)
          (.caseOpt (.snd .v0)
            (.ret .none)
            (.caseOpt (.snd (.snd (.snd (.snd (.snd (.fst .v3))))))
              (.ret .none)
              (.bind (.ret
                  (.letE
                    (.ite (e2ePureOp .u32Lt
                        (.pair (e2ePureOp (.u32Lit 0#32) .unit) (.snd .v0)))
                      (.snd .v0)
                      (e2ePureOp (.u32Lit 2000#32) .unit))
                    (.pair
                      (.ite (e2ePureOp .u32Lt
                          (.pair (e2ePureOp (.u32Lit 0#32) .unit) (.fst .v1)))
                        (.fst .v1)
                        (e2ePureOp (.u32Lit 25000#32) .unit))
                      (.pair .v0
                        (.add (.divK 10 (.mulK 11 (e2ePureOp .u32ToNat .v0))) (.nat 1))))))
                (.bind
                  (spqrDirKeyComp I .v2
                    (.snd (.snd .v5))
                    (.fst .v0)
                    (.fst (.snd .v0))
                    (.snd (.snd .v0)))
                  (.caseOpt .v0
                    (.ret .none)
                    (.ret (.some (.pair
                      (.pair (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                        (.pair (.fst (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                          (.pair
                            (listSetExpr 4 .v6
                              (.pair (.fst .v5) (.some (.fst .v0)))
                              (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
                            (.snd (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
                      (.some (.snd .v0)))))))))))))

theorem queries_spqrChainRecvKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (ch : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epoch : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (index : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    (spqrChainRecvKeyComp I ch epoch index).queries w ws = 0 := by
  simp [spqrChainRecvKeyComp, spqrDirKeyComp, spqrDirKeyFwdComp, spqrKeyAdvanceComp,
    spqrKeyAdvanceFuelComp, spqrKeyAdvanceStep, Comp.queries]

theorem recvKey_out_empty_or_32 (F : ShaCompress) (ch ch' : Chain) (ep : BitVec 64)
    (idx : BitVec 32) (out : Bytes)
    (h : ch.recvKey (spqrHkdfWith F) ep idx = .ok (ch', out)) :
    out = [] ∨ out.length = 32 := by
  unfold Chain.recvKey at h
  by_cases hz : (ep == 0#64 && idx == 0#32) = true
  · simp only [hz, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    exact Or.inl h.2.symm
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ei, _, h⟩ := except_bind_eq_ok.mp h
    cases hlk : ch.links[ei]? with
    | none =>
      rw [hlk] at h
      cases h
    | some lk =>
      rw [hlk] at h
      dsimp only at h
      obtain ⟨⟨recv', out'⟩, hk, h⟩ := except_bind_eq_ok.mp h
      injection h with h'
      rcases Prod.mk.inj h' with ⟨_, rfl⟩
      right
      unfold ChainEpochDirection.key at hk
      by_cases hlt : idx < lk.recv.ctr
      · rw [ite_eq_left hlt] at hk
        obtain ⟨⟨prev', out0⟩, hget, hk⟩ := except_bind_eq_ok.mp hk
        injection hk with hk'
        rcases Prod.mk.inj hk' with ⟨_, rfl⟩
        unfold KeyHistory.get at hget
        dsimp +zetaHave only at hget
        split_ifs at hget with hal
        have hmod : lk.recv.prev.data.length % 36 = 0 := by
          simp only [KeyHistory.KEY_SIZE, bne_iff_ne, Decidable.not_not] at hal
          exact hal
        obtain ⟨es, _, _, hes_eq⟩ :=
          splitSpqrPrev_of_mod36 (fuel := lk.recv.prev.data.length) (by omega) hmod
        have hprev_eq : lk.recv.prev = { data := encodePrevEntries es } := by
          rcases hp : lk.recv.prev with ⟨pdata⟩
          rw [show encodePrevEntries es = pdata by simpa [hp] using hes_eq]
        obtain ⟨hgloop, _⟩ := getLoop_encodePrevEntries es idx ch.params es.length 0 (Nat.sub_zero _)
        simp only [Nat.mul_zero, List.drop_zero] at hgloop
        rw [hprev_eq, hgloop] at hget
        cases hfind : findPrevAt idx es 0 with
        | none =>
          rw [hfind] at hget
          cases hget
        | some p =>
          rw [hfind] at hget
          injection hget with hget'
          rcases Prod.mk.inj hget' with ⟨_, rfl⟩
          simp [keyToBytes32]
      · rw [ite_eq_right hlt] at hk
        dsimp +zetaHave only at hk
        split_ifs at hk
        all_goals
          obtain ⟨s1, _, hk⟩ := except_bind_eq_ok.mp hk
          obtain ⟨_, _, hk⟩ := except_bind_eq_ok.mp hk
          obtain ⟨⟨_, _, _, okOut⟩, hnk, hk⟩ := except_bind_eq_ok.mp hk
          injection hk with hk'
          rcases Prod.mk.inj hk' with ⟨_, rfl⟩
          cases hnk' : ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) s1.next s1.ctr with
          | error _ =>
            rw [hnk'] at hnk
            cases hnk
          | ok res =>
            rw [hnk'] at hnk
            injection hnk with hres
            subst hres
            exact (nextKeyInternal_spqrHkdf_props F hnk').2.2.2

private theorem recvDirOk_prev_mod36 (F : ShaCompress) {seed : Bytes} {R : Finset ℕ}
    {d : ChainEpochDirection} (h : RecvDirOk F seed R d) :
    d.prev.data.length % 36 = 0 := by
  obtain ⟨S, ⟨L, _, _, hdata⟩, _, _⟩ := h.hprev
  rw [hdata]
  suffices ∀ M : List ℕ,
      ((M.map fun j => histEntry j (keyAt F seed (j - 1))).flatten).length = 36 * M.length by
    rw [this L]
    omega
  intro M
  induction M with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons]
    have h64 : (stepGen F (nextAt F seed (x - 1)) (x - 1)).length = 64 := by
      simp [stepGen, spqrHkdfWith]
    have h4 : (toBEBytes 4 (BitVec.ofNat 32 x)).length = 4 := rfl
    simp only [histEntry, keyAt, h4, List.length_append, List.length_take, List.length_drop, h64]
    omega

theorem eval_spqrChainRecvKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (chExpr : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epExpr : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (idxExpr : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (ρ : Env Γ) (authKey : Bytes) (dir : Direction) (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ)
    (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (hok : ChainOk C.F authKey dir secret sendCtr recvSet ch)
    (hsmall : RecvSmallTight ch)
    (hlen4 : ch.links.length ≤ 4)
    (hch : chExpr.eval ρ = spqrChainToV (ℓ := ℓ) ch.intoPb) :
    (spqrChainRecvKeyComp I chExpr epExpr idxExpr).eval ρ =
      pure (match ch.recvKey (spqrHkdfWith C.F) (epExpr.eval ρ) (idxExpr.eval ρ) with
        | .ok (ch', out) =>
          some (spqrChainToV (ℓ := ℓ) ch'.intoPb,
            if out.isEmpty then none else some (bytesToKey32 out))
        | .error _ => none) := by
  have hlks_eq := spqrChainToV_links_eq (ℓ := ℓ) ch hlen4
  have hlks_len : ((spqrChainToV (ℓ := ℓ) ch.intoPb).2.2.1).length = ch.links.length := by
    rw [hlks_eq, List.length_map]
  generalize hep : epExpr.eval ρ = ep
  generalize hidx : idxExpr.eval ρ = idx
  let ρBase := Env.cons (t := .prod spqrChainT (.prod U64 U32))
    (spqrChainToV (ℓ := ℓ) ch.intoPb, (ep, idx)) ρ
  unfold spqrChainRecvKeyComp Chain.recvKey
  rw [comp_eval_bind_ret]
  conv_lhs =>
    arg 2
    arg 1
    simp only [Expr.eval, hch, hep, hidx]
  by_cases hzero : (ep == 0#64 && idx == 0#32) = true
  · rw [comp_eval_ite_true _ _ _ _ (by
      simpa [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u64Eq, e2ePureOp_eval_u64Lit,
        e2ePureOp_eval_u32Eq, e2ePureOp_eval_u32Lit, Expr.v0, Env.get] using hzero),
      comp_eval_ret]
    simp [Expr.eval, Expr.v0, Env.get, hzero]
  · have hzero_f : (ep == 0#64 && idx == 0#32) = false := Bool.eq_false_iff.mpr hzero
    rw [comp_eval_ite_false _ _ _ _ (by
      simpa [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u64Eq, e2ePureOp_eval_u64Lit,
        e2ePureOp_eval_u32Eq, e2ePureOp_eval_u32Lit, Expr.v0, Env.get] using hzero_f)]
    simp only [hzero_f, Bool.false_eq_true, ↓reduceIte]
    have heidx :
        (spqrEpochIdxExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.fst (.snd (.fst .v0))) (.len (.fst (.snd (.snd (.fst .v0)))))
          (.fst (.snd .v0))).eval ρBase = (ch.epochIdx ep).toOption :=
      eval_spqrEpochIdxExpr _ _ _ ρBase ch rfl (by simpa [ρBase, Expr.eval, Expr.v0, Env.get] using hlks_len)
    cases hepIdx : ch.epochIdx ep with
    | error _ =>
      rw [hepIdx] at heidx
      rw [comp_eval_caseOpt_none _ _ _ _ heidx, comp_eval_ret]
      simp [ChainResult.ofError, Bind.bind, Except.bind, Expr.eval]
    | ok epochIndex =>
      rw [hepIdx] at heidx
      rw [comp_eval_caseOpt_some _ _ _ _ heidx]
      dsimp only [ChainResult.ofError, Bind.bind, Except.bind]
      obtain ⟨hlo, hhi, heq_idx⟩ := crcv_epochIdx_eq hok.hsend_le hok.hlen hepIdx
      obtain ⟨link, hlink_get, hlink_ok⟩ := hok.hrecvDir ep.toNat hlo hhi
      rw [← heq_idx] at hlink_get
      have hget_lk :
          (listGetExpr (O := e2eOps ℓ P C K decT encT) 4 .v0
            (.fst (.snd (.snd (.fst .v1))))).eval
              (Env.cons (t := .nat) epochIndex ρBase) =
            some (some (spqrDirToV (ℓ := ℓ) link.send.intoPb),
              some (spqrDirToV (ℓ := ℓ) link.recv.intoPb)) := by
        rw [eval_listGetExpr (hlen := by simpa [ρBase, Expr.eval, Expr.v1, Env.get, hlks_len] using hlen4)]
        simp [ρBase, Expr.eval, Expr.v0, Expr.v1, Env.get, hlks_eq, List.getElem?_map, hlink_get]
      rw [comp_eval_caseOpt_some _ _ _ _ hget_lk, hlink_get,
        comp_eval_caseOpt_some _ _ _ _ rfl, comp_eval_caseOpt_some _ _ _ _ rfl,
        comp_eval_bind_ret]
      dsimp only
      have hmj_eval :
          (if decide (0#32 < ch.params.maxJump) = true then ch.params.maxJump else 25000#32) =
            ch.params.maxJumpOrDefault := u32_pos_ite_eq ch.params.maxJump 25000#32
      have hmo_eval :
          (if decide (0#32 < ch.params.maxOooKeys) = true then ch.params.maxOooKeys else 2000#32) =
            ch.params.maxOooKeysOrDefault := u32_pos_ite_eq ch.params.maxOooKeys 2000#32
      have htrim_eval : 11 * ch.params.maxOooKeysOrDefault.toNat / 10 + 1 = ch.params.trimSize := by
        simp [ChainParamsPB.trimSize, Nat.mul_comm]
      let pCfg : BitVec 32 × (BitVec 32 × ℕ) :=
        (ch.params.maxJumpOrDefault, (ch.params.maxOooKeysOrDefault, ch.params.trimSize))
      let ρPar :=
        Env.cons (t := spqrParamsT) (spqrParamsToV ch.params)
          (Env.cons (t := spqrDirT) (spqrDirToV (ℓ := ℓ) link.recv.intoPb)
            (Env.cons (t := spqrEpochLinkT)
              (some (spqrDirToV (ℓ := ℓ) link.send.intoPb),
               some (spqrDirToV (ℓ := ℓ) link.recv.intoPb))
              (Env.cons (t := .nat) epochIndex ρBase)))
      conv_lhs =>
        arg 2
        arg 1
        simp only [spqrParamsToV, Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Lt,
          e2ePureOp_eval_u32Lit, e2ePureOp_eval_u32ToNat,
          Expr.v0, Expr.v1, Env.get, hmj_eval, hmo_eval, htrim_eval]
      have hseed : (seedAt C.F authKey secret dir.switch ep.toNat).length = 32 :=
        length_seedAt C.F authKey secret dir.switch ep.toNat
      have hnext64 : link.recv.next.length ≤ 64 := by
        rw [hlink_ok.hnext, length_nextAt C.F _ hseed]
        decide
      have hprev_le : link.recv.prev.data.length ≤ 79236 :=
        hsmall link (List.mem_of_getElem? hlink_get)
      have hmj_le : ch.params.maxJumpOrDefault.toNat ≤ 25000 := by
        rw [hok.hparams, dparams_maxJump]
        decide
      have hooo_le : ch.params.maxOooKeysOrDefault.toNat ≤ 2000 := by
        rw [hok.hparams, dparams_maxOoo]
        decide
      have hdir := eval_spqrDirKeyComp (Pt := Pt) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) I
        .v2 (.snd (.snd .v5)) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
        (Env.cons (t := .prod U32 (.prod U32 .nat)) pCfg ρPar)
        link.recv ch.params hnext64 hprev_le (recvDirOk_prev_mod36 C.F hlink_ok)
        rfl rfl hmj_le rfl hooo_le rfl
      dsimp only [ρPar, ρBase, pCfg, Expr.eval, Expr.v5] at hdir
      simp only [Env.get] at hdir
      dsimp only [pCfg, ρBase, Expr.v5]
      cases hkey : link.recv.key (spqrHkdfWith C.F) idx ch.params with
      | error _ =>
        rw [hkey] at hdir
        rw [comp_eval_bind_pure _ _ _ _ hdir, comp_eval_caseOpt_none _ _ _ _ rfl, comp_eval_ret]
        rfl
      | ok dOut =>
        rcases dOut with ⟨recv', out⟩
        rw [hkey] at hdir
        obtain ⟨entriesOut, hprev'_eq, hnext'64, hout32, hdir_eval⟩ := hdir
        rw [comp_eval_bind_pure _ _ _ _ hdir_eval, comp_eval_caseOpt_some _ _ _ _ rfl,
          comp_eval_ret]
        dsimp only [Pure.pure, Except.pure]
        have hout_ne_empty : out.isEmpty = false := by
          cases out with
          | nil => cases hout32
          | cons _ _ => rfl
        simp only [hout_ne_empty, Bool.false_eq_true, ↓reduceIte]
        have hprev'_tight : recv'.prev.data.length ≤ 79236 :=
          st_recvPrev_tight C.F hseed hlink_ok hprev_le (by simpa [hok.hparams] using hkey)
        have hentOut_le : entriesOut.length ≤ 2201 := by
          rw [hprev'_eq, length_encodePrevEntries] at hprev'_tight
          omega
        have hdir'_toV :
            spqrDirToV (ℓ := ℓ) recv'.intoPb = (recv'.ctr, (recv'.next, (entriesOut, []))) :=
          spqrDirToV_eq recv'.intoPb hnext'64
            (by
              dsimp only [ChainEpochDirection.intoPb]
              rw [hprev'_eq]
              exact splitSpqrPrev_encodePrevEntries entriesOut hentOut_le)
        simp only [Expr.eval]
        rw [eval_listSetExpr (hlen := by simpa [ρPar, ρBase, Expr.eval, Env.get, hlks_len] using hlen4)]
        simp only [Expr.eval, Expr.v0, Expr.v6, Env.get, hlks_eq, ← hdir'_toV]
        have hlk_upd :
            (some (spqrDirToV (ℓ := ℓ) link.send.intoPb),
             some (spqrDirToV (ℓ := ℓ) recv'.intoPb)) =
            (fun lk : ChainEpoch =>
              (some (spqrDirToV (ℓ := ℓ) lk.send.intoPb),
               some (spqrDirToV (ℓ := ℓ) lk.recv.intoPb))) { link with recv := recv' } := rfl
        rw [hlk_upd, ← List.map_set]
        apply congrArg PFunctor.FreeM.pure
        apply congrArg some
        refine Prod.ext ?_ rfl
        have hlks_out := spqrChainToV_links_eq (ℓ := ℓ)
          { ch with links := ch.links.set epochIndex { link with recv := recv' } }
          (by simpa using hlen4)
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext hlks_out.symm rfl))

/-! ## Cost bounds -/

theorem cost_spqrPrevGetExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (entries : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (tail : Expr (e2eOps ℓ P C K decT encT) Γ (B 35))
    (atIdx curCtr maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    (spqrPrevGetExpr entries tail atIdx curCtr maxOoo).cost ≤
      entries.cost + tail.cost + atIdx.cost + curCtr.cost + maxOoo.cost + 170000 := by
  have hb1 : bits 1 = 1 := by decide
  have hb2201 : bits 2201 = 12 := by decide
  have hp35 : ((35 : ℕ+) : ℕ) = 35 := rfl
  simp only [spqrPrevGetExpr, spqrPrevGetFuelExpr, Expr.cost, cost_e2ePureOp, E2EPureOp.cost, hp35,
    List.length_nil, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, hb1, hb2201]
  grw [cost_listGetExpr, cost_listSetExpr]
  simp only [Expr.cost, hb2201]
  omega

theorem cost_spqrPrevGcExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (entries : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (curKey maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    (spqrPrevGcExpr entries curKey maxOoo trimSize).cost ≤
      entries.cost + curKey.cost + maxOoo.cost + trimSize.cost + 2190000 := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb4201 : bits 4201 = 13 := by decide
  simp only [spqrPrevGcExpr, spqrPrevGcFuelExpr, Expr.cost, cost_e2ePureOp, E2EPureOp.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, hb0, hb1, hb4201]
  omega

theorem cost_spqrKeyAdvanceComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ctr0 : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (next0 : Expr (e2eOps ℓ P C K decT encT) Γ (B 32))
    (entries0 : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    (spqrKeyAdvanceComp I ctr0 next0 entries0 atIdx maxOoo).cost ≤
      ctr0.cost + next0.cost + entries0.cost + atIdx.cost + maxOoo.cost + 1775000 := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb32 : bits 32 = 6 := by decide
  have hb2000 : bits 2000 = 11 := by decide
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  simp only [spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp, spqrKeyAdvanceStep, Comp.cost,
    cost_spqrChainNextKeyC, Expr.cost, cost_e2ePureOp, E2EPureOp.cost, hp32,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, hb0, hb1, hb32]
  grw [cost_spqrListRevExpr]
  simp only [Expr.cost, cost_e2ePureOp, E2EPureOp.cost, hb2000]
  omega

theorem cost_spqrDirKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (recvDir : Expr (e2eOps ℓ P C K decT encT) Γ spqrDirT)
    (atIdx maxJump maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    (spqrDirKeyComp I recvDir atIdx maxJump maxOoo trimSize).cost ≤
      recvDir.cost + atIdx.cost + maxJump.cost + maxOoo.cost + trimSize.cost + 3970000 := by
  have hp35 : ((35 : ℕ+) : ℕ) = 35 := rfl
  simp only [spqrDirKeyComp, spqrDirKeyFwdComp, Comp.cost, cost_spqrChainNextKeyC, Expr.cost,
    cost_e2ePureOp, E2EPureOp.cost, hp35, List.length_nil, Expr.v0, Expr.v1, Expr.v2]
  grw [cost_spqrPrevGetExpr, cost_spqrKeyAdvanceComp, cost_spqrPrevGcExpr]
  simp only [Expr.cost]
  omega

theorem cost_spqrChainRecvKeyComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ch : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epoch : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (index : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    (spqrChainRecvKeyComp I ch epoch index).cost ≤
      ch.cost + epoch.cost + index.cost + 3980000 := by
  have hb1 : bits 1 = 1 := by decide
  have hb4 : bits 4 = 3 := by decide
  have hb10 : bits 10 = 4 := by decide
  have hb11 : bits 11 = 4 := by decide
  simp only [spqrChainRecvKeyComp, Comp.cost, Expr.cost, cost_e2ePureOp, E2EPureOp.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v5, Expr.v6, hb1, hb10, hb11]
  grw [cost_spqrEpochIdxExpr, cost_listGetExpr, cost_spqrDirKeyComp, cost_listSetExpr]
  simp only [Expr.cost, hb4]
  omega

end Computational.Proofs.E2E.Dsl.SpqrSimHist
