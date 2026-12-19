/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import liftExpr, liftCompEmpty, liftCompCoins, spqrSendAtomicC, spqrRecvAtomicC, drSendAtomicC, and drReceiveAtomicC appear in public SessOK theorems
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs  -- proof-setup: allow-public-import senderKeyPtAtomicE, prepRecvB0StateAtomicE, and receiveSpkAtomicC appear in public SessOK theorems
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SpkLiftCtx, GhostSnapWFW, Sat, Shp, and spkOpCapTight appear in public SessOK theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Mathlib.Tactic.Linarith

/-!
# `Session/SpkDrSimCombinators` (part 1 of the `SpkDrSimBase` chain)

**Not trusted.** §1 combinators, `shpEncCap`, `capShp`, pure-expression toolkit. Split out of `Session/SpkDrSimBase` for elaboration
locality; see that module for the overview.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp B BV128 BV256 BV512 Comp Env Expr GhostStT Ops PK PU32 PlainT
  PtT Sig Ty U32 U64 U8 Var atomicPureOps atomicSessionOps atomicSig bits ghostPartsT
  ghostSplitEval signalHdrT signalParsedT spqrChainT spqrDirT spqrEpochLinkT spqrJoinEval
  spqrParamsT spqrPrevEntryT spqrSplitEval spqrStatePartsT spqrVnT)
open SessionPrim (SessOp)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (clearLinkSendNextExpr linksClearSendPrefixExpr
  listDropExpr listGetExpr listSetExpr spqrEpochIdxExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrListRevExpr spqrPrevGcExpr spqrPrevGcFuelExpr
  spqrPrevGetExpr spqrPrevGetFuelExpr)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftExpr liftTy
  sessPureOp zeroPqxdhPrims)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX_le_length_mul)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessPureOpSz_le_ioW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (outerPureHooks_sound
  spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (caps_spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_caseOptE ok_caseOpt_any
  ok_caseSum_any ok_consE ok_fstE ok_iteE ok_ite_any ok_sndE)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx
  ghostJoinPartsShpW ghostSnapWFW_ioW_split ghostSnapWFW_sat_parts ghostSnapWFW_valFitsW_parts
  noPtEqE noSamp_liftE_local spkCod_adm spkOpCapTight spkOpDomSlope spkOpQConst spkPureOnlyE
  spkSessOpOf)

namespace Computational.Proofs.WordRAM.Session.SpkDrSimCombinators

/-! ## §1. `shpEncCap`, `capShp`, `SpkLiftCtx` Combinators, & Specialized Pure Operators -/

section CombinatorsAndPureOps

private theorem length_flatMap_le_mul {α β : Type} (c : ℕ) (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ c) → (xs.flatMap f).length ≤ xs.length * c
  | [], _ => by simp
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have hxs := length_flatMap_le_mul c f xs fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

private theorem mem_flatMap_length_le {α β : Type} (f : α → List β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → (f x).length ≤ (xs.flatMap f).length
  | _ :: _, _, .head _ => by simp only [List.flatMap_cons, List.length_append]; omega
  | _ :: xs, _, .tail _ h => by
      have ih := mem_flatMap_length_le f h
      simp only [List.flatMap_cons, List.length_append]; omega

private theorem length_le_flatMap_mul {α β : Type} (k : ℕ) (f : α → List β)
    (hk : ∀ x, k ≤ (f x).length) :
    ∀ xs : List α, k * xs.length ≤ (xs.flatMap f).length
  | [] => by simp
  | x :: xs => by
      have hx := hk x; have hxs := length_le_flatMap_mul k f hk xs
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]; omega

private theorem sum_map_le_mul {α : Type} (c : ℕ) (f : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ c * xs.length
  | [], _ => by simp
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have hxs := sum_map_le_mul c f xs fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]; omega

private theorem sum_le_flatMap_len {α β : Type} (g : α → ℕ) (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, g x ≤ (f x).length) → (xs.map g).sum ≤ (xs.flatMap f).length
  | [], _ => by simp
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have hxs := sum_le_flatMap_len g f xs fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]; omega

/-- Structural upper bound on `((t.bitCodec h).encode x).length` from `Sat (aEnc ℓ Pt) t s x`. -/
@[expose] def shpEncCap {ℓ : ℕ} {Pt : Type} : (t : Ty (atomicSig ℓ Pt)) → Shp t → ℕ
  | .base _, s => s.2
  | .unit, _ => 0
  | .bool, _ => 1
  | .nat, s => 2 * bits s + 2
  | .opt t, s => 1 + shpEncCap t s
  | .prod t u, s => shpEncCap t s.1 + shpEncCap u s.2
  | .sum t u, s => 1 + max (shpEncCap t s.1) (shpEncCap u s.2)
  | .list t, s => 1 + s.1 * (1 + shpEncCap t s.2)
  | .tbl _, _ => 0

theorem bitCodec_encode_len_le_shpEncCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (s : Shp t) (x : t.denote),
      Sat (aEnc ℓ Pt) t s x → ((t.bitCodec h).encode x).length ≤ shpEncCap t s
  | .base _, _, _, _, hx => hx.2
  | .unit, _, _, x, _ => by change (BitCodec.encode x).length ≤ 0; rw [encode_unit_length]
  | .bool, _, _, x, _ => by change (BitCodec.encode x).length ≤ 1; rw [encode_bool_length]
  | .nat, _, s, x, hx => by
      have h1 := encode_nat_length_le x; have h2 := bits_mono (show x ≤ s from hx)
      dsimp only [shpEncCap]; change (BitCodec.encode x).length ≤ _; omega
  | .opt _, _, _, none, _ => by show ([false] : List Bool).length ≤ _; simp [shpEncCap]
  | .opt t, h, s, some a, hx => by
      have ha := bitCodec_encode_len_le_shpEncCap t h s a hx
      change (true :: (t.bitCodec h).encode a).length ≤ 1 + shpEncCap t s
      simp only [List.length_cons]; omega
  | .prod t u, h, s, x, hx => by
      have h1 := bitCodec_encode_len_le_shpEncCap t h.1 s.1 x.1 hx.1
      have h2 := bitCodec_encode_len_le_shpEncCap u h.2 s.2 x.2 hx.2
      change ((t.bitCodec h.1).encode x.1 ++ (u.bitCodec h.2).encode x.2).length ≤ _
      rw [List.length_append]; exact Nat.add_le_add h1 h2
  | .sum t u, h, s, .inl a, hx => by
      have h1 := bitCodec_encode_len_le_shpEncCap t h.1 s.1 a hx
      change (false :: (t.bitCodec h.1).encode a).length ≤ 1 + max (shpEncCap t s.1) (shpEncCap u s.2)
      simp only [List.length_cons]; omega
  | .sum t u, h, s, .inr b, hx => by
      have h2 := bitCodec_encode_len_le_shpEncCap u h.2 s.2 b hx
      change (true :: (u.bitCodec h.2).encode b).length ≤ 1 + max (shpEncCap t s.1) (shpEncCap u s.2)
      simp only [List.length_cons]; omega
  | .list t, h, s, xs, hx => by
      let _ : BitCodec t.denote := t.bitCodec h
      dsimp only [shpEncCap]; change (BitCodec.encode xs).length ≤ _
      rw [encodeList_eq_flatMap, List.length_append, List.length_singleton]
      have hfl := length_flatMap_le_mul (1 + shpEncCap t s.2) (fun x => true :: BitCodec.encode x) xs
        fun x hmem => by
          have := bitCodec_encode_len_le_shpEncCap t h s.2 x (hx.2 x hmem)
          simp only [List.length_cons]; omega
      have := Nat.mul_le_mul_right (1 + shpEncCap t s.2) (show xs.length ≤ s.1 from hx.1)
      omega
  | .tbl _, h, _, _, _ => h.elim

/-- Minimum bit length of any encoded value of `t : Ty (atomicSig ℓ Pt)`. -/
@[expose] def minEncBits {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → ℕ
  | .base (.bytes _) | .base (.pbytes _) => 1
  | .base .u8 => 8
  | .base .pu32 | .base .u32 => 32
  | .base .u64 => 64
  | .base .bv128 => 128
  | .base .bv256 | .base .pk | .base .idKey => 256
  | .base .bv512 => 512
  | .base _ => 0
  | .unit => 0
  | .bool => 1
  | .nat => 1
  | .opt _ | .list _ => 1
  | .prod t u => minEncBits t + minEncBits u
  | .sum t u => 1 + min (minEncBits t) (minEncBits u)
  | .tbl _ => 0

private theorem minEncBits_le_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (y : t.denote),
      minEncBits t ≤ ((t.bitCodec h).encode y).length
  | .base b, _, y => by
      cases b with
      | bytes w => change 1 ≤ (aEnc ℓ Pt (.bytes w) y).length; rw [aEnc_bytes_length]; omega
      | pbytes w => change 1 ≤ (aEnc ℓ Pt (.pbytes w) y).length; rw [aEnc_pbytes_length]; omega
      | pu32 => change 32 ≤ (BitCodec.encode y.toBitVec).length; rw [encode_bv_length]
      | pk => change 256 ≤ (BitCodec.encode y).length; rw [pk_len]
      | idKey => change 256 ≤ (BitCodec.encode y).length; rw [encode_identityKey_len]
      | plain | pt | fin _ | ghostSt | binSt => exact Nat.zero_le _
      | _ => dsimp only [minEncBits]; change _ ≤ (BitCodec.encode y).length; rw [encode_bv_length]
  | .unit, _, _ => Nat.zero_le _
  | .bool, _, y => by change 1 ≤ (BitCodec.encode y).length; rw [encode_bool_length]
  | .nat, _, y => by
      have := Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.encode_nat_length_eq y
      change 1 ≤ (BitCodec.encode y).length; omega
  | .opt _, _, none => by show 1 ≤ ([false] : List Bool).length; simp
  | .opt t, h, some a => by change 1 ≤ (true :: (t.bitCodec h).encode a).length; simp
  | .prod t u, h, y => by
      have h1 := minEncBits_le_encode t h.1 y.1; have h2 := minEncBits_le_encode u h.2 y.2
      dsimp only [minEncBits]
      change _ ≤ ((t.bitCodec h.1).encode y.1 ++ (u.bitCodec h.2).encode y.2).length
      rw [List.length_append]; omega
  | .sum t u, h, .inl a => by
      have h1 := minEncBits_le_encode t h.1 a
      change 1 + min (minEncBits t) (minEncBits u) ≤ (false :: (t.bitCodec h.1).encode a).length
      simp only [List.length_cons]; omega
  | .sum t u, h, .inr b => by
      have h2 := minEncBits_le_encode u h.2 b
      change 1 + min (minEncBits t) (minEncBits u) ≤ (true :: (u.bitCodec h.2).encode b).length
      simp only [List.length_cons]; omega
  | .list t, h, xs => by
      let _ : BitCodec t.denote := t.bitCodec h
      change 1 ≤ (BitCodec.encode xs).length
      rw [encodeList_eq_flatMap, List.length_append, List.length_singleton]; omega
  | .tbl _, h, _ => h.elim

/-- `true` iff `t` contains no `.nat`, `.tbl`, `.ghostSt`, or `.binSt` (holds for all 32 `SessOp`
codomains). -/
@[expose] def noNatTbl {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base .ghostSt | .base .binSt => false
  | .base _ | .unit | .bool => true
  | .nat | .tbl _ => false
  | .opt t | .list t => noNatTbl t
  | .prod t u | .sum t u => noNatTbl t && noNatTbl u

/-- Output `Shp t` induced by a bit-length cap `C` on `((t.bitCodec h).encode y).length`. -/
@[expose] def capShp (ℓ : ℕ) (Pt : Type) (C : ℕ) : (t : Ty (atomicSig ℓ Pt)) → Shp t
  | .base (.bytes _) => (C / 9 + 1, C)
  | .base (.pbytes _) => (C / 9 + 1, C)
  | .base .u8 => (1, 8)
  | .base .pu32 | .base .u32 => (1, 32)
  | .base .u64 => (1, 64)
  | .base .bv128 => (1, 128)
  | .base .bv256 => (1, 256)
  | .base .bv512 => (2, 512)
  | .base .pk | .base .idKey => (2, 256)
  | .base .plain => (ℓ / 32 + 1, 8 * ℓ)
  | .base .pt => (1, 768)
  | .base (.fin n) => (max 1 (bits n), C)
  | .base .ghostSt | .base .binSt => (C, C)
  | .unit | .bool => ()
  | .nat => C
  | .opt t => capShp ℓ Pt C t
  | .prod t u => (capShp ℓ Pt C t, capShp ℓ Pt C u)
  | .sum t u => (capShp ℓ Pt C t, capShp ℓ Pt C u)
  | .list t => (C / (1 + minEncBits t), capShp ℓ Pt C t)
  | .tbl t => capShp ℓ Pt C t

private theorem bytes_blk_le_of_enc {C n : ℕ} (w : PNat) (h : 9 * n + 1 ≤ C) :
    (n + w.val - 1) / w.val ≤ C / 9 + 1 := by
  have hmul : n ≤ n * w.val := Nat.le_mul_of_pos_right _ w.pos
  have hlt : n + w.val - 1 < (n + 1) * w.val := by have := w.pos; rw [Nat.add_one_mul]; omega
  exact (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul w.pos).mpr hlt)).trans (by omega)

theorem sat_capShp_of_encode_le {ℓ C : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (_ : noNatTbl t = true) (y : t.denote),
      ((t.bitCodec h).encode y).length ≤ C →
      Sat (aEnc ℓ Pt) t (capShp ℓ Pt C t) y
  | .base b, _, hnn, y, hlen => by
      have henc : (aEnc ℓ Pt b y).length ≤ C := hlen
      cases b with
      | bytes w => exact ⟨bytes_blk_le_of_enc w (by rw [aEnc_bytes_length] at henc; exact henc), henc⟩
      | pbytes w => exact ⟨bytes_blk_le_of_enc w (by rw [aEnc_pbytes_length] at henc; exact henc), henc⟩
      | pu32 => exact ⟨le_rfl, by change (BitCodec.encode y.toBitVec).length ≤ 32; rw [encode_bv_length]⟩
      | pk => exact ⟨le_rfl, by change (BitCodec.encode y).length ≤ 256; rw [pk_len]⟩
      | idKey => exact ⟨le_rfl, by change (BitCodec.encode y).length ≤ 256; rw [encode_identityKey_len]⟩
      | plain => exact ⟨le_rfl, by change (BitCodec.encode y).length ≤ 8 * ℓ; rw [encode_plain_len]⟩
      | pt => exact ⟨le_rfl, hPt768 y⟩
      | fin n => exact ⟨max_le (le_max_left 1 _) ((bits_mono (Nat.le_of_lt y.isLt)).trans (le_max_right 1 _)), henc⟩
      | ghostSt | binSt => exact Bool.noConfusion hnn
      | _ => exact ⟨le_rfl, by dsimp only [capShp]; change (BitCodec.encode y).length ≤ _; rw [encode_bv_length]⟩
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .opt _, _, _, none, _ => trivial
  | .nat, _, hnn, _, _ => Bool.noConfusion hnn
  | .opt t, h, hnn, some a, hlen =>
      sat_capShp_of_encode_le hPt768 t h hnn a (by
        change (true :: (t.bitCodec h).encode a).length ≤ C at hlen
        simp only [List.length_cons] at hlen; omega)
  | .prod t u, h, hnn, y, hlen => by
      obtain ⟨hnt, hnu⟩ := Bool.and_eq_true_iff.mp hnn
      change ((t.bitCodec h.1).encode y.1 ++ (u.bitCodec h.2).encode y.2).length ≤ C at hlen
      rw [List.length_append] at hlen
      exact ⟨sat_capShp_of_encode_le hPt768 t h.1 hnt y.1 (by omega),
             sat_capShp_of_encode_le hPt768 u h.2 hnu y.2 (by omega)⟩
  | .sum t _, h, hnn, .inl a, hlen =>
      sat_capShp_of_encode_le hPt768 t h.1 (Bool.and_eq_true_iff.mp hnn).1 a (by
        change (false :: (t.bitCodec h.1).encode a).length ≤ C at hlen
        simp only [List.length_cons] at hlen; omega)
  | .sum _ u, h, hnn, .inr b, hlen =>
      sat_capShp_of_encode_le hPt768 u h.2 (Bool.and_eq_true_iff.mp hnn).2 b (by
        change (true :: (u.bitCodec h.2).encode b).length ≤ C at hlen
        simp only [List.length_cons] at hlen; omega)
  | .list t, h, hnn, xs, hlen => by
      let _ : BitCodec t.denote := t.bitCodec h
      change (BitCodec.encode xs).length ≤ C at hlen
      rw [encodeList_eq_flatMap, List.length_append, List.length_singleton] at hlen
      have h1 := length_le_flatMap_mul (1 + minEncBits t)
        (fun x : t.denote => true :: BitCodec.encode x)
        (fun x => by have := minEncBits_le_encode t h x; simp only [List.length_cons]; omega) xs
      refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by linarith), fun x hx => ?_⟩
      have hmem := mem_flatMap_length_le (fun z : t.denote => true :: BitCodec.encode z) hx
      simp only [List.length_cons] at hmem
      exact sat_capShp_of_encode_le hPt768 t h hnn x (by omega)
  | .tbl _, h, _, _, _ => h.elim

/-! ### `SpkLiftCtx` `Comp` & operator combinators -/

section CtxCombinators

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Non-`abbrev` wrapper around `ctx.OK` so expected-type unification matches `Comp` constructors
(`Comp.bind`, `Comp.ite`, `Comp.caseOpt`, `Comp.ret`) structurally in `O(1)` without unfolding
`ctx.liftReC`. -/
@[expose] def CtxOK (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop :=
  ctx.OK P cm Q B

theorem ok_monoB (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : CtxOK ctx P cm Q B) (hB : B ≤ B' := by omega) :
    CtxOK ctx P cm Q B' :=
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB

theorem ok_postQ (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t}
    {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : CtxOK ctx P cm Q B) (hQ : ∀ ρ y, P ρ → Q ρ y → Q' ρ y)
    (hB : B ≤ B' := by omega) :
    CtxOK ctx P cm Q' B' :=
  SessOK.conseq h (fun _ hp => hp) hQ hB

theorem ok_letE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) u)
    {Qa : Env Γ → a.denote → Prop} {Qu : Env Γ → u.denote → Prop} {Ba Bb B : ℕ}
    (ha : CtxOK ctx P (.ret ea) Qa Ba)
    (hb : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret eb)
      (fun ρ' y => Qu (envTl ρ') y) Bb)
    (hB : Ba + Bb ≤ B := by omega) :
    CtxOK ctx P (.ret (.letE ea eb)) Qu B :=
  ok_monoB ctx (ctx.ok_letE ea eb ha hb) hB

theorem ok_pairE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ b)
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Ba Bb : ℕ}
    (ha : CtxOK ctx P (.ret ea) Qa Ba) (hb : CtxOK ctx P (.ret eb) Qb Bb) :
    CtxOK ctx P (.ret (.pair ea eb)) (fun ρ p => Qa ρ p.1 ∧ Qb ρ p.2) (Ba + Bb) :=
  ctx.ok_pairE ea eb ha hb

theorem ok_someE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    {Qa : Env Γ → a.denote → Prop} {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) Qa Ba) :
    CtxOK ctx P (.ret (.some ea)) (fun ρ opt => ∃ v, opt = some v ∧ Qa ρ v) Ba :=
  ctx.ok_someE ea ha

theorem ok_bind (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ a}
    {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk B : ℕ}
    (hc : CtxOK ctx P c Qa Bc)
    (hk : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) Bk)
    (hB : Bc + Bk ≤ B := by omega) :
    CtxOK ctx P (.bind c k) Qb B := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.bind c k)) Qb B
  rw [ctx.liftReC_bind]
  exact (SessOK.bind hc hk).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

private theorem liftReE_congr_local (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e = c₂) :
    ctx.liftReE e =
      reSampC ctx.f
        (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂
          (heq ▸ noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e)) := by
  change reSampC ctx.f (dropSamplePtC _ _) = _; subst heq; rfl

private theorem unwrap_ok_ret_qFree (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hq : qFree ctx.tbl e = true) (he : ctx.OK P (.ret e) Q B) :
    SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret e) Q B := by
  have h : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.ret e)) Q B := he
  rwa [ctx.liftReC_ret, ctx.liftReE_of_qFree e hq] at h

/-- `qFree`-agnostic `ctx.OK` for `Comp.ite`: handles both pure and tabled condition `b`. -/
theorem ok_ite (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    {Pt_true Pf_false : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bbody B : ℕ}
    (hb : CtxOK ctx P (.ret b) (fun ρ v => if v then Pt_true ρ else Pf_false ρ) Bb)
    (hc : CtxOK ctx (fun ρ => P ρ ∧ Pt_true ρ) c Q Bbody)
    (hd : CtxOK ctx (fun ρ => P ρ ∧ Pf_false ρ) d Q Bbody)
    (hB : Bb + Bbody ≤ B := by omega) :
    CtxOK ctx P (.ite b c d) Q B :=
  ok_monoB ctx (ok_ite_any ctx b c d hb hc hd) hB

/-- `qFree`-agnostic `ctx.OK` for `Comp.caseOpt`. -/
theorem ok_caseOpt (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (n : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (s : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) t)
    {Pn : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody B : ℕ}
    (he : CtxOK ctx P (.ret e) (fun ρ v => match v with | none => Pn ρ | some x => Qa ρ x) Be)
    (hn : CtxOK ctx (fun ρ => P ρ ∧ Pn ρ) n Q Bbody)
    (hs : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y) Bbody)
    (hB : Be + Bbody ≤ B := by omega) :
    CtxOK ctx P (.caseOpt e n s) Q B :=
  ok_monoB ctx (ok_caseOpt_any ctx e n s he hn hs) hB

/-- `qFree`-agnostic `ctx.OK` for `Comp.caseSum`. -/
theorem ok_caseSum (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (l : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) t)
    (r : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (b :: Γ) t)
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody B : ℕ}
    (he : CtxOK ctx P (.ret e) (fun ρ v => match v with | .inl x => Qa ρ x | .inr y => Qb ρ y) Be)
    (hl : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hB : Be + Bbody ≤ B := by omega) :
    CtxOK ctx P (.caseSum e l r) Q B :=
  ok_monoB ctx (ok_caseSum_any ctx e l r he hl hr) hB

/-- `ctx.OK` for `Comp.iter` on a `qFree` initial expression `e`. -/
theorem ok_iter_pure (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (N : ℕ) (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (body : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (t :: Γ) t)
    (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ}
    (hN : N < 2 ^ 64) (hq : qFree ctx.tbl e = true)
    (he : CtxOK ctx P (.ret e) (fun ρ v => Inv ρ 0 v) Be)
    (hb : ∀ j < N,
      CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ')) body
        (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    CtxOK ctx P (.iter N e body) (fun ρ y => Inv ρ N y) (Be + N * Bb) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.iter N e body)) _ (Be + N * Bb)
  rw [ctx.liftReC_iter_of_qFree N e body hq]
  have he' := unwrap_ok_ret_qFree ctx e hq he
  exact SessOK.iter N e (ctx.liftReC body) Inv
    (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) ctx.hw64))
    (fun ρ hp hρ =>
      ⟨he'.fits ρ hp hρ, he'.dyn ρ hp hρ, he'.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp])⟩)
    hb

omit [BitCodec Pt] [SampleableType Pt] in
theorem spkDom_noTbl (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (so : SessOp)
    (hso : spkSessOpOf o = some so) :
    ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).NoTbl := by
  rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact nomatch hso
  · trivial
  · cases o <;> trivial
  · cases o <;> trivial
  · trivial
  · trivial
  · trivial
  · cases o <;> trivial

private theorem encode_nat_le_15 {k : ℕ} (hk : k ≤ 15) : (BitCodec.encode k).length ≤ 10 := by
  have h1 := encode_nat_length_le k
  have h2 := bits_mono hk
  have h3 : bits 15 = 4 := rfl
  omega

theorem sessOpTagBits_length_le_20 (so : SessOp)
    (hhmac : ∀ w, so ≠ .sym (.hmacSha256Op w)) :
    (sessOpTagBits so).length ≤ 20 := by
  have hpair : ∀ a b : ℕ, a ≤ 15 → b ≤ 15 → (BitCodec.encode a ++ BitCodec.encode b).length ≤ 20 :=
    fun a b ha hb => by rw [List.length_append]; have := encode_nat_le_15 ha; have := encode_nat_le_15 hb; omega
  rcases so with o | o | o | _ | _ | o | _
  · have hh : ∀ w, o ≠ .hmacSha256Op w := fun w hw => hhmac w (congrArg SessOp.sym hw)
    have hidx : SessionPrim.symOpList.idxOf o + 1 ≤ 15 := by
      cases o with | hmacSha256Op w => exact (hh w rfl).elim | _ => decide
    have heq : BitCodec.encode o = BitCodec.encode (SessionPrim.symOpList.idxOf o + 1) := by
      cases o with | hmacSha256Op w => exact (hh w rfl).elim | _ => rfl
    change (BitCodec.encode (0 : Nat) ++ BitCodec.encode o).length ≤ 20
    rw [heq]; exact hpair 0 _ (by decide) hidx
  · exact hpair 1 _ (by decide) (by cases o <;> decide)
  · exact hpair 2 _ (by decide) (by cases o <;> decide)
  · exact (encode_nat_le_15 (k := 3) (by decide)).trans (by decide)
  · exact (encode_nat_le_15 (k := 4) (by decide)).trans (by decide)
  · exact hpair 5 _ (by decide) (by cases o <;> decide)
  · exact (encode_nat_le_15 (k := 6) (by decide)).trans (by decide)

/-- Universal `Sat`-to-`capShp` `ctx.OK` lemma for any of the tabled non-`.ptEq`, non-`hmac` `SessOp`s. -/
theorem ok_op_sat (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (so : SessOp)
    (hne : o ≠ .inl (.inl (.inr .ptEq))) (hso : spkSessOpOf o = some so)
    (hnn : noNatTbl ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o) = true)
    (s_in : Shp ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o))
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o))
    {Q : Env Γ → ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).denote → Prop}
    {Ba Bq : ℕ}
    (ha : CtxOK ctx P (.ret ea)
      (fun _ x => Sat (aEnc ℓ Pt) ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o) s_in x) Ba)
    (hBq : spkOpDomSlope so *
      (21 + shpEncCap ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o) s_in) +
      spkOpQConst ℓ so ≤ Bq)
    (hQ : ∀ ρ y, P ρ →
      ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).bitCodec
        (adm_noTbl _ (spkCod_adm o so hso))).encode y).length ≤ spkOpCapTight ℓ so →
      Sat (aEnc ℓ Pt) ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
        (capShp ℓ Pt (spkOpCapTight ℓ so) ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)) y →
      Q ρ y)
    (hhmac : ∀ w, so ≠ .sym (.hmacSha256Op w) := by intro _ h; cases h) :
    CtxOK ctx P (.ret (.op o ea)) Q (Ba + Bq) := by
  refine ctx.ok_op o so hne hso ea ha (fun _ x _ hx => ?_) (fun ρ _ y hp _ hly => ?_)
  · have hxlen := bitCodec_encode_len_le_shpEncCap _ (spkDom_noTbl o so hso) s_in x hx
    have htag := sessOpTagBits_length_le_20 so hhmac
    have hmul : spkOpDomSlope so * (1 + (sessOpTagBits so).length +
        ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).bitCodec _).encode x).length) ≤
        spkOpDomSlope so * (21 + shpEncCap _ s_in) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · let hnt := adm_noTbl _ (spkCod_adm o so hso)
    rw [(sLayPt_layEnc_eq_sLay _ hnt y).trans (sLay_layEnc _ hnt y)] at hly
    exact hQ ρ y hp hly (sat_capShp_of_encode_le ctx.hPt768 _ hnt hnn y hly)

/-- Generic `qFree`-agnostic `ctx.OK` for any untabled operator `o` (`(ctx.tbl o).isSome = false`). -/
theorem ok_untabled_op (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (hne : o ≠ .inl (.inl (.inr .ptEq))) (htbl : (ctx.tbl o).isSome = false)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o))
    {Qa : Env Γ → ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → Prop}
    {Q : Env Γ → ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).denote → Prop}
    {Ba Bp : ℕ} (ha : ctx.OK P (.ret ea) Qa Ba)
    (hob : ∀ ρ x, P ρ → Qa ρ x →
      ValFitsW w (aEnc ℓ Pt) ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o) x →
      Fits w (opFitsK * w * ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW o x + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
        ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).eval o x) ∧
      1600 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o +
        1600 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW o x ≤ Bp ∧
      Q ρ ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).eval o x)) :
    ctx.OK P (.ret (.op o ea)) Q (Ba + Bp) := by
  have hwf : ∀ x, ctx.W.f o x ≤
      1600 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o +
        1600 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW o x := fun x =>
    (ctx.wf_le_nonPtEq o hne x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1600
      (sessPureOpSz_le_ioW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) ctx.hw64 o x)) _)
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.op o ea)) Q (Ba + Bp)
  by_cases hq : qFree ctx.tbl ea = true
  · have hqo : qFree ctx.tbl (.op o ea) = true := by dsimp only [qFree]; rw [htbl, hq]; rfl
    rw [ctx.liftReE_of_qFree (.op o ea) hqo]
    have ha' := unwrap_ok_ret_qFree ctx ea hq ha
    have hstep := fun ρ hp hρ =>
      hob ρ (ea.eval ρ) hp (ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp]))
        (exprFitsW_val w (aEnc ℓ Pt) ea ρ hρ (ha'.fits ρ hp hρ))
    exact SessOK.ret ctx.A ctx.W
      (fun ρ hp hρ => ⟨ha'.fits ρ hp hρ, (hstep ρ hp hρ).2.1, (hstep ρ hp hρ).1⟩)
      (fun ρ hp hρ => (hstep ρ hp hρ).2.2.2)
      (fun ρ hp hρ => Nat.add_le_add (ha'.dyn ρ hp hρ) ((hwf _).trans (hstep ρ hp hρ).2.2.1))
  · simp only [Bool.not_eq_true] at hq
    have hqo : qFree ctx.tbl (.op o ea) = false := by dsimp only [qFree]; rw [htbl, hq]; rfl
    rw [liftReE_congr_local ctx (.op o ea) (c₂ := .bind (liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl ea) (.ret (.op o (.var .zero)))) (by
      dsimp only [liftE, guardQ]; simp only [htbl, hqo, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte])]
    exact SessOK.bind ha (SessOK.ret ctx.A ctx.W (e := .op o (.var .zero)) (B := Bp)
      (fun ρ' ⟨hp, hqa⟩ hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; obtain ⟨hfio, hvc, _⟩ := hob ρ x hp hqa hρ'.1; exact ⟨trivial, hvc, hfio⟩)
      (fun ρ' ⟨hp, hqa⟩ hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact (hob ρ x hp hqa hρ'.1).2.2.2)
      (fun ρ' ⟨hp, hqa⟩ hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩; dsimp only [exprWork, Expr.eval, Env.get]
        exact (Nat.zero_add _).le.trans ((hwf x).trans (hob ρ x hp hqa hρ'.1).2.2.1)))

/-- Generic `qFree`-agnostic `ctx.OK` for any `p : AtomicPureOp` (`sessPureOp p ea`). -/
theorem ok_pureOp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (p : AtomicPureOp)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (p.dom ℓ Pt))
    {Qa : Env Γ → (p.dom ℓ Pt).denote → Prop} {Q : Env Γ → (p.cod ℓ Pt).denote → Prop} {Ba Bp : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba)
    (hob : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w (aEnc ℓ Pt) (p.dom ℓ Pt) x →
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p x + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (p.eval ℓ Pt x) ∧
      1600 * p.cost ℓ + 1600 * (atomicPureOps ℓ Pt).ioW p x ≤ Bp ∧ Q ρ (p.eval ℓ Pt x)) :
    ctx.OK P (.ret (sessPureOp p ea)) Q (Ba + Bp) :=
  ok_untabled_op ctx (.inl (.inl (.inl (.inl p)))) (by rintro ⟨⟩)
    (ctx.tbl_isSome_nonPtEq _ (by rintro ⟨⟩)) ea ha hob

/-- Dedicated `ctx.OK` for `.ghostStateJoin` under `ghostJoinPartsShpW epMax` (`≤ Ba + 2 ^ 32`),
delivering BOTH `GhostSnapWFW epMax g` AND `(BitCodec.encode g).length ≤ 2 ^ 25`! -/
theorem ok_ghostStateJoin (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ep : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ ghostPartsT) {Ba : ℕ}
    (hp : ctx.OK P (.ret ep)
      (fun _ parts => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) parts) Ba) :
    ctx.OK P (.ret (sessPureOp .ghostStateJoin ep))
      (fun _ g => GhostSnapWFW epMax g) (Ba + 2 ^ 32) :=
  (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.ok_ghostStateJoin ctx hep144
    (Qp := fun _ _ => True) ep (hp.conseq (fun _ h => h) (fun _ _ _ hs => ⟨hs, trivial⟩) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h.1) le_rfl

private theorem opt_io_le_c {S : Sig} {t : Ty S} {c : ℕ} (o : Option t.denote)
    (h : ∀ a, o = some a → t.io a ≤ c) : (Ty.opt t).io o ≤ 1 + c := by
  cases o with | none => exact Nat.le_add_right 1 c | some a => exact Nat.add_le_add_left (h a rfl) 1

private theorem prod_io_le_c {S : Sig} {a b : Ty S} {x : (a.prod b).denote} {ca cb : ℕ}
    (ha : a.io x.1 ≤ ca) (hb : b.io x.2 ≤ cb) : (a.prod b).io x ≤ 1 + ca + cb :=
  Nat.add_le_add (Nat.add_le_add_left ha 1) hb

private theorem list_io_le_c {S : Sig} {a : Ty S} (c m : ℕ) (xs : List a.denote)
    (hm : xs.length ≤ m) (h : ∀ x ∈ xs, a.io x ≤ c) : a.list.io xs ≤ 1 + c * m :=
  Nat.add_le_add_left ((sum_map_le_mul c a.io xs h).trans (Nat.mul_le_mul_left c hm)) 1

private theorem spqrStateParts_io_of_constShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (y : (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).denote)
    (hy : Sat (aEnc ℓ Pt) (.opt spqrStatePartsT) spqrStatePartsConstShp y) :
    (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io y ≤ 2 ^ 17 := by
  refine (opt_io_le_c (c := 60000) y fun ⟨v1?, vn?, ch?⟩ hp => ?_).trans (by decide)
  subst hp
  have hv1 : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? ≤ 2002 :=
    opt_io_le_c (c := 2001) v1? fun bs hbs => by
      subst hbs; have : (bs.length + 31) / 32 ≤ 2000 := hy.1.1; show (bs.length + 31) / 32 + 1 ≤ 2001; omega
  have hvn : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? ≤ 20 :=
    opt_io_le_c (c := 19) vn? fun vn hvn0 => by
      subst hvn0; have : (vn.1.length + 31) / 32 ≤ 2 := hy.2.1.1.1
      have hcp := opt_io_le_c (t := spqrParamsT (ℓ := ℓ) (Pt := Pt)) (c := 3) vn.2.2.2 fun _ _ => le_rfl
      exact (prod_io_le_c (ca := 3) (by show (vn.1.length + 31) / 32 + 1 ≤ 3; omega)
        (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 1) le_rfl hcp))).trans (by decide)
  have hdir : ∀ (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote),
      Sat (aEnc ℓ Pt) spqrDirT ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316)))) d →
      (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d ≤ 6620 := fun d hd => by
    have : (d.2.1.length + 31) / 32 ≤ 2 := hd.2.1.1
    have htl := hd.2.2.2.2; change (aEnc ℓ Pt (.bytes 35) d.2.2.2).length ≤ 316 at htl; rw [aEnc_bytes_length] at htl
    have hes := list_io_le_c (a := spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) 3 2201 d.2.2.1 hd.2.2.1.1 fun _ _ => le_rfl
    exact (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 3) (by show (d.2.1.length + 31) / 32 + 1 ≤ 3; omega)
      (prod_io_le_c hes (cb := 3) (by show (d.2.2.2.length + 31) / 32 + 1 ≤ 3; omega)))).trans (by decide)
  have hch : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? ≤ 54000 :=
    opt_io_le_c (c := 53999) ch? fun ch hch0 => by
      subst hch0; have : (ch.2.2.2.1.length + 31) / 32 ≤ 2 := hy.2.2.2.2.2.1.1
      have hcp := opt_io_le_c (t := spqrParamsT (ℓ := ℓ) (Pt := Pt)) (c := 3) ch.2.2.2.2.2 fun _ _ => le_rfl
      have hlks := list_io_le_c (a := spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) 13245 4 ch.2.2.1 hy.2.2.2.2.1.1 fun lk hlk => by
        have hs := hy.2.2.2.2.1.2 lk hlk
        exact (prod_io_le_c (opt_io_le_c (c := 6620) lk.1 fun d hd => hdir d (by have h := hs.1; rw [hd] at h; exact h))
          (opt_io_le_c (c := 6620) lk.2 fun d hd => hdir d (by have h := hs.2; rw [hd] at h; exact h))).trans (by decide)
      exact (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 1) le_rfl
        (prod_io_le_c hlks (prod_io_le_c (ca := 3) (by show (ch.2.2.2.1.length + 31) / 32 + 1 ≤ 3; omega)
          (prod_io_le_c (ca := 1) le_rfl hcp))))).trans (by decide)
  exact (prod_io_le_c hv1 (prod_io_le_c hvn hch)).trans (by decide)

private theorem fitsW_opFitsK {w io B : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hio : io ≤ B) (hB : 16 * 192 * (B + 1) < 2 ^ 64) :
    Fits w (opFitsK * w * (io + 1)) := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (Nat.add_le_add_right hio 1)
  exact lt_of_lt_of_le (by dsimp only [opFitsK]; omega) (Nat.pow_le_pow_right (by decide) hw64)

/-- Dedicated `ctx.OK` for `.spqrStateSplit` on any `pqSt` with encoded length `≤ 2 ^ 25` bits
(`≤ Ba + 2 ^ 30`). -/
theorem ok_spqrStateSplit (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ebs : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)) {Ba : ℕ}
    (hbs : CtxOK ctx P (.ret ebs) (fun _ bs => (aEnc ℓ Pt (.bytes 32) bs).length ≤ 2 ^ 25) Ba) :
    CtxOK ctx P (.ret (sessPureOp .spqrStateSplit ebs))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt spqrStatePartsT) spqrStatePartsConstShp y) (Ba + 2 ^ 30) :=
  ok_pureOp ctx .spqrStateSplit ebs hbs fun _ bs _ hblen _ => by
    have h9 := aEnc_bytes_length ℓ Pt 32 bs
    have houtSat : Sat (aEnc ℓ Pt) (.opt spqrStatePartsT) spqrStatePartsConstShp (spqrSplitEval bs) :=
      (outerPureHooks_sound ℓ Pt ctx.hPt768 .spqrStateSplit (2 ^ 21, 2 ^ 25) bs
        ⟨by show (bs.length + 32 - 1) / 32 ≤ 2 ^ 21; omega, hblen⟩).1
    have hyio := spqrStateParts_io_of_constShp (spqrSplitEval bs) houtSat
    have hio : (atomicPureOps ℓ Pt).ioW .spqrStateSplit bs ≤ 2 ^ 18 := by
      change ((bs.length + 31) / 32 + 1) + (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io (spqrSplitEval bs) ≤ _; omega
    exact ⟨fitsW_opFitsK ctx.hw64 ctx.hw192 hio (by decide),
      valFitsW_of_sat (enc := aEnc ℓ Pt) w _ _ _ (caps_spqrStatePartsConstShp ctx.hw64) houtSat,
      by change 1600 * 11200 + 1600 * (atomicPureOps ℓ Pt).ioW .spqrStateSplit bs ≤ 2 ^ 30; omega, houtSat⟩

/-- Explicit `NoTbl` witness for `spqrPrevEntryT`. -/
theorem spqrPrevEntry_noTbl {ℓ : ℕ} {Pt : Type} : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).NoTbl :=
  ⟨trivial, trivial⟩

/-- Explicit `NoTbl` witness for `spqrDirT`. -/
theorem spqrDir_noTbl {ℓ : ℕ} {Pt : Type} : (spqrDirT (ℓ := ℓ) (Pt := Pt)).NoTbl :=
  ⟨trivial, ⟨trivial, ⟨spqrPrevEntry_noTbl, trivial⟩⟩⟩

/-- Explicit `NoTbl` witness for `spqrEpochLinkT`. -/
theorem spqrEpochLink_noTbl {ℓ : ℕ} {Pt : Type} : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).NoTbl :=
  ⟨spqrDir_noTbl, spqrDir_noTbl⟩

/-- Explicit `NoTbl` witness for `spqrChainT`. -/
theorem spqrChain_noTbl {ℓ : ℕ} {Pt : Type} : (spqrChainT (ℓ := ℓ) (Pt := Pt)).NoTbl :=
  ⟨trivial, ⟨trivial, ⟨spqrEpochLink_noTbl, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩

/-- Common working `Shp` for `spqrVnT` across `spqrStateSplit` and `SpqrSim`. -/
@[expose] def spqrVnWorkShp {ℓ : ℕ} {Pt : Type} : Shp (spqrVnT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 577), ((1, 32), ((1, 32), ((1, 32), (1, 32)))))

/-- Common working `Shp` for `spqrDirT` (`capShp ℓ Pt (2 ^ 23) spqrDirT`). -/
@[expose] def spqrDirWorkShp (ℓ : ℕ) (Pt : Type) : Shp (spqrDirT (ℓ := ℓ) (Pt := Pt)) :=
  capShp ℓ Pt (2 ^ 23) (spqrDirT (ℓ := ℓ) (Pt := Pt))

/-- Common working `Shp` for `spqrEpochLinkT` (`capShp ℓ Pt (2 ^ 23) spqrEpochLinkT`). -/
@[expose] def spqrLinkWorkShp (ℓ : ℕ) (Pt : Type) : Shp (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) :=
  capShp ℓ Pt (2 ^ 23) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))

/-- Common working `Shp` for `spqrChainT` (`capShp ℓ Pt (2 ^ 23) spqrChainT`). -/
@[expose] def spqrChainWorkShp (ℓ : ℕ) (Pt : Type) : Shp (spqrChainT (ℓ := ℓ) (Pt := Pt)) :=
  capShp ℓ Pt (2 ^ 23) (spqrChainT (ℓ := ℓ) (Pt := Pt))

/-- Chain invariant produced by `spqrStateSplit`, `spqrChainFromVnC`, and `spqrChainAddEpochC`. -/
@[expose] def SpqrChainRaw (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  Sat (aEnc ℓ Pt) spqrChainT (spqrChainWorkShp ℓ Pt) ch ∧
    (((spqrChainT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrChain_noTbl).encode ch).length ≤ 2 ^ 23

/-- Chain invariant accepted by `.spqrStateJoin`: either `links.length ≤ 4` (output of
`listSetExpr 4`) or `|encode ch| ≤ 2 ^ 23` (untouched `SpqrChainRaw`). -/
@[expose] def SpqrChainJoinable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  Sat (aEnc ℓ Pt) spqrChainT (spqrChainWorkShp ℓ Pt) ch ∧
    (ch.2.2.1.length ≤ 4 ∨
      (((spqrChainT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrChain_noTbl).encode ch).length ≤ 2 ^ 23)

theorem SpqrChainRaw.toJoinable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote} (h : SpqrChainRaw ℓ Pt ch) :
    SpqrChainJoinable ℓ Pt ch :=
  ⟨h.1, Or.inr h.2⟩

private theorem spqrDir_io_plus_one_le_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    1 + (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d ≤
      (((spqrDirT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrDir_noTbl).encode d).length := by
  rcases d with ⟨ctr, ⟨next, ⟨entries, tail⟩⟩⟩
  have hctr : (BitCodec.encode ctr).length = 32 := encode_bv_length _
  have hnext := aEnc_bytes_length ℓ Pt 32 next; have htail := aEnc_bytes_length ℓ Pt 35 tail
  have hes_io := list_io_le_c (a := spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) 3 entries.length entries le_rfl fun _ _ => le_rfl
  let _ : BitCodec (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote := (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrPrevEntry_noTbl
  have hes_enc : 1 + 289 * entries.length ≤ (BitCodec.encode entries).length := by
    rw [encodeList_eq_flatMap, List.length_append, List.length_singleton]
    have := length_le_flatMap_mul 289 (fun x : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote => true :: BitCodec.encode x)
      (fun x => by
        have h1 : (BitCodec.encode x.1).length = 32 := encode_bv_length _
        have h2 : (BitCodec.encode x.2).length = 256 := encode_bv_length _
        change 289 ≤ (true :: (BitCodec.encode x.1 ++ BitCodec.encode x.2)).length
        simp only [List.length_cons, List.length_append, h1, h2]; omega) entries
    omega
  change 1 + (1 + 1 + (1 + ((next.length + 31) / 32 + 1) +
    (1 + ((spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).list).io entries + ((tail.length + 31) / 32 + 1)))) ≤
    (BitCodec.encode ctr ++ (aEnc ℓ Pt (.bytes 32) next ++ (BitCodec.encode entries ++ aEnc ℓ Pt (.bytes 35) tail))).length
  simp only [List.length_append, hctr, hnext, htail]; omega

private theorem spqrDir_io_of_workShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote)
    (hd : Sat (aEnc ℓ Pt) spqrDirT (spqrDirWorkShp ℓ Pt) d) :
    (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d ≤ 1550000 := by
  have hn : (d.2.1.length + 31) / 32 ≤ 2 ^ 23 / 9 + 1 := hd.2.1.1
  have hcap_es : 2 ^ 23 / (1 + minEncBits (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))) = 29026 := by
    dsimp only [spqrPrevEntryT, minEncBits, U32, BV256]; decide
  have hes_len : d.2.2.1.length ≤ 29026 := by
    have : d.2.2.1.length ≤ 2 ^ 23 / (1 + minEncBits (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))) := hd.2.2.1.1; omega
  have htl_enc : (aEnc ℓ Pt (.bytes 35) d.2.2.2).length ≤ 2 ^ 23 := hd.2.2.2.2
  rw [aEnc_bytes_length] at htl_enc
  have hes := list_io_le_c (a := spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) 3 29026 d.2.2.1 hes_len fun _ _ => le_rfl
  exact (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 2 ^ 23 / 9 + 2) (by show (d.2.1.length + 31) / 32 + 1 ≤ _; omega)
    (prod_io_le_c hes (cb := 30000) (by show (d.2.2.2.length + 31) / 32 + 1 ≤ 30000; omega)))).trans (by decide)

private theorem spqrChain_io_of_joinable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : SpqrChainJoinable ℓ Pt ch) :
    (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 2 ^ 24 := by
  have hnr : (ch.2.2.2.1.length + 31) / 32 ≤ 2 ^ 23 / 9 + 1 := hch.1.2.2.2.1.1
  have hcp := opt_io_le_c (t := spqrParamsT (ℓ := ℓ) (Pt := Pt)) (c := 3) ch.2.2.2.2.2 fun _ _ => le_rfl
  have hwrap : ∀ B, B ≤ 12500000 → ((spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).list).io ch.2.2.1 ≤ B →
      (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 2 ^ 24 := fun B hB hlks =>
    (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 1) le_rfl
      (prod_io_le_c (hlks.trans hB) (prod_io_le_c (ca := 2 ^ 23 / 9 + 2)
        (by show (ch.2.2.2.1.length + 31) / 32 + 1 ≤ _; omega) (prod_io_le_c (ca := 1) le_rfl hcp))))).trans (by decide)
  rcases hch.2 with hlen4 | henc
  · exact hwrap _ (by decide) (list_io_le_c (a := spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) 3100010 4 ch.2.2.1 hlen4
      fun lk hlk => by
        have hs := hch.1.2.2.1.2 lk hlk
        exact (prod_io_le_c (opt_io_le_c (c := 1550000) lk.1 fun d hd => spqrDir_io_of_workShp d (by have h := hs.1; rw [hd] at h; exact h))
          (opt_io_le_c (c := 1550000) lk.2 fun d hd => spqrDir_io_of_workShp d (by have h := hs.2; rw [hd] at h; exact h))).trans (by decide))
  · let _ : BitCodec (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote := (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrEpochLink_noTbl
    have hopt_dir : ∀ s? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote,
        (Ty.opt spqrDirT).io s? ≤ (((Ty.opt spqrDirT).bitCodec spqrDir_noTbl).encode s?).length := fun s? => by
      cases s? with
      | none => show 1 ≤ ([false] : List Bool).length; simp
      | some d =>
          have := spqrDir_io_plus_one_le_encode d
          change 1 + spqrDirT.io d ≤ (true :: ((spqrDirT.bitCodec spqrDir_noTbl).encode d)).length
          simp only [List.length_cons]; omega
    have hlks_io : ((spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).list).io ch.2.2.1 ≤ (BitCodec.encode ch.2.2.1).length := by
      rw [encodeList_eq_flatMap, List.length_append, List.length_singleton]
      have := sum_le_flatMap_len (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (fun lk => true :: BitCodec.encode lk) ch.2.2.1
        fun lk _ => by
          have h1 := hopt_dir lk.1; have h2 := hopt_dir lk.2
          change 1 + (Ty.opt spqrDirT).io lk.1 + (Ty.opt spqrDirT).io lk.2 ≤
            (true :: (((Ty.opt spqrDirT).bitCodec spqrDir_noTbl).encode lk.1 ++
              ((Ty.opt spqrDirT).bitCodec spqrDir_noTbl).encode lk.2)).length
          simp only [List.length_cons, List.length_append]; omega
      change 1 + (ch.2.2.1.map spqrEpochLinkT.io).sum ≤ _; omega
    have hlks_le : (BitCodec.encode ch.2.2.1).length ≤ 2 ^ 23 := by
      change (BitCodec.encode ch.1 ++ (BitCodec.encode ch.2.1 ++ (BitCodec.encode ch.2.2.1 ++ _))).length ≤ 2 ^ 23 at henc
      simp only [List.length_append] at henc; omega
    exact hwrap (2 ^ 23) (by decide) (hlks_io.trans hlks_le)

/-- Dedicated `ctx.OK` for `.spqrStateJoin` (`≤ Ba + 2 ^ 35`), delivering
`Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1)` (matching `ghostJoinPartsShpW`!). -/
theorem ok_spqrStateJoin (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ep : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ spqrStatePartsT) {Ba : ℕ}
    (hp : CtxOK ctx P (.ret ep)
      (fun _ parts =>
        Sat (aEnc ℓ Pt) (.opt (B 32)) (200000, 2 ^ 20) parts.1 ∧
        Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp parts.2.1 ∧
        (∀ ch, parts.2.2 = some ch → SpqrChainJoinable ℓ Pt ch)) Ba) :
    CtxOK ctx P (.ret (sessPureOp .spqrStateJoin ep))
      (fun _ bs => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) bs) (Ba + 2 ^ 35) :=
  ok_pureOp ctx .spqrStateJoin ep hp fun _ parts _ ⟨hv1, hvn, hch⟩ _ => by
    have houtLen : (spqrJoinEval parts).length ≤ 352000 := List.length_take_le (32 * 11000) _
    have houtEnc : (aEnc ℓ Pt (.bytes 32) (spqrJoinEval parts)).length ≤ 9 * 352000 + 1 := by rw [aEnc_bytes_length]; omega
    have houtSat : Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) (spqrJoinEval parts) :=
      ⟨by show ((spqrJoinEval parts).length + 32 - 1) / 32 ≤ 11000; omega, houtEnc⟩
    have hv1_io := opt_io_le_c (t := B (ℓ := ℓ) (Pt := Pt) 32) (c := 200001) parts.1 fun bs hbs => by
      rw [hbs] at hv1; have : (bs.length + 31) / 32 ≤ 200000 := hv1.1; show (bs.length + 31) / 32 + 1 ≤ 200001; omega
    have hvn_io := opt_io_le_c (t := spqrVnT (ℓ := ℓ) (Pt := Pt)) (c := 19) parts.2.1 fun vn hvn0 => by
      rw [hvn0] at hvn; have : (vn.1.length + 31) / 32 ≤ 2 := hvn.1.1
      have hcp := opt_io_le_c (t := spqrParamsT (ℓ := ℓ) (Pt := Pt)) (c := 3) vn.2.2.2 fun _ _ => le_rfl
      exact (prod_io_le_c (ca := 3) (by show (vn.1.length + 31) / 32 + 1 ≤ 3; omega)
        (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 1) le_rfl hcp))).trans (by decide)
    have hch_io := opt_io_le_c (t := spqrChainT (ℓ := ℓ) (Pt := Pt)) (c := 2 ^ 24) parts.2.2 fun ch h => spqrChain_io_of_joinable ch (hch ch h)
    have hpio : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io parts ≤ 2 ^ 24 + 2 ^ 18 :=
      (prod_io_le_c hv1_io (prod_io_le_c hvn_io hch_io)).trans (by decide)
    have hio : (atomicPureOps ℓ Pt).ioW .spqrStateJoin parts ≤ 2 ^ 24 + 2 ^ 19 := by
      change (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io parts + (((spqrJoinEval parts).length + 31) / 32 + 1) ≤ _; omega
    exact ⟨fitsW_opFitsK ctx.hw64 ctx.hw192 hio (by decide),
      lt_of_le_of_lt houtEnc (lt_of_lt_of_le (by decide : 9 * 352000 + 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) ctx.hw64)),
      by change 1600 * 11200 + 1600 * (atomicPureOps ℓ Pt).ioW .spqrStateJoin parts ≤ 2 ^ 35; omega, houtSat⟩

/-- Dedicated `ctx.OK` for `.spqrParsePreamble` on `msg` with `(aEnc ℓ Pt (.bytes 32) msg).length ≤ W_in`
(`≤ Ba + 13 * W_in + 2 ^ 17`), without quadratic blowup on `W_in`. -/
theorem ok_spqrParsePreamble (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {W_in : ℕ} (hWFit : Fits w (16 * w * (W_in + 64)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (emsg : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)) {Ba : ℕ}
    (hmsg : CtxOK ctx P (.ret emsg) (fun _ msg => (aEnc ℓ Pt (.bytes 32) msg).length ≤ W_in) Ba) :
    CtxOK ctx P (.ret (sessPureOp .spqrParsePreamble emsg))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod U8 (.prod U64 (.prod U32 (B 32)))))
        ((1, 8), ((1, 64), ((1, 32), (W_in / 9 + 1, W_in)))) y)
      (Ba + 13 * W_in + 2 ^ 17) :=
  (ok_pureOp ctx .spqrParsePreamble emsg hmsg fun _ msg _ hlen _ => by
    have h9 := aEnc_bytes_length ℓ Pt 32 msg
    have houtSat := (outerPureHooks_sound ℓ Pt ctx.hPt768 .spqrParsePreamble (W_in / 9 + 1, W_in) msg
      (sat_capShp_of_encode_le ctx.hPt768 (B 32) trivial rfl msg hlen)).1
    have hW : Fits w W_in := Computational.Proofs.WordRAM.Compile.Phase.fits_mono
      (Nat.le_trans (by omega : W_in ≤ 1 * (W_in + 64)) (Nat.mul_le_mul_right _ (by have := ctx.hw64; omega))) hWFit
    have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) ctx.hw64)
    have hCaps : Caps w (.opt (.prod (U8 (ℓ := ℓ) (Pt := Pt)) (.prod U64 (.prod U32 (B 32)))))
        ((1, 8), ((1, 64), ((1, 32), (W_in / 9 + 1, W_in)))) :=
      ⟨hf 8 (by decide), hf 64 (by decide), hf 32 (by decide), hW⟩
    have houtIo : (Ty.opt (.prod (U8 (ℓ := ℓ) (Pt := Pt)) (.prod U64 (.prod U32 (B 32))))).io
        (AtomicPureOp.eval ℓ Pt .spqrParsePreamble msg) ≤ (msg.length + 31) / 32 + 12 := by
      dsimp only [AtomicPureOp.eval]; split
      · rename_i pr _; have := List.length_take_le msg.length pr.remaining
        show 1 + (1 + 1 + (1 + 1 + (1 + 1 + (((pr.remaining.take msg.length).length + 31) / 32 + 1)))) ≤ _; omega
      · show 1 ≤ _; omega
    have hio : (atomicPureOps ℓ Pt).ioW .spqrParsePreamble msg ≤ W_in / 128 + 16 := by
      change ((msg.length + 31) / 32 + 1) + (Ty.opt (.prod (U8 (ℓ := ℓ) (Pt := Pt)) (.prod U64 (.prod U32 (B 32))))).io (AtomicPureOp.eval ℓ Pt .spqrParsePreamble msg) ≤ _
      omega
    exact ⟨lt_of_le_of_lt (by dsimp only [opFitsK]; exact Nat.mul_le_mul_left (16 * w) (by omega)) hWFit,
      valFitsW_of_sat (aEnc ℓ Pt) w _ _ _ hCaps houtSat,
      by change 1600 * 4 + 1600 * (atomicPureOps ℓ Pt).ioW .spqrParsePreamble msg ≤ 13 * W_in + 2 ^ 17; omega,
      houtSat⟩).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Dedicated `ctx.OK` for `.signalMsgParse` on `body` with `(aEnc ℓ Pt (.bytes 32) body).length ≤ W_in`
(`≤ Ba + 25 * W_in + 64 * ℓ + 2 ^ 17`), preserving wire bit-cap `W_in` on `ciphertext`, `pqRatchet`,
and `addresses`! -/
theorem ok_signalMsgParse (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {W_in : ℕ} (hWFit : Fits w (16 * w * (W_in + 64)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ebody : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)) {Ba : ℕ}
    (hbody : CtxOK ctx P (.ret ebody) (fun _ body => (aEnc ℓ Pt (.bytes 32) body).length ≤ W_in) Ba) :
    CtxOK ctx P (.ret (sessPureOp .signalMsgParse ebody))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt signalParsedT)
        (((1, 8), ((2, 256), ((1, 32), (1, 32)))),
          ((W_in / 9 + 1, W_in), ((W_in / 9 + 1, W_in), (W_in / 9 + 1, W_in)))) y)
      (Ba + 25 * W_in + 64 * ℓ + 2 ^ 17) :=
  (ok_pureOp ctx .signalMsgParse ebody hbody fun _ body _ hlen _ => by
    have h9 := aEnc_bytes_length ℓ Pt 32 body
    have houtSat := (outerPureHooks_sound ℓ Pt ctx.hPt768 .signalMsgParse (W_in / 9 + 1, W_in) body
      (sat_capShp_of_encode_le ctx.hPt768 (B 32) trivial rfl body hlen)).1
    have hW : Fits w W_in := Computational.Proofs.WordRAM.Compile.Phase.fits_mono
      (Nat.le_trans (by omega : W_in ≤ 1 * (W_in + 64)) (Nat.mul_le_mul_right _ (by have := ctx.hw64; omega))) hWFit
    have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) ctx.hw64)
    have hCaps : Caps w (.opt (signalParsedT (ℓ := ℓ) (Pt := Pt)))
        (((1, 8), ((2, 256), ((1, 32), (1, 32)))),
          ((W_in / 9 + 1, W_in), ((W_in / 9 + 1, W_in), (W_in / 9 + 1, W_in)))) :=
      ⟨⟨hf 8 (by decide), hf 256 (by decide), hf 32 (by decide), hf 32 (by decide)⟩, hW, hW, hW⟩
    have houtIo : (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io
        (AtomicPureOp.eval ℓ Pt .signalMsgParse body) ≤ 3 * ((body.length + 31) / 32) + 20 := by
      dsimp only [AtomicPureOp.eval]; split
      · rename_i m _
        have hct := List.length_take_le body.length m.ciphertext; have hpq := List.length_take_le body.length m.pqRatchet
        have hctd := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hct 31)
        have hpqd := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hpq 31)
        have had : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io (m.addresses.map (·.take body.length)) ≤ (body.length + 31) / 32 + 2 := by
          cases m.addresses with
          | none => show 1 ≤ _; omega
          | some ad => have := List.length_take_le body.length ad; show 1 + (((ad.take body.length).length + 31) / 32 + 1) ≤ _; omega
        have hdr_io : (signalHdrT (ℓ := ℓ) (Pt := Pt)).io (m.messageVersion, (m.senderRatchetKey, (m.counter, m.previousCounter))) = 8 := rfl
        change 1 + (1 + (signalHdrT (ℓ := ℓ) (Pt := Pt)).io (m.messageVersion, (m.senderRatchetKey, (m.counter, m.previousCounter))) +
          (1 + (((m.ciphertext.take body.length).length + 31) / 32 + 1) +
            (1 + (((m.pqRatchet.take body.length).length + 31) / 32 + 1) +
              (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io (m.addresses.map (·.take body.length))))) ≤ _
        rw [hdr_io]; omega
      · show 1 ≤ _; omega
    have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse body ≤ W_in / 64 + 28 := by
      change ((body.length + 31) / 32 + 1) + (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io (AtomicPureOp.eval ℓ Pt .signalMsgParse body) ≤ _; omega
    exact ⟨lt_of_le_of_lt (by dsimp only [opFitsK]; exact Nat.mul_le_mul_left (16 * w) (by omega)) hWFit,
      valFitsW_of_sat (aEnc ℓ Pt) w _ _ _ hCaps houtSat,
      by change 1600 * (ℓ / 32 + 18) + 1600 * (atomicPureOps ℓ Pt).ioW .signalMsgParse body ≤ 25 * W_in + 64 * ℓ + 2 ^ 17; omega,
      houtSat⟩).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-! ### Pure-expression & `foldrB` toolkit (symbolic `w`, zero loop unrolling) -/

/-- Direct `ctx.OK P (.ret e) Q B` certificate for any pure (`noPtEqE`, `spkPureOnlyE`) expression. -/
theorem ok_pureE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true)
    (h : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ B ∧ Q ρ (e.eval ρ)) :
    CtxOK ctx P (.ret e) Q B := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE e) Q B
  rw [ctx.liftReE_of_qFree e (ctx.qFree_of_pure e hno hpure)]
  exact SessOK.ret ctx.A ctx.W (fun ρ hp hρ => (h ρ hp hρ).1) (fun ρ hp hρ => (h ρ hp hρ).2.2) (fun ρ hp hρ => (h ρ hp hρ).2.1)

/-- Boolean check that `e` contains zero `.op` nodes (`exprWork = 0`). -/
@[expose] def exprNoOp {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .op _ _ => false
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprNoOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprNoOp a && exprNoOp b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprNoOp a && exprNoOp b && exprNoOp c

private theorem exprOps_false_of_noOp {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprNoOp e = true → Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps (fun _ => False) e := by
  intro _ _ e; induction e <;> simp_all [exprNoOp, Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps]

theorem exprWork_le_zero_of_noOp {S : Sig} {O : Ops S}
    (opX : (o : O.Op) → (O.dom o).denote → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : exprNoOp e = true) (ρ : Env Γ) :
    exprWork opX e ρ ≤ 0 :=
  (Nat.zero_mul e.cost) ▸
    Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork_le_cost_on
      (P := fun _ => False) (cOp := 0) (fun _ hp => hp.elim) e (exprOps_false_of_noOp e h) ρ

omit [BitCodec Pt] [SampleableType Pt] in
theorem noPtEqE_of_noOp :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      exprNoOp e = true → noPtEqE e = true := by
  intro _ _ e; induction e <;> simp_all [exprNoOp, noPtEqE]

omit [BitCodec Pt] [SampleableType Pt] in
theorem spkPureOnlyE_of_noOp :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      exprNoOp e = true → spkPureOnlyE e = true := by
  intro _ _ e; induction e <;> simp_all [exprNoOp, spkPureOnlyE]

omit [BitCodec Pt] [SampleableType Pt] in
theorem exprNoOp_liftExpr :
    ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
      {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
      (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      exprNoOp e = true →
      exprNoOp (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e) = true := by
  intro _ _ e; induction e <;> simp_all [exprNoOp, liftExpr]

/-- Zero-work `ctx.OK P (.ret e) Q B` certificate for any op-free expression `e`. -/
theorem ok_noOpE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hno : exprNoOp e = true)
    (h : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ ∧ Q ρ (e.eval ρ)) :
    CtxOK ctx P (.ret e) Q B :=
  ok_pureE ctx e (noPtEqE_of_noOp e hno) (spkPureOnlyE_of_noOp e hno) fun ρ hp hρ =>
    ⟨(h ρ hp hρ).1, (exprWork_le_zero_of_noOp ctx.W.f e hno ρ).trans (Nat.zero_le B), (h ρ hp hρ).2⟩

/-- Syntactic check that `e` has no `.op`, `.add`, `.mulK`, or `.cons` nodes and all static
constants (`nat`, `divK`, `modK`, bounded list fuel `K`) are `< 2 ^ 64`. Any such expression
is op-free (`exprWork = 0`) and satisfies `exprFitsW w enc e ρ` unconditionally for `64 ≤ w`. -/
@[expose] def exprTrivFits {S : Sig} {O : Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat n => decide (n < 2 ^ 64)
  | _, _, .divK k a | _, _, .modK k a => decide (k < 2 ^ 64) && exprTrivFits a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => exprTrivFits a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      exprTrivFits a && exprTrivFits b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      decide (K < 2 ^ 64) && (exprTrivFits a && exprTrivFits b)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      (exprTrivFits a && exprTrivFits b) && exprTrivFits c
  | _, _, .foldrB K a b c =>
      decide (K < 2 ^ 64) && ((exprTrivFits a && exprTrivFits b) && exprTrivFits c)
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .op _ _ => false

theorem exprNoOp_of_trivFits {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprTrivFits e = true → exprNoOp e = true := by
  intro _ _ e; induction e <;> simp_all [exprTrivFits, exprNoOp]

theorem exprFitsW_of_trivFits {S : Sig} {O : Ops S} {w : ℕ} (hw64 : 64 ≤ w)
    (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprTrivFits e = true → ∀ (ρ : Env Γ), exprFitsW w enc e ρ := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  intro _ _ e; induction e with
  | ite a b c iha ihb ihc =>
      intro h ρ; simp only [exprTrivFits, Bool.and_eq_true] at h
      refine ⟨iha h.1.1 ρ, ?_⟩; cases a.eval ρ <;> [exact ihc h.2 ρ; exact ihb h.1.2 ρ]
  | caseOpt a b c iha ihb ihc =>
      intro h ρ; simp only [exprTrivFits, Bool.and_eq_true] at h
      refine ⟨iha h.1.1 ρ, ?_⟩; cases a.eval ρ with | none => exact ihb h.1.2 ρ | some x => exact ihc h.2 (.cons x ρ)
  | caseSum a b c iha ihb ihc =>
      intro h ρ; simp only [exprTrivFits, Bool.and_eq_true] at h
      refine ⟨iha h.1.1 ρ, ?_⟩; cases a.eval ρ with | inl x => exact ihb h.1.2 (.cons x ρ) | inr y => exact ihc h.2 (.cons y ρ)
  | nat n => intro h _; exact lt_of_lt_of_le (of_decide_eq_true h) h2pow
  | divK k a iha | modK k a iha =>
      intro h ρ; simp only [exprTrivFits, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨lt_of_lt_of_le h.1 h2pow, iha h.2 ρ⟩
  | appendL K a b iha ihb =>
      intro h ρ; simp only [exprTrivFits, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨lt_of_lt_of_le h.1 h2pow, iha h.2.1 ρ, ihb h.2.2 ρ⟩
  | findB K a b iha ihb | anyB K a b iha ihb | mapB K a b iha ihb =>
      intro h ρ; simp only [exprTrivFits, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨lt_of_lt_of_le h.1 h2pow, iha h.2.1 ρ, fun x _ => ihb h.2.2 (.cons x ρ)⟩
  | foldrB K a b c iha ihb ihc =>
      intro h ρ; simp only [exprTrivFits, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨lt_of_lt_of_le h.1 h2pow, iha h.2.1.1 ρ, ihb h.2.1.2 ρ, fun _ x _ => ihc h.2.2 (.cons x (.cons _ ρ))⟩
  | _ =>
      intro h ρ; simp_all [exprTrivFits, exprFitsW]

omit [BitCodec Pt] [SampleableType Pt] in
theorem exprTrivFits_liftExpr :
    ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
      {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
      (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      exprTrivFits e = true →
      exprTrivFits (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e) = true := by
  intro _ _ e; induction e <;> simp_all [exprTrivFits, liftExpr]

/-- Zero-work, zero-`exprFitsW`-obligation `CtxOK` certificate for any `exprTrivFits` expression. -/
theorem ok_trivE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (htriv : exprTrivFits e = true)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    CtxOK ctx P (.ret e) Q B :=
  ok_noOpE ctx e (exprNoOp_of_trivFits e htriv) fun ρ hp hρ =>
    ⟨exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) e htriv ρ, hQ ρ hp hρ⟩

theorem ok_noneE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → Option a.denote → Prop} {B : ℕ}
    (hQ : ∀ ρ, P ρ → Q ρ none) :
    CtxOK ctx P (.ret (.none : Expr _ Γ (.opt a))) Q B :=
  ok_pureE ctx .none rfl rfl fun ρ hp _ => ⟨by cases ρ <;> trivial, Nat.zero_le B, hQ ρ hp⟩

theorem ok_unitE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    CtxOK ctx P (.ret (.unit : Expr _ Γ .unit)) (fun _ _ => True) 0 :=
  ok_pureE ctx .unit rfl rfl fun ρ _ _ => ⟨by cases ρ <;> trivial, le_rfl, trivial⟩

theorem fitsW_of_lt64 {w n : ℕ} (hw64 : 64 ≤ w) (h : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw64)

private theorem fitsW_bv {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) (v : BitVec k) :
    Fits w (BitCodec.encode v).length := by
  rw [encode_bv_length]; exact fitsW_of_lt64 hw64 hk

theorem sat_spqrPrevEntry_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (x : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) spqrPrevEntryT ((1, 32), (1, 256)) x :=
  ⟨⟨le_rfl, by change (BitCodec.encode x.1).length ≤ 32; rw [encode_bv_length]⟩,
   ⟨le_rfl, by change (BitCodec.encode x.2).length ≤ 256; rw [encode_bv_length]⟩⟩

/-- Predicate identifying fixed-size scalar / bounded-literal `AtomicPureOp`s
(`cost ≤ 192, ioW ≤ 16`). -/
@[expose] def isScalarPureOp : AtomicPureOp → Bool
  | .u8Lit _ | .u8OfNat | .u8ToNat | .u8Eq | .u8Lt
  | .u32Lit _ | .u32OfNat | .u32ToNat | .u32Eq | .u32Lt | .u32Add | .u32Sub
  | .pu32Lit _ | .pu32OfNat | .pu32ToNat | .pu32Eq | .pu32ToU32 | .u32ToPu32
  | .u64Lit _ | .u64OfNat | .u64ToNat | .u64Eq | .u64Lt | .u64Add | .u64Sub | .u64Trunc8
  | .bv128Lit _ | .bv128Eq | .bv128Xor
  | .bv256Lit _ | .bv256Eq
  | .bv512Lit _
  | .idKeyEq | .pkEq => true
  | .bytesLit m v => decide (m.val ≤ 64 ∧ v.length ≤ 128)
  | .pbytesLit m v => decide (m.val ≤ 64 ∧ v.length ≤ 128)
  | _ => false

theorem exprWork_sessPureOp_le (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (p : AtomicPureOp) {Γ : List (Ty (atomicSig ℓ Pt))}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (p.dom ℓ Pt)) (ρ : Env Γ) :
    exprWork ctx.W.f (sessPureOp p ea) ρ ≤
      exprWork ctx.W.f ea ρ + 1600 * p.cost ℓ + 1600 * (atomicPureOps ℓ Pt).ioW p (ea.eval ρ) := by
  have h1 := ctx.wf_le_nonPtEq (.inl (.inl (.inl (.inl p)))) (by rintro ⟨⟩) (ea.eval ρ)
  have h2 := sessPureOpSz_le_ioW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) ctx.hw64 (.inl (.inl (.inl (.inl p)))) (ea.eval ρ)
  have h3 := h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1600 h2) _)
  change ctx.W.f (.inl (.inl (.inl (.inl p)))) (ea.eval ρ) ≤
    1600 * p.cost ℓ + 1600 * (atomicPureOps ℓ Pt).ioW p (ea.eval ρ) at h3
  change exprWork ctx.W.f ea ρ + ctx.W.f (.inl (.inl (.inl (.inl p)))) (ea.eval ρ) ≤ _; omega

private theorem scalarPureOp_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (p : AtomicPureOp) (hp : isScalarPureOp p = true)
    (x : (p.dom ℓ Pt).denote) (hva : ValFitsW w (aEnc ℓ Pt) (p.dom ℓ Pt) x) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p x + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (p.eval ℓ Pt x) ∧
      1600 * p.cost ℓ + 1600 * (atomicPureOps ℓ Pt).ioW p x ≤ 2 ^ 19 := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hnat_io : ∀ n : ℕ, Fits w n → (Ty.nat : Ty (atomicSig ℓ Pt)).io n ≤ 1 := fun n hn => by
    have hn192 : n ≤ 2 ^ 192 - 1 := by
      have : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192; change n < 2 ^ w at hn; omega
    have hb : bits n ≤ 192 := (bits_mono hn192).trans (by decide : bits (2 ^ 192 - 1) ≤ 192)
    show bits n / 256 + 1 ≤ 1; omega
  have hcore : ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (p.eval ℓ Pt x) ∧
      (atomicPureOps ℓ Pt).ioW p x ≤ 16 ∧ p.cost ℓ ≤ 192 := by
    cases p <;> try exact Bool.noConfusion hp
    case pbytesLit m v =>
      obtain ⟨hm, hv⟩ := of_decide_eq_true hp
      exact ⟨fitsW_of_lt64 hw64 (by change (aEnc ℓ Pt (.pbytes m) v).length < _; rw [aEnc_pbytes_length]; omega),
        by show 1 + ((v.length + 31) / 32 + 1) ≤ 16; omega,
        by show m.val + v.length ≤ 192; omega⟩
    case bytesLit m v =>
      obtain ⟨hm, hv⟩ := of_decide_eq_true hp
      exact ⟨fitsW_of_lt64 hw64 (by change (aEnc ℓ Pt (.bytes m) v).length < _; rw [aEnc_bytes_length]; omega),
        by show 1 + ((v.length + 31) / 32 + 1) ≤ 16; omega,
        by show m.val + v.length ≤ 192; omega⟩
    case pu32OfNat | u8OfNat | u32OfNat | u64OfNat =>
      have := hnat_io x hva
      exact ⟨fitsW_bv hw64 (by decide) _,
        by show (Ty.nat : Ty (atomicSig ℓ Pt)).io x + 1 ≤ 16; omega,
        by show _ ≤ 192; dsimp [AtomicPureOp.cost]; omega⟩
    case pu32ToNat =>
      have hf : Fits w x.toNat := fitsW_of_lt64 hw64 (lt_trans x.toBitVec.isLt (by decide : 2 ^ 32 < 2 ^ 64))
      have := hnat_io x.toNat hf
      exact ⟨hf, by show 1 + (Ty.nat : Ty (atomicSig ℓ Pt)).io x.toNat ≤ 16; omega, by dsimp [AtomicPureOp.cost]; omega⟩
    case u8ToNat | u32ToNat | u64ToNat =>
      have hf : Fits w x.toNat := fitsW_of_lt64 hw64 (by have := x.isLt; omega)
      have := hnat_io x.toNat hf
      exact ⟨hf, by show 1 + (Ty.nat : Ty (atomicSig ℓ Pt)).io x.toNat ≤ 16; omega,
        by show _ ≤ 192; dsimp [AtomicPureOp.cost]; omega⟩
    case pu32Eq | u8Eq | u8Lt | u32Eq | u32Lt | u64Eq | u64Lt | bv128Eq | bv256Eq | idKeyEq | pkEq =>
      exact ⟨trivial, by dsimp [Ops.ioW, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, Ty.io,
        atomicSig, ReductionDsl.AtomicSort.io, PU32, U8, U32, U64, BV128, BV256, PK, ReductionDsl.IdKey]; decide,
        by dsimp [AtomicPureOp.cost]; omega⟩
    all_goals
      exact ⟨fitsW_bv hw64 (by decide) _,
        by dsimp [Ops.ioW, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, Ty.io,
          atomicSig, ReductionDsl.AtomicSort.io, PU32, U8, U32, U64, BV128, BV256, BV512]; decide,
        by dsimp [AtomicPureOp.cost]; omega⟩
  obtain ⟨hvc, hio, hcost⟩ := hcore
  exact ⟨fitsW_opFitsK hw64 hw192 hio (by decide), hvc, by omega⟩

/-- Universal `exprFitsW` + `exprWork ≤ Ba + 2 ^ 19` lemma for all `isScalarPureOp` pure ops. -/
theorem fw_scalarPureOp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (p : AtomicPureOp) (hp : isScalarPureOp p = true)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (p.dom ℓ Pt))
    (ρ : Env Γ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ) :
    exprFitsW w (aEnc ℓ Pt) (sessPureOp p ea) ρ ∧
      exprWork ctx.W.f (sessPureOp p ea) ρ ≤ exprWork ctx.W.f ea ρ + 2 ^ 19 := by
  obtain ⟨hfio, hvc, hbd⟩ := scalarPureOp_core (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 p hp
    (ea.eval ρ) (exprFitsW_val w (aEnc ℓ Pt) ea ρ hρ hfa)
  have := exprWork_sessPureOp_le ctx p ea ρ
  exact ⟨⟨hfa, hvc, hfio⟩, by omega⟩

/-- Dedicated `exprFitsW` + `exprWork` lemma for `.bytesLen 32` on `bs.length ≤ 2 ^ 25`. -/
theorem fw_bytesLen32 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)) (ρ : Env Γ)
    (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ) (hlen : (ea.eval ρ).length ≤ 2 ^ 25) :
    exprFitsW w (aEnc ℓ Pt) (sessPureOp (.bytesLen 32) ea) ρ ∧
      exprWork ctx.W.f (sessPureOp (.bytesLen 32) ea) ρ ≤ exprWork ctx.W.f ea ρ + 2 ^ 32 := by
  have hwf := exprWork_sessPureOp_le ctx (.bytesLen 32) ea ρ
  have hnat_out : (Ty.nat : Ty (atomicSig ℓ Pt)).io (ea.eval ρ).length ≤ 1 := by
    have : bits (ea.eval ρ).length ≤ 26 := (bits_mono hlen).trans (by decide); show bits _ / 256 + 1 ≤ 1; omega
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesLen 32) (ea.eval ρ) ≤ 2 ^ 20 + 4 := by
    change (((ea.eval ρ).length + 31) / 32 + 1) + (Ty.nat : Ty (atomicSig ℓ Pt)).io (ea.eval ρ).length ≤ _; omega
  have hcost : AtomicPureOp.cost ℓ (.bytesLen 32) ≤ 10 := by dsimp [AtomicPureOp.cost]; decide
  exact ⟨⟨hfa, lt_of_le_of_lt hlen (fitsW_of_lt64 ctx.hw64 (by decide : 2 ^ 25 < 2 ^ 64)),
    fitsW_opFitsK ctx.hw64 ctx.hw192 hio (by decide)⟩, by omega⟩

/-- Dedicated `exprFitsW` + `exprWork` lemma for `.bytesEq 35 35` on `(x, y)` with lengths `≤ 2 ^ 25`. -/
theorem fw_bytesEq35 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod (B 35) (B 35)))
    (ρ : Env Γ) (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ)
    (hl1 : (ea.eval ρ).1.length ≤ 2 ^ 25) (hl2 : (ea.eval ρ).2.length ≤ 2 ^ 25) :
    exprFitsW w (aEnc ℓ Pt) (sessPureOp (.bytesEq 35 35) ea) ρ ∧
      exprWork ctx.W.f (sessPureOp (.bytesEq 35 35) ea) ρ ≤ exprWork ctx.W.f ea ρ + 2 ^ 33 := by
  have hwf := exprWork_sessPureOp_le ctx (.bytesEq 35 35) ea ρ
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq 35 35) (ea.eval ρ) ≤ 2 ^ 21 + 8 := by
    change (1 + (((ea.eval ρ).1.length + 31) / 32 + 1) + (((ea.eval ρ).2.length + 31) / 32 + 1)) + 1 ≤ _; omega
  have hcost : AtomicPureOp.cost ℓ (.bytesEq 35 35) = 70 := rfl
  exact ⟨⟨hfa, trivial, fitsW_opFitsK ctx.hw64 ctx.hw192 hio (by decide)⟩, by rw [hcost] at hwf; omega⟩

private theorem foldr_inv_suffix {α β : Type} (F : α → β → β) {Qx : α → Prop}
    {Inv : ℕ → β → Prop} {K : ℕ} (z : β) (hz : Inv 0 z)
    (hstep : ∀ m < K, ∀ x, Qx x → ∀ acc, Inv m acc → Inv (m + 1) (F x acc)) :
    ∀ (ys : List α), ys.length ≤ K → (∀ x ∈ ys, Qx x) → Inv ys.length (ys.foldr F z)
  | [], _, _ => hz
  | y :: ys, hlen, hqx =>
      hstep ys.length (by simp only [List.length_cons] at hlen; omega) y (hqx y List.mem_cons_self)
        (ys.foldr F z) (foldr_inv_suffix F z hz hstep ys (by simp only [List.length_cons] at hlen; omega)
          fun u hu => hqx u (List.mem_cons_of_mem y hu))

/-- Generic `foldrB` combinator without unrolling `K` steps: proves `exprFitsW`, `exprWork`, and
the final invariant `Inv ((l.eval ρ).take K).length` in `O(1)` elaboration time for any `K < 2 ^ 64`! -/
theorem fw_foldrB (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (K_cap : ℕ) (hK : K_cap < 2 ^ 64)
    (l : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list a))
    (z : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ u)
    (fn : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: u :: Γ) u)
    (ρ : Env Γ) (Qx : a.denote → Prop) (Inv : ℕ → u.denote → Prop) {Bl Bz Bf : ℕ}
    (hl : exprFitsW w (aEnc ℓ Pt) l ρ ∧ exprWork ctx.W.f l ρ ≤ Bl ∧ ∀ x ∈ (l.eval ρ).take K_cap, Qx x)
    (hz : exprFitsW w (aEnc ℓ Pt) z ρ ∧ exprWork ctx.W.f z ρ ≤ Bz ∧ Inv 0 (z.eval ρ))
    (hfn_work : ∀ x acc, exprWork ctx.W.f fn (.cons x (.cons acc ρ)) ≤ Bf)
    (hfn_step : ∀ m < K_cap, ∀ x, Qx x → ∀ acc, Inv m acc →
      exprFitsW w (aEnc ℓ Pt) fn (.cons x (.cons acc ρ)) ∧ Inv (m + 1) (fn.eval (.cons x (.cons acc ρ)))) :
    exprFitsW w (aEnc ℓ Pt) (.foldrB K_cap l z fn) ρ ∧
      exprWork ctx.W.f (.foldrB K_cap l z fn) ρ ≤ Bl + Bz + K_cap * Bf ∧
      Inv ((l.eval ρ).take K_cap).length ((Expr.foldrB K_cap l z fn).eval ρ) := by
  let ys := (l.eval ρ).take K_cap
  have hys_len : ys.length ≤ K_cap := List.length_take_le K_cap _
  refine ⟨⟨fitsW_of_lt64 ctx.hw64 hK, hl.1, hz.1, fun j x hj => ?_⟩, ?_,
    foldr_inv_suffix (fun y acc => fn.eval (.cons y (.cons acc ρ))) (z.eval ρ) hz.2.2
      (fun m hm y hy acc hacc => (hfn_step m hm y hy acc hacc).2) ys hys_len hl.2.2⟩
  · have hj_lt : j < ys.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj; cases hj
    have hdrop_len : (ys.drop (j + 1)).length < K_cap := by rw [List.length_drop]; omega
    exact (hfn_step _ hdrop_len x (hl.2.2 x (List.mem_of_getElem? hj)) _
      (foldr_inv_suffix _ (z.eval ρ) hz.2.2 (fun m hm y hy acc hacc => (hfn_step m hm y hy acc hacc).2)
        (ys.drop (j + 1)) (Nat.le_of_lt hdrop_len) fun u hu => hl.2.2 u (List.mem_of_mem_drop hu))).1
  · exact Nat.add_le_add (Nat.add_le_add hl.2.1 hz.2.1)
      ((foldrX_le_length_mul (fun y acc => fn.eval (.cons y (.cons acc ρ))) Bf hfn_work ys (z.eval ρ)).trans
        (Nat.mul_le_mul_right Bf hys_len))

@[simp] theorem env_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

@[simp] theorem env_get_succ {S : Sig} {Γ : List (Ty S)} {t u : Ty S}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

@[simp] theorem envHd_cons {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : envHd (Env.cons x ρ) = x := rfl

@[simp] theorem envTl_cons {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : envTl (Env.cons x ρ) = ρ := rfl

@[simp] theorem env_get_zero_eq {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (ρ : Env (t :: Γ)) : ρ.get .zero = envHd ρ := by cases ρ; rfl

@[simp] theorem env_get_succ_eq {S : Sig} {Γ : List (Ty S)} {t u : Ty S}
    (ρ : Env (u :: Γ)) (v : Var Γ t) : ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl

theorem ite_bool_cases {α : Sort _} (b : Bool) (t e : α) {P : α → Prop}
    (ht : b = true → P t) (hf : b = false → P e) : P (if b = true then t else e) := by
  cases b <;> [exact hf rfl; exact ht rfl]

theorem ite_bool_prop (b : Bool) {A B : Prop}
    (ht : b = true → A) (hf : b = false → B) : if b = true then A else B := by
  cases b <;> [exact hf rfl; exact ht rfl]

local notation "lExprS" =>
  liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam)

/-- `exprFitsW` + `exprWork` + element/length preservation for `liftExpr (listDropExpr K n l)`. -/
theorem fw_listDropExpr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (K_cap : ℕ) (hK : K_cap < 2 ^ 64)
    (n : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat)
    (l : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.list t))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (Qx : (liftTy (Pt := Pt) t).denote → Prop) {Bn Bl : ℕ}
    (hn : exprFitsW w (aEnc ℓ Pt) (lExprS n) ρ ∧ exprWork ctx.W.f (lExprS n) ρ ≤ Bn)
    (hl : exprFitsW w (aEnc ℓ Pt) (lExprS l) ρ ∧ exprWork ctx.W.f (lExprS l) ρ ≤ Bl ∧
      ∀ x ∈ (lExprS l).eval ρ, Qx x) :
    let e := lExprS (listDropExpr K_cap n l)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Bn + Bl ∧
      (e.eval ρ).length ≤ K_cap ∧ (e.eval ρ).length ≤ ((lExprS l).eval ρ).length ∧ ∀ y ∈ e.eval ρ, Qx y := by
  dsimp only [listDropExpr, liftExpr, liftTy, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  let ρ1 := Env.cons (t := .prod .nat (.list (liftTy (Pt := Pt) t))) (((lExprS n).eval ρ, (lExprS l).eval ρ)) ρ
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  have hfl := fw_foldrB ctx K_cap hK (.snd (.var .zero))
    (.pair (.len (.take (.nat K_cap) (.snd (.var .zero)))) .nil)
    (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero) (.ite (.not (.lt (.var .zero) (.fst (.var (.succ (.succ (.succ .zero)))))))
        (.cons (.var (.succ .zero)) (.snd (.var (.succ (.succ .zero)))))
        (.snd (.var (.succ (.succ .zero)))))))
    ρ1 Qx (fun m acc => acc.2.length ≤ m ∧ ∀ y ∈ acc.2, Qx y) (Bl := 0) (Bz := 0) (Bf := 0)
    ⟨trivial, le_rfl, fun x hx => hl.2.2 x (List.mem_of_mem_take hx)⟩
    ⟨⟨⟨fitsW_of_lt64 ctx.hw64 hK, trivial⟩, trivial⟩, le_rfl, Nat.zero_le 0, fun _ h => nomatch h⟩
    (fun _ _ => by dsimp only [exprWork]; omega)
    (fun m hm x hx ⟨_, acc2⟩ ⟨hacc_len, hacc_q⟩ => by
      have hmFit : Fits w (m + 1) := fitsW_of_lt64 ctx.hw64 (by omega)
      dsimp only [exprFitsW, Expr.eval, env_get_zero, env_get_succ]
      refine ⟨⟨⟨trivial, hf1⟩, trivial, ⟨⟨trivial, trivial⟩,
        ite_bool_prop _ (fun _ => ⟨trivial, trivial, lt_of_le_of_lt (Nat.succ_le_succ hacc_len) hmFit⟩) (fun _ => trivial)⟩⟩,
        ite_bool_cases _ _ _ (P := fun l : List _ => l.length ≤ m + 1)
          (fun _ => Nat.succ_le_succ hacc_len) (fun _ => hacc_len.trans (Nat.le_succ m)),
        ite_bool_cases _ _ _ (P := fun l : List _ => ∀ y ∈ l, Qx y)
          (fun _ y hy => by rcases List.mem_cons.mp hy with rfl | hmem; exact hx; exact hacc_q y hmem) (fun _ => hacc_q)⟩)
  refine ⟨⟨⟨hn.1, hl.1⟩, hfl.1⟩, ?_, hfl.2.2.1.trans (List.length_take_le K_cap _),
    hfl.2.2.1.trans (List.length_take_le' K_cap _), hfl.2.2.2⟩
  change (exprWork ctx.W.f (lExprS n) ρ + exprWork ctx.W.f (lExprS l) ρ) + exprWork ctx.W.f (.foldrB K_cap _ _ _) ρ1 ≤ Bn + Bl
  have := hfl.2.1; have := hn.2; have := hl.2.1; omega

/-- `exprFitsW` + `exprWork` + element preservation for `liftExpr (listGetExpr K idx l)`. -/
theorem fw_listGetExpr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (K_cap : ℕ) (hK : K_cap < 2 ^ 64)
    (idx : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat)
    (l : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.list t))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (Qx : (liftTy (Pt := Pt) t).denote → Prop) {Bi Bl : ℕ}
    (hi : exprFitsW w (aEnc ℓ Pt) (lExprS idx) ρ ∧ exprWork ctx.W.f (lExprS idx) ρ ≤ Bi)
    (hl : exprFitsW w (aEnc ℓ Pt) (lExprS l) ρ ∧ exprWork ctx.W.f (lExprS l) ρ ≤ Bl ∧
      ∀ x ∈ (lExprS l).eval ρ, Qx x) :
    let e := lExprS (listGetExpr K_cap idx l)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Bi + Bl ∧ ∀ y, e.eval ρ = some y → Qx y := by
  dsimp only [listGetExpr, liftExpr, liftTy, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  let ρ1 := Env.cons (t := .prod .nat (.list (liftTy (Pt := Pt) t))) (((lExprS idx).eval ρ, (lExprS l).eval ρ)) ρ
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  have hfl := fw_foldrB ctx K_cap hK (.snd (.var .zero))
    (.pair (.len (.take (.nat K_cap) (.snd (.var .zero)))) .none)
    (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero) (.ite (.eqN (.var .zero) (.fst (.var (.succ (.succ (.succ .zero))))))
        (.some (.var (.succ .zero))) (.snd (.var (.succ (.succ .zero)))))))
    ρ1 Qx (fun _ acc => ∀ y, acc.2 = some y → Qx y) (Bl := 0) (Bz := 0) (Bf := 0)
    ⟨trivial, le_rfl, fun x hx => hl.2.2 x (List.mem_of_mem_take hx)⟩
    ⟨⟨⟨fitsW_of_lt64 ctx.hw64 hK, trivial⟩, trivial⟩, le_rfl, fun _ h => nomatch h⟩
    (fun _ _ => by dsimp only [exprWork]; omega)
    (fun _ _ x hx ⟨_, _⟩ hacc => by
      dsimp only [exprFitsW, Expr.eval, env_get_zero, env_get_succ]
      exact ⟨⟨⟨trivial, hf1⟩, trivial, ⟨⟨trivial, trivial⟩, ite_bool_prop _ (fun _ => trivial) (fun _ => trivial)⟩⟩,
        ite_bool_cases _ _ _ (P := fun o => ∀ y, o = some y → Qx y)
          (fun _ y hy => by injection hy with hy'; subst hy'; exact hx) (fun _ => hacc)⟩)
  refine ⟨⟨⟨hi.1, hl.1⟩, hfl.1⟩, ?_, hfl.2.2⟩
  change (exprWork ctx.W.f (lExprS idx) ρ + exprWork ctx.W.f (lExprS l) ρ) + exprWork ctx.W.f (.foldrB K_cap _ _ _) ρ1 ≤ Bi + Bl
  have := hfl.2.1; have := hi.2; have := hl.2.1; omega

/-- `exprFitsW` + `exprWork` + element/length preservation for `liftExpr (listSetExpr K idx val l)`. -/
theorem fw_listSetExpr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (K_cap : ℕ) (hK : K_cap < 2 ^ 64)
    (idx : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat)
    (val : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    (l : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.list t))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (Qx : (liftTy (Pt := Pt) t).denote → Prop) {Bi Bv Bl : ℕ}
    (hi : exprFitsW w (aEnc ℓ Pt) (lExprS idx) ρ ∧ exprWork ctx.W.f (lExprS idx) ρ ≤ Bi)
    (hv : exprFitsW w (aEnc ℓ Pt) (lExprS val) ρ ∧ exprWork ctx.W.f (lExprS val) ρ ≤ Bv ∧ Qx ((lExprS val).eval ρ))
    (hl : exprFitsW w (aEnc ℓ Pt) (lExprS l) ρ ∧ exprWork ctx.W.f (lExprS l) ρ ≤ Bl ∧
      ∀ x ∈ (lExprS l).eval ρ, Qx x) :
    let e := lExprS (listSetExpr K_cap idx val l)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Bi + Bv + Bl ∧
      (e.eval ρ).length ≤ K_cap ∧ (e.eval ρ).length ≤ ((lExprS l).eval ρ).length ∧ ∀ y ∈ e.eval ρ, Qx y := by
  dsimp only [listSetExpr, liftExpr, liftTy, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  let ρ1 := Env.cons (t := .prod .nat (.prod (liftTy (Pt := Pt) t) (.list (liftTy (Pt := Pt) t))))
    (((lExprS idx).eval ρ, ((lExprS val).eval ρ, (lExprS l).eval ρ))) ρ
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  have hfl := fw_foldrB ctx K_cap hK (.snd (.snd (.var .zero)))
    (.pair (.len (.take (.nat K_cap) (.snd (.snd (.var .zero))))) .nil)
    (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero)
        (.cons (.ite (.eqN (.var .zero) (.fst (.var (.succ (.succ (.succ .zero))))))
          (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
          (.snd (.var (.succ (.succ .zero)))))))
    ρ1 Qx (fun m acc => acc.2.length ≤ m ∧ ∀ y ∈ acc.2, Qx y) (Bl := 0) (Bz := 0) (Bf := 0)
    ⟨trivial, le_rfl, fun x hx => hl.2.2 x (List.mem_of_mem_take hx)⟩
    ⟨⟨⟨fitsW_of_lt64 ctx.hw64 hK, trivial⟩, trivial⟩, le_rfl, Nat.zero_le 0, fun _ h => nomatch h⟩
    (fun _ _ => by dsimp only [exprWork]; omega)
    (fun m hm x hx ⟨_, acc2⟩ ⟨hacc_len, hacc_q⟩ => by
      have hmFit : Fits w (m + 1) := fitsW_of_lt64 ctx.hw64 (by omega)
      dsimp only [exprFitsW, Expr.eval, env_get_zero, env_get_succ]
      refine ⟨⟨⟨trivial, hf1⟩, trivial, ⟨⟨⟨trivial, trivial⟩,
        ite_bool_prop _ (fun _ => trivial) (fun _ => trivial)⟩, trivial,
        lt_of_le_of_lt (Nat.succ_le_succ hacc_len) hmFit⟩⟩, Nat.succ_le_succ hacc_len, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact ite_bool_cases _ _ _ (P := Qx) (fun _ => hv.2.2) (fun _ => hx)
      · exact hacc_q y hmem)
  refine ⟨⟨⟨hi.1, hv.1, hl.1⟩, hfl.1⟩, ?_, hfl.2.2.1.trans (List.length_take_le K_cap _),
    hfl.2.2.1.trans (List.length_take_le' K_cap _), hfl.2.2.2⟩
  change (exprWork ctx.W.f (lExprS idx) ρ + (exprWork ctx.W.f (lExprS val) ρ + exprWork ctx.W.f (lExprS l) ρ)) +
      exprWork ctx.W.f (.foldrB K_cap _ _ _) ρ1 ≤ Bi + Bv + Bl
  have := hfl.2.1; have := hi.2; have := hv.2.1; have := hl.2.1; omega

/-- `exprFitsW` + `exprWork` + index bound for `liftExpr (spqrEpochIdxExpr curEp linksLen epoch)`. -/
theorem fw_spqrEpochIdxExpr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (curEp : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ CryptoVerification.E2E.Costed.U64)
    (linksLen : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat)
    (epoch : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ CryptoVerification.E2E.Costed.U64)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) {Bc Bl Be : ℕ}
    (hc : exprFitsW w (aEnc ℓ Pt) (lExprS curEp) ρ ∧ exprWork ctx.W.f (lExprS curEp) ρ ≤ Bc)
    (hl : exprFitsW w (aEnc ℓ Pt) (lExprS linksLen) ρ ∧ exprWork ctx.W.f (lExprS linksLen) ρ ≤ Bl)
    (he : exprFitsW w (aEnc ℓ Pt) (lExprS epoch) ρ ∧ exprWork ctx.W.f (lExprS epoch) ρ ≤ Be) :
    let e := lExprS (spqrEpochIdxExpr curEp linksLen epoch)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Bc + Bl + Be + 2 ^ 21 ∧
      ∀ idx, e.eval ρ = some idx → idx ≤ (lExprS linksLen).eval ρ := by
  dsimp only [spqrEpochIdxExpr, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, liftExpr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  let ρ1 := Env.cons (t := .prod U64 (.prod .nat U64))
    (((lExprS curEp).eval ρ, ((lExprS linksLen).eval ρ, (lExprS epoch).eval ρ))) ρ
  have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 :=
    ⟨⟨exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hc.1, exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hl.1,
      exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ he.1⟩, hρ⟩
  have hs_lt := fw_scalarPureOp ctx .u64Lt rfl (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero)))) ρ1 hρ1 ⟨trivial, trivial⟩
  have hs_sub := fw_scalarPureOp ctx .u64Sub rfl (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero)))) ρ1 hρ1 ⟨trivial, trivial⟩
  have hs_tonat := fw_scalarPureOp ctx .u64ToNat rfl _ ρ1 hρ1 hs_sub.1
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  refine ⟨⟨⟨hc.1, hl.1, he.1⟩, hs_lt.1,
    ite_bool_prop _ (fun _ => trivial) (fun _ => ⟨hs_tonat.1, ⟨trivial, trivial⟩,
      ite_bool_prop _ (fun _ => ⟨⟨trivial, hf1⟩, trivial⟩) (fun _ => trivial)⟩)⟩, ?_, ?_⟩
  · have h1 := hs_lt.2; have hsub := hs_sub.2; have h2 := hs_tonat.2
    have := hc.2; have := hl.2; have := he.2
    rw [show exprWork ctx.W.f (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero)))) ρ1 = 0 from rfl] at h1 hsub
    change ((exprWork ctx.W.f (lExprS curEp) ρ + (exprWork ctx.W.f (lExprS linksLen) ρ + exprWork ctx.W.f (lExprS epoch) ρ)) +
        (exprWork ctx.W.f (sessPureOp .u64Lt _) ρ1 +
          max 0 (exprWork ctx.W.f (sessPureOp .u64ToNat _) ρ1 + ((0 + 0) + max ((0 + 0) + 0) 0)))) ≤ _
    simp only [Nat.zero_max, Nat.max_self]; omega
  · dsimp only [Expr.eval, env_get_zero, env_get_succ, ρ1]
    exact ite_bool_cases _ _ _ (P := fun o => ∀ idx, o = some idx → idx ≤ _) (fun _ _ h => nomatch h)
      fun _ => ite_bool_cases _ _ _ (P := fun o => ∀ idx, o = some idx → idx ≤ _)
        (fun _ idx h => by injection h with h'; exact h' ▸ (Nat.sub_le _ _).trans (Nat.sub_le _ _))
        (fun _ _ h => nomatch h)

/-- `exprFitsW` + `exprWork` + `spqrLinkWorkShp` preservation for `liftExpr (linksClearSendPrefixExpr n links)`. -/
theorem fw_linksClearSendPrefixExpr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (n : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat)
    (links : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      Γ (.list CryptoVerification.E2E.Costed.spqrEpochLinkT))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) {Bn Bl : ℕ}
    (hn : exprFitsW w (aEnc ℓ Pt) (lExprS n) ρ ∧ exprWork ctx.W.f (lExprS n) ρ ≤ Bn)
    (hl : exprFitsW w (aEnc ℓ Pt) (lExprS links) ρ ∧ exprWork ctx.W.f (lExprS links) ρ ≤ Bl ∧
      ∀ lk ∈ (lExprS links).eval ρ, Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt) lk) :
    let e := lExprS (linksClearSendPrefixExpr n links)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Bn + Bl + 2 ^ 22 ∧
      (e.eval ρ).length ≤ 4 ∧ ∀ lk ∈ e.eval ρ, Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt) lk := by
  dsimp only [linksClearSendPrefixExpr, clearLinkSendNextExpr,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, liftExpr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  let ρ1 := Env.cons (t := .prod .nat (.list spqrEpochLinkT)) (((lExprS n).eval ρ, (lExprS links).eval ρ)) ρ
  have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 := ⟨⟨exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hn.1, exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hl.1⟩, hρ⟩
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  have hf4 := fitsW_of_lt64 ctx.hw64 (by decide : 4 < 2 ^ 64)
  have hcap_lk : Caps w spqrEpochLinkT (spqrLinkWorkShp ℓ Pt) := by
    dsimp only [spqrLinkWorkShp, capShp, spqrEpochLinkT, spqrDirT, spqrPrevEntryT, minEncBits, Ty.prod, Ty.opt, Ty.list, U32, BV256, B, Caps]
    repeat' constructor
    all_goals exact fitsW_of_lt64 ctx.hw64 (by decide)
  have hnil_sat : Sat (aEnc ℓ Pt) (B 32) (2 ^ 23 / 9 + 1, 2 ^ 23) [] :=
    ⟨by show (0 + 32 - 1) / 32 ≤ 2 ^ 23 / 9 + 1; decide, by rw [aEnc_bytes_length]; decide⟩
  have hfl := fw_foldrB ctx 4 (by decide) (.snd (.var .zero))
    (.pair (.len (.take (.nat 4) (.snd (.var .zero)))) .nil)
    (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero)
        (.cons (.ite (.lt (.var .zero) (.fst (.var (.succ (.succ (.succ .zero))))))
          (.letE (.var (.succ .zero))
            (.pair (.caseOpt (.fst (.var .zero)) .none
              (.some (.pair (.fst (.var .zero)) (.pair (sessPureOp (.bytesLit 32 []) .unit) (.snd (.snd (.var .zero)))))))
              (.snd (.var .zero)))) (.var (.succ .zero))) (.snd (.var (.succ (.succ .zero)))))))
    ρ1 (fun lk => Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt) lk)
    (fun m acc => acc.1 ≤ 4 ∧ acc.2.length ≤ m ∧ ∀ lk ∈ acc.2, Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt) lk)
    (Bl := 0) (Bz := 0) (Bf := 2 ^ 19)
    ⟨trivial, le_rfl, fun x hx => hl.2.2 x (List.mem_of_mem_take hx)⟩
    ⟨⟨⟨hf4, trivial⟩, trivial⟩, le_rfl, List.length_take_le 4 _, Nat.zero_le 0, fun _ h => nomatch h⟩
    (fun x _ => by
      have hbl := (fw_scalarPureOp ctx (.bytesLit 32 []) (by decide) .unit .nil trivial trivial).2
      dsimp only [exprWork, Expr.eval, env_get_zero, env_get_succ] at hbl ⊢
      cases x.1 <;> simp only [Option.elim] <;> omega)
    (fun m hm x hx ⟨acc1, acc2⟩ ⟨hacc1, hacc_len, hacc_q⟩ => by
      have hmFit : Fits w (m + 1) := fitsW_of_lt64 ctx.hw64 (by omega)
      have hvx := valFitsW_of_sat (enc := aEnc ℓ Pt) w spqrEpochLinkT _ x hcap_lk hx
      have hvacc1 : Fits w acc1 := lt_of_le_of_lt hacc1 hf4
      have hvacc2 : ValFitsW w (aEnc ℓ Pt) (.list spqrEpochLinkT) acc2 :=
        ⟨lt_of_le_of_lt (hacc_len.trans (Nat.le_succ m)) hmFit,
         fun y hy => valFitsW_of_sat (enc := aEnc ℓ Pt) w spqrEpochLinkT _ y hcap_lk (hacc_q y hy)⟩
      refine ⟨?_, ?_⟩
      · change exprFitsW _ _ _ _ ∧ exprFitsW _ _ _ _
        refine ⟨⟨trivial, hf1⟩, trivial, ⟨⟨⟨trivial, trivial⟩, ?_⟩, trivial,
          by dsimp only [Expr.eval, env_get_zero, env_get_succ]; exact lt_of_le_of_lt (Nat.succ_le_succ hacc_len) hmFit⟩⟩
        change if _ then _ else _; dsimp only [Expr.eval, env_get_zero, env_get_succ]
        refine ite_bool_prop _ (fun _ => ?_) (fun _ => trivial)
        dsimp only [exprFitsW, Expr.eval, env_get_zero, env_get_succ]
        refine ⟨trivial, ⟨trivial, ?_⟩, trivial⟩
        cases h1 : x.1 with
        | none => exact trivial
        | some sd =>
            obtain ⟨hfio, hvc, _⟩ := scalarPureOp_core (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 (.bytesLit 32 []) (by decide) () trivial
            exact ⟨trivial, ⟨trivial, hvc, hfio⟩, trivial⟩
      · dsimp only [Expr.eval, env_get_zero, env_get_succ]
        refine ⟨(Nat.sub_le _ 1).trans hacc1, Nat.succ_le_succ hacc_len, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hmem
        · refine ite_bool_cases _ _ _ (P := Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt))
            (fun _ => ⟨?_, hx.2⟩) (fun _ => hx)
          rcases h1 : x.1 with _ | sd
          · exact trivial
          · have hx1 : Sat (aEnc ℓ Pt) spqrDirT (spqrDirWorkShp ℓ Pt) sd := by have h := hx.1; rw [h1] at h; exact h
            exact ⟨hx1.1, hnil_sat, hx1.2.2⟩
        · exact hacc_q y hmem)
  refine ⟨⟨⟨hn.1, hl.1⟩, hfl.1⟩, ?_, hfl.2.2.2.1.trans (List.length_take_le 4 _), hfl.2.2.2.2⟩
  change (exprWork ctx.W.f (lExprS n) ρ + exprWork ctx.W.f (lExprS links) ρ) + exprWork ctx.W.f (.foldrB 4 _ _ _) ρ1 ≤ Bn + Bl + 2 ^ 22
  have := hfl.2.1; have := hn.2; have := hl.2.1; omega

/-- `exprFitsW` + `exprWork` + `Sat` for `liftExpr (spqrListRevExpr 2000 dflt l)` on `spqrPrevEntryT`. -/
theorem fw_spqrListRevExpr_prevEntry (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (dflt : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ CryptoVerification.E2E.Costed.spqrPrevEntryT)
    (l : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.list CryptoVerification.E2E.Costed.spqrPrevEntryT))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {Bd Bl : ℕ}
    (hd : exprFitsW w (aEnc ℓ Pt) (lExprS dflt) ρ ∧ exprWork ctx.W.f (lExprS dflt) ρ ≤ Bd)
    (hl : exprFitsW w (aEnc ℓ Pt) (lExprS l) ρ ∧ exprWork ctx.W.f (lExprS l) ρ ≤ Bl) :
    let e := lExprS (spqrListRevExpr 2000 dflt l)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Bd + Bl ∧
      Sat (aEnc ℓ Pt) (.list spqrPrevEntryT) (2000, ((1, 32), (1, 256))) (e.eval ρ) := by
  dsimp only [spqrListRevExpr, liftExpr, liftTy, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  have hf2000 := fitsW_of_lt64 ctx.hw64 (by decide : 2000 < 2 ^ 64)
  let v0 := ((lExprS dflt).eval ρ, ((lExprS l).eval ρ).take 2000)
  let ρ2 := Env.cons (t := .nat) v0.2.length (Env.cons (t := .prod spqrPrevEntryT (.list spqrPrevEntryT)) v0 ρ)
  let loadE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.nat :: .prod spqrPrevEntryT (.list spqrPrevEntryT) :: liftCtx Γ) (.prod .nat (.tbl spqrPrevEntryT)) :=
    .foldrB 2000 (.snd (.var (.succ .zero))) (.pair (.var .zero) (.tconst (.fst (.var (.succ .zero)))))
      (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
        (.pair (.var .zero) (.tset (.snd (.var (.succ (.succ .zero)))) (.var .zero) (.var (.succ .zero)))))
  have hfl1 := fw_foldrB ctx 2000 (by decide)
    (.snd (.var (.succ .zero))) (.pair (.var .zero) (.tconst (.fst (.var (.succ .zero)))))
    (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero) (.tset (.snd (.var (.succ (.succ .zero)))) (.var .zero) (.var (.succ .zero)))))
    ρ2 (fun _ => True) (fun _ _ => True) (Bl := 0) (Bz := 0) (Bf := 0)
    ⟨trivial, le_rfl, fun _ _ => trivial⟩ ⟨⟨trivial, trivial⟩, le_rfl, trivial⟩
    (fun _ _ => by dsimp only [exprWork]; omega)
    (fun _ _ _ _ _ _ => ⟨⟨⟨trivial, hf1⟩, trivial, trivial, trivial, trivial⟩, trivial⟩)
  let ρ3 := Env.cons ((Expr.snd loadE).eval ρ2) ρ2
  have hfl2 := fw_foldrB ctx 2000 (by decide) (.snd (.var (.succ (.succ .zero))))
    (.pair (.var (.succ .zero)) .nil)
    (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero)
        (.cons (.tget (.var (.succ (.succ (.succ .zero))))
            (.sub (.sub (.var (.succ (.succ (.succ (.succ .zero))))) (.nat 1)) (.var .zero)))
          (.snd (.var (.succ (.succ .zero)))))))
    ρ3 (fun _ => True) (fun m acc => acc.2.length ≤ m) (Bl := 0) (Bz := 0) (Bf := 0)
    ⟨trivial, le_rfl, fun _ _ => trivial⟩ ⟨⟨trivial, trivial⟩, le_rfl, Nat.zero_le 0⟩
    (fun _ _ => by dsimp only [exprWork]; omega)
    (fun m hm _ _ ⟨_, acc2⟩ hacc_len => by
      dsimp only [exprFitsW, Expr.eval, env_get_zero, env_get_succ]
      exact ⟨⟨⟨trivial, hf1⟩, trivial, ⟨trivial, ⟨trivial, hf1⟩, trivial⟩, trivial,
        lt_of_le_of_lt (Nat.succ_le_succ hacc_len) (fitsW_of_lt64 ctx.hw64 (by omega))⟩, Nat.succ_le_succ hacc_len⟩)
  refine ⟨⟨⟨hd.1, hf2000, hl.1⟩, trivial, hfl1.1, hfl2.1⟩, ?_,
    ⟨hfl2.2.2.trans (List.length_take_le 2000 _), fun x _ => sat_spqrPrevEntry_any x⟩⟩
  change (exprWork ctx.W.f (lExprS dflt) ρ + (0 + exprWork ctx.W.f (lExprS l) ρ)) +
      (0 + (exprWork ctx.W.f loadE ρ2 + exprWork ctx.W.f (.foldrB 2000 _ _ _) ρ3)) ≤ Bd + Bl
  have h1 := hfl1.2.1; have h2 := hfl2.2.1; have := hd.2; have := hl.2
  dsimp only [loadE] at h1 ⊢; omega

/-- `exprFitsW` + `exprWork` + `Sat` for `liftExpr (spqrPrevGetExpr entries tail atIdx curCtr maxOoo)`. -/
theorem fw_spqrPrevGetExpr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (entries : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.list CryptoVerification.E2E.Costed.spqrPrevEntryT))
    (tail : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (CryptoVerification.E2E.Costed.B 35))
    (atIdx curCtr maxOoo : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ CryptoVerification.E2E.Costed.U32)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) {Be Bt Ba Bc Bm : ℕ}
    (he : exprFitsW w (aEnc ℓ Pt) (lExprS entries) ρ ∧ exprWork ctx.W.f (lExprS entries) ρ ≤ Be)
    (ht : exprFitsW w (aEnc ℓ Pt) (lExprS tail) ρ ∧ exprWork ctx.W.f (lExprS tail) ρ ≤ Bt ∧ ((lExprS tail).eval ρ).length ≤ 2 ^ 25)
    (ha : exprFitsW w (aEnc ℓ Pt) (lExprS atIdx) ρ ∧ exprWork ctx.W.f (lExprS atIdx) ρ ≤ Ba)
    (hc : exprFitsW w (aEnc ℓ Pt) (lExprS curCtr) ρ ∧ exprWork ctx.W.f (lExprS curCtr) ρ ≤ Bc)
    (hm : exprFitsW w (aEnc ℓ Pt) (lExprS maxOoo) ρ ∧ exprWork ctx.W.f (lExprS maxOoo) ρ ≤ Bm) :
    let e := lExprS (spqrPrevGetExpr entries tail atIdx curCtr maxOoo)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Be + Bt + Ba + Bc + Bm + 2 ^ 34 ∧
      Sat (aEnc ℓ Pt) (.opt (.prod (.list spqrPrevEntryT) BV256)) ((2201, ((1, 32), (1, 256))), (1, 256)) (e.eval ρ) := by
  dsimp only [spqrPrevGetExpr, spqrPrevGetFuelExpr,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, liftExpr, liftTy,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  let v0 := (((lExprS entries).eval ρ, (lExprS tail).eval ρ), ((lExprS atIdx).eval ρ, ((lExprS curCtr).eval ρ, (lExprS maxOoo).eval ρ)))
  let ρ1 := Env.cons (t := .prod (.prod (.list spqrPrevEntryT) (B 35)) (.prod U32 (.prod U32 U32))) v0 ρ
  have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 :=
    ⟨⟨⟨exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ he.1, exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ ht.1⟩,
      exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ ha.1, exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hc.1, exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hm.1⟩, hρ⟩
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  have hlit35 := fw_scalarPureOp ctx (.bytesLit 35 []) (by decide) .unit ρ1 hρ1 trivial
  have heq35 := fw_bytesEq35 ctx (.pair (.snd (.fst (.var .zero))) (sessPureOp (.bytesLit 35 []) .unit))
    ρ1 ⟨trivial, hlit35.1⟩ ht.2.2 (by change ([] : Bytes).length ≤ 2 ^ 25; decide)
  have hc2_lit := fw_scalarPureOp ctx (.u32Lit 0xffffffff#32) rfl .unit ρ1 hρ1 trivial
  have hc2_sub := fw_scalarPureOp ctx .u32Sub rfl
    (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd (.var .zero))))) ρ1 hρ1 ⟨hc2_lit.1, trivial⟩
  have hc2 := fw_scalarPureOp ctx .u32Lt rfl
    (.pair (sessPureOp .u32Sub (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd (.var .zero))))))
      (.fst (.snd (.var .zero)))) ρ1 hρ1 ⟨hc2_sub.1, trivial⟩
  have hc3_add := fw_scalarPureOp ctx .u32Add rfl (.pair (.fst (.snd (.var .zero))) (.snd (.snd (.snd (.var .zero))))) ρ1 hρ1 ⟨trivial, trivial⟩
  have hc3 := fw_scalarPureOp ctx .u32Lt rfl
    (.pair (sessPureOp .u32Add (.pair (.fst (.snd (.var .zero))) (.snd (.snd (.snd (.var .zero))))))
      (.fst (.snd (.snd (.var .zero))))) ρ1 hρ1 ⟨hc3_add.1, trivial⟩
  let findE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.prod (.prod (.list spqrPrevEntryT) (B 35)) (.prod U32 (.prod U32 U32)) :: liftCtx Γ)
      (.prod .nat (.opt (.prod .nat BV256))) :=
    .foldrB 2201 (.fst (.fst (.var .zero)))
      (.pair (.len (.take (.nat 2201) (.fst (.fst (.var .zero))))) .none)
      (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
        (.pair (.var .zero)
          (.ite (sessPureOp .u32Eq (.pair (.fst (.var (.succ .zero))) (.fst (.snd (.var (.succ (.succ (.succ .zero))))))))
            (.some (.pair (.var .zero) (.snd (.var (.succ .zero))))) (.snd (.var (.succ (.succ .zero)))))))
  have hfl := fw_foldrB ctx 2201 (by decide)
    (.fst (.fst (.var .zero))) (.pair (.len (.take (.nat 2201) (.fst (.fst (.var .zero))))) .none)
    (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero)
        (.ite (sessPureOp .u32Eq (.pair (.fst (.var (.succ .zero))) (.fst (.snd (.var (.succ (.succ (.succ .zero))))))))
          (.some (.pair (.var .zero) (.snd (.var (.succ .zero))))) (.snd (.var (.succ (.succ .zero)))))))
    ρ1 (fun _ => True)
    (fun _ acc => acc.1 ≤ 2201 ∧ ∀ p, acc.2 = some p → p.1 ≤ 2201) (Bl := 0) (Bz := 0) (Bf := 2 ^ 19)
    ⟨trivial, le_rfl, fun _ _ => trivial⟩
    ⟨⟨⟨fitsW_of_lt64 ctx.hw64 (by decide), trivial⟩, trivial⟩, le_rfl, List.length_take_le 2201 _, fun _ h => nomatch h⟩
    (fun x _ => by
      have hu := (fw_scalarPureOp ctx .u32Eq rfl (.pair (.var .zero) (.var (.succ .zero))) (.cons x.1 (.cons v0.2.1 .nil))
        ⟨fitsW_bv ctx.hw64 (by decide) _, fitsW_bv ctx.hw64 (by decide) _, trivial⟩ ⟨trivial, trivial⟩).2
      dsimp only [exprWork, Expr.eval, env_get_zero, env_get_succ, ρ1, v0] at hu ⊢; omega)
    (fun _ _ x _ ⟨acc1, acc2⟩ ⟨hacc1, hacc2⟩ => by
      have hf2201 := fitsW_of_lt64 ctx.hw64 (by decide : 2201 < 2 ^ 64)
      have hvacc1 : Fits w acc1 := lt_of_le_of_lt hacc1 hf2201
      have hvacc2 : ValFitsW w (aEnc ℓ Pt) (.opt (.prod .nat BV256)) acc2 := by
        cases h2 : acc2 with
        | none => exact trivial
        | some p => exact ⟨lt_of_le_of_lt (hacc2 p h2) hf2201, fitsW_bv ctx.hw64 (by decide) _⟩
      have ⟨hfio, hvc, _⟩ := scalarPureOp_core (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 .u32Eq rfl
        (x.1, v0.2.1) ⟨fitsW_bv ctx.hw64 (by decide) _, fitsW_bv ctx.hw64 (by decide) _⟩
      refine ⟨⟨⟨trivial, hf1⟩, trivial, ⟨⟨⟨trivial, trivial⟩, hvc, hfio⟩, ite_bool_prop _ (fun _ => ⟨trivial, trivial⟩) (fun _ => trivial)⟩⟩, ?_⟩
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      exact ⟨(Nat.sub_le _ 1).trans hacc1,
        ite_bool_cases _ _ _ (P := fun o : Option (ℕ × BitVec 256) => ∀ p, o = some p → p.1 ≤ 2201)
          (fun _ p hp => by injection hp with hp'; subst hp'; exact (Nat.sub_le _ 1).trans hacc1) (fun _ => hacc2)⟩)
  let argsT0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (.prod (.list CryptoVerification.E2E.Costed.spqrPrevEntryT) (CryptoVerification.E2E.Costed.B 35))
      (.prod CryptoVerification.E2E.Costed.U32 (.prod CryptoVerification.E2E.Costed.U32 CryptoVerification.E2E.Costed.U32))
  let Γ_g : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    .nat :: .prod .nat CryptoVerification.E2E.Costed.BV256 :: .opt (.prod .nat CryptoVerification.E2E.Costed.BV256) :: argsT0 :: Γ
  let Γ_s : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := CryptoVerification.E2E.Costed.spqrPrevEntryT :: Γ_g
  let ρ2 : Env (liftCtx (Pt := Pt) (.opt (.prod .nat CryptoVerification.E2E.Costed.BV256) :: argsT0 :: Γ)) :=
    Env.cons ((Expr.snd findE).eval ρ1) ρ1
  let getE := lExprS (listGetExpr (Γ := Γ_g) 2201 (.var .zero) (.fst (.fst (.var (.succ (.succ (.succ .zero)))))))
  let setE := lExprS (listSetExpr (Γ := Γ_s) 2201 (.fst (.var (.succ (.succ .zero)))) (.var .zero)
    (.fst (.fst (.var (.succ (.succ (.succ (.succ .zero))))))))
  let innerE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (liftCtx (Pt := Pt) (.opt (.prod .nat CryptoVerification.E2E.Costed.BV256) :: argsT0 :: Γ))
      (.opt (.prod (.list spqrPrevEntryT) BV256)) :=
    .caseOpt (.var .zero) .none (.letE (.sub (.len (.fst (.fst (.var (.succ (.succ .zero)))))) (.nat 1))
      (.caseOpt getE .none (.some (.pair (.take (.var (.succ .zero)) setE) (.snd (.var (.succ (.succ .zero))))))))
  have hinner : exprFitsW w (aEnc ℓ Pt) innerE ρ2 ∧ exprWork ctx.W.f innerE ρ2 ≤ 0 ∧
      Sat (aEnc ℓ Pt) (.opt (.prod (.list spqrPrevEntryT) BV256)) ((2201, ((1, 32), (1, 256))), (1, 256)) (innerE.eval ρ2) := by
    dsimp only [innerE, ρ2]
    generalize ((Expr.snd findE).eval ρ1) = fRes
    cases fRes with
    | none => exact ⟨⟨trivial, trivial⟩, le_rfl, trivial⟩
    | some p =>
        dsimp only [exprFitsW, exprWork, Expr.eval, env_get_zero, env_get_succ, Option.elim]
        let ρ3 : Env (liftCtx (Pt := Pt) Γ_g) := Env.cons ((ρ1.get .zero).1.1.length - 1) (Env.cons p (Env.cons (some p) ρ1))
        have hg := fw_listGetExpr ctx (Γ := Γ_g) 2201 (by decide)
          (.var .zero) (.fst (.fst (.var (.succ (.succ (.succ .zero)))))) ρ3 (fun _ => True) (Bi := 0) (Bl := 0)
          ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl, fun _ _ => trivial⟩
        have hgw : exprWork ctx.W.f getE ρ3 ≤ 0 := hg.2.1
        cases hgv : getE.eval ρ3 with
        | none =>
            refine ⟨⟨trivial, ⟨trivial, hf1⟩, hg.1, trivial⟩, ?_, trivial⟩
            dsimp only [Option.elim]; change 0 + (0 + 0 + (exprWork _ getE ρ3 + 0)) ≤ 0; omega
        | some lastE =>
            let ρ4 : Env (liftCtx (Pt := Pt) Γ_s) := Env.cons lastE ρ3
            have hs := fw_listSetExpr ctx (Γ := Γ_s) 2201 (by decide)
              (.fst (.var (.succ (.succ .zero)))) (.var .zero) (.fst (.fst (.var (.succ (.succ (.succ (.succ .zero)))))))
              ρ4 (fun _ => True) (Bi := 0) (Bv := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl, trivial⟩ ⟨trivial, le_rfl, fun _ _ => trivial⟩
            have hsw : exprWork ctx.W.f setE ρ4 ≤ 0 := hs.2.1
            refine ⟨⟨trivial, ⟨trivial, hf1⟩, hg.1, ⟨⟨trivial, hs.1⟩, trivial⟩⟩, ?_, ?_⟩
            · dsimp only [Option.elim]; change 0 + (0 + 0 + (exprWork _ getE ρ3 + ((0 + exprWork _ setE ρ4) + 0))) ≤ 0; omega
            · exact ⟨⟨(List.length_take_le' _ _).trans hs.2.2.1, fun x _ => sat_spqrPrevEntry_any x⟩,
                ⟨le_rfl, by change (BitCodec.encode p.2).length ≤ 256; rw [encode_bv_length]⟩⟩
  refine ⟨⟨⟨⟨he.1, ht.1⟩, ha.1, hc.1, hm.1⟩, heq35.1, ite_bool_prop _ (fun _ => trivial)
    fun _ => ⟨hc2.1, ite_bool_prop _ (fun _ => trivial) fun _ => ⟨hc3.1, ite_bool_prop _ (fun _ => trivial) fun _ => ⟨hfl.1, hinner.1⟩⟩⟩⟩, ?_, ?_⟩
  · have h1 := heq35.2; have h2 := hlit35.2; have h3 := hc2.2; have h4 := hc2_sub.2; have h5 := hc2_lit.2
    have h6 := hc3.2; have h7 := hc3_add.2; have h8 := hfl.2.1; have h9 := hinner.2.1
    have hwe := he.2; have hwt := ht.2.1; have hwa := ha.2; have hwc := hc.2; have hwm := hm.2
    change ((exprWork ctx.W.f (lExprS entries) ρ + exprWork ctx.W.f (lExprS tail) ρ) +
        (exprWork ctx.W.f (lExprS atIdx) ρ + (exprWork ctx.W.f (lExprS curCtr) ρ + exprWork ctx.W.f (lExprS maxOoo) ρ))) +
        (exprWork ctx.W.f (sessPureOp (.bytesEq 35 35) _) ρ1 +
          max 0 (exprWork ctx.W.f (sessPureOp .u32Lt _) ρ1 +
            max 0 (exprWork ctx.W.f (sessPureOp .u32Lt _) ρ1 + max 0 (exprWork ctx.W.f findE ρ1 + exprWork ctx.W.f innerE ρ2)))) ≤ _
    have heq35' : exprWork ctx.W.f (sessPureOp (.bytesEq 35 35) (.pair (.snd (.fst (.var .zero))) (sessPureOp (.bytesLit 35 []) .unit))) ρ1 ≤ 2 ^ 33 + 2 ^ 19 := by
      change _ ≤ (0 + exprWork ctx.W.f (sessPureOp (.bytesLit 35 []) .unit) ρ1) + _ at h1
      change _ ≤ 0 + _ at h2
      generalize exprWork ctx.W.f (sessPureOp (.bytesEq 35 35) _) ρ1 = w1 at h1 ⊢
      generalize exprWork ctx.W.f (sessPureOp (.bytesLit 35 []) .unit) ρ1 = w2 at h1 h2
      omega
    have hc2' : exprWork ctx.W.f (sessPureOp .u32Lt (.pair (sessPureOp .u32Sub (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd (.var .zero)))))) (.fst (.snd (.var .zero))))) ρ1 ≤ 3 * 2 ^ 19 := by
      change _ ≤ (exprWork ctx.W.f (sessPureOp .u32Sub (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd (.var .zero)))))) ρ1 + 0) + _ at h3
      change _ ≤ (exprWork ctx.W.f (sessPureOp (.u32Lit 0xffffffff#32) .unit) ρ1 + 0) + _ at h4
      change _ ≤ 0 + _ at h5
      generalize exprWork ctx.W.f (sessPureOp .u32Lt _) ρ1 = w3 at h3 ⊢
      generalize exprWork ctx.W.f (sessPureOp .u32Sub _) ρ1 = w4 at h3 h4
      generalize exprWork ctx.W.f (sessPureOp (.u32Lit 0xffffffff#32) .unit) ρ1 = w5 at h4 h5
      omega
    have hc3' : exprWork ctx.W.f (sessPureOp .u32Lt (.pair (sessPureOp .u32Add (.pair (.fst (.snd (.var .zero))) (.snd (.snd (.snd (.var .zero)))))) (.fst (.snd (.snd (.var .zero)))))) ρ1 ≤ 2 * 2 ^ 19 := by
      change _ ≤ (exprWork ctx.W.f (sessPureOp .u32Add (.pair (.fst (.snd (.var .zero))) (.snd (.snd (.snd (.var .zero)))))) ρ1 + 0) + _ at h6
      change _ ≤ (0 + 0) + _ at h7
      generalize exprWork ctx.W.f (sessPureOp .u32Lt _) ρ1 = w6 at h6 ⊢
      generalize exprWork ctx.W.f (sessPureOp .u32Add _) ρ1 = w7 at h6 h7
      omega
    simp only [Nat.zero_max]
    generalize exprWork ctx.W.f (lExprS entries) ρ = we at hwe ⊢
    generalize exprWork ctx.W.f (lExprS tail) ρ = wt at hwt ⊢
    generalize exprWork ctx.W.f (lExprS atIdx) ρ = wa at hwa ⊢
    generalize exprWork ctx.W.f (lExprS curCtr) ρ = wc at hwc ⊢
    generalize exprWork ctx.W.f (lExprS maxOoo) ρ = wm at hwm ⊢
    generalize exprWork ctx.W.f (sessPureOp (.bytesEq 35 35) _) ρ1 = w1 at heq35' ⊢
    generalize exprWork ctx.W.f (sessPureOp .u32Lt (.pair (sessPureOp .u32Sub _) _)) ρ1 = w2 at hc2' ⊢
    generalize exprWork ctx.W.f (sessPureOp .u32Lt (.pair (sessPureOp .u32Add _) _)) ρ1 = w3 at hc3' ⊢
    generalize exprWork ctx.W.f findE ρ1 = w8 at h8 ⊢
    generalize exprWork ctx.W.f innerE ρ2 = w9 at h9 ⊢
    omega
  · change Sat (aEnc ℓ Pt) (.opt (.prod (.list spqrPrevEntryT) BV256)) _
      (if _ = true then none else if _ = true then none else if _ = true then none else innerE.eval ρ2)
    exact ite_bool_cases _ _ _ (P := Sat (aEnc ℓ Pt) _ _) (fun _ => trivial)
      fun _ => ite_bool_cases _ _ _ (P := Sat (aEnc ℓ Pt) _ _) (fun _ => trivial)
        fun _ => ite_bool_cases _ _ _ (P := Sat (aEnc ℓ Pt) _ _) (fun _ => trivial) fun _ => hinner.2.2

/-- `exprFitsW` + `exprWork` + `Sat` for `liftExpr (spqrPrevGcExpr entries curKey maxOoo trimSize)`. -/
theorem fw_spqrPrevGcExpr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (entries : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.list CryptoVerification.E2E.Costed.spqrPrevEntryT))
    (curKey maxOoo : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ CryptoVerification.E2E.Costed.U32)
    (trimSize : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) {Be Bc Bm Bt : ℕ}
    (he : exprFitsW w (aEnc ℓ Pt) (lExprS entries) ρ ∧ exprWork ctx.W.f (lExprS entries) ρ ≤ Be)
    (hc : exprFitsW w (aEnc ℓ Pt) (lExprS curKey) ρ ∧ exprWork ctx.W.f (lExprS curKey) ρ ≤ Bc)
    (hm : exprFitsW w (aEnc ℓ Pt) (lExprS maxOoo) ρ ∧ exprWork ctx.W.f (lExprS maxOoo) ρ ≤ Bm)
    (ht : exprFitsW w (aEnc ℓ Pt) (lExprS trimSize) ρ ∧ exprWork ctx.W.f (lExprS trimSize) ρ ≤ Bt) :
    let e := lExprS (spqrPrevGcExpr entries curKey maxOoo trimSize)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Be + Bc + Bm + Bt + 2 ^ 33 ∧
      Sat (aEnc ℓ Pt) (.opt (.list spqrPrevEntryT)) (4201, ((1, 32), (1, 256))) (e.eval ρ) := by
  dsimp only [spqrPrevGcExpr, spqrPrevGcFuelExpr,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, liftExpr, liftTy,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  have hf0 := fitsW_of_lt64 ctx.hw64 (by decide : 0 < 2 ^ 64)
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  have hf4201 := fitsW_of_lt64 ctx.hw64 (by decide : 4201 < 2 ^ 64)
  let esTake := ((lExprS entries).eval ρ).take 4201
  have hes_len : esTake.length ≤ 4201 := List.length_take_le 4201 _
  have hves : ValFitsW w (aEnc ℓ Pt) (.list spqrPrevEntryT) esTake :=
    ⟨fitsW_of_lt64 ctx.hw64 (by omega), fun _ _ => ⟨fitsW_bv ctx.hw64 (by decide) _, fitsW_bv ctx.hw64 (by decide) _⟩⟩
  let ρ1 := Env.cons (t := .prod (.list spqrPrevEntryT) (.prod U32 (.prod U32 .nat)))
    (esTake, ((lExprS curKey).eval ρ, ((lExprS maxOoo).eval ρ, (lExprS trimSize).eval ρ))) ρ
  have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 :=
    ⟨⟨hves, exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hc.1, exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hm.1,
      exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ ht.1⟩, hρ⟩
  let ρ2 := Env.cons (t := .nat) esTake.length ρ1
  have hρ2 : EnvFitsW w (aEnc ℓ Pt) ρ2 := ⟨fitsW_of_lt64 ctx.hw64 (by omega), hρ1⟩
  have hc_lt := fw_scalarPureOp ctx .u32Lt rfl (.pair (.fst (.snd (.var (.succ .zero)))) (.fst (.snd (.snd (.var (.succ .zero)))))) ρ2 hρ2 ⟨trivial, trivial⟩
  have hc_sub := fw_scalarPureOp ctx .u32Sub rfl (.pair (.fst (.snd (.var (.succ .zero)))) (.fst (.snd (.snd (.var (.succ .zero)))))) ρ2 hρ2 ⟨trivial, trivial⟩
  let horizon := (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    .u32Sub (.pair (.fst (.snd (.var (.succ .zero)))) (.fst (.snd (.snd (.var (.succ .zero))))))).eval ρ2
  let ρ3 := Env.cons horizon ρ2
  have hρ3 : EnvFitsW w (aEnc ℓ Pt) ρ3 := ⟨fitsW_bv ctx.hw64 (by decide) _, hρ2⟩
  have hd_u32 := fw_scalarPureOp ctx (.u32Lit 0#32) rfl .unit ρ3 hρ3 trivial
  have hd_bv256 := fw_scalarPureOp ctx (.bv256Lit 0#256) rfl .unit ρ3 hρ3 trivial
  let loop1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (U32 :: .nat :: .prod (.list spqrPrevEntryT) (.prod U32 (.prod U32 .nat)) :: liftCtx Γ)
      (.prod .nat (.tbl spqrPrevEntryT)) :=
    .foldrB 4201 (.fst (.var (.succ (.succ .zero))))
      (.pair (.var (.succ .zero)) (.tconst (.pair (sessPureOp (.u32Lit 0#32) .unit) (sessPureOp (.bv256Lit 0#256) .unit))))
      (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
        (.pair (.var .zero) (.tset (.snd (.var (.succ (.succ .zero)))) (.var .zero) (.var (.succ .zero)))))
  have hfl1 := fw_foldrB ctx 4201 (by decide)
    (.fst (.var (.succ (.succ .zero))))
    (.pair (.var (.succ .zero)) (.tconst (.pair (sessPureOp (.u32Lit 0#32) .unit) (sessPureOp (.bv256Lit 0#256) .unit))))
    (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero) (.tset (.snd (.var (.succ (.succ .zero)))) (.var .zero) (.var (.succ .zero)))))
    ρ3 (fun _ => True) (fun _ _ => True) (Bl := 0) (Bz := 2 ^ 20) (Bf := 0)
    ⟨trivial, le_rfl, fun _ _ => trivial⟩
    ⟨⟨trivial, hd_u32.1, hd_bv256.1⟩, by have h1 := hd_u32.2; have h2 := hd_bv256.2; dsimp only [exprWork] at h1 h2 ⊢; omega, trivial⟩
    (fun _ _ => by dsimp only [exprWork]; omega)
    (fun _ _ _ _ _ _ => ⟨⟨⟨trivial, hf1⟩, trivial, trivial, trivial, trivial⟩, trivial⟩)
  let ρ4 := Env.cons ((Expr.snd loop1E).eval ρ3) ρ3
  have hvtbl : ∀ m : (Ty.tbl (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).denote, ValFitsW w (aEnc ℓ Pt) (.tbl spqrPrevEntryT) m :=
    fun _ _ _ => ⟨fitsW_bv ctx.hw64 (by decide) _, fitsW_bv ctx.hw64 (by decide) _⟩
  have hρ4 : EnvFitsW w (aEnc ℓ Pt) ρ4 := ⟨hvtbl _, hρ3⟩
  let loop2E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.tbl spqrPrevEntryT :: U32 :: .nat :: .prod (.list spqrPrevEntryT) (.prod U32 (.prod U32 .nat)) :: liftCtx Γ)
      (.prod .nat (.prod .nat (.tbl spqrPrevEntryT))) :=
    .foldrB 4201 (.fst (.var (.succ (.succ (.succ .zero)))))
      (.pair (.nat 0) (.pair (.var (.succ (.succ .zero))) (.var .zero)))
      (.ite (.lt (.fst (.var (.succ .zero))) (.fst (.snd (.var (.succ .zero)))))
        (.ite (sessPureOp .u32Lt (.pair (.fst (.tget (.snd (.snd (.var (.succ .zero)))) (.fst (.var (.succ .zero)))))
            (.var (.succ (.succ (.succ .zero))))))
          (.letE (.sub (.fst (.snd (.var (.succ .zero)))) (.nat 1))
            (.pair (.fst (.var (.succ (.succ .zero))))
              (.pair (.var .zero) (.tset (.snd (.snd (.var (.succ (.succ .zero)))))
                (.fst (.var (.succ (.succ .zero)))) (.tget (.snd (.snd (.var (.succ (.succ .zero))))) (.var .zero))))))
          (.pair (.add (.fst (.var (.succ .zero))) (.nat 1)) (.snd (.var (.succ .zero)))))
        (.var (.succ .zero)))
  have hfl2 := fw_foldrB ctx 4201 (by decide)
    (.fst (.var (.succ (.succ (.succ .zero)))))
    (.pair (.nat 0) (.pair (.var (.succ (.succ .zero))) (.var .zero)))
    (.ite (.lt (.fst (.var (.succ .zero))) (.fst (.snd (.var (.succ .zero)))))
      (.ite (sessPureOp .u32Lt (.pair (.fst (.tget (.snd (.snd (.var (.succ .zero)))) (.fst (.var (.succ .zero)))))
          (.var (.succ (.succ (.succ .zero))))))
        (.letE (.sub (.fst (.snd (.var (.succ .zero)))) (.nat 1))
          (.pair (.fst (.var (.succ (.succ .zero))))
            (.pair (.var .zero) (.tset (.snd (.snd (.var (.succ (.succ .zero)))))
              (.fst (.var (.succ (.succ .zero)))) (.tget (.snd (.snd (.var (.succ (.succ .zero))))) (.var .zero))))))
        (.pair (.add (.fst (.var (.succ .zero))) (.nat 1)) (.snd (.var (.succ .zero)))))
      (.var (.succ .zero)))
    ρ4 (fun _ => True)
    (fun m s => s.1 ≤ m ∧ s.2.1 ≤ 4201) (Bl := 0) (Bz := 0) (Bf := 2 ^ 19)
    ⟨trivial, le_rfl, fun _ _ => trivial⟩ ⟨⟨hf0, trivial, trivial⟩, le_rfl, Nat.zero_le 0, hes_len⟩
    (fun _ s => by
      have hu := (fw_scalarPureOp ctx .u32Lt rfl (.pair (.var .zero) (.var (.succ .zero)))
        (.cons (s.2.2 s.1).1 (.cons horizon .nil))
        ⟨fitsW_bv ctx.hw64 (by decide) _, fitsW_bv ctx.hw64 (by decide) _, trivial⟩ ⟨trivial, trivial⟩).2
      dsimp only [exprWork, Expr.eval, env_get_zero, env_get_succ, ρ4, ρ3] at hu ⊢; omega)
    (fun m hm x _ ⟨s1, s21, s22⟩ ⟨hs1, hs2⟩ => by
      have hmFit : Fits w (m + 1) := fitsW_of_lt64 ctx.hw64 (by omega)
      have hu := fw_scalarPureOp ctx .u32Lt rfl
        (.pair (.fst (.tget (.snd (.snd (.var (.succ .zero)))) (.fst (.var (.succ .zero))))) (.var (.succ (.succ (.succ .zero)))))
        (Env.cons x (Env.cons (s1, (s21, s22)) ρ4))
        ⟨⟨fitsW_bv ctx.hw64 (by decide) _, fitsW_bv ctx.hw64 (by decide) _⟩,
          ⟨lt_of_le_of_lt (hs1.trans (Nat.le_succ m)) hmFit, lt_of_le_of_lt hs2 hf4201, hvtbl s22⟩, hρ4⟩
        ⟨⟨trivial, trivial⟩, trivial⟩
      refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, ?_⟩
      · change if _ then _ else _; dsimp only [Expr.eval, env_get_zero, env_get_succ]
        exact ite_bool_prop _ (fun _ => ⟨hu.1, ite_bool_prop _
          (fun _ => ⟨⟨trivial, hf1⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩)
          (fun _ => ⟨⟨trivial, hf1, by dsimp only [Expr.eval, env_get_zero, env_get_succ]; exact lt_of_le_of_lt (Nat.succ_le_succ hs1) hmFit⟩, trivial⟩)⟩)
          (fun _ => trivial)
      · dsimp only [Expr.eval, env_get_zero, env_get_succ]
        exact ite_bool_cases _ _ _ (P := fun s : ℕ × ℕ × _ => s.1 ≤ m + 1 ∧ s.2.1 ≤ 4201)
          (fun _ => ite_bool_cases _ _ _ (P := fun s : ℕ × ℕ × _ => s.1 ≤ m + 1 ∧ s.2.1 ≤ 4201)
            (fun _ => ⟨hs1.trans (Nat.le_succ m), (Nat.sub_le _ 1).trans hs2⟩) (fun _ => ⟨Nat.succ_le_succ hs1, hs2⟩))
          (fun _ => ⟨hs1.trans (Nat.le_succ m), hs2⟩))
  let ρ5 := Env.cons (loop2E.eval ρ4) ρ4
  let loop3E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.prod .nat (.prod .nat (.tbl spqrPrevEntryT)) :: .tbl spqrPrevEntryT :: U32 :: .nat :: .prod (.list spqrPrevEntryT) (.prod U32 (.prod U32 .nat)) :: liftCtx Γ)
      (.prod .nat (.list spqrPrevEntryT)) :=
    .foldrB 4201 (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
      (.pair (.var (.succ (.succ (.succ .zero)))) .nil)
      (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
        (.pair (.var .zero)
          (.ite (.lt (.var .zero) (.fst (.snd (.var (.succ (.succ (.succ .zero)))))))
            (.cons (.tget (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (.var .zero)) (.snd (.var (.succ (.succ .zero)))))
            (.snd (.var (.succ (.succ .zero)))))))
  have hfl3 := fw_foldrB ctx 4201 (by decide)
    (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
    (.pair (.var (.succ (.succ (.succ .zero)))) .nil)
    (.letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero)
        (.ite (.lt (.var .zero) (.fst (.snd (.var (.succ (.succ (.succ .zero)))))))
          (.cons (.tget (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (.var .zero)) (.snd (.var (.succ (.succ .zero)))))
          (.snd (.var (.succ (.succ .zero)))))))
    ρ5 (fun _ => True) (fun m acc => acc.2.length ≤ m) (Bl := 0) (Bz := 0) (Bf := 0)
    ⟨trivial, le_rfl, fun _ _ => trivial⟩ ⟨⟨trivial, trivial⟩, le_rfl, Nat.zero_le 0⟩
    (fun _ _ => by dsimp only [exprWork]; omega)
    (fun m hm _ _ ⟨_, acc2⟩ hacc_len => by
      dsimp only [exprFitsW, Expr.eval, env_get_zero, env_get_succ]
      exact ⟨⟨⟨trivial, hf1⟩, trivial, ⟨⟨trivial, trivial⟩, ite_bool_prop _
        (fun _ => ⟨⟨trivial, trivial⟩, trivial, lt_of_le_of_lt (Nat.succ_le_succ hacc_len) (fitsW_of_lt64 ctx.hw64 (by omega))⟩)
        (fun _ => trivial)⟩⟩,
        ite_bool_cases _ _ _ (P := fun l : List _ => l.length ≤ m + 1)
          (fun _ => Nat.succ_le_succ hacc_len) (fun _ => hacc_len.trans (Nat.le_succ m))⟩)
  refine ⟨⟨⟨⟨hf4201, he.1⟩, hc.1, hm.1, ht.1⟩, trivial, ⟨trivial, trivial⟩,
    ite_bool_prop _ (fun _ => trivial) fun _ => ⟨hc_lt.1, ite_bool_prop _ (fun _ => trivial)
      fun _ => ⟨hc_sub.1, hfl1.1, hfl2.1, hfl3.1⟩⟩⟩, ?_, ?_⟩
  · have hlt := hc_lt.2; have hsub := hc_sub.2
    have h1 := hfl1.2.1; have h2 := hfl2.2.1; have h3 := hfl3.2.1
    have hwe := he.2; have hwc := hc.2; have hwm := hm.2; have hwt := ht.2
    change ((0 + exprWork ctx.W.f (lExprS entries) ρ) +
        (exprWork ctx.W.f (lExprS curKey) ρ + (exprWork ctx.W.f (lExprS maxOoo) ρ + exprWork ctx.W.f (lExprS trimSize) ρ))) +
        (0 + (0 + max 0 (exprWork ctx.W.f (sessPureOp .u32Lt _) ρ2 +
          max 0 (exprWork ctx.W.f (sessPureOp .u32Sub _) ρ2 +
            (exprWork ctx.W.f loop1E ρ3 + (exprWork ctx.W.f loop2E ρ4 + exprWork ctx.W.f loop3E ρ5)))))) ≤ _
    change exprWork ctx.W.f (sessPureOp .u32Lt _) ρ2 ≤ 0 + 2 ^ 19 at hlt
    change exprWork ctx.W.f (sessPureOp .u32Sub _) ρ2 ≤ 0 + 2 ^ 19 at hsub
    simp only [Nat.zero_max]
    generalize exprWork ctx.W.f (lExprS entries) ρ = we at hwe ⊢
    generalize exprWork ctx.W.f (lExprS curKey) ρ = wc at hwc ⊢
    generalize exprWork ctx.W.f (lExprS maxOoo) ρ = wm at hwm ⊢
    generalize exprWork ctx.W.f (lExprS trimSize) ρ = wt at hwt ⊢
    generalize exprWork ctx.W.f (sessPureOp .u32Lt _) ρ2 = wlt at hlt ⊢
    generalize exprWork ctx.W.f (sessPureOp .u32Sub _) ρ2 = wsub at hsub ⊢
    generalize exprWork ctx.W.f loop1E ρ3 = w1 at h1 ⊢
    generalize exprWork ctx.W.f loop2E ρ4 = w2 at h2 ⊢
    generalize exprWork ctx.W.f loop3E ρ5 = w3 at h3 ⊢
    omega
  · change Sat (aEnc ℓ Pt) (.opt (.list spqrPrevEntryT)) (4201, ((1, 32), (1, 256)))
      (if _ = true then some esTake else if _ = true then none else some (loop3E.eval ρ5).2)
    exact ite_bool_cases _ _ _ (P := Sat (aEnc ℓ Pt) _ _) (fun _ => ⟨hes_len, fun x _ => sat_spqrPrevEntry_any x⟩)
      fun _ => ite_bool_cases _ _ _ (P := Sat (aEnc ℓ Pt) _ _) (fun _ => trivial)
        fun _ => ⟨hfl3.2.2.trans (List.length_take_le 4201 _), fun x _ => sat_spqrPrevEntry_any x⟩

/-- `qFree`-agnostic `ctx.OK` for any `isScalarPureOp` pure op (`≤ Ba + 2 ^ 19`). -/
theorem ok_scalarOp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (p : AtomicPureOp) (hp : isScalarPureOp p = true)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (p.dom ℓ Pt))
    {Qa : Env Γ → (p.dom ℓ Pt).denote → Prop} {Q : Env Γ → (p.cod ℓ Pt).denote → Prop} {Ba : ℕ}
    (ha : CtxOK ctx P (.ret ea) Qa Ba) (hQ : ∀ ρ x, P ρ → Qa ρ x → Q ρ (p.eval ℓ Pt x)) :
    CtxOK ctx P (.ret (sessPureOp p ea)) Q (Ba + 2 ^ 19) :=
  ok_pureOp ctx p ea ha fun ρ x hpP hqa hva => by
    obtain ⟨hfio, hvc, hbd⟩ := scalarPureOp_core (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 p hp x hva
    exact ⟨hfio, hvc, hbd, hQ ρ x hpP hqa⟩

/-- Dedicated `ctx.OK` for `.spqrAssembleMsg` (`≤ Ba + 2 ^ 23`), delivering
`Sat (aEnc ℓ Pt) (B 32) (3, 865)` (`≤ 96` bytes). -/
theorem ok_spqrAssembleMsg (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod U64 (.prod U32 (B 64)))) {Ba : ℕ}
    (ha : CtxOK ctx P (.ret ea) (fun _ x => (aEnc ℓ Pt (.bytes 64) x.2.2).length ≤ 2 ^ 20) Ba) :
    CtxOK ctx P (.ret (sessPureOp .spqrAssembleMsg ea)) (fun _ y => Sat (aEnc ℓ Pt) (B 32) (3, 865) y) (Ba + 2 ^ 23) :=
  ok_pureOp ctx .spqrAssembleMsg ea ha fun _ x _ hxlen _ => by
    have h9 := aEnc_bytes_length ℓ Pt 64 x.2.2
    have houtLen : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length ≤ 96 := List.length_take_le 96 _
    have houtEnc : (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x)).length ≤ 865 := by rw [aEnc_bytes_length]; omega
    have hio : (atomicPureOps ℓ Pt).ioW .spqrAssembleMsg x ≤ 4096 := by
      change (1 + 1 + (1 + 1 + ((x.2.2.length + 31) / 32 + 1))) + (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length + 31) / 32 + 1) ≤ 4096; omega
    exact ⟨fitsW_opFitsK ctx.hw64 ctx.hw192 hio (by decide),
      lt_of_le_of_lt houtEnc (fitsW_of_lt64 ctx.hw64 (by decide : 865 < 2 ^ 64)),
      by change 1600 * 6 + 1600 * (atomicPureOps ℓ Pt).ioW .spqrAssembleMsg x ≤ 2 ^ 23; omega,
      ⟨by show ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length + 32 - 1) / 32 ≤ 3; omega, houtEnc⟩⟩

/-- Compositional `ctx.OK` for `ctx.liftReE (.fst ea)` regardless of `qFree`. -/
theorem ok_fstE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod a b))
    {Q : Env Γ → a.denote → Prop} {Ba : ℕ}
    (ha : ctx.OK P (.ret ea) (fun ρ p => Q ρ p.1) Ba) :
    ctx.OK P (.ret (.fst ea)) Q Ba :=
  (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt.ok_fstE ctx ea ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, h1, hp⟩ => h1 ▸ hp) le_rfl

/-- Compositional `ctx.OK` for `ctx.liftReE (.snd ea)` regardless of `qFree`. -/
theorem ok_sndE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod a b))
    {Q : Env Γ → b.denote → Prop} {Ba : ℕ}
    (ha : ctx.OK P (.ret ea) (fun ρ p => Q ρ p.2) Ba) :
    ctx.OK P (.ret (.snd ea)) Q Ba :=
  (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt.ok_sndE ctx ea ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, h1, hp⟩ => h1 ▸ hp) le_rfl

/-- Compositional `ctx.OK` for `ctx.liftReE (.cons ex el)` regardless of `qFree`. -/
theorem ok_consE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {K_len : ℕ} (hK : K_len + 1 < 2 ^ 64)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ex : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (el : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list a))
    {Qx : Env Γ → a.denote → Prop} {Ql : Env Γ → List a.denote → Prop} {Bx Bl : ℕ}
    (hx : ctx.OK P (.ret ex) Qx Bx)
    (hl : ctx.OK P (.ret el) (fun ρ ys => ys.length ≤ K_len ∧ Ql ρ ys) Bl) :
    ctx.OK P (.ret (.cons ex el))
      (fun ρ zs => zs.length ≤ K_len + 1 ∧ ∃ x ys, zs = x :: ys ∧ Qx ρ x ∧ Ql ρ ys) (Bx + Bl) :=
  (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt.ok_consE ctx ex el hx hl fun _ _ _ ⟨hlen, _⟩ =>
    fitsW_of_lt64 ctx.hw64 (lt_of_le_of_lt (Nat.succ_le_succ hlen) hK)).conseq
    (fun _ h => h) (fun _ _ _ ⟨x, ys, heq, hqx, hlen, hql⟩ => ⟨heq ▸ Nat.succ_le_succ hlen, x, ys, heq, hqx, hql⟩) le_rfl

/-- Compositional `ctx.OK` for `ctx.liftReE (.ite b c d)` regardless of `qFree`. -/
theorem ok_iteE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (c d : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : CtxOK ctx P (.ret b) (fun _ _ => True) Bb)
    (hc : CtxOK ctx P (.ret c) Q Bbody) (hd : CtxOK ctx P (.ret d) Q Bbody) :
    CtxOK ctx P (.ret (.ite b c d)) Q (Bb + Bbody) :=
  Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt.ok_iteE ctx b c d hb
    (hc.conseq (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl)
    (hd.conseq (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl)

/-- Compositional `ctx.OK` for `ctx.liftReE (.caseOpt e n s)` regardless of `qFree`. -/
theorem ok_caseOptE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (n : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (s : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) t)
    {Pn : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : CtxOK ctx P (.ret e) (fun ρ v => match v with | none => Pn ρ | some x => Qa ρ x) Be)
    (hn : CtxOK ctx (fun ρ => P ρ ∧ Pn ρ) (.ret n) Q Bbody)
    (hs : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret s) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    CtxOK ctx P (.ret (.caseOpt e n s)) Q (Be + Bbody) :=
  Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt.ok_caseOptE ctx e n s he hn hs

end CtxCombinators

/-- Strengthened `GhostState` snapshot invariant preserving `pqRatchetState ≤ 352,000` bytes
(`Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) g.session.pqRatchetState`) across `init`,
`drSendC`, `drReceiveC`, and `prepRecvB0StateAtomicE`. -/
@[expose] def GhostSnapTightW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (epMax : ℕ)
    (g : GhostState Bytes) : Prop :=
  GhostSnapWFW epMax g ∧
    Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) g.session.pqRatchetState

theorem GhostSnapTightW.mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ep₁ ep₂ : ℕ}
    (hle : ep₁ ≤ ep₂) {g : GhostState Bytes} (hg : GhostSnapTightW ℓ Pt ep₁ g) :
    GhostSnapTightW ℓ Pt ep₂ g :=
  ⟨⟨hg.1.1, hg.1.2.1.trans hle, fun ep hep => (hg.1.2.2.1 ep hep).trans hle,
    hg.1.2.2.2.1, hg.1.2.2.2.2⟩, hg.2⟩

private theorem sat_prod_right {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {A B : Ty (atomicSig ℓ Pt)} {sa : Shp A} {sb₁ sb₂ : Shp B}
    {x : (Ty.prod A B).denote} (h : Sat (aEnc ℓ Pt) (.prod A B) (sa, sb₁) x)
    (hb : Sat (aEnc ℓ Pt) B sb₂ x.2) : Sat (aEnc ℓ Pt) (.prod A B) (sa, sb₂) x := ⟨h.1, hb⟩

theorem ok_ghostStateSplit_tight {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (eg : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ GhostStT) {Ba : ℕ}
    (hg : ctx.OK P (.ret eg) (fun _ g => GhostSnapTightW ℓ Pt epMax g) Ba) :
    ctx.OK P (.ret (sessPureOp .ghostStateSplit eg))
      (fun _ parts => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) parts) (Ba + 2 ^ 33) :=
  ok_pureOp ctx .ghostStateSplit eg hg fun _ g _ ⟨hgwf, hpq⟩ _ => by
    obtain ⟨hio, hfio⟩ := ghostSnapWFW_ioW_split (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 hep144 hgwf
    have hs0 := ghostSnapWFW_sat_parts (ℓ := ℓ) (Pt := Pt) hgwf
    refine ⟨hfio, ghostSnapWFW_valFitsW_parts ctx.hw64 hepFit hgwf,
      (show ∀ x : ℕ, x ≤ 2 ^ 22 → 1600 * 16 + 1600 * x ≤ 2 ^ 33 from fun _ _ => by omega) _ hio, ?_⟩
    dsimp only [ghostPartsT, ghostJoinPartsShpW]
    dsimp only [ghostPartsT, Computational.Proofs.WordRAM.Session.SpkSessOKLib.ghostSnapPartsShpW] at hs0
    change Sat (aEnc ℓ Pt) _ _ (ghostSplitEval g)
    exact sat_prod_right hs0 (sat_prod_right hs0.2 (sat_prod_right hs0.2.2
      (sat_prod_right hs0.2.2.2 (sat_prod_right hs0.2.2.2.2 (sat_prod_right hs0.2.2.2.2.2
        (sat_prod_right hs0.2.2.2.2.2.2 (sat_prod_right hs0.2.2.2.2.2.2.2
          (sat_prod_right hs0.2.2.2.2.2.2.2.2 (sat_prod_right hs0.2.2.2.2.2.2.2.2.2
            (sat_prod_right hs0.2.2.2.2.2.2.2.2.2.2 hpq))))))))))

theorem ok_ghostStateJoin_tight {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ep : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ ghostPartsT) {Ba : ℕ}
    (hp : ctx.OK P (.ret ep)
      (fun _ parts => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) parts) Ba) :
    ctx.OK P (.ret (sessPureOp .ghostStateJoin ep))
      (fun _ g => GhostSnapTightW ℓ Pt epMax g) (Ba + 2 ^ 32) :=
  (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.ok_ghostStateJoin ctx hep144
    (Qp := fun _ p => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) p.2.2.2.2.2.2.2.2.2.2.2) ep
    (hp.conseq (fun _ h => h) (fun _ _ _ hs => ⟨hs, hs.2.2.2.2.2.2.2.2.2.2.2⟩) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ ⟨hgwf, _, hEq, hpq⟩ => ⟨hgwf, hEq ▸ hpq⟩) le_rfl

end CombinatorsAndPureOps

end Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
