/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PostKemKEOK` in exported `postKem_keok`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots
-- proof-setup: allow-public-import (`SpqrQryOK` in exported `postKem_keok`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
-- proof-setup: allow-public-import (`compKindQueryCode17`, `hwFour` in exported `xq17_spqrBraidSend_le`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# `PostKemKEOK`: post-KEM tracker send step (`HaltedKindPostKemKEOK`, #67 Tr / Ch)

Untrusted, proofs only (`Computational/Proofs/`). Proves slot `(iii)` (`PostKemKEOK`) of
`HaltedKindFinishSendSlots` using `AutoCompHaltedKindKOK.PureBnd`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPostKemKEOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B BV256 BV512 Env Expr Ops Ty U32 U64 Var
  atomicE2EOps atomicPureOps atomicSig bits)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed encRandBvE
  isHeaderReceivedV1E isKeysUnsampledV1E kemCoinsT kemSentEntryT kemTrackT nextKemCoinsE pGet pSet
  stepPostKemSendE trE_c trE_e trE_sendCtr trE_sentB trE_st trMk)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (bits_le_of_le_pow
  fits_of_lt64)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK (KEOK.spqrTabled PureBnd)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindQueryCode
  compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpCod_layK_le e2eOpGuardCap e2eOpRawExt
  e2eOpSer_bits sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.conseq
  lowerKindE_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (PostKemKEOK candT
  trInT trShpLoose)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (lowerKindE_snd_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK rkPureOpW
  rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.caseOpt KEOK.letE
  compKindQueryCode17 kindUniformShp kindUniformShp_le xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK spqrAOp
  spqrAOp_tabled spqrKTag)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh (trShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Native.DesCost (layK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessDom_noTbl sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat)

/-! ## §1. Closed budget and `.spqrBraidSend` query length / `XQ` helpers -/

/-- Closed `PostKemKEOK` step budget as a function of the `.spqrBraidSend` query budget `BqBraid`,
message parameter `ℓ`, and clamp bound `_q`. -/
@[expose] def postKemB (BqBraid : ℕ) (ℓ _q : ℕ) : ℕ :=
  BqBraid + (4000 * ℓ + 600000000)

private theorem spqrBraidSend_toQ_len_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend)).denote)
    (hv1 : (aEnc ℓ Pt (.bytes 32) x.1).length ≤ 18 * ℓ + 2 ^ 21) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x)).length ≤ 18 * ℓ + 2 ^ 22 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .spqrBraidSend) (spqrAOp_tabled S ℓ Pt MP .spqrBraidSend) rfl x)
  change (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
    (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x)).length ≤ 18 * ℓ + 2 ^ 22
  refine (le_of_eq hb.symm).trans ((le_of_eq (congrArg List.length (prefixedFlatSer_bits (w := w)
    regQ_ge13 ([false, true] ++ sessOpTagBits (.spqr .spqrBraidSend))
    (sessDomTy ℓ Pt (.spqr .spqrBraidSend)) rfl x))).trans ?_)
  rw [List.length_append]
  have hpre : ([false, true] ++ sessOpTagBits (.spqr .spqrBraidSend)).length ≤ 22 := by
    have := sessOpTagBits_len_le (.spqr .spqrBraidSend) rfl; rw [List.length_append]; show 2 + _ ≤ 22; omega
  have hdom : (((sessDomTy ℓ Pt (.spqr .spqrBraidSend)).bitCodec (sessDom_noTbl _)).encode x).length =
      (aEnc ℓ Pt (.bytes 32) x.1).length + (BitCodec.encode x.2).length := by
    change (aEnc ℓ Pt (.bytes 32) x.1 ++ BitCodec.encode x.2).length = _; rw [List.length_append]
  rw [hdom, encode_bv_length x.2]; omega

/-- Closed `compKindQueryCode17.XQ + 6` bound for `.spqrBraidSend` at query-length threshold
`18 * ℓ + 2 ^ 22`. -/
theorem xq17_spqrBraidSend_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend)).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x)).length ≤ 18 * ℓ + 2 ^ 22) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x + 6 ≤
      321 * (18 * ℓ + 2 ^ 22) + 12000000000 := by
  let o := spqrAOp ℓ MP .spqrBraidSend
  let ho := spqrAOp_tabled S ℓ Pt MP .spqrBraidSend
  have hw192 : w ≤ 192 := hWin.2
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  have h1 := compKindQueryCode_XQ_static_le S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) o ho rfl rfl x
  dsimp only at h1
  have hk := e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho
  have hcap20 : e2eOpGuardCap ℓ o ≤ 1048576 := by change (2 : ℕ) ^ 20 ≤ 1048576; decide
  have hraw20 : e2eOpRawExt ℓ o 0 ≤ 1048576 := by change (2 : ℕ) ^ 20 ≤ 1048576; decide
  have hmul : (layK (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho))) + 1) * (e2eOpGuardCap ℓ o + 1) ≤
      10001 * 1048577 := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap20 1)
  change (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤
      18 * ℓ + 2 ^ 22 at hqlen
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (.inl (.inl ⟨o, ho⟩)) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
      _ + _ + 10 * w + 5500 at h1
  omega

/-! ## §2. Value-level `trShpLoose` preservation & direct `PureBnd` `.some` arm -/

private abbrev BraidAnsT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (B 32) (.prod U64 (.prod (.opt (.prod U64 BV256)) (B 64)))

private abbrev PackT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (kemTrackT ℓ Pt) (.prod .bool (.prod BV512 (candT ℓ Pt)))

private abbrev SomeCtx (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  [BraidAnsT ℓ Pt, PackT ℓ Pt]

section LooseShapes

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

omit [BitCodec Pt] in
private theorem trShpK_le_loose (k : ℕ) :
    Shp.Le (kemTrackT ℓ Pt) (trShpK ℓ Pt k) (trShpLoose ℓ Pt k) :=
  kindUniformShp_le (by omega) (by omega) (Nat.le_succ k)
    (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)) _

private theorem sat_bytes_cap20 (w' : ℕ+) (x : (B (ℓ := ℓ) (Pt := Pt) w').denote)
    (hx : (aEnc ℓ Pt (.bytes w') x).length ≤ 2 ^ 20) :
    Sat (aEnc ℓ Pt) (B (ℓ := ℓ) (Pt := Pt) w') (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) x := by
  have hlen : 9 * x.length + 1 ≤ 1048576 := by rw [aEnc_bytes_length] at hx; exact hx.trans (by decide)
  have hblk : (x.length + (w' : ℕ) - 1) / (w' : ℕ) ≤ x.length := by
    rcases Nat.eq_zero_or_pos x.length with h0 | hpos
    · rw [h0]; exact (Nat.div_eq_of_lt (by have := w'.pos; omega)).le
    · exact Nat.div_le_of_le_mul (by
        have h3 : (w' : ℕ) = ((w' : ℕ) - 1) + 1 := (Nat.sub_add_cancel w'.pos).symm
        have h4 : ((w' : ℕ) - 1) * 1 ≤ ((w' : ℕ) - 1) * x.length := Nat.mul_le_mul_left _ hpos
        have h5 : (w' : ℕ) * x.length = ((w' : ℕ) - 1) * x.length + x.length := by
          conv_lhs => rw [h3, Nat.add_mul, Nat.one_mul]
        omega)
  exact ⟨hblk.trans (by show x.length ≤ 2 * ℓ + 262144; omega), hx.trans (by show 1048576 ≤ 18 * ℓ + 4194304; omega)⟩

private theorem sat_u64_l (x : BitVec 64) :
    Sat (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) x :=
  ⟨show 1 ≤ 2 * ℓ + 2 ^ 18 by omega, by show (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 22; rw [encode_bv_length]; omega⟩

private theorem sat_u32_l (x : BitVec 32) :
    Sat (aEnc ℓ Pt) (U32 (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) x :=
  ⟨show 1 ≤ 2 * ℓ + 2 ^ 18 by omega, by show (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 22; rw [encode_bv_length]; omega⟩

private theorem sat_bv256_l (x : BitVec 256) :
    Sat (aEnc ℓ Pt) (BV256 (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) x :=
  ⟨show 1 ≤ 2 * ℓ + 2 ^ 18 by omega, by show (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 22; rw [encode_bv_length]; omega⟩

private theorem sat_bv512_l (x : BitVec 512) :
    Sat (aEnc ℓ Pt) (BV512 (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) x :=
  ⟨show 2 ≤ 2 * ℓ + 2 ^ 18 by omega, by show (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 22; rw [encode_bv_length]; omega⟩

private theorem sat_cand_loose {L N : ℕ} (cd : (candT ℓ Pt).denote) :
    Sat (aEnc ℓ Pt) (candT ℓ Pt) (kindUniformShp (2 * ℓ + 2 ^ 18) (18 * ℓ + 2 ^ 22) L N _) cd := by
  rcases cd with _ | ⟨s, r⟩
  · exact trivial
  · exact ⟨sat_bv512_l s, sat_bv256_l r⟩

private theorem sat_trCand_loose {k : ℕ} (tr : (kemTrackT ℓ Pt).denote)
    (h : Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr) (cd : (candT ℓ Pt).denote) :
    Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (trShpLoose ℓ Pt k)
      (tr.1, tr.2.1, tr.2.2.1, tr.2.2.2.1, tr.2.2.2.2.1, cd) := by
  have hm := sat_mono (aEnc ℓ Pt) _ _ _ tr (trShpK_le_loose k) h
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, sat_cand_loose cd⟩

private theorem sat_trFull_loose {k K : ℕ} (tr : (kemTrackT ℓ Pt).denote)
    (h : Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr) (qb : Bool) (c' : (kemCoinsT ℓ Pt).denote)
    (newV1 : (B (ℓ := ℓ) (Pt := Pt) 32).denote) (hv1 : (aEnc ℓ Pt (.bytes 32) newV1).length ≤ 2 ^ 20)
    (ep : BitVec 64) (pay : (B (ℓ := ℓ) (Pt := Pt) 64).denote)
    (hpay : (aEnc ℓ Pt (.bytes 64) pay).length ≤ 2 ^ 20) (ctr : BitVec 32) (epIdx : ℕ)
    (cd : (candT ℓ Pt).denote) :
    let st' := (if qb = true then tr.2.2.1.1 else newV1, if qb = true then newV1 else tr.2.2.1.2)
    let ctrQ := if qb = true then tr.2.2.2.2.1.2 else tr.2.2.2.2.1.1
    let upd := fun j => if j = epIdx then ctrQ epIdx + 1 else ctrQ j
    let sc' := (if qb = true then tr.2.2.2.2.1.1 else upd, if qb = true then upd else tr.2.2.2.2.1.2)
    Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (trShpLoose ℓ Pt k)
      (tr.1, c', st', (tr.2.2.2.1 ++ [((ep, pay), ctr)]).take K, sc', cd) := by
  intro st' ctrQ upd sc'
  have hm := sat_mono (aEnc ℓ Pt) _ _ _ tr (trShpK_le_loose k) h
  have hc' : Sat (aEnc ℓ Pt) (kemCoinsT ℓ Pt)
      (kindUniformShp (2 * ℓ + 2 ^ 18) (18 * ℓ + 2 ^ 22) (k + 1) (k + 1 + 2 ^ 32) _) c' := by
    rcases c' with _ | s | ⟨s, r⟩
    · exact trivial
    · exact sat_bv512_l s
    · exact ⟨sat_bv512_l s, sat_bv256_l r⟩
  have hsc := h.2.2.2.2.1
  refine ⟨hm.1, hc', ?_, ⟨?_, ?_⟩, ?_, sat_cand_loose cd⟩
  · cases qb <;> simp only [st', Bool.false_eq_true, ↓reduceIte]
    · exact ⟨sat_bytes_cap20 32 newV1 hv1, hm.2.2.1.2⟩
    · exact ⟨hm.2.2.1.1, sat_bytes_cap20 32 newV1 hv1⟩
  · exact (List.length_take_le' _ _).trans (by rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ h.2.2.2.1.1)
  · intro x hx; rcases List.mem_append.1 (List.mem_of_mem_take hx) with hx | hx
    · exact hm.2.2.2.1.2 x hx
    · rw [List.mem_singleton] at hx; subst hx
      exact ⟨⟨sat_u64_l ep, sat_bytes_cap20 64 pay hpay⟩, sat_u32_l ctr⟩
  · cases qb
    · refine ⟨fun j => ?_, fun j => ?_⟩
      · show upd j ≤ k + 1 + 2 ^ 32
        dsimp only [upd, ctrQ]; simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · exact (Nat.add_le_add_right (hsc.1 epIdx) 1).trans (by rw [Nat.add_right_comm]; exact le_rfl)
        · exact (hsc.1 j).trans (Nat.add_le_add_right (Nat.le_succ k) _)
      · show tr.2.2.2.2.1.2 j ≤ k + 1 + 2 ^ 32
        exact (hsc.2 j).trans (Nat.add_le_add_right (Nat.le_succ k) _)
    · refine ⟨fun j => ?_, fun j => ?_⟩
      · show tr.2.2.2.2.1.1 j ≤ k + 1 + 2 ^ 32
        exact (hsc.1 j).trans (Nat.add_le_add_right (Nat.le_succ k) _)
      · show upd j ≤ k + 1 + 2 ^ 32
        dsimp only [upd, ctrQ]; simp only [↓reduceIte]
        split
        · exact (Nat.add_le_add_right (hsc.2 epIdx) 1).trans (by rw [Nat.add_right_comm]; exact le_rfl)
        · exact (hsc.2 j).trans (Nat.add_le_add_right (Nat.le_succ k) _)

end LooseShapes

section PureSomeArm

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private theorem pb_inr {Γ} {t u} {ea : AE Γ u} {P : Env Γ → Prop} {B : ℕ}
    (h : PureBnd ℓ w Pt MP ea P B) : PureBnd ℓ w Pt MP (.inr (t := t) ea) P B :=
  let ⟨hp, hb⟩ := h; ⟨hp, hb⟩

private theorem pb_u64ToNat (hWin : RAMWordWindow w) {Γ} {P : Env Γ → Prop} {ea : AE Γ U64} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) :
    PureBnd ℓ w Pt MP ((EMB).pureE .u64ToNat ea) P (Ba + 200000) :=
  PureBnd.atomicOp hWin (Bo := 200000) .u64ToNat ea ha
    (fun _ _ => fits_of_lt64 hWin (BitVec.isLt _))
    (fun ρ _ => by
      have hb : bits (ea.eval ρ).toNat ≤ 65 := bits_le_of_le_pow (Nat.le_of_lt (BitVec.isLt _))
      change 1 + (bits (ea.eval ρ).toNat / 256 + 1) ≤ 2 ^ 40; omega)
    (fun ρ _ => by
      have hb : bits (ea.eval ρ).toNat ≤ 65 := bits_le_of_le_pow (Nat.le_of_lt (BitVec.isLt _))
      have hio : (atomicPureOps ℓ Pt).ioW .u64ToNat (ea.eval ρ) ≤ 2 := by
        change 1 + (bits (ea.eval ρ).toNat / 256 + 1) ≤ 2; omega
      have hc : (atomicPureOps ℓ Pt).cost .u64ToNat = 64 := rfl
      have hrk : rkPureOpW ℓ Pt w .u64ToNat (ea.eval ρ) =
          1600 * (atomicPureOps ℓ Pt).cost .u64ToNat + 1600 * (atomicPureOps ℓ Pt).ioW .u64ToNat (ea.eval ρ) := rfl
      rw [hrk, hc]; omega)

private theorem pb_u32OfNat (hWin : RAMWordWindow w) {Γ} {P : Env Γ → Prop} {ea : AE Γ .nat} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hLe : ∀ ρ, P ρ → ea.eval ρ ≤ 2 ^ 145) :
    PureBnd ℓ w Pt MP ((EMB).pureE .u32OfNat ea) P (Ba + 10000) :=
  PureBnd.atomicOp hWin (Bo := 10000) .u32OfNat ea ha
    (fun _ _ => fits_of_lt64 hWin (by change (BitCodec.encode (α := BitVec 32) _).length < 2 ^ 64; rw [encode_bv_length]; norm_num))
    (fun ρ hP => by
      have hb : bits (ea.eval ρ) ≤ 146 := bits_le_of_le_pow (hLe ρ hP)
      change (bits (ea.eval ρ) / 256 + 1) + 1 ≤ 2 ^ 40; omega)
    (fun ρ hP => (rkPureOpW_le_1600 ℓ Pt w .u32OfNat (ea.eval ρ)).trans (by
      have hb : bits (ea.eval ρ) ≤ 146 := bits_le_of_le_pow (hLe ρ hP)
      change 1600 * 1 + 1600 * ((bits (ea.eval ρ) / 256 + 1) + 1) ≤ 10000; omega))

private theorem pb_v1TagEq (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (tag : BitVec 8)
    {Γ} {P : Env Γ → Prop} {ea : AE Γ (B 32)} {Ba : ℕ} (ha : PureBnd ℓ w Pt MP ea P Ba)
    (hLen : ∀ ρ, P ρ → (aEnc ℓ Pt (.bytes 32) (ea.eval ρ)).length ≤ 18 * ℓ + 2 ^ 21) :
    PureBnd ℓ w Pt MP
      ((EMB).pureE (.bytesEq 1 1) (.pair ((EMB).pureE (.bytesTakeK 32 1) ea) ((EMB).pureE (.bytesLit 1 [tag]) .unit)))
      P (Ba + (200 * ℓ + 20000000)) := by
  have htk : PureBnd ℓ w Pt MP ((EMB).pureE (.bytesTakeK 32 1) ea) P (Ba + (200 * ℓ + 19000000)) :=
    PureBnd.atomicOp hWin (Bo := 200 * ℓ + 19000000) (.bytesTakeK 32 1) ea ha
      (fun ρ _ => fits_of_lt64 hWin (by
        change (aEnc ℓ Pt (.bytes 1) (List.take 1 _)).length < 2 ^ 64
        rw [aEnc_bytes_length]; have := List.length_take_le 1 (ea.eval ρ); omega))
      (fun ρ hP => by
        have h1 := hLen ρ hP; rw [aEnc_bytes_length] at h1
        have h2 := List.length_take_le 1 (ea.eval ρ)
        change ((ea.eval ρ).length + 31) / 32 + 1 + (((List.take 1 (ea.eval ρ)).length + 31) / 32 + 1) ≤ 2 ^ 40; omega)
      (fun ρ hP => (rkPureOpW_le_1600 ℓ Pt w (.bytesTakeK 32 1) (ea.eval ρ)).trans (by
        have h1 := hLen ρ hP; rw [aEnc_bytes_length] at h1
        have h2 := List.length_take_le 1 (ea.eval ρ)
        dsimp only [atomicPureOps, compSz, Ops.ioW, Ty.io, AtomicPureOp.cost, AtomicPureOp.eval,
          AtomicSort.io, PNat.val_ofNat]; omega))
  have hlit : PureBnd ℓ w Pt MP ((EMB).pureE (.bytesLit 1 [tag]) .unit) P 20000 :=
    (PureBnd.atomicOp hWin (Bo := 20000) (.bytesLit 1 [tag]) .unit (PureBnd.zeroWork hWin .unit rfl)
      (fun _ _ => fits_of_lt64 hWin (by change (aEnc ℓ Pt (.bytes 1) [tag]).length < 2 ^ 64; rw [aEnc_bytes_length]; norm_num))
      (fun _ _ => by change 1 + (([tag] : List (BitVec 8)).length + 31) / 32 + 1 ≤ 2 ^ 40; norm_num)
      (fun _ _ => (rkPureOpW_le_1600 ℓ Pt w (.bytesLit 1 [tag]) ()).trans (by
        dsimp only [atomicPureOps, compSz, Ops.ioW, Ty.io, AtomicPureOp.cost, AtomicPureOp.eval,
          AtomicSort.io, PNat.val_ofNat]; simp only [List.length_singleton]; norm_num))).mono (by omega)
  refine (PureBnd.atomicOp hWin (Bo := 50000) (.bytesEq 1 1) _ (PureBnd.pair htk hlit)
    (fun _ _ => trivial)
    (fun ρ _ => by
      have h2 := List.length_take_le 1 (ea.eval ρ)
      change (1 + (((List.take 1 (ea.eval ρ)).length + 31) / 32 + 1) +
        ((([tag] : List (BitVec 8)).length + 31) / 32 + 1)) + 1 ≤ 2 ^ 40; simp only [List.length_singleton]; omega)
    (fun ρ _ => by
      have hbl := Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra_bytes_le
        w (List.take 1 (ea.eval ρ)) [tag]
      have hmin : min (List.take 1 (ea.eval ρ)).length ([tag] : List (BitVec 8)).length / w ≤ 1 :=
        (Nat.div_le_self _ _).trans (Nat.min_le_right _ _)
      exact hbl.trans (by omega))).mono (by omega)

private theorem pb_encRandBv (hWin : RAMWordWindow w) {Γ} {P : Env Γ → Prop} {ea : AE Γ BV512} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) :
    PureBnd ℓ w Pt MP (encRandBvE EMB ea) P (Ba + 500000) := by
  unfold encRandBvE
  have hcb : ∀ x : BitVec 512, (AtomicPureOp.eval ℓ Pt .bv512ToBytes64 x).length = 64 :=
    fun x => CryptoVerification.LibsignalSpqrV1.coinBytes_length x
  have h1 : PureBnd ℓ w Pt MP ((EMB).pureE .bv512ToBytes64 ea) P (Ba + 200000) :=
    PureBnd.atomicOp hWin (Bo := 200000) .bv512ToBytes64 ea ha
      (fun ρ _ => fits_of_lt64 hWin (by
        change (aEnc ℓ Pt (.bytes 64) (AtomicPureOp.eval ℓ Pt .bv512ToBytes64 (ea.eval ρ))).length < 2 ^ 64
        rw [aEnc_bytes_length, hcb]; norm_num))
      (fun ρ _ => by
        change 2 + ((AtomicPureOp.eval ℓ Pt .bv512ToBytes64 (ea.eval ρ)).length + 31) / 32 + 1 ≤ 2 ^ 40
        rw [hcb]; norm_num)
      (fun ρ _ => by
        have hio : (atomicPureOps ℓ Pt).ioW .bv512ToBytes64 (ea.eval ρ) ≤ 6 := by
          change 2 + (((AtomicPureOp.eval ℓ Pt .bv512ToBytes64 (ea.eval ρ)).length + 31) / 32 + 1) ≤ 6
          rw [hcb]; norm_num
        have hc : (atomicPureOps ℓ Pt).cost .bv512ToBytes64 = 64 := rfl
        have hrk : rkPureOpW ℓ Pt w .bv512ToBytes64 (ea.eval ρ) =
            1600 * (atomicPureOps ℓ Pt).cost .bv512ToBytes64 + 1600 * (atomicPureOps ℓ Pt).ioW .bv512ToBytes64 (ea.eval ρ) := rfl
        rw [hrk, hc]; omega)
  have h2 : PureBnd ℓ w Pt MP ((EMB).pureE (.bytesTakeK 64 32) ((EMB).pureE .bv512ToBytes64 ea)) P (Ba + 400000) :=
    (PureBnd.atomicOp hWin (Bo := 200000) (.bytesTakeK 64 32) _ h1
      (fun ρ _ => fits_of_lt64 hWin (by
        change (aEnc ℓ Pt (.bytes 32) (List.take 32 _)).length < 2 ^ 64
        rw [aEnc_bytes_length]; have := List.length_take_le 32 (((EMB).pureE .bv512ToBytes64 ea).eval ρ); omega))
      (fun ρ _ => by
        have hl : (((EMB).pureE .bv512ToBytes64 ea).eval ρ).length = 64 := hcb (ea.eval ρ)
        have htk := List.length_take_le 32 (((EMB).pureE .bv512ToBytes64 ea).eval ρ)
        change ((((EMB).pureE .bv512ToBytes64 ea).eval ρ).length + 31) / 32 + 1 +
          (((List.take 32 (((EMB).pureE .bv512ToBytes64 ea).eval ρ)).length + 31) / 32 + 1) ≤ 2 ^ 40; omega)
      (fun ρ _ => by
        let bs := ((EMB).pureE .bv512ToBytes64 ea).eval ρ
        have hl : bs.length = 64 := hcb (ea.eval ρ)
        have htk := List.length_take_le 32 bs
        have hio : (atomicPureOps ℓ Pt).ioW (.bytesTakeK 64 32) bs ≤ 6 := by
          change ((bs.length + 31) / 32 + 1) + (((List.take 32 bs).length + 31) / 32 + 1) ≤ 6; omega
        have hc : (atomicPureOps ℓ Pt).cost (.bytesTakeK 64 32) = 96 := rfl
        have hrk : rkPureOpW ℓ Pt w (.bytesTakeK 64 32) bs =
            1600 * (atomicPureOps ℓ Pt).cost (.bytesTakeK 64 32) + 1600 * (atomicPureOps ℓ Pt).ioW (.bytesTakeK 64 32) bs := rfl
        rw [hrk, hc]; omega)).mono (by omega)
  exact (PureBnd.atomicOp hWin (Bo := 100000) .bytesToBv256 _ h2
    (fun _ _ => fits_of_lt64 hWin (by change (BitCodec.encode (α := BitVec 256) _).length < 2 ^ 64; rw [encode_bv_length]; norm_num))
    (fun ρ _ => by
      have htk := List.length_take_le 32 (((EMB).pureE .bv512ToBytes64 ea).eval ρ)
      change (((List.take 32 (((EMB).pureE .bv512ToBytes64 ea).eval ρ)).length + 31) / 32 + 1) + 1 ≤ 2 ^ 40; omega)
    (fun ρ _ => by
      let bs := ((EMB).pureE (.bytesTakeK 64 32) ((EMB).pureE .bv512ToBytes64 ea)).eval ρ
      have htk : bs.length ≤ 32 := List.length_take_le 32 _
      have hio : (atomicPureOps ℓ Pt).ioW .bytesToBv256 bs ≤ 4 := by
        change ((bs.length + 31) / 32 + 1) + 1 ≤ 4; omega
      have hc : (atomicPureOps ℓ Pt).cost .bytesToBv256 = 32 := rfl
      have hrk : rkPureOpW ℓ Pt w .bytesToBv256 bs =
          1600 * (atomicPureOps ℓ Pt).cost .bytesToBv256 + 1600 * (atomicPureOps ℓ Pt).ioW .bytesToBv256 bs := rfl
      rw [hrk, hc]; omega)).mono (by omega)

/-- The `.some` branch expression of `stepPostKemSendE` on `SomeCtx ℓ Pt`. -/
private def postKemSomeE (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) (q : ℕ) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (SomeCtx ℓ Pt)
      (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) :=
  let emb := e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  let tr1 : Expr _ (SomeCtx ℓ Pt) (kemTrackT ℓ Pt) := .fst .v1
  let q1 : Expr _ (SomeCtx ℓ Pt) .bool := .fst (.snd .v1)
  let rq1 : Expr _ (SomeCtx ℓ Pt) BV512 := .fst (.snd (.snd .v1))
  let cand1 : Expr _ (SomeCtx ℓ Pt) (candT ℓ Pt) := .snd (.snd (.snd .v1))
  let newV1 := Expr.fst .v0
  let msgEpoch := Expr.fst (.snd .v0)
  let payloadSuffix := Expr.snd (.snd (.snd .v0))
  let epIdx := Expr.sub (emb.pureE .u64ToNat msgEpoch) (.nat 1)
  let ctrTblQ := pGet (trE_sendCtr tr1) q1
  let n1 := Expr.add (.tget ctrTblQ epIdx) (.nat 1)
  let ctrBv := emb.pureE .u32OfNat n1
  let newEntry : Expr _ (SomeCtx ℓ Pt) (kemSentEntryT ℓ Pt) := .pair (.pair msgEpoch payloadSuffix) ctrBv
  let sentB' := Expr.appendL (q + 1) (trE_sentB tr1) (.cons newEntry .nil)
  let sendCtr' := pSet (trE_sendCtr tr1) q1 (.tset ctrTblQ epIdx n1)
  let st' := pSet (trE_st tr1) q1 newV1
  let c' := nextKemCoinsE emb (trE_c tr1) (pGet (trE_st tr1) q1) rq1
  let trFull := trMk (trE_e tr1) c' st' sentB' sendCtr' cand1
  let trCandOnly1 := trMk (trE_e tr1) (trE_c tr1) (trE_st tr1) (trE_sentB tr1) (trE_sendCtr tr1) cand1
  .pair trFull trCandOnly1

private theorem postKemSome_keok {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (k q : ℕ) (hℓ : ℓ < 10 ^ 6) (hk144 : k + 1 ≤ 2 ^ 144) (hFq : Fits w (q + k + 2 ^ 33))
    {P : Env (SomeCtx ℓ Pt) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (BraidAnsT ℓ Pt) (ofCapAndNat (2 ^ 20) 0 (BraidAnsT ℓ Pt)) (envHd ρ) ∧
      Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd (envTl ρ)).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (postKemSomeE ℓ Pt MP q)
      (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧
        Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2)
      (4000 * ℓ + 600000000) := by
  have hF1 : Fits w 1 := fits_of_lt64 hWin (by decide)
  have hFq1 : Fits w (q + 1) := lt_of_le_of_lt (by omega) hFq
  have hEpIdx : PureBnd ℓ w Pt MP
      (.sub ((EMB).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1)) P 200000 :=
    (PureBnd.sub (pb_u64ToNat hWin (PureBnd.zeroWork hWin _ rfl)) (PureBnd.nat 1 hF1)).mono (by omega)
  have hCtrQ : ∀ (ρ : Env (SomeCtx ℓ Pt)), P ρ → ∀ idx,
      (pGet (trE_sendCtr (.fst .v1 : AE (SomeCtx ℓ Pt) _)) (.fst (.snd .v1))).eval ρ idx ≤ k + 2 ^ 32 := by
    intro ρ hp idx; rcases ρ with _ | ⟨_, _ | ⟨⟨tr, qb, _, _⟩, ⟨⟩⟩⟩
    have hsc := (hP _ hp).2.2.2.2.2.1
    cases qb
    · exact hsc.1 idx
    · exact hsc.2 idx
  have hN1 : PureBnd ℓ w Pt MP
      (.add (.tget (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
        (.sub ((EMB).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1)) P 200000 :=
    (PureBnd.add (PureBnd.tget (PureBnd.zeroWork hWin _ rfl) hEpIdx) (PureBnd.nat 1 hF1)
      fun ρ hp => lt_of_le_of_lt (Nat.add_le_add_right (hCtrQ ρ hp _) 1) (by
        have : k + 2 ^ 32 + 1 ≤ q + k + 2 ^ 33 := by omega
        exact lt_of_le_of_lt this hFq)).mono (by omega)
  have hCtrBv : PureBnd ℓ w Pt MP
      ((EMB).pureE .u32OfNat (.add (.tget (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
        (.sub ((EMB).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1))) P 210000 :=
    pb_u32OfNat hWin hN1 fun ρ hp => by
      have h32 : (2 : ℕ) ^ 32 ≤ 2 ^ 144 := Nat.pow_le_pow_right (by decide) (by decide)
      have h145 : (2 : ℕ) ^ 144 + 2 ^ 144 = 2 ^ 145 := by rw [← Nat.two_mul, ← Nat.pow_succ']
      exact (Nat.add_le_add_right (hCtrQ ρ hp _) 1).trans (by
        rw [Nat.add_right_comm]; exact (Nat.add_le_add hk144 h32).trans h145.le)
  have hv1Len : ∀ (ρ : Env (SomeCtx ℓ Pt)), P ρ →
      (aEnc ℓ Pt (.bytes 32) ((pGet (trE_st (.fst .v1 : AE (SomeCtx ℓ Pt) _)) (.fst (.snd .v1))).eval ρ)).length ≤ 18 * ℓ + 2 ^ 21 := by
    intro ρ hp; rcases ρ with _ | ⟨_, _ | ⟨⟨tr, qb, _, _⟩, ⟨⟩⟩⟩
    have htr := (hP _ hp).2
    dsimp only [pGet, trE_st, Expr.v1, Expr.eval, Env.get]
    cases qb
    · exact htr.2.2.1.1.2
    · exact htr.2.2.1.2.2
  have hCoins : PureBnd ℓ w Pt MP
      (nextKemCoinsE EMB (trE_c (.fst .v1)) (pGet (trE_st (.fst .v1)) (.fst (.snd .v1))) (.fst (.snd (.snd .v1))))
      P (400 * ℓ + 45000000) := by
    unfold nextKemCoinsE isKeysUnsampledV1E isHeaderReceivedV1E
    refine (PureBnd.letE (PureBnd.zeroWork hWin _ rfl)
      (PureBnd.caseSum (PureBnd.zeroWork hWin _ rfl)
        (PureBnd.ite
          (pb_v1TagEq hWin hℓ 0x0a#8 (PureBnd.zeroWork hWin _ rfl) fun ρ ⟨⟨hp, heq⟩, _⟩ => by
            have h := hv1Len (envTl (envTl ρ)) hp
            rcases ρ with _ | ⟨_, _ | ⟨_, ρ0⟩⟩
            simp only [Expr.eval, Expr.v1, Env.get, envHd, envTl] at heq h ⊢; rw [heq]; exact h)
          (PureBnd.zeroWork hWin _ rfl) (PureBnd.zeroWork hWin _ rfl))
        (PureBnd.caseSum (PureBnd.zeroWork hWin _ rfl)
          (PureBnd.ite
            (pb_v1TagEq hWin hℓ 0x3a#8 (PureBnd.zeroWork hWin _ rfl) fun ρ ⟨⟨⟨hp, heq⟩, _⟩, _⟩ => by
              have h := hv1Len (envTl (envTl (envTl ρ))) hp
              rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ0⟩⟩⟩
              simp only [Expr.eval, Expr.v2, Env.get, envHd, envTl] at heq h ⊢; rw [heq]; exact h)
            (pb_inr (pb_inr (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
              (pb_encRandBv hWin (PureBnd.zeroWork hWin _ rfl)))))
            (PureBnd.zeroWork hWin _ rfl))
          (PureBnd.zeroWork hWin _ rfl)))).mono (by omega)
  have hTset : PureBnd ℓ w Pt MP
      (.tset (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
        (.sub ((EMB).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1))
        (.add (.tget (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
          (.sub ((EMB).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1))) P 400000 :=
    (PureBnd.tset (PureBnd.zeroWork hWin (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) rfl)
      hEpIdx hN1).mono (by omega)
  have hPb : PureBnd ℓ w Pt MP (postKemSomeE ℓ Pt MP q) P (4000 * ℓ + 600000000) := by
    unfold postKemSomeE trMk pSet
    have h0 := PureBnd.pair
      (PureBnd.pair (PureBnd.zeroWork hWin (trE_e (.fst .v1)) rfl)
        (PureBnd.pair hCoins
          (PureBnd.pair (PureBnd.zeroWork hWin (pSet (trE_st (.fst .v1)) (.fst (.snd .v1)) (.fst .v0)) rfl)
            (PureBnd.pair
              (PureBnd.appendL (q + 1) hFq1 (PureBnd.zeroWork hWin (trE_sentB (.fst .v1)) rfl)
                (PureBnd.cons
                  (PureBnd.pair (PureBnd.zeroWork hWin (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) rfl) hCtrBv)
                  (PureBnd.zeroWork hWin (.nil (t := kemSentEntryT ℓ Pt)) rfl) (fun _ _ => by simpa [Expr.eval] using hF1)))
              (PureBnd.pair
                (PureBnd.letE
                  (PureBnd.pair (PureBnd.zeroWork hWin (trE_sendCtr (.fst .v1)) rfl)
                    (PureBnd.pair (PureBnd.zeroWork hWin (.fst (.snd .v1)) rfl) hTset))
                  (PureBnd.zeroWork hWin
                    (.pair (.ite (.fst (.snd .v0)) (.fst (.fst .v0)) (.snd (.snd .v0)))
                      (.ite (.fst (.snd .v0)) (.snd (.snd .v0)) (.snd (.fst .v0)))) rfl))
                (PureBnd.zeroWork hWin (.snd (.snd (.snd .v1))) rfl))))))
      (PureBnd.zeroWork hWin (trMk (trE_e (.fst .v1)) (trE_c (.fst .v1)) (trE_st (.fst .v1))
        (trE_sentB (.fst .v1)) (trE_sendCtr (.fst .v1)) (.snd (.snd (.snd .v1)))) rfl)
    refine h0.mono ?_; omega
  exact hPb.toKEOK_post fun ρ hp => by
    rcases ρ with _ | ⟨v, _ | ⟨⟨tr, qb, rq, cd'⟩, ⟨⟩⟩⟩
    obtain ⟨hv, htr⟩ := hP _ hp
    dsimp only [postKemSomeE, pGet, pSet, trMk, trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr,
      Expr.v0, Expr.v1, Expr.eval, Env.get]
    exact ⟨sat_trFull_loose tr htr qb _ v.1 hv.1.2 v.2.1 v.2.2.2 hv.2.2.2.2 _ _ cd',
      sat_trCand_loose tr htr cd'⟩

end PureSomeArm

/-! ## §3. Non-query-free `KEOK.snd` and main `postKem_keok` certificate -/

section MainCert

private theorem keok_snd_nq {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod a b)}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.snd ea) = false)
    {Q : Env Γ → b.denote → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea (fun ρ p => Q ρ p.2) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.snd ea) Q Ba := by
  unfold KEOK at ha ⊢; rw [lowerKindE_snd_nq S ℓ MP w (hwPos hWin) ea hq]
  exact (ha.bind (KindOK.ret _ _ _ (e := .snd (.var .zero)) (B := 0) (fun _ _ _ => trivial)
    (fun ρ' ⟨_, hq'⟩ _ => by rcases ρ' with _ | ⟨_, _⟩; exact hq') (fun _ _ _ => le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private def postKemBodyGen (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Δ : List (Ty (atomicSig ℓ Pt))) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (PackT ℓ Pt :: Δ) (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) :=
  let emb := e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  let tr0 : Expr _ _ (kemTrackT ℓ Pt) := .fst .v0
  let q0 : Expr _ _ .bool := .fst (.snd .v0)
  let rq0 : Expr _ _ BV512 := .fst (.snd (.snd .v0))
  let cand0 : Expr _ _ (.opt (.prod BV512 BV256)) := .snd (.snd (.snd .v0))
  let trCandOnly := trMk (trE_e tr0) (trE_c tr0) (trE_st tr0) (trE_sentB tr0) (trE_sendCtr tr0) cand0
  .caseOpt (.snd (emb.spqrE .spqrBraidSend (.pair (pGet (trE_st tr0) q0) rq0)))
    (.pair trCandOnly trCandOnly)
    (let tr1 : Expr _ _ (kemTrackT ℓ Pt) := .fst .v1
     let q1 : Expr _ _ .bool := .fst (.snd .v1)
     let rq1 : Expr _ _ BV512 := .fst (.snd (.snd .v1))
     let cand1 : Expr _ _ (.opt (.prod BV512 BV256)) := .snd (.snd (.snd .v1))
     let epIdx := Expr.sub (emb.pureE .u64ToNat (.fst (.snd .v0))) (.nat 1)
     let ctrTblQ := pGet (trE_sendCtr tr1) q1
     let n1 := Expr.add (.tget ctrTblQ epIdx) (.nat 1)
     let newEntry : Expr _ _ (kemSentEntryT ℓ Pt) :=
       .pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) (emb.pureE .u32OfNat n1)
     let trFull := trMk (trE_e tr1) (nextKemCoinsE emb (trE_c tr1) (pGet (trE_st tr1) q1) rq1)
       (pSet (trE_st tr1) q1 (.fst .v0))
       (.appendL (q + 1) (trE_sentB tr1) (.cons newEntry .nil))
       (pSet (trE_sendCtr tr1) q1 (.tset ctrTblQ epIdx n1)) cand1
     let trCandOnly1 := trMk (trE_e tr1) (trE_c tr1) (trE_st tr1) (trE_sentB tr1) (trE_sendCtr tr1) cand1
     .pair trFull trCandOnly1)

private def wk1 {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {Δ : List (Ty S₀)} :
    ∀ ⦃u⦄, Var [a] u → Var (a :: Δ) u
  | _, .zero => .zero
  | _, .succ v => nomatch v

private theorem stepPostKemSendE_eq_letE {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Γ : List (Ty (atomicSig ℓ Pt))) :
    stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
      (Γ := candT ℓ Pt :: trInT ℓ Pt :: Γ) (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0 =
    .letE (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.pair (.snd (.snd .v1)) .v0)))
      (postKemBodyGen ℓ Pt MP q (candT ℓ Pt :: trInT ℓ Pt :: Γ)) := rfl

private theorem postKemBodyGen_renameM {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Δ : List (Ty (atomicSig ℓ Pt))) :
    (postKemBodyGen ℓ Pt MP q []).renameM (wk1 (Δ := Δ)) = postKemBodyGen ℓ Pt MP q Δ := rfl

private theorem postKemBody_keok_closed {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {BqBraid : ℕ}
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidSend (18 * ℓ + 2 ^ 22) BqBraid)
    (k q : ℕ) (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 17)
    (hk144 : k + 1 ≤ 2 ^ 144) (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ₁ : Env [PackT ℓ Pt] => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ₁).1)
      (postKemBodyGen ℓ Pt MP q [])
      (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧
        Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2)
      (postKemB BqBraid ℓ q) := by
  unfold postKemBodyGen postKemB
  refine KEOK.caseOpt (Be := BqBraid) (Bbody := 4000 * ℓ + 600000000)
    (Qe := fun _ (o : Option (BraidAnsT ℓ Pt).denote) =>
      ∀ a, o = some a → Sat (aEnc ℓ Pt) (BraidAnsT ℓ Pt) (ofCapAndNat (2 ^ 20) 0 (BraidAnsT ℓ Pt)) a)
    ?he ?hn ?hs
  case he =>
    refine keok_snd_nq rfl (KEOK.conseq
      (KEOK.spqrTabled hWin hℓ (hcap.trans (by decide)) .spqrBraidSend hBraid _
        (Qa := fun _ p => (aEnc ℓ Pt (.bytes 32) p.1).length ≤ 18 * ℓ + 2 ^ 21) (Ba := 0)
        (KEOK.struct _ rfl fun ρ₁ hp => by
          rcases ρ₁ with _ | ⟨⟨tr, qb, rq, cd⟩, ⟨⟩⟩
          dsimp only [pGet, trE_st, Expr.v0, Expr.eval, Env.get]
          cases qb
          · exact hp.2.2.1.1.2
          · exact hp.2.2.1.2.2)
        (fun _ p _ hp => spqrBraidSend_toQ_len_le S ℓ w Pt MP hWin p hp)
        (fun _ _ y _ _ hsy a ha => by rcases y with ⟨_, o⟩; dsimp only at ha; subst ha; exact hsy.2))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
  case hn =>
    exact KEOK.mono (B := 0) (KEOK.struct _ rfl fun ρ₁ hp => by
      rcases ρ₁ with _ | ⟨⟨tr, _, _, cd⟩, ⟨⟩⟩; exact ⟨sat_trCand_loose tr hp.1 cd, sat_trCand_loose tr hp.1 cd⟩)
      (Nat.zero_le _)
  case hs =>
    exact postKemSome_keok k q hℓ hk144 hFq fun ρ₂ hp => by
      rcases ρ₂ with _ | ⟨v, _ | ⟨x, ⟨⟩⟩⟩; exact ⟨hp.2 v rfl, hp.1⟩

private theorem keok_of_eq {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e₁ e₂ : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    (he : e₁ = e₂) {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e₂ Q B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e₁ Q B := he ▸ h

private theorem keok_of_renameM {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {e₁ : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {e₂ : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Δ t}
    (he : e₁.renameM ξ = e₂) {P₁ : Env Γ → Prop} {P₂ : Env Δ → Prop}
    {Q₁ : Env Γ → t.denote → Prop} {Q₂ : Env Δ → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P₁ e₁ Q₁ B)
    (hmap : ∀ ρ', P₂ ρ' →
      _root_.Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P₁ ρ ∧
        _root_.Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ u (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ ∀ y, Q₁ ρ y → Q₂ ρ' y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P₂ e₂ Q₂ B := by
  refine he ▸ ?_
  unfold KEOK; rw [lowerKindE_renameM]; exact h.renameM ξ hmap

private theorem env_get_v1 {S₀ : _root_.ReductionDsl.Sig} {a b : Ty S₀} {Γ : List (Ty S₀)}
    (ρ : Env (a :: b :: Γ)) : ρ.get (Var.succ Var.zero) = envHd (envTl ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl

private theorem envFitsW_hd {S₀ : _root_.ReductionDsl.Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {a : Ty S₀} {Δ : List (Ty S₀)}
    {ρ : Env (a :: Δ)}
    (h : _root_.Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w enc ρ) :
    _root_.Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w enc (.cons (envHd ρ) .nil) := by
  cases ρ; exact ⟨h.1, trivial⟩

private theorem wk1_env_get {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {Δ : List (Ty S₀)}
    (ρ' : Env (a :: Δ)) :
    ∀ u (v : Var [a] u), ρ'.get (wk1 v) = (Env.cons (envHd ρ') .nil).get v := by
  cases ρ'
  intro u v
  rcases v with _ | v
  · rfl
  · nomatch v

/-- **`postKem_keok`**: closes `PostKemKEOK` at budget `postKemB BqBraid`. -/
theorem postKem_keok (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)
    (BqBraid : ℕ)
    (_hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidSend (18 * ℓ + 2 ^ 22) BqBraid) :
    PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom (postKemB BqBraid) := by
  intro k q hℓ hcap hk144 hFq Γ P hP
  refine keok_of_eq (stepPostKemSendE_eq_letE MP q Γ) ?_
  refine KEOK.mono (KEOK.letE (Ba := 0) (Bb := postKemB BqBraid ℓ q)
    (Qa := fun _ (x : (PackT ℓ Pt).denote) => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) x.1)
    (KEOK.struct _ rfl fun ρ hp => by
      dsimp only [Expr.v0, Expr.v1, Expr.eval]; rw [env_get_v1]; exact hP ρ hp) ?_)
    (Nat.zero_add _).le
  exact keok_of_renameM (wk1 (Δ := candT ℓ Pt :: trInT ℓ Pt :: Γ))
    (postKemBodyGen_renameM MP q (candT ℓ Pt :: trInT ℓ Pt :: Γ))
    (postKemBody_keok_closed hWin hBraid k q hℓ hcap hk144 hFq)
    (fun ρ' hp' hρ' => ⟨.cons (envHd ρ') .nil, hp'.2, envFitsW_hd hρ', wk1_env_get ρ', fun _ hy => hy⟩)

end MainCert

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPostKemKEOK
