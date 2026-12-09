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
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-! # `PostKemKEOK`: post-KEM tracker send step (`HaltedKindPostKemKEOK`) -/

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
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_bytes_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindQueryCode
  compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpCod_layK_le e2eOpGuardCap e2eOpRawExt
  e2eOpSer_bits sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.conseq
  lowerKindE_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (PostKemKEOK candT
  trInT trShpLoose)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (lowerKindE_snd_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK pureifyExpr
  rkPureOpW rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.caseOpt KEOK.letE
  KEOK.pure compKindQueryCode17 kindUniformShp kindUniformShp_le xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK spqrAOp
  spqrAOp_tabled spqrKTag)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh (trShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (KEOK.tabledOpLay
  bits_le_of_le_pow fits_of_lt64 fits_opFitsK_of_le40)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.DesCost (layK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessDom_noTbl sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat)

/-- Closed `PostKemKEOK` step budget as a function of the `.spqrBraidSend` query budget `BqBraid`,
message parameter `ℓ`, and clamp bound `_q`. -/
@[expose] def postKemB (BqBraid : ℕ) (ℓ _q : ℕ) : ℕ := BqBraid + (4000 * ℓ + 600000000)

private theorem spqrBraidSend_toQ_len_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend)).denote)
    (hv1 : (aEnc ℓ Pt (.bytes 32) x.1).length ≤ 18 * ℓ + 2 ^ 21) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x)).length ≤ 18 * ℓ + 2 ^ 22 := by
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .spqrBraidSend) (spqrAOp_tabled S ℓ Pt MP .spqrBraidSend) rfl x)
  have hp := congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.spqr .spqrBraidSend))
    (sessDomTy ℓ Pt (.spqr .spqrBraidSend)) rfl x)
  have hpre : ([false, true] ++ sessOpTagBits (.spqr .spqrBraidSend)).length ≤ 22 := by
    have := sessOpTagBits_len_le (.spqr .spqrBraidSend) rfl; rw [List.length_append]; show 2 + _ ≤ 22; omega
  have hdom : (((sessDomTy ℓ Pt (.spqr .spqrBraidSend)).bitCodec (sessDom_noTbl _)).encode x).length =
      (aEnc ℓ Pt (.bytes 32) x.1).length + (BitCodec.encode x.2).length := List.length_append
  have hlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x)).length =
      ([false, true] ++ sessOpTagBits (.spqr .spqrBraidSend)).length +
      (((sessDomTy ℓ Pt (.spqr .spqrBraidSend)).bitCodec (sessDom_noTbl _)).encode x).length :=
    hb.symm.trans (hp.trans List.length_append)
  rw [hlen, hdom, encode_bv_length x.2]; omega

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
      _ at hqlen
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
      _ + _ + 10 * w + 5500 at h1
  omega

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
        have := Nat.mul_le_mul_left ((w' : ℕ) - 1) hpos
        have : (w' : ℕ) * x.length = ((w' : ℕ) - 1) * x.length + x.length := by
          conv_lhs => rw [← Nat.sub_add_cancel w'.pos, Nat.add_mul, Nat.one_mul]
        omega)
  exact ⟨hblk.trans (by show x.length ≤ 2 * ℓ + 262144; omega), hx.trans (by show 1048576 ≤ 18 * ℓ + 4194304; omega)⟩

private theorem sat_bv_l (b : AtomicSort) (hb : ∀ x, AtomicSort.blocks ℓ Pt b x ≤ 2)
    (he : ∀ x, (aEnc ℓ Pt b x).length ≤ 512) (x : (Ty.base (S := atomicSig ℓ Pt) b).denote) :
    Sat (aEnc ℓ Pt) (.base b) (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) x :=
  ⟨show AtomicSort.blocks ℓ Pt b x ≤ 2 * ℓ + 2 ^ 18 by have := hb x; omega,
   show (aEnc ℓ Pt b x).length ≤ 18 * ℓ + 2 ^ 22 by have := he x; omega⟩

private theorem sat_bv512_l (s : BitVec 512) :
    Sat (aEnc ℓ Pt) BV512 (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) s :=
  sat_bv_l .bv512 (fun _ => le_rfl) (fun x => by change (BitCodec.encode x).length ≤ 512; rw [encode_bv_length]) s

private theorem sat_bv256_l (r : BitVec 256) :
    Sat (aEnc ℓ Pt) BV256 (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) r :=
  sat_bv_l .bv256 (fun _ => Nat.le_succ 1) (fun x => by change (BitCodec.encode x).length ≤ 512; rw [encode_bv_length]; omega) r

private theorem sat_cand_loose {L N : ℕ} (cd : (candT ℓ Pt).denote) :
    Sat (aEnc ℓ Pt) (candT ℓ Pt) (kindUniformShp (2 * ℓ + 2 ^ 18) (18 * ℓ + 2 ^ 22) L N _) cd := by
  rcases cd with _ | ⟨s, r⟩
  · exact trivial
  · exact ⟨sat_bv512_l s, sat_bv256_l r⟩

private theorem sat_trCand_loose {k : ℕ} (tr : (kemTrackT ℓ Pt).denote)
    (h : Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr) (cd : (candT ℓ Pt).denote) :
    Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (trShpLoose ℓ Pt k)
      (tr.1, tr.2.1, tr.2.2.1, tr.2.2.2.1, tr.2.2.2.2.1, cd) :=
  let hm := sat_mono (aEnc ℓ Pt) _ _ _ tr (trShpK_le_loose k) h
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, sat_cand_loose cd⟩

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
  have hupd : ∀ (f : ℕ → ℕ), (∀ j, f j ≤ k + 2 ^ 32) →
      ∀ j, (if j = epIdx then f epIdx + 1 else f j) ≤ k + 1 + 2 ^ 32 := fun f hf j => by
    split <;> [exact (Nat.add_le_add_right (hf epIdx) 1).trans (le_of_eq (Nat.add_right_comm k (2 ^ 32) 1));
      exact (hf j).trans (Nat.add_le_add_right (Nat.le_succ k) _)]
  refine ⟨hm.1, hc', ?_, ⟨(List.length_take_le' _ _).trans (by
      rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ h.2.2.2.1.1), ?_⟩,
    ?_, sat_cand_loose cd⟩
  · cases qb <;> simp only [st', Bool.false_eq_true, ↓reduceIte]
    · exact ⟨sat_bytes_cap20 32 newV1 hv1, hm.2.2.1.2⟩
    · exact ⟨hm.2.2.1.1, sat_bytes_cap20 32 newV1 hv1⟩
  · intro x hx; rcases List.mem_append.1 (List.mem_of_mem_take hx) with hx | hx
    · exact hm.2.2.2.1.2 x hx
    · rw [List.mem_singleton] at hx; subst hx
      exact ⟨⟨sat_bv_l .u64 (fun _ => Nat.le_succ 1) (fun x => by change (BitCodec.encode x).length ≤ 512; rw [encode_bv_length]; omega) ep,
        sat_bytes_cap20 64 pay hpay⟩,
        sat_bv_l .u32 (fun _ => Nat.le_succ 1) (fun x => by change (BitCodec.encode x).length ≤ 512; rw [encode_bv_length]; omega) ctr⟩
  · have hsc := h.2.2.2.2.1
    cases qb <;> simp only [sc', upd, ctrQ, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hupd _ hsc.1, fun j => (hsc.2 j).trans (Nat.add_le_add_right (Nat.le_succ k) _)⟩
    · exact ⟨fun j => (hsc.1 j).trans (Nat.add_le_add_right (Nat.le_succ k) _), hupd _ hsc.2⟩

end LooseShapes

section PureSomeArm
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

local notation "PE" => Expr (atomicPureOps ℓ Pt)

private abbrev FW (w : ℕ) {Γ t} (e : PE Γ t) (ρ : Env Γ) (B : ℕ) : Prop :=
  exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork (rkPureOpW ℓ Pt w) e ρ ≤ B

private abbrev pOp {Γ} (o : AtomicPureOp) (ea : PE Γ (o.dom ℓ Pt)) : PE Γ (o.cod ℓ Pt) :=
  Expr.op (O := atomicPureOps ℓ Pt) o ea

private theorem fw_op {Γ} (o : AtomicPureOp) {ea : PE Γ (o.dom ℓ Pt)} {ρ : Env Γ} {Ba Bo : ℕ}
    (ha : FW w ea ρ Ba) (hv : ValFitsW w (aEnc ℓ Pt) (o.cod ℓ Pt) (o.eval ℓ Pt (ea.eval ρ)))
    (hio : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW o (ea.eval ρ) + 1)))
    (hwo : rkPureOpW ℓ Pt w o (ea.eval ρ) ≤ Bo) : FW w (pOp o ea) ρ (Ba + Bo) :=
  ⟨⟨ha.1, hv, hio⟩, Nat.add_le_add ha.2 hwo⟩

private theorem fw_mono {Γ t} {e : PE Γ t} {ρ : Env Γ} {B B' : ℕ}
    (h : FW w e ρ B) (hB : B ≤ B') : FW w e ρ B' := ⟨h.1, h.2.trans hB⟩

private theorem fw_pair {Γ a b} {ea : PE Γ a} {eb : PE Γ b} {ρ : Env Γ} {Ba Bb : ℕ}
    (ha : FW w ea ρ Ba) (hb : FW w eb ρ Bb) : FW w (.pair ea eb) ρ (Ba + Bb) :=
  ⟨⟨ha.1, hb.1⟩, Nat.add_le_add ha.2 hb.2⟩

private theorem fw_op1600 (hWin : RAMWordWindow w) {Γ} (o : AtomicPureOp)
    {ea : PE Γ (o.dom ℓ Pt)} {ρ : Env Γ} {Ba Bo : ℕ} (ha : FW w ea ρ Ba)
    (hv : ValFitsW w (aEnc ℓ Pt) (o.cod ℓ Pt) (o.eval ℓ Pt (ea.eval ρ)))
    (hio : (atomicPureOps ℓ Pt).ioW o (ea.eval ρ) ≤ 2 ^ 40)
    (hsz : compSz ℓ Pt w o (ea.eval ρ) = (atomicPureOps ℓ Pt).ioW o (ea.eval ρ))
    (hw : 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * (atomicPureOps ℓ Pt).ioW o (ea.eval ρ) ≤ Bo) :
    FW w (pOp o ea) ρ (Ba + Bo) :=
  fw_op o ha hv (fits_opFitsK_of_le40 hWin hio)
    ((rkPureOpW_le_1600 ℓ Pt w o (ea.eval ρ)).trans (by rw [hsz]; exact hw))

private def wk1 {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {Δ : List (Ty S₀)} :
    ∀ ⦃u⦄, Var [a] u → Var (a :: Δ) u
  | _, .zero => .zero
  | _, .succ v => nomatch v

private theorem wk1_env_get {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {Δ : List (Ty S₀)} :
    ∀ (ρ' : Env (a :: Δ)) ⦃u⦄ (v : Var [a] u), ρ'.get (wk1 v) = (Env.cons (envHd ρ') .nil).get v
  | .cons _ _, _, .zero => rfl
  | .cons _ _, _, .succ v => nomatch v

private theorem fw_fitsB (hWin : RAMWordWindow w) (m : ℕ+) (bs : (B (ℓ := ℓ) (Pt := Pt) m).denote)
    (h : bs.length ≤ 2 ^ 30) : ValFitsW w (aEnc ℓ Pt) (B m) bs :=
  fits_of_lt64 hWin (by rw [aEnc_bytes_length]; omega)

private theorem fw_u64ToNat (hWin : RAMWordWindow w) {Γ} {ea : PE Γ U64} {ρ : Env Γ} {Ba : ℕ}
    (ha : FW w ea ρ Ba) : FW w (pOp .u64ToNat ea) ρ (Ba + 200000) := by
  have hb : bits (ea.eval ρ).toNat ≤ 65 := bits_le_of_le_pow (Nat.le_of_lt (BitVec.isLt _))
  have hio : (atomicPureOps ℓ Pt).ioW .u64ToNat (ea.eval ρ) ≤ 2 := by
    change 1 + (bits (ea.eval ρ).toNat / 256 + 1) ≤ 2; omega
  exact fw_op1600 hWin .u64ToNat ha (fits_of_lt64 hWin (BitVec.isLt _)) (by omega) rfl
    (by change 1600 * 64 + 1600 * _ ≤ 200000; omega)

private theorem fw_u32OfNat (hWin : RAMWordWindow w) {Γ} {ea : PE Γ .nat} {ρ : Env Γ} {Ba : ℕ}
    (ha : FW w ea ρ Ba) (hLe : ea.eval ρ ≤ 2 ^ 145) : FW w (pOp .u32OfNat ea) ρ (Ba + 10000) := by
  have hb : bits (ea.eval ρ) ≤ 146 := bits_le_of_le_pow hLe
  have hio : (atomicPureOps ℓ Pt).ioW .u32OfNat (ea.eval ρ) ≤ 2 := by
    change (bits (ea.eval ρ) / 256 + 1) + 1 ≤ 2; omega
  exact fw_op1600 hWin .u32OfNat ha
    (fits_of_lt64 hWin (by change (BitCodec.encode (α := BitVec 32) _).length < 2 ^ 64; rw [encode_bv_length]; norm_num))
    (by omega) rfl (by change 1600 * 1 + 1600 * _ ≤ 10000; omega)

private theorem fw_v1TagEq (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (tag : BitVec 8)
    {Γ} {ea : PE Γ (B 32)} {ρ : Env Γ} (ha : FW w ea ρ 0)
    (hLen : (aEnc ℓ Pt (.bytes 32) (ea.eval ρ)).length ≤ 18 * ℓ + 2 ^ 21) :
    FW w (pOp (.bytesEq 1 1) (.pair (pOp (.bytesTakeK 32 1) ea) (pOp (.bytesLit 1 [tag]) .unit)))
      ρ (200 * ℓ + 20000000) := by
  have h1 := hLen; rw [aEnc_bytes_length] at h1
  have h2 := List.length_take_le 1 (ea.eval ρ)
  have htk : FW w (pOp (.bytesTakeK 32 1) ea) ρ (200 * ℓ + 19000000) :=
    fw_mono (fw_op1600 hWin (.bytesTakeK 32 1) ha (Bo := 200 * ℓ + 19000000)
      (fw_fitsB hWin 1 (List.take 1 (ea.eval ρ)) (by omega))
      (by change ((ea.eval ρ).length + 31) / 32 + 1 + (((List.take 1 (ea.eval ρ)).length + 31) / 32 + 1) ≤ 2 ^ 40; omega)
      rfl (by dsimp only [atomicPureOps, Ops.ioW, Ty.io, AtomicPureOp.cost, AtomicPureOp.eval,
            AtomicSort.io, PNat.val_ofNat]; omega)) (by omega)
  have hlit : FW w (pOp (.bytesLit 1 [tag]) .unit) ρ 20000 :=
    fw_mono (fw_op1600 hWin (.bytesLit 1 [tag]) (Ba := 0) (Bo := 20000) ⟨trivial, le_rfl⟩
      (fw_fitsB hWin 1 [tag] (by norm_num))
      (by change 1 + (([tag] : List (BitVec 8)).length + 31) / 32 + 1 ≤ 2 ^ 40; norm_num) rfl
      (by dsimp only [atomicPureOps, Ops.ioW, Ty.io, AtomicPureOp.cost, AtomicPureOp.eval,
            AtomicSort.io, PNat.val_ofNat]; simp only [List.length_singleton]; norm_num)) (by omega)
  have hbl := blobEqExtra_bytes_le w (List.take 1 (ea.eval ρ)) [tag]
  have hmin : min (List.take 1 (ea.eval ρ)).length ([tag] : List (BitVec 8)).length / w ≤ 1 :=
    (Nat.div_le_self _ _).trans (Nat.min_le_right _ _)
  exact fw_mono (fw_op (.bytesEq 1 1) (fw_pair htk hlit) (Bo := 50000) trivial
    (fits_opFitsK_of_le40 hWin (by
      change (1 + (((List.take 1 (ea.eval ρ)).length + 31) / 32 + 1) + ((1 + 31) / 32 + 1)) + 1 ≤ 2 ^ 40; omega))
    (hbl.trans (by omega))) (by omega)

private theorem fw_encRandBv (hWin : RAMWordWindow w) {Γ} {ea : PE Γ BV512} {ρ : Env Γ}
    (ha : FW w ea ρ 0) :
    FW w (pOp .bytesToBv256 (pOp (.bytesTakeK 64 32) (pOp .bv512ToBytes64 ea))) ρ 500000 := by
  let bs := AtomicPureOp.eval ℓ Pt .bv512ToBytes64 (ea.eval ρ)
  have hcb : bs.length = 64 := CryptoVerification.LibsignalSpqrV1.coinBytes_length _
  have htk : (List.take 32 bs).length ≤ 32 := List.length_take_le 32 bs
  have h1 : FW w (pOp .bv512ToBytes64 ea) ρ 200000 :=
    fw_mono (fw_op1600 hWin .bv512ToBytes64 ha (Bo := 200000) (fw_fitsB hWin 64 bs (by omega))
      (by change 2 + ((bs.length + 31) / 32 + 1) ≤ 2 ^ 40; rw [hcb]; decide) rfl
      (by change 1600 * 64 + 1600 * (2 + ((bs.length + 31) / 32 + 1)) ≤ 200000; rw [hcb]; decide)) (by omega)
  have h2 : FW w (pOp (.bytesTakeK 64 32) (pOp .bv512ToBytes64 ea)) ρ 400000 :=
    fw_op1600 hWin (.bytesTakeK 64 32) h1 (Bo := 200000) (fw_fitsB hWin 32 (List.take 32 bs) (by omega))
      (by change ((bs.length + 31) / 32 + 1) + (((List.take 32 bs).length + 31) / 32 + 1) ≤ 2 ^ 40; rw [hcb]; omega) rfl
      (by change 1600 * 96 + 1600 * (((bs.length + 31) / 32 + 1) + (((List.take 32 bs).length + 31) / 32 + 1)) ≤ 200000; rw [hcb]; omega)
  exact fw_op1600 hWin .bytesToBv256 h2 (Bo := 100000)
    (fits_of_lt64 hWin (by change (BitCodec.encode (α := BitVec 256) _).length < 2 ^ 64; rw [encode_bv_length]; decide))
    (by change (((List.take 32 bs).length + 31) / 32 + 1) + 1 ≤ 2 ^ 40; omega) rfl
    (by change 1600 * 32 + 1600 * ((((List.take 32 bs).length + 31) / 32 + 1) + 1) ≤ 100000; omega)

/-- The `.some` branch expression of `stepPostKemSendE`, polymorphic in tail context `Δ`. -/
private def postKemSomeGen (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Δ : List (Ty (atomicSig ℓ Pt))) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (BraidAnsT ℓ Pt :: PackT ℓ Pt :: Δ) (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) :=
  let emb := e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  let tr1 : Expr _ _ (kemTrackT ℓ Pt) := .fst .v1
  let q1 : Expr _ _ .bool := .fst (.snd .v1)
  let epIdx := Expr.sub (emb.pureE .u64ToNat (.fst (.snd .v0))) (.nat 1)
  let ctrTblQ := pGet (trE_sendCtr tr1) q1
  let n1 := Expr.add (.tget ctrTblQ epIdx) (.nat 1)
  let newEntry : Expr _ _ (kemSentEntryT ℓ Pt) :=
    .pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) (emb.pureE .u32OfNat n1)
  let trFull := trMk (trE_e tr1) (nextKemCoinsE emb (trE_c tr1) (pGet (trE_st tr1) q1) (.fst (.snd (.snd .v1))))
    (pSet (trE_st tr1) q1 (.fst .v0)) (.appendL (q + 1) (trE_sentB tr1) (.cons newEntry .nil))
    (pSet (trE_sendCtr tr1) q1 (.tset ctrTblQ epIdx n1)) (.snd (.snd (.snd .v1)))
  let trCandOnly1 := trMk (trE_e tr1) (trE_c tr1) (trE_st tr1) (trE_sentB tr1) (trE_sendCtr tr1) (.snd (.snd (.snd .v1)))
  .pair trFull trCandOnly1

private theorem fw_letE {Γ a b} {ea : PE Γ a} {eb : PE (a :: Γ) b} {ρ : Env Γ} {Ba Bb : ℕ}
    (ha : FW w ea ρ Ba) (hb : FW w eb (.cons (ea.eval ρ) ρ) Bb) :
    FW w (.letE ea eb) ρ (Ba + Bb) := ⟨⟨ha.1, hb.1⟩, Nat.add_le_add ha.2 hb.2⟩

private theorem fw_caseSum {Γ a b t} {ee : PE Γ (.sum a b)} {el : PE (a :: Γ) t} {er : PE (b :: Γ) t}
    {ρ : Env Γ} {Be Bl Br : ℕ} (he : FW w ee ρ Be)
    (hl : ∀ x, ee.eval ρ = .inl x → FW w el (.cons x ρ) Bl)
    (hr : ∀ y, ee.eval ρ = .inr y → FW w er (.cons y ρ) Br) :
    FW w (.caseSum ee el er) ρ (Be + max Bl Br) := by
  cases h : ee.eval ρ with
  | inl x =>
    obtain ⟨hf, hw⟩ := hl x h
    exact ⟨⟨he.1, by rw [h]; exact hf⟩, by dsimp only [exprWork]; rw [h]; dsimp only [Sum.elim]; have := he.2; omega⟩
  | inr y =>
    obtain ⟨hf, hw⟩ := hr y h
    exact ⟨⟨he.1, by rw [h]; exact hf⟩, by dsimp only [exprWork]; rw [h]; dsimp only [Sum.elim]; have := he.2; omega⟩

private theorem fw_ite {Γ t} {ec : PE Γ .bool} {ea eb : PE Γ t} {ρ : Env Γ} {Bc Ba Bb : ℕ}
    (hc : FW w ec ρ Bc) (ha : FW w ea ρ Ba) (hb : FW w eb ρ Bb) :
    FW w (.ite ec ea eb) ρ (Bc + max Ba Bb) :=
  ⟨⟨hc.1, by cases ec.eval ρ <;> [exact hb.1; exact ha.1]⟩,
    Nat.add_le_add hc.2 (Nat.max_le.mpr ⟨ha.2.trans (Nat.le_max_left _ _), hb.2.trans (Nat.le_max_right _ _)⟩)⟩

private theorem fw_pSet {Γ a} {ep : PE Γ (.prod a a)} {eq_ : PE Γ .bool} {ev : PE Γ a}
    {ρ : Env Γ} {Bv : ℕ} (hp : FW w ep ρ 0) (hq : FW w eq_ ρ 0) (hv : FW w ev ρ Bv) :
    FW w (.letE (.pair ep (.pair eq_ ev))
      (.pair (.ite (.fst (.snd .v0)) (.fst (.fst .v0)) (.snd (.snd .v0)))
        (.ite (.fst (.snd .v0)) (.snd (.snd .v0)) (.snd (.fst .v0))))) ρ Bv :=
  fw_mono (fw_letE (fw_pair hp (fw_pair hq hv))
    (fw_pair (fw_ite (Bc := 0) (Ba := 0) (Bb := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩)
      (fw_ite (Bc := 0) (Ba := 0) (Bb := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩))) (by omega)

private theorem fw_nextKemCoins (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {tr : (kemTrackT ℓ Pt).denote} {qb : Bool} {rq : BitVec 512}
    {v : (BraidAnsT ℓ Pt).denote} {cd' : (candT ℓ Pt).denote}
    (hv1Len : (aEnc ℓ Pt (.bytes 32) (if qb = true then tr.2.2.1.2 else tr.2.2.1.1)).length ≤
      18 * ℓ + 2 ^ 21) :
    FW w (pureifyExpr (nextKemCoinsE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (trE_c (.fst .v1)) (pGet (trE_st (.fst .v1)) (.fst (.snd .v1))) (.fst (.snd (.snd .v1))))
        (by simp only [nextKemCoinsE, isKeysUnsampledV1E, isHeaderReceivedV1E, encRandBvE,
          trE_c, trE_st, pGet, Expr.v0, Expr.v1, Expr.v2, ExprOps, IsPureE2EOp, and_self]))
      (.cons v (.cons (tr, qb, rq, cd') .nil)) (400 * ℓ + 45000000) := by
  let ρ0 : Env (SomeCtx ℓ Pt) := .cons v (.cons (tr, qb, rq, cd') .nil)
  dsimp only [nextKemCoinsE, isKeysUnsampledV1E, isHeaderReceivedV1E, encRandBvE, trE_c, trE_st,
    pGet, e2eEmbed, pureifyExpr]
  have hArg : FW w (Expr.pair (O := atomicPureOps ℓ Pt) (.fst (.snd (.fst .v1)))
      (.pair (.ite (.fst (.snd .v1)) (.snd (.fst (.snd (.snd (.fst .v1)))))
        (.fst (.fst (.snd (.snd (.fst .v1)))))) (.fst (.snd (.snd .v1))))) ρ0 0 :=
    ⟨by cases qb <;> exact ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, by cases qb <;> exact le_rfl⟩
  refine fw_mono (fw_letE (Bb := 400 * ℓ + 45000000) hArg ?_) (by omega)
  refine fw_mono (fw_caseSum (Be := 0) (Bl := 200 * ℓ + 20000000) (Br := 200 * ℓ + 25000000)
    ⟨trivial, le_rfl⟩ (fun _ _ => fw_mono (fw_ite (Ba := 0) (Bb := 0)
      (fw_v1TagEq hWin hℓ 0x0a#8 ⟨trivial, le_rfl⟩ hv1Len)
      ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩) (by omega))
    (fun _ _ => fw_mono (fw_caseSum (Be := 0) (Bl := 200 * ℓ + 25000000) (Br := 0) ⟨trivial, le_rfl⟩
      (fun _ _ => fw_mono (fw_ite (Ba := 500000) (Bb := 0)
        (fw_v1TagEq hWin hℓ 0x3a#8 ⟨trivial, le_rfl⟩ hv1Len)
        (fw_mono (fw_pair (Ba := 0) ⟨trivial, le_rfl⟩ (fw_encRandBv hWin ⟨trivial, le_rfl⟩)) (by omega))
        ⟨trivial, le_rfl⟩) (by omega))
      (fun _ _ => ⟨trivial, le_rfl⟩)) (by omega))) (by omega)

private theorem postKemSome_keok {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (k q : ℕ) (hℓ : ℓ < 10 ^ 6) (hk144 : k + 1 ≤ 2 ^ 144) (hFq : Fits w (q + k + 2 ^ 33))
    {P : Env (SomeCtx ℓ Pt) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (BraidAnsT ℓ Pt) (ofCapAndNat (2 ^ 20) 0 (BraidAnsT ℓ Pt)) (envHd ρ) ∧
      Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd (envTl ρ)).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (postKemSomeGen ℓ Pt MP q [])
      (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧ Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2)
      (4000 * ℓ + 600000000) := by
  have hp : ExprOps IsPureE2EOp (postKemSomeGen ℓ Pt MP q []) := by
    simp only [postKemSomeGen, nextKemCoinsE, isKeysUnsampledV1E, isHeaderReceivedV1E, encRandBvE,
      trMk, pGet, pSet, trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr,
      Expr.v0, Expr.v1, Expr.v2, ExprOps, IsPureE2EOp, and_self]
  have hFW : ∀ ρ, P ρ → FW w (pureifyExpr (postKemSomeGen ℓ Pt MP q []) hp) ρ (4000 * ℓ + 600000000) := by
    rintro (_ | ⟨v, _ | ⟨⟨tr, qb, rq, cd'⟩, ⟨⟩⟩⟩) hPr
    obtain ⟨_, htr⟩ := hP _ hPr
    have hF1 : Fits w 1 := fits_of_lt64 hWin (by decide)
    have hFq1 : Fits w (q + 1) := lt_of_le_of_lt (by omega) hFq
    have hCtrQ : ∀ idx, (if qb = true then tr.2.2.2.2.1.2 else tr.2.2.2.2.1.1) idx ≤ k + 2 ^ 32 := fun idx => by
      split_ifs <;> [exact htr.2.2.2.2.1.2 idx; exact htr.2.2.2.2.1.1 idx]
    have hv1Len : (aEnc ℓ Pt (.bytes 32) (if qb = true then tr.2.2.1.2 else tr.2.2.1.1)).length ≤
        18 * ℓ + 2 ^ 21 := by split_ifs <;> [exact htr.2.2.1.2.2; exact htr.2.2.1.1.2]
    let ρ0 : Env (SomeCtx ℓ Pt) := .cons v (.cons (tr, qb, rq, cd') .nil)
    let epIdx : PE (SomeCtx ℓ Pt) .nat := .sub (pOp .u64ToNat (.fst (.snd .v0))) (.nat 1)
    let ctrTblQ : PE (SomeCtx ℓ Pt) (.tbl .nat) :=
      .ite (.fst (.snd .v1)) (.snd (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))))
        (.fst (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))))
    let n1 : PE (SomeCtx ℓ Pt) .nat := .add (.tget ctrTblQ epIdx) (.nat 1)
    have hcw : exprWork (rkPureOpW ℓ Pt w) ctrTblQ ρ0 = 0 := by cases qb <;> rfl
    have hEpIdx : FW w epIdx ρ0 200000 :=
      let h := fw_u64ToNat hWin (ea := .fst (.snd .v0)) (ρ := ρ0) (Ba := 0) ⟨trivial, le_rfl⟩
      ⟨⟨h.1, hF1⟩, by simpa [epIdx, exprWork] using h.2⟩
    have hN1Le : n1.eval ρ0 ≤ k + 2 ^ 32 + 1 := Nat.add_le_add_right (hCtrQ _) 1
    have hN1 : FW w n1 ρ0 200000 :=
      ⟨⟨⟨by cases qb <;> trivial, hEpIdx.1⟩, hF1,
        lt_of_le_of_lt hN1Le (lt_of_le_of_lt (by show k + 2 ^ 32 + 1 ≤ q + k + 2 ^ 33; omega) hFq)⟩,
        by change exprWork _ ctrTblQ ρ0 + exprWork _ epIdx ρ0 + 0 ≤ _; rw [hcw]; have := hEpIdx.2; omega⟩
    have hCtrBv : FW w (pOp .u32OfNat n1) ρ0 210000 :=
      fw_u32OfNat hWin hN1 (hN1Le.trans (calc
        k + 2 ^ 32 + 1 = (k + 1) + 2 ^ 32 := by omega
        _ ≤ 2 ^ 144 + 2 ^ 144 := Nat.add_le_add hk144 (Nat.pow_le_pow_right (by decide) (by decide))
        _ = 2 ^ 145 := by rw [← Nat.two_mul, ← Nat.pow_succ']))
    have hCoins := fw_nextKemCoins (MP := MP) hWin hℓ (v := v) (cd' := cd') (rq := rq) hv1Len
    have hTset : FW w (.tset ctrTblQ epIdx n1) ρ0 400000 :=
      ⟨⟨by cases qb <;> trivial, hEpIdx.1, hN1.1⟩, by
        change exprWork _ ctrTblQ ρ0 + exprWork _ epIdx ρ0 + exprWork _ n1 ρ0 ≤ _
        have := hEpIdx.2; have := hN1.2; omega⟩
    have hSentB : FW w (.appendL (q + 1) (.fst (.snd (.snd (.snd (.fst .v1)))))
        (.cons (.pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) (pOp .u32OfNat n1)) .nil))
        ρ0 210000 :=
      ⟨⟨hFq1, trivial, ⟨⟨trivial, trivial⟩, hCtrBv.1⟩, trivial, hF1⟩, by
        change 0 + (((0 + 0) + exprWork _ (pOp .u32OfNat n1) ρ0) + 0) ≤ _; have := hCtrBv.2; omega⟩
    have hTr0 : FW w (pureifyExpr (trMk (trE_e (.fst .v1)) (trE_c (.fst .v1)) (trE_st (.fst .v1))
        (trE_sentB (.fst .v1)) (trE_sendCtr (.fst .v1)) (.snd (.snd (.snd .v1))) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (SomeCtx ℓ Pt) (kemTrackT ℓ Pt))
        (by simp only [trMk, trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr, Expr.v1, ExprOps, and_self])) ρ0 0 :=
      ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial⟩, le_rfl⟩
    exact fw_mono (fw_pair (fw_pair (Ba := 0) ⟨trivial, le_rfl⟩
      (fw_pair hCoins (fw_pair (fw_pSet ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ (Bv := 0) ⟨trivial, le_rfl⟩)
        (fw_pair hSentB (fw_pair (fw_pSet ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ hTset) (Bb := 0) ⟨trivial, le_rfl⟩)))))
      hTr0) (by omega)
  refine KEOK.pure (postKemSomeGen ℓ Pt MP q []) hp (fun ρ hp0 _ => (hFW ρ hp0).1) (fun ρ hp0 _ => ?_)
    (fun ρ hp0 _ => (hFW ρ hp0).2)
  rcases ρ with _ | ⟨v, _ | ⟨⟨tr, qb, rq, cd'⟩, ⟨⟩⟩⟩
  obtain ⟨hv, htr⟩ := hP _ hp0
  dsimp only [postKemSomeGen, pGet, pSet, trMk, trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr,
    Expr.v0, Expr.v1, Expr.eval, Env.get]
  exact ⟨sat_trFull_loose tr htr qb _ v.1 hv.1.2 v.2.1 v.2.2.2 hv.2.2.2.2 _ _ cd', sat_trCand_loose tr htr cd'⟩

end PureSomeArm

section MainCert

private def postKemBodyGen (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Δ : List (Ty (atomicSig ℓ Pt))) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (PackT ℓ Pt :: Δ) (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) :=
  let emb := e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  let tr0 : Expr _ _ (kemTrackT ℓ Pt) := .fst .v0
  let trCandOnly := trMk (trE_e tr0) (trE_c tr0) (trE_st tr0) (trE_sentB tr0) (trE_sendCtr tr0)
    (.snd (.snd (.snd .v0)))
  .caseOpt (.snd (emb.spqrE .spqrBraidSend (.pair (pGet (trE_st tr0) (.fst (.snd .v0))) (.fst (.snd (.snd .v0))))))
    (.pair trCandOnly trCandOnly) (postKemSomeGen ℓ Pt MP q Δ)

section MainHelpers
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "K" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

private theorem keok_snd_nq {Γ a b} {P : Env Γ → Prop} {ea : AE Γ (.prod a b)}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.snd ea) = false)
    {Q : Env Γ → b.denote → Prop} {Ba : ℕ} (ha : K P ea (fun ρ p => Q ρ p.2) Ba) :
    K P (.snd ea) Q Ba := by
  unfold KEOK at ha ⊢; rw [lowerKindE_snd_nq S ℓ MP w (hwPos hWin) ea hq]
  exact (ha.bind (KindOK.ret _ _ _ (e := .snd (.var .zero)) (B := 0) (fun _ _ _ => trivial)
    (fun | .cons _ _, ⟨_, hq'⟩, _ => hq') (fun _ _ _ => le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem postKemBody_keok_closed [Inhabited Pt] [Zero Pt] {BqBraid : ℕ}
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidSend (18 * ℓ + 2 ^ 22) BqBraid)
    (k q : ℕ) (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 17)
    (hk144 : k + 1 ≤ 2 ^ 144) (hFq : Fits w (q + k + 2 ^ 33)) :
    K (fun ρ₁ : Env [PackT ℓ Pt] => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ₁).1)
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
      (KEOK.tabledOpLay (hWin := hWin) hℓ (hcap.trans (by decide))
        (spqrAOp ℓ MP .spqrBraidSend) (spqrAOp_tabled S ℓ Pt MP .spqrBraidSend) rfl _
        (Qa := fun _ p => (aEnc ℓ Pt (.bytes 32) p.1).length ≤ 18 * ℓ + 2 ^ 21)
        (Ba := 0) (Bq := BqBraid) (Bpost := 0)
        (KEOK.struct _ rfl fun ρ₁ hp => by
          rcases ρ₁ with _ | ⟨⟨tr, qb, _, _⟩, ⟨⟩⟩
          dsimp only [pGet, trE_st, Expr.v0, Expr.eval, Env.get]
          cases qb <;> [exact hp.2.2.1.1.2; exact hp.2.2.1.2.2])
        (fun _ p _ hp => hBraid p (spqrBraidSend_toQ_len_le S ℓ w Pt MP hWin p hp))
        (fun _ _ y _ _ _ _ _ _ hsy => ⟨trivial, fun a ha => by
          rcases y with ⟨_, o⟩; subst ha; exact hsy.2, le_rfl⟩))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
  case hn =>
    exact KEOK.struct _ rfl fun ρ₁ hp => by
      rcases ρ₁ with _ | ⟨⟨tr, _, _, cd⟩, ⟨⟩⟩
      exact ⟨sat_trCand_loose tr hp.1 cd, sat_trCand_loose tr hp.1 cd⟩
  case hs =>
    exact postKemSome_keok k q hℓ hk144 hFq fun | .cons v (.cons _ .nil), hp => ⟨hp.2 v rfl, hp.1⟩

private theorem keok_of_eq {Γ t} {P : Env Γ → Prop} {e₁ e₂ : AE Γ t} (he : e₁ = e₂)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : K P e₂ Q B) : K P e₁ Q B := he ▸ h

private theorem keok_of_renameM {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {e₁ : AE Γ t} {e₂ : AE Δ t} (he : e₁.renameM ξ = e₂) {P₁ : Env Γ → Prop} {P₂ : Env Δ → Prop}
    {Q₁ : Env Γ → t.denote → Prop} {Q₂ : Env Δ → t.denote → Prop} {B : ℕ} (h : K P₁ e₁ Q₁ B)
    (hmap : ∀ ρ', P₂ ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P₁ ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ u (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ ∀ y, Q₁ ρ y → Q₂ ρ' y) :
    K P₂ e₂ Q₂ B := by
  refine he ▸ ?_; unfold KEOK; rw [lowerKindE_renameM]; exact h.renameM ξ hmap

end MainHelpers

private theorem stepPostKemSendE_eq_letE {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Γ : List (Ty (atomicSig ℓ Pt))) :
    stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
      (Γ := candT ℓ Pt :: trInT ℓ Pt :: Γ) (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0 =
    .letE (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.pair (.snd (.snd .v1)) .v0)))
      (postKemBodyGen ℓ Pt MP q (candT ℓ Pt :: trInT ℓ Pt :: Γ)) := rfl

private theorem postKemBodyGen_renameM {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Δ : List (Ty (atomicSig ℓ Pt))) :
    (postKemBodyGen ℓ Pt MP q []).renameM (wk1 (Δ := Δ)) = postKemBodyGen ℓ Pt MP q Δ := rfl

private theorem env_get_v1 {S₀ : _root_.ReductionDsl.Sig} {a b : Ty S₀} {Γ : List (Ty S₀)}
    (ρ : Env (a :: b :: Γ)) : ρ.get (.succ .zero) = envHd (envTl ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl

private theorem envFitsW_hd {S₀ : _root_.ReductionDsl.Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {a : Ty S₀} {Δ : List (Ty S₀)}
    {ρ : Env (a :: Δ)} (h : EnvFitsW w enc ρ) : EnvFitsW w enc (.cons (envHd ρ) .nil) := by
  cases ρ; exact ⟨h.1, trivial⟩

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
    (postKemBody_keok_closed (hWin := hWin) hBraid k q hℓ hcap hk144 hFq)
    (fun ρ' hp' hρ' => ⟨.cons (envHd ρ') .nil, hp'.2, envFitsW_hd hρ', fun _ v => wk1_env_get ρ' v, fun _ hy => hy⟩)

end MainCert

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPostKemKEOK
