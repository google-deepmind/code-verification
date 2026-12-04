/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindOK`, `CompQuerySer`, `sLay`, `layEnc`, `flatSer`, `sessDomSer`, `exprUnInl`, `compUnInl`, `liftE2EExpr` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.SessQuerySer -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.TablesHonest -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# Shared Core Lemmas for `HaltedKind*` (`AutoCompHaltedKindCore`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Consolidates shared low-level
lemmas duplicated across the `HaltedKind*` proof modules:

1. **§1. Arithmetic / `Fits` / `bits` helpers** (`fits_of_lt64`, `fits_of_le40`,
   `fits_opFitsK_of_le40`, `bits_le_of_le_pow`, `bits_le_3839`).
2. **§2. `layEnc` / `sLay` length algebra** (`layEnc_opt_none`, `layEnc_opt_some`, `layEnc_prod`,
   `layEnc_base`, `layEnc_bool`, `layEnc_unit`, `layEnc_sum_inl`, `layEnc_sum_inr`,
   `layEnc_list_nil`, `layEnc_list_cons`, `layEnc_list_le_of_forall`).
3. **§3. `flatSer` / `sessDomSer` / `XQ17` sharp time bounds** (`tyFlatNoNat`,
   `flatSer_noNat_time_le`, `sessDomSer_noNat_time_le`, `xq17_static_t24_le`,
   `sessOp_toQ_len_eq`).
4. **§4. `renameM`, `ExprOps`, & `KindOK.ret` unpacking** (`exprOps_mono`, `exprUnInl_renameM`,
   `compUnInl_renameM`, `inlR_renameM`, `kindOK_ret_unpack`).
5. **§5. `liftE2EExpr` / `liftEnv` / `unliftVal` helpers** (`unliftVal`, `liftVal_unliftVal`,
   `exists_liftEnv`, `liftE2EExpr_e2ePureOp`, `castExprTy_eq_self_core`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Primitives Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (E2ECryptoOp E2EPureOp e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp B BV128 BV256
  BV512 Comp Env Expr Iface Ops PB PK PU32 PlainT PtT Sig Ty U8 U32 U64 Var atomicE2EOps
  atomicSig bits liftRen signalHdrT spqrChainT spqrDirT spqrEpochLinkT spqrParamsT spqrPrevEntryT
  spqrVnT)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy liftE2EExpr liftE2EOp
  liftPureOp)
open SessionPrim (SessOp)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR RestQ)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftEnv liftTy
  liftTy_denote_eq liftVal liftVal_heq)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW gsupp numRegs
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindQueryCode
  e2eOpCod_adm e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits e2eOpSer_stk_le flatTimeConst_le_B
  isNonHmacSessOp isPow8E2EOp noTblConstB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17
  xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserOpt nserPrefixed nserProd
  nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatTimeConst
  prefixedFlatSer prefixedFlatSer_bits regQ_ge13 sessDomSer sessDomTy sessDom_noTbl sessDom_tyFlat
  sessOpFlat sessOpTagBits tyFlat)

/-! ## §1. Arithmetic / `Fits` / `bits` helpers -/

theorem fits_of_lt64 {w n : ℕ} (hWin : RAMWordWindow w) (hn : n < 2 ^ 64) : Fits w n :=
  Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hWin.1)

theorem fits_of_le40 {w n : ℕ} (hWin : RAMWordWindow w) (hn : n ≤ 2 ^ 40) : Fits w n :=
  fits_of_lt64 hWin (lt_of_le_of_lt hn (by norm_num))

theorem fits_opFitsK_of_le40 {w X : ℕ} (hWin : RAMWordWindow w) (hX : X ≤ 2 ^ 40) :
    Fits w (opFitsK * w * (X + 1)) := by
  refine fits_of_lt64 hWin (Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ hWin.2) (Nat.succ_le_succ hX)) ?_)
  norm_num [opFitsK]

theorem bits_le_of_le_pow {n k : ℕ} (h : n ≤ 2 ^ k) : bits n ≤ k + 1 := by
  unfold bits
  have := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by norm_num)] at this
  omega

theorem bits_le_3839 {n : ℕ} (h : n ≤ 2 ^ 32) : bits n ≤ 3839 :=
  (bits_le_of_le_pow h).trans (by norm_num)

/-! ## §2. `layEnc` / `sLay` length algebra -/

section LayEnc

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem layEnc_unit :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt .unit trivial) ()).length = 0 := by
  simp only [sLay, layEnc, List.length_nil]

theorem layEnc_bool (b : Bool) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) b).length = 1 := by
  simp only [sLay, layEnc, List.length_singleton]

theorem layEnc_base (b : (atomicSig ℓ Pt).Base) (hb : (Ty.base (S := atomicSig ℓ Pt) b).NoTbl)
    (v : (atomicSig ℓ Pt).den b) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.base b) hb) v).length = (aEnc ℓ Pt b v).length := by
  simp only [sLay, layEnc]

theorem layEnc_opt_none {t : Ty (atomicSig ℓ Pt)} (ht : (Ty.opt t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) ht) none).length = 1 := by
  simp only [sLay, layEnc, List.length_singleton]

theorem layEnc_opt_some {t : Ty (atomicSig ℓ Pt)} (htO : (Ty.opt t).NoTbl) (ht : t.NoTbl)
    (a : t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) htO) (some a)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length := by
  have hprf : htO = ht := Subsingleton.elim _ _
  subst hprf
  simp only [sLay, layEnc, List.length_cons]
  omega

theorem layEnc_prod {t u : Ty (atomicSig ℓ Pt)} (hp : (Ty.prod t u).NoTbl)
    (ht : t.NoTbl) (hu : u.NoTbl) (a : t.denote) (b : u.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) hp) (a, b)).length =
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length +
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt u hu) b).length := by
  simp only [sLay, layEnc, List.length_append]

theorem layEnc_sum_inl {t u : Ty (atomicSig ℓ Pt)} (hs : (Ty.sum t u).NoTbl)
    (ht : t.NoTbl) (a : t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.sum t u) hs) (.inl a)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length := by
  simp only [sLay, layEnc, List.length_cons]
  omega

theorem layEnc_sum_inr {t u : Ty (atomicSig ℓ Pt)} (hs : (Ty.sum t u).NoTbl)
    (hu : u.NoTbl) (b : u.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.sum t u) hs) (.inr b)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt u hu) b).length := by
  simp only [sLay, layEnc, List.length_cons]
  omega

theorem layEnc_list_nil {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) h) ([] : List t.denote)).length = 1 := by
  simp only [sLay, layEnc, layEncList, List.length_singleton]

theorem layEnc_list_cons {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) (ht : t.NoTbl)
    (a : t.denote) (l : List t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) h) (a :: l)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length +
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) h) l).length := by
  have hprf : h = ht := Subsingleton.elim _ _
  subst hprf
  simp only [sLay, layEnc, layEncList, List.length_cons, List.length_append]
  omega

theorem layEnc_list_le_of_forall {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) (ht : t.NoTbl)
    (C : ℕ) :
    ∀ (l : List t.denote),
      (∀ x ∈ l, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) x).length ≤ C) →
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) h) l).length ≤ 1 + (C + 1) * l.length
  | [], _ => by rw [layEnc_list_nil]; omega
  | a :: rest, hall => by
      have ha := hall a List.mem_cons_self
      have ih := layEnc_list_le_of_forall h ht C rest
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      rw [layEnc_list_cons h ht, List.length_cons]
      have hmul : (C + 1) * (rest.length + 1) = (C + 1) * rest.length + C + 1 := by ring
      omega

end LayEnc

/-! ## §3. `flatSer` / `sessDomSer` / `XQ17` sharp time bounds -/

/-- Flat type without `.nat` leaves (so `flatSer` time is linear with slope `24`). -/
@[expose] def tyFlatNoNat {S₀ : Sig} : Ty S₀ → Bool
  | .unit | .bool | .base _ => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => tyFlatNoNat t
  | .prod t u | .sum t u => tyFlatNoNat t && tyFlatNoNat u

theorem flatSer_noNat_time_le {S₀ : Sig} [_root_.ReductionDsl.SigCodec S₀]
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (h : tyFlat t = true) (_ : tyFlatNoNat t = true) (π : List Bool)
      (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        24 * ((flatSer (w := w) h13 t h π).bits v).length + flatTimeConst t π
  | .base _, _, _, π, _ => by simp only [flatSer, nserBase, flatTimeConst]; omega
  | .unit, _, _, _, _ => by simp only [flatSer, nserUnit, flatTimeConst, List.length_nil]; omega
  | .bool, _, _, π, _ => by simp only [flatSer, nserBool, flatTimeConst, List.length_singleton]; omega
  | .nat, _, hnn, _, _ | .list _, _, hnn, _, _ | .tbl _, _, hnn, _, _ => Bool.noConfusion hnn
  | .opt _, _, _, π, none => by
      simp only [flatSer, nserOpt, flatTimeConst, List.length_singleton]; omega
  | .opt t, h, hnn, π, some a => by
      have ih := flatSer_noNat_time_le (w := w) h13 t h hnn (π ++ [false]) a
      simp only [flatSer, nserOpt, flatTimeConst, List.length_cons]
      omega
  | .prod t u, h, hnn, π, v => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih1 := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [false]) v.1
      have ih2 := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) v.2
      simp only [flatSer, nserProd, flatTimeConst, List.length_append]
      omega
  | .sum t u, h, hnn, π, .inl a => by
      obtain ⟨ht, _⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, _⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [true]) a
      have hm : flatTimeConst t (π ++ [true]) ≤
          max (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true])) :=
        Nat.le_max_left _ _
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]
      omega
  | .sum t u, h, hnn, π, .inr b => by
      obtain ⟨_, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨_, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) b
      have hm : flatTimeConst u (π ++ [true]) ≤
          max (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true])) :=
        Nat.le_max_right _ _
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]
      omega

theorem sessDomSer_noNat_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp)
    (ho : sessOpFlat o = true) (hnh : isNonHmacSessOp o = true)
    (hnn : tyFlatNoNat (sessDomTy ℓ Pt o) = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).time x ≤
      24 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x).length + 900 := by
  have ht := flatSer_noNat_time_le (w := w) h13 (sessDomTy ℓ Pt o)
    (sessDom_tyFlat o ho) hnn [] x
  have hc1 := flatTimeConst_le_B (sessDomTy ℓ Pt o) []
  have hc2 : noTblConstB (sessDomTy ℓ Pt o) 0 ≤ 900 := by
    rcases o with os | og | osp | _ | _ | oc | _
    · cases os <;> first | exact Bool.noConfusion hnh |
        (dsimp only [sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, signalHdrT, noTblConstB]; omega)
    · cases og <;>
        (dsimp only [sessDomTy, AtomicGroupOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, noTblConstB]; omega)
    · cases osp <;> first | exact Bool.noConfusion ho |
        (dsimp only [sessDomTy, AtomicSpqrKemOp.dom, PB, B, PK, PtT, PU32, U8, U32, U64, BV128,
          BV256, BV512, PlainT, spqrParamsT, spqrVnT, spqrDirT, spqrPrevEntryT, spqrEpochLinkT,
          spqrChainT, noTblConstB]; omega)
    · dsimp only [sessDomTy, PtT, noTblConstB]; omega
    · dsimp only [sessDomTy, PK, noTblConstB]; omega
    · cases oc <;> dsimp only [sessDomTy, PK, B, noTblConstB] <;> omega
    · dsimp only [sessDomTy, noTblConstB]; omega
  simp only [sessDomSer, prefixedFlatSer, nserPrefixed, List.length_append, List.length_nil] at hc1 ⊢
  omega

theorem xq17_static_t24_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true) (hpowF : isPow8E2EOp o = false)
    (hRawStat : ∀ n, e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (ht24 : (e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.time x ≤
      24 * ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.bits
        x).length + 900)
    (Kl : ℕ)
    (hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
            (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨o, ho⟩)))
            (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) ≤ Kl) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩))
          x)).length +
        2 * e2eOpRawExt ℓ o 0 + (Kl + 1) * (e2eOpGuardCap ℓ o + 1) + 10 * w + 5500 := by
  let Bij := compKindBij S ℓ Pt MP w (hwPos hWin)
  let g0 : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag := .inl (.inl ⟨o, ho⟩)
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w o ho hnh x)
  rw [hb] at ht24
  have hst := e2eOpSer_stk_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh
  have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ o + 1) (Nat.add_le_add_right hk 1)
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
    54 * (BitCodec.encode (Bij.toQ g0 x)).length + _ + _ + 10 * w + 5500
  simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte,
    hRawStat]
  unfold ndesTD
  dsimp only [Bij, compKindBij, g0] at ht24 hst hmul ⊢
  omega

/-! ## §4. `renameM` commutation & `KindOK.ret` unpacking -/

theorem exprUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (e : Expr (Ops.sum O₁ O₂) Γ t)
      (h : ExprOps IsInlOp e) (h' : ExprOps IsInlOp (e.renameM ξ)),
      exprUnInl (e.renameM ξ) h' = (exprUnInl e h).renameM ξ
  | _, _, _, _, .var _, _, _ | _, _, _, _, .unit, _, _ | _, _, _, _, .bool _, _, _
  | _, _, _, _, .nat _, _, _ | _, _, _, _, .none, _, _ | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, ξ, .op (Sum.inl o₁) a, h, h' =>
      congrArg (Expr.op o₁) (exprUnInl_renameM ξ a h.2 h'.2)
  | _, _, _, _, .op (Sum.inr _) _, h, _ => nomatch h.1
  | _, _, _, ξ, .mulK k a, h, h' => congrArg (Expr.mulK k) (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .divK k a, h, h' => congrArg (Expr.divK k) (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .modK k a, h, h' => congrArg (Expr.modK k) (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .not a, h, h' => congrArg Expr.not (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .fst a, h, h' => congrArg Expr.fst (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .snd a, h, h' => congrArg Expr.snd (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .inl a, h, h' => congrArg Expr.inl (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .inr a, h, h' => congrArg Expr.inr (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .some a, h, h' => congrArg Expr.some (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .len a, h, h' => congrArg Expr.len (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .tconst a, h, h' => congrArg Expr.tconst (exprUnInl_renameM ξ a h h')
  | _, _, _, ξ, .add a b, h, h' =>
      congrArg₂ Expr.add (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM ξ b h.2 h'.2)
  | _, _, _, ξ, .sub a b, h, h' =>
      congrArg₂ Expr.sub (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM ξ b h.2 h'.2)
  | _, _, _, ξ, .lt a b, h, h' =>
      congrArg₂ Expr.lt (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM ξ b h.2 h'.2)
  | _, _, _, ξ, .eqN a b, h, h' =>
      congrArg₂ Expr.eqN (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM ξ b h.2 h'.2)
  | _, _, _, ξ, .and a b, h, h' =>
      congrArg₂ Expr.and (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM ξ b h.2 h'.2)
  | _, _, _, ξ, .pair a b, h, h' =>
      congrArg₂ Expr.pair (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM ξ b h.2 h'.2)
  | _, _, _, ξ, .cons a b, h, h' =>
      congrArg₂ Expr.cons (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM ξ b h.2 h'.2)
  | _, _, _, ξ, .take a b, h, h' =>
      congrArg₂ Expr.take (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM ξ b h.2 h'.2)
  | _, _, _, ξ, .appendL K a b, h, h' =>
      congrArg₂ (Expr.appendL K) (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM ξ b h.2 h'.2)
  | _, _, _, ξ, .tget a b, h, h' =>
      congrArg₂ Expr.tget (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM ξ b h.2 h'.2)
  | _, _, _, ξ, .letE a b, h, h' =>
      congrArg₂ Expr.letE (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM (liftRen ξ) b h.2 h'.2)
  | _, _, _, ξ, .findB K a b, h, h' =>
      congrArg₂ (Expr.findB K) (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM (liftRen ξ) b h.2 h'.2)
  | _, _, _, ξ, .anyB K a b, h, h' =>
      congrArg₂ (Expr.anyB K) (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM (liftRen ξ) b h.2 h'.2)
  | _, _, _, ξ, .mapB K a b, h, h' =>
      congrArg₂ (Expr.mapB K) (exprUnInl_renameM ξ a h.1 h'.1) (exprUnInl_renameM (liftRen ξ) b h.2 h'.2)
  | _, _, _, ξ, .ite a b c, h, h' =>
      (congrArg (fun x => Expr.ite x _ _) (exprUnInl_renameM ξ a h.1 h'.1)).trans
        (congrArg₂ (Expr.ite _) (exprUnInl_renameM ξ b h.2.1 h'.2.1) (exprUnInl_renameM ξ c h.2.2 h'.2.2))
  | _, _, _, ξ, .tset a b c, h, h' =>
      (congrArg (fun x => Expr.tset x _ _) (exprUnInl_renameM ξ a h.1 h'.1)).trans
        (congrArg₂ (Expr.tset _) (exprUnInl_renameM ξ b h.2.1 h'.2.1) (exprUnInl_renameM ξ c h.2.2 h'.2.2))
  | _, _, _, ξ, .caseOpt a b c, h, h' =>
      (congrArg (fun x => Expr.caseOpt x _ _) (exprUnInl_renameM ξ a h.1 h'.1)).trans
        (congrArg₂ (Expr.caseOpt _) (exprUnInl_renameM ξ b h.2.1 h'.2.1)
          (exprUnInl_renameM (liftRen ξ) c h.2.2 h'.2.2))
  | _, _, _, ξ, .caseSum a b c, h, h' =>
      (congrArg (fun x => Expr.caseSum x _ _) (exprUnInl_renameM ξ a h.1 h'.1)).trans
        (congrArg₂ (Expr.caseSum _) (exprUnInl_renameM (liftRen ξ) b h.2.1 h'.2.1)
          (exprUnInl_renameM (liftRen ξ) c h.2.2 h'.2.2))
  | _, _, _, ξ, .foldrB K a b c, h, h' =>
      (congrArg (fun x => Expr.foldrB K x _ _) (exprUnInl_renameM ξ a h.1 h'.1)).trans
        (congrArg₂ (Expr.foldrB K _) (exprUnInl_renameM ξ b h.2.1 h'.2.1)
          (exprUnInl_renameM (liftRen (liftRen ξ)) c h.2.2 h'.2.2))

theorem compUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps IsInlOp c) (h' : CompOps IsInlOp (c.renameM ξ)),
      compUnInl (c.renameM ξ) h' = (compUnInl c h).renameM ξ
  | _, _, _, ξ, .ret e, h, h' => congrArg Comp.ret (exprUnInl_renameM ξ e h h')
  | _, _, _, ξ, .sample s e, h, h' => congrArg (Comp.sample s) (exprUnInl_renameM ξ e h h')
  | _, _, _, ξ, .query g e, h, h' => congrArg (Comp.query g) (exprUnInl_renameM ξ e h h')
  | _, _, _, ξ, .bind c k, h, h' =>
      congrArg₂ Comp.bind (compUnInl_renameM ξ c h.1 h'.1)
        (compUnInl_renameM (liftRen ξ) k h.2 h'.2)
  | _, _, _, ξ, .ite a b c, h, h' =>
      (congrArg (fun x => Comp.ite x _ _) (exprUnInl_renameM ξ a h.1 h'.1)).trans
        (congrArg₂ (Comp.ite _) (compUnInl_renameM ξ b h.2.1 h'.2.1)
          (compUnInl_renameM ξ c h.2.2 h'.2.2))
  | _, _, _, ξ, .caseOpt a b c, h, h' =>
      (congrArg (fun x => Comp.caseOpt x _ _) (exprUnInl_renameM ξ a h.1 h'.1)).trans
        (congrArg₂ (Comp.caseOpt _) (compUnInl_renameM ξ b h.2.1 h'.2.1)
          (compUnInl_renameM (liftRen ξ) c h.2.2 h'.2.2))
  | _, _, _, ξ, .caseSum a b c, h, h' =>
      (congrArg (fun x => Comp.caseSum x _ _) (exprUnInl_renameM ξ a h.1 h'.1)).trans
        (congrArg₂ (Comp.caseSum _) (compUnInl_renameM (liftRen ξ) b h.2.1 h'.2.1)
          (compUnInl_renameM (liftRen ξ) c h.2.2 h'.2.2))
  | _, _, _, ξ, .iter n e b, h, h' =>
      congrArg₂ (Comp.iter n) (exprUnInl_renameM ξ e h.1 h'.1)
        (compUnInl_renameM (liftRen ξ) b h.2 h'.2)
  | _, _, _, ξ, .findM K l p, h, h' =>
      congrArg₂ (Comp.findM K) (exprUnInl_renameM ξ l h.1 h'.1)
        (compUnInl_renameM (liftRen ξ) p h.2 h'.2)
  | _, _, _, ξ, .anyM K l p, h, h' =>
      congrArg₂ (Comp.anyM K) (exprUnInl_renameM ξ l h.1 h'.1)
        (compUnInl_renameM (liftRen ξ) p h.2 h'.2)
  | _, _, _, ξ, .mapM K l f, h, h' =>
      congrArg₂ (Comp.mapM K) (exprUnInl_renameM ξ l h.1 h'.1)
        (compUnInl_renameM (liftRen ξ) f h.2 h'.2)
  | _, _, _, ξ, .consumeFirstM K l p mk, h, h' =>
      (congrArg (fun x => Comp.consumeFirstM K x _ _) (exprUnInl_renameM ξ l h.1 h'.1)).trans
        (congrArg₂ (Comp.consumeFirstM K _) (compUnInl_renameM (liftRen ξ) p h.2.1 h'.2.1)
          (exprUnInl_renameM (liftRen ξ) mk h.2.2 h'.2.2))
  | _, _, _, ξ, .foldM K l z f, h, h' =>
      (congrArg (fun x => Comp.foldM K x _ _) (exprUnInl_renameM ξ l h.1 h'.1)).trans
        (congrArg₂ (Comp.foldM K _) (exprUnInl_renameM ξ z h.2.1 h'.2.1)
          (compUnInl_renameM (liftRen (liftRen ξ)) f h.2.2 h'.2.2))

theorem inlR_renameM {S₀ : Sig} {O : Ops S₀} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    (I' : Iface S₀ T₁) (Rt : RestQ S₀ T₁) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t),
      Comp.inlR I' Rt (c.renameM ξ) = (Comp.inlR I' Rt c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (inlR_renameM I' Rt ξ c) (inlR_renameM I' Rt (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (inlR_renameM I' Rt ξ c) (inlR_renameM I' Rt ξ d)
  | _, _, _, ξ, .caseOpt e n s =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ)) (inlR_renameM I' Rt ξ n)
        (inlR_renameM I' Rt (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r =>
      congrArg₂ (Comp.caseSum (e.renameM ξ)) (inlR_renameM I' Rt (liftRen ξ) l)
        (inlR_renameM I' Rt (liftRen ξ) r)
  | _, _, _, ξ, .iter n e b =>
      congrArg (Comp.iter n (e.renameM ξ)) (inlR_renameM I' Rt (liftRen ξ) b)
  | _, _, _, ξ, .findM K l p =>
      congrArg (Comp.findM K (l.renameM ξ)) (inlR_renameM I' Rt (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p =>
      congrArg (Comp.anyM K (l.renameM ξ)) (inlR_renameM I' Rt (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l f =>
      congrArg (Comp.mapM K (l.renameM ξ)) (inlR_renameM I' Rt (liftRen ξ) f)
  | _, _, _, ξ, .consumeFirstM K l p mk =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (inlR_renameM I' Rt (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z f =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ))
        (inlR_renameM I' Rt (liftRen (liftRen ξ)) f)

theorem kindOK_ret_unpack {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P (.ret e) Q B) (ρ : Env Γ)
    (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc e ρ ∧ Q ρ (e.eval ρ) ∧ exprWork W.f e ρ ≤ B := by
  have hmem : e.eval ρ ∈ gsupp I A (wireEval (Comp.ret e : Comp O I Γ t) ρ) := by
    simp [wireEval, gsupp]
  exact ⟨h.sok.fits ρ hp hρ, h.sok.post ρ hp hρ (e.eval ρ) hmem, h.sok.dyn ρ hp hρ⟩

theorem exprOps_mono {S₀ : Sig} {O : Ops S₀} {P₁ P₂ : O.Op → Prop} (hP : ∀ o, P₁ o → P₂ o)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : ExprOps P₁ e) : ExprOps P₂ e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact ⟨hP o h.1, ih h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩

/-! ## §5. `liftE2EExpr` / `liftEnv` / `unliftVal` helpers -/

/-- Type-cast inverse of `liftVal`. -/
@[expose] def unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

/-- Every lifted environment is in the image of `liftEnv`. -/
theorem exists_liftEnv {ℓ : ℕ} {Pt : Type} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} (ρ : Env (liftCtx (Pt := Pt) Γ)),
      ∃ ρ0 : Env Γ, liftEnv ρ0 = ρ
  | [], .nil => ⟨.nil, rfl⟩
  | _ :: _, .cons x ρ => by
      obtain ⟨ρ0, h⟩ := exists_liftEnv ρ
      refine ⟨.cons (unliftVal x) ρ0, ?_⟩
      show Env.cons (liftVal (unliftVal x)) (liftEnv ρ0) = .cons x ρ
      rw [h, liftVal_unliftVal]

/-- Cast-free lifting of any `e2ePureOp o a` whose lifted domain/codomain match `liftPureOp o`. -/
theorem liftE2EExpr_e2ePureOp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (o : E2EPureOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (o.dom ℓ))
    (hdom : liftTy (Pt := Pt) (o.dom ℓ) =
      (atomicE2EOps ℓ P C K decT encT).dom (.inl (.inl (liftPureOp o))))
    (hcod : (atomicE2EOps ℓ P C K decT encT).cod (.inl (.inl (liftPureOp o))) =
      liftTy (Pt := Pt) (o.cod ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp o a) =
      castExprTy hcod (Expr.op (O := atomicE2EOps ℓ P C K decT encT)
        (.inl (.inl (liftPureOp o))) (castExprTy hdom (liftE2EExpr (Pt := Pt) a))) := rfl

theorem castExprTy_eq_self_core {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (h : t = t) (e : Expr O Γ t) : castExprTy h e = e := rfl

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
