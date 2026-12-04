/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compKindQueryCode17`, `compKindBij` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Sharp per-op `XQ` bounds on the static SPQR chain ops (`HaltedKindXQSpqrSharp`, #67)

Untrusted, proofs only. Sibling of `HaltedKindXQSharp` (which covers the six `isIOOp` ops) for
the four static, non-`isIOOp` SPQR chain operations queried by `SpqrRecv`:
`.spqrNegotiateInit`, `.spqrChainFromVn`, `.spqrChainAddEpoch`, `.spqrChainNextKey`.

The generic `xq17_*_static_op_le` lemmas of `HaltedKindDrSimSOKD` bound the answer-deserializer
term `(layK + 1) * (e2eOpGuardCap + 1)` through the uniform `layK ≤ 10000`
(`e2eOpCod_layK_le`). Here each op's codomain layout constant is bounded by its actual
`layKB` (`254`, `2813`, `2850`, `537`). On the three ops with flat, `.nat`-free, list-free
domains (`NegotiateInit`, `FromVn`, `NextKey`), the query-serializer slope is also sharpened from
`321` to `54` per query bit, via the `24`/bit flat serializer time bound (the time lemmas
`tyFlatNoNat` / `flatSer_noNat_time_le` / `sessDomSer_noNat_time_le` are declared `private` in
`HaltedKindSimExpr` (and re-copied in `HaltedKindXQSharp`), so they are not importable and are
reproduced verbatim here). `.spqrChainAddEpoch` keeps the static slope `321`, because its domain
carries the nested lists of `spqrChainT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSpqrSharp

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Iface PB PK PU32 PlainT
  PtT Sig Ty U8 U32 U64 atomicE2EOps atomicSig)
open SessionPrim (SessOp)
open Computational.Proofs.ReductionDsl.OpQuery (liftIface withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl modelRawTbl)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS compKindQueryCode
  compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits
  e2eOpSer_stk_le flatTimeConst_le_B isDynAnsE2EOp isNonHmacSessOp isPow8E2EOp layKB layK_sLay_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17
  xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserOpt nserPrefixed nserProd
  nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatTimeConst prefixedFlatSer
  regQ_ge13 sessDomSer sessDomTy sessOpFlat tyFlat)

/-! ## 1. Flat `.nat`-free serializer time (`24` per bit; verbatim from `HaltedKindXQSharp`) -/

private def tyFlatNoNat {S₀ : Sig} : Ty S₀ → Bool
  | .unit | .bool | .base _ => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => tyFlatNoNat t
  | .prod t u | .sum t u => tyFlatNoNat t && tyFlatNoNat u

private theorem flatSer_noNat_time_le {S₀ : Sig} [_root_.ReductionDsl.SigCodec S₀]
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

private theorem sessDomSer_noNat_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp)
    (ho : sessOpFlat o = true) (hnh : isNonHmacSessOp o = true)
    (hnn : tyFlatNoNat (sessDomTy ℓ Pt o) = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).time x ≤
      24 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x).length + 900 := by
  have ht := flatSer_noNat_time_le (w := w) h13 (sessDomTy ℓ Pt o)
    (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDom_tyFlat o ho) hnn [] x
  have hc1 := flatTimeConst_le_B (sessDomTy ℓ Pt o) []
  have hc2 : Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB
      (sessDomTy ℓ Pt o) 0 ≤ 900 := by
    rcases o with os | og | osp | _ | _ | oc | _
    · cases os <;> first | exact Bool.noConfusion hnh |
        (dsimp only [sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, _root_.ReductionDsl.signalHdrT,
          Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega)
    · cases og <;>
        (dsimp only [sessDomTy, _root_.ReductionDsl.AtomicGroupOp.dom, PB, B, PK, PtT, PU32, U32,
          U64, BV128, BV256, BV512, PlainT,
          Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega)
    · cases osp <;> first | exact Bool.noConfusion ho |
        (dsimp only [sessDomTy, AtomicSpqrKemOp.dom, PB, B, PK, PtT, PU32, U8,
          U32, U64, BV128, BV256, BV512, PlainT, _root_.ReductionDsl.spqrParamsT,
          _root_.ReductionDsl.spqrVnT, _root_.ReductionDsl.spqrDirT,
          _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrEpochLinkT,
          _root_.ReductionDsl.spqrChainT,
          Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega)
    · dsimp only [sessDomTy, PtT,
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega
    · dsimp only [sessDomTy, PK,
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega
    · cases oc <;> dsimp only [sessDomTy, PK, B,
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB] <;> omega
    · dsimp only [sessDomTy,
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega
  simp only [sessDomSer, prefixedFlatSer, nserPrefixed, List.length_append, List.length_nil] at hc1 ⊢
  omega

/-! ## 2. Generic sharp static core (`54`/bit when the query serializer is `24`/bit) -/

/-- Static non-`.pow8` `MPrimG` op whose query serializer runs in `24 * bits + 900`:
`XQ + 6 ≤ 54 * qlen + 2 * rawExt + (layK + 1) * (cap + 1) + 10 * w + 5500`. -/
private theorem xq17_static_t24_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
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
    (Inst1.e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w o ho hnh x)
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

/-! ## 3. Per-op sharp bounds -/

/-- The four static SPQR chain ops (as `atomicE2EOps` ops). -/
abbrev opNeg (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  .inr (.inr (.inr (.inl .spqrNegotiateInit)))

/-- `.spqrChainFromVn` as an `atomicE2EOps` op. -/
abbrev opFromVn (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  .inr (.inr (.inr (.inl .spqrChainFromVn)))

/-- `.spqrChainAddEpoch` as an `atomicE2EOps` op. -/
abbrev opAdd (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  .inr (.inr (.inr (.inl .spqrChainAddEpoch)))

/-- `.spqrChainNextKey` as an `atomicE2EOps` op. -/
abbrev opNk (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  .inr (.inr (.inr (.inl .spqrChainNextKey)))

/-- `.chainStep` (Double Ratchet KDF-chain step) as an `atomicE2EOps` op. -/
abbrev opChainStep (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  .inr (.inr (.inl .chainStep))

/-- **Sharp `XQ + 6` on `.spqrNegotiateInit`**: slope `54`, constant `269,500,000`
(`layK ≤ 254`, `cap = rawExt = 2 ^ 20`; generic: `10001 * (2 ^ 20 + 1) ≈ 1.05e10`). -/
theorem xq17_spqrNegotiateInit_sharp_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opNeg ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨opNeg ℓ MP, ho⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opNeg ℓ MP, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
          (.inl (.inl ⟨opNeg ℓ MP, ho⟩)) x)).length + 269500000 := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have h := xq17_static_t24_le S ℓ w Pt MP hWin (opNeg ℓ MP) ho rfl rfl (fun _ => rfl) x
    (by
      dsimp only [e2eOpSer, NSerS.ofNSerI]
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrNegotiateInit) rfl rfl rfl x)
    254
    (by
      refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
      dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, AtomicSpqrKemOp.cod, B, layKB]
      omega)
  have hcap : e2eOpGuardCap ℓ (opNeg ℓ MP) = 2 ^ 20 := rfl
  have hraw : e2eOpRawExt ℓ (opNeg ℓ MP) 0 = 2 ^ 20 := rfl
  rw [hcap, hraw] at h
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  rw [h20] at h
  omega

/-- **Sharp `XQ + 6` on `.spqrChainFromVn`**: slope `54`, constant `22,560,000`
(`layK ≤ 2813`, `cap = 2048`, `rawExt = 2 ^ 23`). -/
theorem xq17_spqrChainFromVn_sharp_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opFromVn ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨opFromVn ℓ MP, ho⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opFromVn ℓ MP, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
          (.inl (.inl ⟨opFromVn ℓ MP, ho⟩)) x)).length + 22560000 := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have h := xq17_static_t24_le S ℓ w Pt MP hWin (opFromVn ℓ MP) ho rfl rfl (fun _ => rfl) x
    (by
      dsimp only [e2eOpSer, NSerS.ofNSerI]
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrChainFromVn) rfl rfl rfl x)
    2813
    (by
      refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
      dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, AtomicSpqrKemOp.cod, B, U32, U64, BV256, _root_.ReductionDsl.spqrParamsT,
        _root_.ReductionDsl.spqrDirT, _root_.ReductionDsl.spqrPrevEntryT,
        _root_.ReductionDsl.spqrEpochLinkT, _root_.ReductionDsl.spqrChainT, layKB]
      omega)
  have hcap : e2eOpGuardCap ℓ (opFromVn ℓ MP) = 2048 := rfl
  have hraw : e2eOpRawExt ℓ (opFromVn ℓ MP) 0 = 2 ^ 23 := rfl
  rw [hcap, hraw] at h
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  rw [h23] at h
  omega

/-- **Sharp `XQ + 6` on `.spqrChainNextKey`**: slope `54`, constant `822,000`
(`layK ≤ 537`, `cap = 1024`, `rawExt = 2 ^ 17`; generic: `≈ 1.2e7`). -/
theorem xq17_spqrChainNextKey_sharp_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opNk ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨opNk ℓ MP, ho⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opNk ℓ MP, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
          (.inl (.inl ⟨opNk ℓ MP, ho⟩)) x)).length + 822000 := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have h := xq17_static_t24_le S ℓ w Pt MP hWin (opNk ℓ MP) ho rfl rfl (fun _ => rfl) x
    (by
      dsimp only [e2eOpSer, NSerS.ofNSerI]
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrChainNextKey) rfl rfl rfl x)
    537
    (by
      refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
      dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, AtomicSpqrKemOp.cod, B, U32, BV256, layKB]
      omega)
  have hcap : e2eOpGuardCap ℓ (opNk ℓ MP) = 1024 := rfl
  have hraw : e2eOpRawExt ℓ (opNk ℓ MP) 0 = 2 ^ 17 := rfl
  rw [hcap, hraw] at h
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [h17] at h
  omega

/-- **Sharp `XQ + 6` on `.spqrChainAddEpoch`**: static slope `321` (the domain carries the
nested lists of `spqrChainT`), constant `17,123,000,000` (`layK ≤ 2850`, `cap = 6,000,000`,
`rawExt = 2 ^ 23`; generic: `10001 * 6000001 ≈ 6.0e10`). -/
theorem xq17_spqrChainAddEpoch_sharp_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opAdd ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨opAdd ℓ MP, ho⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opAdd ℓ MP, ho⟩)) x + 6 ≤
      321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
          (.inl (.inl ⟨opAdd ℓ MP, ho⟩)) x)).length + 17123000000 := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨opAdd ℓ MP, ho⟩ x]
  have h1 := compKindQueryCode_XQ_static_le S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin)
    (opAdd ℓ MP) ho rfl rfl x
  dsimp only at h1
  have hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨opAdd ℓ MP, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP _ (opAdd ℓ MP) ho))) ≤ 2850 := by
    refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
    dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
      e2eRawTbl, AtomicSpqrKemOp.cod, B, U32, U64, BV256, _root_.ReductionDsl.spqrParamsT,
      _root_.ReductionDsl.spqrDirT, _root_.ReductionDsl.spqrPrevEntryT,
      _root_.ReductionDsl.spqrEpochLinkT, _root_.ReductionDsl.spqrChainT, layKB]
    omega
  have hcap : e2eOpGuardCap ℓ (opAdd ℓ MP) = 6000000 := rfl
  have hraw : e2eOpRawExt ℓ (opAdd ℓ MP) 0 = 2 ^ 23 := rfl
  have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ (opAdd ℓ MP) + 1) (Nat.add_le_add_right hk 1)
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (.inl (.inl ⟨opAdd ℓ MP, ho⟩)) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨opAdd ℓ MP, ho⟩)) x)).length + _ + _ + 10 * w + 5500 at h1
  rw [hraw] at h1
  rw [hcap] at hmul h1
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  rw [h23] at h1
  omega

/-! ## 4. Closed corollaries at the `SpqrRecv` query lengths -/

/-- `.spqrChainNextKey` at `qlen ≤ 1024` (in-loop): `XQ + 6 ≤ 877,296`. -/
theorem xq17_spqrChainNextKey_sharp_1024 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opNk ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨opNk ℓ MP, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨opNk ℓ MP, ho⟩)) x)).length ≤ 1024) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opNk ℓ MP, ho⟩)) x + 6 ≤ 877296 := by
  have h := xq17_spqrChainNextKey_sharp_le S ℓ w Pt MP hWin ho x
  omega

/-- `.spqrChainNextKey` at `qlen ≤ 6,100,000` (forward call): `XQ + 6 ≤ 330,222,000`. -/
theorem xq17_spqrChainNextKey_sharp_6p1M (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opNk ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨opNk ℓ MP, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨opNk ℓ MP, ho⟩)) x)).length ≤ 6100000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opNk ℓ MP, ho⟩)) x + 6 ≤ 330222000 := by
  have h := xq17_spqrChainNextKey_sharp_le S ℓ w Pt MP hWin ho x
  omega

/-- `.spqrNegotiateInit` at `qlen ≤ 6,100,000`: `XQ + 6 ≤ 598,900,000`. -/
theorem xq17_spqrNegotiateInit_sharp_6p1M (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opNeg ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨opNeg ℓ MP, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨opNeg ℓ MP, ho⟩)) x)).length ≤ 6100000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opNeg ℓ MP, ho⟩)) x + 6 ≤ 598900000 := by
  have h := xq17_spqrNegotiateInit_sharp_le S ℓ w Pt MP hWin ho x
  omega

/-- `.spqrChainFromVn` at `qlen ≤ 6,100,000`: `XQ + 6 ≤ 351,960,000`. -/
theorem xq17_spqrChainFromVn_sharp_6p1M (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opFromVn ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨opFromVn ℓ MP, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨opFromVn ℓ MP, ho⟩)) x)).length ≤ 6100000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opFromVn ℓ MP, ho⟩)) x + 6 ≤ 351960000 := by
  have h := xq17_spqrChainFromVn_sharp_le S ℓ w Pt MP hWin ho x
  omega

/-- `.spqrChainAddEpoch` at `qlen ≤ 6,100,000`: `XQ + 6 ≤ 19,081,100,000`. -/
theorem xq17_spqrChainAddEpoch_sharp_6p1M (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opAdd ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨opAdd ℓ MP, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨opAdd ℓ MP, ho⟩)) x)).length ≤ 6100000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opAdd ℓ MP, ho⟩)) x + 6 ≤ 19081100000 := by
  have h := xq17_spqrChainAddEpoch_sharp_le S ℓ w Pt MP hWin ho x
  omega

/-- **Sharp `XQ + 6` on `.chainStep`** (DR loop op): slope `54`, constant `784,000`
(`layK ≤ 500`, `cap = 1024`, `rawExt = 2 ^ 17`). -/
theorem xq17_chainStep_sharp_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opChainStep ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨opChainStep ℓ MP, ho⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opChainStep ℓ MP, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
          (.inl (.inl ⟨opChainStep ℓ MP, ho⟩)) x)).length + 784000 := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have h := xq17_static_t24_le S ℓ w Pt MP hWin (opChainStep ℓ MP) ho rfl rfl (fun _ => rfl) x
    (by
      dsimp only [e2eOpSer, NSerS.ofNSerI]
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.sym .chainStep) rfl rfl rfl x)
    500
    (by
      refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
      dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, AtomicSymOp.cod, B, U32, BV256, layKB]
      omega)
  have hcap : e2eOpGuardCap ℓ (opChainStep ℓ MP) = 1024 := rfl
  have hraw : e2eOpRawExt ℓ (opChainStep ℓ MP) 0 = 2 ^ 17 := rfl
  rw [hcap, hraw] at h
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [h17] at h
  omega

/-- `.chainStep` at `qlen ≤ 1024` (in-loop): `XQ + 6 ≤ 839,296`. -/
theorem xq17_chainStep_sharp_1024 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (opChainStep ℓ MP)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨opChainStep ℓ MP, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨opChainStep ℓ MP, ho⟩)) x)).length ≤ 1024) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨opChainStep ℓ MP, ho⟩)) x + 6 ≤ 839296 := by
  have h := xq17_chainStep_sharp_le S ℓ w Pt MP hWin ho x
  omega

/-! ## 5. Regime A / B witnesses

The per-op bounds hold for every `RAMWordWindow w` (`64 ≤ w ≤ 192`) and every `ℓ`; the closed
constants are `ℓ`-free. Regime A (`w = 64`, `n = 2 ^ 20`) and Regime B (`w = 192`,
`n = 2 ^ 130`, `ℓ = 999999`) instantiate them verbatim; the arithmetic side conditions
(`10 * w + 5500` absorbed in each constant) are checked at both word sizes here. -/

theorem xqSpqrSharp_regimeA_B_witness :
    (2 * 2 ^ 20 + 255 * (2 ^ 20 + 1) + 10 * 64 + 5500 ≤ 269500000 ∧
      2 * 2 ^ 23 + 2814 * 2049 + 10 * 64 + 5500 ≤ 22560000 ∧
      2 * 2 ^ 17 + 538 * 1025 + 10 * 64 + 5500 ≤ 822000 ∧
      2 * 2 ^ 23 + 2851 * 6000001 + 10 * 64 + 5500 ≤ 17123000000 ∧
      2 * 2 ^ 17 + 501 * 1025 + 10 * 64 + 5500 ≤ 784000) ∧
    (2 * 2 ^ 20 + 255 * (2 ^ 20 + 1) + 10 * 192 + 5500 ≤ 269500000 ∧
      2 * 2 ^ 23 + 2814 * 2049 + 10 * 192 + 5500 ≤ 22560000 ∧
      2 * 2 ^ 17 + 538 * 1025 + 10 * 192 + 5500 ≤ 822000 ∧
      2 * 2 ^ 23 + 2851 * 6000001 + 10 * 192 + 5500 ≤ 17123000000 ∧
      2 * 2 ^ 17 + 501 * 1025 + 10 * 192 + 5500 ≤ 784000) := by
  decide

#print axioms xq17_spqrChainAddEpoch_sharp_6p1M
#print axioms xq17_spqrChainNextKey_sharp_1024
#print axioms xq17_spqrNegotiateInit_sharp_6p1M
#print axioms xq17_spqrChainFromVn_sharp_6p1M
#print axioms xq17_chainStep_sharp_1024
#print axioms xqSpqrSharp_regimeA_B_witness

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSpqrSharp
