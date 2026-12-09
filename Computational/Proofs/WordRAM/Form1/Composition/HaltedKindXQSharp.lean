/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindOK`, `rkSiteD`, `lowerKindC`, `lowerKindE` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
-- proof-setup: allow-public-import (`QueryCodeCleanOn`, `compKindWireShortAns`, `ExtOKCHaltOn` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
-- proof-setup: allow-public-import (`GhostSnapWFW` in exported `KindReach`)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
-- proof-setup: allow-public-import (`drvTy`, `sessHTy` in exported `KindReach`)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`compKindQueryCode17`, `compKindBij` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Per-op sharp `XQ` bound on `compKindQueryCode17` (`HaltedKindXQSharp`, #66 GENERIC-KOK H3b)

Untrusted, proofs only. Sharpens `HaltedKindSimExpr.xq17_io_op_54_le` to a per-op `xqOpK ℓ o`,
with closed constants for `spqrBraidRecv`, `aes256CbcDec`, `signalMsgVerifyMac`, and
`checkRatchetKeyOnCurve`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp

open OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Primitives Setup keyIndSpec)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicGroupOp AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Iface PB PK
  PU32 PlainT PtT Sig SigCodec Ty U8 U32 U64 atomicE2EOps atomicSig signalHdrT spqrChainT spqrDirT
  spqrEpochLinkT spqrParamsT spqrPrevEntryT spqrVnT)
open SessionPrim (SessOp)
open ReductionDsl.OpQueryE2EBij (e2eIface modelRawTbl)
open WordRAM.Compile.Interface (numRegs)
open CompQuerySer (compKindQueryCode e2eOpCod_adm e2eOpCod_dyn_layK_le e2eOpCod_layK_le
  e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits e2eOpSer_stk_le flatTimeConst_le_B
  isDynAnsE2EOp isNonHmacSessOp isPow8E2EOp noTblConstB)
open HaltedKindSOKD (isIOOp ramWordWindow_ge64)
open HaltedKindSimExpr (KindReach compKindQueryCode17 xq17_io_op_54_le xq17_op_eq)
open HaltedQueryCodecInst (hwFour)
open Inst2 (isNonHmacE2EOp)
open Inst1 (compKindBij compKindIface e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open WordRAM.Native.DesCost (layK ndesTD)
open WordRAM.Native.SerI (nserBase nserBool nserOpt nserPrefixed nserProd nserSum nserUnit)
open WordRAM.Native.SessAnsBridge (adm_noTbl)
open WordRAM.Native.SessLay (sLay)
open WordRAM.Native.SessQuerySer (flatSer flatTimeConst prefixedFlatSer regQ_ge13 sessDomSer
  sessDomTy sessDom_tyFlat sessOpFlat tyFlat)

section QueryCode17Sharp

private def tyFlatNoNat {S₀ : Sig} : Ty S₀ → Bool
  | .unit | .bool | .base _ => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => tyFlatNoNat t
  | .prod t u | .sum t u => tyFlatNoNat t && tyFlatNoNat u

private theorem flatSer_noNat_time_le {S₀ : Sig} [SigCodec S₀]
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (h : tyFlat t = true) (_ : tyFlatNoNat t = true) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        24 * ((flatSer (w := w) h13 t h π).bits v).length + flatTimeConst t π
  | .base _, _, _, _, _ => by simp only [flatSer, nserBase, flatTimeConst]; omega
  | .unit, _, _, _, _ => by simp only [flatSer, nserUnit, flatTimeConst, List.length_nil]; omega
  | .bool, _, _, _, _ => by
      simp only [flatSer, nserBool, flatTimeConst, List.length_singleton]; omega
  | .nat, _, hnn, _, _ | .list _, _, hnn, _, _ | .tbl _, _, hnn, _, _ => Bool.noConfusion hnn
  | .opt _, _, _, _, none => by
      simp only [flatSer, nserOpt, flatTimeConst, List.length_singleton]; omega
  | .opt t, h, hnn, π, some a => by
      have ih := flatSer_noNat_time_le (w := w) h13 t h hnn (π ++ [false]) a
      simp only [flatSer, nserOpt, flatTimeConst, List.length_cons]; omega
  | .prod t u, h, hnn, π, v => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih1 := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [false]) v.1
      have ih2 := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) v.2
      simp only [flatSer, nserProd, flatTimeConst, List.length_append]; omega
  | .sum t u, h, hnn, π, .inl a => by
      obtain ⟨ht, _⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, _⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [true]) a
      have hm := Nat.le_max_left (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega
  | .sum t u, h, hnn, π, .inr b => by
      obtain ⟨_, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨_, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) b
      have hm := Nat.le_max_right (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega

private theorem sessDomSer_noNat_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp)
    (ho : sessOpFlat o = true) (hnh : isNonHmacSessOp o = true)
    (hnn : tyFlatNoNat (sessDomTy ℓ Pt o) = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).time x ≤
      24 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x).length + 900 := by
  have ht := flatSer_noNat_time_le (w := w) h13 (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) hnn [] x
  have hc1 := flatTimeConst_le_B (sessDomTy ℓ Pt o) []
  have hc2 : noTblConstB (sessDomTy ℓ Pt o) 0 ≤ 900 := by
    rcases o with os | og | osp | _ | _ | oc | _
    · cases os <;> first | exact Bool.noConfusion hnh |
        (dsimp only [sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, signalHdrT, noTblConstB]; omega)
    · cases og <;> (dsimp only [sessDomTy, AtomicGroupOp.dom, PB, B, PK, PtT, PU32, U32, U64,
        BV128, BV256, BV512, PlainT, noTblConstB]; omega)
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

private theorem e2eOpSer_io_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type}
    {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)
    (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (hio : isIOOp o = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (e2eOpSer MP J w o ho hnh).2.time x ≤
      24 * ((e2eOpSer MP J w o ho hnh).2.bits x).length + 900 := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | _))
  · exact Bool.noConfusion ho
  · exact Bool.noConfusion hio
  · exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
      (.curve .checkRatchetKeyOnCurve) rfl rfl rfl x
  · exact Bool.noConfusion hio
  · exact Bool.noConfusion hio
  · have hnh_os : isNonHmacSessOp (.sym os) = true := by
      cases os <;> first | exact Bool.noConfusion hio | rfl
    have hnn_os : tyFlatNoNat (sessDomTy ℓ Pt (.sym os)) = true := by
      cases os <;> first | exact Bool.noConfusion hio | rfl
    exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
      (.sym os) rfl hnh_os hnn_os x
  · cases osp <;> first | exact Bool.noConfusion hio |
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrBraidRecv) rfl rfl rfl x
  · exact Bool.noConfusion hio

/-- Per-op additive constant of the sharp `XQ` bound. -/
@[expose] def xqOpK (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) : ℕ :=
  if isDynAnsE2EOp o = true then 186 * 8193 + 2 ^ 19 + 4096
  else 10001 * (e2eOpGuardCap ℓ o + 1) + 2 ^ 21 + 4096

/-- **Per-op sharp `XQ + 6` bound** on the `6` `isIOOp` operations. -/
theorem xq17_io_op_cap_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (hio : isIOOp o = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length
        + 3400 * ℓ + xqOpK ℓ o := by
  let Bij := compKindBij S ℓ Pt MP w (hwPos hWin)
  let g0 : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag := .inl (.inl ⟨o, ho⟩)
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have hnh : isNonHmacE2EOp o = true := by
    rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;> try exact Bool.noConfusion hio
    · cases oc <;> rfl
    · cases os <;> first | exact Bool.noConfusion hio | rfl
    · cases osp <;> first | exact Bool.noConfusion hio | rfl
  have hpowF : isPow8E2EOp o = false := by
    rcases o with (_ | _) | ((_ | _) | _ | (_ | _)) <;> first | exact Bool.noConfusion hio | rfl
  have hst := e2eOpSer_stk_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w o ho hnh x)
  have ht24 := e2eOpSer_io_time_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh hio x
  rw [hb] at ht24
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  by_cases hdyn : isDynAnsE2EOp o = true
  · have hk := e2eOpCod_dyn_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho hdyn
    have hcap_le : e2eOpGuardCap ℓ o ≤ 18 * ℓ + 8192 := by
      rcases o with (_ | _) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
      cases os <;> first | exact Bool.noConfusion hdyn | (dsimp only [e2eOpGuardCap]; omega)
    have hraw_eq : ∀ n, e2eOpRawExt ℓ o n = n + 18 * ℓ + 2 ^ 18 := fun n => by
      rcases o with (_ | _) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
      cases os <;> first | exact Bool.noConfusion hdyn | rfl
    have hmul : (layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
          (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨o, ho⟩)))
          (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) + 1) * (e2eOpGuardCap ℓ o + 1) ≤
        186 * (18 * ℓ + 8193) :=
      Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap_le 1)
    simp +zeta only [xqOpK, hdyn, ↓reduceIte, compKindQueryCode, hnh, ↓reduceDIte, hpowF,
      Bool.false_eq_true, hraw_eq, ndesTD]
    dsimp only [Bij, compKindBij, g0] at ht24 hmul ⊢; omega
  · have hdynF : isDynAnsE2EOp o = false := Bool.eq_false_iff.2 hdyn
    have hk := e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho
    have hraw : ∀ n, e2eOpRawExt ℓ o n ≤ 2 ^ 20 := fun n => by
      rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;> try exact Bool.noConfusion hio
      · cases oc <;> first | exact Bool.noConfusion hio | (dsimp only [e2eOpRawExt]; omega)
      · cases os <;> first | exact Bool.noConfusion hio | exact Bool.noConfusion hdynF |
          (dsimp only [e2eOpRawExt]; omega)
      · cases osp <;> first | exact Bool.noConfusion hio | (dsimp only [e2eOpRawExt]; omega)
    have hhr := hraw (BitCodec.encode (Bij.toQ g0 x)).length
    have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ o + 1) (Nat.add_le_add_right hk 1)
    simp +zeta only [xqOpK, hdynF, Bool.false_eq_true, ↓reduceIte, compKindQueryCode, hnh,
      ↓reduceDIte, hpowF, ndesTD]
    dsimp only [Bij, compKindBij, g0] at ht24 hhr hmul ⊢; omega

theorem xqOpK_spqrBraidRecv (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inr (.inl .spqrBraidRecv)))) = 10488919825 := by
  simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]; norm_num

theorem xqOpK_aes256CbcDec (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inl .aes256CbcDec))) = 2052282 := by
  simp only [xqOpK, isDynAnsE2EOp, ↓reduceIte]; norm_num

theorem xqOpK_signalMsgVerifyMac (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inl .signalMsgVerifyMac))) = 12352273 := by
  simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]; norm_num

theorem xqOpK_checkRatchetKeyOnCurve (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inl (.inr .checkRatchetKeyOnCurve)) = 12352273 := by
  simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]; norm_num

end QueryCode17Sharp

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp
