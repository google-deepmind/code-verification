/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`e2eEmbed` in exported definitions)
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
-- proof-setup: allow-public-import (`Fix1275KCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots
-- proof-setup: allow-public-import (`KEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`SpqrQryOK`, `spqrKTag`, `compKindIface`, `compKindBij` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Consolidated TR-Arm Kem768, Fix1275, HonestExch, & NextCand Certificates (`AutoCompHaltedKindTrAux`)

Untrusted, proofs only (`std3`). Consolidated internal support module.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindTrAux

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renExpr)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed boolEqE
  boolOrE bytes2EqLitE e2eEmbed ekSideIsAE encRandBvE honestExchangeFailsC isHeaderReceivedV1E
  issue1275FixEsC issue1275ScanStepE kemTrackT nextKemCandC pGet swapChunk64StepC swapPairsStep64E
  trE_c trE_cand trE_e trE_st)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (liftIface withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (bits_le_of_le_pow
  fits_of_lt64 fits_opFitsK_of_le40)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK (KEOK.spqrTabled PureBnd)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindQueryCode
  compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpGuardCap e2eOpRawExt e2eOpSer_bits
  isDynAnsE2EOp isPow8E2EOp layKB layK_sLay_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind
  KCOK.caseSum_pure KCOK.conseq KCOK.iter_pure KCOK.renComp KCOK.ret KEOK.conseq KEOK.ite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (Fix1275KCOK
  NextCandKCOK trInT)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono
  KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr rkPureOpW
  rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.caseOpt KEOK.pair KEOK.pure compKindQueryCode17 kindUniformShp xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd (KEOK.not)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK spqrAOp
  spqrAOp_tabled spqrKTag)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh (trShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC (pureE? pureE?_spec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.DesCost (layK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp AtomicSpqrKemOp B BV256 BV512 Comp Env Expr Ops Ty Var
  atomicE2EOps atomicPureOps atomicSig e2eKeyIndTargetIface)
open _root_.SignalPqxdh (Setup keyIndSpec)

/-! ### Kem768ToQ -/

/-- Sharp `compKindQueryCode17` `XQ + 6` budgets for the five `kem768*` calls. -/
@[expose] def bqKem768FromSeed17 : ℕ := 32000000
@[expose] def bqKem768Encaps1_17 : ℕ := 76000000
@[expose] def bqKem768ValidPk17 : ℕ := 85000000
@[expose] def bqKem768Encaps2_17 : ℕ := 97000000
@[expose] def bqKem768Decaps17 : ℕ := 85000000

/-- Bundle of the five `kem768*` `SpqrQryOK` premises consumed by `honestExchangeFailsC`. -/
@[expose] def Kem768QryOK (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)
    (BqFS BqE1 BqV BqE2 BqD : ℕ) : Prop :=
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768FromSeed 1024 BqFS ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768Encaps1 (2 ^ 17) BqE1 ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768ValidPk (2 ^ 18) BqV ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768Encaps2 (2 ^ 18) BqE2 ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768Decaps (2 ^ 18) BqD

private theorem mk_kem768_qry (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (op : AtomicSpqrKemOp) (N Bq Kl Cap Raw : ℕ)
    (hdynF : isDynAnsE2EOp (spqrAOp ℓ MP op) = false)
    (hpowF : isPow8E2EOp (spqrAOp ℓ MP op) = false)
    (hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
        (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (spqrKTag S ℓ Pt MP w hWin op))
        (adm_noTbl _ (e2eOpCod_adm MP _ (spqrAOp ℓ MP op)
          (spqrAOp_tabled S ℓ Pt MP op)))) ≤ Kl)
    (hcap : e2eOpGuardCap ℓ (spqrAOp ℓ MP op) = Cap)
    (hraw : e2eOpRawExt ℓ (spqrAOp ℓ MP op) 0 = Raw)
    (hB : 321 * N + 2 * Raw + (Kl + 1) * (Cap + 1) + 7426 ≤ Bq) :
    SpqrQryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) op N Bq := by
  intro x hx
  refine ⟨?_, trivial⟩
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin)
    ⟨spqrAOp ℓ MP op, spqrAOp_tabled S ℓ Pt MP op⟩ x]
  have h1 := compKindQueryCode_XQ_static_le S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin)
    (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op) hdynF hpowF x
  dsimp only at h1
  have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ (spqrAOp ℓ MP op) + 1)
    (Nat.add_le_add_right hk 1)
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (spqrKTag S ℓ Pt MP w hWin op) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin op) x)).length + _ + _ + 10 * w + 5500 at h1
  rw [hraw] at h1; rw [hcap] at hmul h1
  dsimp only [spqrKTag] at hmul h1 hx ⊢
  omega

/-- Combined `Kem768QryOK` bundle witness at `compKindQueryCode17` (total: `375,000,000`). -/
theorem kem768QryOK_xq17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    Kem768QryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) bqKem768FromSeed17 bqKem768Encaps1_17 bqKem768ValidPk17
      bqKem768Encaps2_17 bqKem768Decaps17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mk_kem768_qry S ℓ w Pt MP hWin .kem768FromSeed 1024 bqKem768FromSeed17 465 65536 131072
      rfl rfl (by refine (layK_sLay_le ℓ Pt _ _).trans ?_; dsimp only [spqrKTag, spqrAOp, e2eIface,
        liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        AtomicSpqrKemOp.cod, B, layKB]; omega) rfl rfl (by unfold bqKem768FromSeed17; norm_num)
  · exact mk_kem768_qry S ℓ w Pt MP hWin .kem768Encaps1 (2 ^ 17) bqKem768Encaps1_17 500 65536 131072
      rfl rfl (by refine (layK_sLay_le ℓ Pt _ _).trans ?_; dsimp only [spqrKTag, spqrAOp, e2eIface,
        liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        AtomicSpqrKemOp.cod, B, BV256, layKB]; omega) rfl rfl (by unfold bqKem768Encaps1_17; norm_num)
  · exact mk_kem768_qry S ℓ w Pt MP hWin .kem768ValidPk (2 ^ 18) bqKem768ValidPk17 25 1024 131072
      rfl rfl (by refine (layK_sLay_le ℓ Pt _ _).trans ?_; dsimp only [spqrKTag, spqrAOp, e2eIface,
        liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        AtomicSpqrKemOp.cod, layKB]; omega) rfl rfl (by unfold bqKem768ValidPk17; norm_num)
  · exact mk_kem768_qry S ℓ w Pt MP hWin .kem768Encaps2 (2 ^ 18) bqKem768Encaps2_17 182 65536 131072
      rfl rfl (by refine (layK_sLay_le ℓ Pt _ _).trans ?_; dsimp only [spqrKTag, spqrAOp, e2eIface,
        liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        AtomicSpqrKemOp.cod, B, layKB]; omega) rfl rfl (by unfold bqKem768Encaps2_17; norm_num)
  · exact mk_kem768_qry S ℓ w Pt MP hWin .kem768Decaps (2 ^ 18) bqKem768Decaps17 182 1024 131072
      rfl rfl (by refine (layK_sLay_le ℓ Pt _ _).trans ?_; dsimp only [spqrKTag, spqrAOp, e2eIface,
        liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        AtomicSpqrKemOp.cod, BV256, layKB]; omega) rfl rfl (by unfold bqKem768Decaps17; norm_num)

section S_Fix1275KCOK

/-! ## Frame types & closed continuation -/

/-- Scan-loop state `(rem, flip?)`. -/
abbrev ST (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (B 512) (.opt .bool)
/-- Outer swap-loop state `(rem, acc)`. -/
abbrev P2 (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (B 2048) (B 2048)
/-- Inner pair-swap state `(rem, acc)`. -/
abbrev P64 (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (B 64) (B 64)

section Cont

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
  {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → CryptoGames.LibsignalSession.PublicKey}

/-- Scan-loop init `(errSlice, none)`. -/
@[expose] def errInitE (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {Γ : List (Ty (atomicSig ℓ Pt))} : Expr (atomicE2EOps ℓ P C K decT encT) (B 2080 :: Γ) (ST ℓ Pt) :=
  .pair (emb.pureE (.bytesTakeK 2080 512) (emb.pureE (.bytesDrop 2080) (.pair (.nat 1536) .v0))) .none

/-- `needsFlip`. -/
@[expose] def needsFlipE {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr (atomicE2EOps ℓ P C K decT encT) (ST ℓ Pt :: B 2080 :: Γ) .bool :=
  .caseOpt (.snd .v0) (.bool false) .v0

/-- Outer swap-loop init. -/
@[expose] def initSwapE (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr (atomicE2EOps ℓ P C K decT encT) (ST ℓ Pt :: B 2080 :: Γ) (P2 ℓ Pt) :=
  .pair (emb.pureE (.bytesTakeK 2080 2048) .v1) (emb.pureE (.bytesLit 2048 []) .unit)

/-- Final reassembly `take 2080 (acc ++ take 32 (drop 2048 es))`. -/
@[expose] def finalE (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr (atomicE2EOps ℓ P C K decT encT) (P2 ℓ Pt :: ST ℓ Pt :: B 2080 :: Γ) (B 2080) :=
  emb.pureE (.bytesTakeK (2048 + 32) 2080)
    (emb.pureE (.bytesCat 2048 32) (.pair (.snd .v0)
      (emb.pureE (.bytesTakeK 2080 32) (emb.pureE (.bytesDrop 2080) (.pair (.nat 2048) .v2)))))

/-- Mirror of the continuation of `issue1275FixEsC` after its argument `ret`. -/
@[expose] def fixK (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    Comp (atomicE2EOps ℓ P C K decT encT) I (B 2080 :: Γ) (B 2080) :=
  .bind (.iter 256 (errInitE emb) (.ret (issue1275ScanStepE emb)))
    (.ite needsFlipE
      (.bind (.iter 32 (initSwapE emb) (swapChunk64StepC emb)) (.ret (finalE emb)))
      (.ret .v1))

/-- Keep-top renaming `[a] → a :: Γ`. -/
@[expose] def ren1 {S₀ : _root_.ReductionDsl.Sig} {Γ : List (Ty S₀)} {a : Ty S₀} :
    ∀ {u}, Var [a] u → Var (a :: Γ) u
  | _, .zero => .zero

theorem issue1275FixEsC_eq {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} (esE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (B 2080)) :
    issue1275FixEsC (e2eEmbed ℓ P C K decT encT) (I := I) esE =
      .bind (.ret esE) (renComp ren1 (fixK (e2eEmbed ℓ P C K decT encT) (I := I) (Γ := []))) := by
  unfold issue1275FixEsC fixK errInitE needsFlipE initSwapE finalE
  simp only [renComp, renExpr]
  rfl

end Cont

/-- Static budget matching `issue1275FixEsC` (`≈ 31.15B`). -/
@[expose] def bFixK (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) : ℕ :=
  (27200 * (errInitE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (Γ := [])).cost + 256 * (27200 * 1096)) +
    (0 + (27200 * (initSwapE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (Γ := [])).cost + 32 * (27200 * 26320) +
      27200 * (finalE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (Γ := [])).cost))

/-! ## Compact `PureBnd` byte-op combinators & stage certificates -/

section Proofs

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [BitCodec Pt] in
private theorem eval_pureE_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    (op : AtomicPureOp) (a : AE Γ ((atomicPureOps ℓ Pt).dom op)) (ρ : Env Γ) :
    ((EMB).pureE op a).eval ρ = (atomicPureOps ℓ Pt).eval op (a.eval ρ) := rfl

omit [BitCodec Pt] in
private theorem ite_fst_len_le {α β : Type} (c : Bool) (a b : List α × β) (n : ℕ)
    (ha : a.1.length ≤ n) (hb : b.1.length ≤ n) : (if c = true then a else b).1.length ≤ n := by
  cases c <;> assumption

omit [BitCodec Pt] in
private theorem ite_pair_len_le {α : Type} (c : Bool) (a b : List α × List α) (n : ℕ)
    (ha : a.1.length ≤ n ∧ a.2.length ≤ n) (hb : b.1.length ≤ n ∧ b.2.length ≤ n) :
    (if c = true then a else b).1.length ≤ n ∧ (if c = true then a else b).2.length ≤ n := by
  cases c <;> assumption

private theorem bits_le64_of_le10k {n : ℕ} (hn : n ≤ 10000) : _root_.ReductionDsl.bits n ≤ 64 :=
  bits_le_of_le_pow (hn.trans (by decide))

private theorem pb_bytesLit (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (m : ℕ+) (bs : List (BitVec 8)) (hbs : bs.length ≤ 10000) :
    PureBnd ℓ w Pt MP ((EMB).pureE (.bytesLit m bs) .unit) P (1600 * (m.val + 2 * bs.length + 3)) :=
  (PureBnd.atomicOp hWin (Bo := 1600 * (m.val + 2 * bs.length + 3)) (.bytesLit m bs) .unit
    (PureBnd.zeroWork hWin _ rfl)
    (fun _ _ => fits_of_lt64 hWin (by
      change (aEnc ℓ Pt (.bytes m) bs).length < 2 ^ 64
      rw [aEnc_bytes_length]; omega))
    (fun _ _ => by
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.eval]; omega)
    (fun _ _ => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      simp only [compSz, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.cost,
        AtomicPureOp.eval]; omega))).mono (by omega)

private theorem pb_bytesLen (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (m : ℕ+) {L Ba : ℕ} {a : AE Γ (B m)}
    (hm : m.val ≤ 10000) (hL : L ≤ 10000)
    (ha : PureBnd ℓ w Pt MP a P Ba) (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ L) :
    PureBnd ℓ w Pt MP ((EMB).pureE (.bytesLen m) a) P (Ba + 1600 * (m.val + L + 68)) :=
  (PureBnd.atomicOp hWin (Bo := 1600 * (m.val + L + 68)) (.bytesLen m) a ha
    (fun ρ hP => fits_of_lt64 hWin (by have := hlen ρ hP; change (a.eval ρ).length < 2 ^ 64; omega))
    (fun ρ hP => by
      have hl := hlen ρ hP; have hb := bits_le64_of_le10k (hl.trans hL)
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.eval]; omega)
    (fun ρ hP => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      have hl := hlen ρ hP; have hb := bits_le64_of_le10k (hl.trans hL)
      have hbm := bits_le64_of_le10k hm
      simp only [compSz, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.cost,
        AtomicPureOp.eval]; omega))).mono (by omega)

private theorem pb_bytesTakeK (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (m k : ℕ+) {L Ba : ℕ} {a : AE Γ (B m)}
    (hL : L ≤ 10000) (ha : PureBnd ℓ w Pt MP a P Ba) (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ L) :
    PureBnd ℓ w Pt MP ((EMB).pureE (.bytesTakeK m k) a) P (Ba + 1600 * (m.val + k.val + 2 * L + 3)) :=
  (PureBnd.atomicOp hWin (Bo := 1600 * (m.val + k.val + 2 * L + 3)) (.bytesTakeK m k) a ha
    (fun ρ hP => fits_of_lt64 hWin (by
      have hl := hlen ρ hP
      change (aEnc ℓ Pt (.bytes k) (List.take k.val (a.eval ρ))).length < 2 ^ 64
      rw [aEnc_bytes_length, List.length_take]; omega))
    (fun ρ hP => by
      have hl := hlen ρ hP
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.eval, List.length_take]
      omega)
    (fun ρ hP => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      have hl := hlen ρ hP
      simp only [compSz, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.cost,
        AtomicPureOp.eval, List.length_take]; omega))).mono (by omega)

private theorem pb_bytesDrop (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (m : ℕ+) (n : ℕ) {L Ba : ℕ} {a : AE Γ (B m)}
    (hn : n ≤ 10000) (hL : L ≤ 10000)
    (ha : PureBnd ℓ w Pt MP a P Ba) (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ L) :
    PureBnd ℓ w Pt MP ((EMB).pureE (.bytesDrop m) (.pair (.nat n) a)) P
      (Ba + 1600 * (m.val + 2 * L + 5)) :=
  (PureBnd.atomicOp hWin (Bo := 1600 * (m.val + 2 * L + 5)) (.bytesDrop m) (.pair (.nat n) a)
    (PureBnd.pair (PureBnd.nat n (fits_of_lt64 hWin (by omega))) ha)
    (fun ρ hP => fits_of_lt64 hWin (by
      have hl := hlen ρ hP
      change (aEnc ℓ Pt (.bytes m) (List.drop n (a.eval ρ))).length < 2 ^ 64
      rw [aEnc_bytes_length, List.length_drop]; omega))
    (fun ρ hP => by
      have hl := hlen ρ hP; have hbn := bits_le64_of_le10k hn
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.eval, Expr.eval,
        List.length_drop]; omega)
    (fun ρ hP => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      have hl := hlen ρ hP; have hbn := bits_le64_of_le10k hn
      simp only [compSz, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.cost,
        AtomicPureOp.eval, Expr.eval, List.length_drop]; omega))).mono (by omega)

private theorem pb_bytesCat (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (m n : ℕ+) {La Lb Ba Bb : ℕ} {a : AE Γ (B m)} {b : AE Γ (B n)}
    (hLa : La ≤ 10000) (hLb : Lb ≤ 10000)
    (ha : PureBnd ℓ w Pt MP a P Ba) (hb : PureBnd ℓ w Pt MP b P Bb)
    (hla : ∀ ρ, P ρ → (a.eval ρ).length ≤ La) (hlb : ∀ ρ, P ρ → (b.eval ρ).length ≤ Lb) :
    PureBnd ℓ w Pt MP ((EMB).pureE (.bytesCat m n) (.pair a b)) P
      (Ba + Bb + 1600 * (m.val + n.val + 2 * La + 2 * Lb + 5)) :=
  (PureBnd.atomicOp hWin (Bo := 1600 * (m.val + n.val + 2 * La + 2 * Lb + 5)) (.bytesCat m n)
    (.pair a b) (PureBnd.pair ha hb)
    (fun ρ hP => fits_of_lt64 hWin (by
      have h1 := hla ρ hP; have h2 := hlb ρ hP
      change (aEnc ℓ Pt (.bytes (m + n)) (a.eval ρ ++ b.eval ρ)).length < 2 ^ 64
      rw [aEnc_bytes_length, List.length_append]; omega))
    (fun ρ hP => by
      have h1 := hla ρ hP; have h2 := hlb ρ hP
      have hlen_app : (a.eval ρ ++ b.eval ρ).length = (a.eval ρ).length + (b.eval ρ).length :=
        List.length_append
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.eval, Expr.eval,
        hlen_app]; omega)
    (fun ρ hP => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      have h1 := hla ρ hP; have h2 := hlb ρ hP
      have hlen_app : (a.eval ρ ++ b.eval ρ).length = (a.eval ρ).length + (b.eval ρ).length :=
        List.length_append
      simp only [compSz, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.cost,
        AtomicPureOp.eval, Expr.eval, hlen_app]; omega))).mono (by omega)

private theorem pb_bytesEq2 (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {a : AE Γ (B 2)} (b0 b1 : BitVec 8)
    (ha : PureBnd ℓ w Pt MP a P 0) (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ 2) :
    PureBnd ℓ w Pt MP (bytes2EqLitE EMB a b0 b1) P 30000 := by
  unfold bytes2EqLitE
  refine (PureBnd.atomicOp hWin (Bo := 1600 * 6) (.bytesEq 2 2)
    (.pair a ((EMB).pureE (.bytesLit 2 [b0, b1]) .unit))
    (PureBnd.pair ha (pb_bytesLit hWin 2 [b0, b1] (by simp)))
    (fun _ _ => trivial)
    (fun ρ hP => by
      have hl := hlen ρ hP
      change (atomicPureOps ℓ Pt).ioW (.bytesEq 2 2) (a.eval ρ, [b0, b1]) ≤ 2 ^ 40
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, List.length_cons, List.length_nil]
      omega)
    (fun ρ hP => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      have hl := hlen ρ hP; have hw : 64 ≤ w := hWin.1
      change 1600 * (atomicPureOps ℓ Pt).cost (.bytesEq 2 2) +
        1600 * compSz ℓ Pt w (.bytesEq 2 2) (a.eval ρ, [b0, b1]) ≤ 1600 * 6
      have hdiv : min (a.eval ρ).length ([b0, b1] : List (BitVec 8)).length / w = 0 :=
        Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.min_le_right _ _) (by change 2 < w; omega))
      simp only [compSz, AtomicPureOp.cost, PNat.val_ofNat, hdiv]; omega))).mono
    (by simp only [PNat.val_ofNat, List.length_cons, List.length_nil]; omega)

private theorem scanStep_keok {Δ : List (Ty (atomicSig ℓ Pt))} :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun (ρ : Env (ST ℓ Pt :: Δ)) => (envHd ρ).1.length ≤ 512)
      (issue1275ScanStepE EMB (Γ := Δ))
      (fun _ y => y.1.length ≤ 512) (27200 * 1096) := by
  let P0 : Env (ST ℓ Pt :: Δ) → Prop := fun ρ => (envHd ρ).1.length ≤ 512
  let Pnone : Env (ST ℓ Pt :: Δ) → Prop := fun ρ => P0 ρ ∧ ((.snd .v0 : AE (ST ℓ Pt :: Δ) (.opt .bool)).eval ρ) = none
  let P2I : Env (B 2 :: ST ℓ Pt :: Δ) → Prop := fun ρ =>
    Pnone (envTl ρ) ∧ envHd ρ = ((EMB).pureE (.bytesTakeK 512 2) (.fst .v0)).eval (envTl ρ)
  have hp2 : ∀ ρ, P2I ρ → ((.v0 : AE (B 2 :: ST ℓ Pt :: Δ) (B 2)).eval ρ).length ≤ 2 := by
    intro (.cons p2 ρ1) ⟨_, heq⟩
    simp only [Expr.v0, Expr.eval, Env.get, envHd, envTl] at heq ⊢
    rw [heq]; exact List.length_take_le 2 _
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    unfold issue1275ScanStepE boolOrE
    refine (PureBnd.caseOpt (PureBnd.zeroWork hWin _ rfl)
      (PureBnd.ite
        (PureBnd.lt (PureBnd.nat 1 (fits_of_lt64 hWin (by decide)))
          (pb_bytesLen (P := Pnone) hWin 512 (L := 512) (by decide) (by decide)
            (PureBnd.zeroWork hWin (.fst .v0) rfl) (fun ρ h => by cases ρ; exact h.1)))
        (PureBnd.letE
          (pb_bytesTakeK (P := Pnone) hWin 512 2 (L := 512) (by decide)
            (PureBnd.zeroWork hWin (.fst .v0) rfl) (fun ρ h => by cases ρ; exact h.1))
          (PureBnd.ite
            (PureBnd.ite (pb_bytesEq2 (P := P2I) hWin 0x00#8 0x00#8 (PureBnd.zeroWork hWin .v0 rfl) hp2)
              (PureBnd.zeroWork hWin _ rfl)
              (pb_bytesEq2 (P := P2I) hWin 0xff#8 0xff#8 (PureBnd.zeroWork hWin .v0 rfl) hp2))
            (PureBnd.pair
              (pb_bytesDrop (P := P2I) hWin 512 2 (L := 512) (by decide) (by decide)
                (PureBnd.zeroWork hWin (.fst .v1) rfl)
                (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.1.1))
              (PureBnd.zeroWork hWin _ rfl))
            (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
              (PureBnd.some
                (PureBnd.ite (pb_bytesEq2 (P := P2I) hWin 0x00#8 0x01#8 (PureBnd.zeroWork hWin .v0 rfl) hp2)
                  (PureBnd.zeroWork hWin _ rfl)
                  (PureBnd.ite (pb_bytesEq2 (P := P2I) hWin 0x00#8 0x02#8 (PureBnd.zeroWork hWin .v0 rfl) hp2)
                    (PureBnd.zeroWork hWin _ rfl)
                    (pb_bytesEq2 (P := P2I) hWin 0xff#8 0xfe#8 (PureBnd.zeroWork hWin .v0 rfl) hp2)))))))
        (PureBnd.zeroWork hWin _ rfl))
      (PureBnd.zeroWork hWin _ rfl)).mono (by simp only [PNat.val_ofNat]; omega)
  case hpost =>
    intro ρ hrem
    rcases ρ with _ | ⟨⟨rem, fl⟩, ρ0⟩
    change rem.length ≤ 512 at hrem
    cases fl with
    | some _ => exact hrem
    | none =>
      exact ite_fst_len_le _ _ _ 512
        (ite_fst_len_le _ _ _ 512 (by change (List.drop 2 rem).length ≤ 512; rw [List.length_drop]; omega) hrem)
        hrem

private theorem pairStep_keok {Δ : List (Ty (atomicSig ℓ Pt))} :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun (ρ : Env (P64 ℓ Pt :: Δ)) => (envHd ρ).1.length ≤ 64 ∧ (envHd ρ).2.length ≤ 64)
      (swapPairsStep64E EMB (Γ := Δ))
      (fun _ y => y.1.length ≤ 64 ∧ y.2.length ≤ 64) 3000000 := by
  let P64I : Env (P64 ℓ Pt :: Δ) → Prop := fun ρ => (envHd ρ).1.length ≤ 64 ∧ (envHd ρ).2.length ≤ 64
  let eRem : AE (P64 ℓ Pt :: Δ) (B 64) := .fst .v0
  let eAcc : AE (P64 ℓ Pt :: Δ) (B 64) := .snd .v0
  have hrem : ∀ ρ, P64I ρ → (eRem.eval ρ).length ≤ 64 := fun ρ h => by cases ρ; exact h.1
  have hacc : ∀ ρ, P64I ρ → (eAcc.eval ρ).length ≤ 64 := fun ρ h => by cases ρ; exact h.2
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    unfold swapPairsStep64E
    have hb0 := pb_bytesTakeK (P := P64I) hWin 64 1 (L := 64) (by decide)
      (PureBnd.zeroWork hWin eRem rfl) hrem
    have hdrop1 := pb_bytesDrop (P := P64I) hWin 64 1 (L := 64) (by decide) (by decide)
      (PureBnd.zeroWork hWin eRem rfl) hrem
    have hb1 := pb_bytesTakeK (P := P64I) hWin 64 1 (L := 64) (by decide) hdrop1
      (fun ρ h => by rw [eval_pureE_eq]; simp only [AtomicPureOp.eval, Expr.eval, List.length_drop]; have := hrem ρ h; omega)
    have hsw := pb_bytesCat (P := P64I) hWin 1 1 (La := 1) (Lb := 1) (by decide) (by decide)
      hb1 hb0 (fun _ _ => by rw [eval_pureE_eq]; exact List.length_take_le 1 _)
      (fun _ _ => by rw [eval_pureE_eq]; exact List.length_take_le 1 _)
    have hrest := pb_bytesDrop (P := P64I) hWin 64 2 (L := 64) (by decide) (by decide)
      (PureBnd.zeroWork hWin eRem rfl) hrem
    have hcat := pb_bytesCat (P := P64I) hWin 64 (1 + 1) (La := 64) (Lb := 2) (by decide) (by decide)
      (PureBnd.zeroWork hWin eAcc rfl) hsw hacc
      (fun ρ _ => by
        change (List.take 1 (List.drop 1 (eRem.eval ρ)) ++ List.take 1 (eRem.eval ρ)).length ≤ 2
        rw [List.length_append]
        have h1 := List.length_take_le 1 (List.drop 1 (eRem.eval ρ))
        have h2 := List.length_take_le 1 (eRem.eval ρ); omega)
    have hacc' := pb_bytesTakeK (P := P64I) hWin (64 + (1 + 1)) 64 (L := 66) (by decide) hcat
      (fun ρ h => by
        have ha := hacc ρ h
        change (eAcc.eval ρ ++ (List.take 1 (List.drop 1 (eRem.eval ρ)) ++ List.take 1 (eRem.eval ρ))).length ≤ 66
        rw [List.length_append, List.length_append]
        have h1 := List.length_take_le 1 (List.drop 1 (eRem.eval ρ))
        have h2 := List.length_take_le 1 (eRem.eval ρ); omega)
    refine (PureBnd.ite
      (PureBnd.lt (PureBnd.nat 1 (fits_of_lt64 hWin (by decide)))
        (pb_bytesLen (P := P64I) hWin 64 (L := 64) (by decide) (by decide)
          (PureBnd.zeroWork hWin eRem rfl) hrem))
      (PureBnd.pair hrest hacc')
      (PureBnd.zeroWork hWin _ rfl)).mono (by simp only [PNat.add_coe, PNat.val_ofNat]; omega)
  case hpost =>
    intro ρ h
    rcases ρ with _ | ⟨⟨rem, acc⟩, ρ0⟩
    change rem.length ≤ 64 ∧ acc.length ≤ 64 at h
    exact ite_pair_len_le _ _ _ 64
      ⟨by change (List.drop 2 rem).length ≤ 64; rw [List.length_drop]; omega, List.length_take_le 64 _⟩ h

private theorem chunkStep_kcok {Δ : List (Ty (atomicSig ℓ Pt))} :
    KCOK S ℓ w cap MP hWin qc Q_dom
      (fun (ρ : Env (P2 ℓ Pt :: Δ)) => (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048)
      (swapChunk64StepC EMB (I := e2eKeyIndTargetIface S ℓ Pt) (Γ := Δ))
      (fun _ y => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048) (27200 * 26320) := by
  unfold swapChunk64StepC
  let P2I : Env (P2 ℓ Pt :: Δ) → Prop := fun ρ => (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048
  let P2T : Env (P2 ℓ Pt :: Δ) → Prop := fun ρ => P2I ρ ∧ True
  let PTail : Env (P64 ℓ Pt :: P2 ℓ Pt :: Δ) → Prop := fun ρ =>
    P2T (envTl ρ) ∧ (envHd ρ).1.length ≤ 64 ∧ (envHd ρ).2.length ≤ 64
  have hCond : PureBnd ℓ w Pt MP (.lt (.nat 63) ((EMB).pureE (.bytesLen 2048) (.fst .v0))) P2I 10000000 :=
    (PureBnd.lt (PureBnd.nat 63 (fits_of_lt64 hWin (by decide)))
      (pb_bytesLen (P := P2I) hWin 2048 (L := 2048) (by decide) (by decide)
        (PureBnd.zeroWork hWin (.fst .v0) rfl) (fun ρ h => by cases ρ; exact h.1))).mono
      (by simp only [PNat.val_ofNat]; omega)
  have hInit : PureBnd ℓ w Pt MP
      (.pair ((EMB).pureE (.bytesTakeK 2048 64) (.fst .v0)) ((EMB).pureE (.bytesLit 64 []) .unit)) P2T 15000000 :=
    (PureBnd.pair
      (pb_bytesTakeK (P := P2T) hWin 2048 64 (L := 2048) (by decide)
        (PureBnd.zeroWork hWin (.fst .v0) rfl) (fun ρ h => by cases ρ; exact h.1.1))
      (pb_bytesLit (P := P2T) hWin 64 [] (by decide))).mono
      (by simp only [PNat.val_ofNat, List.length_nil]; omega)
  have hTail : PureBnd ℓ w Pt MP
      (.pair ((EMB).pureE (.bytesDrop 2048) (.pair (.nat 64) (.fst .v1)))
        ((EMB).pureE (.bytesTakeK (2048 + 64) 2048)
          ((EMB).pureE (.bytesCat 2048 64) (.pair (.snd .v1) (.snd .v0))))) PTail 40000000 := by
    let eRem1 : AE (P64 ℓ Pt :: P2 ℓ Pt :: Δ) (B 2048) := .fst .v1
    let eAcc1 : AE (P64 ℓ Pt :: P2 ℓ Pt :: Δ) (B 2048) := .snd .v1
    let eSw : AE (P64 ℓ Pt :: P2 ℓ Pt :: Δ) (B 64) := .snd .v0
    have hrest := pb_bytesDrop (P := PTail) hWin 2048 64 (L := 2048) (by decide) (by decide)
      (PureBnd.zeroWork hWin eRem1 rfl)
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.1.1.1)
    have hcat := pb_bytesCat (P := PTail) hWin 2048 64 (La := 2048) (Lb := 64) (by decide) (by decide)
      (PureBnd.zeroWork hWin eAcc1 rfl) (PureBnd.zeroWork hWin eSw rfl)
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.1.1.2)
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.2.2)
    have hacc' := pb_bytesTakeK (P := PTail) hWin (2048 + 64) 2048 (L := 2112) (by decide) hcat
      (fun ρ h => by
        rcases ρ with _ | ⟨⟨_, sw⟩, _ | ⟨⟨_, acc⟩, _⟩⟩
        have h1 : acc.length ≤ 2048 := h.1.1.2
        have h2 : sw.length ≤ 64 := h.2.2
        change (acc ++ sw).length ≤ 2112; rw [List.length_append]; omega)
    exact (PureBnd.pair hrest hacc').mono (by simp only [PNat.add_coe, PNat.val_ofNat]; omega)
  refine KCOK.conseq
    (KCOK.ite (Qb := fun _ _ => True)
      (hCond.toKEOK_post fun _ _ => trivial)
      (KCOK.bind (a := P64 ℓ Pt)
        (KCOK.iter_pure 32 hInit.1 (fun _ _ y => y.1.length ≤ 64 ∧ y.2.length ≤ 64)
          (fits_of_lt64 hWin (by decide))
          (hInit.toKEOK_post fun _ _ => by
            change (List.take 64 _).length ≤ 64 ∧ ([] : List (BitVec 8)).length ≤ 64
            exact ⟨List.length_take_le 64 _, Nat.zero_le 64⟩)
          (fun _ _ => KCOK.ret (KEOK.conseq (pairStep_keok (Δ := P2 ℓ Pt :: Δ))
            (fun _ h _ => h.2) (fun _ _ _ _ h => h) le_rfl)))
        (KCOK.ret (hTail.toKEOK_post fun ρ h => by
          rcases ρ with _ | ⟨_, _ | ⟨⟨rem, _⟩, _⟩⟩
          have hr : rem.length ≤ 2048 := h.1.1.1
          change (List.drop 64 rem).length ≤ 2048 ∧ (List.take 2048 _).length ≤ 2048
          exact ⟨by rw [List.length_drop]; omega, List.length_take_le 2048 _⟩)))
      (KCOK.conseq (B := 0) (B' := (15000000 + 32 * 3000000) + 40000000)
        (KCOK.ret (KEOK.struct (B := 0) _ rfl fun ρ h => by cases ρ; exact h.1))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)

/-- **Closed continuation `KCOK`** in the frame `[B 2080]`. -/
theorem fixK_kcok :
    KCOK S ℓ w cap MP hWin qc Q_dom
      (fun (ρ : Env [B 2080]) => (envHd ρ).length ≤ 7281)
      (fixK EMB (I := e2eKeyIndTargetIface S ℓ Pt) (Γ := []))
      (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 16) (bFixK ℓ Pt MP) := by
  let P0 : Env [B (ℓ := ℓ) (Pt := Pt) 2080] → Prop := fun ρ => (envHd ρ).length ≤ 7281
  let P1 : Env [ST ℓ Pt, B (ℓ := ℓ) (Pt := Pt) 2080] → Prop := fun ρ => (P0 (envTl ρ) ∧ (envHd ρ).1.length ≤ 512) ∧ True
  let P2F : Env [P2 ℓ Pt, ST ℓ Pt, B (ℓ := ℓ) (Pt := Pt) 2080] → Prop := fun ρ =>
    P1 (envTl ρ) ∧ (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048
  have hErrB : PureBnd ℓ w Pt MP (errInitE EMB (Γ := [])) P0 (27200 * (errInitE EMB (Γ := [])).cost) := by
    unfold errInitE
    let e0 : AE [B 2080] (B 2080) := .v0
    have hdrop := pb_bytesDrop (P := P0) hWin 2080 1536 (L := 7281) (by decide) (by decide)
      (PureBnd.zeroWork hWin e0 rfl) (fun ρ h => by cases ρ; exact h)
    have htake := pb_bytesTakeK (P := P0) hWin 2080 512 (L := 7281) (by decide) hdrop
      (fun ρ h => by
        rcases ρ with _ | ⟨x, _⟩
        have hx : x.length ≤ 7281 := h
        change (List.drop 1536 x).length ≤ 7281; rw [List.length_drop]; omega)
    refine (PureBnd.pair htake (PureBnd.zeroWork hWin _ rfl)).mono ?_
    have hb1536 : _root_.ReductionDsl.bits 1536 = 11 := by decide
    dsimp only [Expr.cost, atomicE2EOps, _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
      Sum.elim, atomicPureOps, AtomicPureOp.cost, PNat.val_ofNat, Expr.v0]; rw [hb1536]; omega
  have hSwapB : PureBnd ℓ w Pt MP (initSwapE EMB (Γ := [])) P1 (27200 * (initSwapE EMB (Γ := [])).cost) := by
    unfold initSwapE
    let e1 : AE [ST ℓ Pt, B 2080] (B 2080) := .v1
    refine (PureBnd.pair
      (pb_bytesTakeK (P := P1) hWin 2080 2048 (L := 7281) (by decide)
        (PureBnd.zeroWork hWin e1 rfl)
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.1.1))
      (pb_bytesLit (P := P1) hWin 2048 [] (by decide))).mono ?_
    dsimp only [Expr.cost, atomicE2EOps, _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
      Sum.elim, atomicPureOps, AtomicPureOp.cost, PNat.val_ofNat, List.length_nil, Expr.v1]; omega
  have hFinB : PureBnd ℓ w Pt MP (finalE EMB (Γ := [])) P2F (27200 * (finalE EMB (Γ := [])).cost) := by
    unfold finalE
    let e2 : AE [P2 ℓ Pt, ST ℓ Pt, B 2080] (B 2080) := .v2
    let eAcc : AE [P2 ℓ Pt, ST ℓ Pt, B 2080] (B 2048) := .snd .v0
    have hdrop := pb_bytesDrop (P := P2F) hWin 2080 2048 (L := 7281) (by decide) (by decide)
      (PureBnd.zeroWork hWin e2 rfl)
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.1.1.1)
    have htake32 := pb_bytesTakeK (P := P2F) hWin 2080 32 (L := 7281) (by decide) hdrop
      (fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩
        have hx : x.length ≤ 7281 := h.1.1.1
        change (List.drop 2048 x).length ≤ 7281; rw [List.length_drop]; omega)
    have hcat := pb_bytesCat (P := P2F) hWin 2048 32 (La := 2048) (Lb := 32) (by decide) (by decide)
      (PureBnd.zeroWork hWin eAcc rfl) htake32
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.2.2)
      (fun _ _ => List.length_take_le 32 _)
    have htake2080 := pb_bytesTakeK (P := P2F) hWin (2048 + 32) 2080 (L := 2080) (by decide) hcat
      (fun ρ h => by
        rcases ρ with _ | ⟨⟨_, acc⟩, _ | ⟨_, _ | ⟨x, _⟩⟩⟩
        have ha : acc.length ≤ 2048 := h.2.2
        change (acc ++ List.take 32 (List.drop 2048 x)).length ≤ 2080
        rw [List.length_append]; have := List.length_take_le 32 (List.drop 2048 x); omega)
    refine htake2080.mono ?_
    have hb2048 : _root_.ReductionDsl.bits 2048 = 12 := by decide
    dsimp only [Expr.cost, atomicE2EOps, _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
      Sum.elim, atomicPureOps, AtomicPureOp.cost, PNat.add_coe, PNat.val_ofNat, Expr.v0, Expr.v2]
    rw [hb2048]; omega
  unfold fixK bFixK
  refine KCOK.bind (a := ST ℓ Pt) (Qa := fun _ y => y.1.length ≤ 512)
    (KCOK.iter_pure 256 hErrB.1 (fun _ _ y => y.1.length ≤ 512) (fits_of_lt64 hWin (by decide))
      (hErrB.toKEOK_post fun _ _ => by
        change (List.take 512 _).length ≤ 512; exact List.length_take_le 512 _)
      (fun _ _ => KCOK.ret (KEOK.conseq (scanStep_keok (Δ := [B 2080]))
        (fun _ h _ => h.2) (fun _ _ _ _ h => h) le_rfl)))
    (KCOK.ite (Qb := fun _ _ => True) (KEOK.struct (B := 0) _ rfl (fun _ _ => trivial))
      (KCOK.bind (a := P2 ℓ Pt) (Qa := fun _ y => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048)
        (KCOK.iter_pure 32 hSwapB.1 (fun _ _ y => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048)
          (fits_of_lt64 hWin (by decide))
          (hSwapB.toKEOK_post fun _ _ => by
            change (List.take 2048 _).length ≤ 2048 ∧ ([] : List (BitVec 8)).length ≤ 2048
            exact ⟨List.length_take_le 2048 _, Nat.zero_le 2048⟩)
          (fun _ _ => KCOK.conseq (chunkStep_kcok (Δ := [ST ℓ Pt, B 2080]))
            (fun _ h _ => h.2) (fun _ _ _ _ h => h) le_rfl))
        (KCOK.ret (hFinB.toKEOK_post fun ρ _ => by
          rw [aEnc_bytes_length]
          have h2080 : ((finalE EMB (Γ := [])).eval ρ).length ≤ 2080 := List.length_take_le 2080 _
          omega)))
      (KCOK.conseq (KCOK.ret (KEOK.struct (B := 0) _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨x, _⟩⟩
        have hx : x.length ≤ 7281 := h.1.1
        simp only [Expr.v1, Expr.eval, Env.get, aEnc_bytes_length]; omega))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (Nat.zero_le _)))

/-- **`Fix1275KCOK`** (under the plaintext-length bound `hPt`). -/
theorem fix1275KCOK_of_hPt (_ : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    Fix1275KCOK S ℓ Pt MP w hWin cap qc Q_dom (bFixK ℓ Pt MP) := by
  intro _ _ _ Γ P esE Be he
  rw [issue1275FixEsC_eq]
  refine KCOK.bind (Qa := fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 16)
    (KCOK.ret he) (KCOK.renComp ren1 fixK_kcok fun ρ' h hf => ?_)
  match ρ', h, hf with
  | .cons x _, ⟨_, hx⟩, hf =>
    have hlen : x.length ≤ 7281 := by
      simp only [envHd] at hx; rw [aEnc_bytes_length] at hx; omega
    exact ⟨.cons x .nil, hlen, ⟨hf.1, trivial⟩,
      fun _ v => (by cases v <;> (try rfl); rename_i v'; cases v'), fun _ hy => hy⟩

end Proofs

end S_Fix1275KCOK

section S_HonestExchSlot

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- **`HonestExchKCOK`**. `honestExchangeFailsC seedE randE` is `KCOK` at `Bs + Br + BHon`
whenever `seedE` / `randE` are `KEOK` at `Bs` / `Br` (any frame `Γ`, any precondition `P`). -/
@[expose] def HonestExchKCOK (BHon : ℕ) : Prop :=
  ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → Fits w (2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (seedE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ BV512)
    (randE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ BV256)
    (Bs Br : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P seedE (fun _ _ => True) Bs →
    KEOK S ℓ w cap MP hWin qc Q_dom P randE (fun _ _ => True) Br →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (honestExchangeFailsC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (I := e2eKeyIndTargetIface S ℓ Pt) seedE randE)
      (fun _ _ => True) (Bs + Br + BHon)

end Stmts

end S_HonestExchSlot

section S_HonestExchKCOK

section Len

variable (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
  (hWin : RAMWordWindow w)

private theorem tag_len_le (o : _root_.ReductionDsl.AtomicSpqrKemOp)
    (ho : Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.isNonHmacSessOp
      (.spqr o) = true) :
    (([false, true] ++ sessOpTagBits (.spqr o))).length ≤ 22 := by
  have ht := CompQuerySer.sessOpTagBits_len_le (.spqr o) ho
  rw [List.length_append]
  show 2 + _ ≤ 22
  omega

/-- Query wire-length bound for `.kem768FromSeed` (`≤ 534 ≤ 1024`, unconditional). -/
theorem kem768FromSeed_toQ_len_le
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .kem768FromSeed)).denote) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .kem768FromSeed) x)).length ≤ 1024 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .kem768FromSeed)
    (spqrAOp_tabled S ℓ Pt MP .kem768FromSeed) rfl x)
  refine (le_of_eq hb.symm).trans ?_
  refine (le_of_eq (congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.spqr .kem768FromSeed))
    (sessDomTy ℓ Pt (.spqr .kem768FromSeed)) rfl x))).trans ?_
  rw [List.length_append]
  have hpre := tag_len_le .kem768FromSeed rfl
  have hdom : (((sessDomTy ℓ Pt (.spqr .kem768FromSeed)).bitCodec
      (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDom_noTbl _)).encode x).length =
      512 := encode_bv_length (k := 512) x
  rw [hdom]
  exact (Nat.add_le_add_right hpre 512).trans (by norm_num)

/-- Query wire-length bound for `.kem768Encaps1` (`≤ 2 ^ 17` when the header fits `2 ^ 16`). -/
theorem kem768Encaps1_toQ_len_le
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .kem768Encaps1)).denote)
    (h1 : (aEnc ℓ Pt (.bytes 64) x.1).length ≤ 2 ^ 16) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .kem768Encaps1) x)).length ≤ 2 ^ 17 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .kem768Encaps1)
    (spqrAOp_tabled S ℓ Pt MP .kem768Encaps1) rfl x)
  refine (le_of_eq hb.symm).trans ?_
  refine (le_of_eq (congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.spqr .kem768Encaps1))
    (sessDomTy ℓ Pt (.spqr .kem768Encaps1)) rfl x))).trans ?_
  rw [List.length_append]
  have hpre := tag_len_le .kem768Encaps1 rfl
  have hdom : (((sessDomTy ℓ Pt (.spqr .kem768Encaps1)).bitCodec
      (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDom_noTbl _)).encode x).length =
      (aEnc ℓ Pt (.bytes 64) x.1).length + (BitCodec.encode x.2).length := by
    change (aEnc ℓ Pt (.bytes 64) x.1 ++ BitCodec.encode x.2).length = _
    simp only [List.length_append]
  rw [hdom, encode_bv_length x.2]
  omega

/-- Query wire-length bound for `.kem768ValidPk` (`≤ 2 ^ 18` when both blobs fit `2 ^ 16`). -/
theorem kem768ValidPk_toQ_len_le
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .kem768ValidPk)).denote)
    (h1 : (aEnc ℓ Pt (.bytes 64) x.1).length ≤ 2 ^ 16)
    (h2 : (aEnc ℓ Pt (.bytes 1152) x.2).length ≤ 2 ^ 16) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .kem768ValidPk) x)).length ≤ 2 ^ 18 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .kem768ValidPk)
    (spqrAOp_tabled S ℓ Pt MP .kem768ValidPk) rfl x)
  refine (le_of_eq hb.symm).trans ?_
  refine (le_of_eq (congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.spqr .kem768ValidPk))
    (sessDomTy ℓ Pt (.spqr .kem768ValidPk)) rfl x))).trans ?_
  rw [List.length_append]
  have hpre := tag_len_le .kem768ValidPk rfl
  have hdom : (((sessDomTy ℓ Pt (.spqr .kem768ValidPk)).bitCodec
      (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDom_noTbl _)).encode x).length =
      (aEnc ℓ Pt (.bytes 64) x.1).length + (aEnc ℓ Pt (.bytes 1152) x.2).length := by
    change (aEnc ℓ Pt (.bytes 64) x.1 ++ aEnc ℓ Pt (.bytes 1152) x.2).length = _
    simp only [List.length_append]
  rw [hdom]
  omega

end Len

/-! ## Assembly -/

/-- Env head after the first `bind`: `(FromSeed answer, rand)`. -/
abbrev hxX0T (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.prod (B (ℓ := ℓ) (Pt := Pt) 64) (.prod (B (ℓ := ℓ) (Pt := Pt) 1152)
    (B (ℓ := ℓ) (Pt := Pt) 2400))) (BV256 (ℓ := ℓ) (Pt := Pt))

/-- `kem768Encaps1` some-payload. -/
abbrev hxE1T (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (B (ℓ := ℓ) (Pt := Pt) 960) (.prod (B (ℓ := ℓ) (Pt := Pt) 2080)
    (BV256 (ℓ := ℓ) (Pt := Pt)))

/-- The post-`issue1275FixEsC` tail of `honestExchangeFailsC` (verbatim, env
`B 2080 :: hxE1T :: hxX0T :: Γ`). -/
@[expose] def hxTailE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (Γ : List (Ty (atomicSig ℓ Pt))) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (B (ℓ := ℓ) (Pt := Pt) 2080 :: hxE1T ℓ Pt :: hxX0T ℓ Pt :: Γ) .bool :=
  Expr.caseOpt ((e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).spqrE .kem768Encaps2
      (.pair .v0 (Expr.fst (.snd (.fst .v2)))))
    (.bool true)
    (Expr.caseOpt
      ((e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).spqrE .kem768Decaps
        (.pair (.snd (.snd (.fst .v3))) (.pair (.fst .v2) .v0)))
      (.bool true)
      (.not ((e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).pureE .bv256Eq
        (.pair .v0 (.snd (.snd .v3))))))

section Asm

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- Tail slot: the post-fix tail `hxTailE` is `KEOK` at `BTail` given `2 ^ 16` bounds on the fixed
`es`, `ct1`, `pk`, `dk`. -/
@[expose] def HxTailKEOK (BTail : ℕ) : Prop :=
  ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → Fits w (2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt)))
    (P : Env (B (ℓ := ℓ) (Pt := Pt) 2080 :: hxE1T ℓ Pt :: hxX0T ℓ Pt :: Γ) → Prop),
    (∀ ρ, P ρ →
      (aEnc ℓ Pt (.bytes 2080) (envHd ρ)).length ≤ 2 ^ 16 ∧
      (aEnc ℓ Pt (.bytes 960) (envHd (envTl ρ)).1).length ≤ 2 ^ 16 ∧
      (aEnc ℓ Pt (.bytes 1152) (envHd (envTl (envTl ρ))).1.2.1).length ≤ 2 ^ 16 ∧
      (aEnc ℓ Pt (.bytes 2400) (envHd (envTl (envTl ρ))).1.2.2).length ≤ 2 ^ 16) →
    KEOK S ℓ w cap MP hWin qc Q_dom P (hxTailE ℓ MP Γ) (fun _ _ => True) BTail

/-- **`honestExch_kcok_of_tail`**: assembly of `HonestExchKCOK` from `Fix1275KCOK`, the
`FromSeed` / `Encaps1` / `ValidPk` query premises, and the tail slot `HxTailKEOK`. -/
theorem honestExch_kcok_of_tail [Inhabited Pt] [Zero Pt] {BFix BqFS BqE1 BqV BTail : ℕ}
    (hFix : Fix1275KCOK S ℓ Pt MP w hWin cap qc Q_dom BFix)
    (hFS : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768FromSeed 1024 BqFS)
    (hE1 : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768Encaps1 (2 ^ 17) BqE1)
    (hV : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768ValidPk (2 ^ 18) BqV)
    (hTail : HxTailKEOK S ℓ Pt MP w hWin cap qc Q_dom BTail) :
    HonestExchKCOK S ℓ Pt MP w hWin cap qc Q_dom (BqFS + BqE1 + BqV + BFix + BTail) := by
  intro hℓ hcap hW Γ P seedE randE Bs Br hs hr
  have hcap30 : cap ≤ 2 ^ 30 := le_trans hcap (by norm_num)
  refine KCOK.conseq (KCOK.bind (Bk := (0 + BqE1) + ((0 + BqV) + (0 + BFix + BTail))) (KCOK.ret (KEOK.pair
    (KEOK.spqrTabled hWin hℓ hcap30 .kem768FromSeed hFS seedE hs
      (fun _ x _ _ => kem768FromSeed_toQ_len_le S ℓ w Pt MP hWin x)
      (Q := fun _ y => (aEnc ℓ Pt (.bytes 64) y.1).length ≤ 2 ^ 16 ∧
        (aEnc ℓ Pt (.bytes 1152) y.2.1).length ≤ 2 ^ 16 ∧
        (aEnc ℓ Pt (.bytes 2400) y.2.2).length ≤ 2 ^ 16)
      (fun _ _ _ _ _ hsy => ⟨hsy.1.2, hsy.2.1.2, hsy.2.2.2⟩)) hr)) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) ?hB
  case hB => omega
  -- `Encaps1`
  refine KCOK.caseOpt (Bbody := (0 + BqV) + (0 + BFix + BTail))
    (KEOK.spqrTabled hWin hℓ hcap30 .kem768Encaps1 hE1 _ (Ba := 0)
      (Qa := fun _ x => (aEnc ℓ Pt (.bytes 64) x.1).length ≤ 2 ^ 16) ?_
      (fun _ x _ hx => kem768Encaps1_toQ_len_le S ℓ w Pt MP hWin x hx)
      (Q := fun _ o => ∀ v, o = some v → (aEnc ℓ Pt (.bytes 960) v.1).length ≤ 2 ^ 16 ∧
        (aEnc ℓ Pt (.bytes 2080) v.2.1).length ≤ 2 ^ 16)
      (fun _ _ y _ _ hsy v hv => by subst hv; exact ⟨hsy.1.2, hsy.2.1.2⟩)) ?_ ?_
  · exact KEOK.struct _ rfl (fun ρ h => by cases ρ; exact h.2.1.1)
  · exact KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial))
  -- `ValidPk`
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.not (Q := fun _ _ => True)
      (KEOK.spqrTabled hWin hℓ hcap30 .kem768ValidPk hV _ (Ba := 0)
        (Qa := fun _ x => (aEnc ℓ Pt (.bytes 64) x.1).length ≤ 2 ^ 16 ∧
          (aEnc ℓ Pt (.bytes 1152) x.2).length ≤ 2 ^ 16) ?_
        (fun _ x _ hx => kem768ValidPk_toQ_len_le S ℓ w Pt MP hWin x hx.1 hx.2)
        (Q := fun _ _ => True) (fun _ _ _ _ _ _ => trivial))
      (fun _ _ _ _ => trivial)) ?_ ?_
  · exact KEOK.struct _ rfl (fun ρ h => by
      cases ρ with | cons _ ρ => cases ρ; exact ⟨h.1.2.1.1, h.1.2.1.2.1⟩)
  · exact KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial))
  -- fix + tail
  refine KCOK.bind (hFix hℓ hcap hW _ _ _ 0 ?_) ?_
  · exact KEOK.struct _ rfl (fun ρ h => by
      cases ρ with | cons _ ρ => cases ρ; exact (h.1.2 _ rfl).2)
  refine KCOK.ret (hTail hℓ hcap hW Γ _ (fun ρ h => ?_))
  cases ρ with
  | cons _ ρ => cases ρ with
    | cons _ ρ => cases ρ with
      | cons _ ρ =>
        exact ⟨h.2, (h.1.1.2 _ rfl).1, h.1.1.1.2.1.2.1, h.1.1.1.2.1.2.2⟩

end Asm

end S_HonestExchKCOK

section S_HonestExchTailKEOK

/-- Work allowance for the pure `bv256Eq` step (and its argument plumbing). -/
@[expose] def hxEqW : ℕ := 2 ^ 20

/-- Query wire-length bound for `.kem768Encaps2` (`≤ 22 + 2 ^ 16 + 2 ^ 16 ≤ 2 ^ 18`). -/
theorem kem768Encaps2_toQ_len_le' (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .kem768Encaps2)).denote)
    (h1 : (aEnc ℓ Pt (.bytes 2080) x.1).length ≤ 2 ^ 16)
    (h2 : (aEnc ℓ Pt (.bytes 1152) x.2).length ≤ 2 ^ 16) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .kem768Encaps2) x)).length ≤ 2 ^ 18 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .kem768Encaps2)
    (spqrAOp_tabled S ℓ Pt MP .kem768Encaps2) rfl x)
  change (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
    (spqrKTag S ℓ Pt MP w hWin .kem768Encaps2) x)).length ≤ 2 ^ 18
  refine (le_of_eq hb.symm).trans ?_
  refine (le_of_eq (congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.spqr .kem768Encaps2))
    (sessDomTy ℓ Pt (.spqr .kem768Encaps2)) rfl x))).trans ?_
  rw [List.length_append]
  have hpre : (([false, true] ++ sessOpTagBits (.spqr .kem768Encaps2))).length ≤ 22 := by
    have ht := CompQuerySer.sessOpTagBits_len_le (.spqr .kem768Encaps2) rfl
    rw [List.length_append]
    show 2 + _ ≤ 22
    omega
  have hdom : (((sessDomTy ℓ Pt (.spqr .kem768Encaps2)).bitCodec
      (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDom_noTbl _)).encode x).length =
      (aEnc ℓ Pt (.bytes 2080) x.1).length + (aEnc ℓ Pt (.bytes 1152) x.2).length := by
    change (aEnc ℓ Pt (.bytes 2080) x.1 ++ aEnc ℓ Pt (.bytes 1152) x.2).length = _
    simp only [List.length_append]
  rw [hdom]
  omega

/-- Query wire-length bound for `.kem768Decaps` (`≤ 22 + 3 * 2 ^ 16 ≤ 2 ^ 18`). -/
theorem kem768Decaps_toQ_len_le' (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .kem768Decaps)).denote)
    (h1 : (aEnc ℓ Pt (.bytes 2400) x.1).length ≤ 2 ^ 16)
    (h2 : (aEnc ℓ Pt (.bytes 960) x.2.1).length ≤ 2 ^ 16)
    (h3 : (aEnc ℓ Pt (.bytes 128) x.2.2).length ≤ 2 ^ 16) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .kem768Decaps) x)).length ≤ 2 ^ 18 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .kem768Decaps)
    (spqrAOp_tabled S ℓ Pt MP .kem768Decaps) rfl x)
  change (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
    (spqrKTag S ℓ Pt MP w hWin .kem768Decaps) x)).length ≤ 2 ^ 18
  refine (le_of_eq hb.symm).trans ?_
  refine (le_of_eq (congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.spqr .kem768Decaps))
    (sessDomTy ℓ Pt (.spqr .kem768Decaps)) rfl x))).trans ?_
  rw [List.length_append]
  have hpre : (([false, true] ++ sessOpTagBits (.spqr .kem768Decaps))).length ≤ 22 := by
    have ht := CompQuerySer.sessOpTagBits_len_le (.spqr .kem768Decaps) rfl
    rw [List.length_append]
    show 2 + _ ≤ 22
    omega
  have hdom : (((sessDomTy ℓ Pt (.spqr .kem768Decaps)).bitCodec
      (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDom_noTbl _)).encode x).length =
      (aEnc ℓ Pt (.bytes 2400) x.1).length + ((aEnc ℓ Pt (.bytes 960) x.2.1).length +
        (aEnc ℓ Pt (.bytes 128) x.2.2).length) := by
    change (aEnc ℓ Pt (.bytes 2400) x.1 ++
      (aEnc ℓ Pt (.bytes 960) x.2.1 ++ aEnc ℓ Pt (.bytes 128) x.2.2)).length = _
    simp only [List.length_append]
  rw [hdom]
  omega

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

theorem tail_keok [Inhabited Pt] [Zero Pt] {BqE2 BqD : ℕ}
    (hE2 : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768Encaps2 (2 ^ 18) BqE2)
    (hD : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768Decaps (2 ^ 18) BqD) :
    HxTailKEOK S ℓ Pt MP w hWin cap qc Q_dom (BqE2 + BqD + hxEqW) := by
  intro hℓ hcap _hF Γ P hlen
  have hcap30 : cap ≤ 2 ^ 30 := hcap.trans (by norm_num)
  refine KEOK.mono (B := (0 + BqE2) + ((0 + BqD) + hxEqW)) ?_ (by omega)
  unfold hxTailE
  refine KEOK.caseOpt
    (Qe := fun _ y => ∀ c, y = some c → (aEnc ℓ Pt (.bytes 128) c).length ≤ 2 ^ 16)
    (KEOK.spqrTabled hWin hℓ hcap30 .kem768Encaps2 hE2 _
      (Qa := fun ρ x => (aEnc ℓ Pt (.bytes 2080) x.1).length ≤ 2 ^ 16 ∧
        (aEnc ℓ Pt (.bytes 1152) x.2).length ≤ 2 ^ 16)
      (KEOK.struct _ rfl (fun ρ hP => by
        obtain ⟨h1, -, h3, -⟩ := hlen ρ hP
        cases ρ with | cons es ρ1 => cases ρ1 with | cons e1 ρ2 => cases ρ2 with
          | cons x0 ρ3 => exact ⟨h1, h3⟩))
      (fun ρ x _ hx => kem768Encaps2_toQ_len_le' S ℓ w Pt MP hWin x hx.1 hx.2)
      (fun ρ x y _ _ hy c hc => by subst hc; exact hy.2))
    (KEOK.struct _ rfl (fun _ _ => trivial)) ?_
  refine KEOK.caseOpt (Qe := fun _ _ => True)
    (KEOK.spqrTabled hWin hℓ hcap30 .kem768Decaps hD _
      (Qa := fun ρ x => (aEnc ℓ Pt (.bytes 2400) x.1).length ≤ 2 ^ 16 ∧
        (aEnc ℓ Pt (.bytes 960) x.2.1).length ≤ 2 ^ 16 ∧
        (aEnc ℓ Pt (.bytes 128) x.2.2).length ≤ 2 ^ 16)
      (KEOK.struct _ rfl (fun ρ hP => by
        obtain ⟨hP1, hP2⟩ := hP
        obtain ⟨-, h2, -, h4⟩ := hlen _ hP1
        have h5 := hP2 _ rfl
        cases ρ with | cons c2 ρ0 => cases ρ0 with | cons es ρ1 => cases ρ1 with
          | cons e1 ρ2 => cases ρ2 with | cons x0 ρ3 => exact ⟨h4, h2, h5⟩))
      (fun ρ x _ hx => kem768Decaps_toQ_len_le' S ℓ w Pt MP hWin x hx.1 hx.2.1 hx.2.2)
      (fun _ _ _ _ _ _ => trivial))
    (KEOK.struct _ rfl (fun _ _ => trivial)) ?_
  refine KEOK.not (Qa := fun _ _ => True) ?_ (fun _ _ _ _ => trivial)
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]; exact ⟨trivial, trivial⟩) (fun ρ _ _ => ?_)
    (fun _ _ _ => trivial) (fun ρ _ _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    simp only [exprFitsW, Expr.eval]
    exact ⟨⟨trivial, trivial⟩, trivial, fits_opFitsK_of_le40 hWin (by show 4 ≤ 2 ^ 40; norm_num)⟩
  · dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
      exprWork, Expr.v0, Expr.v3]
    unfold hxEqW
    simp [rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
      AtomicPureOp.cost, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]

end Stmts

end S_HonestExchTailKEOK

section S_HonestExchFinal

section Final

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- **`honestExch_kcok`**: `HonestExchKCOK` from `Fix1275KCOK` and the `Kem768QryOK` bundle. -/
theorem honestExch_kcok [Inhabited Pt] [Zero Pt] {BFix BqFS BqE1 BqV BqE2 BqD : ℕ}
    (hFix : Fix1275KCOK S ℓ Pt MP w hWin cap qc Q_dom BFix)
    (hQ : Kem768QryOK S ℓ w Pt MP hWin qc Q_dom BqFS BqE1 BqV BqE2 BqD) :
    HonestExchKCOK S ℓ Pt MP w hWin cap qc Q_dom
      (BqFS + BqE1 + BqV + BFix + (BqE2 + BqD + hxEqW)) :=
  honestExch_kcok_of_tail S ℓ Pt MP w hWin cap qc Q_dom hFix hQ.1 hQ.2.1 hQ.2.2.1
    (tail_keok S ℓ Pt MP w hWin cap qc Q_dom hQ.2.2.2.1 hQ.2.2.2.2)

/-- `honestExch_kcok` at `compKindQueryCode17` (`Q_dom := True`), with the sharp `kem768*` query
budgets of `kem768QryOK_xq17`. -/
theorem honestExch_kcok_xq17 [Inhabited Pt] [Zero Pt] {BFix : ℕ}
    (hFix : Fix1275KCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) BFix) :
    HonestExchKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (bqKem768FromSeed17 + bqKem768Encaps1_17 + bqKem768ValidPk17 + BFix +
        (bqKem768Encaps2_17 + bqKem768Decaps17 + hxEqW)) :=
  honestExch_kcok S ℓ Pt MP w hWin cap _ _ hFix (kem768QryOK_xq17 S ℓ w Pt MP hWin)

end Final

end S_HonestExchFinal

section S_NextCandLeaves

/-! ## Budgets -/

/-- Work of one `encRandBvE` (three fixed-width pure ops). -/
@[expose] def encRandC : ℕ := 1600 * 2 ^ 10

/-- Work of the `nextKemCandC` guard (`ekSideIsAE` + `isHeaderReceivedV1E` on the `B 32` state). -/
@[expose] def nextCandCondC (ℓ : ℕ) : ℕ := 1600 * (2 * ℓ + 2 ^ 18)

/-- `NextCandKCOK` budget from the `honestExchangeFailsC` budget `BHon`. -/
@[expose] def nextCandB (BHon ℓ q : ℕ) : ℕ := nextCandCondC ℓ + (encRandC + BHon + encRandC) + 0 * q

private theorem ite_prop_of {c : Prop} [Decidable c] {p q : Prop} (hp : p) (hq : q) :
    if c then p else q := by
  split
  · exact hp
  · exact hq

private theorem get_cons_zero' {S0 : _root_.ReductionDsl.Sig} {Γ : List (Ty S0)} {t : Ty S0}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

omit [BitCodec Pt] in
private theorem encRandBvE_pure {Γ : List (Ty (atomicSig ℓ Pt))} (v : Var Γ (trInT ℓ Pt)) :
    ExprOps IsPureE2EOp (encRandBvE EMB (.snd (.snd (.var v))) : AE Γ BV256) := by
  simp [encRandBvE, ExprOps, IsPureE2EOp]

private theorem encRandBvE_fits_work (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (v : Var Γ (trInT ℓ Pt)) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt)
      (encRandBvE EMB (.snd (.snd (.var v))) : AE Γ BV256) ρ ∧
    exprWork (rkPureOpW ℓ Pt w)
      (pureifyExpr (encRandBvE EMB (.snd (.snd (.var v))) : AE Γ BV256) (encRandBvE_pure v)) ρ ≤
      encRandC := by
  have hBy : ∀ (m : ℕ+) (x : List (BitVec 8)), 9 * x.length + 1 < 2 ^ 64 →
      Fits w (aEnc ℓ Pt (.bytes m) x).length := fun m x h => by
    rw [Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length]
    exact fits_of_lt64 hWin h
  have hBv : ∀ {n : ℕ} (x : BitVec n), n < 2 ^ 64 → Fits w (BitCodec.encode x).length :=
    fun x h => by
      rw [Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length]
      exact fits_of_lt64 hWin h
  have hy := CryptoVerification.LibsignalSpqrV1.coinBytes_length (ρ.get v).2.2
  have ht : ((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).take 32).length = 32 := by
    simp [hy]
  refine ⟨?_, ?_⟩
  · simp only [encRandBvE, exprFitsW, Expr.eval]
    refine ⟨⟨⟨trivial, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · exact hBy 64 _ (by show 9 * (CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).length + 1 < 2 ^ 64; rw [hy]; norm_num)
    · refine fits_opFitsK_of_le40 hWin ?_
      show 2 + (((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).length + 31) / 32 + 1) ≤ 2 ^ 40
      rw [hy]; norm_num
    · exact hBy 32 _ (by show 9 * ((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).take 32).length + 1 < 2 ^ 64; rw [ht]; norm_num)
    · refine fits_opFitsK_of_le40 hWin ?_
      show ((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).length + 31) / 32 + 1 + ((((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).take 32).length + 31) / 32 + 1)
        ≤ 2 ^ 40
      rw [hy, ht]; norm_num
    · exact hBv _ (by norm_num)
    · refine fits_opFitsK_of_le40 hWin ?_
      show ((((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).take 32).length + 31) / 32 + 1) + 1 ≤ 2 ^ 40
      rw [ht]; norm_num
  · simp only [encRandBvE]
    dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
      exprWork]
    simp only [Expr.eval]
    have he1 : _root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .bv512ToBytes64 (ρ.get v).2.2 = CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2 := rfl
    have he2 : _root_.ReductionDsl.AtomicPureOp.eval ℓ Pt (.bytesTakeK 64 32) (CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2) =
        (CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).take 32 := rfl
    have hr1 : rkPureOpW ℓ Pt w .bv512ToBytes64 (ρ.get v).2.2 =
        1600 * 64 + 1600 * (2 + (((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).length + 31) / 32 + 1)) := rfl
    have hr2 : rkPureOpW ℓ Pt w (.bytesTakeK 64 32) (CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2) =
        1600 * (64 + 32) + 1600 * (((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).length + 31) / 32 + 1 +
          ((((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).take 32).length + 31) / 32 + 1)) := rfl
    have hr3 : rkPureOpW ℓ Pt w .bytesToBv256 ((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).take 32) =
        1600 * 32 + 1600 * ((((CryptoVerification.LibsignalSpqrV1.coinBytes (ρ.get v).2.2).take 32).length + 31) / 32 + 1 + 1) := rfl
    rw [he1, hr1, he2, hr2, hr3, hy, ht]
    unfold encRandC; norm_num

/-- Pure leaf: `encRandBvE (.snd (.snd v))` for a variable `v` of the frame head type. -/
theorem encRand_keok {Γ : List (Ty (atomicSig ℓ Pt))} (v : Var Γ (trInT ℓ Pt)) (P : Env Γ → Prop) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (encRandBvE EMB (.snd (.snd (.var v))) : AE Γ BV256)
      (fun _ _ => True) encRandC :=
  KEOK.pure _ (encRandBvE_pure v)
    (fun ρ _ _ => by
      rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
      exact (encRandBvE_fits_work hWin v ρ).1)
    (fun _ _ _ => trivial)
    (fun ρ _ _ => (encRandBvE_fits_work hWin v ρ).2)

/-- Pure leaf: `ite b (some (pair u (encRandBvE (.snd (.snd v))))) none`. -/
theorem iteCand_keok {Γ : List (Ty (atomicSig ℓ Pt))} (b : Var Γ .bool) (u : Var Γ BV512)
    (v : Var Γ (trInT ℓ Pt)) (P : Env Γ → Prop) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (.ite (.var b) (.some (.pair (.var u) (encRandBvE EMB (.snd (.snd (.var v)))))) .none :
        AE Γ (.opt (.prod BV512 BV256)))
      (fun _ _ => True) encRandC := by
  have hpure : ExprOps IsPureE2EOp
      (.ite (.var b) (.some (.pair (.var u) (encRandBvE EMB (.snd (.snd (.var v)))))) .none :
        AE Γ (.opt (.prod BV512 BV256))) :=
    ⟨trivial, ⟨trivial, encRandBvE_pure v⟩, trivial⟩
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun _ _ _ => trivial) (fun ρ _ _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    simp only [exprFitsW, Expr.eval]
    exact ⟨trivial, ite_prop_of ⟨trivial, (encRandBvE_fits_work hWin v ρ).1⟩ trivial⟩
  · have hwork := (encRandBvE_fits_work (MP := MP) hWin v ρ).2
    change 0 + max (0 + exprWork (rkPureOpW ℓ Pt w)
      (pureifyExpr (encRandBvE EMB (.snd (.snd (.var v))) : AE Γ BV256) (encRandBvE_pure v)) ρ) 0 ≤
      encRandC
    omega

/-- Pure leaf: the `nextKemCandC` guard on the frame head. -/
theorem cond_keok (k : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (atomicSig ℓ Pt))}
    (P : Env (trInT ℓ Pt :: Γ) → Prop)
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (Expr.and (boolEqE (ekSideIsAE EMB (trE_e (.fst .v0))) (.fst (.snd .v0)))
        (isHeaderReceivedV1E EMB (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))) :
        AE (trInT ℓ Pt :: Γ) .bool)
      (fun _ _ => True) (nextCandCondC ℓ) := by
  have hpure : ExprOps IsPureE2EOp
      (Expr.and (boolEqE (ekSideIsAE EMB (trE_e (.fst .v0))) (.fst (.snd .v0)))
        (isHeaderReceivedV1E EMB (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))) :
        AE (trInT ℓ Pt :: Γ) .bool) := by
    simp [boolEqE, ekSideIsAE, isHeaderReceivedV1E, pGet, trE_st, trE_e, ExprOps, IsPureE2EOp,
      Expr.v0]
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hF : ∀ n, n < 2 ^ 64 → Fits w n := fun n hn =>
    Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hw64)
  have hFio : ∀ X, X ≤ 2 ^ 40 →
      Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * (X + 1)) := by
    intro X hX
    refine hF _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw192)
      (Nat.succ_le_succ hX)) ?_)
    simp only [Computational.Proofs.WordRAM.Compile.Interface.opFitsK]; norm_num
  have hBy : ∀ (m : ℕ+) (x : List (BitVec 8)), 9 * x.length + 1 < 2 ^ 64 →
      Fits w (aEnc ℓ Pt (.bytes m) x).length := fun m x h => by
    rw [Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length]; exact hF _ h
  have hBv : ∀ {n : ℕ} (x : BitVec n), n < 2 ^ 64 → Fits w (BitCodec.encode x).length :=
    fun x h => by
      rw [Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length]; exact hF _ h
  refine KEOK.pure _ hpure (fun ρ hp _ => ?_) (fun _ _ _ => trivial) (fun ρ hp _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    rcases ρ with _ | ⟨⟨tr, b, rq⟩, ρ0⟩
    have htr := hP _ hp
    simp only [trShpK, kindUniformShp, Sat, envHd] at htr
    have hs1 : (aEnc ℓ Pt (.bytes 32) tr.2.2.1.1).length ≤ 18 * ℓ + 2 ^ 21 := htr.2.2.1.1.2
    have hs2 : (aEnc ℓ Pt (.bytes 32) tr.2.2.1.2).length ≤ 18 * ℓ + 2 ^ 21 := htr.2.2.1.2.2
    rw [Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length] at hs1 hs2
    have hxb : _root_.ReductionDsl.bits tr.1.toNat ≤ 64 := by
      unfold _root_.ReductionDsl.bits
      rcases Nat.eq_zero_or_pos tr.1.toNat with h0 | h0
      · rw [h0]; simp
      · have := Nat.log_lt_of_lt_pow (b := 2) (Nat.pos_iff_ne_zero.1 h0) tr.1.isLt
        omega
    cases b
    all_goals
      simp only [boolEqE, ekSideIsAE, isHeaderReceivedV1E, pGet, trE_st, trE_e, exprFitsW, Expr.eval,
        Expr.v0, get_cons_zero', Bool.false_eq_true, ↓reduceIte]
    · have hst : tr.2.2.1.1.length ≤ 2 * ℓ + 233016 := by omega
      have htk : (tr.2.2.1.1.take 1).length ≤ 1 := List.length_take_le _ _
      refine ⟨⟨⟨⟨hF 2 (by norm_num), trivial, ?_, ?_⟩, hF 1 (by norm_num)⟩, ite_prop_of trivial trivial⟩,
        ⟨⟨⟨trivial, trivial⟩, ?_, ?_⟩, trivial, ?_, ?_⟩, trivial, ?_⟩
      · exact hF _ tr.1.isLt
      · refine hFio _ ?_
        show 1 + (_root_.ReductionDsl.bits tr.1.toNat / 256 + 1) ≤ 2 ^ 40
        omega
      · exact hBy 1 _ (by show 9 * (tr.2.2.1.1.take 1).length + 1 < 2 ^ 64; omega)
      · refine hFio _ ?_
        show (tr.2.2.1.1.length + 31) / 32 + 1 + (((tr.2.2.1.1.take 1).length + 31) / 32 + 1) ≤ 2 ^ 40
        omega
      · exact hBy 1 _ (by show 9 * ([0x3a#8] : List (BitVec 8)).length + 1 < 2 ^ 64; norm_num)
      · refine hFio _ ?_
        show 1 + ((([0x3a#8] : List (BitVec 8)).length + 31) / 32 + 1) ≤ 2 ^ 40
        norm_num
      · refine hFio _ ?_
        show 1 + (((tr.2.2.1.1.take 1).length + 31) / 32 + 1) +
          ((([0x3a#8] : List (BitVec 8)).length + 31) / 32 + 1) + 1 ≤ 2 ^ 40
        rw [show ([0x3a#8] : List (BitVec 8)).length = 1 from rfl]
        omega
    · have hst : tr.2.2.1.2.length ≤ 2 * ℓ + 233016 := by omega
      have htk : (tr.2.2.1.2.take 1).length ≤ 1 := List.length_take_le _ _
      refine ⟨⟨⟨⟨hF 2 (by norm_num), trivial, ?_, ?_⟩, hF 1 (by norm_num)⟩, ite_prop_of trivial trivial⟩,
        ⟨⟨⟨trivial, trivial⟩, ?_, ?_⟩, trivial, ?_, ?_⟩, trivial, ?_⟩
      · exact hF _ tr.1.isLt
      · refine hFio _ ?_
        show 1 + (_root_.ReductionDsl.bits tr.1.toNat / 256 + 1) ≤ 2 ^ 40
        omega
      · exact hBy 1 _ (by show 9 * (tr.2.2.1.2.take 1).length + 1 < 2 ^ 64; omega)
      · refine hFio _ ?_
        show (tr.2.2.1.2.length + 31) / 32 + 1 + (((tr.2.2.1.2.take 1).length + 31) / 32 + 1) ≤ 2 ^ 40
        omega
      · exact hBy 1 _ (by show 9 * ([0x3a#8] : List (BitVec 8)).length + 1 < 2 ^ 64; norm_num)
      · refine hFio _ ?_
        show 1 + ((([0x3a#8] : List (BitVec 8)).length + 31) / 32 + 1) ≤ 2 ^ 40
        norm_num
      · refine hFio _ ?_
        show 1 + (((tr.2.2.1.2.take 1).length + 31) / 32 + 1) +
          ((([0x3a#8] : List (BitVec 8)).length + 31) / 32 + 1) + 1 ≤ 2 ^ 40
        rw [show ([0x3a#8] : List (BitVec 8)).length = 1 from rfl]
        omega
  · simp only [boolEqE, ekSideIsAE, isHeaderReceivedV1E, pGet, trE_st, trE_e, Expr.v0]
    dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
      exprWork]
    rcases ρ with _ | ⟨⟨tr, b, rq⟩, ρ0⟩
    have htr := hP _ hp
    simp only [trShpK, kindUniformShp, Sat, envHd] at htr
    have hs1 : (aEnc ℓ Pt (.bytes 32) tr.2.2.1.1).length ≤ 18 * ℓ + 2 ^ 21 := htr.2.2.1.1.2
    have hs2 : (aEnc ℓ Pt (.bytes 32) tr.2.2.1.2).length ≤ 18 * ℓ + 2 ^ 21 := htr.2.2.1.2.2
    rw [Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length] at hs1 hs2
    have hxb : _root_.ReductionDsl.bits tr.1.toNat ≤ 64 := by
      unfold _root_.ReductionDsl.bits
      rcases Nat.eq_zero_or_pos tr.1.toNat with h0 | h0
      · rw [h0]; simp
      · have := Nat.log_lt_of_lt_pow (b := 2) (Nat.pos_iff_ne_zero.1 h0) tr.1.isLt
        omega
    cases b
    all_goals
      simp only [Expr.eval, get_cons_zero', Bool.false_eq_true, ↓reduceIte]
    · have hst : tr.2.2.1.1.length ≤ 2 * ℓ + 233016 := by omega
      have hr1 : rkPureOpW ℓ Pt w .u64ToNat tr.1 =
          1600 * 64 + 1600 * (1 + (_root_.ReductionDsl.bits tr.1.toNat / 256 + 1)) := rfl
      have hr2 : rkPureOpW ℓ Pt w (.bytesTakeK 32 1) tr.2.2.1.1 =
          1600 * (32 + 1) + 1600 * ((tr.2.2.1.1.length + 31) / 32 + 1 + (((tr.2.2.1.1.take 1).length + 31) / 32 + 1)) :=
        rfl
      have hr3 : ∀ v : List (BitVec 8), rkPureOpW ℓ Pt w (.bytesLit 1 v) () =
          1600 * (1 + v.length) + 1600 * (1 + ((v.length + 31) / 32 + 1)) := fun _ => rfl
      have hr4 : ∀ v : List (BitVec 8), v.length = 1 → rkPureOpW ℓ Pt w (.bytesEq 1 1)
          (_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt (.bytesTakeK 32 1) tr.2.2.1.1, v) ≤ 35 + 13 * 10 := by
        intro v _
        show Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra w
          (BitCodec.encode (tr.2.2.1.1.take 1)).length (BitCodec.encode v).length ≤ _
        have hl := Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length ℓ Pt 1 (tr.2.2.1.1.take 1)
        change (BitCodec.encode (tr.2.2.1.1.take 1)).length = _ at hl
        have htk : (tr.2.2.1.1.take 1).length ≤ 1 := List.length_take_le _ _
        unfold Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra
        split
        · have : (BitCodec.encode (tr.2.2.1.1.take 1)).length / w ≤ 10 :=
            (Nat.div_le_self _ _).trans (by omega)
          omega
        · omega
      have htk : (tr.2.2.1.1.take 1).length ≤ 1 := List.length_take_le _ _
      have h4 := hr4 (_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt (.bytesLit 1 [0x3a#8]) ()) rfl
      rw [hr1, hr2, hr3]
      simp only [List.length_cons, List.length_nil]
      unfold nextCandCondC
      omega
    · have hst : tr.2.2.1.2.length ≤ 2 * ℓ + 233016 := by omega
      have hr1 : rkPureOpW ℓ Pt w .u64ToNat tr.1 =
          1600 * 64 + 1600 * (1 + (_root_.ReductionDsl.bits tr.1.toNat / 256 + 1)) := rfl
      have hr2 : rkPureOpW ℓ Pt w (.bytesTakeK 32 1) tr.2.2.1.2 =
          1600 * (32 + 1) + 1600 * ((tr.2.2.1.2.length + 31) / 32 + 1 + (((tr.2.2.1.2.take 1).length + 31) / 32 + 1)) :=
        rfl
      have hr3 : ∀ v : List (BitVec 8), rkPureOpW ℓ Pt w (.bytesLit 1 v) () =
          1600 * (1 + v.length) + 1600 * (1 + ((v.length + 31) / 32 + 1)) := fun _ => rfl
      have hr4 : ∀ v : List (BitVec 8), v.length = 1 → rkPureOpW ℓ Pt w (.bytesEq 1 1)
          (_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt (.bytesTakeK 32 1) tr.2.2.1.2, v) ≤ 35 + 13 * 10 := by
        intro v _
        show Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra w
          (BitCodec.encode (tr.2.2.1.2.take 1)).length (BitCodec.encode v).length ≤ _
        have hl := Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length ℓ Pt 1 (tr.2.2.1.2.take 1)
        change (BitCodec.encode (tr.2.2.1.2.take 1)).length = _ at hl
        have htk : (tr.2.2.1.2.take 1).length ≤ 1 := List.length_take_le _ _
        unfold Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra
        split
        · have : (BitCodec.encode (tr.2.2.1.2.take 1)).length / w ≤ 10 :=
            (Nat.div_le_self _ _).trans (by omega)
          omega
        · omega
      have htk : (tr.2.2.1.2.take 1).length ≤ 1 := List.length_take_le _ _
      have h4 := hr4 (_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt (.bytesLit 1 [0x3a#8]) ()) rfl
      rw [hr1, hr2, hr3]
      simp only [List.length_cons, List.length_nil]
      unfold nextCandCondC
      omega

end Leaves

end S_NextCandLeaves

section S_NextCandKCOK

section Skeleton

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- **`NextCandKCOK` from `HonestExchKCOK`.** -/
theorem nextCandKCOK_of [Inhabited Pt] [Zero Pt] (BHon : ℕ)
    (hHX : HonestExchKCOK S ℓ Pt MP w hWin cap qc Q_dom BHon) :
    NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom (nextCandB BHon) := by
  intro k q hℓ hcap _hk hFq Γ P hP
  have hF33 : Fits w (2 ^ 33) := by unfold Fits at hFq ⊢; omega
  unfold nextKemCandC
  dsimp only
  refine KCOK.conseq (Q := fun _ _ => True)
    (B := 0 + (0 + (nextCandCondC ℓ + (0 + (0 + ((0 + encRandC + BHon) + (0 + encRandC)))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by unfold nextCandB; omega)
  refine KCOK.bind (Bc := 0)
    (Qa := fun _ (y : (trInT ℓ Pt).denote) => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) y.1)
    (KCOK.ret (KEOK.struct _ rfl fun ρ hp => by
      match ρ, hp with
      | .cons _ _, hp =>
        have h := hP _ hp
        simp only [Expr.eval, Expr.v0] at h ⊢
        exact h)) ?_
  refine KCOK.caseOpt (Qe := fun _ _ => True) (Be := 0)
    (KEOK.struct _ rfl fun _ _ => trivial) ?_
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
  refine KCOK.ite (Qb := fun _ _ => True)
    (cond_keok k hℓ _ (fun ρ h => h.1.2)) ?_
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
  refine KCOK.caseSum_pure (Qe := fun _ _ => True) (Be := 0) (by simp [trE_c, ExprOps, Expr.v0])
    (KEOK.struct _ rfl fun _ _ => trivial)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_
  refine KCOK.caseSum_pure (Qe := fun _ _ => True) (Be := 0) (by simp [ExprOps, Expr.v0])
    (KEOK.struct _ rfl fun _ _ => trivial) ?_
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
  refine KCOK.bind (Qa := fun _ _ => True)
    (hHX hℓ hcap hF33 _ _ _ _ 0 encRandC (KEOK.struct _ rfl fun _ _ => trivial)
      (encRand_keok _ _)) ?_
  exact KCOK.ret (iteCand_keok .zero (.succ .zero) (.succ (.succ (.succ .zero))) _)

end Skeleton

end S_NextCandKCOK

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindTrAux
