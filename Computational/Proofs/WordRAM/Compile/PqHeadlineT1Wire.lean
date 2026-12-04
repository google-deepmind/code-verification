/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeReq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBounds
import Computational.Proofs.WordRAM.Compile.PqOpsBlobBundle
public import Computational.Proofs.WordRAM.Compile.PqIteChkRBBundle  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqOpCode
import Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd

/-!
# T1 at a fixed word wire spec (`PqHeadlineT1Wire`)

**Not trusted.** Fixes the boundary wire spec of `T1SingleTV` / `T1TwoTV` to the word codec
(`pqWire1` / `pqWire2`: every boundary codec is `Ty.wordCodec w` with a free default, the game
codec is `Cd.Q.wordCodec w` / `Cd.R.wordCodec w`, the bridge is the interface's own), and the
query guard to `pqQin w Cd` (`Cd.Q.Fits w`; `HB`/`FB`/`dst` fixed numerals), and discharges the
codec fields `des*` / `ser*` of `PqResid1` / `PqResid2` at the concrete codec `pqCodec`.

What remains are the reduced residuals `PqResid1W` / `PqResid2W`: the G4 fields of
`PqResid1` / `PqResid2` minus `des*` / `ser*`, plus the response-size facts (`respFits*`) and the
input guards `inX` (and two-stage `inY`).
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compSize_le_two_dslCompSize dslCompSize dslExprSize)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC bits_le_of_lt_two_pow compReq_le_compSize)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteTagExtCodeC_extRC)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll fsWordA gsuppFiniteAll_fsWordA wfin_of_wfit)
open Computational.Proofs.WordRAM.Compile.PqCodecFits (pqTS)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1 (FitsL PqResid1 pqProg1 pqSw wireAnsOfCod)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec (CodecTys1 DesTy pqCC0q pqCCq pqCodec pqCodec_desOK pqCodec_serOKP pqL pqW t1_sig_pq)
open Computational.Proofs.WordRAM.Compile.PqIteChkRBBundle (sig_iteRB1)
open Computational.Proofs.WordRAM.Compile.PqOpsBlobBundle (sig_opsB1)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (PqShape TagCode pqSigAndDdhIface_shape pqSigAndDdhTC)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqE pqEC pqM pq_gen wfit_of_pbTy)
open Computational.Proofs.WordRAM.Compile.UnifSamp (atomicSampCode_R)
open MainSecurity (BitCodec Fits GameWireCodec RAMMacros TargetWireBridge TransducerWireSpec WireCodec wordBits wordsFor)
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig Ty atomicBaseSamplers bits pqAtomicOps pqAtomicSig timeBudget wordAnsCodec wordSigmaCodec)

namespace Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire

open OracleSpec OracleComp
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec (T1SingleTV)
open Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd (sig_red)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyAllBase SortLenLe tyFlat_noTbl)
open Computational.Proofs.WordRAM.Compile.MacroWordListCodec (tyLF)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred gsupp ValFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (InvN Hmax WidthOK LayoutOK InOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (decodeOut_of_outWord
  blockAt_init_des blockAt_step_des blockAt_fin_des blockAt_init_ser blockAt_step_ser
  blockAt_fin_ser)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqLawful)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)
open Computational.Proofs.WordRAM.Compile.PqIteNatSafe (compIteChkR pqAnyB pqLenB)

/-! ## 1. Small facts -/

theorem lt_two_pow_of_bits {n B : Nat} (h : bits n ≤ B) : n < 2 ^ B :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n)
    (Nat.pow_le_pow_right (by norm_num) h)

theorem leafK_lt {w : Nat} (hw : 64 ≤ w) : 73730 * (w + 1) < 2 ^ w := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [Nat.pow_succ]; omega

/-- `Ty.Fits w` gives `ValFitsW w` on flat types whose sorts encode in `≤ 73730 (sz + 1)` bits. -/
theorem valFitsW_of_fits {w : Nat} (hw : 64 ≤ w) : ∀ (t : Ty pqAtomicSig), tyFlat t →
    tyAllBase (SortLenLe 73730) t → ∀ v, t.Fits w v → ValFitsW w sEnc t v
  | .base _, _, hK, v, h => lt_of_le_of_lt ((hK v).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (show pqAtomicSig.sz _ v ≤ w from h) 1))) (leafK_lt hw)
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, _, h => lt_two_pow_of_bits h
  | .opt _, _, _, none, _ => trivial
  | .opt t, hf, hK, some a, h => valFitsW_of_fits hw t hf hK a h
  | .prod t u, hf, hK, v, h =>
      ⟨valFitsW_of_fits hw t hf.1 hK.1 v.1 h.1, valFitsW_of_fits hw u hf.2 hK.2 v.2 h.2⟩
  | .sum t _, hf, hK, .inl a, h => valFitsW_of_fits hw t hf.1 hK.1 a h
  | .sum _ u, hf, hK, .inr a, h => valFitsW_of_fits hw u hf.2 hK.2 a h

theorem tyLF_noTbl : ∀ (t : Ty pqAtomicSig), tyLF t → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => tyLF_noTbl t h
  | .prod t u, h | .sum t u, h => ⟨tyLF_noTbl t h.1, tyLF_noTbl u h.2⟩
  | .list t, h => tyFlat_noTbl t h

/-- One-word inputs are `InOK` once `2 ≤ HB`. -/
theorem inOK_of_le_w {w HB : Nat} (hw : 0 < w) (hHB : 2 ≤ HB) {bs : List Bool}
    (h : bs.length ≤ w) : InOK w HB bs := by
  refine ⟨lt_of_le_of_lt h Nat.lt_two_pow_self, ?_⟩
  rw [Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw]
  have : wordsFor w bs.length ≤ 1 := by
    simp only [wordsFor, Nat.pos_iff_ne_zero.mp hw, ite_false]
    have := (Nat.div_lt_iff_lt_mul hw).mpr (show bs.length + w - 1 < 2 * w by omega)
    omega
  omega

theorem two_le_hb_of_layout {FB HB dst room : Nat} (h : LayoutOK FB HB dst room) : 2 ≤ HB := by
  obtain ⟨h1, _, h3⟩ := h; omega

theorem wordCodec_length {w : Nat} (hw : 0 < w) (t : Ty pqAtomicSig) (v : t.denote) :
    (@MainSecurity.BitCodec.encode _ (t.wordCodec w) v).length = (t.wordEnc w v).length * w := by
  change ((t.wordEnc (max w 1) v).flatMap (wordBits (max w 1))).length = _
  rw [Nat.max_eq_left hw, List.length_flatMap]
  simp [Computational.Proofs.WordRAM.DslWordCodecProofs.wordBits_length]

/-- The boolean boundary codec is one word. -/
theorem bool_wire {w : Nat} (hw : 0 < w) (v : ReductionDsl.Ty.denote (S := pqAtomicSig) .bool) :
    ValFitsW w sEnc (.bool : Ty pqAtomicSig) v ∧ ∀ B, ReductionDsl.Ty.Fits B (.bool : Ty pqAtomicSig) v ∧
      (@MainSecurity.BitCodec.encode _ ((.bool : Ty pqAtomicSig).wordCodec w) v).length ≤ w := by
  refine ⟨trivial, fun _ => ⟨trivial, ?_⟩⟩
  rw [wordCodec_length hw]
  simp [ReductionDsl.Ty.wordEnc]

/-! ## 2. The fixed wire spec and query guard -/

section Wire

variable {ι : Type} {T : OracleSpec ι} {κ : Type} {G : OracleSpec κ}

/-- Boundary wire codec of `t`: the word codec `Ty.wordCodec w t`, with default `d`. -/
abbrev wordWire (w : Nat) (t : Ty pqAtomicSig) (d : t.denote) : WireCodec t.denote :=
  ⟨@MainSecurity.BitCodec.encode _ (t.wordCodec w), @MainSecurity.BitCodec.decode _ (t.wordCodec w), d⟩

/-- Game wire codec: queries `Cd.Q.wordCodec w ∘ Cd.qenc`, answers `Cd.rdec ∘ Cd.R.wordCodec w`
(default `dR`). -/
abbrev wordGame (w : Nat) (Cd : GameCodec pqAtomicSig G) (dR : Cd.R.denote) : GameWireCodec G :=
  { encQ := fun t => @MainSecurity.BitCodec.encode _ (Cd.Q.wordCodec w) (Cd.qenc t)
    decR := fun t bs => Cd.rdec t ((wordWire w Cd.R dR).decodeOut bs) }

/-- The interface bridge: coins via `I.fwdU`, wire query `⟨g, x⟩` via `I.dec g x <$> query`. -/
abbrev ifaceBridge (I : Iface pqAtomicSig T) :
    TargetWireBridge (fun q : (Σ g : I.Tag, (I.dom g).denote) => (I.cod q.1).denote) T :=
  ⟨I.fwdU, fun q => I.dec q.1 q.2 <$> (liftM (T.query (I.enc q.1 q.2)) : OracleComp T _)⟩

/-- **The fixed single-stage wire spec.** -/
abbrev pqWire1 (w : Nat) (I : Iface pqAtomicSig T) (Cd : GameCodec pqAtomicSig G)
    {rIn aIn aOut out : Ty pqAtomicSig} (dIn : rIn.denote) (dAIn : aIn.denote)
    (dAOut : aOut.denote) (dOut : out.denote) (dR : Cd.R.denote) :
    TransducerWireSpec G (fun q : (Σ g : I.Tag, (I.dom g).denote) => (I.cod q.1).denote) T
      rIn.denote aIn.denote aOut.denote out.denote :=
  ⟨wordWire w rIn dIn, wordWire w aIn dAIn, wordWire w aOut dAOut, wordWire w out dOut,
    wordGame w Cd dR, ifaceBridge I⟩

/-- **The fixed query guard**: the query fits `w` (`Ty.Fits`). -/
abbrev pqQin (w : Nat) (Cd : GameCodec pqAtomicSig G) (t : κ) : Prop := Cd.Q.Fits w (Cd.qenc t)

/-- Fixed heap base, frame base and result slot of the compiled programs. -/
abbrev pqHB : Nat := 2 ^ 40
@[inherit_doc pqHB] abbrev pqFB : Nat := 2 ^ 39
@[inherit_doc pqHB] abbrev pqDst : Nat := 3

/-- The `des` input facts for any `w`-fitting value of a `DesTy` type. -/
theorem fits_inQ {w B : Nat} (hw : 64 ≤ w) (hw' : w ≤ 192) (hwB : w ≤ B)
    {t : Ty pqAtomicSig} (ht : DesTy t) (v : t.denote) (h : t.Fits w v) :
    ValFitsW w sEnc t v ∧ t.Fits B v ∧
      InOK w pqHB (@MainSecurity.BitCodec.encode _ (t.wordCodec w) v) := by
  refine ⟨valFitsW_of_fits hw _ ht.flat ht.lenK _ h, ReductionDsl.Ty.fits_mono hwB _ _ h, ?_⟩
  have hn := Computational.Proofs.WordRAM.DslWordCodecProofs.wordEnc_length_le_fits
    (W := w) (by omega) 73730 w t (tyFlat_noTbl _ ht.flat) ht.flat ht.lenK _ h
  have hN := ht.nodes
  unfold InOK Fits
  rw [wordCodec_length (by omega)]
  set k := (t.wordEnc w v).length
  have hk : k ≤ 147 * (147 * ((73730 + 2) * (192 + 1)) + 1) := hn.trans (by gcongr)
  have hw64 : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  refine ⟨lt_of_lt_of_le (by nlinarith) hw64, ?_⟩
  rw [Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length (by omega)]
  have : wordsFor w (k * w) = k := by
    simp only [wordsFor, show w ≠ 0 by omega, ite_false]
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)
  rw [wordCodec_length (by omega), this, pqHB]; omega

/-- The `des` input facts for queries, from `pqQin` (the swap point for the query guard). -/
theorem pqQin_inQ {w B : Nat} (hw : 64 ≤ w) (hw' : w ≤ 192) (hwB : w ≤ B)
    {Cd : GameCodec pqAtomicSig G} (hQ : DesTy Cd.Q) (t : κ) (h : pqQin w Cd t) :
    ValFitsW w sEnc Cd.Q (Cd.qenc t) ∧ Cd.Q.Fits B (Cd.qenc t) ∧
      InOK w pqHB (@MainSecurity.BitCodec.encode _ (Cd.Q.wordCodec w) (Cd.qenc t)) :=
  fits_inQ hw hw' hwB hQ (Cd.qenc t) h

end Wire

/-! ## 3. Single-stage reduced residuals -/

section Resid1W

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Single-stage reduced residuals (G4).** The fields of `PqResid1` other than `des*`, `ser*`
and `lay*`, plus the response-size fact `respFits` (every reachable game answer satisfies the
codec guard `FitsL Wb L`) and the input guard `inX` on the fixed input `x`. -/
structure PqResid1W (w : Nat) (M : RAMMacros) (A : AnsPred I) (Q_in : G.Domain → Prop)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (cc : CodecCode pqAtomicSig) (HB xI xS xF Δ : Nat)
    (Reach : Nat → R.σ.denote → Prop) (x : rIn.denote) (qFuel Wb L Kb : Nat) : Prop where
  envInit : ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons x .nil)
  envStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w sEnc HB Δ qFuel R.σ (n + 1) snap s →
    Reach (n + 1) s → ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons (Cd.qenc q) .nil))
  envFin : ∀ n snap s (b : aOut.denote), n ≤ qFuel → InvN w sEnc HB Δ qFuel R.σ n snap s →
    Reach n s → ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons b .nil))
  blobInit : rIn.BaseFits Kb x
  blobStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w sEnc HB Δ qFuel R.σ (n + 1) snap s →
    Reach (n + 1) s → R.σ.BaseFits Kb s ∧ Cd.Q.BaseFits Kb (Cd.qenc q)
  blobFin : ∀ n snap s (b : aOut.denote), n ≤ qFuel → InvN w sEnc HB Δ qFuel R.σ n snap s →
    Reach n s → R.σ.BaseFits Kb s ∧ aOut.BaseFits Kb b
  width : WidthOK w HB Δ qFuel cc.tS
  ΔInit : cc.tD + (35 * R.init.cost + xI) ≤ Δ
  ΔStep : cc.tD + (35 * R.handle.cost + xS) ≤ Δ
  ΔFin : cc.tD + (35 * R.finish.cost + xF) ≤ Δ
  outFits : ∀ n s b, n ≤ qFuel → Reach n s →
    ∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), FitsL Wb L out v
  respFits : ∀ n q s, n < qFuel → Q_in q → Reach (n + 1) s →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))), FitsL Wb L Cd.R v.1
  fitsInit : compFitsW w sEnc A R.init (.cons x .nil)
  fitsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w sEnc HB Δ qFuel R.σ (n + 1) snap s →
    Reach (n + 1) s → compFitsW w sEnc A R.handle (.cons s (.cons (Cd.qenc q) .nil))
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN w sEnc HB Δ qFuel R.σ n snap s → Reach n s →
    compFitsW w sEnc A R.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2
  /-- Input guard on `x`: word-sized numbers (`ValFitsW`) and an `InOK` encoding. -/
  inX : ValFitsW w sEnc rIn x ∧ InOK w HB (@MainSecurity.BitCodec.encode _ (rIn.wordCodec w) x)

/-- `SerOK` from `SerOKP` under a guard that holds everywhere. -/
theorem serOK_of_serOKP {w : Nat} {M : RAMMacros} {p : _root_.MainSecurity.RAMProgram
    Computational.Proofs.WordRAM.Compile.Interface.numRegs} {o len HB Hmax tS : Nat}
    {t : Ty pqAtomicSig} {P : t.denote → Prop} {Out : List Bool → t.denote → Prop}
    (hP : ∀ v, P v)
    (h : Computational.Proofs.WordRAM.Compile.CompileSim.SerOKP (spec := wireSpec I) w M sEnc p o
      len HB Hmax tS t P Out) :
    Computational.Proofs.WordRAM.Compile.Phase.SerOK (spec := wireSpec I) w M sEnc p o len HB
      Hmax tS t Out :=
  let ⟨a, c, h1, h2⟩ := h
  ⟨a, c, h1, fun v => h2 v (hP v)⟩

/-- **The codec fields of `PqResid1` at `pqCodec` and `pqWire1`.** -/
theorem PqResid1W.toPqResid1 (S0 : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) {w B_A : Nat}
    (hw : 64 ≤ w) {M : RAMMacros} {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode pqAtomicOps}
    {EC : ExtCodeC pqAtomicOps I} {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    {FB HB dst xI xS xF Δ : Nat} {Reach : Nat → R.σ.denote → Prop} {x : rIn.denote}
    {qFuel Wb Kb : Nat}
    (r : PqResid1W w M A Q_in E EC R (pqCodec S0 b w B_A) HB xI xS xF Δ Reach x qFuel Wb
      (pqL b) Kb)
    (hlay : LayoutOK FB HB dst (compReq E EC R.init) ∧ LayoutOK FB HB dst (compReq E EC R.handle) ∧
      LayoutOK FB HB dst (compReq E EC R.finish))
    (hWb : Wb ≤ 2 * pqW S0 b B_A) (hty : CodecTys1 R)
    (hQ : ∀ t, Q_in t → ValFitsW w sEnc Cd.Q (Cd.qenc t) ∧
      Cd.Q.Fits (2 * pqW S0 b B_A) (Cd.qenc t) ∧
      InOK w HB (@MainSecurity.BitCodec.encode _ (Cd.Q.wordCodec w) (Cd.qenc t)))
    (hAO : ∀ v : aOut.denote, ValFitsW w sEnc aOut v ∧ aOut.Fits (2 * pqW S0 b B_A) v ∧
      (@MainSecurity.BitCodec.encode _ (aOut.wordCodec w) v).length ≤ w)
    (hAI : ∀ v : aIn.denote, FitsL Wb (pqL b) aIn v)
    (hlI : (compileComp w E EC R.init [1] dst (1 + (pqCodec S0 b w B_A).desLen rIn + 5)).length =
      compLen E EC R.init)
    (hlS : (compileComp w E EC R.handle [0, 1] dst ((pqCodec S0 b w B_A).desLen Cd.Q + 5)).length =
      compLen E EC R.handle)
    (hlF : (compileComp w E EC R.finish [0, 1] dst ((pqCodec S0 b w B_A).desLen aOut + 5)).length =
      compLen E EC R.finish)
    (hops : compOpsB (opBlobB 2) R.init = true ∧ compOpsB (opBlobB 2) R.handle = true ∧
      compOpsB (opBlobB 2) R.finish = true)
    (hite : compIteChkR pqAnyB pqLenB R.init = true ∧ compIteChkR pqAnyB pqLenB R.handle = true ∧
      compIteChkR pqAnyB pqLenB R.finish = true)
    (dIn : rIn.denote) (dAIn : aIn.denote) (dAOut : aOut.denote) (dOut : out.denote)
    (dR : Cd.R.denote) :
    PqResid1 (opB := opBlobB 2) (qa := pqAnyB) (ql := pqLenB) w M sEnc A Q_in E EC R
      (pqCodec S0 b w B_A) FB HB dst xI xS xF Δ
      (pqWire1 w I Cd dIn dAIn dAOut dOut dR) Reach x qFuel Wb (pqL b) Kb := by
  obtain ⟨hD1, hD2, hD3, hS1, hS2, hS3⟩ := hty
  have hw0 : 0 < w := by omega
  have hHB : 2 ≤ HB := two_le_hb_of_layout hlay.1
  have hfx : rIn.Fits (2 * pqW S0 b B_A) x := by
    obtain ⟨W0, hW0, hf⟩ := r.envInit
    exact ReductionDsl.Ty.fits_mono (hW0.trans hWb) _ _ hf.1
  exact
  { r with
    opsInit := ⟨hops.1, hite.1⟩
    opsStep := ⟨hops.2.1, hite.2.1⟩
    opsFin := ⟨hops.2.2, hite.2.2⟩
    layInit := hlay.1
    layStep := hlay.2.1
    layFin := hlay.2.2
    desInit := ⟨_, pqCodec_desOK S0 b hw hD1 M _ 1 HB (blockAt_init_des w E EC R _ FB HB dst xI xS
      xF), ⟨⟨rfl, r.inX.1, trivial⟩, hfx⟩, r.inX.2⟩
    desStep := ⟨_, pqCodec_desOK S0 b hw hD2 M _ 0 HB (blockAt_step_des w E EC R _ FB HB dst xI xS
      xF), fun q hq => ⟨⟨⟨rfl, (hQ q hq).1, trivial⟩, (hQ q hq).2.1⟩, (hQ q hq).2.2⟩⟩
    desFin := ⟨_, pqCodec_desOK S0 b hw hD3 M _ 0 HB (blockAt_fin_des w E EC R _ FB HB dst xI xS
      xF), fun v => ⟨⟨⟨rfl, (hAO v).1, trivial⟩, (hAO v).2.1⟩, inOK_of_le_w hw0 hHB (hAO v).2.2⟩⟩
    serInit := ⟨_, serOK_of_serOKP hAI (pqCodec_serOKP S0 b hw hWb hS1 M _ _ HB _
      (blockAt_init_ser w E EC R _ FB HB dst xI xS xF hlI)),
      fun _ _ h => decodeOut_of_outWord hw0 pqLawful (tyLF_noTbl _ hS1.lf) _ rfl h.1 h.2⟩
    serStep := fun n q s hn hq hR => ⟨FitsL Wb (pqL b) Cd.R, _, r.respFits n q s hn hq hR,
      pqCodec_serOKP S0 b hw hWb hS2 M _ _ HB _ (blockAt_step_ser w E EC R _ FB HB dst xI xS xF hlS),
      fun _ _ _ h => congrArg (Cd.rdec q)
        (decodeOut_of_outWord hw0 pqLawful (tyLF_noTbl _ hS2.lf) _ rfl h.1 h.2)⟩
    serFin := ⟨_, pqCodec_serOKP S0 b hw hWb hS3 M _ _ HB _
      (blockAt_fin_ser w E EC R _ FB HB dst xI xS xF hlF),
      fun _ _ _ h => decodeOut_of_outWord hw0 pqLawful (tyLF_noTbl _ hS3.lf) _ rfl h.1 h.2⟩ }

end Resid1W

/-! ## 4. Compile lengths and room requirements -/

section Req

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
  {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}

/-- The trusted `Comp.size` dominates its mirror `dslCompSize` (the mirror omits `opSize`). -/
theorem dslExprSize_le_size {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : _root_.ReductionDsl.Expr O Γ t) : dslExprSize e ≤ e.size := by
  induction e <;> simp only [dslExprSize, _root_.ReductionDsl.Expr.size] at * <;> omega

theorem dslCompSize_le_size {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S T'} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I' Γ t) :
    dslCompSize c ≤ c.size := by
  induction c with
  | bind _ _ ih1 ih2 => simp only [dslCompSize, ReductionDsl.Comp.size]; omega
  | consumeFirstM _ l _ mk _ =>
      have := dslExprSize_le_size l; have := dslExprSize_le_size mk
      simp only [dslCompSize, ReductionDsl.Comp.size]; omega
  | foldM _ l z _ _ =>
      have := dslExprSize_le_size l; have := dslExprSize_le_size z
      simp only [dslCompSize, ReductionDsl.Comp.size]; omega
  | ret e | ite e _ _ _ _ | caseOpt e _ _ _ _ | caseSum e _ _ _ _ | sample _ e | query _ e
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
      have := dslExprSize_le_size e; simp only [dslCompSize, ReductionDsl.Comp.size]; omega

/-- Expression-hole windows of `pqE w` add at most `7`. -/
theorem pqE_extR {w : Nat} (hw : 64 ≤ w) : ExtR 7 (pqE w hw) where
  findB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  anyB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  mapB _ ra rb := by show max 5 (max ra (rb + 4)) ≤ _; omega
  foldrB _ ra rb rc := by show max 5 (max rb (max (ra + 1) (rc + 4))) ≤ _; omega
  op _ ra := by show max 2 (ra + 1) ≤ _; omega

/-- Computation-hole windows of `pqEC` add at most `7`. -/
theorem pqEC_extRC {w : Nat} (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (B : Nat) : ExtRC 7 (pqEC I hI tc w B) :=
  concreteTagExtCodeC_extRC _ _ le_rfl (atomicSampCode_R (by norm_num) hI)

/-- **Room bound from syntax size**: `compReq ≤ 14 · Comp.size`. -/
theorem pq_compReq_le_size {w : Nat} (hw : 64 ≤ w) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (B : Nat) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) : compReq (pqE w hw) (pqEC I hI tc w B) cm ≤ 14 * cm.size := by
  have h1 := compReq_le_compSize (pqE w hw) (pqEC I hI tc w B) (by norm_num) (pqE_extR hw)
    (pqEC_extRC (w := w) hI tc B) cm
  have h2 := compSize_le_two_dslCompSize cm
  have h3 := dslCompSize_le_size cm
  omega

theorem layout_of_req {r : Nat} (h : r ≤ 2 ^ 39 - 3) : LayoutOK pqFB pqHB pqDst r :=
  ⟨by decide, by decide, by simp only [pqFB, pqHB, pqDst]; omega⟩

/-- **Layout of the three programs at `pqFB/pqHB/pqDst`** from the reduction's (already proved)
syntax-size budget `R.size ≤ 2 ^ 24 + 2 ^ 12 · bits c` and `c < 2 ^ 192`. -/
theorem pq_lay1 {w : Nat} (hw : 64 ≤ w) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (B : Nat) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    {c : Nat} (hsz : R.size ≤ _root_.ReductionDsl.reductionSizeBudget + 2 ^ 12 * bits c)
    (hc : c < 2 ^ 192) :
    LayoutOK pqFB pqHB pqDst (compReq (pqE w hw) (pqEC I hI tc w B) R.init) ∧
      LayoutOK pqFB pqHB pqDst (compReq (pqE w hw) (pqEC I hI tc w B) R.handle) ∧
      LayoutOK pqFB pqHB pqDst (compReq (pqE w hw) (pqEC I hI tc w B) R.finish) := by
  have hb : bits c ≤ 192 := bits_le_of_lt_two_pow (by norm_num) hc
  have hI' := pq_compReq_le_size hw hI tc B R.init
  have hS' := pq_compReq_le_size hw hI tc B R.handle
  have hF' := pq_compReq_le_size hw hI tc B R.finish
  simp only [ReductionDsl.CostedReduction.size, _root_.ReductionDsl.reductionSizeBudget] at hsz
  norm_num at hsz ⊢
  exact ⟨layout_of_req (by omega), layout_of_req (by omega), layout_of_req (by omega)⟩

/-- `c := stepCostBudget S b` is `< 2 ^ 192` under the width residual (`c ≤ tS < 2 ^ w`). -/
theorem c_lt_of_width {S : SignalPqxdh.Setup} {b : SignalPqxdh.QueryBudget} {w B_A HB Δ qF : Nat}
    (hw' : w ≤ 192) (h : WidthOK w HB Δ qF (pqCodec S b w B_A).tS) :
    SignalPqxdh.Security.stepCostBudget S b < 2 ^ 192 := by
  have h2 : Hmax HB Δ qF + (pqCodec S b w B_A).tS < 2 ^ w := h.2.1
  have hc : SignalPqxdh.Security.stepCostBudget S b ≤ (pqCodec S b w B_A).tS := by
    show _ ≤ pqTS 120 1170 (pqL b) (2 * pqW S b B_A)
    have hW : SignalPqxdh.Security.stepCostBudget S b ≤ pqW S b B_A := by
      unfold pqW
      exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    simp only [pqTS, Computational.Proofs.WordRAM.Compile.MacroWordFlatCodec.flatReprTS]
    generalize pqW S b B_A = W at hW
    have h1 : W ≤ 120 * (2 * 120 + 22) + 7 * 120 * (1170 * (2 * W + 1)) := by omega
    have h2 := Nat.le_mul_of_pos_left (120 * (2 * 120 + 22) + 7 * 120 * (1170 * (2 * W + 1)))
      (show 0 < 1 + pqL b by omega)
    omega
  have : (2 : Nat) ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by norm_num) hw'
  omega

/-- **Compiled lengths** of the three programs (`GenOKC.1` of `pq_gen` at `exactX`). -/
theorem pq_lens1 (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat) (hw : 64 ≤ w)
    (hw' : w ≤ 192) (B_A : Nat) (hB : Fits w B_A) (hU : RedQueriesIn (TagSmall w tc.enc) R) :
    (∀ offs dst o, (compileComp w (pqE w hw) (pqEC I hI tc w B_A) R.init offs dst o).length =
      compLen (pqE w hw) (pqEC I hI tc w B_A) R.init) ∧
    (∀ offs dst o, (compileComp w (pqE w hw) (pqEC I hI tc w B_A) R.handle offs dst o).length =
      compLen (pqE w hw) (pqEC I hI tc w B_A) R.handle) ∧
    (∀ offs dst o, (compileComp w (pqE w hw) (pqEC I hI tc w B_A) R.finish offs dst o).length =
      compLen (pqE w hw) (pqEC I hI tc w B_A) R.finish) := by
  let := wordSigmaCodec w I.dom tc.enc tc.dec
  let : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tc.enc tc.dec
  have hfin : GsuppFiniteAll I (fsWordA w B_A I) := gsuppFiniteAll_fsWordA pqLawful w B_A I
    (fun g => wfin_of_wfit _ (wfit_of_pbTy _ (hS.cod g)))
  have hg := pq_gen hS hI tc R w hw hw' B_A hB hU
  exact ⟨(hg.init (compXB_exactX _ _ _ hfin _)).1, (hg.handle (compXB_exactX _ _ _ hfin _)).1,
    (hg.finish (compXB_exactX _ _ _ hfin _)).1⟩

/-- `w ≤ 2 W` (the step budget alone exceeds `2 ^ 16`). -/
theorem w_le_two_pqW (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) {w : Nat}
    (hw' : w ≤ 192) (B_A : Nat) : w ≤ 2 * pqW S b B_A := by
  have hc : 2 ^ 16 ≤ SignalPqxdh.Security.stepCostBudget S b := by
    refine le_trans ?_ (SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _)
    have : 1 ≤ (b.q_total + 1) * (b.q_total + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := Nat.mul_le_mul_left (2 ^ 16) this
    rw [← Nat.mul_assoc] at this
    omega
  simp only [pqW]
  nlinarith [Nat.zero_le b.q_total, Nat.zero_le B_A]

end Req

/-! ## 5. Single-stage T1 at the fixed wire spec -/

attribute [local instance] wireAnsOfCod

section Single

variable {ι : Type} {T : OracleSpec ι} {κ : Type} {G : OracleSpec κ}
  {Cd : GameCodec pqAtomicSig G}

/-- **Single-stage T1 at the fixed wire spec.** `T1SingleTV` at `cc := pqCodec`, `FB/HB/dst :=
pqFB/pqHB/pqDst`, `cC/cC0 := pqCCq/pqCC0q`, query guard `Q_in := pqQin w Cd`, wire spec
`ws := pqWire1 …` (for every choice of decode defaults), and the reduced residual `PqResid1W`. -/
abbrev T1SingleW {rIn aIn aOut out : Ty pqAtomicSig} (S : SignalPqxdh.Setup)
    (b : SignalPqxdh.QueryBudget) (I : Iface pqAtomicSig T)
    (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat) (hw : 64 ≤ w)
    (B_A : Nat) : Prop :=
  let c := SignalPqxdh.Security.stepCostBudget S b
  let q := b.q_total
  let W := 2 * (c + q + 1) * (B_A + 1)
  let P := pqProg1 I hI tc R w hw B_A c q (pqCodec S b w B_A) pqFB pqHB pqDst
  P.tInit + q * P.tStep + P.tFin ≤
      36 * 31162 * (R.totalCost q + R.ioTotal q (2 * W)) +
        (2 * pqCCq b + 2 * pqCC0q b + 18) * (q + 1) * (2 * W + 1) + 15 ∧
    P.tInit + q * P.tStep + P.tFin ≤
      576 * 31162 * timeBudget c W + (2 * pqCCq b + 2 * pqCC0q b + 18) * (q + 1) * (2 * W + 1) +
        15 ∧
    (letI := wordSigmaCodec w I.dom tc.enc tc.dec
     letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (I.cod q.1).denote) :=
       wordAnsCodec w I.dom I.cod tc.enc tc.dec
     ∀ (dIn : rIn.denote) (dAIn : aIn.denote) (dAOut : aOut.denote) (dOut : out.denote)
       (dR : Cd.R.denote) (Δ : Nat) (x : rIn.denote) (Reach : Nat → R.σ.denote → Prop),
         PqResid1W w (pqM w) (fsWordA w B_A I) (pqQin w Cd) (pqE w hw) (pqEC I hI tc w B_A) R
           (pqCodec S b w B_A) pqHB (compSum (pqSw I B_A w) R.init)
           (compSum (pqSw I B_A w) R.handle) (compSum (pqSw I B_A w) R.finish) Δ Reach x q W
           (pqL b) (B_A + w + 66) →
         ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {σ : Type}
           (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop),
           (∀ (u : unifSpec.Domain) (s : σ), Inv s →
             ∀ p ∈ support ((simulateQ chal (I.fwdU u)).run s), Inv p.2) →
           (∀ (g : I.Tag) (x : (I.dom g).denote) (s : σ), Inv s →
             ∀ p ∈ support ((simulateQ chal
                 (I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _))).run s),
               (@MainSecurity.BitCodec.encode _ ((I.cod g).wordCodec w) p.1).length ≤ B_A ∧ Inv p.2) →
           ∀ (s₀ : σ), Inv s₀ →
           ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
             (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
             (∀ a, IsQueryBound (Adv a) () (fun t _ => Sum.elim (fun _ => True) (pqQin w Cd) t)
               (fun _ _ => ())) →
             (simulateQ chal
                 (P.eval w (pqM w) (pqWire1 w I Cd dIn dAIn dAOut dOut dR) Adv x q)).run s₀ =
               (simulateQ chal (R.eval Adv x)).run s₀)

/-- **`T1SingleTV` at `pqCodec` ⇒ `T1SingleW`**, given the reduction's syntax-size budget, the `aOut` / `aIn`
boundary facts, and the shape / query-tag facts used for the compiled lengths. -/
theorem t1SingleW_of {rIn aIn aOut out : Ty pqAtomicSig} (S : SignalPqxdh.Setup)
    (b : SignalPqxdh.QueryBudget) (I : Iface pqAtomicSig T) (hS : PqShape I)
    (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat) (hw : 64 ≤ w)
    (hw' : w ≤ 192) (B_A : Nat) (hB : B_A < 2 ^ w) (hU : RedQueriesIn (TagSmall w tc.enc) R)
    (hsz : R.size ≤ _root_.ReductionDsl.reductionSizeBudget +
      2 ^ 12 * bits (SignalPqxdh.Security.stepCostBudget S b))
    (hAO : ∀ v : aOut.denote, ValFitsW w sEnc aOut v ∧ aOut.Fits (2 * pqW S b B_A) v ∧
      (@MainSecurity.BitCodec.encode _ (aOut.wordCodec w) v).length ≤ w)
    (hAI : ∀ v : aIn.denote, FitsL (pqW S b B_A) (pqL b) aIn v)
    (hops : compOpsB (opBlobB 2) R.init = true ∧ compOpsB (opBlobB 2) R.handle = true ∧
      compOpsB (opBlobB 2) R.finish = true)
    (hite : compIteChkR pqAnyB pqLenB R.init = true ∧ compIteChkR pqAnyB pqLenB R.handle = true ∧
      compIteChkR pqAnyB pqLenB R.finish = true)
    (h : CodecTys1 R ∧ T1SingleTV S b I hI tc R w hw B_A (pqCodec S b w B_A) pqFB pqHB pqDst
      (pqCCq b) (pqCC0q b) (pqL b)) :
    T1SingleW S b I hI tc R w hw B_A := by
  obtain ⟨hty, h1, h2, h3⟩ := h
  obtain ⟨lI, lS, lF⟩ := pq_lens1 hS hI tc R w hw hw' B_A hB hU
  refine ⟨h1, h2, ?_⟩
  let _ := wordSigmaCodec w I.dom tc.enc tc.dec
  let _ : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (I.cod q.1).denote) :=
    wordAnsCodec w I.dom I.cod tc.enc tc.dec
  intro dIn dAIn dAOut dOut dR Δ x Reach r
  exact h3 (pqQin w Cd) (pqWire1 w I Cd dIn dAIn dAOut dOut dR) (fun _ => rfl) (fun _ _ => rfl)
    Δ x Reach (r.toPqResid1 S b hw
      (pq_lay1 hw hI tc B_A R hsz (c_lt_of_width hw' r.width)) (Nat.le_mul_of_pos_left _ two_pos) hty
      (fun t ht => pqQin_inQ hw hw' (w_le_two_pqW S b hw' B_A) hty.2.1 t ht) hAO hAI
      (lI _ _ _) (lS _ _ _) (lF _ _ _) hops hite dIn dAIn dAOut dOut dR)

end Single

/-! ## 6. The 7 single-stage corollaries at the fixed wire spec -/

section Inst1

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBounds
  (sigKeyInd1KeyKindAtomicProg_size_le)

/-- `aOut = bool` boundary facts. -/
theorem aOut_bool {w : Nat} (hw : 64 ≤ w) (W : Nat) (v : ReductionDsl.Ty.denote (S := pqAtomicSig) .bool) :
    ValFitsW w sEnc (.bool : Ty pqAtomicSig) v ∧ ReductionDsl.Ty.Fits W (.bool : Ty pqAtomicSig) v ∧
      (@MainSecurity.BitCodec.encode _ ((.bool : Ty pqAtomicSig).wordCodec w) v).length ≤ w :=
  let h := bool_wire (by omega) v
  ⟨h.1, (h.2 W).1, (h.2 W).2⟩

variable (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (hq : 1 ≤ b.q_total)
  (w : Nat) (hw : 64 ≤ w) (hw' : w ≤ 192) (B_A : Nat) (hB : B_A < 2 ^ w)

include hq hw' hB

theorem t1_sig_pqW : T1SingleW S b _root_.ReductionDsl.pqSigAndDdhIface rfl pqSigAndDdhTC (sigKeyInd1KeyKindAtomicProg S b) w hw B_A :=
  t1SingleW_of S b _ pqSigAndDdhIface_shape rfl pqSigAndDdhTC _ w hw hw' B_A hB (sig_red S b hw) (sigKeyInd1KeyKindAtomicProg_size_le S b)
    (aOut_bool hw _) (fun _ => ⟨trivial, trivial⟩) (sig_opsB1 S b) (sig_iteRB1 S b)
    (t1_sig_pq S b hq w hw hw' B_A hB pqFB pqHB pqDst)

end Inst1

end Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire
