/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Wire Query-Domain, Response-Bits, Step-Budgets, & Query-Fit for `keygen` Hop-1

Untrusted, proofs only (`Computational/Proofs/`).

Mirrors `CliHop1PureBoundsWireQ` + `CliHop1PureBoundsStep` + `cliDslBA_hop1_allQueriesFit` /
`allBhKiQueriesFit_cliDslBA_hop1` for the Fix-A `keygen` Hop-1 adapter
`Hop1FixA.cliAdapterHop1KeygenProg` (`cliDslBA_hop1Keygen`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1PureWireStep

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (HandshakeHdr KeyIndQuery KeyIndResponse PreKeyBundleInput QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.LibsignalSession (GhostState PublicKey)
open CryptoVerification.E2E (BHDRCtlQuery BinState Bytes CliGameAdversary bhCtlUnStart bhQueryKind
  cliGameAdversaryReassoc ofU8 toU8)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA cliGameAnsBudget sessionAnsSlack
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG)
open CryptoVerification.E2E.Costed (E2EAdapterTag E2EPureOp boolToParty e2eAdapterCodec
  e2eAdapterIface e2eAdapterOps e2ePureOps e2eSig partyToBool)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty Var atomicPureOps
  atomicSig binStIo bits e2eEncodeSessionRecord ghostStIo)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (castDen mapEnv mapTy pureOp_cost_eq pureOp_dom_eq
  pureOp_eval_eq toAtomicVal toDen ιPureOp ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (opkOkPredExpr sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (byte1ToNatE capOkBytesExpr cliQuery
  e2eBhAdapterCodec e2eBhAdapterIface initRegIdExpr isEmptyBytesExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterInstMetaT adapterNoneSmRespExpr
  adapterPureOp)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork exprWork_le_cost_on)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX sitesOK_true)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireCoins wireEval)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (mem_gsupp_bind_iff
  mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij (bhAdapterToQ boolToParty_partyToBool
  keyIndQdec_keyIndQenc sidOfV_sidV)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (BundleBytesBounded HdrBytesBounded
  Hop1AnsPredSpec Hop1QueryXQSpec Hop1WidthCore InstTblBytesBounded cliNatTSS e2eOpWeight
  hop1ActiveAns_finite hop1DomPred hop1EMF_opTableOKSize hop1KindMatchDomPred ofAtomicVal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterCompileIfaceR adapterSampCodeR
  adapterWireBijR e2eBhAdapterCodecSat hop1ActiveTag hop1EMF hop1KFuel1)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (AllKiQueriesFit AllSmIdxLt M_id_on
  M_opk_on M_send_on M_spk_on)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (rrFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compXB_exactX_on
  exactX_le_dynX_size_on)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (bv256LowU32Expr byteAt32ToNatExpr
  clampScalar25519Expr cliAdapterChArmKeygen cliAdapterDlArmKeygen cliAdapterHop1KeygenAtomic
  cliAdapterHop1KeygenAtomic_eval_eq cliAdapterHop1KeygenHandle cliAdapterHop1KeygenProg
  cliAdapterIjArmKeygen cliAdapterKeygenStateTy cliAdapterKiOrCtlArmHop1Keygen
  cliAdapterSmDispatchKeygen cliAdapterTrArmKeygen cliAliceUpdateStateKeygenExpr
  cliBobUpdateStateKeygenExpr cliDslBA_hop1Keygen drvMirrorKeygenTy guardPromoteKeygenExpr
  isUninitGenOpkExpr natToByte1Expr shiftBundleDownExpr shiftBundleDownPure shiftBundleUpExpr
  shiftHdrDownExpr shiftHdrDownPure shiftHdrUpExpr shiftPu32DownExpr shiftPu32UpExpr
  sidInitPrinExpr stepBaseMirrorKeygenNonInitExpr translateKeyIndQDownExpr
  translateKeyIndQDownPure translateKeyIndRUpExpr)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (
  binStIo_e2eEncodeSessionRecord_three_mul_le bits_lt_256_of_lt_two_pow_192 clampSatGq
  cliAdapterHop1KeygenPureSat cliAdapterHop1KeygenPureSat_costAtS_roQuery_le
  cliAdapterHop1KeygenPureSat_exact_metrics cliAdapterHop1KeygenPureSat_queriesIn_active
  compOps_cliAdapterHop1KeygenProg dynX_fullLiftC_samp_eq e2eAnsPred e2eAnsPred_ch_iff
  e2eAnsPred_cr_iff e2eAnsPred_ctl_iff e2eAnsPred_dl_iff e2eAnsPred_ij_iff e2eAnsPred_ki_iff
  e2eAnsPred_tr_iff e2eQDom e2eQDom_ch_iff e2eQDom_cr_iff e2eQDom_ctl_iff e2eQDom_dl_iff
  e2eQDom_ij_iff e2eQDom_ki_iff e2eQDom_tr_iff e2eSiteD e2eSiteD_ch_eq e2eSiteD_cr_eq
  e2eSiteD_ctl_eq e2eSiteD_dl_eq e2eSiteD_ij_eq e2eSiteD_ki_eq e2eSiteD_tr_eq encode_bytes_length
  encode_e2eEncodeSessionRecord_length_le encode_nat_len_formula fullLiftC ghostStIo_three_mul_le
  gsupp_fullLiftC_samp_iff hdr_io_le_of_bounded hop1KeygenKFuel0 hop1WidthCore_bounds
  pSatKeygen_finish_eq_fullLiftC pSatKeygen_handle_eq_fullLiftC pSatKeygen_init_eq_fullLiftC
  parsePreKeyWire_out_props partneredInnerBytes_length_le pureOp_ioW_eq qenc_clampSatGq_props
  qenc_sat_eq_toAtomicVal rdec_sat_toAtomicVal simpleCompWithSamp_cliAdapterHop1KeygenProg
  splitWhisperWire_length_le toAtomicVal_ofAtomicVal wireQDom_fullLiftC_samp_iff
  wrapPreKeyWire_length_le wrapWhisperWire_length_le)

section WireStepLocalHelpers

private theorem env_get_zero {S₀ : Sig} {a : Ty S₀} {Γ : List (Ty S₀)} (x : a.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get Var.zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {a b : Ty S₀} {Γ : List (Ty S₀)} (x : a.denote)
    (ρ : Env Γ) (v : Var Γ b) :
    (Env.cons x ρ).get (Var.succ v) = ρ.get v := rfl

private theorem mem_gsupp_wireEval_ite {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.ite b c d) ρ)) :
    (b.eval ρ = true ∧ y ∈ gsupp I A (wireEval c ρ)) ∨
    (b.eval ρ = false ∧ y ∈ gsupp I A (wireEval d ρ)) := by
  dsimp only [wireEval] at hy
  cases h : b.eval ρ
  · rw [h] at hy; simp only [Bool.false_eq_true, ↓reduceIte] at hy; exact Or.inr ⟨rfl, hy⟩
  · rw [h] at hy; simp only [↓reduceIte] at hy; exact Or.inl ⟨rfl, hy⟩

private theorem mem_gsupp_wireEval_caseOpt {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {u t : Ty S₀}
    {e : Expr O Γ (.opt u)} {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ}
    {y : t.denote} (hy : y ∈ gsupp I A (wireEval (.caseOpt e n s) ρ)) :
    (e.eval ρ = none ∧ y ∈ gsupp I A (wireEval n ρ)) ∨
    ∃ x, e.eval ρ = some x ∧ y ∈ gsupp I A (wireEval s (.cons x ρ)) := by
  dsimp only [wireEval] at hy
  cases h : e.eval ρ with
  | none => rw [h] at hy; exact Or.inl ⟨rfl, hy⟩
  | some x => rw [h] at hy; exact Or.inr ⟨x, rfl, hy⟩

private theorem mem_gsupp_wireEval_caseSum {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀}
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t}
    {ρ : Env Γ} {y : t.denote} (hy : y ∈ gsupp I A (wireEval (.caseSum e l r) ρ)) :
    (∃ x, e.eval ρ = .inl x ∧ y ∈ gsupp I A (wireEval l (.cons x ρ))) ∨
    (∃ x, e.eval ρ = .inr x ∧ y ∈ gsupp I A (wireEval r (.cons x ρ))) := by
  dsimp only [wireEval] at hy
  cases h : e.eval ρ with
  | inl x => rw [h] at hy; exact Or.inl ⟨x, rfl, hy⟩
  | inr x => rw [h] at hy; exact Or.inr ⟨x, rfl, hy⟩

private theorem eq_of_mem_gsupp_wireEval_ret {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {e : Expr O Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.ret e) ρ)) :
    y = e.eval ρ :=
  (mem_gsupp_pure_iff _ _).1 hy

private theorem mem_gsupp_wireEval_bind_query {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {g : I.Tag} {e : Expr O Γ (I.dom g)} {k : Comp O I (I.cod g :: Γ) t}
    {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind (.query g e) k) ρ)) :
    ∃ r, A g (e.eval ρ) r ∧ y ∈ gsupp I A (wireEval k (.cons r ρ)) := by
  obtain ⟨r, hr, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  exact ⟨r, gsupp_query_inr_subset _ g (e.eval ρ) hr, hyk⟩

private theorem mem_gsupp_wireEval_bind_ret {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {u t : Ty S₀}
    {e : Expr O Γ u} {k : Comp O I (u :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind (.ret e) k) ρ)) :
    y ∈ gsupp I A (wireEval k (.cons (e.eval ρ) ρ)) := by
  obtain ⟨x, hx, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  rwa [(mem_gsupp_pure_iff _ _).1 hx] at hyk

private theorem natToBits_len_le_of_lt_pow_local :
    ∀ (k m : ℕ), m < 2 ^ k → (_root_.MainSecurity.natToBits m).length ≤ k
  | 0, m, hm => by have : m = 0 := (by omega); subst this; simp [_root_.MainSecurity.natToBits]
  | _ + 1, 0, _ => by simp [_root_.MainSecurity.natToBits]
  | k + 1, n + 1, hm => by
      unfold _root_.MainSecurity.natToBits; simp only [List.length_cons]
      rw [Nat.pow_succ] at hm
      exact Nat.succ_le_succ (natToBits_len_le_of_lt_pow_local k ((n + 1) / 2) (by omega))

private theorem encode_nat_len_le_of_lt_190_local {i : ℕ} (hi : i < 2 ^ 190) :
    (BitCodec.encode i).length ≤ 382 := by
  have := natToBits_len_le_of_lt_pow_local 190 i hi; have := encode_nat_len_formula i; omega

private theorem reductionDsl_keyIndQdec_costed_keyIndQenc_local {S : Setup} {ℓ : ℕ}
    (q : KeyIndQuery S) :
    _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := X25519Pt)
      (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q) = q := by
  cases q with | testSession sid | revealSessionKey sid => cases sid <;> rfl | _ => rfl

private theorem reductionDsl_sidOfV_costed_sidV_local {S : Setup} {ℓ : ℕ}
    (s : SignalPqxdh.SessionId S) :
    _root_.ReductionDsl.sidOfV (ℓ := ℓ) (Pt := X25519Pt)
      (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) s) = s := by cases s <;> rfl

private theorem encode_bh_ki_len_le {S : Setup} {ℓ : ℕ} (q_ki : KeyIndQuery S)
    {gq : (BhCliGA S ℓ).Domain} (hgq : gq = .inl (.inl q_ki)) {n : ℕ}
    (hlen : (BitCodec.encode gq).length ≤ n) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki
      (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki))).length ≤ n := by
  subst hgq; dsimp only [bhAdapterToQ]
  rw [reductionDsl_keyIndQdec_costed_keyIndQenc_local]; exact hlen

private theorem encode_bh_ctl_len_le {S : Setup} {ℓ : ℕ} (cq : BHDRCtlQuery S)
    {gq : (BhCliGA S ℓ).Domain} (hgq : gq = .inl (.inr cq)) {n : ℕ}
    (hlen : (BitCodec.encode gq).length ≤ n) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ctl
      (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq)))).length ≤ n := by
  subst hgq; cases cq with | startDR s =>
    dsimp only [bhCtlUnStart, bhAdapterToQ]
    rw [reductionDsl_sidOfV_costed_sidV_local]; exact hlen

private theorem encode_opt_bv512_len_le_local (r : Option (BitVec 512)) :
    (BitCodec.encode r).length ≤ 513 := by
  cases r with
  | none => exact by decide
  | some bv =>
      change (true :: BitCodec.encode bv).length ≤ 513
      rw [List.length_cons, encode_bitVec_length]

private theorem encode_bh_tr_len_le {S : Setup} {ℓ : ℕ}
    (x : ((adapterCompileIfaceR S ℓ 64 (by decide)).dom (.inl (.inr (.inr .tr)))).denote)
    (hi : x.1 < 2 ^ 190) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .tr x)).length ≤ 8 * ℓ + 910 := by
  rcases x with ⟨i, p, m, r⟩; dsimp only at hi
  have hi_len := encode_nat_len_le_of_lt_190_local hi; have hm_len := encode_plain_length ℓ m
  have hr_len := encode_opt_bv512_len_le_local r
  have hp_len : (BitCodec.encode (_root_.ReductionDsl.boolToParty p)).length = 1 := by
    cases p <;> rfl
  change (true :: (BitCodec.encode i ++ (false :: false :: false :: false ::
    (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++
      (BitCodec.encode m ++ BitCodec.encode r))))).length ≤ _
  simp only [List.length_cons, List.length_append]; omega

private theorem encode_bh_ch_len_le {S : Setup} {ℓ : ℕ}
    (x : ((adapterCompileIfaceR S ℓ 64 (by decide)).dom (.inl (.inr (.inr .ch)))).denote)
    (hi : x.1 < 2 ^ 190) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ch x)).length ≤ 16 * ℓ + 910 := by
  rcases x with ⟨i, p, m0, m1, r⟩; dsimp only at hi
  have hi_len := encode_nat_len_le_of_lt_190_local hi; have hm0 := encode_plain_length ℓ m0
  have hm1 := encode_plain_length ℓ m1; have hr_len := encode_opt_bv512_len_le_local r
  have hp_len : (BitCodec.encode (_root_.ReductionDsl.boolToParty p)).length = 1 := by
    cases p <;> rfl
  change (true :: (BitCodec.encode i ++ (false :: false :: false :: true ::
    (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++
      (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r)))))).length ≤ _
  simp only [List.length_cons, List.length_append]; omega

private theorem encode_bh_dl_len_le {S : Setup} {ℓ n : ℕ} (i : ℕ) (p : Bool) (c' : Bytes)
    (hi : i < 2 ^ 190) (hc' : 9 * c'.length ≤ n + 2) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .dl (i, (p, c')))).length ≤ n + 391 := by
  have hi_len := encode_nat_len_le_of_lt_190_local hi
  have hp_len : (BitCodec.encode (_root_.ReductionDsl.boolToParty p)).length = 1 := by
    cases p <;> rfl
  change (true :: (BitCodec.encode i ++ (false :: false :: true ::
    (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++ BitCodec.encode c')))).length ≤ _
  simp only [List.length_cons, List.length_append, encode_bytes_length]; omega

private theorem encode_bh_ij_len_le {S : Setup} {ℓ n : ℕ} (i : ℕ) (p : Bool) (c' : Bytes)
    (hi : i < 2 ^ 190) (hc' : 9 * c'.length ≤ n + 2) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ij (i, (p, c')))).length ≤ n + 391 := by
  have hi_len := encode_nat_len_le_of_lt_190_local hi
  have hp_len : (BitCodec.encode (_root_.ReductionDsl.boolToParty p)).length = 1 := by
    cases p <;> rfl
  change (true :: (BitCodec.encode i ++ (false :: true ::
    (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++ BitCodec.encode c')))).length ≤ _
  simp only [List.length_cons, List.length_append, encode_bytes_length]; omega

private theorem encode_bh_cr_len_le {S : Setup} {ℓ : ℕ} (i : ℕ) (p : Bool) (hi : i < 2 ^ 190) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .cr (i, p))).length ≤ 386 := by
  have hi_len := encode_nat_len_le_of_lt_190_local hi
  have hp_len : (BitCodec.encode (_root_.ReductionDsl.boolToParty p)).length = 1 := by
    cases p <;> rfl
  change (true :: (BitCodec.encode i ++
    (true :: BitCodec.encode (_root_.ReductionDsl.boolToParty p)))).length ≤ _
  simp only [List.length_cons, List.length_append]; omega

end WireStepLocalHelpers

/-! ## §1. Query-Fit & `.ki` Query-Fit on `cliDslBA_hop1Keygen` -/

section QueryFitKeygen

private def AllQueriesP {ι : Type} {G : OracleSpec ι} (P : G.Domain → Prop) {α : Type}
    (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t => P t ∧ ∀ u, r u)
    oa

private theorem allQueriesP_pure {ι : Type} {G : OracleSpec ι} (P : G.Domain → Prop) {α : Type}
    (x : α) : AllQueriesP P (pure x : OracleComp (unifSpec + G) α) := trivial

private theorem allQueriesP_query_inl {ι : Type} {G : OracleSpec ι} (P : G.Domain → Prop)
    (u : unifSpec.Domain) :
    AllQueriesP P (liftM ((unifSpec + G).query (.inl u)) : OracleComp (unifSpec + G) _) :=
  fun _ => trivial

private theorem allQueriesP_query_inr {ι : Type} {G : OracleSpec ι} (P : G.Domain → Prop)
    (t : G.Domain) (ht : P t) :
    AllQueriesP P (liftM ((unifSpec + G).query (.inr t)) : OracleComp (unifSpec + G) _) :=
  ⟨ht, fun _ => trivial⟩

private theorem allQueriesP_bind {ι : Type} {G : OracleSpec ι} {P : G.Domain → Prop}
    {α β : Type} {oa : OracleComp (unifSpec + G) α} {f : α → OracleComp (unifSpec + G) β}
    (hoa : AllQueriesP P oa) (hf : ∀ a, AllQueriesP P (f a)) :
    AllQueriesP P (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hf a
  | query_bind q mx ih =>
    rw [bind_assoc]
    cases q with
    | inl _ => exact fun v => ih v (hoa v)
    | inr _ => exact ⟨hoa.1, fun v => ih v (hoa.2 v)⟩

private theorem allQueriesP_map {ι : Type} {G : OracleSpec ι} {P : G.Domain → Prop}
    {α β : Type} (f : α → β) {oa : OracleComp (unifSpec + G) α}
    (hoa : AllQueriesP P oa) : AllQueriesP P (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact allQueriesP_bind hoa fun a => allQueriesP_pure P (f a)

private theorem allQueriesP_mono {ι : Type} {G : OracleSpec ι} {P Q : G.Domain → Prop}
    (hPQ : ∀ t, P t → Q t) {α : Type} {oa : OracleComp (unifSpec + G) α}
    (hoa : AllQueriesP P oa) : AllQueriesP Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
    cases q with
    | inl _ => exact fun v => ih v (hoa v)
    | inr t => exact ⟨hPQ t hoa.1, fun v => ih v (hoa.2 v)⟩

private theorem allQueriesP_simulateQ_stateT {ι₁ ι₂ σ α : Type}
    {G₁ : OracleSpec ι₁} {G₂ : OracleSpec ι₂}
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    {impl : QueryImpl (unifSpec + G₁) (StateT σ (OracleComp (unifSpec + G₂)))}
    (hinl : ∀ u s, AllQueriesP P₂ ((impl (.inl u)).run s))
    (hinr : ∀ t s, P₁ t → AllQueriesP P₂ ((impl (.inr t)).run s))
    {oa : OracleComp (unifSpec + G₁) α} (hoa : AllQueriesP P₁ oa) (s : σ) :
    AllQueriesP P₂ ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => exact allQueriesP_pure P₂ _
  | query_bind q mx ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    cases q with
    | inl u => exact allQueriesP_bind (hinl u s) fun z => ih z.1 (hoa z.1) z.2
    | inr t => exact allQueriesP_bind (hinr t s hoa.1) fun z => ih z.1 (hoa.2 z.1) z.2

private theorem allQueriesP_simulateQ_coins {ι : Type} {G : OracleSpec ι} (P : G.Domain → Prop)
    {α : Type} (p : ProbComp α) :
    AllQueriesP (G := G) P
      (simulateQ (QueryImpl.ofLift (unifSpec) (OracleComp (unifSpec + G))) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind u _ ih =>
    rw [simulateQ_query_bind]
    exact fun r => ih r

private theorem allQueriesP_comp_ret {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) :
    AllQueriesP (G := G) P ((Comp.ret (I := I) e).eval ρ) :=
  allQueriesP_pure P _

private theorem allQueriesP_comp_bind {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {t u : Ty S₀}
    {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ}
    (hc : AllQueriesP (G := G) P (c.eval ρ))
    (hk : ∀ x, AllQueriesP (G := G) P (k.eval (.cons x ρ))) :
    AllQueriesP (G := G) P ((Comp.bind c k).eval ρ) :=
  allQueriesP_bind hc hk

private theorem allQueriesP_comp_bind_ret_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {t u : Ty S₀}
    {e : Expr O Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {v : t.denote}
    (hv : e.eval ρ = v) (hk : AllQueriesP (G := G) P (k.eval (.cons v ρ))) :
    AllQueriesP (G := G) P ((Comp.bind (.ret e) k).eval ρ) := by
  dsimp only [Comp.eval]; rw [pure_bind, hv]; exact hk

private theorem allQueriesP_comp_ite {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hc : b.eval ρ = true → AllQueriesP (G := G) P (c.eval ρ))
    (hd : b.eval ρ = false → AllQueriesP (G := G) P (d.eval ρ)) :
    AllQueriesP (G := G) P ((Comp.ite b c d).eval ρ) := by
  dsimp only [Comp.eval]
  cases hb : b.eval ρ
  · exact hd hb
  · exact hc hb

private theorem allQueriesP_comp_caseOpt {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {u t : Ty S₀}
    {e : Expr O Γ (.opt u)} {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (hn : AllQueriesP (G := G) P (n.eval ρ))
    (hs : ∀ x, e.eval ρ = some x → AllQueriesP (G := G) P (s.eval (.cons x ρ))) :
    AllQueriesP (G := G) P ((Comp.caseOpt e n s).eval ρ) := by
  dsimp only [Comp.eval]
  cases he : e.eval ρ with
  | none => exact hn
  | some x => exact hs x he

private theorem allQueriesP_comp_caseSum_inl {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀}
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t}
    {ρ : Env Γ} {x : u₁.denote} (he : e.eval ρ = .inl x)
    (hl : AllQueriesP (G := G) P (l.eval (.cons x ρ))) :
    AllQueriesP (G := G) P ((Comp.caseSum e l r).eval ρ) := by
  dsimp only [Comp.eval]; rw [he]; exact hl

private theorem allQueriesP_comp_caseSum_inr {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀}
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t}
    {ρ : Env Γ} {y : u₂.denote} (he : e.eval ρ = .inr y)
    (hr : AllQueriesP (G := G) P (r.eval (.cons y ρ))) :
    AllQueriesP (G := G) P ((Comp.caseSum e l r).eval ρ) := by
  dsimp only [Comp.eval]; rw [he]; exact hr

private theorem allQueriesP_comp_caseSum_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀}
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t}
    {ρ : Env Γ}
    (hl : ∀ x, e.eval ρ = .inl x → AllQueriesP (G := G) P (l.eval (.cons x ρ)))
    (hr : ∀ y, e.eval ρ = .inr y → AllQueriesP (G := G) P (r.eval (.cons y ρ))) :
    AllQueriesP (G := G) P ((Comp.caseSum e l r).eval ρ) := by
  dsimp only [Comp.eval]
  cases he : e.eval ρ with
  | inl x => exact hl x he
  | inr y => exact hr y he

private theorem allQueriesP_map_liftM_query {ι : Type} {G : OracleSpec ι}
    {P : G.Domain → Prop} {α : Type} :
    ∀ (z : (unifSpec + G).Domain) (f : (unifSpec + G).Range z → α) {q : G.Domain},
      z = .inr q → P q →
      AllQueriesP (G := G) P (f <$> (liftM ((unifSpec + G).query z) : OracleComp (unifSpec + G) _))
  | _, f, _, rfl, hP => allQueriesP_map f (allQueriesP_query_inr P _ hP)

private theorem allQueriesP_comp_query {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {g : I.Tag} {e : Expr O Γ (I.dom g)} {ρ : Env Γ}
    {q : G.Domain} (hq : I.enc g (e.eval ρ) = .inr q) (hP : P q) :
    AllQueriesP (G := G) P ((Comp.query (I := I) g e).eval ρ) :=
  allQueriesP_map_liftM_query (I.enc g (e.eval ρ)) (I.dec g (e.eval ρ)) hq hP

private theorem allQueriesP_comp_sample_e2e {S : Setup} {ℓ : ℕ} {P : (BhG S ℓ).Domain → Prop}
    {Γ : List (Ty (e2eSig ℓ))} {s : (e2eBhAdapterIface S ℓ).smp.Samp}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2eBhAdapterIface S ℓ).smp.sDom s)}
    {ρ : Env Γ} :
    AllQueriesP (G := BhG S ℓ) P
      ((Comp.sample (I := e2eBhAdapterIface S ℓ) s e).eval ρ) := by
  dsimp only [Comp.eval]
  have hAux : ∀ {α : Type} (p : ProbComp α),
      AllQueriesP (G := BhG S ℓ) P
        (simulateQ (fun u => (e2eBhAdapterIface S ℓ).fwdU u) p) := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind u _ ih =>
      rw [simulateQ_query_bind]
      exact fun r => ih r
  exact hAux _

private theorem encode_uint32_len (x : UInt32) : (BitCodec.encode x).length = 32 := by
  change (BitCodec.encode x.toBitVec).length = 32
  exact encode_bitVec_length x.toBitVec

private theorem encode_listUInt8_length (xs : List UInt8) :
    (BitCodec.encode xs).length = 9 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change (true :: (BitCodec.encode b.toBitVec ++ BitCodec.encode bs)).length = _
    simp only [List.length_cons, List.length_append, encode_bitVec_length, ih]
    omega

private theorem encode_shiftBundleDownPure_len (b : PreKeyBundleInput) :
    (BitCodec.encode (shiftBundleDownPure b)).length = (BitCodec.encode b).length := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  dsimp only [shiftBundleDownPure]
  have hOpk : (BitCodec.encode (opkB?.map fun (id, pk) => (id - 1, pk))).length =
      (BitCodec.encode opkB?).length := by
    cases opkB? with
    | none => rfl
    | some p =>
      rcases p with ⟨id, pk⟩
      change (true :: (BitCodec.encode (id - 1) ++ BitCodec.encode pk)).length =
        (true :: (BitCodec.encode id ++ BitCodec.encode pk)).length
      simp only [List.length_cons, List.length_append, encode_uint32_len]
  change (BitCodec.encode ikB ++ BitCodec.encode (spkId - 1) ++ BitCodec.encode spkB ++
      BitCodec.encode spkSig ++ BitCodec.encode (opkB?.map fun (id, pk) => (id - 1, pk)) ++
      BitCodec.encode (pqspkId - 1) ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length =
    (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++
      BitCodec.encode spkSig ++ BitCodec.encode opkB? ++
      BitCodec.encode pqspkId ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length
  simp only [List.length_append, encode_uint32_len, hOpk]

private theorem encode_shiftHdrDownPure_len (h : HandshakeHdr) :
    (BitCodec.encode (shiftHdrDownPure h)).length = (BitCodec.encode h).length := by
  rcases h with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  dsimp only [shiftHdrDownPure]
  have hOpk : (BitCodec.encode (opkId?.map (· - 1))).length = (BitCodec.encode opkId?).length := by
    cases opkId? with
    | none => rfl
    | some id =>
      change (true :: BitCodec.encode (id - 1)).length = (true :: BitCodec.encode id).length
      simp only [List.length_cons, encode_uint32_len]
  change (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode (spkId - 1) ++
      BitCodec.encode (opkId?.map (· - 1)) ++ BitCodec.encode (pqspkId - 1) ++
      BitCodec.encode kemCt).length =
    (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode spkId ++
      BitCodec.encode opkId? ++ BitCodec.encode pqspkId ++ BitCodec.encode kemCt).length
  simp only [List.length_append, encode_uint32_len, hOpk]

private theorem encode_translateKeyIndQDownPure_len {S : Setup} (kq : KeyIndQuery S) :
    (BitCodec.encode (translateKeyIndQDownPure kq)).length = (BitCodec.encode kq).length := by
  cases kq with
  | initiateOPK u i b =>
    change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode (shiftBundleDownPure b)).length =
      (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode b).length
    simp only [List.length_append, encode_shiftBundleDownPure_len]
  | initiateNoOPK u i b =>
    change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode (shiftBundleDownPure b)).length =
      (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode b).length
    simp only [List.length_append, encode_shiftBundleDownPure_len]
  | acceptOPK k j o h =>
    change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode o ++ BitCodec.encode (shiftHdrDownPure h)).length =
      (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode o ++ BitCodec.encode h).length
    simp only [List.length_append, encode_shiftHdrDownPure_len]
  | acceptNoOPK k j l h =>
    change (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode l ++ BitCodec.encode (shiftHdrDownPure h)).length =
      (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode l ++ BitCodec.encode h).length
    simp only [List.length_append, encode_shiftHdrDownPure_len]
  | _ => rfl

private theorem eval_shiftBundleDownExpr_local {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.bundleT) (ρ : Env Γ)
    (b : PreKeyBundleInput)
    (he : e.eval ρ =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.bundleV (ℓ := ℓ) b) :
    (shiftBundleDownExpr e).eval ρ =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.bundleV (ℓ := ℓ)
        (shiftBundleDownPure b) := by
  unfold shiftBundleDownExpr shiftBundleDownPure
  cases b with
  | mk ikB spkId spkB spkSig opkB? pqspkId pqspkB pqspkSig =>
    cases opkB? with
    | none =>
      dsimp only [Expr.eval, Expr.v0, Env.get]; rw [he]; rfl
    | some p =>
      rcases p with ⟨id, pk⟩
      dsimp only [Expr.eval, Expr.v0, Env.get]; rw [he]; rfl

private theorem eval_shiftHdrDownExpr_local {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.hdrT) (ρ : Env Γ)
    (h : HandshakeHdr)
    (he : e.eval ρ =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrV (ℓ := ℓ) h) :
    (shiftHdrDownExpr e).eval ρ =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrV (ℓ := ℓ)
        (shiftHdrDownPure h) := by
  unfold shiftHdrDownExpr shiftHdrDownPure
  cases h with
  | mk ikAPk ekAPk spkId opkId? pqspkId kemCt =>
    cases opkId? with
    | none =>
      dsimp only [Expr.eval, Expr.v0, Env.get]; rw [he]; rfl
    | some id =>
      dsimp only [Expr.eval, Expr.v0, Env.get]; rw [he]; rfl

private theorem eval_translateKeyIndQDownExpr_local {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)) (ρ : Env Γ)
    (kq : KeyIndQuery S)
    (he : e.eval ρ = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) kq) :
    CryptoVerification.E2E.Costed.keyIndQdec (ℓ := ℓ) ((translateKeyIndQDownExpr e).eval ρ) =
      translateKeyIndQDownPure kq := by
  cases kq with
  | initPrin u => unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl
  | corruptIK u => unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl
  | genSPK u j => unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl
  | genOPK u j o => unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl
  | initiateOPK u i b =>
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    simp only [CryptoVerification.E2E.Costed.keyIndQenc, Expr.eval, Expr.v0, Env.get]
    rw [eval_shiftBundleDownExpr_local (b := b) _ _ rfl]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc
      (.initiateOPK u i (shiftBundleDownPure b))
  | initiateNoOPK u i b =>
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    simp only [CryptoVerification.E2E.Costed.keyIndQenc, Expr.eval, Expr.v0, Env.get]
    rw [eval_shiftBundleDownExpr_local (b := b) _ _ rfl]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc
      (.initiateNoOPK u i (shiftBundleDownPure b))
  | acceptOPK k j o h =>
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    simp only [CryptoVerification.E2E.Costed.keyIndQenc, Expr.eval, Expr.v0, Env.get]
    rw [eval_shiftHdrDownExpr_local (h := h) _ _ rfl]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc
      (.acceptOPK k j o (shiftHdrDownPure h))
  | acceptNoOPK k j l h =>
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    simp only [CryptoVerification.E2E.Costed.keyIndQenc, Expr.eval, Expr.v0, Env.get]
    rw [eval_shiftHdrDownExpr_local (h := h) _ _ rfl]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc
      (.acceptNoOPK k j l (shiftHdrDownPure h))
  | testSession sid =>
    have hval : (translateKeyIndQDownExpr e).eval ρ =
        CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) (.testSession sid) := by
      unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl
    rw [hval]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc (.testSession sid)
  | roQuery sec => unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl
  | revealDhSecrets => unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl
  | revealSessionKey sid =>
    have hval : (translateKeyIndQDownExpr e).eval ρ =
        CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) (.revealSessionKey sid) := by
      unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl
    rw [hval]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc (.revealSessionKey sid)
  | registerKey sk => unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl
  | revealSpkSk u j => unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl

private theorem encode_party_len (p : Party) : (BitCodec.encode p).length = 1 := by
  cases p <;> rfl

private theorem encode_sm_dl_len {S : Setup} {St : Type} {ℓ : ℕ}
    (idx : ℕ) (p : Party) (c : Bytes) :
    (BitCodec.encode
      (Sum.inr (idx, (Sum.inl (Sum.inl (Sum.inr (p, c))) :
        (CryptoGames.SM.spec St (Plain ℓ) (BitVec 512) Bytes).Domain)) :
        (SignalPqxdh.keyIndSpec S + CryptoVerification.E2E.Costed.e2eCtlSpec (BHDRCtlQuery S) +
          CryptoVerification.E2E.Costed.e2eDrSpec St ℓ).Domain)).length =
      1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) := by
  have hp := encode_party_len p
  have hc := encode_bytes_length c
  change (true :: (BitCodec.encode idx ++
    (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)))).length = _
  simp only [List.length_cons, List.length_append, hp, hc]; omega

private theorem encode_sm_ij_len {S : Setup} {St : Type} {ℓ : ℕ}
    (idx : ℕ) (p : Party) (c : Bytes) :
    (BitCodec.encode
      (Sum.inr (idx, (Sum.inl (Sum.inr (p, c)) :
        (CryptoGames.SM.spec St (Plain ℓ) (BitVec 512) Bytes).Domain)) :
        (SignalPqxdh.keyIndSpec S + CryptoVerification.E2E.Costed.e2eCtlSpec (BHDRCtlQuery S) +
          CryptoVerification.E2E.Costed.e2eDrSpec St ℓ).Domain)).length =
      1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) := by
  have hp := encode_party_len p
  have hc := encode_bytes_length c
  change (true :: (BitCodec.encode idx ++
    (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)))).length = _
  simp only [List.length_cons, List.length_append, hp, hc]; omega

/-- Joint target-query invariant of `cliAdapterHop1KeygenHandle`:
`(n + 18 * ℓ + 25000)`-bit total length (covers both `wrapWhisperWire` `+1` byte and
`wrapPreKeyWire` `≤ 2 * ℓ + 2688` bytes on Bob's `.dl` PreKeySignalMessage rewrite),
`n`-bit `.ki` payload length, and `i < qStart` on every `.sm (i, sq)` query. -/
private def Hop1KeygenTgtOK (S : Setup) (ℓ n qStart : ℕ) (q : (BhG S ℓ).Domain) : Prop :=
  (BitCodec.encode q).length ≤ n + 18 * ℓ + 25000 ∧
  (match q with | .inl (.inl kq) => (BitCodec.encode kq).length ≤ n | _ => True) ∧
  (match q with | .inr ⟨i, _⟩ => i < qStart | _ => True)

private theorem hop1KeygenTgtOK_dl {S : Setup} {ℓ n qStart : ℕ} (idx : ℕ) (hIdxLt : idx < qStart)
    (bP : Bool) (c c' : Bytes)
    (hBase : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1)
    (hc' : c'.length ≤ c.length + 1) :
    Hop1KeygenTgtOK S ℓ n qStart (.inr (idx, .inl (.inl (.inr (boolToParty bP, c'))))) := by
  refine ⟨?_, trivial, hIdxLt⟩
  have hlen := encode_sm_dl_len (S := S) (St := GhostState Bytes) (ℓ := ℓ) idx (boolToParty bP) c'
  rw [hlen]; omega

private theorem hop1KeygenTgtOK_dl_wrapPreKey {S : Setup} {ℓ n qStart : ℕ} (idx : ℕ)
    (hIdxLt : idx < qStart) (bP : Bool) (c' : Bytes)
    (hIdxLen : (BitCodec.encode idx).length ≤ n)
    (hc' : c'.length ≤ 2 * ℓ + 2688) :
    Hop1KeygenTgtOK S ℓ n qStart (.inr (idx, .inl (.inl (.inr (boolToParty bP, c'))))) := by
  refine ⟨?_, trivial, hIdxLt⟩
  have hlen := encode_sm_dl_len (S := S) (St := GhostState Bytes) (ℓ := ℓ) idx (boolToParty bP) c'
  rw [hlen]; omega

private theorem hop1KeygenTgtOK_ij {S : Setup} {ℓ n qStart : ℕ} (idx : ℕ) (hIdxLt : idx < qStart)
    (bP : Bool) (c c' : Bytes)
    (hBase : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n)
    (hc' : c'.length ≤ c.length + 1) :
    Hop1KeygenTgtOK S ℓ n qStart (.inr (idx, .inl (.inr (boolToParty bP, c')))) := by
  refine ⟨?_, trivial, hIdxLt⟩
  have hlen := encode_sm_ij_len (S := S) (St := GhostState Bytes) (ℓ := ℓ) idx (boolToParty bP) c'
  rw [hlen]; omega

private theorem allQueriesP_hop1Keygen_dl {S : Setup} {ℓ n qStart : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ ((e2eBhAdapterIface S ℓ).dom .dl))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes)
    (hIdx : (e.eval ρ).1 = idx)
    (hBase : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1)
    (hc' : (e.eval ρ).2.2.length ≤ c.length + 1) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliQuery (S := S) (ℓ := ℓ) .dl e).eval ρ) :=
  allQueriesP_comp_query
    (q := .inr (idx, .inl (.inl (.inr (boolToParty (e.eval ρ).2.1, (e.eval ρ).2.2)))))
    (by dsimp only [e2eBhAdapterIface, e2eAdapterIface]; rw [hIdx])
    (hop1KeygenTgtOK_dl idx hIdxLt (e.eval ρ).2.1 c (e.eval ρ).2.2 hBase hc')

private theorem allQueriesP_hop1Keygen_dl_wrapPreKey {S : Setup} {ℓ n qStart : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ ((e2eBhAdapterIface S ℓ).dom .dl))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart)
    (hIdx : (e.eval ρ).1 = idx)
    (hIdxLen : (BitCodec.encode idx).length ≤ n)
    (hc' : (e.eval ρ).2.2.length ≤ 2 * ℓ + 2688) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliQuery (S := S) (ℓ := ℓ) .dl e).eval ρ) :=
  allQueriesP_comp_query
    (q := .inr (idx, .inl (.inl (.inr (boolToParty (e.eval ρ).2.1, (e.eval ρ).2.2)))))
    (by dsimp only [e2eBhAdapterIface, e2eAdapterIface]; rw [hIdx])
    (hop1KeygenTgtOK_dl_wrapPreKey idx hIdxLt (e.eval ρ).2.1 (e.eval ρ).2.2 hIdxLen hc')

private theorem allQueriesP_hop1Keygen_ij {S : Setup} {ℓ n qStart : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ ((e2eBhAdapterIface S ℓ).dom .ij))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes)
    (hIdx : (e.eval ρ).1 = idx)
    (hBase : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n)
    (hc' : (e.eval ρ).2.2.length ≤ c.length + 1) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliQuery (S := S) (ℓ := ℓ) .ij e).eval ρ) :=
  allQueriesP_comp_query
    (q := .inr (idx, .inl (.inr (boolToParty (e.eval ρ).2.1, (e.eval ρ).2.2))))
    (by dsimp only [e2eBhAdapterIface, e2eAdapterIface]; rw [hIdx])
    (hop1KeygenTgtOK_ij idx hIdxLt (e.eval ρ).2.1 c (e.eval ρ).2.2 hBase hc')

private theorem cliAdapterDlArmKeygen_hop1TgtOK {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart) (p : Party)
    (c : Bytes) (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseDl : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT).eval
        (.cons (partyToBool p, c)
          (.cons (.inl (partyToBool p, c))
            (.cons (.inr (.inl (partyToBool p, c)))
              (.cons (idx, .inr (.inr (.inl (partyToBool p, c))))
                (.cons s (.cons qVal .nil))))))) := by
  have hIdxLen : (BitCodec.encode idx).length ≤ n := by omega
  unfold cliAdapterDlArmKeygen
  refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_)
  · refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ => ?_
    refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ => ?_
    refine allQueriesP_comp_caseOpt ?_ ?_
    · refine allQueriesP_comp_caseOpt ?_ ?_
      · refine allQueriesP_comp_bind
          (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
            (by simp only [Expr.eval, Expr.v5, Env.get]) hBaseIj
            (by
              simp only [Expr.eval, Expr.v2, adapterPureOp, e2eAdapterOps,
                Ops.sum, Sum.elim, Env.get]
              exact wrapWhisperWire_length_le c))
          fun _ => allQueriesP_comp_ret _ _
      · intro body hs1
        have hbody : body.length ≤ c.length := splitWhisperWire_length_le c body hs1
        refine allQueriesP_comp_caseOpt ?_ ?_
        · refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_)
          · refine allQueriesP_comp_bind
              (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
                (by simp only [Expr.eval, Expr.v6, Env.get]) hBaseIj
                (by
                  simp only [Expr.eval, Expr.v0, adapterPureOp, e2eAdapterOps,
                    Ops.sum, Sum.elim, Env.get]
                  exact (wrapWhisperWire_length_le body).trans (by omega)))
              fun _ => allQueriesP_comp_ret _ _
          · refine allQueriesP_comp_bind
              (allQueriesP_hop1Keygen_dl _ _ idx hIdxLt c
                (by simp only [Expr.eval, Expr.v6, Env.get]) hBaseDl
                (by simp only [Expr.eval, Expr.v0, Env.get]; omega))
              fun _ => allQueriesP_comp_ret _ _
        · intro _ _
          refine allQueriesP_comp_bind
            (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
              (by simp only [Expr.eval, Env.get]) hBaseIj
              (by simp only [Expr.eval, Expr.v4, Env.get]; omega))
            fun _ => allQueriesP_comp_ret _ _
    · intro parsed hp1
      have hinner : parsed.2.2.length ≤ c.length := (parsePreKeyWire_out_props c parsed hp1).2
      refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_)
      · refine allQueriesP_comp_bind
          (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
            (by simp only [Expr.eval, Expr.v6, Env.get]) hBaseIj
            (by
              simp only [Expr.eval, Expr.v0, adapterPureOp, e2eAdapterOps,
                Ops.sum, Sum.elim, Env.get]
              exact (wrapWhisperWire_length_le parsed.2.2).trans (by omega)))
          fun _ => allQueriesP_comp_ret _ _
      · refine allQueriesP_comp_caseOpt ?_ ?_
        · refine allQueriesP_comp_bind
            (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
              (by simp only [Expr.eval, Expr.v6, Env.get]) hBaseIj
              (by
                simp only [Expr.eval, Expr.v3, adapterPureOp, e2eAdapterOps,
                  Ops.sum, Sum.elim, Env.get]
                exact wrapWhisperWire_length_le c))
            fun _ => allQueriesP_comp_ret _ _
        · intro inner' _
          refine allQueriesP_comp_bind_ret_eq (v := idx)
            (by simp only [Expr.eval, Env.get]) ?_
          refine allQueriesP_comp_bind_ret_eq (v := parsed.1)
            (by simp only [Expr.eval, Expr.v2, Env.get]) ?_
          refine allQueriesP_comp_bind
            (allQueriesP_hop1Keygen_dl_wrapPreKey _ _ idx hIdxLt
              (by simp only [Expr.eval, Expr.v1, Env.get]) hIdxLen
              (by
                dsimp only [Expr.eval, Expr.rename, adapterPureOp, e2eAdapterOps,
                  Ops.sum, Sum.elim, Env.get]
                exact wrapPreKeyWire_length_le (ℓ := ℓ) (_, (_, _))))
            fun _ => allQueriesP_comp_ret _ _
  · refine allQueriesP_comp_caseOpt ?_ ?_
    · refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => allQueriesP_comp_ret _ _)
      refine allQueriesP_comp_bind
        (allQueriesP_hop1Keygen_dl _ _ idx hIdxLt c
          (by simp only [Expr.eval, Expr.v3, Env.get]) hBaseDl
          (by simp only [Expr.eval, Expr.v0, Env.get]; omega))
        fun _ => allQueriesP_comp_ret _ _
    · intro body hs1
      have hbody : body.length ≤ c.length := splitWhisperWire_length_le c body hs1
      refine allQueriesP_comp_ite (fun _ => allQueriesP_comp_ret _ _) (fun _ => ?_)
      refine allQueriesP_comp_bind_ret_eq (v := idx)
        (by simp only [Expr.eval, Expr.v4, Env.get]) ?_
      refine allQueriesP_comp_bind
        (allQueriesP_hop1Keygen_dl _ _ idx hIdxLt c
          (by simp only [Expr.eval, Expr.v0, Env.get]) hBaseDl
          (by simp only [Expr.eval, Expr.v1, Env.get]; omega))
        fun _ => allQueriesP_comp_ret _ _

private theorem cliAdapterIjArmKeygen_bob_hop1TgtOK {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart)
    (c : Bytes) (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT).eval
        (.cons (true, c)
          (.cons (.inl (true, c))
            (.cons (.inr (.inl (true, c)))
              (.cons (.inr (.inr (.inl (true, c))))
                (.cons (idx, .inr (.inr (.inr (.inl (true, c)))))
                  (.cons s (.cons qVal .nil)))))))) := by
  unfold cliAdapterIjArmKeygen
  refine allQueriesP_comp_ite (fun _ => ?_) (fun hF => by
    dsimp only [Expr.eval, Expr.v0, env_get_zero] at hF; cases hF)
  refine allQueriesP_comp_caseOpt ?_ ?_
  · refine allQueriesP_comp_caseOpt ?_ ?_
    · refine allQueriesP_comp_bind
        (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
          (by simp only [Expr.eval, Expr.v4, Env.get]) hBaseIj
          (by
            simp only [Expr.eval, Expr.v0, adapterPureOp, e2eAdapterOps,
              Ops.sum, Sum.elim, Env.get]
            exact wrapWhisperWire_length_le c))
        fun _ => allQueriesP_comp_ret _ _
    · intro _ _
      refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_)
      · refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun inst _ => ?_
        refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ => ?_
        refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_)
        · refine allQueriesP_comp_bind
            (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
              (by simp only [Expr.eval, Env.get]) hBaseIj
              (by
                simp only [Expr.eval, Expr.v3, adapterPureOp, e2eAdapterOps,
                  Ops.sum, Sum.elim, Env.get]
                exact wrapWhisperWire_length_le c))
            fun _ => allQueriesP_comp_ret _ _
        · refine allQueriesP_comp_caseOpt ?_ ?_
          · refine allQueriesP_comp_bind
              (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
                (by simp only [Expr.eval, Env.get]) hBaseIj
                (by
                  simp only [Expr.eval, Expr.v3, adapterPureOp, e2eAdapterOps,
                    Ops.sum, Sum.elim, Env.get]
                  exact wrapWhisperWire_length_le c))
              fun _ => allQueriesP_comp_ret _ _
          · intro inner' hPib
            have hInLe : inner'.length ≤ c.length := by
              have hPib' : (e2ePureOps ℓ).eval .partneredInnerBytes
                  (true, (inst.1.1, (inst.1.2.2.2, c))) = some inner' := hPib
              exact partneredInnerBytes_length_le (ℓ := ℓ) _ inner' hPib'
            refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_)
            · refine allQueriesP_comp_bind
                (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
                  (by simp only [Expr.eval, Env.get]) hBaseIj
                  (by
                    simp only [Expr.eval, Expr.v4, adapterPureOp, e2eAdapterOps,
                      Ops.sum, Sum.elim, Env.get]
                    exact wrapWhisperWire_length_le c))
                fun _ => allQueriesP_comp_ret _ _
            · refine allQueriesP_comp_caseOpt ?_ ?_
              · refine allQueriesP_comp_bind
                  (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
                    (by simp only [Expr.eval, Env.get]) hBaseIj
                    (by simp only [Expr.eval, Expr.v0, Env.get]; omega))
                  fun _ => allQueriesP_comp_ret _ _
              · intro _ _
                refine allQueriesP_comp_bind
                  (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
                    (by simp only [Expr.eval, Env.get]) hBaseIj
                    (by
                      simp only [Expr.eval, Expr.v1, adapterPureOp, e2eAdapterOps,
                        Ops.sum, Sum.elim, Env.get]
                      exact (wrapWhisperWire_length_le inner').trans (by omega)))
                  fun _ => allQueriesP_comp_ret _ _
      · refine allQueriesP_comp_bind
          (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
            (by simp only [Expr.eval, Expr.v5, Env.get]) hBaseIj
            (by
              simp only [Expr.eval, Expr.v1, adapterPureOp, e2eAdapterOps,
                Ops.sum, Sum.elim, Env.get]
              exact wrapWhisperWire_length_le c))
          fun _ => allQueriesP_comp_ret _ _
  · intro body hs1
    have hbody : body.length ≤ c.length := splitWhisperWire_length_le c body hs1
    refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_)
    · refine allQueriesP_comp_caseOpt ?_ ?_
      · refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_)
        · refine allQueriesP_comp_bind
            (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
              (by simp only [Expr.eval, Expr.v5, Env.get]) hBaseIj
              (by
                simp only [Expr.eval, Expr.v1, adapterPureOp, e2eAdapterOps,
                  Ops.sum, Sum.elim, Env.get]
                exact wrapWhisperWire_length_le c))
            fun _ => allQueriesP_comp_ret _ _
        · refine allQueriesP_comp_bind
            (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
              (by simp only [Expr.eval, Expr.v5, Env.get]) hBaseIj
              (by simp only [Expr.eval, Expr.v0, Env.get]; omega))
            fun _ => allQueriesP_comp_ret _ _
      · intro _ _
        refine allQueriesP_comp_bind
          (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
            (by simp only [Expr.eval, Expr.v6, Env.get]) hBaseIj
            (by
              simp only [Expr.eval, Expr.v1, adapterPureOp, e2eAdapterOps,
                Ops.sum, Sum.elim, Env.get]
              exact (wrapWhisperWire_length_le body).trans (by omega)))
          fun _ => allQueriesP_comp_ret _ _
    · refine allQueriesP_comp_bind
        (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
          (by simp only [Expr.eval, Expr.v5, Env.get]) hBaseIj
          (by
            simp only [Expr.eval, Expr.v1, adapterPureOp, e2eAdapterOps,
              Ops.sum, Sum.elim, Env.get]
            exact wrapWhisperWire_length_le c))
        fun _ => allQueriesP_comp_ret _ _

private theorem cliAdapterIjArmKeygen_alice_hop1TgtOK {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart)
    (c : Bytes) (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT).eval
        (.cons (false, c)
          (.cons (.inl (false, c))
            (.cons (.inr (.inl (false, c)))
              (.cons (.inr (.inr (.inl (false, c))))
                (.cons (idx, .inr (.inr (.inr (.inl (false, c)))))
                  (.cons s (.cons qVal .nil)))))))) := by
  unfold cliAdapterIjArmKeygen
  refine allQueriesP_comp_ite (fun hT => by
    dsimp only [Expr.eval, Expr.v0, env_get_zero] at hT; cases hT) (fun _ => ?_)
  refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) ?_
  intro body hs1
  have hbody : body.length ≤ c.length := splitWhisperWire_length_le c body hs1
  refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => allQueriesP_comp_ret _ _)
  refine allQueriesP_comp_caseOpt ?_ ?_
  · refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_)
    · refine allQueriesP_comp_bind
        (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
          (by simp only [Expr.eval, Expr.v5, Env.get]) hBaseIj
          (by
            simp only [Expr.eval, Expr.v1, adapterPureOp, e2eAdapterOps,
              Ops.sum, Sum.elim, Env.get]
            exact wrapWhisperWire_length_le c))
        fun _ => allQueriesP_comp_ret _ _
    · refine allQueriesP_comp_bind_ret_eq (v := idx)
        (by simp only [Expr.eval, Expr.v5, Env.get]) ?_
      refine allQueriesP_comp_bind
        (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
          (by simp only [Expr.eval, Expr.v0, Env.get]) hBaseIj
          (by simp only [Expr.eval, Expr.v1, Env.get]; omega))
        fun _ => allQueriesP_comp_ret _ _
  · intro _ _
    refine allQueriesP_comp_bind_ret_eq (v := idx)
      (by simp only [Expr.eval, Expr.v6, Env.get]) ?_
    refine allQueriesP_comp_bind
      (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
        (by simp only [Expr.eval, Expr.v0, Env.get]) hBaseIj
        (by
          simp only [Expr.eval, Expr.v2, adapterPureOp, e2eAdapterOps,
            Ops.sum, Sum.elim, Env.get]
          exact (wrapWhisperWire_length_le body).trans (by omega)))
      fun _ => allQueriesP_comp_ret _ _

private theorem cliAdapterIjArmKeygen_hop1TgtOK {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart) (p : Party)
    (c : Bytes) (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT).eval
        (.cons (partyToBool p, c)
          (.cons (.inl (partyToBool p, c))
            (.cons (.inr (.inl (partyToBool p, c)))
              (.cons (.inr (.inr (.inl (partyToBool p, c))))
                (.cons (idx, .inr (.inr (.inr (.inl (partyToBool p, c)))))
                  (.cons s (.cons qVal .nil)))))))) := by
  cases p with
  | A => exact cliAdapterIjArmKeygen_alice_hop1TgtOK s idx hIdxLt c qVal hBaseIj
  | B => exact cliAdapterIjArmKeygen_bob_hop1TgtOK s idx hIdxLt c qVal hBaseIj

set_option linter.unusedSimpArgs false in
private theorem cliAdapterHop1KeygenHandle_allQueriesP {S : Setup} {ℓ n : ℕ} (b : QueryBudget)
    (qStart : ℕ) (s : (cliAdapterKeygenStateTy S ℓ).denote) (t : (BhCliG S ℓ).Domain)
    (ht : (BitCodec.encode t).length ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).eval
        (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))) := by
  unfold cliAdapterHop1KeygenHandle
  rcases t with (kq | cq) | ⟨idx, (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
  · have hkq : (BitCodec.encode kq).length ≤ n := by
      change (false :: false :: BitCodec.encode kq).length ≤ n at ht
      simp only [List.length_cons] at ht; omega
    refine allQueriesP_comp_caseSum_inl (x := .inl (CryptoVerification.E2E.Costed.keyIndQenc kq)) rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen cliQuery
    refine allQueriesP_comp_caseSum_inl (x := CryptoVerification.E2E.Costed.keyIndQenc kq) rfl ?_
    refine allQueriesP_comp_ite
      (fun _ => allQueriesP_comp_bind
        (allQueriesP_comp_query (q := .inl (.inl kq))
          (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Env.get,
                Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc])
          ⟨by omega, hkq, trivial⟩)
        fun _ => allQueriesP_comp_ret _ _)
      (fun _ => allQueriesP_comp_ite (fun _ => allQueriesP_comp_ret _ _) (fun _ => ?_))
    refine allQueriesP_comp_caseSum_of
      (fun u hEqU => ?_)
      (fun rest hEqR => ?_)
    · dsimp only [Expr.eval, Expr.v0, Env.get] at hEqU
      refine allQueriesP_comp_bind
        (allQueriesP_comp_query (q := .inl (.inl kq))
          (by
            simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Env.get]
            rw [← hEqU]
            exact congrArg (fun x => Sum.inr (Sum.inl (Sum.inl x)))
              (Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc kq))
          ⟨by omega, hkq, trivial⟩)
        fun _ => allQueriesP_comp_caseSum_of (fun _ _ => allQueriesP_comp_ret _ _)
          (fun _ _ => allQueriesP_comp_caseSum_of
            (fun _ _ => allQueriesP_comp_bind allQueriesP_comp_sample_e2e
              (fun _ => allQueriesP_comp_ret _ _))
            (fun _ _ => allQueriesP_comp_ret _ _))
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hEqR
      have hDownLen : (BitCodec.encode (translateKeyIndQDownPure kq)).length =
          (BitCodec.encode kq).length := encode_translateKeyIndQDownPure_len kq
      have hDownOutLen : (BitCodec.encode
          (Sum.inl (Sum.inl (translateKeyIndQDownPure kq)) : (BhG S ℓ).Domain)).length =
          (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhCliG S ℓ).Domain)).length := by
        change (false :: false :: BitCodec.encode (translateKeyIndQDownPure kq)).length =
          (false :: false :: BitCodec.encode kq).length
        simp only [List.length_cons, hDownLen]
      refine allQueriesP_comp_bind
        (allQueriesP_comp_query (q := .inl (.inl (translateKeyIndQDownPure kq)))
          (by
            simp only [e2eBhAdapterIface, e2eAdapterIface]
            have hEv := eval_translateKeyIndQDownExpr_local (S := S) (ℓ := ℓ)
              (decT := x25519DecT) (encT := x25519EncT) (.inr .v0)
              (.cons rest (.cons (CryptoVerification.E2E.Costed.keyIndQenc kq)
                (Env.cons (t := .sum (CryptoVerification.E2E.Costed.keyIndQT S)
                    (CryptoVerification.E2E.Costed.sidT S))
                  (Sum.inl (CryptoVerification.E2E.Costed.keyIndQenc kq))
                  (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc (.inl (.inl kq))) .nil)))))
              kq (by simp only [Expr.eval, Expr.v0, Env.get]; exact hEqR.symm)
            rw [hEv])
          ⟨by omega, by omega, trivial⟩)
        fun _ => allQueriesP_comp_ret _ _
  · cases cq with | startDR sid =>
    refine allQueriesP_comp_caseSum_inl (x := .inr (CryptoVerification.E2E.Costed.sidV sid)) rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen cliQuery
    refine allQueriesP_comp_caseSum_inr (y := CryptoVerification.E2E.Costed.sidV sid) rfl ?_
    refine allQueriesP_comp_bind
      (allQueriesP_comp_query (q := .inl (.inr (.startDR sid)))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
          Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart,
          Expr.eval, Expr.v0, Env.get,
          Computational.Proofs.E2E.Dsl.TablesHonest.sidOfV_sidV])
        ⟨by omega, trivial, trivial⟩)
      fun _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
        fun _ _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
          fun _ _ => allQueriesP_comp_ret _ _
  · refine allQueriesP_comp_caseSum_inr (y := (idx, .inl (partyToBool p, m, r))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatchKeygen
    refine allQueriesP_comp_caseSum_inl (x := (partyToBool p, m, r)) rfl ?_
    unfold cliAdapterTrArmKeygen cliQuery
    refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ => ?_
    refine allQueriesP_comp_bind
      (allQueriesP_comp_query (q := .inr (idx, .inl (.inl (.inl (.inl (p, m, r))))))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v1, Expr.v2, Env.get]; cases p <;> rfl)
        ⟨by omega, trivial, hIdxLt⟩)
      fun _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
        fun _ _ => allQueriesP_comp_ret _ _
  · refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inl (partyToBool p, m0, m1, r)))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatchKeygen
    refine allQueriesP_comp_caseSum_inr (y := .inl (partyToBool p, m0, m1, r)) rfl ?_
    refine allQueriesP_comp_caseSum_inl (x := (partyToBool p, m0, m1, r)) rfl ?_
    unfold cliAdapterChArmKeygen cliQuery
    refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ => ?_
    refine allQueriesP_comp_bind
      (allQueriesP_comp_query (q := .inr (idx, .inl (.inl (.inl (.inr (p, m0, m1, r))))))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v1, Expr.v3, Env.get]; cases p <;> rfl)
        ⟨by omega, trivial, hIdxLt⟩)
      fun _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
        fun _ _ => allQueriesP_comp_ret _ _
  · have hdl_in := encode_sm_dl_len (S := S) (St := BinState) (ℓ := ℓ) idx p c
    have hBaseDl : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1 := by omega
    have hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n := by omega
    refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inr (.inl (partyToBool p, c))))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatchKeygen
    refine allQueriesP_comp_caseSum_inr (y := .inr (.inl (partyToBool p, c))) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := .inl (partyToBool p, c)) rfl ?_
    refine allQueriesP_comp_caseSum_inl (x := (partyToBool p, c)) rfl ?_
    exact cliAdapterDlArmKeygen_hop1TgtOK s idx hIdxLt p c _ hBaseDl hBaseIj
  · have hij_in := encode_sm_ij_len (S := S) (St := BinState) (ℓ := ℓ) idx p c
    have hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n := by omega
    refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inr (.inr (.inl (partyToBool p, c)))))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatchKeygen
    refine allQueriesP_comp_caseSum_inr (y := .inr (.inr (.inl (partyToBool p, c)))) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := .inr (.inl (partyToBool p, c))) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := .inl (partyToBool p, c)) rfl ?_
    refine allQueriesP_comp_caseSum_inl (x := (partyToBool p, c)) rfl ?_
    exact cliAdapterIjArmKeygen_hop1TgtOK s idx hIdxLt p c _ hBaseIj
  · refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inr (.inr (.inr (partyToBool p)))))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatchKeygen
    refine allQueriesP_comp_caseSum_inr (y := .inr (.inr (.inr (partyToBool p)))) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := .inr (.inr (partyToBool p))) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := .inr (partyToBool p)) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := partyToBool p) rfl ?_
    unfold adapterCrArm
    refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ => ?_
    refine allQueriesP_comp_bind
      (allQueriesP_comp_query (q := .inr (idx, .inr p))
        (by simp only [e2eAdapterIface, Expr.eval, Expr.v1, Expr.v5, Env.get]; cases p <;> rfl)
        ⟨by omega, trivial, hIdxLt⟩)
      fun _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
        fun _ _ => allQueriesP_comp_ret _ _

private theorem cliDslBA_hop1Keygen_tgtOK (S : Setup) (ℓ n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hfit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      (cliDslBA_hop1Keygen S ℓ b qStart A) := by
  unfold cliDslBA_hop1Keygen
  rw [cliAdapterHop1KeygenAtomic_eval_eq]
  unfold CostedReduction.eval
  dsimp only [cliAdapterHop1KeygenProg, Comp.eval]
  rw [pure_bind]
  refine allQueriesP_bind (allQueriesP_simulateQ_stateT ?_ ?_ hfit _) fun _ =>
    allQueriesP_pure _ _
  · intro u s
    exact allQueriesP_bind (allQueriesP_query_inl _ u) fun _ => allQueriesP_pure _ _
  · intro t s ht
    exact allQueriesP_bind (cliAdapterHop1KeygenHandle_allQueriesP b qStart s t ht) fun _ =>
      allQueriesP_pure _ _

/-- Unconditional query-fit, `.ki` query-fit, and `AllSmIdxLt` for `cliDslBA_hop1Keygen`. -/
theorem cliDslBA_hop1Keygen_allQueriesFit (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hfit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesFit (sessionIOBound ℓ qep n) (cliDslBA_hop1Keygen S ℓ b qStart A) ∧
      AllKiQueriesFit S (fun q => match q with | .inl (.inl kq) => some kq | _ => none) n
        (cliDslBA_hop1Keygen S ℓ b qStart A) ∧
      AllSmIdxLt S ℓ qStart (cliDslBA_hop1Keygen S ℓ b qStart A) := by
  have hOK := cliDslBA_hop1Keygen_tgtOK S ℓ n b qStart A hfit
  have hIO : n + 18 * ℓ + 25000 ≤ sessionIOBound ℓ qep n := by
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  refine ⟨allQueriesP_mono (fun _ h => h.1.trans hIO) hOK,
    allQueriesP_mono
      (fun q h => by rcases q with (kq | _) | _ <;> [exact h.2.1; trivial; trivial]) hOK,
    ?_⟩
  suffices hSm : AllQueriesP (G := BhG S ℓ)
      (fun q => match q with | .inr ⟨i, _⟩ => i < qStart | _ => True)
      (cliDslBA_hop1Keygen S ℓ b qStart A) by
    generalize cliDslBA_hop1Keygen S ℓ b qStart A = oa at hSm
    induction oa using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind q mx ih =>
      rcases q with _ | (_ | ⟨i, sq⟩)
      · exact fun v => ih v (hSm v)
      · exact fun v => ih v (hSm.2 v)
      · exact ⟨hSm.1, fun v => ih v (hSm.2 v)⟩
  exact allQueriesP_mono (fun _ h => h.2.2) hOK

/-- `AllGameQueriesFit (sessionIOBound ℓ qep n)` for `cliDslBA_hop1Keygen`. -/
theorem cliDslBA_hop1Keygen_allGameQueriesFit (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllGameQueriesFit (sessionIOBound ℓ qep n) (cliDslBA_hop1Keygen S ℓ b qStart A) :=
  (cliDslBA_hop1Keygen_allQueriesFit S ℓ qep n b qStart A hFitA).1

/-- Bridge from `cliDslBA_hop1Keygen_allQueriesFit` to `Composition.AbstractBridge.AllBhKiQueriesFit`. -/
theorem allBhKiQueriesFit_cliDslBA_hop1Keygen (S : Setup) (ℓ n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllBhKiQueriesFit S ℓ n (cliDslBA_hop1Keygen S ℓ b qStart A) := by
  have hKi := (cliDslBA_hop1Keygen_allQueriesFit S ℓ 0 n b qStart A hFitA).2.1
  have hConv : ∀ {α : Type} (oa : OracleComp (unifSpec + BhG S ℓ) α),
      AllKiQueriesFit S
        (fun q : (BhG S ℓ).Domain => match q with | .inl (.inl kq) => some kq | _ => none) n oa →
      AllBhKiQueriesFit S ℓ n oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _; trivial
    | query_bind t mx ih =>
      intro h
      rcases t with u | q
      · exact fun v => ih v (h v)
      · rcases q with (kq | cq) | sq
        · exact ⟨h.1, fun v => ih v (h.2 v)⟩
        · exact ⟨trivial, fun v => ih v (h.2 v)⟩
        · exact ⟨trivial, fun v => ih v (h.2 v)⟩
  exact hConv _ hKi

end QueryFitKeygen

/-! ## §2. `e2e`-Level `WireQDom` & Response Bit-Length Bounds for `cliAdapterHop1KeygenProg` -/

section WireQDomAndRespBitsE2E

private theorem hop1KindMatchDomPred_of_bhAdapterToQ {S : Setup} {ℓ w nIO : ℕ} {hw0 : 0 < w}
    {k : Fin 2}
    (g₀ : _root_.ReductionDsl.E2EAdapterTag)
    (x : ((adapterCompileIfaceR S ℓ w hw0).dom (.inl (.inr (.inr g₀)))).denote)
    (hk : bhQueryKind (bhAdapterToQ S ℓ X25519Pt g₀ x) = k)
    (hlen : (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt g₀ x)).length ≤ nIO) :
    hop1KindMatchDomPred S ℓ w nIO hw0 k (.inl (.inr (.inr g₀))) x := by
  have heq : BitCodec.encode
      (⟨.inl (.inr (.inr g₀)), x⟩ :
        (Computational.Proofs.WordRAM.Compile.Interface.wireSpec
          (adapterCompileIfaceR S ℓ w hw0)).Domain) =
      true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt g₀ x) := rfl
  refine ⟨?_, bhAdapterToQ S ℓ X25519Pt g₀ x, hk, heq⟩
  rw [heq, List.length_cons]
  omega

private theorem wireQDom_ite_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hc : b.eval ρ = true → WireQDom I A Q (wireEval c ρ))
    (hd : b.eval ρ = false → WireQDom I A Q (wireEval d ρ)) :
    WireQDom I A Q (wireEval (.ite b c d) ρ) := by
  dsimp only [wireEval]
  cases h : b.eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hd h
  · simp only [↓reduceIte]; exact hc h

private theorem wireQDom_caseOpt_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ (.opt u)}
    {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (hn : e.eval ρ = none → WireQDom I A Q (wireEval n ρ))
    (hs : ∀ x, e.eval ρ = some x → WireQDom I A Q (wireEval s (.cons x ρ))) :
    WireQDom I A Q (wireEval (.caseOpt e n s) ρ) := by
  dsimp only [wireEval]
  cases h : e.eval ρ with
  | none => exact hn h
  | some x => exact hs x h

private theorem wireQDom_caseSum_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ}
    (hl : ∀ x, e.eval ρ = .inl x → WireQDom I A Q (wireEval l (.cons x ρ)))
    (hr : ∀ y, e.eval ρ = .inr y → WireQDom I A Q (wireEval r (.cons y ρ))) :
    WireQDom I A Q (wireEval (.caseSum e l r) ρ) := by
  dsimp only [wireEval]
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr y => exact hr y h

private theorem wireQDom_bind_query_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} {g : I.Tag} {e : Expr O Γ (I.dom g)}
    {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ}
    (hq : Q g (e.eval ρ))
    (hk : ∀ y, A g (e.eval ρ) y → WireQDom I A Q (wireEval k (.cons y ρ))) :
    WireQDom I A Q (wireEval (.bind (.query g e) k) ρ) := by
  change WireQDom I A Q ((wireEval (.query g e) ρ) >>= fun x => wireEval k (.cons x ρ))
  rw [wireQDom_bind_iff]
  refine ⟨⟨hq, fun _ _ => trivial⟩, fun y hy => ?_⟩
  exact hk y (gsupp_query_inr_subset _ g (e.eval ρ) hy)

private theorem wireQDom_bind_ret_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ u}
    {k : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (hk : WireQDom I A Q (wireEval k (.cons (e.eval ρ) ρ))) :
    WireQDom I A Q (wireEval (.bind (.ret e) k) ρ) := by
  change WireQDom I A Q ((wireEval (.ret e) ρ) >>= fun x => wireEval k (.cons x ρ))
  rw [wireQDom_bind_iff]
  refine ⟨trivial, fun x hx => ?_⟩
  rwa [(mem_gsupp_pure_iff _ _).1 hx]

private theorem wireQDom_simulateQ_wireCoins_local {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α : Type} (p : ProbComp α) :
    WireQDom I A Q (simulateQ (wireCoins I) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind u _ ih =>
    simp only [simulateQ_bind]
    exact fun r => ih r

private theorem wireQDom_bind_sample_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)}
    {k : Comp O I (I.smp.sTy s :: Γ) t} {ρ : Env Γ}
    (hk : ∀ x, WireQDom I A Q (wireEval k (.cons x ρ))) :
    WireQDom I A Q (wireEval (.bind (.sample s e) k) ρ) := by
  change WireQDom I A Q ((wireEval (.sample s e) ρ) >>= fun x => wireEval k (.cons x ρ))
  rw [wireQDom_bind_iff]
  exact ⟨wireQDom_simulateQ_wireCoins_local _, fun x _ => hk x⟩

private theorem mem_gsupp_wireEval_bind_sample {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀} {s : I.smp.Samp}
    {e : Expr O Γ (I.smp.sDom s)} {k : Comp O I (I.smp.sTy s :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind (.sample s e) k) ρ)) :
    ∃ x, y ∈ gsupp I A (wireEval k (.cons x ρ)) := by
  change y ∈ gsupp I A ((wireEval (.sample s e) ρ) >>= fun x => wireEval k (.cons x ρ)) at hy
  rcases mem_gsupp_bind hy with ⟨x, _, hk⟩
  exact ⟨x, hk⟩

private theorem wireQDom_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hImp : ∀ g x, Q₁ g x → Q₂ g x)
    {α : Type} {oa : OracleComp (unifSpec + Computational.Proofs.WordRAM.Compile.Interface.wireSpec I) α}
    (h : WireQDom I A Q₁ oa) : WireQDom I A Q₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
    rcases q with u | ⟨g, x⟩
    · exact fun v => ih v (h v)
    · exact ⟨hImp g x h.1, fun y hy => ih y (h.2 y hy)⟩

private theorem reductionDsl_keyIndQdec_eq_costed {S : Setup} {ℓ : ℕ}
    (x : (CryptoVerification.E2E.Costed.keyIndQT S (ℓ := ℓ)).denote) :
    _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := X25519Pt) x =
      CryptoVerification.E2E.Costed.keyIndQdec (ℓ := ℓ) x := by
  rcases x with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, b⟩ | ⟨u, i, b⟩ |
    ⟨k, j, o, h⟩ | ⟨k, j, l, h⟩ | sid | s | ⟨⟩ | sid | sk | ⟨u, j⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl
  · rfl
  · rfl
  · rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl
  · rfl
  · rfl

private theorem reductionDsl_keyIndQdec_costed_keyIndQenc {S : Setup} {ℓ : ℕ}
    (q : KeyIndQuery S) :
    _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := X25519Pt)
      (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q) = q := by
  rw [reductionDsl_keyIndQdec_eq_costed]
  exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc q

private theorem bhQueryKind_translateKeyIndQDownPure {S : Setup} {ℓ : ℕ} (kq : KeyIndQuery S) :
    bhQueryKind (Sum.inl (Sum.inl (translateKeyIndQDownPure kq)) : (BhGA S ℓ).Domain) =
      bhQueryKind (Sum.inl (Sum.inl kq) : (BhCliGA S ℓ).Domain) := by
  cases kq <;> rfl

private theorem encode_bh_dl_wrapPreKey_len_le {S : Setup} {ℓ : ℕ}
    (i : ℕ) (p : Bool) (c' : Bytes)
    (hi : i < 2 ^ 190) (hc' : c'.length ≤ 2 * ℓ + 2688) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .dl (i, (p, c')))).length ≤
      18 * ℓ + 24581 := by
  have hlen := encode_bh_dl_len_le (S := S) (ℓ := ℓ) (n := 18 * ℓ + 24190) i p c' hi (by omega)
  omega

private theorem wireQDom_ijWrap_of {S : Setup} {ℓ w n idxVal : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {Q : ∀ g : (adapterCompileIfaceR S ℓ w (hwPos hwWin)).Tag,
      ((adapterCompileIfaceR S ℓ w (hwPos hwWin)).dom g).denote → Prop}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (idxE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat)
    (bVal : Bool)
    (cE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32))
    (k : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR)
      ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod .ij :: Γ) t)
    (ρ : Env Γ)
    (hIdxEq : idxE.eval ρ = idxVal)
    (hcLen : 9 * (cE.eval ρ).length + 7 ≤ n)
    (hIjDom : ∀ p c', 9 * c'.length ≤ n + 2 →
      e2eQDom S ℓ w (hwPos hwWin) Q .ij (idxVal, (p, c')))
    (hk : ∀ y, e2eAnsPred S ℓ w (hwPos hwWin) A .ij
      ((Expr.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))).eval ρ) y →
      WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eQDom S ℓ w (hwPos hwWin) Q)
        (wireEval k (.cons y ρ))) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eQDom S ℓ w (hwPos hwWin) Q)
      (wireEval (.bind (.query E2EAdapterTag.ij
        (.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE)))) k) ρ) := by
  refine wireQDom_bind_query_of ?_ hk
  have hev : (Expr.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))).eval ρ =
      (idxVal, (bVal, (e2ePureOps ℓ).eval .wrapWhisperWire (cE.eval ρ))) := by
    rw [← hIdxEq]; rfl
  rw [hev]
  have hlenW := wrapWhisperWire_length_le (ℓ := ℓ) (cE.eval ρ)
  exact hIjDom bVal ((e2ePureOps ℓ).eval .wrapWhisperWire (cE.eval ρ)) (by linarith)

private theorem wireQDom_dlArmKeygen {S : Setup} {ℓ w n : ℕ} (hwWin : RAMWordWindow w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w (hwPos hwWin)).Tag,
      ((adapterCompileIfaceR S ℓ w (hwPos hwWin)).dom g).denote → Prop)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat CryptoVerification.E2E.Costed.smQT).denote)
    (rest1 rest2 : _)
    (dlP : (Ty.prod .bool (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote)
    (hc_n : 9 * dlP.2.length + 8 ≤ n)
    (hDlDom : ∀ p c', 9 * c'.length ≤ n + 2 →
      e2eQDom S ℓ w (hwPos hwWin) Q .dl (isq.1, (p, c')))
    (hDlWrapDom : ∀ p c', c'.length ≤ 2 * ℓ + 2688 →
      e2eQDom S ℓ w (hwPos hwWin) Q .dl (isq.1, (p, c')))
    (hIjDom : ∀ p c', 9 * c'.length ≤ n + 2 →
      e2eQDom S ℓ w (hwPos hwWin) Q .ij (isq.1, (p, c'))) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eQDom S ℓ w (hwPos hwWin) Q)
      (wireEval (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons dlP (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil))))))) := by
  unfold cliAdapterDlArmKeygen
  refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
  · refine wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => ?_
    refine wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => ?_
    refine wireQDom_caseOpt_of (fun _ => ?_) (fun out hPPK => ?_)
    · refine wireQDom_caseOpt_of (fun _ => ?_) (fun body hSW => ?_)
      · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
          (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; linarith) hIjDom
          (fun _ _ => trivial)
      · dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hSW
        have hb_le := splitWhisperWire_length_le dlP.2 body hSW
        refine wireQDom_caseOpt_of (fun _ => ?_) (fun _ _ => ?_)
        · refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
          · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
              (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith) hIjDom
              (fun _ _ => trivial)
          · refine wireQDom_bind_query_of (hDlDom true _ ?_) (fun _ _ => trivial)
            dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith
        · refine wireQDom_bind_query_of (hIjDom true _ ?_) (fun _ _ => trivial)
          dsimp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ]; linarith
    · dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hPPK
      obtain ⟨_, hin_le⟩ := parsePreKeyWire_out_props dlP.2 out hPPK
      refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
      · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith) hIjDom
          (fun _ _ => trivial)
      · refine wireQDom_caseOpt_of (fun _ => ?_) (fun _ _ => ?_)
        · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
            (by dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ]; linarith) hIjDom
            (fun _ _ => trivial)
        · refine wireQDom_bind_ret_of (wireQDom_bind_ret_of
            (wireQDom_bind_query_of (hDlWrapDom true _ ?_) (fun _ _ => trivial)))
          dsimp only [Expr.eval, Expr.rename, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
            env_get_zero, env_get_succ]
          exact wrapPreKeyWire_length_le (ℓ := ℓ) (_, (_, _))
  · refine wireQDom_caseOpt_of (fun _ => ?_) (fun body hSW => ?_)
    · refine wireQDom_ite_of (fun _ => ?_) (fun _ => trivial)
      refine wireQDom_bind_query_of (hDlDom _ _ ?_) (fun _ _ => trivial)
      linarith
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hSW
      have hb_le := splitWhisperWire_length_le dlP.2 body hSW
      refine wireQDom_ite_of (fun _ => trivial) (fun _ => ?_)
      refine wireQDom_bind_ret_of (wireQDom_bind_query_of (hDlDom false _ ?_) (fun _ _ => trivial))
      dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith

private theorem wireQDom_ijArmKeygen {S : Setup} {ℓ w n : ℕ} (hwWin : RAMWordWindow w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w (hwPos hwWin)).Tag,
      ((adapterCompileIfaceR S ℓ w (hwPos hwWin)).dom g).denote → Prop)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat CryptoVerification.E2E.Costed.smQT).denote)
    (rest1 rest2 rest3 : _)
    (ijP : (Ty.prod .bool (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote)
    (hc_n : 9 * ijP.2.length + 7 ≤ n)
    (hIjDom : ∀ p c', 9 * c'.length ≤ n + 2 →
      e2eQDom S ℓ w (hwPos hwWin) Q .ij (isq.1, (p, c'))) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eQDom S ℓ w (hwPos hwWin) Q)
      (wireEval (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
          (.cons isq (.cons s (.cons qv .nil)))))))) := by
  unfold cliAdapterIjArmKeygen
  refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
  · refine wireQDom_caseOpt_of (fun _ => ?_) (fun body hSW => ?_)
    · refine wireQDom_caseOpt_of (fun _ => ?_) (fun _ _ => ?_)
      · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith) hIjDom
          (fun _ _ => trivial)
      · refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
        · refine wireQDom_caseOpt_of (fun _ => trivial) fun inst _ => ?_
          refine wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => ?_
          refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
          · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
              (by dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ]; linarith) hIjDom
              (fun _ _ => trivial)
          · refine wireQDom_caseOpt_of (fun _ => ?_) (fun inner' hPib => ?_)
            · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
                (by dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ]; linarith) hIjDom
                (fun _ _ => trivial)
            · have hInLe : inner'.length ≤ ijP.2.length := by
                have hPib' : (e2ePureOps ℓ).eval .partneredInnerBytes
                    (true, (inst.1.1, (inst.1.2.2.2, ijP.2))) = some inner' := hPib
                exact partneredInnerBytes_length_le (ℓ := ℓ) _ inner' hPib'
              refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
              · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
                  (by dsimp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ]; linarith) hIjDom
                  (fun _ _ => trivial)
              · refine wireQDom_caseOpt_of (fun _ => ?_) (fun _ _ => ?_)
                · refine wireQDom_bind_query_of (hIjDom true _ ?_) (fun _ _ => trivial)
                  dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith
                · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
                    (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith)
                    hIjDom (fun _ _ => trivial)
        · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
            (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hIjDom
            (fun _ _ => trivial)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hSW
      have hb_le := splitWhisperWire_length_le ijP.2 body hSW
      refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
      · refine wireQDom_caseOpt_of (fun _ => ?_) (fun _ _ => ?_)
        · refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
          · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
              (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hIjDom
              (fun _ _ => trivial)
          · refine wireQDom_bind_query_of (hIjDom true _ ?_) (fun _ _ => trivial)
            dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith
        · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
            (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hIjDom
            (fun _ _ => trivial)
      · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
          (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hIjDom
          (fun _ _ => trivial)
  · refine wireQDom_caseOpt_of (fun _ => trivial) fun body hSW => ?_
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hSW
    have hb_le := splitWhisperWire_length_le ijP.2 body hSW
    refine wireQDom_ite_of (fun _ => ?_) (fun _ => trivial)
    refine wireQDom_caseOpt_of (fun _ => ?_) (fun _ _ => ?_)
    · refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
      · exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
          (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hIjDom
          (fun _ _ => trivial)
      · refine wireQDom_bind_ret_of (wireQDom_bind_query_of (hIjDom false _ ?_) (fun _ _ => trivial))
        dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith
    · refine wireQDom_bind_ret_of ?_
      exact wireQDom_ijWrap_of hwWin _ _ _ _ _ rfl
        (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; linarith) hIjDom
        (fun _ _ => trivial)

private theorem wireQDom_e2e_handle_kindMatch_keygen (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote)
    {gq : (BhCliGA S ℓ).Domain}
    (hlen : (BitCodec.encode gq).length ≤ n) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eQDom S ℓ w (hwPos hwWin)
        (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq)))
      (wireEval (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))) := by
  let hw0 := hwPos hwWin
  let nIO := sessionIOBound ℓ qep n
  let Q := hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq)
  obtain ⟨hqSub2, hnIOFit, _, hn_le_nIO, _, hnIO_sub20, _, _⟩ :=
    hop1WidthCore_bounds hwWin hWC
  have hnFit : Fits w n := lt_of_le_of_lt hn_le_nIO hnIOFit
  have hnSub20 : n ≤ 2 ^ (w - 20) := le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)
  obtain ⟨_, _, hSmLen⟩ := qenc_clampSatGq_props hwWin hℓ hnFit hnSub20 gq hlen
  have h190 : 2 ^ (w - 2) ≤ 2 ^ 190 :=
    Nat.pow_le_pow_right (by decide) (by have := hwWin.2; omega)
  have h16_nIO : 16 * ℓ + 910 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; linarith
  have h18_nIO : 18 * ℓ + 24581 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; linarith
  have hn391_nIO : n + 391 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; linarith
  let qv : (e2eBhAdapterCodec S ℓ).Q.denote :=
    (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)
  change WireQDom _ (e2eAnsPred S ℓ w hw0 A) (e2eQDom S ℓ w hw0 Q)
    (wireEval (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
      (.cons s₀ (.cons qv .nil)))
  unfold cliAdapterHop1KeygenHandle
  refine wireQDom_caseSum_of (fun kc hqv => ?_) (fun isq hisq => ?_)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hqv
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine wireQDom_caseSum_of (fun kq hkc => ?_) (fun sid hkc => ?_)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hkc
      have hgq_ki : ∃ q_ki, gq = .inl (.inl q_ki) ∧
          kq = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki := by
        rw [hkc] at hqv
        rcases gq with (q_ki | _) | _
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv
          exact ⟨q_ki, rfl, Sum.inl.inj (Sum.inl.inj hqv.symm)⟩
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
      obtain ⟨q_ki, hgq_eq, rfl⟩ := hgq_ki
      have hkKi : bhQueryKind (bhAdapterToQ S ℓ X25519Pt .ki
          (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki)) = bhQueryKind gq := by
        rw [hgq_eq]
        dsimp only [bhAdapterToQ]
        rw [reductionDsl_keyIndQdec_costed_keyIndQenc]
      have hqDom : e2eQDom S ℓ w hw0 Q .ki
          (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki) :=
        (e2eQDom_ki_iff S ℓ w hw0 Q _).2
          (hop1KindMatchDomPred_of_bhAdapterToQ .ki _ hkKi
            ((encode_bh_ki_len_le q_ki hgq_eq hlen).trans hn_le_nIO))
      refine wireQDom_ite_of
        (fun _ => wireQDom_bind_query_of hqDom (fun _ _ => trivial))
        (fun _ => wireQDom_ite_of (fun _ => trivial) (fun _ => ?_))
      refine wireQDom_caseSum_of (fun u hEqU => ?_) (fun rest hEqR => ?_)
      · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hEqU
        refine wireQDom_bind_query_of ?_ fun _ _ =>
          wireQDom_caseSum_of (fun _ _ => trivial) fun _ _ =>
            wireQDom_caseSum_of
              (fun _ _ => wireQDom_bind_sample_of (fun _ => trivial))
              (fun _ _ => trivial)
        dsimp only [Expr.eval, Expr.v0, env_get_zero]
        rw [← hEqU]
        exact hqDom
      · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hEqR
        refine wireQDom_bind_query_of ?_ (fun _ _ => trivial)
        apply (e2eQDom_ki_iff S ℓ w hw0 Q _).2
        have hEv := eval_translateKeyIndQDownExpr_local (S := S) (ℓ := ℓ)
          (decT := x25519DecT) (encT := x25519EncT) (.inr .v0)
          (.cons rest (.cons (CryptoVerification.E2E.Costed.keyIndQenc q_ki)
            (.cons kc (.cons s₀ (.cons qv .nil)))))
          q_ki (by simp only [Expr.eval, Expr.v0, Env.get]; exact hEqR.symm)
        have hBhEq : bhAdapterToQ S ℓ X25519Pt .ki
            ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) (.inr .v0)).eval
              (.cons rest (.cons (CryptoVerification.E2E.Costed.keyIndQenc q_ki)
                (.cons kc (.cons s₀ (.cons qv .nil)))))) =
            .inl (.inl (translateKeyIndQDownPure q_ki)) := by
          dsimp only [bhAdapterToQ]
          rw [reductionDsl_keyIndQdec_eq_costed, hEv]
        refine hop1KindMatchDomPred_of_bhAdapterToQ .ki _ ?_ ?_
        · rw [hBhEq, hgq_eq]
          exact bhQueryKind_translateKeyIndQDownPure q_ki
        · rw [hBhEq]
          have hLenDown : (BitCodec.encode
              (Sum.inl (Sum.inl (translateKeyIndQDownPure q_ki)) : (BhGA S ℓ).Domain)).length =
              (BitCodec.encode gq).length := by
            rw [hgq_eq]
            change (false :: false :: BitCodec.encode (translateKeyIndQDownPure q_ki)).length =
              (false :: false :: BitCodec.encode q_ki).length
            simp only [List.length_cons, encode_translateKeyIndQDownPure_len]
          rw [hLenDown]
          exact hlen.trans hn_le_nIO
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hkc
      have hgq_ctl : ∃ cq, gq = .inl (.inr cq) ∧
          sid = CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq) := by
        rw [hkc] at hqv
        rcases gq with (_ | cq) | _
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv
          exact ⟨cq, rfl, Sum.inr.inj (Sum.inl.inj hqv.symm)⟩
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
      obtain ⟨cq, hgq_eq, rfl⟩ := hgq_ctl
      have hkCtl : bhQueryKind (bhAdapterToQ S ℓ X25519Pt .ctl
          (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq))) = bhQueryKind gq := by
        rw [hgq_eq]; rfl
      have hqDom : e2eQDom S ℓ w hw0 Q .ctl
          (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq)) :=
        (e2eQDom_ctl_iff S ℓ w hw0 Q _).2
          (hop1KindMatchDomPred_of_bhAdapterToQ .ctl _ hkCtl
            ((encode_bh_ctl_len_le cq hgq_eq hlen).trans hn_le_nIO))
      exact wireQDom_bind_query_of hqDom fun _ _ =>
        wireQDom_caseOpt_of (fun _ => trivial) fun _ _ =>
          wireQDom_caseOpt_of (fun _ => trivial) (fun _ _ => trivial)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hisq
    refine wireQDom_ite_of (fun hlt_b => ?_) (fun _ => trivial)
    dsimp only [Expr.eval, Expr.v0, env_get_zero] at hlt_b
    have hlt : isq.1 < qStart := of_decide_eq_true hlt_b
    have hi190 : isq.1 < 2 ^ 190 := lt_of_lt_of_le hlt (hqSub2.trans h190)
    have hgq_inr : ∃ idx sq, gq = .inr ⟨idx, sq⟩ ∧
        isq = (min idx (2 ^ (w - 2)), CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq) := by
      rcases gq with (_ | _) | ⟨idx, sq⟩
      · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hisq; cases hisq
      · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hisq; cases hisq
      · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hisq
        exact ⟨idx, sq, rfl, Sum.inr.inj hisq.symm⟩
    obtain ⟨idx, sq, hgq_eq, hisq_eq⟩ := hgq_inr
    obtain ⟨hdl_c, hij_c⟩ := hSmLen idx sq hgq_eq
    have hDlDom : ∀ p c', 9 * c'.length ≤ n + 2 → e2eQDom S ℓ w hw0 Q .dl (isq.1, (p, c')) :=
      fun p c' hc' => (e2eQDom_dl_iff S ℓ w hw0 Q _).2
        (hop1KindMatchDomPred_of_bhAdapterToQ .dl _ (by rw [hgq_eq]; rfl)
          ((encode_bh_dl_len_le isq.1 p c' hi190 hc').trans hn391_nIO))
    have hDlWrapDom : ∀ p c', c'.length ≤ 2 * ℓ + 2688 →
        e2eQDom S ℓ w hw0 Q .dl (isq.1, (p, c')) :=
      fun p c' hc' => (e2eQDom_dl_iff S ℓ w hw0 Q _).2
        (hop1KindMatchDomPred_of_bhAdapterToQ .dl _ (by rw [hgq_eq]; rfl)
          ((encode_bh_dl_wrapPreKey_len_le isq.1 p c' hi190 hc').trans h18_nIO))
    have hIjDom : ∀ p c', 9 * c'.length ≤ n + 2 → e2eQDom S ℓ w hw0 Q .ij (isq.1, (p, c')) :=
      fun p c' hc' => (e2eQDom_ij_iff S ℓ w hw0 Q _).2
        (hop1KindMatchDomPred_of_bhAdapterToQ .ij _ (by rw [hgq_eq]; rfl)
          ((encode_bh_ij_len_le isq.1 p c' hi190 hc').trans hn391_nIO))
    unfold cliAdapterSmDispatchKeygen
    refine wireQDom_caseSum_of (fun trP _ => ?_) (fun rest1 hsq1 => ?_)
    · unfold cliAdapterTrArmKeygen
      refine wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => ?_
      refine wireQDom_bind_query_of ?_ fun _ _ =>
        wireQDom_caseOpt_of (fun _ => trivial) (fun _ _ => trivial)
      exact (e2eQDom_tr_iff S ℓ w hw0 Q _).2
        (hop1KindMatchDomPred_of_bhAdapterToQ .tr _ (by rw [hgq_eq]; rfl)
          ((encode_bh_tr_len_le (S := S) (ℓ := ℓ) (isq.1, trP) hi190).trans (by linarith)))
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq1
      refine wireQDom_caseSum_of (fun chP _ => ?_) (fun rest2 hsq2 => ?_)
      · unfold cliAdapterChArmKeygen
        refine wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => ?_
        refine wireQDom_bind_query_of ?_ fun _ _ =>
          wireQDom_caseOpt_of (fun _ => trivial) (fun _ _ => trivial)
        exact (e2eQDom_ch_iff S ℓ w hw0 Q _).2
          (hop1KindMatchDomPred_of_bhAdapterToQ .ch _ (by rw [hgq_eq]; rfl)
            ((encode_bh_ch_len_le (S := S) (ℓ := ℓ) (isq.1, chP) hi190).trans h16_nIO))
      · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq2
        refine wireQDom_caseSum_of (fun dlP hsq3 => ?_) (fun rest3 hsq3 => ?_)
        · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq3
          have hdl_eq : CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = .inr (.inr (.inl dlP)) := by
            have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq :=
              congrArg Prod.snd hisq_eq
            rw [← h2, hsq1, hsq2, hsq3]
          exact wireQDom_dlArmKeygen hwWin A Q s₀ qv isq rest1 rest2 dlP
            (hdl_c dlP.1 dlP.2 hdl_eq) hDlDom hDlWrapDom hIjDom
        · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq3
          refine wireQDom_caseSum_of (fun ijP hsq4 => ?_) (fun crP _ => ?_)
          · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq4
            have hij_eq : CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq =
                .inr (.inr (.inr (.inl ijP))) := by
              have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq :=
                congrArg Prod.snd hisq_eq
              rw [← h2, hsq1, hsq2, hsq3, hsq4]
            exact wireQDom_ijArmKeygen hwWin A Q s₀ qv isq rest1 rest2 rest3 ijP
              (hij_c ijP.1 ijP.2 hij_eq) hIjDom
          · unfold adapterCrArm
            refine wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => ?_
            refine wireQDom_bind_query_of ?_ fun _ _ =>
              wireQDom_caseOpt_of (fun _ => trivial) (fun _ _ => trivial)
            exact (e2eQDom_cr_iff S ℓ w hw0 Q _).2
              (hop1KindMatchDomPred_of_bhAdapterToQ .cr _ (by rw [hgq_eq]; rfl)
                ((encode_bh_cr_len_le (S := S) (ℓ := ℓ) isq.1 crP hi190).trans (by linarith)))

private theorem wireQDom_e2e_handle_keygen (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote)
    {gq : (BhCliGA S ℓ).Domain}
    (hlen : (BitCodec.encode gq).length ≤ n) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eQDom S ℓ w (hwPos hwWin) (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin)))
      (wireEval (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))) :=
  wireQDom_mono (fun _ _ h => by
      dsimp only [e2eQDom, hop1KindMatchDomPred, hop1DomPred] at h ⊢
      rcases h with ⟨hLen, bq, _, hEnc⟩
      exact ⟨hLen, bq, hEnc⟩)
    (wireQDom_e2e_handle_kindMatch_keygen S ℓ qep b qStart qDR w n hwWin hℓ hWC A s₀ hlen)

private theorem clampScalar25519Expr_length_le {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (CryptoVerification.E2E.Costed.PB 32)) (ρ : Env Γ) :
    ((clampScalar25519Expr e).eval ρ).length ≤ (e.eval ρ).length := by
  let sk : List UInt8 := e.eval ρ
  let bs : Bytes := ofU8 sk
  let ρ₁ := Env.cons (t := CryptoVerification.E2E.Costed.PB 32) sk ρ
  let ρ₂ := Env.cons (t := CryptoVerification.E2E.Costed.B 32) bs ρ₁
  have hCondEq : (Expr.eqN (adapterPureOp (decT := decT) (encT := encT) (.bytesLen 32) .v0)
      (.nat 32)).eval ρ₂ = decide (bs.length = 32) := rfl
  unfold clampScalar25519Expr
  change (if (Expr.eqN (adapterPureOp (decT := decT) (encT := encT) (.bytesLen 32) .v0)
      (.nat 32)).eval ρ₂ = true then
      toU8 ((natToByte1Expr (Expr.mulK 8 (.divK 8 (byteAt32ToNatExpr
          (decT := decT) (encT := encT) .v0 0)))).eval ρ₂ ++
        ((bs.drop 1).take 30) ++
        (natToByte1Expr (Expr.add (.modK 64 (byteAt32ToNatExpr
          (decT := decT) (encT := encT) .v0 31)) (.nat 64))).eval ρ₂)
      else sk).length ≤ sk.length
  rw [hCondEq]
  by_cases h : bs.length = 32
  · have h32 : sk.length = 32 := by simpa [bs, ofU8] using h
    simp only [h, decide_true, ↓reduceIte, toU8, List.length_map]
    rw [List.length_append, List.length_append]
    have hL1 : ((natToByte1Expr (Expr.mulK 8 (.divK 8 (byteAt32ToNatExpr
        (decT := decT) (encT := encT) .v0 0)))).eval ρ₂).length ≤ 1 := List.length_take_le _ _
    have hL2 : ((bs.drop 1).take 30).length ≤ 30 := List.length_take_le _ _
    have hL3 : ((natToByte1Expr (Expr.add (.modK 64 (byteAt32ToNatExpr
        (decT := decT) (encT := encT) .v0 31)) (.nat 64))).eval ρ₂).length ≤ 1 :=
      List.length_take_le _ _
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact le_rfl

private theorem encode_shiftBundleUpExpr_len {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.bundleT) (ρ : Env Γ) :
    (BitCodec.encode (CryptoVerification.E2E.Costed.bundleOfV (ℓ := ℓ)
      ((shiftBundleUpExpr e).eval ρ))).length =
    (BitCodec.encode (CryptoVerification.E2E.Costed.bundleOfV (ℓ := ℓ) (e.eval ρ))).length := by
  unfold shiftBundleUpExpr
  rcases h : e.eval ρ with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  dsimp only [Expr.eval, Expr.v0, env_get_zero]
  rw [h]
  cases opkB? with
  | none =>
    change (BitCodec.encode ikB ++ BitCodec.encode _ ++ BitCodec.encode spkB ++
        BitCodec.encode spkSig ++ BitCodec.encode (none : Option (UInt32 × SignalPqxdh.Bytes)) ++
        BitCodec.encode _ ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length =
      (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++
        BitCodec.encode spkSig ++ BitCodec.encode (none : Option (UInt32 × SignalPqxdh.Bytes)) ++
        BitCodec.encode pqspkId ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length
    simp only [List.length_append, encode_uint32_len]
    rw [encode_uint32_len spkId, encode_uint32_len pqspkId]
  | some p =>
    rcases p with ⟨id, pk⟩
    change (BitCodec.encode ikB ++ BitCodec.encode _ ++ BitCodec.encode spkB ++
        BitCodec.encode spkSig ++ (true :: (BitCodec.encode _ ++ BitCodec.encode pk)) ++
        BitCodec.encode _ ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length =
      (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++
        BitCodec.encode spkSig ++ (true :: (BitCodec.encode id ++ BitCodec.encode pk)) ++
        BitCodec.encode pqspkId ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length
    simp only [List.length_append, List.length_cons, encode_uint32_len]
    rw [encode_uint32_len spkId, encode_uint32_len id, encode_uint32_len pqspkId]

private theorem encode_shiftHdrUpExpr_len {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.hdrT) (ρ : Env Γ) :
    (BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ)
      ((shiftHdrUpExpr e).eval ρ))).length =
    (BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ) (e.eval ρ))).length := by
  unfold shiftHdrUpExpr
  rcases h : e.eval ρ with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  dsimp only [Expr.eval, Expr.v0, env_get_zero]
  rw [h]
  cases opkId? with
  | none =>
    change (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode _ ++
        BitCodec.encode (none : Option UInt32) ++ BitCodec.encode _ ++
        BitCodec.encode kemCt).length =
      (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode spkId ++
        BitCodec.encode (none : Option UInt32) ++ BitCodec.encode pqspkId ++
        BitCodec.encode kemCt).length
    simp only [List.length_append, encode_uint32_len]
    rw [encode_uint32_len spkId, encode_uint32_len pqspkId]
  | some id =>
    change (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode _ ++
        (true :: BitCodec.encode _) ++ BitCodec.encode _ ++ BitCodec.encode kemCt).length =
      (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode spkId ++
        (true :: BitCodec.encode id) ++ BitCodec.encode pqspkId ++ BitCodec.encode kemCt).length
    simp only [List.length_append, List.length_cons, encode_uint32_len]
    rw [encode_uint32_len spkId, encode_uint32_len id, encode_uint32_len pqspkId]

private theorem encode_translateKeyIndRUpExpr_len_le {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT) (ρ : Env Γ) :
    (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ)
      ((translateKeyIndRUpExpr e).eval ρ))).length ≤
    (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := X25519Pt)
      (e.eval ρ))).length := by
  unfold translateKeyIndRUpExpr
  dsimp only [Expr.eval]
  cases h : e.eval ρ with
  | inl u => cases u; exact le_rfl
  | inr r1 =>
    cases r1 with
    | inl p => rcases p with ⟨_, _⟩; exact le_rfl
    | inr r2 =>
      cases r2 with
      | inl _ => exact le_rfl
      | inr r3 =>
        cases r3 with
        | inl p =>
          rcases p with ⟨a, b⟩
          dsimp only [Expr.eval, Expr.v0, env_get_zero, CryptoVerification.E2E.Costed.keyIndRdec,
            _root_.ReductionDsl.keyIndRdec]
          change (BitCodec.encode (3 : ℕ) ++
              BitCodec.encode ((clampScalar25519Expr (.fst .v0)).eval (.cons (a, b) _)) ++
              BitCodec.encode ((clampScalar25519Expr (.snd .v0)).eval (.cons (a, b) _))).length ≤
            (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length
          rw [List.length_append, List.length_append, List.length_append, List.length_append,
            encode_listUInt8_length, encode_listUInt8_length,
            encode_listUInt8_length a, encode_listUInt8_length b]
          refine Nat.add_le_add (Nat.add_le_add le_rfl ?_) ?_
          · exact Nat.add_le_add_right
              (Nat.mul_le_mul_left 9 (clampScalar25519Expr_length_le (.fst .v0) _)) 1
          · exact Nat.add_le_add_right
              (Nat.mul_le_mul_left 9 (clampScalar25519Expr_length_le (.snd .v0) _)) 1
        | inr r4 =>
          cases r4 with
          | inl bnd =>
            dsimp only [Expr.eval, Expr.v0, env_get_zero, CryptoVerification.E2E.Costed.keyIndRdec,
              _root_.ReductionDsl.keyIndRdec]
            change (BitCodec.encode (4 : ℕ) ++
                BitCodec.encode (CryptoVerification.E2E.Costed.bundleOfV (ℓ := ℓ)
                  ((shiftBundleUpExpr .v0).eval (.cons bnd _)))).length ≤
              (BitCodec.encode (4 : ℕ) ++
                BitCodec.encode (CryptoVerification.E2E.Costed.bundleOfV (ℓ := ℓ) bnd)).length
            simp only [List.length_append]
            rw [encode_shiftBundleUpExpr_len .v0 (.cons bnd _)]
            dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact le_rfl
          | inr r5 =>
            cases r5 with
            | inl hdr =>
              dsimp only [Expr.eval, Expr.v0, env_get_zero, CryptoVerification.E2E.Costed.keyIndRdec,
                _root_.ReductionDsl.keyIndRdec]
              change (BitCodec.encode (5 : ℕ) ++
                  BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ)
                    ((shiftHdrUpExpr .v0).eval (.cons hdr _)))).length ≤
                (BitCodec.encode (5 : ℕ) ++
                  BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ) hdr)).length
              simp only [List.length_append]
              rw [encode_shiftHdrUpExpr_len .v0 (.cons hdr _)]
              dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact le_rfl
            | inr r6 =>
              cases r6 with
              | inl p =>
                rcases p with ⟨k, hdr⟩
                dsimp only [Expr.eval, Expr.v0, env_get_zero,
                  CryptoVerification.E2E.Costed.keyIndRdec, _root_.ReductionDsl.keyIndRdec]
                change (BitCodec.encode (6 : ℕ) ++
                    BitCodec.encode (CryptoVerification.E2E.Costed.drKeyOfV k) ++
                    BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ)
                      ((shiftHdrUpExpr (.snd .v0)).eval (.cons (k, hdr) _)))).length ≤
                  (BitCodec.encode (6 : ℕ) ++
                    BitCodec.encode (CryptoVerification.E2E.Costed.drKeyOfV k) ++
                    BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ) hdr)).length
                simp only [List.length_append]
                rw [encode_shiftHdrUpExpr_len (.snd .v0) (.cons (k, hdr) _)]
                dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact le_rfl
              | inr r7 =>
                cases r7 with
                | inl u => cases u; exact le_rfl
                | inr r8 =>
                  cases r8 with
                  | inl _ => exact le_rfl
                  | inr r9 =>
                    cases r9 with
                    | inl p => rcases p with ⟨_, _, _, _⟩; exact le_rfl
                    | inr sk =>
                      dsimp only [Expr.eval, Expr.v0, env_get_zero,
                        CryptoVerification.E2E.Costed.keyIndRdec, _root_.ReductionDsl.keyIndRdec]
                      change (BitCodec.encode (10 : ℕ) ++
                          BitCodec.encode ((clampScalar25519Expr .v0).eval (.cons sk _))).length ≤
                        (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length
                      rw [List.length_append, List.length_append,
                        encode_listUInt8_length, encode_listUInt8_length sk]
                      exact Nat.add_le_add_left
                        (Nat.add_le_add_right
                          (Nat.mul_le_mul_left 9 (clampScalar25519Expr_length_le .v0 _)) 1) _

private def cliHop1KeygenTightRespBound (S : Setup) (ℓ : ℕ) : (BhCliGA S ℓ).Domain → ℕ
  | .inl (.inl _) => 2 ^ 17
  | .inl (.inr _) => 512
  | .inr ⟨_, .inl (.inl (.inl _))⟩ => 18 * ℓ + 2 ^ 15
  | .inr ⟨_, .inl (.inl (.inr _))⟩ | .inr ⟨_, .inl (.inr _)⟩ => 8 * ℓ + 1024
  | .inr ⟨_, .inr _⟩ => 18 * ℓ + 2 ^ 26 + 2 ^ 23

private theorem cliHop1KeygenTightRespBound_le_uniform (S : Setup) (ℓ : ℕ)
    (gq : (BhCliGA S ℓ).Domain) :
    cliHop1KeygenTightRespBound S ℓ gq ≤ 18 * ℓ + 2 ^ 26 + 2 ^ 23 := by
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
    dsimp only [cliHop1KeygenTightRespBound] <;> omega

private theorem cliHop1KeygenTightRespBound_le_cliGameAnsBudget (S : Setup) (ℓ qep : ℕ)
    (gq : (BhCliGA S ℓ).Domain) :
    cliHop1KeygenTightRespBound S ℓ gq ≤ cliGameAnsBudget S ℓ qep gq := by
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
    dsimp only [cliHop1KeygenTightRespBound, cliGameAnsBudget] <;> omega

private theorem wrapWhisperWire_length_le_tight {ℓ : ℕ} (ct : Bytes) :
    ((e2ePureOps ℓ).eval .wrapWhisperWire ct).length ≤ 2 * ℓ + 832 := by
  dsimp only [e2ePureOps, E2EPureOp.eval]; split_ifs
  · simp
  · exact (List.length_take_le _ _).trans (by omega)

private theorem smRdec_none_bits_le {S : Setup} {ℓ : ℕ}
    (idx : ℕ) (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain) :
    let gq : (BhCliGA S ℓ).Domain := Sum.inr ⟨idx, sq⟩
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
      (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq
        (.inr (none, (none, none))))).length ≤ cliHop1KeygenTightRespBound S ℓ gq := by
  rcases sq with (((_ | _) | _) | _) | _ <;>
    (dsimp only;
     change ([false] : List Bool).length ≤ cliHop1KeygenTightRespBound S ℓ _;
     dsimp only [cliHop1KeygenTightRespBound];
     rw [List.length_singleton]; omega)

private theorem ite_wire_cases {ℓ : ℕ} {b1 b2 : Bool} {ct : Bytes}
    {regA : CryptoVerification.E2E.Costed.U32.denote}
    {hdr : (CryptoVerification.E2E.Costed.hdrT (ℓ := ℓ)).denote} :
    (if b1 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
     else if b2 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
     else (e2ePureOps ℓ).eval .wrapPreKeyWire (regA, (hdr, ct))) =
      (e2ePureOps ℓ).eval .wrapWhisperWire ct ∨
    ∃ r h, (if b1 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
     else if b2 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
     else (e2ePureOps ℓ).eval .wrapPreKeyWire (regA, (hdr, ct))) =
      (e2ePureOps ℓ).eval .wrapPreKeyWire (r, (h, ct)) := by
  cases b1 <;> cases b2
  · exact Or.inr ⟨regA, hdr, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

private theorem wire_some_bits_le {S : Setup} {ℓ : ℕ}
    (idx : ℕ) (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hsq : (∃ x, sq = .inl (.inl (.inl (.inl x)))) ∨ (∃ x, sq = .inl (.inl (.inl (.inr x)))))
    (ct wire : Bytes)
    (hwire : wire = (e2ePureOps ℓ).eval .wrapWhisperWire ct ∨
      ∃ regA hdr, wire = (e2ePureOps ℓ).eval .wrapPreKeyWire (regA, (hdr, ct))) :
    let gq : (BhCliGA S ℓ).Domain := Sum.inr ⟨idx, sq⟩
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
      (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq
        (.inr (some wire, (none, none))))).length ≤ cliHop1KeygenTightRespBound S ℓ gq := by
  have hw_bits : (BitCodec.encode (some wire)).length ≤ 18 * ℓ + 2 ^ 15 := by
    have hs_w : (BitCodec.encode (some wire)).length = 9 * wire.length + 2 := by
      change (true :: BitCodec.encode wire).length = _
      rw [List.length_cons, encode_bytes_length]
    rcases hwire with rfl | ⟨regA, hdr, rfl⟩
    · have hl := wrapWhisperWire_length_le_tight (ℓ := ℓ) ct; omega
    · have hl := wrapPreKeyWire_length_le (ℓ := ℓ) (regA, (hdr, ct)); omega
  rcases hsq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hw_bits

private theorem rr_bits_le {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    (idx : ℕ) (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hsq : (∃ x, sq = .inl (.inl (.inr x))) ∨ (∃ x, sq = .inl (.inr x)))
    (rr : Option (CryptoVerification.E2E.Costed.recvResultT (ℓ := ℓ)).denote)
    (hrr : rrFitsW w (rr.map (_root_.ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) :
    let gq : (BhCliGA S ℓ).Domain := Sum.inr ⟨idx, sq⟩
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
      (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq
        (.inr (none, (rr, none))))).length ≤ cliHop1KeygenTightRespBound S ℓ gq := by
  have hNat386 : ∀ {k : ℕ}, Fits w k → (BitCodec.encode k).length ≤ 386 := fun {k} hk => by
    have hk' : k < 2 ^ 192 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hwWin.2)
    have := natToBits_len_le_of_lt_pow_local 192 k hk'
    have := encode_nat_len_formula k
    omega
  have hle : (BitCodec.encode (rr.map (CryptoVerification.E2E.Costed.recvResultDec (ℓ := ℓ)))).length ≤
      8 * ℓ + 1024 := by
    cases rr with
    | none =>
        change ([false] : List Bool).length ≤ 8 * ℓ + 1024
        rw [List.length_singleton]; omega
    | some r =>
        rcases r with ⟨⟩ | ⟨t, i, m?⟩
        · change (true :: [false]).length ≤ 8 * ℓ + 1024
          simp only [List.length_cons, List.length_nil]; omega
        · dsimp only [rrFitsW, Option.map, _root_.ReductionDsl.recvResultDec] at hrr
          have htL := hNat386 hrr.1
          have hiL := hNat386 hrr.2
          have hmL : (BitCodec.encode m?).length ≤ 8 * ℓ + 1 := by
            cases m? with
            | none => change ([false] : List Bool).length ≤ _; rw [List.length_singleton]; omega
            | some m =>
                change (true :: BitCodec.encode m).length ≤ _
                rw [List.length_cons, encode_plain_length ℓ m]
          change (true :: true :: (BitCodec.encode t ++ (BitCodec.encode i ++ BitCodec.encode m?))).length ≤
            8 * ℓ + 1024
          simp only [List.length_cons, List.length_append]
          omega
  rcases hsq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hle

private theorem resp_bits_dlArmKeygen {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hDl : ∀ x y, A (.inl (.inr (.inr .dl))) x y →
      rrFitsW w (y.map (_root_.ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := X25519Pt))))
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat CryptoVerification.E2E.Costed.smQT).denote)
    (rest1 rest2 dlP : _)
    (idx : ℕ) (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hsq : ∃ x, sq = .inl (.inl (.inr x)))
    {y : (Ty.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons dlP (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))))) :
    let gq : (BhCliGA S ℓ).Domain := Sum.inr ⟨idx, sq⟩
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
      (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq y.1)).length ≤
      cliHop1KeygenTightRespBound S ℓ gq := by
  let hw0 := hwPos hwWin
  have hNone := smRdec_none_bits_le (S := S) (ℓ := ℓ) idx sq
  unfold cliAdapterDlArmKeygen at hy
  rcases mem_gsupp_wireEval_ite hy with ⟨_, hy1⟩ | ⟨_, hy1⟩
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rw [eq_of_mem_gsupp_wireEval_ret hy2]; exact hNone
    · rcases mem_gsupp_wireEval_caseOpt hy2 with ⟨_, hy3⟩ | ⟨_, _, hy3⟩
      · rw [eq_of_mem_gsupp_wireEval_ret hy3]; exact hNone
      · rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨_, _, hy4⟩
        · rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨_, _, hy5⟩
          · obtain ⟨_, _, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hNone
          · rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨_, _, hy6⟩
            · rcases mem_gsupp_wireEval_ite hy6 with ⟨_, hy7⟩ | ⟨_, hy7⟩
              · obtain ⟨_, _, hy8⟩ := mem_gsupp_wireEval_bind_query hy7
                rw [eq_of_mem_gsupp_wireEval_ret hy8]; exact hNone
              · obtain ⟨rr, hrr, hy8⟩ := mem_gsupp_wireEval_bind_query hy7
                rw [eq_of_mem_gsupp_wireEval_ret hy8]
                exact rr_bits_le hwWin idx sq (Or.inl hsq) rr
                  (hDl _ rr ((e2eAnsPred_dl_iff S ℓ w hw0 A _ rr).1 hrr))
            · obtain ⟨_, _, hy7⟩ := mem_gsupp_wireEval_bind_query hy6
              rw [eq_of_mem_gsupp_wireEval_ret hy7]; exact hNone
        · rcases mem_gsupp_wireEval_ite hy4 with ⟨_, hy5⟩ | ⟨_, hy5⟩
          · obtain ⟨_, _, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hNone
          · rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨_, _, hy6⟩
            · obtain ⟨_, _, hy7⟩ := mem_gsupp_wireEval_bind_query hy6
              rw [eq_of_mem_gsupp_wireEval_ret hy7]; exact hNone
            · have hy7 := mem_gsupp_wireEval_bind_ret (mem_gsupp_wireEval_bind_ret hy6)
              obtain ⟨rr, hrr, hy8⟩ := mem_gsupp_wireEval_bind_query hy7
              rw [eq_of_mem_gsupp_wireEval_ret hy8]
              exact rr_bits_le hwWin idx sq (Or.inl hsq) rr
                (hDl _ rr ((e2eAnsPred_dl_iff S ℓ w hw0 A _ rr).1 hrr))
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · obtain ⟨rr, hrr, hy4⟩ := mem_gsupp_wireEval_bind_query hy3
        rw [eq_of_mem_gsupp_wireEval_ret hy4]
        exact rr_bits_le hwWin idx sq (Or.inl hsq) rr
          (hDl _ rr ((e2eAnsPred_dl_iff S ℓ w hw0 A _ rr).1 hrr))
      · rw [eq_of_mem_gsupp_wireEval_ret hy3]; exact hNone
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · rw [eq_of_mem_gsupp_wireEval_ret hy3]; exact hNone
      · have hy4 := mem_gsupp_wireEval_bind_ret hy3
        obtain ⟨rr, hrr, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
        rw [eq_of_mem_gsupp_wireEval_ret hy5]
        exact rr_bits_le hwWin idx sq (Or.inl hsq) rr
          (hDl _ rr ((e2eAnsPred_dl_iff S ℓ w hw0 A _ rr).1 hrr))

private theorem resp_bits_ijArmKeygen {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hIj : ∀ x y, A (.inl (.inr (.inr .ij))) x y →
      rrFitsW w (y.map (_root_.ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := X25519Pt))))
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat CryptoVerification.E2E.Costed.smQT).denote)
    (rest1 rest2 rest3 ijP : _)
    (idx : ℕ) (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hsq : ∃ x, sq = .inl (.inr x))
    {y : (Ty.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
          (.cons isq (.cons s (.cons qv .nil))))))))) :
    let gq : (BhCliGA S ℓ).Domain := Sum.inr ⟨idx, sq⟩
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
      (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq y.1)).length ≤
      cliHop1KeygenTightRespBound S ℓ gq := by
  let hw0 := hwPos hwWin
  have hNone := smRdec_none_bits_le (S := S) (ℓ := ℓ) idx sq
  unfold cliAdapterIjArmKeygen at hy
  rcases mem_gsupp_wireEval_ite hy with ⟨_, hy1⟩ | ⟨_, hy1⟩
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rcases mem_gsupp_wireEval_caseOpt hy2 with ⟨_, hy3⟩ | ⟨_, _, hy3⟩
      · obtain ⟨_, _, hy4⟩ := mem_gsupp_wireEval_bind_query hy3
        rw [eq_of_mem_gsupp_wireEval_ret hy4]; exact hNone
      · rcases mem_gsupp_wireEval_ite hy3 with ⟨_, hy4⟩ | ⟨_, hy4⟩
        · rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨_, _, hy5⟩
          · rw [eq_of_mem_gsupp_wireEval_ret hy5]; exact hNone
          · rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨_, _, hy6⟩
            · rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hNone
            · rcases mem_gsupp_wireEval_ite hy6 with ⟨_, hy7⟩ | ⟨_, hy7⟩
              · obtain ⟨_, _, hy8⟩ := mem_gsupp_wireEval_bind_query hy7
                rw [eq_of_mem_gsupp_wireEval_ret hy8]; exact hNone
              · rcases mem_gsupp_wireEval_caseOpt hy7 with ⟨_, hy8⟩ | ⟨_, _, hy8⟩
                · obtain ⟨_, _, hy9⟩ := mem_gsupp_wireEval_bind_query hy8
                  rw [eq_of_mem_gsupp_wireEval_ret hy9]; exact hNone
                · rcases mem_gsupp_wireEval_ite hy8 with ⟨_, hy9⟩ | ⟨_, hy9⟩
                  · obtain ⟨rr, hrr, hy10⟩ := mem_gsupp_wireEval_bind_query hy9
                    rw [eq_of_mem_gsupp_wireEval_ret hy10]
                    exact rr_bits_le hwWin idx sq (Or.inr hsq) rr
                      (hIj _ rr ((e2eAnsPred_ij_iff S ℓ w hw0 A _ rr).1 hrr))
                  · rcases mem_gsupp_wireEval_caseOpt hy9 with ⟨_, hy10⟩ | ⟨_, _, hy10⟩ <;>
                      (obtain ⟨rr, hrr, hy11⟩ := mem_gsupp_wireEval_bind_query hy10;
                       rw [eq_of_mem_gsupp_wireEval_ret hy11];
                       exact rr_bits_le hwWin idx sq (Or.inr hsq) rr
                         (hIj _ rr ((e2eAnsPred_ij_iff S ℓ w hw0 A _ rr).1 hrr)))
        · obtain ⟨_, _, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
          rw [eq_of_mem_gsupp_wireEval_ret hy5]; exact hNone
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨_, _, hy4⟩
        · rcases mem_gsupp_wireEval_ite hy4 with ⟨_, hy5⟩ | ⟨_, hy5⟩ <;>
            (obtain ⟨rr, hrr, hy6⟩ := mem_gsupp_wireEval_bind_query hy5;
             rw [eq_of_mem_gsupp_wireEval_ret hy6];
             exact rr_bits_le hwWin idx sq (Or.inr hsq) rr
               (hIj _ rr ((e2eAnsPred_ij_iff S ℓ w hw0 A _ rr).1 hrr)))
        · obtain ⟨rr, hrr, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
          rw [eq_of_mem_gsupp_wireEval_ret hy5]
          exact rr_bits_le hwWin idx sq (Or.inr hsq) rr
            (hIj _ rr ((e2eAnsPred_ij_iff S ℓ w hw0 A _ rr).1 hrr))
      · obtain ⟨_, _, hy4⟩ := mem_gsupp_wireEval_bind_query hy3
        rw [eq_of_mem_gsupp_wireEval_ret hy4]; exact hNone
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rw [eq_of_mem_gsupp_wireEval_ret hy2]; exact hNone
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨_, _, hy4⟩
        · rcases mem_gsupp_wireEval_ite hy4 with ⟨_, hy5⟩ | ⟨_, hy5⟩
          · obtain ⟨rr, hrr, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rw [eq_of_mem_gsupp_wireEval_ret hy6]
            exact rr_bits_le hwWin idx sq (Or.inr hsq) rr
              (hIj _ rr ((e2eAnsPred_ij_iff S ℓ w hw0 A _ rr).1 hrr))
          · have hy6 := mem_gsupp_wireEval_bind_ret hy5
            obtain ⟨rr, hrr, hy7⟩ := mem_gsupp_wireEval_bind_query hy6
            rw [eq_of_mem_gsupp_wireEval_ret hy7]
            exact rr_bits_le hwWin idx sq (Or.inr hsq) rr
              (hIj _ rr ((e2eAnsPred_ij_iff S ℓ w hw0 A _ rr).1 hrr))
        · have hy5 := mem_gsupp_wireEval_bind_ret hy4
          obtain ⟨rr, hrr, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
          rw [eq_of_mem_gsupp_wireEval_ret hy6]
          exact rr_bits_le hwWin idx sq (Or.inr hsq) rr
            (hIj _ rr ((e2eAnsPred_ij_iff S ℓ w hw0 A _ rr).1 hrr))
      · rw [eq_of_mem_gsupp_wireEval_ret hy3]; exact hNone

private theorem resp_bits_e2e_handle_keygen (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote)
    (gq : (BhCliGA S ℓ).Domain)
    {y : (Ty.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)))) :
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
      (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq y.1)).length ≤
      cliHop1KeygenTightRespBound S ℓ gq := by
  let hw0 := hwPos hwWin
  obtain ⟨hKi, hCtl, _, _, hDl, hIj, hCr⟩ := hA
  have hw192 : w ≤ 192 := hwWin.2
  let qv : (e2eBhAdapterCodec S ℓ).Q.denote :=
    (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)
  unfold cliAdapterHop1KeygenHandle at hy
  rcases mem_gsupp_wireEval_caseSum hy with ⟨kc, hqv, hy1⟩ | ⟨isq, hisq, hy1⟩
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hqv
    unfold cliAdapterKiOrCtlArmHop1Keygen at hy1
    rcases mem_gsupp_wireEval_caseSum hy1 with ⟨kq, hkc, hy2⟩ | ⟨sid, hkc, hy2⟩
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hkc
      have hgq_ki : ∃ q_ki, gq = .inl (.inl q_ki) := by
        rw [hkc] at hqv
        rcases gq with (q_ki | _) | _
        · exact ⟨q_ki, rfl⟩
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
      obtain ⟨q_ki, rfl⟩ := hgq_ki
      have hNoneKi : (BitCodec.encode (KeyIndResponse.noneResp)).length ≤ 2 ^ 17 := by
        have h2 : (BitCodec.encode (KeyIndResponse.noneResp)).length = 2 := by
          change (BitCodec.encode (0 : ℕ)).length = 2
          rw [encode_nat_len_formula 0]
          simp [_root_.MainSecurity.natToBits]
        rw [h2]; decide
      have hKeyIndRdecEq : ∀ kr : CryptoVerification.E2E.Costed.keyIndRT.denote,
          CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) kr =
            _root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) kr := fun kr => by
        rcases kr with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _ <;> rfl
      rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · obtain ⟨kr, hkr, hy4⟩ := mem_gsupp_wireEval_bind_query hy3
        rw [eq_of_mem_gsupp_wireEval_ret hy4]
        have hklen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr)
        change (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) kr)).length ≤ 2 ^ 17
        rw [hKeyIndRdecEq]
        exact hklen
      · rcases mem_gsupp_wireEval_ite hy3 with ⟨_, hy4⟩ | ⟨_, hy4⟩
        · rw [eq_of_mem_gsupp_wireEval_ret hy4]; exact hNoneKi
        · rcases mem_gsupp_wireEval_caseSum hy4 with ⟨u, _, hy5⟩ | ⟨rest, _, hy5⟩
          · obtain ⟨kr, hkr, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            have hklen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr)
            rcases mem_gsupp_wireEval_caseSum hy6 with ⟨u0, _, hy7⟩ | ⟨r1, hkr1, hy7⟩
            · rw [eq_of_mem_gsupp_wireEval_ret hy7]; exact hNoneKi
            · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hkr1
              rcases mem_gsupp_wireEval_caseSum hy7 with ⟨p, hr1p, hy8⟩ | ⟨r2, _, hy8⟩
              · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hr1p
                obtain ⟨_, hy9⟩ := mem_gsupp_wireEval_bind_sample hy8
                rw [eq_of_mem_gsupp_wireEval_ret hy9]
                have hkrEq : kr = .inr (.inl p) := by rw [hkr1, hr1p]
                change (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ)
                  (.inr (.inl p)))).length ≤ 2 ^ 17
                rw [← hkrEq, hKeyIndRdecEq]
                exact hklen
              · rw [eq_of_mem_gsupp_wireEval_ret hy8]
                have hUp := encode_translateKeyIndRUpExpr_len_le (ℓ := ℓ)
                  (decT := x25519DecT) (encT := x25519EncT) .v2
                  (.cons r2 (.cons r1 (.cons kr (.cons u (.cons kq
                    (.cons kc (.cons s₀ (.cons qv .nil))))))))
                dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hUp
                change (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ)
                  ((translateKeyIndRUpExpr .v2).eval _))).length ≤ 2 ^ 17
                exact hUp.trans hklen
          · obtain ⟨kr, hkr, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rw [eq_of_mem_gsupp_wireEval_ret hy6]
            have hklen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr)
            have hUp := encode_translateKeyIndRUpExpr_len_le (ℓ := ℓ)
              (decT := x25519DecT) (encT := x25519EncT) .v0
              (.cons kr (.cons rest (.cons kq (.cons kc (.cons s₀ (.cons qv .nil))))))
            dsimp only [Expr.eval, Expr.v0, env_get_zero] at hUp
            change (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ)
              ((translateKeyIndRUpExpr .v0).eval _))).length ≤ 2 ^ 17
            exact hUp.trans hklen
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hkc
      have hgq_ctl : ∃ cq, gq = .inl (.inr cq) := by
        rw [hkc] at hqv
        rcases gq with (_ | cq) | _
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
        · exact ⟨cq, rfl⟩
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
      obtain ⟨cq, rfl⟩ := hgq_ctl
      obtain ⟨rCtl, hrCtl, hy3⟩ := mem_gsupp_wireEval_bind_query hy2
      have hclen := hCtl sid rCtl ((e2eAnsPred_ctl_iff S ℓ w hw0 A sid rCtl).1 hrCtl)
      rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨hrNone, hy4⟩ | ⟨idx0, hrSome, hy4⟩
      · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hrNone
        rw [eq_of_mem_gsupp_wireEval_ret hy4]
        change ([false] : List Bool).length ≤ 512
        rw [List.length_singleton]; decide
      · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hrSome
        subst hrSome
        rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨_, _, hy5⟩ <;>
          (rw [eq_of_mem_gsupp_wireEval_ret hy5];
           change (BitCodec.encode (some idx0)).length ≤ 512;
           omega)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hisq
    have hgq_inr : ∃ idx sq, gq = .inr ⟨idx, sq⟩ ∧
        isq = (min idx (2 ^ (w - 2)), CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq) := by
      rcases gq with (_ | _) | ⟨idx, sq⟩
      · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hisq; cases hisq
      · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hisq; cases hisq
      · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hisq
        exact ⟨idx, sq, rfl, Sum.inr.inj hisq.symm⟩
    obtain ⟨idx, sq, rfl, hisq_eq⟩ := hgq_inr
    have hNone := smRdec_none_bits_le (S := S) (ℓ := ℓ) idx sq
    rcases mem_gsupp_wireEval_ite hy1 with ⟨_, hy2⟩ | ⟨_, hy2⟩
    · unfold cliAdapterSmDispatchKeygen at hy2
      rcases mem_gsupp_wireEval_caseSum hy2 with ⟨trP, hsq1, hy3⟩ | ⟨rest1, hsq1, hy3⟩
      · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq1
        have hsq_tr : ∃ x, sq = .inl (.inl (.inl (.inl x))) := by
          have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq :=
            congrArg Prod.snd hisq_eq
          rw [h2] at hsq1
          rcases sq with (((x | _) | _) | _) | _
          · exact ⟨x, rfl⟩
          all_goals (dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1)
        unfold cliAdapterTrArmKeygen at hy3
        rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨inst, _, hy4⟩
        · rw [eq_of_mem_gsupp_wireEval_ret hy4]; exact hNone
        · obtain ⟨ctOpt, _, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
          rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨ct, hctEq, hy6⟩
          · rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hNone
          · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hctEq
            subst hctEq
            have hy1 := congrArg Prod.fst (eq_of_mem_gsupp_wireEval_ret hy6)
            rw [hy1]
            refine wire_some_bits_le idx sq (Or.inl hsq_tr) ct _ ?_
            dsimp only [adapterPureOp, e2eAdapterOps, Ops.sum,
              Expr.eval, Expr.v0, Expr.v2, Expr.v3, Expr.v4, Expr.v5, env_get_zero, env_get_succ]
            exact ite_wire_cases
      · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq1
        rcases mem_gsupp_wireEval_caseSum hy3 with ⟨chP, hsq2, hy4⟩ | ⟨rest2, hsq2, hy4⟩
        · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq2
          have hsq_ch : ∃ x, sq = .inl (.inl (.inl (.inr x))) := by
            have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq :=
              congrArg Prod.snd hisq_eq
            rw [h2, hsq2] at hsq1
            rcases sq with (((_ | x) | _) | _) | _
            · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
            · exact ⟨x, rfl⟩
            all_goals (dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1)
          unfold cliAdapterChArmKeygen at hy4
          rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨inst, _, hy5⟩
          · rw [eq_of_mem_gsupp_wireEval_ret hy5]; exact hNone
          · obtain ⟨ctOpt, _, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rcases mem_gsupp_wireEval_caseOpt hy6 with ⟨_, hy7⟩ | ⟨ct, hctEq, hy7⟩
            · rw [eq_of_mem_gsupp_wireEval_ret hy7]; exact hNone
            · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hctEq
              subst hctEq
              have hy1 := congrArg Prod.fst (eq_of_mem_gsupp_wireEval_ret hy7)
              rw [hy1]
              refine wire_some_bits_le idx sq (Or.inr hsq_ch) ct _ ?_
              dsimp only [adapterPureOp, e2eAdapterOps, Ops.sum,
                Expr.eval, Expr.v0, Expr.v2, Expr.v3, Expr.v5, Expr.v6, env_get_zero, env_get_succ]
              exact ite_wire_cases
        · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq2
          rcases mem_gsupp_wireEval_caseSum hy4 with ⟨dlP, hsq3, hy5⟩ | ⟨rest3, hsq3, hy5⟩
          · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq3
            have hsq_dl : ∃ x, sq = .inl (.inl (.inr x)) := by
              have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq :=
                congrArg Prod.snd hisq_eq
              rw [h2, hsq2, hsq3] at hsq1
              rcases sq with (((_ | _) | x) | _) | _
              · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
              · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
              · exact ⟨x, rfl⟩
              all_goals (dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1)
            exact resp_bits_dlArmKeygen hwWin (fun x y h => (hDl x y h).2) s₀ qv isq rest1 rest2
              dlP idx sq hsq_dl hy5
          · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq3
            rcases mem_gsupp_wireEval_caseSum hy5 with ⟨ijP, hsq4, hy6⟩ | ⟨crP, hsq4, hy6⟩
            · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq4
              have hsq_ij : ∃ x, sq = .inl (.inr x) := by
                have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq :=
                  congrArg Prod.snd hisq_eq
                rw [h2, hsq2, hsq3, hsq4] at hsq1
                rcases sq with (((_ | _) | _) | x) | _
                · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
                · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
                · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
                · exact ⟨x, rfl⟩
                · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
              exact resp_bits_ijArmKeygen hwWin (fun x y h => (hIj x y h).2) s₀ qv isq rest1 rest2
                rest3 ijP idx sq hsq_ij hy6
            · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq4
              have hsq_cr : ∃ x, sq = .inr x := by
                have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq :=
                  congrArg Prod.snd hisq_eq
                rw [h2, hsq2, hsq3, hsq4] at hsq1
                rcases sq with (((_ | _) | _) | _) | x
                · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
                · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
                · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
                · dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1
                · exact ⟨x, rfl⟩
              obtain ⟨p_cr, rfl⟩ := hsq_cr
              unfold adapterCrArm at hy6
              rcases mem_gsupp_wireEval_caseOpt hy6 with ⟨_, hy7⟩ | ⟨inst, _, hy7⟩
              · rw [eq_of_mem_gsupp_wireEval_ret hy7]; exact hNone
              · obtain ⟨gOpt, hgOpt, hy8⟩ := mem_gsupp_wireEval_bind_query hy7
                rcases mem_gsupp_wireEval_caseOpt hy8 with ⟨_, hy9⟩ | ⟨gSt, hgEq, hy9⟩
                · rw [eq_of_mem_gsupp_wireEval_ret hy9]; exact hNone
                · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hgEq
                  subst hgEq
                  have hg_bits :=
                    hCr _ (some gSt) ((e2eAnsPred_cr_iff S ℓ w hw0 A _ (some gSt)).1 hgOpt)
                  have hs_g : (BitCodec.encode (some gSt)).length =
                      (BitCodec.encode gSt).length + 1 := by
                    change (true :: BitCodec.encode gSt).length = _; exact List.length_cons
                  rw [eq_of_mem_gsupp_wireEval_ret hy9]
                  have hbs :=
                    encode_e2eEncodeSessionRecord_length_le (ℓ := ℓ) (Pt := X25519Pt) (inst.1, gSt)
                  dsimp only at hbs
                  change (true :: BitCodec.encode
                    (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) (inst.1, gSt))).length ≤
                    18 * ℓ + 2 ^ 26 + 2 ^ 23
                  rw [List.length_cons]
                  linarith
    · rw [eq_of_mem_gsupp_wireEval_ret hy2]; exact hNone

end WireQDomAndRespBitsE2E

/-! ## §3. `e2e`-Level `exprWork` & `dynX` Step-Budget Bounds for `cliAdapterHop1KeygenProg` -/

section StepBudgetsE2E

private theorem exprCalls_true_local {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls (fun _ _ => True) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => trivial
  | _, _, .op _ a, ρ => ⟨exprCalls_true_local a ρ, trivial⟩
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => exprCalls_true_local a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ =>
      ⟨exprCalls_true_local a ρ, exprCalls_true_local b ρ⟩
  | _, _, .letE a b, ρ => ⟨exprCalls_true_local a ρ, exprCalls_true_local b (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ =>
      ⟨exprCalls_true_local c ρ, exprCalls_true_local a ρ, exprCalls_true_local b ρ⟩
  | _, _, .caseOpt e n s, ρ =>
      ⟨exprCalls_true_local e ρ, by
        cases e.eval ρ with
        | none => exact exprCalls_true_local n ρ
        | some v => exact exprCalls_true_local s (.cons v ρ)⟩
  | _, _, .caseSum e l r, ρ =>
      ⟨exprCalls_true_local e ρ, by
        cases e.eval ρ with
        | inl a => exact exprCalls_true_local l (.cons a ρ)
        | inr b => exact exprCalls_true_local r (.cons b ρ)⟩
  | _, _, .findB _ l q, ρ | _, _, .anyB _ l q, ρ | _, _, .mapB _ l q, ρ =>
      ⟨exprCalls_true_local l ρ, fun x _ => exprCalls_true_local q (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, ρ =>
      ⟨exprCalls_true_local l ρ, exprCalls_true_local z ρ, by
        have hall : ∀ (xs : List _) (acc0 : _),
            Computational.Proofs.ReductionDsl.CostAlg.IoWork.foldrAll
              (fun x acc => f.eval (.cons x (.cons acc ρ)))
              (fun x acc =>
                Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls (fun _ _ => True) f
                  (.cons x (.cons acc ρ))) xs acc0 := by
          intro xs
          induction xs with
          | nil => intro _; trivial
          | cons x xs ih => intro acc0; exact ⟨exprCalls_true_local f _, ih _⟩
        exact hall _ _⟩

private theorem hop1Keygen_exactX_le_dynX {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) Γ t)
    (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hwWin)) cm)
    (ρ : Env Γ) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    exactX A E EC cm ρ ≤
      dynX A (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6)
        (fun g x => qc.XQ g x + 6)) cm ρ := by
  exact exactX_le_dynX_size_on A (hop1EMF ℓ w)
    (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA)
    (hop1EMF_opTableOKSize ℓ w hwWin)
    (fun _ _ => 6) (fun g x => qc.XQ g x + 6)
    (fun _ _ => True)
    (fun e ρ' _ => exprCalls_true_local e ρ')
    (fun s' _ e ρ' _ => by
      change (adapterSampCodeR S ℓ w (hwPos hwWin)).XS s' (e.eval ρ') + 6 ≤ 6
      have h0 : (adapterSampCodeR S ℓ w (hwPos hwWin)).XS s' (e.eval ρ') = 0 := by
        unfold adapterSampCodeR
        exact unifSampCodeR_XS _ rfl s' (e.eval ρ')
      rw [h0])
    (fun _ _ _ _ _ => le_rfl)
    cm hU ρ (sitesOK_true A cm ρ)

private def noOps {S₀ : Sig} {O : Ops S₀} : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => noOps a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => noOps a && noOps b
  | _, _, .ite c a b | _, _, .tset c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b => noOps c && (noOps a && noOps b)

private theorem exprOps_false_of_noOps {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      noOps e = true → Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps (fun _ => False) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ _, h => nomatch h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprOps_false_of_noOps a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h =>
      let ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      ⟨exprOps_false_of_noOps a ha, exprOps_false_of_noOps b hb⟩
  | _, _, .ite c a b, h | _, _, .tset c a b, h | _, _, .caseOpt c a b, h
  | _, _, .caseSum c a b, h | _, _, .foldrB _ c a b, h =>
      let ⟨hc, hab⟩ := Bool.and_eq_true_iff.1 h
      let ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hab
      ⟨exprOps_false_of_noOps c hc, exprOps_false_of_noOps a ha, exprOps_false_of_noOps b hb⟩

private theorem exprWork_eq_zero_of_noOps {S₀ : Sig} {O : Ops S₀}
    (wF : ∀ p, (O.dom p).denote → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) (h : noOps e = true) : exprWork wF e ρ = 0 :=
  Nat.eq_zero_of_le_zero ((exprWork_le_cost_on (cOp := 0) (P := fun _ => False)
    (fun _ hf => False.elim hf) e (exprOps_false_of_noOps e h) ρ).trans_eq (Nat.zero_mul _))

private theorem csSup_image_le_of_forall {α : Type} {S₀ : Set α} (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ S₀, f x ≤ B) : sSup (f '' S₀) ≤ B := by
  by_cases hne : (f '' S₀).Nonempty
  · exact csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]; exact Nat.zero_le B

private theorem dynX_ite_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    {B₀ B : ℕ}
    (hb : exprWork W.f b ρ ≤ B₀)
    (hc : b.eval ρ = true → dynX A W c ρ ≤ B)
    (hd : b.eval ρ = false → dynX A W d ρ ≤ B) :
    dynX A W (.ite b c d) ρ ≤ B₀ + B := by
  dsimp only [dynX]
  refine Nat.add_le_add hb ?_
  cases h : b.eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hd h
  · simp only [↓reduceIte]; exact hc h

private theorem dynX_caseOpt_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ (.opt u)}
    {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ} {B₀ B : ℕ}
    (he : exprWork W.f e ρ ≤ B₀)
    (hn : e.eval ρ = none → dynX A W n ρ ≤ B)
    (hs : ∀ x, e.eval ρ = some x → dynX A W s (.cons x ρ) ≤ B) :
    dynX A W (.caseOpt e n s) ρ ≤ B₀ + B := by
  dsimp only [dynX]
  refine Nat.add_le_add he ?_
  cases h : e.eval ρ with
  | none => exact hn h
  | some x => exact hs x h

private theorem dynX_caseSum_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ} {B₀ B : ℕ}
    (he : exprWork W.f e ρ ≤ B₀)
    (hl : ∀ x, e.eval ρ = .inl x → dynX A W l (.cons x ρ) ≤ B)
    (hr : ∀ y, e.eval ρ = .inr y → dynX A W r (.cons y ρ) ≤ B) :
    dynX A W (.caseSum e l r) ρ ≤ B₀ + B := by
  dsimp only [dynX]
  refine Nat.add_le_add he ?_
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr y => exact hr y h

private theorem dynX_bind_query_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {g : I.Tag} {e : Expr O Γ (I.dom g)}
    {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (heq : exprWork W.f e ρ + W.q g (e.eval ρ) ≤ B₁)
    (hk : ∀ y, A g (e.eval ρ) y → dynX A W k (.cons y ρ) ≤ B₂) :
    dynX A W (.bind (.query g e) k) ρ ≤ B₁ + B₂ := by
  dsimp only [dynX]
  refine Nat.add_le_add heq (csSup_image_le_of_forall _ B₂ fun y hy => ?_)
  exact hk y (gsupp_query_inr_subset _ g (e.eval ρ) hy)

private theorem dynX_bind_ret_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ u}
    {k : Comp O I (u :: Γ) t} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (he : exprWork W.f e ρ ≤ B₁)
    (hk : dynX A W k (.cons (e.eval ρ) ρ) ≤ B₂) :
    dynX A W (.bind (.ret e) k) ρ ≤ B₁ + B₂ := by
  dsimp only [dynX]
  refine Nat.add_le_add he (csSup_image_le_of_forall _ B₂ fun x hx => ?_)
  rwa [(mem_gsupp_pure_iff _ _).1 hx]

private theorem dynX_bind_sample_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)}
    {k : Comp O I (I.smp.sTy s :: Γ) t} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (hes : exprWork W.f e ρ + W.s s (e.eval ρ) ≤ B₁)
    (hk : ∀ x, dynX A W k (.cons x ρ) ≤ B₂) :
    dynX A W (.bind (.sample s e) k) ρ ≤ B₁ + B₂ := by
  dsimp only [dynX]
  exact Nat.add_le_add hes (csSup_image_le_of_forall _ B₂ fun x _ => hk x)

private theorem bhQueryKind_eq_one_iff {S : Setup} {ℓ : ℕ} (gq : (BhCliGA S ℓ).Domain) :
    bhQueryKind gq = 1 → ∃ sec, gq = .inl (.inl (.roQuery sec)) := by
  rcases gq with (q_ki | _) | _
  · cases q_ki <;> intro h <;> first | exact ⟨_, rfl⟩ | cases h
  · intro h; cases h
  · intro h; cases h

private theorem exprWork_isRoQueryExpr_zero {S : Setup} {ℓ w : ℕ}
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (ρ : Env Γ) (he : noOps e = true) :
    exprWork (e2eOpWeight ℓ w) (isRoQueryExpr e) ρ = 0 := by
  refine exprWork_eq_zero_of_noOps _ _ _ ?_
  unfold isRoQueryExpr
  simp only [noOps, Expr.v0, Bool.and_true]
  exact he

private theorem kind1_budget_arith {w n ℓ qep cH xs k16 k200 : ℕ}
    (hw : w ≤ 192) (hcH : cH ≤ 200) (hxs : xs ≤ 97 * (n + 1) + 60000006)
    (_hk16 : k16 = 16384) (_hk200 : k200 = 200) :
    (bhQueryTD w n + 5) + (35 * cH + xs) + (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
      k16 * k200 + 380 * (sessionIOBound ℓ qep n + 1) := by
  have hk_pos : 0 ≤ k16 * k200 := Nat.zero_le _
  unfold bhQueryTD cliNatTSS sessionIOBound sessionGameAnsBound sessionAnsSlack
  linarith

private theorem e2eOpWeight_other_eq (ℓ w : ℕ) (p : E2EPureOp)
    (hnb : ∀ m₁ m₂, p ≠ .bytesEq m₁ m₂)
    (hnp : ∀ m₁ m₂, p ≠ .pbytesEq m₁ m₂)
    (x : ((e2ePureOps ℓ).dom p).denote) :
    e2eOpWeight ℓ w (.inl p) x =
      1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p x := by
  dsimp only [e2eOpWeight]
  have hc := pureOp_cost_eq ℓ X25519Pt p
  dsimp only [Ops.cost, atomicPureOps, e2ePureOps] at hc
  have hsz : compSz ℓ X25519Pt w (ιPureOp p)
      (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)) =
      (atomicPureOps ℓ X25519Pt).ioW (ιPureOp p)
        (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)) := by
    cases p with
    | bytesEq m₁ m₂ => exact absurd rfl (hnb m₁ m₂)
    | pbytesEq m₁ m₂ => exact absurd rfl (hnp m₁ m₂)
    | _ => rfl
  have hio := pureOp_ioW_eq ℓ p x
  dsimp only [e2ePureOps] at hio ⊢
  rw [hc, hsz, hio]

private theorem exprWork_pureOp_eq (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (p : E2EPureOp)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p))
    (ρ : Env Γ)
    (hnb : ∀ m₁ m₂, p ≠ .bytesEq m₁ m₂)
    (hnp : ∀ m₁ m₂, p ≠ .pbytesEq m₁ m₂) :
    exprWork (e2eOpWeight ℓ w)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) p e) ρ =
      exprWork (e2eOpWeight ℓ w) e ρ +
        (1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p (e.eval ρ)) :=
  congrArg (exprWork (e2eOpWeight ℓ w) e ρ + ·)
    (e2eOpWeight_other_eq ℓ w p hnb hnp (e.eval ρ))

private theorem exprWork_pureOp_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (p : E2EPureOp)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p))
    (ρ : Env Γ) {B₁ B₂ : ℕ}
    (hnb : ∀ m₁ m₂, p ≠ .bytesEq m₁ m₂)
    (hnp : ∀ m₁ m₂, p ≠ .pbytesEq m₁ m₂)
    (he : exprWork (e2eOpWeight ℓ w) e ρ ≤ B₁)
    (hop : 1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p (e.eval ρ) ≤ B₂) :
    exprWork (e2eOpWeight ℓ w)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) p e) ρ ≤ B₁ + B₂ := by
  rw [exprWork_pureOp_eq ℓ w p e ρ hnb hnp]
  exact Nat.add_le_add he hop

private theorem e2eOpWeight_pbytesEq_le {ℓ w : ℕ} (hw64 : 64 ≤ w) (m₁ m₂ : ℕ+)
    (x : ((e2ePureOps ℓ).dom (.pbytesEq m₁ m₂)).denote)
    (ha : x.1.length ≤ 15000) :
    e2eOpWeight ℓ w (.inl (.pbytesEq m₁ m₂)) x ≤ 1600 * (m₁ + m₂) + 376000 := by
  rcases x with ⟨a, b⟩
  dsimp only at ha
  have hmin : min a.length b.length / w + 1 ≤ 235 := by
    have h1 : min a.length b.length ≤ 15000 := (Nat.min_le_left _ _).trans ha
    have h2 : min a.length b.length / w ≤ 15000 / 64 :=
      (Nat.div_le_div_right h1).trans (Nat.div_le_div_left hw64 (by norm_num))
    omega
  change 1600 * (m₁ + m₂) + 1600 * (min a.length b.length / w + 1) ≤ _
  omega

private theorem loopX_le_mul_on {α : Type} (K c : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs.take K, f x ≤ c) :
    Computational.Proofs.ReductionDsl.CostAlg.Work.loopX K xs f ≤ K * c := by
  unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum fun x hx => hf x hx
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  have h3 : (xs.take K).length ≤ K := List.length_take_le K xs
  exact (h1.trans_eq h2).trans (Nat.mul_le_mul_right c h3)

private theorem exprWork_letE_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {a : Expr O Γ u} {b : Expr O (u :: Γ) t} {ρ : Env Γ}
    {B₁ B₂ : ℕ} (ha : exprWork wF a ρ ≤ B₁) (hb : exprWork wF b (.cons (a.eval ρ) ρ) ≤ B₂) :
    exprWork wF (.letE a b) ρ ≤ B₁ + B₂ := Nat.add_le_add ha hb

private theorem exprWork_caseOpt_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ (.opt u)} {n : Expr O Γ t}
    {s : Expr O (u :: Γ) t} {ρ : Env Γ} {B₀ B : ℕ}
    (he : exprWork wF e ρ ≤ B₀) (hn : exprWork wF n ρ ≤ B)
    (hs : ∀ v, exprWork wF s (.cons v ρ) ≤ B) :
    exprWork wF (.caseOpt e n s) ρ ≤ B₀ + B := by
  dsimp only [exprWork]
  refine Nat.add_le_add he ?_
  cases e.eval ρ <;> [exact hn; exact hs _]

private theorem exprWork_caseSum_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Expr O (u₁ :: Γ) t} {r : Expr O (u₂ :: Γ) t} {ρ : Env Γ} {B₀ B : ℕ}
    (he : exprWork wF e ρ ≤ B₀)
    (hl : ∀ x, exprWork wF l (.cons x ρ) ≤ B)
    (hr : ∀ y, exprWork wF r (.cons y ρ) ≤ B) :
    exprWork wF (.caseSum e l r) ρ ≤ B₀ + B := by
  dsimp only [exprWork]
  refine Nat.add_le_add he ?_
  cases e.eval ρ <;> [exact hl _; exact hr _]

private theorem exprWork_ite_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t : Ty S₀} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ}
    {B₀ B : ℕ} (hc : exprWork wF c ρ ≤ B₀) (ha : exprWork wF a ρ ≤ B) (hb : exprWork wF b ρ ≤ B) :
    exprWork wF (.ite c a b) ρ ≤ B₀ + B :=
  Nat.add_le_add hc (Nat.max_le.2 ⟨ha, hb⟩)

private theorem exprWork_findB_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {u : Ty S₀} {K : ℕ} {l : Expr O Γ (.list u)}
    {q : Expr O (u :: Γ) .bool} {ρ : Env Γ} {B₀ c : ℕ}
    (hl : exprWork wF l ρ ≤ B₀)
    (hq : ∀ x ∈ (l.eval ρ).take K, exprWork wF q (.cons x ρ) ≤ c) :
    exprWork wF (.findB K l q) ρ ≤ B₀ + K * c :=
  Nat.add_le_add hl (loopX_le_mul_on K c (l.eval ρ) _ hq)

private theorem exprWork_anyB_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {u : Ty S₀} {K : ℕ} {l : Expr O Γ (.list u)}
    {q : Expr O (u :: Γ) .bool} {ρ : Env Γ} {B₀ c : ℕ}
    (hl : exprWork wF l ρ ≤ B₀)
    (hq : ∀ x ∈ (l.eval ρ).take K, exprWork wF q (.cons x ρ) ≤ c) :
    exprWork wF (.anyB K l q) ρ ≤ B₀ + K * c :=
  Nat.add_le_add hl (loopX_le_mul_on K c (l.eval ρ) _ hq)

private theorem exprWork_and_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {a b : Expr O Γ .bool} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (ha : exprWork wF a ρ ≤ B₁) (hb : exprWork wF b ρ ≤ B₂) :
    exprWork wF (.and a b) ρ ≤ B₁ + B₂ := Nat.add_le_add ha hb

private theorem exprWork_ite_zero_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t : Ty S₀} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ}
    {B : ℕ} (hc : exprWork wF c ρ = 0) (ha : exprWork wF a ρ ≤ B) (hb : exprWork wF b ρ ≤ B) :
    exprWork wF (.ite c a b) ρ ≤ B := by
  dsimp only [exprWork]
  rw [hc, Nat.zero_add]
  exact Nat.max_le.2 ⟨ha, hb⟩

private theorem exprWork_inr_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} {a : Expr O Γ t₂} {ρ : Env Γ}
    {B : ℕ} (ha : exprWork wF a ρ ≤ B) :
    exprWork wF (Expr.inr a : Expr O Γ (.sum t₁ t₂)) ρ ≤ B := ha

private theorem exprWork_inl_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} {a : Expr O Γ t₁} {ρ : Env Γ}
    {B : ℕ} (ha : exprWork wF a ρ ≤ B) :
    exprWork wF (Expr.inl a : Expr O Γ (.sum t₁ t₂)) ρ ≤ B := ha

private theorem exprWork_some_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t : Ty S₀} {a : Expr O Γ t} {ρ : Env Γ}
    {B : ℕ} (ha : exprWork wF a ρ ≤ B) :
    exprWork wF (.some a) ρ ≤ B := ha

private theorem exprWork_pair_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} {a : Expr O Γ t₁} {b : Expr O Γ t₂} {ρ : Env Γ}
    {B₁ B₂ : ℕ} (ha : exprWork wF a ρ ≤ B₁) (hb : exprWork wF b ρ ≤ B₂) :
    exprWork wF (.pair a b) ρ ≤ B₁ + B₂ := Nat.add_le_add ha hb

private theorem exprWork_add_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {a b : Expr O Γ .nat} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (ha : exprWork wF a ρ ≤ B₁) (hb : exprWork wF b ρ ≤ B₂) :
    exprWork wF (.add a b) ρ ≤ B₁ + B₂ := Nat.add_le_add ha hb

private theorem exprWork_mulK_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {k : ℕ} {a : Expr O Γ .nat} {ρ : Env Γ} {B : ℕ}
    (ha : exprWork wF a ρ ≤ B) : exprWork wF (.mulK k a) ρ ≤ B := ha

private theorem exprWork_divK_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {k : ℕ} {a : Expr O Γ .nat} {ρ : Env Γ} {B : ℕ}
    (ha : exprWork wF a ρ ≤ B) : exprWork wF (.divK k a) ρ ≤ B := ha

private theorem exprWork_modK_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {k : ℕ} {a : Expr O Γ .nat} {ρ : Env Γ} {B : ℕ}
    (ha : exprWork wF a ρ ≤ B) : exprWork wF (.modK k a) ρ ≤ B := ha

private theorem exprWork_eqN_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {a b : Expr O Γ .nat} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (ha : exprWork wF a ρ ≤ B₁) (hb : exprWork wF b ρ ≤ B₂) :
    exprWork wF (.eqN a b) ρ ≤ B₁ + B₂ := Nat.add_le_add ha hb

private theorem op_work_finEq (ℓ w : ℕ) {m : ℕ} (hm : m ≤ 2 ^ 32)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ
      (.prod (CryptoVerification.E2E.Costed.FinT m) (CryptoVerification.E2E.Costed.FinT m)))
    (ρ : Env Γ) (ha : noOps a = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.finEq m) a) ρ ≤ 10000 := by
  change exprWork (e2eOpWeight ℓ w) a ρ + e2eOpWeight ℓ w (.inl (.finEq m)) (a.eval ρ) ≤ 10000
  rw [exprWork_eq_zero_of_noOps _ a ρ ha, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w (.finEq m) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  rcases a.eval ρ with ⟨x, y⟩
  have hx : bits x.val / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le x.isLt (hm.trans (by norm_num)))
  have hy : bits y.val / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le y.isLt (hm.trans (by norm_num)))
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_finVal (ℓ w : ℕ) {m : ℕ} (hm : m ≤ 2 ^ 32)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.FinT m))
    (ρ : Env Γ) (ha : noOps a = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.finVal m) a) ρ ≤ 10000 := by
  change exprWork (e2eOpWeight ℓ w) a ρ + e2eOpWeight ℓ w (.inl (.finVal m)) (a.eval ρ) ≤ 10000
  rw [exprWork_eq_zero_of_noOps _ a ρ ha, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w (.finVal m) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  have hx : bits (a.eval ρ).val / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le (a.eval ρ).isLt (hm.trans (by norm_num)))
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
    Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_pu32OfNat (ℓ w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat)
    (ρ : Env Γ) {B : ℕ} (ha : exprWork (e2eOpWeight ℓ w) a ρ ≤ B) (hv : a.eval ρ < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .pu32OfNat a) ρ ≤ B + 10000 := by
  change exprWork (e2eOpWeight ℓ w) a ρ + e2eOpWeight ℓ w (.inl .pu32OfNat) (a.eval ρ) ≤ B + 10000
  rw [e2eOpWeight_other_eq ℓ w .pu32OfNat (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  have hx : bits (a.eval ρ) / 256 = 0 := bits_lt_256_of_lt_two_pow_192 hv
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_u32OfNat (ℓ w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat)
    (ρ : Env Γ) {B : ℕ} (ha : exprWork (e2eOpWeight ℓ w) a ρ ≤ B) (hv : a.eval ρ < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .u32OfNat a) ρ ≤ B + 10000 := by
  change exprWork (e2eOpWeight ℓ w) a ρ + e2eOpWeight ℓ w (.inl .u32OfNat) (a.eval ρ) ≤ B + 10000
  rw [e2eOpWeight_other_eq ℓ w .u32OfNat (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  have hx : bits (a.eval ρ) / 256 = 0 := bits_lt_256_of_lt_two_pow_192 hv
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_pu32Eq (ℓ w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ
      (.prod CryptoVerification.E2E.Costed.PU32 CryptoVerification.E2E.Costed.PU32))
    (ρ : Env Γ) {B : ℕ} (ha : exprWork (e2eOpWeight ℓ w) a ρ ≤ B) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .pu32Eq a) ρ ≤ B + 10000 := by
  change exprWork (e2eOpWeight ℓ w) a ρ + e2eOpWeight ℓ w (.inl .pu32Eq) (a.eval ρ) ≤ B + 10000
  rw [e2eOpWeight_other_eq ℓ w .pu32Eq (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_pu32ToNat (ℓ w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.PU32)
    (ρ : Env Γ) (ha : noOps a = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .pu32ToNat a) ρ ≤ 60000 := by
  change exprWork (e2eOpWeight ℓ w) a ρ + e2eOpWeight ℓ w (.inl .pu32ToNat) (a.eval ρ) ≤ 60000
  rw [exprWork_eq_zero_of_noOps _ a ρ ha, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w .pu32ToNat (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  have hv : UInt32.toNat (a.eval ρ) < 2 ^ 192 :=
    lt_trans (a.eval ρ).toBitVec.isLt (by norm_num)
  have hx : bits (UInt32.toNat (a.eval ρ)) / 256 = 0 := bits_lt_256_of_lt_two_pow_192 hv
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
    Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_pbytesEq (ℓ w : ℕ) (hw64 : 64 ≤ w) (m₁ m₂ : ℕ+)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ
      (.prod (CryptoVerification.E2E.Costed.PB m₁) (CryptoVerification.E2E.Costed.PB m₂)))
    (ρ : Env Γ) (ha : noOps a = true)
    (hlen : (a.eval ρ).1.length ≤ 15000) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.pbytesEq m₁ m₂) a) ρ ≤
      1600 * (m₁ + m₂) + 376000 := by
  change exprWork (e2eOpWeight ℓ w) a ρ +
    e2eOpWeight ℓ w (.inl (.pbytesEq m₁ m₂)) (a.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_noOps _ a ρ ha, Nat.zero_add]
  exact e2eOpWeight_pbytesEq_le hw64 m₁ m₂ (a.eval ρ) hlen

private theorem exprWork_shiftPu32UpExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (x : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.PU32)
    (ρ : Env Γ) (hx : noOps x = true) :
    exprWork (e2eOpWeight ℓ w) (shiftPu32UpExpr x) ρ ≤ 25000 := by
  unfold shiftPu32UpExpr
  rw [exprWork_pureOp_eq ℓ w .u32ToPu32 _ ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),
    exprWork_pureOp_eq ℓ w .u32Add _ ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  dsimp only [exprWork]
  rw [exprWork_pureOp_eq ℓ w .pu32ToU32 _ ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),
    exprWork_pureOp_eq ℓ w (.u32Lit 1#32) _ ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),
    exprWork_eq_zero_of_noOps _ x ρ hx]
  dsimp only [exprWork, Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
    Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem exprWork_shiftPu32DownExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (x : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.PU32)
    (ρ : Env Γ) (hx : noOps x = true) :
    exprWork (e2eOpWeight ℓ w) (shiftPu32DownExpr x) ρ ≤ 25000 := by
  unfold shiftPu32DownExpr
  rw [exprWork_pureOp_eq ℓ w .u32ToPu32 _ ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),
    exprWork_pureOp_eq ℓ w .u32Sub _ ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  dsimp only [exprWork]
  rw [exprWork_pureOp_eq ℓ w .pu32ToU32 _ ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),
    exprWork_pureOp_eq ℓ w (.u32Lit 1#32) _ ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),
    exprWork_eq_zero_of_noOps _ x ρ hx]
  dsimp only [exprWork, Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
    Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem exprWork_shiftBundleUpExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.bundleT)
    (ρ : Env Γ) (hb : noOps b = true) :
    exprWork (e2eOpWeight ℓ w) (shiftBundleUpExpr b) ρ ≤ 80000 := by
  have hz : ∀ {t : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))}
      (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
      noOps e = true → exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 :=
    fun e ρ' h => le_of_eq (exprWork_eq_zero_of_noOps _ e ρ' h)
  unfold shiftBundleUpExpr
  refine (exprWork_letE_le (hz b ρ hb)
    (exprWork_pair_le (hz _ _ rfl)
      (exprWork_pair_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl)
        (exprWork_pair_le (hz _ _ rfl)
          (exprWork_pair_le (hz _ _ rfl)
            (exprWork_pair_le
              (exprWork_caseOpt_le (B₀ := 0) (B := 25000) (hz _ _ rfl)
                ((hz _ _ rfl).trans (Nat.zero_le _))
                (fun _ => (exprWork_some_le
                  (exprWork_pair_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl) (hz _ _ rfl))).trans
                  (by omega)))
              (exprWork_pair_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl) (hz _ _ rfl)))))))).trans
    (by omega)

private theorem exprWork_shiftBundleDownExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.bundleT)
    (ρ : Env Γ) (hb : noOps b = true) :
    exprWork (e2eOpWeight ℓ w) (shiftBundleDownExpr b) ρ ≤ 80000 := by
  have hz : ∀ {t : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))}
      (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
      noOps e = true → exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 :=
    fun e ρ' h => le_of_eq (exprWork_eq_zero_of_noOps _ e ρ' h)
  unfold shiftBundleDownExpr
  refine (exprWork_letE_le (hz b ρ hb)
    (exprWork_pair_le (hz _ _ rfl)
      (exprWork_pair_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl)
        (exprWork_pair_le (hz _ _ rfl)
          (exprWork_pair_le (hz _ _ rfl)
            (exprWork_pair_le
              (exprWork_caseOpt_le (B₀ := 0) (B := 25000) (hz _ _ rfl)
                ((hz _ _ rfl).trans (Nat.zero_le _))
                (fun _ => (exprWork_some_le
                  (exprWork_pair_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl) (hz _ _ rfl))).trans
                  (by omega)))
              (exprWork_pair_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl) (hz _ _ rfl)))))))).trans
    (by omega)

private theorem exprWork_shiftHdrUpExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.hdrT)
    (ρ : Env Γ) (hh : noOps h = true) :
    exprWork (e2eOpWeight ℓ w) (shiftHdrUpExpr h) ρ ≤ 80000 := by
  have hz : ∀ {t : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))}
      (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
      noOps e = true → exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 :=
    fun e ρ' h => le_of_eq (exprWork_eq_zero_of_noOps _ e ρ' h)
  unfold shiftHdrUpExpr
  refine (exprWork_letE_le (hz h ρ hh)
    (exprWork_pair_le (hz _ _ rfl)
      (exprWork_pair_le (hz _ _ rfl)
        (exprWork_pair_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl)
          (exprWork_pair_le
            (exprWork_caseOpt_le (B₀ := 0) (B := 25000) (hz _ _ rfl)
              ((hz _ _ rfl).trans (Nat.zero_le _))
              (fun _ => exprWork_some_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl)))
            (exprWork_pair_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl) (hz _ _ rfl))))))).trans
    (by omega)

private theorem exprWork_shiftHdrDownExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.hdrT)
    (ρ : Env Γ) (hh : noOps h = true) :
    exprWork (e2eOpWeight ℓ w) (shiftHdrDownExpr h) ρ ≤ 80000 := by
  have hz : ∀ {t : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))}
      (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
      noOps e = true → exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 :=
    fun e ρ' h => le_of_eq (exprWork_eq_zero_of_noOps _ e ρ' h)
  unfold shiftHdrDownExpr
  refine (exprWork_letE_le (hz h ρ hh)
    (exprWork_pair_le (hz _ _ rfl)
      (exprWork_pair_le (hz _ _ rfl)
        (exprWork_pair_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl)
          (exprWork_pair_le
            (exprWork_caseOpt_le (B₀ := 0) (B := 25000) (hz _ _ rfl)
              ((hz _ _ rfl).trans (Nat.zero_le _))
              (fun _ => exprWork_some_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl)))
            (exprWork_pair_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl) (hz _ _ rfl))))))).trans
    (by omega)

private theorem exprWork_translateKeyIndQDownExpr_le {S : Setup} (ℓ w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (ρ : Env Γ) (hkq : noOps kq = true) :
    exprWork (e2eOpWeight ℓ w) (translateKeyIndQDownExpr kq) ρ ≤ 80000 := by
  have hz : ∀ {t : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))}
      (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
      noOps e = true → exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 :=
    fun e ρ' h => le_of_eq (exprWork_eq_zero_of_noOps _ e ρ' h)
  unfold translateKeyIndQDownExpr
  refine (exprWork_caseSum_le (B₀ := 0) (B := 80000) (hz kq ρ hkq)
    (fun _ => (hz _ _ rfl).trans (Nat.zero_le _)) fun _ => ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := 80000) (hz _ _ rfl)
    (fun _ => (hz _ _ rfl).trans (Nat.zero_le _)) fun _ => ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := 80000) (hz _ _ rfl)
    (fun _ => (hz _ _ rfl).trans (Nat.zero_le _)) fun _ => ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := 80000) (hz _ _ rfl)
    (fun _ => (hz _ _ rfl).trans (Nat.zero_le _)) fun _ => ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := 80000) (hz _ _ rfl)
    (fun _ => (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le (exprWork_inl_le
      (exprWork_pair_le (hz _ _ rfl) (exprWork_pair_le (hz _ _ rfl)
        (exprWork_shiftBundleDownExpr_le ℓ w _ _ rfl)))))))).trans (by omega)) fun _ => ?_).trans
    (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := 80000) (hz _ _ rfl)
    (fun _ => (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le
      (exprWork_inl_le (exprWork_pair_le (hz _ _ rfl) (exprWork_pair_le (hz _ _ rfl)
        (exprWork_shiftBundleDownExpr_le ℓ w _ _ rfl))))))))).trans (by omega)) fun _ => ?_).trans
    (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := 80000) (hz _ _ rfl)
    (fun _ => (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le
      (exprWork_inr_le (exprWork_inl_le (exprWork_pair_le (hz _ _ rfl)
        (exprWork_pair_le (hz _ _ rfl) (exprWork_pair_le (hz _ _ rfl)
          (exprWork_shiftHdrDownExpr_le ℓ w _ _ rfl))))))))))).trans (by omega)) fun _ => ?_).trans
    (by omega)
  exact (exprWork_caseSum_le (B₀ := 0) (B := 80000) (hz _ _ rfl)
    (fun _ => (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le (exprWork_inr_le
      (exprWork_inr_le (exprWork_inr_le (exprWork_inl_le (exprWork_pair_le (hz _ _ rfl)
        (exprWork_pair_le (hz _ _ rfl) (exprWork_pair_le (hz _ _ rfl)
          (exprWork_shiftHdrDownExpr_le ℓ w _ _ rfl)))))))))))).trans (by omega))
    (fun _ => (hz _ _ rfl).trans (Nat.zero_le _))).trans (by omega)

private theorem eval_byte1ToNatE_lt_256 {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 1))
    (ρ : Env Γ) :
    (byte1ToNatE e).eval ρ < 256 := by
  unfold byte1ToNatE
  have h1 : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .spqrParsePreamble
      (adapterPureOp (.bytesWiden 3 29)
        (adapterPureOp (.bytesCat 1 2)
          (.pair e (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit))))).eval ρ =
      match CryptoVerification.LibsignalSpqrV1.msgPreamble (e.eval ρ ++ [1#8, 0#8]) with
      | .ok p => some (p.version, p.epoch, p.index, p.remaining.take (e.eval ρ ++ [1#8, 0#8]).length)
      | .error _ => none := rfl
  dsimp only [Expr.eval]
  rw [h1]
  cases CryptoVerification.LibsignalSpqrV1.msgPreamble (e.eval ρ ++ [1#8, 0#8]) with
  | error _ => exact Nat.zero_lt_succ 255
  | ok p => exact p.version.isLt

private theorem exprWork_byte1ToNatE_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 1))
    (ρ : Env Γ) {B : ℕ} (he : exprWork (e2eOpWeight ℓ w) e ρ ≤ B)
    (hlen : (e.eval ρ).length ≤ 1) :
    exprWork (e2eOpWeight ℓ w) (byte1ToNatE e) ρ ≤ B + 200000 := by
  have hCatLen : (e.eval ρ ++ [1#8, 0#8]).length ≤ 3 := by
    rw [List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  unfold byte1ToNatE
  refine (exprWork_caseOpt_le (B₀ := B + 150000) (B := 25000) ?_
    (by dsimp only [exprWork]; omega) fun v => ?_).trans (by omega)
  · refine (exprWork_pureOp_le ℓ w .spqrParsePreamble _ ρ (B₁ := B + 110000) (B₂ := 40000)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ?_ ?_).trans (by omega)
    · refine (exprWork_pureOp_le ℓ w (.bytesWiden 3 29) _ ρ (B₁ := B + 40000) (B₂ := 70000)
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ?_ ?_).trans (by omega)
      · refine (exprWork_pureOp_le ℓ w (.bytesCat 1 2) _ ρ (B₁ := B + 15000) (B₂ := 25000)
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
          (exprWork_pair_le (B₁ := B) (B₂ := 15000) he ?_) ?_).trans (by omega)
        · refine (exprWork_pureOp_le ℓ w (.bytesLit 2 [1#8, 0#8]) .unit ρ (B₁ := 0) (B₂ := 15000)
            (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
            (le_of_eq rfl) ?_).trans (by omega)
          dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
            E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
          rw [show ((2 : ℕ+) : ℕ) = 2 from rfl]
          simp only [List.length_cons, List.length_nil]
          omega
        · change 1600 * (e2ePureOps ℓ).cost (.bytesCat 1 2) +
            1600 * (e2ePureOps ℓ).ioW (.bytesCat 1 2) (e.eval ρ, [1#8, 0#8]) ≤ 25000
          dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
            E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
          rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, show ((2 : ℕ+) : ℕ) = 2 from rfl,
            List.length_append]
          simp only [List.length_cons, List.length_nil]
          omega
      · change 1600 * (e2ePureOps ℓ).cost (.bytesWiden 3 29) +
          1600 * (e2ePureOps ℓ).ioW (.bytesWiden 3 29) (e.eval ρ ++ [1#8, 0#8]) ≤ 70000
        dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
          E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
        rw [show ((3 : ℕ+) : ℕ) = 3 from rfl, show ((29 : ℕ+) : ℕ) = 29 from rfl]
        omega
    · have hdom : ((e2ePureOps ℓ).dom .spqrParsePreamble).io (e.eval ρ ++ [1#8, 0#8]) =
          ((e.eval ρ ++ [1#8, 0#8]).length + 31) / 32 + 1 := rfl
      have hcod : ((e2ePureOps ℓ).cod .spqrParsePreamble).io
          ((e2ePureOps ℓ).eval .spqrParsePreamble (e.eval ρ ++ [1#8, 0#8])) ≤ 12 := by
        dsimp only [e2ePureOps, E2EPureOp.eval]
        cases CryptoVerification.LibsignalSpqrV1.msgPreamble (e.eval ρ ++ [1#8, 0#8]) with
        | error _ => change 1 ≤ 12; omega
        | ok p =>
          change 1 + (1 + 1 + (1 + 1 + (1 + 1 +
            ((p.remaining.take (e.eval ρ ++ [1#8, 0#8]).length).length + 31) / 32 + 1))) ≤ 12
          have hrem : (p.remaining.take (e.eval ρ ++ [1#8, 0#8]).length).length ≤ 3 :=
            (List.length_take_le _ _).trans hCatLen
          omega
      change 1600 * 4 + 1600 * (((e2ePureOps ℓ).dom .spqrParsePreamble).io (e.eval ρ ++ [1#8, 0#8]) +
        ((e2ePureOps ℓ).cod .spqrParsePreamble).io
          ((e2ePureOps ℓ).eval .spqrParsePreamble (e.eval ρ ++ [1#8, 0#8]))) ≤ 40000
      rw [hdom]
      omega
  · rw [exprWork_pureOp_eq ℓ w .u8ToNat _ _ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
    have hv : v.1.toNat < 2 ^ 192 := lt_trans v.1.isLt (by norm_num)
    have hb : bits v.1.toNat / 256 = 0 := bits_lt_256_of_lt_two_pow_192 hv
    dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero, Ops.ioW, e2ePureOps, E2EPureOp.cost,
      E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
      CryptoVerification.E2E.Costed.E2ESort.io]
    omega

private theorem exprWork_byteAt32ToNatExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (bs : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32))
    (k : ℕ) (ρ : Env Γ) (hbs : noOps bs = true) (hk : k < 2 ^ 192)
    (hlen : (bs.eval ρ).length ≤ 15000) :
    exprWork (e2eOpWeight ℓ w) (byteAt32ToNatExpr bs k) ρ ≤ 2700000 := by
  unfold byteAt32ToNatExpr
  let eDrop : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32) :=
    adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesDrop 32) (.pair (.nat k) bs)
  have hDrop : exprWork (e2eOpWeight ℓ w) eDrop ρ ≤ 1600000 := by
    dsimp only [eDrop]
    rw [exprWork_pureOp_eq ℓ w (.bytesDrop 32) _ ρ
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
    dsimp only [exprWork, Expr.eval]
    rw [exprWork_eq_zero_of_noOps _ bs ρ hbs]
    have hbk : bits k / 256 = 0 := bits_lt_256_of_lt_two_pow_192 hk
    have hdLen : ((bs.eval ρ).drop k).length ≤ 15000 := (List.length_drop).le.trans (by omega)
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
      Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    rw [show ((32 : ℕ+) : ℕ) = 32 from rfl]
    omega
  have hTake : exprWork (e2eOpWeight ℓ w)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesTakeK 32 1) eDrop) ρ ≤
      2500000 := by
    rw [exprWork_pureOp_eq ℓ w (.bytesTakeK 32 1) eDrop ρ
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
    have hDropEq : eDrop.eval ρ = (bs.eval ρ).drop k := rfl
    rw [hDropEq]
    have hdLen : ((bs.eval ρ).drop k).length ≤ 15000 := (List.length_drop).le.trans (by omega)
    have htLen : (((bs.eval ρ).drop k).take 1).length ≤ 1 := List.length_take_le _ _
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
      Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, show ((1 : ℕ+) : ℕ) = 1 from rfl]
    omega
  exact (exprWork_byte1ToNatE_le ℓ w _ ρ hTake (List.length_take_le _ _)).trans (by omega)

private theorem exprWork_natToByte1Expr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (n : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (ρ : Env Γ) {B : ℕ}
    (hn : exprWork (e2eOpWeight ℓ w) n ρ ≤ B) (hv : n.eval ρ < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (natToByte1Expr n) ρ ≤ B + 60000 := by
  unfold natToByte1Expr
  let eU32 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.U32 :=
    adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .u32OfNat n
  let eBe : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 4) :=
    adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .u32BeBytes eU32
  let eDrop : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 4) :=
    adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesDrop 4) (.pair (.nat 3) eBe)
  have wU32 : exprWork (e2eOpWeight ℓ w) eU32 ρ ≤ B + 10000 :=
    op_work_u32OfNat ℓ w n ρ hn hv
  have hBeLen : (_root_.CryptoGames.HMAC.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).length = 4 := by
    simp [_root_.CryptoGames.HMAC.toBEBytes]
  have wBe : exprWork (e2eOpWeight ℓ w) eBe ρ ≤ B + 22000 := by
    dsimp only [eBe]
    rw [exprWork_pureOp_eq ℓ w .u32BeBytes eU32 ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
    have hU32Eq : eU32.eval ρ = BitVec.ofNat 32 (n.eval ρ) := rfl
    rw [hU32Eq]
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
      Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    rw [hBeLen]; omega
  have wDrop : exprWork (e2eOpWeight ℓ w) eDrop ρ ≤ B + 42000 := by
    dsimp only [eDrop]
    rw [exprWork_pureOp_eq ℓ w (.bytesDrop 4) _ ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
    dsimp only [exprWork, Expr.eval]
    have hBeEq : eBe.eval ρ = _root_.CryptoGames.HMAC.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ)) := rfl
    rw [hBeEq]
    have hb3 : bits 3 / 256 = 0 := by decide
    have hdLen : ((_root_.CryptoGames.HMAC.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3).length ≤
        4 := (List.length_drop).le.trans (by omega)
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
      Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    rw [show ((4 : ℕ+) : ℕ) = 4 from rfl, hBeLen, hb3]
    omega
  change exprWork (e2eOpWeight ℓ w)
    (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesTakeK 4 1) eDrop) ρ ≤ B + 60000
  rw [exprWork_pureOp_eq ℓ w (.bytesTakeK 4 1) eDrop ρ
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  have hDropEq : eDrop.eval ρ =
      (_root_.CryptoGames.HMAC.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3 := rfl
  rw [hDropEq]
  have hdLen : ((_root_.CryptoGames.HMAC.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3).length ≤
      4 := (List.length_drop).le.trans (by omega)
  have htLen :
      (((_root_.CryptoGames.HMAC.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3).take 1).length ≤
      1 := List.length_take_le _ _
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
    Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
  rw [show ((4 : ℕ+) : ℕ) = 4 from rfl, show ((1 : ℕ+) : ℕ) = 1 from rfl]
  omega

private theorem exprWork_bv256LowU32Expr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (r : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.BV256)
    (ρ : Env Γ) (hr : noOps r = true) :
    exprWork (e2eOpWeight ℓ w) (bv256LowU32Expr r) ρ ≤ 11000000 := by
  unfold bv256LowU32Expr
  have hBsLen : (_root_.CryptoGames.HMAC.keyToBytes32 (r.eval ρ)).length = 32 := by
    simp [_root_.CryptoGames.HMAC.keyToBytes32]
  have wToB : exprWork (e2eOpWeight ℓ w)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .bv256ToBytes32 r) ρ ≤ 60000 := by
    rw [exprWork_pureOp_eq ℓ w .bv256ToBytes32 r ρ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),
      exprWork_eq_zero_of_noOps _ r ρ hr]
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
      Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    rw [hBsLen]; omega
  refine (exprWork_letE_le (B₂ := 10940000) wToB ?_).trans (by omega)
  let ρ₁ := Env.cons (t := CryptoVerification.E2E.Costed.B 32)
    ((adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .bv256ToBytes32 r).eval ρ) ρ
  have hLen1 : ((Expr.v0 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (CryptoVerification.E2E.Costed.B 32 :: Γ) (CryptoVerification.E2E.Costed.B 32)).eval ρ₁).length ≤
      15000 := by
    change (_root_.CryptoGames.HMAC.keyToBytes32 (r.eval ρ)).length ≤ 15000
    rw [hBsLen]; omega
  have w0 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 0 ρ₁ rfl (by norm_num) hLen1
  have w1 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 1 ρ₁ rfl (by norm_num) hLen1
  have w2 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 2 ρ₁ rfl (by norm_num) hLen1
  have w3 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 3 ρ₁ rfl (by norm_num) hLen1
  let n0 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0).eval ρ₁
  let n1 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 1).eval ρ₁
  let n2 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 2).eval ρ₁
  let n3 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 3).eval ρ₁
  have hn0 : n0 < 256 := eval_byte1ToNatE_lt_256 _ ρ₁
  have hn1 : n1 < 256 := eval_byte1ToNatE_lt_256 _ ρ₁
  have hn2 : n2 < 256 := eval_byte1ToNatE_lt_256 _ ρ₁
  have hn3 : n3 < 256 := eval_byte1ToNatE_lt_256 _ ρ₁
  have hSumLt :
      (Expr.add (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0)
        (.mulK 256 (.add (byteAt32ToNatExpr .v0 1)
          (.mulK 256 (.add (byteAt32ToNatExpr .v0 2)
            (.mulK 256 (byteAt32ToNatExpr .v0 3))))))).eval ρ₁ < 2 ^ 192 := by
    change n0 + 256 * (n1 + 256 * (n2 + 256 * n3)) < 2 ^ 192
    have hLt4G : n0 + 256 * (n1 + 256 * (n2 + 256 * n3)) < 4294967296 := by omega
    exact lt_of_lt_of_le hLt4G (by norm_num)
  have wSum : exprWork (e2eOpWeight ℓ w)
      (Expr.add (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0)
        (.mulK 256 (.add (byteAt32ToNatExpr .v0 1)
          (.mulK 256 (.add (byteAt32ToNatExpr .v0 2)
            (.mulK 256 (byteAt32ToNatExpr .v0 3))))))) ρ₁ ≤ 10800000 := by
    refine (exprWork_add_le w0 (exprWork_mulK_le (exprWork_add_le w1
      (exprWork_mulK_le (exprWork_add_le w2 (exprWork_mulK_le w3)))))).trans (by omega)
  exact (op_work_u32OfNat ℓ w _ ρ₁ wSum hSumLt).trans (by omega)

private theorem op_work_bytesLen (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env Γ) (he : noOps e = true)
    (hfit : (e.eval ρ).length < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.bytesLen 32) e) ρ ≤
      50 * (e.eval ρ).length + 30000 := by
  have _ := hwWin
  have hB32 : bits (32 : ℕ+) = 6 := by decide
  have hb : bits (e.eval ρ).length / 256 = 0 := bits_lt_256_of_lt_two_pow_192 hfit
  change exprWork (e2eOpWeight ℓ w) e ρ +
    e2eOpWeight ℓ w (.inl (.bytesLen 32)) (e.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_noOps _ e ρ he, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w (.bytesLen 32) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
    Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
  rw [hB32, show ((32 : ℕ+) : ℕ) = 32 from rfl]
  omega

private theorem exprWork_clampScalar25519Expr_le (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (sk : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.PB 32))
    (ρ : Env Γ) (hsk : noOps sk = true) (hlen : (sk.eval ρ).length ≤ 15000) :
    exprWork (e2eOpWeight ℓ w) (clampScalar25519Expr sk) ρ ≤ 11000000 := by
  unfold clampScalar25519Expr
  refine (exprWork_letE_le (B₂ := 11000000) (le_of_eq (exprWork_eq_zero_of_noOps _ sk ρ hsk)) ?_).trans (by omega)
  let ρ₁ := Env.cons (t := CryptoVerification.E2E.Costed.PB 32) (sk.eval ρ) ρ
  have wP2B : exprWork (e2eOpWeight ℓ w)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.pbytesToBytes 32) .v0) ρ₁ ≤
      1600000 := by
    change 0 + e2eOpWeight ℓ w (.inl (.pbytesToBytes 32)) (sk.eval ρ) ≤ 1600000
    rw [Nat.zero_add,
      e2eOpWeight_other_eq ℓ w (.pbytesToBytes 32) (fun _ _ h => nomatch h)
        (fun _ _ h => nomatch h)]
    have hOf : (ofU8 (sk.eval ρ)).length = (sk.eval ρ).length := by simp [ofU8]
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
      Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, hOf]
    omega
  refine (exprWork_letE_le (B₂ := 9400000) wP2B ?_).trans (by omega)
  let bsV : Bytes := ofU8 (sk.eval ρ)
  let ρ₂ := Env.cons (t := CryptoVerification.E2E.Costed.B 32) bsV ρ₁
  have hBsLen : bsV.length ≤ 15000 := by simp [bsV, ofU8]; exact hlen
  have hBs192 : bsV.length < 2 ^ 192 := lt_of_le_of_lt hBsLen (by norm_num)
  have wCond : exprWork (e2eOpWeight ℓ w)
      (.eqN (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesLen 32) .v0)
        (.nat 32)) ρ₂ ≤ 800000 := by
    have c1 := op_work_bytesLen ℓ w hwWin .v0 ρ₂ rfl hBs192
    refine (exprWork_eqN_le c1 (le_of_eq (exprWork_eq_zero_of_noOps _ (.nat 32) ρ₂ rfl))).trans ?_
    dsimp only [ρ₂, Expr.eval, Expr.v0, env_get_zero] at c1 ⊢
    omega
  refine (exprWork_ite_le (B := 8600000) wCond ?_
    ((le_of_eq (exprWork_eq_zero_of_noOps _ .v1 ρ₂ rfl)).trans (Nat.zero_le _))).trans (by omega)
  have wB0 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 0 ρ₂ rfl (by norm_num) hBsLen
  have wB31 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 31 ρ₂ rfl (by norm_num) hBsLen
  let m0 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0).eval ρ₂
  let m31 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 31).eval ρ₂
  have hm0 : m0 < 256 := eval_byte1ToNatE_lt_256 _ ρ₂
  have hToU8Len : ∀ bs : Bytes, (toU8 bs).length = bs.length := fun bs => by simp [toU8]
  refine (exprWork_pureOp_le ℓ w (.bytesToPbytes 32) _ ρ₂
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (B₁ := 8160000) (B₂ := 440000) ?_ ?_).trans
    (by omega)
  · refine (exprWork_pureOp_le ℓ w (.bytesCat 31 1) _ ρ₂
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (B₁ := 8090000) (B₂ := 70000)
      (exprWork_pair_le (B₁ := 5330000) (B₂ := 2760000) ?_ ?_) ?_).trans (by omega)
    · refine (exprWork_pureOp_le ℓ w (.bytesCat 1 30) _ ρ₂
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (B₁ := 5260000) (B₂ := 70000)
        (exprWork_pair_le (B₁ := 2760000) (B₂ := 2500000) ?_ ?_) ?_).trans (by omega)
      · exact (exprWork_natToByte1Expr_le ℓ w _ ρ₂ (exprWork_mulK_le (exprWork_divK_le wB0))
          (by
            change 8 * (m0 / 8) < 2 ^ 192
            exact lt_of_lt_of_le (show 8 * (m0 / 8) < 256 by omega) (by norm_num))).trans (by omega)
      · refine (exprWork_pureOp_le ℓ w (.bytesTakeK 32 30) _ ρ₂
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (B₁ := 1600000) (B₂ := 900000)
          ?_ ?_).trans (by omega)
        · refine (exprWork_pureOp_le ℓ w (.bytesDrop 32) _ ρ₂
            (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (B₁ := 0) (B₂ := 1600000)
            (le_of_eq (exprWork_eq_zero_of_noOps _ _ ρ₂ rfl)) ?_).trans (by omega)
          have hb1 : bits 1 / 256 = 0 := by decide
          have hdLen : (bsV.drop 1).length ≤ 15000 := (List.length_drop).le.trans (by omega)
          dsimp only [Expr.eval, Expr.v0, env_get_zero, ρ₂, Ops.ioW, e2ePureOps, E2EPureOp.cost,
            E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
            CryptoVerification.E2E.Costed.E2ESort.io]
          rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, hb1]
          omega
        · have hdLen : (bsV.drop 1).length ≤ 15000 := (List.length_drop).le.trans (by omega)
          have htLen : ((bsV.drop 1).take 30).length ≤ 30 := List.length_take_le _ _
          dsimp only [Expr.eval, Expr.v0, env_get_zero, ρ₂, adapterPureOp, e2eAdapterOps, Ops.sum,
            Sum.elim, Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
            E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
          rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, show ((30 : ℕ+) : ℕ) = 30 from rfl]
          omega
      · dsimp only [Expr.eval, Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
          E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
        rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, show ((30 : ℕ+) : ℕ) = 30 from rfl, List.length_append]
        have hB0L : ((natToByte1Expr (Expr.mulK 8 (.divK 8 (byteAt32ToNatExpr
            (decT := x25519DecT) (encT := x25519EncT) .v0 0)))).eval ρ₂).length ≤ 1 :=
          List.length_take_le _ _
        have hMidL : ((adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesTakeK 32 30)
            (adapterPureOp (.bytesDrop 32) (.pair (.nat 1) .v0))).eval ρ₂).length ≤ 30 :=
          List.length_take_le _ _
        omega
    · exact (exprWork_natToByte1Expr_le ℓ w _ ρ₂
        (exprWork_add_le (exprWork_modK_le wB31)
          (le_of_eq (exprWork_eq_zero_of_noOps _ (.nat 64) ρ₂ rfl)))
        (by
          change m31 % 64 + 64 < 2 ^ 192
          exact lt_of_lt_of_le (show m31 % 64 + 64 < 128 by omega) (by norm_num))).trans (by omega)
    · have hCat31Io : ∀ x y : Bytes, x.length ≤ 31 → y.length ≤ 1 →
          1600 * (e2ePureOps ℓ).cost (.bytesCat 31 1) +
            1600 * (e2ePureOps ℓ).ioW (.bytesCat 31 1) (x, y) ≤ 70000 := by
        intro x y hx hy
        dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
          E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
        rw [show ((31 : ℕ+) : ℕ) = 31 from rfl, show ((1 : ℕ+) : ℕ) = 1 from rfl, List.length_append]
        omega
      refine hCat31Io _ _ ?_ (List.length_take_le _ _)
      change ((natToByte1Expr _).eval ρ₂ ++ (bsV.drop 1).take 30).length ≤ 31
      rw [List.length_append]
      have h1 : ((natToByte1Expr (Expr.mulK 8 (.divK 8 (byteAt32ToNatExpr
          (decT := x25519DecT) (encT := x25519EncT) .v0 0)))).eval ρ₂).length ≤ 1 :=
        List.length_take_le _ _
      have h2 : ((bsV.drop 1).take 30).length ≤ 30 := List.length_take_le _ _
      omega
  · have hB2pIo : ∀ z : Bytes, z.length ≤ 32 →
        1600 * (e2ePureOps ℓ).cost (.bytesToPbytes 32) +
          1600 * (e2ePureOps ℓ).ioW (.bytesToPbytes 32) z ≤ 440000 := by
      intro z hz
      dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
        Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
      rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, hToU8Len]
      omega
    refine hB2pIo _ ?_
    change (((natToByte1Expr _).eval ρ₂ ++ (bsV.drop 1).take 30) ++ (natToByte1Expr _).eval ρ₂).length ≤ 32
    rw [List.length_append, List.length_append]
    have h1 : ((natToByte1Expr (Expr.mulK 8 (.divK 8 (byteAt32ToNatExpr
        (decT := x25519DecT) (encT := x25519EncT) .v0 0)))).eval ρ₂).length ≤ 1 :=
      List.length_take_le _ _
    have h2 : ((bsV.drop 1).take 30).length ≤ 30 := List.length_take_le _ _
    have h3 : ((natToByte1Expr (Expr.add (.modK 64 (byteAt32ToNatExpr
        (decT := x25519DecT) (encT := x25519EncT) .v0 31)) (.nat 64))).eval ρ₂).length ≤ 1 :=
      List.length_take_le _ _
    omega

private theorem exprWork_translateKeyIndRUpExpr_le (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.keyIndRT)
    (ρ : Env Γ) (hkr : noOps kr = true)
    (hLen : (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := X25519Pt)
      (kr.eval ρ))).length ≤ 2 ^ 17) :
    exprWork (e2eOpWeight ℓ w) (translateKeyIndRUpExpr kr) ρ ≤ 23000000 := by
  have hz : ∀ {t : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))}
      (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
      noOps e = true → exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 :=
    fun e ρ' h => le_of_eq (exprWork_eq_zero_of_noOps _ e ρ' h)
  have h15k : 2 ^ 17 ≤ 9 * 15000 + 1 := by norm_num
  unfold translateKeyIndRUpExpr
  dsimp only [exprWork]
  rw [exprWork_eq_zero_of_noOps _ kr ρ hkr, Nat.zero_add]
  cases h : kr.eval ρ with
  | inl _ => dsimp only [Sum.elim, exprWork]; exact Nat.zero_le _
  | inr r1 =>
    dsimp only [Sum.elim, Expr.eval, Expr.v0, env_get_zero, exprWork]
    rw [Nat.zero_add]
    cases r1 with
    | inl _ => dsimp only [Sum.elim, exprWork]; exact Nat.zero_le _
    | inr r2 =>
      dsimp only [Sum.elim, Expr.eval, Expr.v0, env_get_zero, exprWork]
      rw [Nat.zero_add]
      cases r2 with
      | inl _ => dsimp only [Sum.elim, exprWork]; exact Nat.zero_le _
      | inr r3 =>
        dsimp only [Sum.elim, Expr.eval, Expr.v0, env_get_zero, exprWork]
        rw [Nat.zero_add]
        cases r3 with
        | inl p =>
          dsimp only [Sum.elim]
          rcases p with ⟨a, b⟩
          rw [h] at hLen
          dsimp only [_root_.ReductionDsl.keyIndRdec] at hLen
          have henc : (BitCodec.encode (KeyIndResponse.corrResp a b)).length =
              (BitCodec.encode (3 : ℕ)).length + (9 * a.length + 1) + (9 * b.length + 1) := by
            change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length = _
            rw [List.length_append, List.length_append, encode_listUInt8_length a,
              encode_listUInt8_length b]
          have ha15 : a.length ≤ 15000 := by
            generalize (2 : ℕ) ^ 17 = P17 at h15k hLen; omega
          have hb15 : b.length ≤ 15000 := by
            generalize (2 : ℕ) ^ 17 = P17 at h15k hLen; omega
          refine (Nat.add_le_add
            (exprWork_clampScalar25519Expr_le ℓ w hwWin (.fst (.var .zero)) _ rfl ?_)
            (exprWork_clampScalar25519Expr_le ℓ w hwWin (.snd (.var .zero)) _ rfl ?_)).trans (by omega)
          · exact ha15
          · exact hb15
        | inr r4 =>
          dsimp only [Sum.elim, Expr.eval, Expr.v0, env_get_zero, exprWork]
          rw [Nat.zero_add]
          cases r4 with
          | inl bnd =>
            dsimp only [Sum.elim]
            exact (exprWork_shiftBundleUpExpr_le ℓ w (.var .zero) _ rfl).trans (by omega)
          | inr r5 =>
            dsimp only [Sum.elim, Expr.eval, Expr.v0, env_get_zero, exprWork]
            rw [Nat.zero_add]
            cases r5 with
            | inl hdr =>
              dsimp only [Sum.elim]
              exact (exprWork_shiftHdrUpExpr_le ℓ w (.var .zero) _ rfl).trans (by omega)
            | inr r6 =>
              dsimp only [Sum.elim, Expr.eval, Expr.v0, env_get_zero, exprWork]
              rw [Nat.zero_add]
              cases r6 with
              | inl p =>
                dsimp only [Sum.elim, exprWork]
                rw [Nat.zero_add]
                exact (exprWork_shiftHdrUpExpr_le ℓ w (.snd (.var .zero)) _ rfl).trans (by omega)
              | inr r7 =>
                dsimp only [Sum.elim, Expr.eval, Expr.v0, env_get_zero, exprWork]
                rw [Nat.zero_add]
                cases r7 with
                | inl _ => dsimp only [Sum.elim, exprWork]; exact Nat.zero_le _
                | inr r8 =>
                  dsimp only [Sum.elim, Expr.eval, Expr.v0, env_get_zero, exprWork]
                  rw [Nat.zero_add]
                  cases r8 with
                  | inl _ => dsimp only [Sum.elim, exprWork]; exact Nat.zero_le _
                  | inr r9 =>
                    dsimp only [Sum.elim, Expr.eval, Expr.v0, env_get_zero, exprWork]
                    rw [Nat.zero_add]
                    cases r9 with
                    | inl _ => dsimp only [Sum.elim, exprWork]; exact Nat.zero_le _
                    | inr sk =>
                      dsimp only [Sum.elim]
                      rw [h] at hLen
                      dsimp only [_root_.ReductionDsl.keyIndRdec] at hLen
                      have henc : (BitCodec.encode (KeyIndResponse.spkSkResp sk)).length =
                          (BitCodec.encode (10 : ℕ)).length + (9 * sk.length + 1) := by
                        change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length = _
                        rw [List.length_append, encode_listUInt8_length sk]
                      have hsk15 : sk.length ≤ 15000 := by
                        generalize (2 : ℕ) ^ 17 = P17 at h15k hLen; omega
                      refine (exprWork_clampScalar25519Expr_le ℓ w hwWin (.var .zero) _ rfl ?_).trans
                        (by omega)
                      exact hsk15

private theorem exprWork_isUninitGenOpkExpr_le (S : Setup) (b : QueryBudget) (ℓ w : ℕ)
    (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (ρ : Env Γ) (hdrv : noOps drv = true) (hkq : noOps kq = true) :
    exprWork (e2eOpWeight ℓ w) (isUninitGenOpkExpr S b drv kq) ρ ≤ M_id_on S b * 10000 := by
  have hz : ∀ {t : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))}
      (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
      noOps e = true → exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 :=
    fun e ρ' h => le_of_eq (exprWork_eq_zero_of_noOps _ e ρ' h)
  have hkqRen : noOps (kq.rename (Var.succ (u := drvMirrorKeygenTy S ℓ))) = true := by
    have hAux : ∀ {Γ₁ Γ₂ : List (Ty (e2eSig ℓ))} (f : ∀ {τ}, Var Γ₁ τ → Var Γ₂ τ)
        {t : Ty (e2eSig ℓ)} (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₁ t),
        noOps e = true → noOps (e.rename f) = true := by
      intro Γ₁ Γ₂ f t e
      induction e generalizing Γ₂ with
      | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
      | op _ _ => intro h; cases h
      | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
      | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
        intro h; exact ih f h
      | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
      | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
      | appendL _ a b iha ihb | tget a b iha ihb =>
        intro h
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
        exact Bool.and_eq_true_iff.2 ⟨iha f ha, ihb f hb⟩
      | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
        intro h
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
        exact Bool.and_eq_true_iff.2 ⟨iha f ha, ihb _ hb⟩
      | ite c a b ihc iha ihb | tset c a b ihc iha ihb | caseOpt c a b ihc iha ihb
      | caseSum c a b ihc iha ihb | foldrB _ c a b ihc iha ihb =>
        intro h
        obtain ⟨hc, hab⟩ := Bool.and_eq_true_iff.1 h
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hab
        exact Bool.and_eq_true_iff.2 ⟨ihc f hc, Bool.and_eq_true_iff.2 ⟨iha _ ha, ihb _ hb⟩⟩
    exact hAux Var.succ kq hkq
  unfold isUninitGenOpkExpr
  refine (exprWork_letE_le (B₂ := M_id_on S b * 10000) (hz drv ρ hdrv) ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := M_id_on S b * 10000) (hz _ _ hkqRen)
    (fun _ => (hz _ _ rfl).trans (Nat.zero_le _)) fun _ => ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := M_id_on S b * 10000) (hz _ _ rfl)
    (fun _ => (hz _ _ rfl).trans (Nat.zero_le _)) fun _ => ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := M_id_on S b * 10000) (hz _ _ rfl)
    (fun _ => (hz _ _ rfl).trans (Nat.zero_le _)) fun _ => ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := M_id_on S b * 10000) (hz _ _ rfl)
    (fun _ => ?_) (fun _ => (hz _ _ rfl).trans (Nat.zero_le _))).trans (by omega)
  exact (exprWork_anyB_le (hz _ _ rfl) (c := 10000) fun _ _ =>
    op_work_finEq ℓ w hS.1 _ _ rfl).trans (by omega)

private theorem exprWork_stepBaseMirrorKeygenNonInitExpr_le (S : Setup) (b : QueryBudget) (ℓ w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.keyIndRT)
    (ρ : Env Γ) {B : ℕ}
    (hdrv : noOps drv = true) (hkq : exprWork (e2eOpWeight ℓ w) kq ρ ≤ B) (hkr : noOps kr = true) :
    exprWork (e2eOpWeight ℓ w) (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) ρ ≤ B := by
  unfold stepBaseMirrorKeygenNonInitExpr
  refine (exprWork_letE_le (B₁ := B) (B₂ := 0)
    ((exprWork_pair_le (le_of_eq (exprWork_eq_zero_of_noOps _ drv ρ hdrv))
      (exprWork_pair_le hkq (le_of_eq (exprWork_eq_zero_of_noOps _ kr ρ hkr)))).trans (by omega))
    (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))).trans (by omega)

private theorem exprWork_sidEqExpr_le {S : Setup} (ℓ w : ℕ) (hS : SetupFits32 S)
    {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) (hs₁ : noOps s₁ = true) (hs₂ : noOps s₂ = true) :
    exprWork (e2eOpWeight ℓ w) (sidEqExpr s₁ s₂) ρ ≤ 30000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  have hzero : ∀ {t : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))}
      (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
      noOps e = true → exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 :=
    fun e ρ' h => le_of_eq (exprWork_eq_zero_of_noOps _ e ρ' h)
  unfold sidEqExpr
  refine (exprWork_letE_le (B₁ := 0) (B₂ := 30000)
    (by exact (exprWork_pair_le (hzero s₁ ρ hs₁) (hzero s₂ ρ hs₂)).trans le_rfl) ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
    (fun _ => ?_) (fun _ => ?_)).trans (by omega)
  · exact (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
      (fun _ => (exprWork_and_le (op_work_finEq ℓ w hId _ _ rfl)
        (op_work_finEq ℓ w hSOpk _ _ rfl)).trans (by omega))
      (fun _ => (hzero _ _ rfl).trans (by omega))).trans (by omega)
  · refine (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
      (fun _ => ?_) (fun _ => ?_)).trans (by omega)
    · exact (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
        (fun _ => (hzero _ _ rfl).trans (by omega))
        (fun _ => (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
          (fun _ => (exprWork_and_le (op_work_finEq ℓ w hId _ _ rfl)
            (op_work_finEq ℓ w hSNo _ _ rfl)).trans (by omega))
          (fun _ => (hzero _ _ rfl).trans (by omega))).trans (by omega))).trans (by omega)
    · refine (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
        (fun _ => ?_) (fun _ => ?_)).trans (by omega)
      · exact (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
          (fun _ => (hzero _ _ rfl).trans (by omega))
          (fun _ => (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
            (fun _ => (hzero _ _ rfl).trans (by omega))
            (fun _ => (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
              (fun _ => (exprWork_and_le (op_work_finEq ℓ w hId _ _ rfl)
                (exprWork_and_le (op_work_finEq ℓ w hRecv _ _ rfl)
                  (op_work_finEq ℓ w hOpk _ _ rfl))).trans (by omega))
              (fun _ => (hzero _ _ rfl).trans (by omega))).trans (by omega))).trans
            (by omega))).trans (by omega)
      · exact (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
          (fun _ => (hzero _ _ rfl).trans (by omega))
          (fun _ => (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
            (fun _ => (hzero _ _ rfl).trans (by omega))
            (fun _ => (exprWork_caseSum_le (B₀ := 0) (B := 30000) (hzero _ _ rfl)
              (fun _ => (hzero _ _ rfl).trans (by omega))
              (fun _ => (exprWork_and_le (op_work_finEq ℓ w hId _ _ rfl)
                (exprWork_and_le (op_work_finEq ℓ w hRecv _ _ rfl)
                  (op_work_finEq ℓ w hNoOpk _ _ rfl))).trans (by omega))).trans
              (by omega))).trans (by omega))).trans (by omega)

private theorem exprWork_initRegIdExpr_le {S : Setup} (ℓ w : ℕ) (hS : SetupFits32 S)
    {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) (hs : noOps s = true) :
    exprWork (e2eOpWeight ℓ w) (initRegIdExpr s) ρ ≤ 25000 := by
  have hId := hS.1
  unfold initRegIdExpr
  refine (exprWork_caseSum_le (B₀ := 0) (B := 25000)
    (le_of_eq (exprWork_eq_zero_of_noOps _ s ρ hs))
    (fun x => ?_) (fun y => ?_)).trans (by omega)
  · have c1 := op_work_finVal ℓ w hId (.fst .v0) (.cons x ρ) rfl
    have hv : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT)
        (.finVal S.N_id) (.fst .v0)).eval (.cons x ρ) < 2 ^ 192 := by
      change x.1.val < 2 ^ 192
      exact lt_of_lt_of_le x.1.isLt (hId.trans (by norm_num))
    exact (op_work_u32OfNat ℓ w _ (.cons x ρ) c1 hv).trans (by omega)
  · refine (exprWork_caseSum_le (B₀ := 0) (B := 25000)
      (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
      (fun z => ?_) (fun _ => ?_)).trans (by omega)
    · have c1 := op_work_finVal ℓ w hId (.fst .v0) (.cons z (.cons y ρ)) rfl
      have hv : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT)
          (.finVal S.N_id) (.fst .v0)).eval (.cons z (.cons y ρ)) < 2 ^ 192 := by
        change z.1.val < 2 ^ 192
        exact lt_of_lt_of_le z.1.isLt (hId.trans (by norm_num))
      exact (op_work_u32OfNat ℓ w _ (.cons z (.cons y ρ)) c1 hv).trans (by omega)
    · change 0 + e2eOpWeight ℓ w (.inl (.u32Lit 0#32)) () ≤ 25000
      rw [Nat.zero_add,
        e2eOpWeight_other_eq ℓ w (.u32Lit 0#32) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
      dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io,
        e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
      omega

private theorem cliAdapterHop1KeygenHandle_cost_ge (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart : ℕ) :
    10 * M_send_on S b + 3200 * M_spk_on S b + 64 * M_id_on S b + 96 * M_opk_on S b ≤
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost := by
  have h1 : 10 * M_send_on S b + 3200 * M_spk_on S b + 64 * M_id_on S b + 96 * M_opk_on S b ≤
      (guardPromoteKeygenExpr S b (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
        (Γ := [.nat, .opt .nat, CryptoVerification.E2E.Costed.sidT S,
          .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S),
          cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
        (.snd (.snd .v4)) .v2).cost := by
    have hSend : 9 ≤ (sidEqExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
        (Γ := .prod (CryptoVerification.E2E.Costed.sidT S)
          (.prod CryptoVerification.E2E.Costed.bundleT CryptoVerification.E2E.Costed.hdrT) ::
          .prod (drvMirrorKeygenTy S ℓ) (CryptoVerification.E2E.Costed.sidT S) ::
          [.nat, .opt .nat, CryptoVerification.E2E.Costed.sidT S,
            .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S),
            cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
        (.fst .v0) (.snd .v1)).cost := by
      dsimp [sidEqExpr, Expr.cost, Computational.Proofs.E2E.Dsl.TablesHonest.cost_adapterPureOp,
        E2EPureOp.cost]
      omega
    have hSendM : M_send_on S b * 10 ≤ M_send_on S b *
        ((sidEqExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
          (Γ := .prod (CryptoVerification.E2E.Costed.sidT S)
            (.prod CryptoVerification.E2E.Costed.bundleT CryptoVerification.E2E.Costed.hdrT) ::
            .prod (drvMirrorKeygenTy S ℓ) (CryptoVerification.E2E.Costed.sidT S) ::
            [.nat, .opt .nat, CryptoVerification.E2E.Costed.sidT S,
              .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S),
              cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
          (.fst .v0) (.snd .v1)).cost + 1) :=
      Nat.mul_le_mul_left (M_send_on S b) (Nat.add_le_add_right hSend 1)
    dsimp only [guardPromoteKeygenExpr, initRegIdExpr, sidInitPrinExpr, shiftHdrUpExpr,
      shiftPu32UpExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.cost,
      Computational.Proofs.E2E.Dsl.TablesHonest.cost_adapterPureOp, E2EPureOp.cost] at hSendM ⊢
    rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, show ((1568 : ℕ+) : ℕ) = 1568 from rfl]
    omega
  dsimp only [Expr.v2, Expr.v4] at h1
  dsimp only [cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle,
    cliAdapterKiOrCtlArmHop1Keygen, Comp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Expr.cost]
  omega

private theorem exprWork_guardPromoteKeygenExpr_le (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) (hdrv : noOps drv = true) (hsid : noOps sid = true)
    (hDrvBytes :
      (∀ e ∈ (drv.eval ρ).1, e.2.1.length ≤ 15000) ∧
      (∀ e ∈ (drv.eval ρ).2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
      (∀ e ∈ (drv.eval ρ).2.2.1, e.2.length ≤ 15000) ∧
      (∀ e ∈ (drv.eval ρ).2.2.2.1,
        BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)) :
    exprWork (e2eOpWeight ℓ w) (guardPromoteKeygenExpr S b drv sid) ρ ≤
      16000 * (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost + 200000 := by
  have hw64 : 64 ≤ w := hwWin.1
  have ⟨hId, hRecv, hOpk, _, _, _⟩ := hS
  have hCostGe := cliAdapterHop1KeygenHandle_cost_ge S ℓ b qStart
  have hzero : ∀ {t : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))}
      (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
      noOps e = true → exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 :=
    fun e ρ' h => le_of_eq (exprWork_eq_zero_of_noOps _ e ρ' h)
  let B4 := 30000 * M_send_on S b + 6000000 * M_spk_on S b +
    520000 * M_id_on S b + 650000 * M_opk_on S b + 200000
  let B3 := 6000000 * M_spk_on S b + 520000 * M_id_on S b + 650000 * M_opk_on S b + 200000
  let B2 := 520000 * M_id_on S b + 650000 * M_opk_on S b + 200000
  let B1 := 20000 * M_id_on S b + 650000 * M_opk_on S b + 200000
  suffices hRaw : exprWork (e2eOpWeight ℓ w) (guardPromoteKeygenExpr S b drv sid) ρ ≤ B4 by
    dsimp only [B4] at hRaw
    linarith
  unfold guardPromoteKeygenExpr
  refine (exprWork_letE_le (B₁ := 0) (B₂ := B4)
    (by exact (exprWork_pair_le (hzero drv ρ hdrv) (hzero sid ρ hsid)).trans le_rfl)
    ?_).trans (by dsimp only [B4]; linarith)
  refine (exprWork_caseOpt_le (B₀ := M_send_on S b * 30000) (B := B3)
    ((exprWork_findB_le (hzero _ _ rfl) (c := 30000) fun _ _ =>
      exprWork_sidEqExpr_le ℓ w hS _ _ _ rfl rfl).trans (by omega))
    ((hzero _ _ rfl).trans (Nat.zero_le _)) fun sbh => ?_).trans
    (by dsimp only [B3, B4]; linarith)
  refine (exprWork_caseOpt_le (B₀ := M_spk_on S b * 6000000) (B := B2)
    ((exprWork_findB_le (hzero _ _ rfl) (c := 6000000) fun be hbe => ?_).trans (by omega))
    ((hzero _ _ rfl).trans (Nat.zero_le _)) fun ujSpk => ?_).trans
    (by dsimp only [B2, B3]; linarith)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hbe
    obtain ⟨hbe1, hbe2⟩ := hDrvBytes.2.1 be (List.mem_of_mem_take hbe)
    let ρ_be := Env.cons be (.cons sbh (.cons ((Expr.pair drv sid).eval ρ) ρ))
    have hvJ : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT)
        (.finVal S.N_recv) (.snd (.fst .v0))).eval ρ_be < 2 ^ 192 :=
      lt_of_lt_of_le be.1.2.isLt (hRecv.trans (by norm_num))
    have j1 := op_work_finVal ℓ w hRecv (.snd (.fst .v0)) ρ_be rfl
    have j2 := op_work_pu32OfNat ℓ w _ ρ_be j1 hvJ
    refine (exprWork_and_le
      (op_work_pbytesEq ℓ w hw64 32 32 _ ρ_be rfl
        (by dsimp only [ρ_be, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]; exact hbe1))
      (exprWork_and_le
        (op_work_pbytesEq ℓ w hw64 1568 1568 _ ρ_be rfl
          (by dsimp only [ρ_be, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]; exact hbe2))
        (exprWork_and_le
          (op_work_pu32Eq ℓ w _ ρ_be (exprWork_pair_le (hzero _ _ rfl) j2))
          (op_work_pu32Eq ℓ w _ ρ_be (exprWork_pair_le (hzero _ _ rfl) j2))))).trans ?_
    rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, show ((1568 : ℕ+) : ℕ) = 1568 from rfl]
    linarith
  · refine (exprWork_caseOpt_le (B₀ := M_id_on S b * 500000) (B := B1)
      ((exprWork_findB_le (hzero _ _ rfl) (c := 500000) fun pe hpe => ?_).trans (by omega))
      ((hzero _ _ rfl).trans (Nat.zero_le _)) fun prinEntry => ?_).trans
      (by dsimp only [B1, B2]; linarith)
    · dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hpe
      have hpeB := hDrvBytes.1 pe (List.mem_of_mem_take hpe)
      refine (exprWork_and_le
        (op_work_finEq ℓ w hId _ _ rfl)
        (op_work_pbytesEq ℓ w hw64 32 32 _ _ rfl
          (by dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]; exact hpeB))).trans ?_
      rw [show ((32 : ℕ+) : ℕ) = 32 from rfl]
      linarith
    · refine (exprWork_ite_le (B₀ := 650000 * M_opk_on S b) (B := 20000 * M_id_on S b + 200000)
        ((exprWork_caseOpt_le (B₀ := 0) (B := M_opk_on S b * 650000) (hzero _ _ rfl)
          ((hzero _ _ rfl).trans (Nat.zero_le _)) fun opkPair =>
          (exprWork_anyB_le (hzero _ _ rfl) (c := 650000) fun oe hoe => ?_).trans
            (by omega)).trans (by linarith))
        ?_ ((hzero _ _ rfl).trans (Nat.zero_le _))).trans (by dsimp only [B1]; linarith)
      · dsimp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ] at hoe
        have hoeB := hDrvBytes.2.2.1 oe (List.mem_of_mem_take hoe)
        let ρ_oe := Env.cons oe (.cons opkPair (.cons prinEntry (.cons ujSpk
          (.cons sbh (.cons ((Expr.pair drv sid).eval ρ) ρ)))))
        have hvO : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT)
            (.finVal S.N_opk) (.snd (.snd (.fst .v0)))).eval ρ_oe < 2 ^ 192 :=
          lt_of_lt_of_le oe.1.2.2.isLt (hOpk.trans (by norm_num))
        have o1 := op_work_finVal ℓ w hOpk (.snd (.snd (.fst .v0))) ρ_oe rfl
        have o2 := op_work_pu32OfNat ℓ w _ ρ_oe o1 hvO
        refine (exprWork_and_le
          (op_work_finEq ℓ w hId _ _ rfl)
          (exprWork_and_le
            (op_work_finEq ℓ w hRecv _ _ rfl)
            (exprWork_and_le
              (op_work_pu32Eq ℓ w _ ρ_oe (exprWork_pair_le o2 (hzero _ _ rfl)))
              (exprWork_and_le
                (Nat.add_le_add o1 (op_work_pu32ToNat ℓ w _ ρ_oe rfl))
                (op_work_pbytesEq ℓ w hw64 32 32 _ ρ_oe rfl
                  (by dsimp only [ρ_oe, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
                      exact hoeB)))))).trans ?_
        rw [show ((32 : ℕ+) : ℕ) = 32 from rfl]
        linarith
      · let ρ_p := Env.cons prinEntry (.cons ujSpk (.cons sbh (.cons ((Expr.pair drv sid).eval ρ) ρ)))
        have wOrig : exprWork (e2eOpWeight ℓ w)
            (initRegIdExpr (decT := x25519DecT) (encT := x25519EncT) (.snd .v3)) ρ_p ≤ 25000 :=
          exprWork_initRegIdExpr_le ℓ w hS (.snd .v3) ρ_p rfl
        have wRand : exprWork (e2eOpWeight ℓ w)
            (.caseOpt (sidInitPrinExpr (decT := x25519DecT) (encT := x25519EncT) (.snd .v3))
              (initRegIdExpr (.snd .v3))
              (.caseOpt (.findB (M_id_on S b) (.fst (.fst .v4))
                (adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) .v1)))
                ((initRegIdExpr (.snd .v3)).rename Var.succ)
                (.snd (.snd .v0)))) ρ_p ≤ 10000 * M_id_on S b + 25000 := by
          have wSidInit : exprWork (e2eOpWeight ℓ w)
              (sidInitPrinExpr (decT := x25519DecT) (encT := x25519EncT) (.snd .v3)) ρ_p ≤ 0 :=
            hzero _ _ (by unfold sidInitPrinExpr; rfl)
          refine (exprWork_caseOpt_le (B₀ := 0) (B := 10000 * M_id_on S b + 25000) wSidInit
            (wOrig.trans (by omega)) fun uInit => ?_).trans (by omega)
          refine (exprWork_caseOpt_le (B₀ := M_id_on S b * 10000) (B := 25000)
            ((exprWork_findB_le (hzero _ _ rfl) (c := 10000) fun _ _ =>
              op_work_finEq ℓ w hId _ _ rfl).trans (by omega))
            (by
              have hRenEq : ∀ {Γ' : List (Ty (e2eSig ℓ))} {u : Ty (e2eSig ℓ)}
                  (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ'
                    (CryptoVerification.E2E.Costed.sidT S)),
                  (initRegIdExpr (decT := x25519DecT) (encT := x25519EncT) e).rename
                    (Var.succ (u := u)) = initRegIdExpr (e.rename Var.succ) :=
                fun _ => by unfold initRegIdExpr; rfl
              rw [hRenEq]
              exact exprWork_initRegIdExpr_le ℓ w hS _ _ rfl)
            (fun _ => (hzero _ _ rfl).trans (Nat.zero_le _))).trans (by omega)
        have wHdr1 := exprWork_shiftHdrUpExpr_le ℓ w (.snd (.snd .v2)) ρ_p rfl
        exact (exprWork_some_le
          (exprWork_pair_le
            (exprWork_pair_le
              (exprWork_pair_le wRand
                (exprWork_pair_le (hzero _ _ rfl)
                  (exprWork_pair_le wRand wHdr1)))
              (hzero _ _ rfl))
            (exprWork_pair_le wOrig (hzero _ _ rfl)))).trans (by linarith)

private theorem op_work_wrapWhisperWire (ℓ w : ℕ) (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env Γ) (he : noOps e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .wrapWhisperWire e) ρ ≤
      100 * (e.eval ρ).length + 101000000 := by
  change exprWork (e2eOpWeight ℓ w) e ρ +
    e2eOpWeight ℓ w (.inl .wrapWhisperWire) (e.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_noOps _ e ρ he, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w .wrapWhisperWire (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  have hout := wrapWhisperWire_length_le (ℓ := ℓ) (e.eval ρ)
  have hdom : ((e2ePureOps ℓ).dom .wrapWhisperWire).io (e.eval ρ) =
      ((e.eval ρ).length + 31) / 32 + 1 := rfl
  have hcod : ((e2ePureOps ℓ).cod .wrapWhisperWire).io
      ((e2ePureOps ℓ).eval .wrapWhisperWire (e.eval ρ)) =
      (((e2ePureOps ℓ).eval .wrapWhisperWire (e.eval ρ)).length + 31) / 32 + 1 := rfl
  change 1600 * (2 * (ℓ / 32) + 28) +
    1600 * (((e2ePureOps ℓ).dom .wrapWhisperWire).io (e.eval ρ) +
      ((e2ePureOps ℓ).cod .wrapWhisperWire).io
        ((e2ePureOps ℓ).eval .wrapWhisperWire (e.eval ρ))) ≤ _
  rw [hdom, hcod]
  omega

private theorem op_work_wrapPreKeyWire_gen (ℓ w L : ℕ) (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .wrapPreKeyWire))
    (ρ : Env Γ) (he : noOps e = true)
    (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.1)
    (hct : (e.eval ρ).2.2.length ≤ L) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .wrapPreKeyWire e) ρ ≤ 50 * L + 250000000 := by
  change exprWork (e2eOpWeight ℓ w) e ρ +
    e2eOpWeight ℓ w (.inl .wrapPreKeyWire) (e.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_noOps _ e ρ he, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w .wrapPreKeyWire (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  have hout := wrapPreKeyWire_length_le (ℓ := ℓ) (e.eval ρ)
  have hhio := hdr_io_le_of_bounded hhdr
  rcases hx : e.eval ρ with ⟨regIdA, hdr, inner⟩
  rw [hx] at hhio hct hout
  dsimp only at hhio hct
  have hdom : ((e2ePureOps ℓ).dom .wrapPreKeyWire).io (regIdA, hdr, inner) =
      1 + 1 + (1 + CryptoVerification.E2E.Costed.hdrT.io hdr +
        ((inner.length + 31) / 32 + 1)) := rfl
  have hcod : ((e2ePureOps ℓ).cod .wrapPreKeyWire).io
      ((e2ePureOps ℓ).eval .wrapPreKeyWire (regIdA, hdr, inner)) =
      (((e2ePureOps ℓ).eval .wrapPreKeyWire (regIdA, hdr, inner)).length + 31) / 32 + 1 := rfl
  change 1600 * (2 * (ℓ / 32) + 88) +
    1600 * (((e2ePureOps ℓ).dom .wrapPreKeyWire).io (regIdA, hdr, inner) +
      ((e2ePureOps ℓ).cod .wrapPreKeyWire).io
        ((e2ePureOps ℓ).eval .wrapPreKeyWire (regIdA, hdr, inner))) ≤ _
  rw [hdom, hcod]
  omega

private theorem op_work_splitWhisperWire (ℓ w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env Γ) (he : noOps e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .splitWhisperWire e) ρ ≤
      100 * (e.eval ρ).length + 20000 := by
  change exprWork (e2eOpWeight ℓ w) e ρ +
    e2eOpWeight ℓ w (.inl .splitWhisperWire) (e.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_noOps _ e ρ he, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w .splitWhisperWire (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  have hdom : ((e2ePureOps ℓ).dom .splitWhisperWire).io (e.eval ρ) =
      ((e.eval ρ).length + 31) / 32 + 1 := rfl
  change 1600 * 2 +
    1600 * (((e2ePureOps ℓ).dom .splitWhisperWire).io (e.eval ρ) +
      ((e2ePureOps ℓ).cod .splitWhisperWire).io
        ((e2ePureOps ℓ).eval .splitWhisperWire (e.eval ρ))) ≤ _
  rw [hdom]
  cases hout : (e2ePureOps ℓ).eval .splitWhisperWire (e.eval ρ) with
  | none =>
      have hcod : ((e2ePureOps ℓ).cod .splitWhisperWire).io none = 1 := rfl
      rw [hcod]; omega
  | some body =>
      have hbl := splitWhisperWire_length_le (e.eval ρ) body hout
      have hcod : ((e2ePureOps ℓ).cod .splitWhisperWire).io (some body) =
          1 + ((body.length + 31) / 32 + 1) := rfl
      rw [hcod]; omega

private theorem op_work_parsePreKeyWire (ℓ w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env Γ) (he : noOps e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .parsePreKeyWire e) ρ ≤
      100 * (e.eval ρ).length + 2700000 := by
  change exprWork (e2eOpWeight ℓ w) e ρ +
    e2eOpWeight ℓ w (.inl .parsePreKeyWire) (e.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_noOps _ e ρ he, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w .parsePreKeyWire (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
  have hdom : ((e2ePureOps ℓ).dom .parsePreKeyWire).io (e.eval ρ) =
      ((e.eval ρ).length + 31) / 32 + 1 := rfl
  change 1600 * 96 +
    1600 * (((e2ePureOps ℓ).dom .parsePreKeyWire).io (e.eval ρ) +
      ((e2ePureOps ℓ).cod .parsePreKeyWire).io
        ((e2ePureOps ℓ).eval .parsePreKeyWire (e.eval ρ))) ≤ _
  rw [hdom]
  cases hout : (e2ePureOps ℓ).eval .parsePreKeyWire (e.eval ρ) with
  | none =>
      have hcod : ((e2ePureOps ℓ).cod .parsePreKeyWire).io none = 1 := rfl
      rw [hcod]; omega
  | some out =>
      obtain ⟨hhdr, hin⟩ := parsePreKeyWire_out_props (e.eval ρ) out hout
      have hhio := hdr_io_le_of_bounded hhdr
      have hcod : ((e2ePureOps ℓ).cod .parsePreKeyWire).io (some out) =
          1 + (1 + 1 + (1 + CryptoVerification.E2E.Costed.hdrT.io out.2.1 +
            ((out.2.2.length + 31) / 32 + 1))) := rfl
      rw [hcod]; omega

private theorem op_work_checkShortCiphertext (ℓ w L : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (.opt (CryptoVerification.E2E.Costed.B 32))))
    (ρ : Env Γ) (he : noOps e = true)
    (hc : (e.eval ρ).1.length ≤ L)
    (hi : ∀ inner, (e.eval ρ).2 = some inner → inner.length ≤ L) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .checkShortCiphertext e) ρ ≤
      100 * L + 25000 := by
  change exprWork (e2eOpWeight ℓ w) e ρ +
    e2eOpWeight ℓ w (.inl .checkShortCiphertext) (e.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_noOps _ e ρ he, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w .checkShortCiphertext (fun _ _ h => nomatch h)
      (fun _ _ h => nomatch h)]
  rcases hx : e.eval ρ with ⟨c, inner?⟩
  rw [hx] at hc hi
  dsimp only at hc hi
  cases inner? with
  | none =>
      change 1600 * 4 + 1600 * ((1 + ((c.length + 31) / 32 + 1) + 1) + 1) ≤ _
      omega
  | some inner =>
      have hin := hi inner rfl
      change 1600 * 4 +
        1600 * ((1 + ((c.length + 31) / 32 + 1) + (1 + ((inner.length + 31) / 32 + 1))) + 1) ≤ _
      omega

private theorem op_work_partneredInnerBytes (ℓ w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .partneredInnerBytes))
    (ρ : Env Γ) (he : noOps e = true)
    (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.2.1) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .partneredInnerBytes e) ρ ≤
      100 * (e.eval ρ).2.2.2.length + 2800000 := by
  change exprWork (e2eOpWeight ℓ w) e ρ +
    e2eOpWeight ℓ w (.inl .partneredInnerBytes) (e.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_noOps _ e ρ he, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w .partneredInnerBytes (fun _ _ h => nomatch h)
      (fun _ _ h => nomatch h)]
  have hhio := hdr_io_le_of_bounded hhdr
  rcases hx : e.eval ρ with ⟨bobAcc, regIdA, hdr, c⟩
  rw [hx] at hhio
  dsimp only at hhio ⊢
  have hdom : ((e2ePureOps ℓ).dom .partneredInnerBytes).io (bobAcc, regIdA, hdr, c) =
      1 + 1 + (1 + 1 + (1 + CryptoVerification.E2E.Costed.hdrT.io hdr +
        ((c.length + 31) / 32 + 1))) := rfl
  change 1600 * 128 +
    1600 * (((e2ePureOps ℓ).dom .partneredInnerBytes).io (bobAcc, regIdA, hdr, c) +
      ((e2ePureOps ℓ).cod .partneredInnerBytes).io
        ((e2ePureOps ℓ).eval .partneredInnerBytes (bobAcc, regIdA, hdr, c))) ≤ _
  rw [hdom]
  cases hout : (e2ePureOps ℓ).eval .partneredInnerBytes (bobAcc, regIdA, hdr, c) with
  | none =>
      change _ + 1600 * (_ + 1) ≤ _; omega
  | some out =>
      have hbl := partneredInnerBytes_length_le (bobAcc, regIdA, hdr, c) out hout
      dsimp only at hbl
      change _ + 1600 * (_ + (1 + ((out.length + 31) / 32 + 1))) ≤ _; omega

private theorem op_work_encodeSessionRecord (ℓ w : ℕ) (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .encodeSessionRecord))
    (ρ : Env Γ) (he : noOps e = true)
    (hhdr : HdrBytesBounded 15000 (e.eval ρ).1.2.2.2)
    (hg : (BitCodec.encode (e.eval ρ).2).length ≤ 18 * ℓ + 2 ^ 26) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .encodeSessionRecord e) ρ ≤ 91000000000 := by
  change exprWork (e2eOpWeight ℓ w) e ρ +
    e2eOpWeight ℓ w (.inl .encodeSessionRecord) (e.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_noOps _ e ρ he, Nat.zero_add,
    e2eOpWeight_other_eq ℓ w .encodeSessionRecord (fun _ _ h => nomatch h)
      (fun _ _ h => nomatch h)]
  have hhio := hdr_io_le_of_bounded hhdr
  have hgio := ghostStIo_three_mul_le (e.eval ρ).2
  have hbio := binStIo_e2eEncodeSessionRecord_three_mul_le (ℓ := ℓ) (Pt := X25519Pt) (e.eval ρ)
  have hg_cap : (BitCodec.encode (e.eval ρ).2).length ≤ 85108864 := by linarith
  generalize hx : e.eval ρ = v at hhio hg_cap hgio hbio ⊢
  rcases v with ⟨⟨regA, regB, bobR, hdr⟩, g⟩
  dsimp only at hhio hg_cap hgio hbio
  have hdom : ((e2ePureOps ℓ).dom .encodeSessionRecord).io ((regA, (regB, (bobR, hdr))), g) =
      1 + (1 + 1 + (1 + 1 + (1 + 1 + CryptoVerification.E2E.Costed.hdrT.io hdr))) +
        ghostStIo g := rfl
  have hcod : ((e2ePureOps ℓ).cod .encodeSessionRecord).io
      ((e2ePureOps ℓ).eval .encodeSessionRecord ((regA, (regB, (bobR, hdr))), g)) =
      binStIo (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt)
        ((regA, (regB, (bobR, hdr))), g)) := rfl
  change 1600 * 24576 +
    1600 * (((e2ePureOps ℓ).dom .encodeSessionRecord).io ((regA, (regB, (bobR, hdr))), g) +
      ((e2ePureOps ℓ).cod .encodeSessionRecord).io
        ((e2ePureOps ℓ).eval .encodeSessionRecord ((regA, (regB, (bobR, hdr))), g))) ≤ _
  rw [hdom, hcod]
  linarith

private theorem ct_len_le_9500000 {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) {ct : Bytes}
    (hct_bits : (BitCodec.encode (some ct)).length ≤ 18 * ℓ + 2 ^ 26) :
    ct.length ≤ 9500000 := by
  have hs : (BitCodec.encode (some ct)).length = 9 * ct.length + 2 := by
    change (true :: BitCodec.encode ct).length = _
    rw [List.length_cons, encode_bytes_length]
  linarith

private theorem dynX_ijWrap_query_le {S : Setup} (ℓ w n idxVal : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {Γ : List (Ty (e2eSig ℓ))}
    (idxE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat)
    (bVal : Bool)
    (cE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env Γ)
    (hIdx : noOps idxE = true) (hcE : noOps cE = true)
    (hIdxEq : idxE.eval ρ = idxVal)
    (hcLen : 9 * (cE.eval ρ).length + 7 ≤ n)
    (hqIj : ∀ p c', 9 * c'.length ≤ n + 2 →
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij (idxVal, (p, c')) ≤
        130 * n + 33400000000) :
    exprWork (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).f
      (.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))) ρ +
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij
        ((Expr.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))).eval ρ) ≤
      142 * n + 33600000000 := by
  have hw1 := op_work_wrapWhisperWire ℓ w hℓ cE ρ hcE
  have hlenW := wrapWhisperWire_length_le (ℓ := ℓ) (cE.eval ρ)
  have hq1 := hqIj bVal ((e2ePureOps ℓ).eval .wrapWhisperWire (cE.eval ρ)) (by linarith)
  have hev : (Expr.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))).eval ρ =
      (idxVal, (bVal, (e2ePureOps ℓ).eval .wrapWhisperWire (cE.eval ρ))) := by
    rw [← hIdxEq]; rfl
  rw [hev]
  have hex : exprWork (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).f
      (.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))) ρ ≤
      100 * (cE.eval ρ).length + 101000000 :=
    (exprWork_pair_le (le_of_eq (exprWork_eq_zero_of_noOps _ idxE ρ hIdx))
      (exprWork_pair_le (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl)) hw1)).trans (by linarith)
  linarith

private theorem dynX_dlArmKeygen_le (S : Setup) (ℓ w n : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat CryptoVerification.E2E.Costed.smQT).denote)
    (rest1 rest2 : _)
    (dlP : (Ty.prod .bool (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote)
    (hisqFit : Fits w isq.1)
    (hi190 : isq.1 < 2 ^ 190)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hOrigBytes : ∀ i, Fits w i → ∀ om, s.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2)
    (hc_n : 9 * dlP.2.length + 8 ≤ n)
    (hc192 : dlP.2.length < 2 ^ 192) :
    dynX (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons dlP (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))) ≤
      190 * n + 40000000000 := by
  have hcap : 390 * (18 * ℓ + 2 ^ 26) + 60000006 ≤ 33300000000 := by linarith
  have hqDl : ∀ p c', 9 * c'.length ≤ n + 2 →
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl (isq.1, (p, c')) ≤
        130 * n + 33400000000 := by
    intro p c' hc'
    rw [e2eSiteD_dl_eq]
    have hxq := hQ.2 (.inl (.inr (.inr .dl))) trivial (isq.1, (p, c'))
    have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .dl)))
        (isq.1, (p, c')))).length ≤ n + 392 := by
      have he : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .dl)))
          (isq.1, (p, c'))) = true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .dl (isq.1, (p, c'))) := rfl
      rw [he, List.length_cons]
      have := encode_bh_dl_len_le (S := S) (ℓ := ℓ) isq.1 p c' hi190 hc'
      linarith
    linarith
  have hqDlWrap : ∀ p c', c'.length ≤ 2 * ℓ + 2688 →
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl (isq.1, (p, c')) ≤
        36000000000 := by
    intro p c' hc'
    rw [e2eSiteD_dl_eq]
    have hxq := hQ.2 (.inl (.inr (.inr .dl))) trivial (isq.1, (p, c'))
    have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .dl)))
        (isq.1, (p, c')))).length ≤ 18 * ℓ + 24582 := by
      have he : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .dl)))
          (isq.1, (p, c'))) = true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .dl (isq.1, (p, c'))) := rfl
      rw [he, List.length_cons]
      have := encode_bh_dl_wrapPreKey_len_le (S := S) (ℓ := ℓ) isq.1 p c' hi190 hc'
      linarith
    linarith
  have hqIj : ∀ p c', 9 * c'.length ≤ n + 2 →
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij (isq.1, (p, c')) ≤
        130 * n + 33400000000 := by
    intro p c' hc'
    rw [e2eSiteD_ij_eq]
    have hxq := hQ.2 (.inl (.inr (.inr .ij))) trivial (isq.1, (p, c'))
    have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .ij)))
        (isq.1, (p, c')))).length ≤ n + 392 := by
      have he : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .ij)))
          (isq.1, (p, c'))) = true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ij (isq.1, (p, c'))) := rfl
      rw [he, List.length_cons]
      have := encode_bh_ij_len_le (S := S) (ℓ := ℓ) isq.1 p c' hi190 hc'
      linarith
    linarith
  unfold cliAdapterDlArmKeygen
  refine (dynX_ite_le (B₀ := 0) (B := 190 * n + 40000000000)
    (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
    (fun _ => ?_) (fun _ => ?_)).trans (by linarith)
  · refine (dynX_caseOpt_le (B₀ := 0) (B := 190 * n + 40000000000)
      (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
      (fun _ => Nat.zero_le _) fun inst hInst => ?_).trans (by linarith)
    dsimp only [Expr.eval, Expr.v3, Expr.v4, env_get_zero, env_get_succ] at hInst
    have hhdr1 := hInstBytes isq.1 hisqFit inst hInst
    refine (dynX_caseOpt_le (B₀ := 0) (B := 190 * n + 40000000000)
      (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
      (fun _ => Nat.zero_le _) fun orig hOrig => ?_).trans (by linarith)
    dsimp only [Expr.eval, Expr.v4, Expr.v5, env_get_zero, env_get_succ] at hOrig
    have hhdr0 := hOrigBytes isq.1 hisqFit orig hOrig
    refine (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 178 * n + 39000000000)
      ((op_work_parsePreKeyWire ℓ w (.snd .v2) _ rfl).trans (by
        dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; linarith))
      (fun _ => ?_) (fun out hPPK => ?_)).trans (by linarith)
    · refine (dynX_caseOpt_le (B₀ := 12 * n + 20000) (B := 166 * n + 34800000000)
        ((op_work_splitWhisperWire ℓ w (.snd .v2) _ rfl).trans (by
          dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; linarith))
        (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
          (fun _ _ => le_rfl)).trans (by linarith))
        fun body hSW => ?_).trans (by linarith)
      · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
          (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; linarith) hqIj
      · dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hSW
        have hb_le := splitWhisperWire_length_le dlP.2 body hSW
        refine (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 154 * n + 34700000000)
          ((op_work_parsePreKeyWire ℓ w .v0 _ rfl).trans (by
            dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
          (fun _ => (dynX_ite_le (B₀ := 6 * n + 30000) (B := 142 * n + 33600000000)
            ((op_work_bytesLen ℓ w hwWin .v0 _ rfl
              (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact lt_of_le_of_lt hb_le hc192)).trans
              (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
            (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
              (fun _ _ => le_rfl)).trans (by linarith))
            (fun _ => (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0) ?_
              (fun _ _ => le_rfl)).trans (by linarith))).trans (by linarith))
          (fun _ _ => (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0) ?_
            (fun _ _ => le_rfl)).trans (by linarith))).trans (by linarith)
        · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
            (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith) hqIj
        · have hq1 := hqDl true body (by linarith)
          dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v6, env_get_zero, env_get_succ]
          linarith
        · have hq1 := hqIj true dlP.2 (by linarith)
          dsimp only [exprWork, Expr.eval, Expr.v4, env_get_zero, env_get_succ]
          linarith
    · dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hPPK
      obtain ⟨_, hin_le⟩ := parsePreKeyWire_out_props dlP.2 out hPPK
      refine (dynX_ite_le (B₀ := 6 * n + 30000) (B := 172 * n + 38000000000)
        ((op_work_bytesLen ℓ w hwWin (.snd (.snd .v0)) _ rfl
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact lt_of_le_of_lt hin_le hc192)).trans
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
        (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
          (fun _ _ => le_rfl)).trans (by linarith))
        (fun _ => ?_)).trans (by linarith)
      · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith) hqIj
      · refine (dynX_caseOpt_le (B₀ := 12 * n + 2800000) (B := 142 * n + 37000000000)
          ((op_work_partneredInnerBytes ℓ w _ _ rfl
            (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; exact hhdr1)).trans
            (by dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ]; linarith))
          (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
            (fun _ _ => le_rfl)).trans (by linarith))
          fun inner' hPib => ?_).trans (by linarith)
        · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
            (by dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ]; linarith) hqIj
        · have hInLe : inner'.length ≤ dlP.2.length := by
            have hPib' : (e2ePureOps ℓ).eval .partneredInnerBytes
                (inst.2, (inst.1.1, (inst.1.2.2.2, dlP.2))) = some inner' := hPib
            exact partneredInnerBytes_length_le (ℓ := ℓ) _ inner' hPib'
          refine (dynX_bind_ret_le (B₁ := 0) (B₂ := 142 * n + 37000000000)
            (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl)) ?_).trans (by linarith)
          refine (dynX_bind_ret_le (B₁ := 0) (B₂ := 142 * n + 37000000000)
            (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl)) ?_).trans (by linarith)
          refine (dynX_bind_query_le (B₁ := 142 * n + 37000000000) (B₂ := 0) ?_
            (fun _ _ => ?_)).trans (by linarith)
          · have hq1 := hqDlWrap true
              ((e2ePureOps ℓ).eval .wrapPreKeyWire (orig.1, (orig.2, inner')))
              (wrapPreKeyWire_length_le _)
            refine (Nat.add_le_add (exprWork_pair_le
              (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
              (exprWork_pair_le (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
                (op_work_wrapPreKeyWire_gen ℓ w dlP.2.length hℓ _ _ rfl
                  (by dsimp only [Expr.eval, Expr.rename, env_get_zero, env_get_succ]; exact hhdr0)
                  (by dsimp only [Expr.eval, Expr.rename, env_get_zero, env_get_succ]; exact hInLe))))
              (show (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl _ ≤ 36000000000 from
                hq1)).trans ?_
            linarith
          · dsimp only [dynX]
            exact le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl)
  · refine (dynX_caseOpt_le (B₀ := 12 * n + 20000) (B := 148 * n + 33500000000)
      ((op_work_splitWhisperWire ℓ w (.snd .v0) _ rfl).trans (by
        dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
      (fun _ => (dynX_ite_le (B₀ := 6 * n + 30000) (B := 130 * n + 33400000000)
        ((op_work_bytesLen ℓ w hwWin (.snd .v0) _ rfl
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact hc192)).trans
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
        (fun _ => (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0) ?_
          (fun _ _ => le_rfl)).trans (by linarith))
        (fun _ => Nat.zero_le _)).trans (by linarith))
      fun body hSW => ?_).trans (by linarith)
    · have hq1 := hqDl dlP.1 dlP.2 (by linarith)
      dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v3, env_get_zero, env_get_succ]
      linarith
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hSW
      have hb_le := splitWhisperWire_length_le dlP.2 body hSW
      refine (dynX_ite_le (B₀ := 6 * n + 30000) (B := 130 * n + 33400000000)
        ((op_work_bytesLen ℓ w hwWin .v0 _ rfl
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact lt_of_le_of_lt hb_le hc192)).trans
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
        (fun _ => Nat.zero_le _)
        (fun _ => ?_)).trans (by linarith)
      refine (dynX_bind_ret_le (B₁ := 0) (B₂ := 130 * n + 33400000000)
        (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl)) ?_).trans (by linarith)
      refine (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0) ?_
        (fun _ _ => ?_)).trans (by linarith)
      · have hq1 := hqDl false body (by linarith)
        dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v1, Expr.v4, env_get_zero, env_get_succ]
        linarith
      · dsimp only [dynX]
        exact le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl)

private theorem dynX_ijArmKeygen_false_le (S : Setup) (ℓ w n : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat CryptoVerification.E2E.Costed.smQT).denote)
    (rest1 rest2 rest3 : _)
    (ijP : (Ty.prod .bool (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote)
    (hijF : ijP.1 = false)
    (hc_n : 9 * ijP.2.length + 7 ≤ n)
    (hc192 : ijP.2.length < 2 ^ 192)
    (hqIj : ∀ p c', 9 * c'.length ≤ n + 2 →
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij (isq.1, (p, c')) ≤
        130 * n + 33400000000) :
    dynX (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
        (.cons isq (.cons s (.cons qv .nil))))))) ≤
      218 * n + 35000000000 := by
  unfold cliAdapterIjArmKeygen
  refine (dynX_ite_le (B₀ := 0) (B := 218 * n + 35000000000)
    (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
    (fun hT => by
      dsimp only [Expr.eval, Expr.v0, env_get_zero] at hT
      rw [hijF] at hT; cases hT)
    (fun _ => ?_)).trans (by linarith)
  refine (dynX_caseOpt_le (B₀ := 12 * n + 20000) (B := 178 * n + 34900000000)
    ((op_work_splitWhisperWire ℓ w (.snd .v0) _ rfl).trans (by
      dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
    (fun _ => Nat.zero_le _)
    fun body hSW => ?_).trans (by linarith)
  dsimp only [Expr.eval, Expr.v0, env_get_zero] at hSW
  have hb_le := splitWhisperWire_length_le ijP.2 body hSW
  have hChk : exprWork (e2eOpWeight ℓ w)
      (.and (capOkBytesExpr (.snd .v1))
        (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) .none)))
      (.cons body (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
        (.cons isq (.cons s (.cons qv .nil)))))))) ≤ 18 * n + 55000 := by
    have c1 := op_work_bytesLen ℓ w hwWin (.snd .v1)
      (.cons body (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
        (.cons isq (.cons s (.cons qv .nil)))))))) rfl hc192
    have c2 := op_work_checkShortCiphertext ℓ w ijP.2.length
      (.pair (.snd .v1) .none)
      (.cons body (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
        (.cons isq (.cons s (.cons qv .nil)))))))) rfl le_rfl (fun _ h => nomatch h)
    dsimp only [capOkBytesExpr, exprWork, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at c1 c2 ⊢
    linarith
  refine (dynX_ite_le (B₀ := 18 * n + 55000) (B := 160 * n + 34700000000) hChk
    (fun _ => ?_) (fun _ => Nat.zero_le _)).trans (by linarith)
  refine (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 148 * n + 34600000000)
    ((op_work_parsePreKeyWire ℓ w .v0 _ rfl).trans (by
      dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
    (fun _ => ?_) (fun _ _ => ?_)).trans (by linarith)
  · refine (dynX_ite_le (B₀ := 6 * n + 30000) (B := 142 * n + 33600000000)
      ((op_work_bytesLen ℓ w hwWin .v0 _ rfl
        (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact lt_of_le_of_lt hb_le hc192)).trans
        (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
      (fun _ => ?_) (fun _ => ?_)).trans (by linarith)
    · refine (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
        (fun _ _ => le_rfl)).trans (by linarith)
      exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
        (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hqIj
    · refine (dynX_bind_ret_le (B₁ := 0) (B₂ := 130 * n + 33400000000)
        (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl)) ?_).trans (by linarith)
      refine (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0) ?_
        (fun _ _ => ?_)).trans (by linarith)
      · have hq1 := hqIj false body (by linarith)
        dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v1, Expr.v5, env_get_zero, env_get_succ]
        linarith
      · dsimp only [dynX]
        exact le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl)
  · refine (dynX_bind_ret_le (B₁ := 0) (B₂ := 142 * n + 33600000000)
      (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl)) ?_).trans (by linarith)
    refine (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
      (fun _ _ => ?_)).trans (by linarith)
    · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
        (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; linarith) hqIj
    · dsimp only [dynX]
      exact le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl)

private theorem dynX_ijArmKeygen_le (S : Setup) (ℓ w n : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat CryptoVerification.E2E.Costed.smQT).denote)
    (rest1 rest2 rest3 : _)
    (ijP : (Ty.prod .bool (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote)
    (hisqFit : Fits w isq.1)
    (hi190 : isq.1 < 2 ^ 190)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hc_n : 9 * ijP.2.length + 7 ≤ n)
    (hc192 : ijP.2.length < 2 ^ 192) :
    dynX (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
        (.cons isq (.cons s (.cons qv .nil))))))) ≤
      218 * n + 35000000000 := by
  have hcap : 390 * (18 * ℓ + 2 ^ 26) + 60000006 ≤ 33300000000 := by linarith
  have hqIj : ∀ p c', 9 * c'.length ≤ n + 2 →
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij (isq.1, (p, c')) ≤
        130 * n + 33400000000 := by
    intro p c' hc'
    rw [e2eSiteD_ij_eq]
    have hxq := hQ.2 (.inl (.inr (.inr .ij))) trivial (isq.1, (p, c'))
    have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .ij)))
        (isq.1, (p, c')))).length ≤ n + 392 := by
      have he : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .ij)))
          (isq.1, (p, c'))) = true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ij (isq.1, (p, c'))) := rfl
      rw [he, List.length_cons]
      have := encode_bh_ij_len_le (S := S) (ℓ := ℓ) isq.1 p c' hi190 hc'
      linarith
    linarith
  by_cases hijF : ijP.1 = false
  · exact dynX_ijArmKeygen_false_le S ℓ w n hwWin hℓ s qv isq rest1 rest2 rest3 ijP hijF
      hc_n hc192 hqIj
  unfold cliAdapterIjArmKeygen
  refine (dynX_ite_le (B₀ := 0) (B := 218 * n + 35000000000)
    (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
    (fun _ => ?_)
    (fun hF => by
      dsimp only [Expr.eval, Expr.v0, env_get_zero] at hF
      exact False.elim (hijF hF))).trans (by linarith)
  refine (dynX_caseOpt_le (B₀ := 12 * n + 20000) (B := 206 * n + 34900000000)
    ((op_work_splitWhisperWire ℓ w (.snd .v0) _ rfl).trans (by
      dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
    (fun _ => ?_) (fun body hSW => ?_)).trans (by linarith)
  · refine (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 194 * n + 34800000000)
      ((op_work_parsePreKeyWire ℓ w (.snd .v0) _ rfl).trans (by
        dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
      (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
        (fun _ _ => le_rfl)).trans (by linarith))
      fun out hPPK => ?_).trans (by linarith)
    · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
        (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith) hqIj
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hPPK
      obtain ⟨_, hin_le⟩ := parsePreKeyWire_out_props ijP.2 out hPPK
      have hChk : exprWork (e2eOpWeight ℓ w)
          (.and (capOkBytesExpr (.snd .v1))
            (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) (.some (.snd (.snd .v0))))))
          (.cons out (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
            (.cons isq (.cons s (.cons qv .nil)))))))) ≤ 18 * n + 55000 := by
        have c1 := op_work_bytesLen ℓ w hwWin (.snd .v1)
          (.cons out (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
            (.cons isq (.cons s (.cons qv .nil)))))))) rfl hc192
        have c2 := op_work_checkShortCiphertext ℓ w ijP.2.length
          (.pair (.snd .v1) (.some (.snd (.snd .v0))))
          (.cons out (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
            (.cons isq (.cons s (.cons qv .nil)))))))) rfl le_rfl
          (fun _ h => by
            dsimp only [Expr.eval, Expr.v0, env_get_zero] at h
            rw [← Option.some.inj h]; exact hin_le)
        dsimp only [capOkBytesExpr, exprWork, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at c1 c2 ⊢
        linarith
      refine (dynX_ite_le (B₀ := 18 * n + 55000) (B := 176 * n + 34700000000) hChk
        (fun _ => ?_)
        (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
          (fun _ _ => le_rfl)).trans (by linarith))).trans (by linarith)
      · refine (dynX_caseOpt_le (B₀ := 0) (B := 176 * n + 34700000000)
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
          (fun _ => Nat.zero_le _) fun inst hInst => ?_).trans (by linarith)
        dsimp only [Expr.eval, Expr.v5, Expr.v6, env_get_zero, env_get_succ] at hInst
        have hhdrB := hInstBytes isq.1 hisqFit inst hInst
        refine (dynX_caseOpt_le (B₀ := 0) (B := 176 * n + 34700000000)
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
          (fun _ => Nat.zero_le _) fun orig _ => ?_).trans (by linarith)
        refine (dynX_ite_le (B₀ := 0) (B := 176 * n + 34700000000)
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
          (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
            (fun _ _ => le_rfl)).trans (by linarith))
          (fun _ => ?_)).trans (by linarith)
        · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
            (by dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ]; linarith) hqIj
        · refine (dynX_caseOpt_le (B₀ := 12 * n + 2800000) (B := 160 * n + 34600000000)
            ((op_work_partneredInnerBytes ℓ w _ _ rfl
              (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; exact hhdrB)).trans
              (by dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ]; linarith))
            (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
              (fun _ _ => le_rfl)).trans (by linarith))
            fun inner' hPib => ?_).trans (by linarith)
          · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
              (by dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ]; linarith) hqIj
          · have hInLe : inner'.length ≤ ijP.2.length := by
              have hPib' : (e2ePureOps ℓ).eval .partneredInnerBytes
                  (true, (inst.1.1, (inst.1.2.2.2, ijP.2))) = some inner' := hPib
              exact partneredInnerBytes_length_le (ℓ := ℓ) _ inner' hPib'
            refine (dynX_ite_le (B₀ := 6 * n + 30000) (B := 154 * n + 34500000000)
              ((op_work_bytesLen ℓ w hwWin .v0 _ rfl
                (by dsimp only [Expr.eval, Expr.v0, env_get_zero]
                    exact lt_of_le_of_lt hInLe hc192)).trans
                (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
              (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
                (fun _ _ => le_rfl)).trans (by linarith))
              (fun _ => ?_)).trans (by linarith)
            · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
                (by dsimp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ]; linarith) hqIj
            · refine (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 142 * n + 33600000000)
                ((op_work_parsePreKeyWire ℓ w .v0 _ rfl).trans (by
                  dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
                (fun _ => (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0) ?_
                  (fun _ _ => le_rfl)).trans (by linarith))
                (fun _ _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
                  (fun _ _ => le_rfl)).trans (by linarith))).trans (by linarith)
              · have hq1 := hqIj true inner' (by linarith)
                dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero, env_get_succ]
                linarith
              · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
                  (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hqIj
      · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
          (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hqIj
  · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hSW
    have hb_le := splitWhisperWire_length_le ijP.2 body hSW
    have hChk : exprWork (e2eOpWeight ℓ w)
        (.and (capOkBytesExpr (.snd .v1))
          (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) .none)))
        (.cons body (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
          (.cons isq (.cons s (.cons qv .nil)))))))) ≤ 18 * n + 55000 := by
      have c1 := op_work_bytesLen ℓ w hwWin (.snd .v1)
        (.cons body (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
          (.cons isq (.cons s (.cons qv .nil)))))))) rfl hc192
      have c2 := op_work_checkShortCiphertext ℓ w ijP.2.length
        (.pair (.snd .v1) .none)
        (.cons body (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
          (.cons isq (.cons s (.cons qv .nil)))))))) rfl le_rfl (fun _ h => nomatch h)
      dsimp only [capOkBytesExpr, exprWork, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at c1 c2 ⊢
      linarith
    refine (dynX_ite_le (B₀ := 18 * n + 55000) (B := 160 * n + 34700000000) hChk
      (fun _ => (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 148 * n + 34600000000)
        ((op_work_parsePreKeyWire ℓ w .v0 _ rfl).trans (by
          dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
        (fun _ => (dynX_ite_le (B₀ := 6 * n + 30000) (B := 142 * n + 33600000000)
          ((op_work_bytesLen ℓ w hwWin .v0 _ rfl
            (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact lt_of_le_of_lt hb_le hc192)).trans
            (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith))
          (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
            (fun _ _ => le_rfl)).trans (by linarith))
          (fun _ => (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0) ?_
            (fun _ _ => le_rfl)).trans (by linarith))).trans (by linarith))
        (fun _ _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
          (fun _ _ => le_rfl)).trans (by linarith))).trans (by linarith))
      (fun _ => (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0) ?_
        (fun _ _ => le_rfl)).trans (by linarith))).trans (by linarith)
    · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
        (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hqIj
    · have hq1 := hqIj true body (by linarith)
      dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v5, env_get_zero, env_get_succ]
      linarith
    · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
        (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hqIj
    · exact dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _ rfl rfl rfl
        (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith) hqIj

private theorem e2eSiteD_ki_translateDown_le (S : Setup) (ℓ w n : ℕ) (hwWin : RAMWordWindow w)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    (gq : (BhCliGA S ℓ).Domain) {Γ : List (Ty (e2eSig ℓ))} (ρ : Env Γ)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (q_ki : KeyIndQuery S) (hgq_eq : gq = .inl (.inl q_ki))
    (hlen : (BitCodec.encode gq).length ≤ n)
    (he : e.eval ρ = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki) :
    (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ki
      ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) e).eval ρ) ≤
      97 * (n + 1) + 60000006 := by
  rw [e2eSiteD_ki_eq]
  have hEv := eval_translateKeyIndQDownExpr_local (S := S) (ℓ := ℓ)
    (decT := x25519DecT) (encT := x25519EncT) e ρ q_ki he
  have hxq := hQ.1
    ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) e).eval ρ)
  have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
      (.inl (.inr (.inr .ki)))
      ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) e).eval ρ))).length ≤
      n + 1 := by
    have henc : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
        (.inl (.inr (.inr .ki)))
        ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) e).eval ρ)) =
        true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki
          ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) e).eval ρ)) := rfl
    rw [henc, List.length_cons]
    have hBhEq : bhAdapterToQ S ℓ X25519Pt .ki
        ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) e).eval ρ) =
        .inl (.inl (translateKeyIndQDownPure q_ki)) := by
      dsimp only [bhAdapterToQ]
      rw [reductionDsl_keyIndQdec_eq_costed, hEv]
    rw [hBhEq]
    have hLenDown : (BitCodec.encode
        (Sum.inl (Sum.inl (translateKeyIndQDownPure q_ki)) : (BhGA S ℓ).Domain)).length =
        (BitCodec.encode gq).length := by
      rw [hgq_eq]
      change (false :: false :: BitCodec.encode (translateKeyIndQDownPure q_ki)).length =
        (false :: false :: BitCodec.encode q_ki).length
      simp only [List.length_cons, encode_translateKeyIndQDownPure_len]
    rw [hLenDown]
    linarith
  linarith

private theorem dynX_e2e_handle_keygen_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote)
    (hDrvBytes :
      (∀ e ∈ s₀.2.2.1, e.2.1.length ≤ 15000) ∧
      (∀ e ∈ s₀.2.2.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
      (∀ e ∈ s₀.2.2.2.2.1, e.2.length ≤ 15000) ∧
      (∀ e ∈ s₀.2.2.2.2.2.1,
        BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2))
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s₀.1)
    (hOrigBytes : ∀ i, Fits w i → ∀ om, s₀.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2)
    {gq : (BhCliGA S ℓ).Domain}
    (hlen : (BitCodec.encode gq).length ≤ n) :
    dynX (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)) ≤
      16000 * (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost +
        220 * n + 125000000000 := by
  obtain ⟨hqSub2, hnIOFit, _, hn_le_nIO, _, hnIO_sub20, _, _⟩ :=
    hop1WidthCore_bounds hwWin hWC
  have hnFit : Fits w n := lt_of_le_of_lt hn_le_nIO hnIOFit
  have hnSub20 : n ≤ 2 ^ (w - 20) := le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)
  have hn192 : n < 2 ^ 192 := lt_of_lt_of_le hnFit (Nat.pow_le_pow_right (by decide) hwWin.2)
  have h190 : 2 ^ (w - 2) ≤ 2 ^ 190 :=
    Nat.pow_le_pow_right (by decide) (by have := hwWin.2; omega)
  have hqStartFit : Fits w qStart := by
    have hpow2 : 2 ^ (w - 2) < 2 ^ w :=
      Nat.pow_lt_pow_right (by decide) (by have := hwWin.1; omega)
    exact lt_of_le_of_lt hqSub2 hpow2
  obtain ⟨_, _, hSmLen⟩ := qenc_clampSatGq_props hwWin hℓ hnFit hnSub20 gq hlen
  obtain ⟨hKi, _, hTr, hCh, _, _, hCr⟩ := hA
  have hcap : 390 * (18 * ℓ + 2 ^ 26) + 60000006 ≤ 33300000000 := by linarith
  have hCostGe := cliAdapterHop1KeygenHandle_cost_ge S ℓ b qStart
  let hc := (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost
  let B_tot := 16000 * hc + 220 * n + 125000000000
  let qv : (e2eBhAdapterCodec S ℓ).Q.denote :=
    (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)
  change dynX (e2eAnsPred S ℓ w (hwPos hwWin) A)
    (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
    (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
    (.cons s₀ (.cons qv .nil)) ≤ B_tot
  unfold cliAdapterHop1KeygenHandle
  refine (dynX_caseSum_le (B₀ := 0) (B := B_tot)
    (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
    (fun kc hqv => ?_) (fun isq hisq => ?_)).trans (by linarith)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hqv
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine (dynX_caseSum_le (B₀ := 0) (B := B_tot)
      (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
      (fun kq hkc => ?_) (fun sid hkc => ?_)).trans (by linarith)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hkc
      have hgq_ki : ∃ q_ki, gq = .inl (.inl q_ki) ∧
          kq = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki := by
        rw [hkc] at hqv
        rcases gq with (q_ki | _) | _
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv
          exact ⟨q_ki, rfl, Sum.inl.inj (Sum.inl.inj hqv.symm)⟩
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
      obtain ⟨q_ki, hgq_eq, rfl⟩ := hgq_ki
      have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ki
          (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki) ≤ 97 * (n + 1) + 60000006 := by
        rw [e2eSiteD_ki_eq]
        have hxq := hQ.1 (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki)
        have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
            (.inl (.inr (.inr .ki)))
            (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki))).length ≤ n + 1 := by
          have he : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
              (.inl (.inr (.inr .ki)))
              (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki)) =
              true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki
                (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki)) := rfl
          rw [he, List.length_cons]
          have hbh := encode_bh_ki_len_le q_ki hgq_eq hlen
          linarith
        linarith
      refine (dynX_ite_le (B₀ := 0) (B := M_id_on S b * 10000 + 97 * (n + 1) + 90000000)
        (le_of_eq (exprWork_isRoQueryExpr_zero .v0 _ rfl))
        (fun _ => (dynX_bind_query_le (B₁ := 97 * (n + 1) + 60000006) (B₂ := 0)
          (by dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero]; linarith)
          (fun _ _ => le_rfl)).trans (by linarith))
        (fun _ => ?_)).trans (by dsimp only [B_tot, hc]; linarith)
      refine (dynX_ite_le (B₀ := M_id_on S b * 10000) (B := 97 * (n + 1) + 90000000)
        (exprWork_isUninitGenOpkExpr_le S b ℓ w hS (.snd (.snd .v2)) .v0 _ rfl rfl)
        (fun _ => Nat.zero_le _) (fun _ => ?_)).trans (by linarith)
      refine (dynX_caseSum_le (B₀ := 0) (B := 97 * (n + 1) + 90000000)
        (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
        (fun u hEqU => ?_) (fun rest hEqR => ?_)).trans (by linarith)
      · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hEqU
        refine (dynX_bind_query_le (B₁ := 97 * (n + 1) + 60000006) (B₂ := 24000000)
          (by
            dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero]
            rw [← hEqU]; linarith)
          fun kr hkr => ?_).trans (by linarith)
        have hkrLen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w (hwPos hwWin) A _ kr).1 hkr)
        refine (dynX_caseSum_le (B₀ := 0) (B := 24000000)
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
          (fun _ _ => Nat.zero_le _) fun _ _ => ?_).trans (by linarith)
        refine (dynX_caseSum_le (B₀ := 0) (B := 24000000)
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
          (fun _ _ => ?_) (fun _ _ => ?_)).trans (by linarith)
        · refine (dynX_bind_sample_le (B₁ := 6) (B₂ := 12000000)
            (by dsimp only [e2eSiteD, exprWork]; omega) fun _ => ?_).trans (by linarith)
          dsimp only [dynX]
          have hz : ∀ {t : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))}
              (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
              noOps e = true → exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 :=
            fun e ρ' h => le_of_eq (exprWork_eq_zero_of_noOps _ e ρ' h)
          refine (exprWork_pair_le (hz _ _ rfl)
            (exprWork_pair_le (hz _ _ rfl)
              (exprWork_pair_le (hz _ _ rfl)
                (exprWork_pair_le
                  (Nat.add_le_add (hz _ _ rfl)
                    (Nat.add_le_add (exprWork_pair_le (hz _ _ rfl)
                      (exprWork_pair_le (hz _ _ rfl) (exprWork_bv256LowU32Expr_le ℓ w .v0 _ rfl)))
                      (hz _ _ rfl)))
                  (hz _ _ rfl))))).trans (by linarith)
        · dsimp only [dynX]
          refine (exprWork_pair_le
            (exprWork_inl_le (exprWork_inl_le
              (exprWork_translateKeyIndRUpExpr_le ℓ w hwWin .v2 _ rfl
                (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; exact hkrLen))))
            (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))).trans (by linarith)
      · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hEqR
        refine (dynX_bind_query_le (B₁ := 97 * (n + 1) + 60100000) (B₂ := 24000000)
          ?_ fun kr hkr => ?_).trans (by linarith)
        · refine (Nat.add_le_add (b := 80000) (d := 97 * (n + 1) + 60000006) ?_ ?_).trans
            (by clear * -; omega)
          · exact exprWork_translateKeyIndQDownExpr_le ℓ w (.inr .v0) _ rfl
          · exact e2eSiteD_ki_translateDown_le S ℓ w n hwWin qc hQ gq _ (.inr .v0) q_ki hgq_eq hlen
              (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact hEqR.symm)
        · have hkrLen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w (hwPos hwWin) A _ kr).1 hkr)
          dsimp only [dynX]
          refine (exprWork_pair_le
            (exprWork_inl_le (exprWork_inl_le
              (exprWork_translateKeyIndRUpExpr_le ℓ w hwWin .v0 _ rfl
                (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact hkrLen))))
            (exprWork_pair_le (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
              (exprWork_pair_le (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
                (exprWork_stepBaseMirrorKeygenNonInitExpr_le S b ℓ w (.snd (.snd .v4))
                  (translateKeyIndQDownExpr (.inr .v1)) .v0 _ rfl
                  (exprWork_translateKeyIndQDownExpr_le ℓ w (.inr .v1) _ rfl) rfl)))).trans
            (by linarith)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hkc
      have hgq_ctl : ∃ cq, gq = .inl (.inr cq) ∧
          sid = CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq) := by
        rw [hkc] at hqv
        rcases gq with (_ | cq) | _
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv
          exact ⟨cq, rfl, Sum.inr.inj (Sum.inl.inj hqv.symm)⟩
        · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hqv; cases hqv
      obtain ⟨cq, hgq_eq, rfl⟩ := hgq_ctl
      have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ctl
          (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq)) ≤
          130 * (n + 1) + 33300000000 := by
        rw [e2eSiteD_ctl_eq]
        have hxq := hQ.2 (.inl (.inr (.inr .ctl))) trivial
          (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq))
        have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
            (.inl (.inr (.inr .ctl)))
            (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq)))).length ≤ n + 1 := by
          have he : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
              (.inl (.inr (.inr .ctl)))
              (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq))) =
              true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ctl
                (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq))) := rfl
          rw [he, List.length_cons]
          have hbh := encode_bh_ctl_len_le cq hgq_eq hlen
          linarith
        linarith
      refine (dynX_bind_query_le (B₁ := 130 * (n + 1) + 33300000000) (B₂ := 16000 * hc + 200000)
        (by dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero]; linarith)
        (fun y _ => (dynX_caseOpt_le (B₀ := 0) (B := 16000 * hc + 200000)
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
          (fun _ => Nat.zero_le _)
          (fun idx0 _ => (dynX_caseOpt_le (B₀ := 16000 * hc + 200000) (B := 0)
            (exprWork_guardPromoteKeygenExpr_le S ℓ b qStart w hwWin hS (.snd (.snd .v4)) .v2 _
              rfl rfl (by dsimp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ]; exact hDrvBytes))
            (fun _ => le_rfl)
            (fun _ _ => le_rfl)).trans
            (by linarith))).trans (by linarith))).trans
        (by dsimp only [B_tot]; linarith)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hisq
    refine (dynX_ite_le (B₀ := 0) (B := B_tot)
      (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
      (fun hlt_b => ?_) (fun _ => Nat.zero_le _)).trans (by linarith)
    dsimp only [Expr.eval, Expr.v0, env_get_zero] at hlt_b
    have hlt : isq.1 < qStart := of_decide_eq_true hlt_b
    have hisqFit : Fits w isq.1 := lt_trans hlt hqStartFit
    have hi190 : isq.1 < 2 ^ 190 := lt_of_lt_of_le hlt (hqSub2.trans h190)
    have hgq_inr : ∃ idx sq, gq = .inr ⟨idx, sq⟩ ∧
        isq = (min idx (2 ^ (w - 2)), CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq) := by
      rcases gq with (_ | _) | ⟨idx, sq⟩
      · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hisq; cases hisq
      · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hisq; cases hisq
      · dsimp only [qv, clampSatGq, e2eAdapterCodec] at hisq
        exact ⟨idx, sq, rfl, Sum.inr.inj hisq.symm⟩
    obtain ⟨idx, sq, hgq_eq, hisq_eq⟩ := hgq_inr
    obtain ⟨hdl_c, hij_c⟩ := hSmLen idx sq hgq_eq
    unfold cliAdapterSmDispatchKeygen
    refine (dynX_caseSum_le (B₀ := 0) (B := B_tot)
      (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
      (fun trP _ => ?_) (fun rest1 hsq1 => ?_)).trans (by linarith)
    · unfold cliAdapterTrArmKeygen
      refine (dynX_caseOpt_le (B₀ := 0) (B := 40000000000)
        (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
        (fun _ => Nat.zero_le _)
        fun inst hInst => ?_).trans (by dsimp only [B_tot]; linarith)
      dsimp only [Expr.eval, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at hInst
      have hhdrB := hInstBytes isq.1 hisqFit inst hInst
      have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .tr (isq.1, trP) ≤
          36000000000 := by
        rw [e2eSiteD_tr_eq]
        have hxq := hQ.2 (.inl (.inr (.inr .tr))) trivial (isq.1, trP)
        have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
            (.inl (.inr (.inr .tr))) (isq.1, trP))).length ≤ 16 * 10 ^ 6 + 915 := by
          have he : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
              (.inl (.inr (.inr .tr))) (isq.1, trP)) =
              true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .tr (isq.1, trP)) := rfl
          rw [he, List.length_cons]
          have := encode_bh_tr_len_le (S := S) (ℓ := ℓ) (isq.1, trP) hi190
          linarith
        linarith
      refine (dynX_bind_query_le (B₁ := 36000000000) (B₂ := 3000000000)
        (by dsimp only [exprWork, Expr.eval, Expr.v1, Expr.v2, env_get_zero, env_get_succ]; linarith)
        fun y hy => (dynX_caseOpt_le (B₀ := 0) (B := 3000000000)
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
          (fun _ => Nat.zero_le _)
          fun ct hct => ?_).trans (by linarith)).trans (by linarith)
      dsimp only [Expr.eval, Expr.v0, env_get_zero] at hct
      rw [hct] at hy
      have hct95 := ct_len_le_9500000 hℓ
        (hTr _ (some ct) ((e2eAnsPred_tr_iff S ℓ w (hwPos hwWin) A _ (some ct)).1 hy))
      let ρ_tr := Env.cons ct (.cons y (.cons inst
        (.cons trP (.cons isq (.cons s₀ (.cons qv .nil))))))
      have w1' : exprWork (e2eOpWeight ℓ w) (adapterPureOp .wrapWhisperWire .v0) ρ_tr ≤
          2000000000 :=
        (op_work_wrapWhisperWire ℓ w hℓ .v0 ρ_tr rfl).trans
          (by dsimp only [ρ_tr, Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith)
      have w2' : exprWork (e2eOpWeight ℓ w)
          (adapterPureOp .wrapPreKeyWire
            (.pair (.fst (.fst .v2)) (.pair (.snd (.snd (.snd (.fst .v2)))) .v0))) ρ_tr ≤
          2000000000 :=
        (op_work_wrapPreKeyWire_gen ℓ w 9500000 hℓ _ ρ_tr rfl
          (by dsimp only [ρ_tr, Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]; exact hhdrB)
          (by dsimp only [ρ_tr, Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]; exact hct95)).trans
          (by linarith)
      dsimp only [dynX]
      exact (exprWork_pair_le
        (exprWork_inr_le (exprWork_pair_le
          (exprWork_some_le (exprWork_ite_zero_le
            (exprWork_eq_zero_of_noOps _ _ _ rfl)
            w1'
            (exprWork_ite_zero_le
              (exprWork_eq_zero_of_noOps _ _ _ rfl)
              w1' w2')))
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))))
        (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))).trans (by linarith)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq1
      refine (dynX_caseSum_le (B₀ := 0) (B := B_tot)
        (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
        (fun chP _ => ?_) (fun rest2 hsq2 => ?_)).trans (by linarith)
      · unfold cliAdapterChArmKeygen
        refine (dynX_caseOpt_le (B₀ := 0) (B := 40000000000)
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
          (fun _ => Nat.zero_le _)
          fun inst hInst => ?_).trans (by dsimp only [B_tot]; linarith)
        dsimp only [Expr.eval, Expr.v2, Expr.v3, env_get_zero, env_get_succ] at hInst
        have hhdrB := hInstBytes isq.1 hisqFit inst hInst
        have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ch (isq.1, chP) ≤
            36000000000 := by
          rw [e2eSiteD_ch_eq]
          have hxq := hQ.2 (.inl (.inr (.inr .ch))) trivial (isq.1, chP)
          have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
              (.inl (.inr (.inr .ch))) (isq.1, chP))).length ≤ 16 * 10 ^ 6 + 915 := by
            have he : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
                (.inl (.inr (.inr .ch))) (isq.1, chP)) =
                true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ch (isq.1, chP)) := rfl
            rw [he, List.length_cons]
            have := encode_bh_ch_len_le (S := S) (ℓ := ℓ) (isq.1, chP) hi190
            linarith
          linarith
        refine (dynX_bind_query_le (B₁ := 36000000000) (B₂ := 3000000000)
          (by dsimp only [exprWork, Expr.eval, Expr.v1, Expr.v3, env_get_zero, env_get_succ]; linarith)
          fun y hy => (dynX_caseOpt_le (B₀ := 0) (B := 3000000000)
            (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
            (fun _ => Nat.zero_le _)
            fun ct hct => ?_).trans (by linarith)).trans (by linarith)
        dsimp only [Expr.eval, Expr.v0, env_get_zero] at hct
        rw [hct] at hy
        have hct95 := ct_len_le_9500000 hℓ
          (hCh _ (some ct) ((e2eAnsPred_ch_iff S ℓ w (hwPos hwWin) A _ (some ct)).1 hy))
        let ρ_ch := Env.cons ct (.cons y (.cons inst
          (.cons chP (.cons rest1 (.cons isq (.cons s₀ (.cons qv .nil)))))))
        have w1' : exprWork (e2eOpWeight ℓ w) (adapterPureOp .wrapWhisperWire .v0) ρ_ch ≤
            2000000000 :=
          (op_work_wrapWhisperWire ℓ w hℓ .v0 ρ_ch rfl).trans
            (by dsimp only [ρ_ch, Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith)
        have w2' : exprWork (e2eOpWeight ℓ w)
            (adapterPureOp .wrapPreKeyWire
              (.pair (.fst (.fst .v2)) (.pair (.snd (.snd (.snd (.fst .v2)))) .v0))) ρ_ch ≤
            2000000000 :=
          (op_work_wrapPreKeyWire_gen ℓ w 9500000 hℓ _ ρ_ch rfl
            (by dsimp only [ρ_ch, Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]; exact hhdrB)
            (by dsimp only [ρ_ch, Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]; exact hct95)).trans
            (by linarith)
        dsimp only [dynX]
        exact (exprWork_pair_le
          (exprWork_inr_le (exprWork_pair_le
            (exprWork_some_le (exprWork_ite_zero_le
              (exprWork_eq_zero_of_noOps _ _ _ rfl)
              w1'
              (exprWork_ite_zero_le
                (exprWork_eq_zero_of_noOps _ _ _ rfl)
                w1' w2')))
            (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))))
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))).trans (by linarith)
      · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq2
        refine (dynX_caseSum_le (B₀ := 0) (B := B_tot)
          (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
          (fun dlP hsq3 => ?_) (fun rest3 hsq3 => ?_)).trans (by linarith)
        · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq3
          have hdl_eq : CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = .inr (.inr (.inl dlP)) := by
            have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq :=
              congrArg Prod.snd hisq_eq
            rw [← h2, hsq1, hsq2, hsq3]
          have hc_n : 9 * dlP.2.length + 8 ≤ n := hdl_c dlP.1 dlP.2 hdl_eq
          exact (dynX_dlArmKeygen_le S ℓ w n hwWin hℓ hQ s₀ qv isq rest1 rest2 dlP
            hisqFit hi190 hInstBytes hOrigBytes hc_n (lt_of_le_of_lt (by omega) hn192)).trans
            (by dsimp only [B_tot]; linarith)
        · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq3
          refine (dynX_caseSum_le (B₀ := 0) (B := B_tot)
            (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
            (fun ijP hsq4 => ?_) (fun crP _ => ?_)).trans (by linarith)
          · dsimp only [Expr.eval, Expr.v0, env_get_zero] at hsq4
            have hij_eq : CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq =
                .inr (.inr (.inr (.inl ijP))) := by
              have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq :=
                congrArg Prod.snd hisq_eq
              rw [← h2, hsq1, hsq2, hsq3, hsq4]
            have hc_n : 9 * ijP.2.length + 7 ≤ n := hij_c ijP.1 ijP.2 hij_eq
            exact (dynX_ijArmKeygen_le S ℓ w n hwWin hℓ hQ s₀ qv isq rest1 rest2 rest3 ijP
              hisqFit hi190 hInstBytes hc_n (lt_of_le_of_lt (by omega) hn192)).trans
              (by dsimp only [B_tot]; linarith)
          · unfold adapterCrArm
            refine (dynX_caseOpt_le (B₀ := 0) (B := 125000000000)
              (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
              (fun _ => Nat.zero_le _)
              fun inst hInst => ?_).trans (by dsimp only [B_tot]; linarith)
            dsimp only [Expr.eval, Expr.v4, Expr.v5, env_get_zero, env_get_succ] at hInst
            have hhdrB := hInstBytes isq.1 hisqFit inst hInst
            have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .cr
                (isq.1, crP) ≤ 33500000000 := by
              rw [e2eSiteD_cr_eq]
              have hxq := hQ.2 (.inl (.inr (.inr .cr))) trivial (isq.1, crP)
              have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
                  (.inl (.inr (.inr .cr))) (isq.1, crP))).length ≤ 387 := by
                have he : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
                    (.inl (.inr (.inr .cr))) (isq.1, crP)) =
                    true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .cr (isq.1, crP)) := rfl
                rw [he, List.length_cons]
                have := encode_bh_cr_len_le (S := S) (ℓ := ℓ) isq.1 crP hi190
                linarith
              linarith
            refine (dynX_bind_query_le (B₁ := 33500000000) (B₂ := 91000000000)
              (by dsimp only [exprWork, Expr.eval, Expr.v1, Expr.v5, env_get_zero, env_get_succ]; linarith)
              fun y hy => (dynX_caseOpt_le (B₀ := 0) (B := 91000000000)
                (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
                (fun _ => Nat.zero_le _) fun gSt hgSt => ?_).trans (by linarith)).trans
              (by linarith)
            dsimp only [Expr.eval, Expr.v0, env_get_zero] at hgSt
            rw [hgSt] at hy
            have hg_bits := hCr _ (some gSt) ((e2eAnsPred_cr_iff S ℓ w (hwPos hwWin) A _ (some gSt)).1 hy)
            have hg_len : (BitCodec.encode gSt).length ≤ 18 * ℓ + 2 ^ 26 := by
              have hs : (BitCodec.encode (some gSt)).length = (BitCodec.encode gSt).length + 1 := by
                change (true :: BitCodec.encode gSt).length = _; exact List.length_cons
              linarith
            let ρ_cr := Env.cons gSt (.cons y (.cons inst (.cons crP
              (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s₀ (.cons qv .nil)))))))))
            have wE : exprWork (e2eOpWeight ℓ w)
                (adapterPureOp .encodeSessionRecord (.pair (.fst .v2) .v0)) ρ_cr ≤ 91000000000 :=
              op_work_encodeSessionRecord ℓ w hℓ _ ρ_cr rfl
                (by dsimp only [ρ_cr, Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]; exact hhdrB)
                (by dsimp only [ρ_cr, Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]; exact hg_len)
            dsimp only [dynX]
            exact (exprWork_pair_le
              (exprWork_inr_le (exprWork_pair_le (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
                (exprWork_pair_le (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
                  (exprWork_some_le wE))))
              (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))).trans (by linarith)

private theorem kind0_budget_arith_keygen {w n ℓ qep cA hc xs k16 : ℕ}
    (hw : w ≤ 192) (_hℓ : ℓ < 10 ^ 6)
    (hcA : cA ≤ hc)
    (hxs : xs ≤ 16000 * hc + 220 * n + 125000000000)
    (hk16 : k16 = 16384) :
    (bhQueryTD w n + 5) + (35 * cA + xs) + (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
      k16 * hc + 600 * (sessionIOBound ℓ qep n + 1) := by
  have hcost : 35 * hc + 16000 * hc ≤ k16 * hc := by
    rw [hk16]; exact (Nat.add_mul 35 16000 hc).symm.trans_le (Nat.mul_le_mul_right hc (by decide))
  unfold bhQueryTD cliNatTSS sessionIOBound sessionGameAnsBound sessionAnsSlack
  linarith

end StepBudgetsE2E

/-! ## §4. Public `cliAdapterHop1KeygenPureSat` WireQDom, Response-Bits, `CompXB`, & Step-Budget Wrappers -/

section PureSatPublicWrappers

private abbrev satStateTyLocal (S : Setup) (ℓ : ℕ) : Ty (atomicSig ℓ X25519Pt) :=
  mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (cliAdapterKeygenStateTy S ℓ)

private theorem rho_finish_keygen_local (S : Setup) (ℓ : ℕ)
    (s : (satStateTyLocal S ℓ).denote) (bOut : Bool) :
    (Env.cons s (.cons bOut .nil) : Env [satStateTyLocal S ℓ, .bool]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) (.cons bOut .nil) :
        Env [cliAdapterKeygenStateTy S ℓ, .bool]) := by
  have hs := toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  dsimp only [mapEnv]
  exact congrArg₂ Env.cons hs.symm rfl

private theorem rho_handle_keygen_local (S : Setup) (ℓ w : ℕ)
    (s : (satStateTyLocal S ℓ).denote) (gq : (BhCliGA S ℓ).Domain) :
    (Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil) :
      Env [satStateTyLocal S ℓ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
        (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil) :
        Env [cliAdapterKeygenStateTy S ℓ,
          (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) := by
  have hs := toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  have hq := qenc_sat_eq_toAtomicVal S ℓ w gq
  dsimp only [mapEnv]
  exact congrArg₂ Env.cons hs.symm (congrArg₂ Env.cons hq rfl)

private theorem hop1Keygen_wireQDom_init_of (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {initC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      [.unit] (.prod .unit σ)}
    (hσ : σ = satStateTyLocal S ℓ)
    (hInit : initC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [.unit] (.prod .unit τ))
      (fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init)
      hσ.symm) :
    WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
      (wireEval initC (.cons () .nil)) := by
  cases hσ
  rw [hInit]
  exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A (hop1DomPred S ℓ w nIO hw0)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 (.cons () .nil)).2 trivial

/-- `WireQDom` on `cliAdapterHop1KeygenPureSat.init`. -/
theorem hop1Keygen_wireQDom_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ)
    (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) :
    WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
      (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).init (.cons () .nil)) :=
  hop1Keygen_wireQDom_init_of S ℓ b qStart w nIO hw0 A rfl
    (pSatKeygen_init_eq_fullLiftC S ℓ b qStart w hw0)

private theorem hop1Keygen_wireQDom_finish_of (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {finC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [σ, .bool] .bool}
    (hσ : σ = satStateTyLocal S ℓ)
    (hFin : finC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [τ, .bool] .bool)
      (fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish)
      hσ.symm) :
    ∀ s bOut, WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
      (wireEval finC (.cons s (.cons bOut .nil))) := by
  cases hσ
  rw [hFin]
  intro s bOut
  rw [rho_finish_keygen_local S ℓ s bOut]
  exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A (hop1DomPred S ℓ w nIO hw0)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.2 _).2 trivial

/-- `WireQDom` on `cliAdapterHop1KeygenPureSat.finish`. -/
theorem hop1Keygen_wireQDom_finish (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ)
    (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) :
    ∀ s bOut, WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
      (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish
        (.cons s (.cons bOut .nil))) :=
  hop1Keygen_wireQDom_finish_of S ℓ b qStart w nIO hw0 A rfl
    (pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w hw0)

private theorem hop1Keygen_wireQDom_handle_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = satStateTyLocal S ℓ)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval handleC (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
  let hw0 := hwPos hwWin
  cases hσ
  rw [hHandle]
  intro _ s gq _ hlen
  rw [rho_handle_keygen_local S ℓ w s gq]
  exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) hw0)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).2
    (wireQDom_e2e_handle_keygen S ℓ qep b qStart qDR w n hwWin hℓ hWC A
      (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) hlen)

private theorem hop1Keygen_wireQDom_handle_kindMatch_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = satStateTyLocal S ℓ)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
        (wireEval handleC (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
  let hw0 := hwPos hwWin
  cases hσ
  rw [hHandle]
  intro _ s gq _ hlen
  rw [rho_handle_keygen_local S ℓ w s gq]
  exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A
    (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) hw0 (bhQueryKind gq))
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).2
    (wireQDom_e2e_handle_kindMatch_keygen S ℓ qep b qStart qDR w n hwWin hℓ hWC A
      (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) hlen)

private theorem hop1Keygen_resp_bits_le_tight_of (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = satStateTyLocal S ℓ)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
          (wireEval handleC (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          cliHop1KeygenTightRespBound S ℓ gq := by
  let hw0 := hwPos hwWin
  cases hσ
  rw [hHandle]
  intro _ s gq _ _ v hv
  rw [rho_handle_keygen_local S ℓ w s gq] at hv
  obtain ⟨y, hy, hv_eq⟩ := (gsupp_fullLiftC_samp_iff S ℓ w hw0 A
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _ v).1 hv
  have hv1 : v.1 = toAtomicVal ℓ X25519Pt (e2eAdapterCodec S ℓ bhCtlUnStart).R y.1 :=
    congrArg Prod.fst hv_eq
  rw [hv1, rdec_sat_toAtomicVal S ℓ w gq y.1]
  exact resp_bits_e2e_handle_keygen S ℓ b qStart w hwWin hA
    (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) gq hy

private theorem hop1Keygen_resp_bits_le_of (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = satStateTyLocal S ℓ)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
          (wireEval handleC (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          18 * ℓ + 2 ^ 26 + 2 ^ 23 :=
  fun m s gq hR hlen v hv =>
    (hop1Keygen_resp_bits_le_tight_of S ℓ b qStart w n hwWin hA hσ hHandle m s gq hR hlen v hv).trans
      (cliHop1KeygenTightRespBound_le_uniform S ℓ gq)

private theorem hop1Keygen_resp_bits_le_ansBound_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = satStateTyLocal S ℓ)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
          (wireEval handleC (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          cliGameAnsBudget S ℓ qep gq :=
  fun m s gq hR hlen v hv =>
    (hop1Keygen_resp_bits_le_tight_of S ℓ b qStart w n hwWin hA hσ hHandle m s gq hR hlen v hv).trans
      (cliHop1KeygenTightRespBound_le_cliGameAnsBudget S ℓ qep gq)

/-- `WireQDom` on `cliAdapterHop1KeygenPureSat.handle` (polymorphic in any `ReachP`). -/
theorem hop1Keygen_wireQDom_handle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (ReachP : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) :=
  hop1Keygen_wireQDom_handle_of S ℓ qep b qStart qDR w n hwWin hℓ hWC A (ReachP := ReachP) rfl
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

/-- Kind-matched `WireQDom` on `cliAdapterHop1KeygenPureSat.handle` (polymorphic in any `ReachP`). -/
theorem hop1Keygen_wireQDom_handle_kindMatch (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (ReachP : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) :=
  hop1Keygen_wireQDom_handle_kindMatch_of S ℓ qep b qStart qDR w n hwWin hℓ hWC A
    (ReachP := ReachP) rfl (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

/-- Response bit-length bound `≤ 18 * ℓ + 2 ^ 26 + 2 ^ 23` on `cliAdapterHop1KeygenPureSat.handle`. -/
theorem hop1Keygen_resp_bits_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (ReachP : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          18 * ℓ + 2 ^ 26 + 2 ^ 23 :=
  hop1Keygen_resp_bits_le_of S ℓ b qStart w n hwWin hA (ReachP := ReachP) rfl
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

/-- Per-query response bit-length bound `≤ cliGameAnsBudget S ℓ qep gq` on
`cliAdapterHop1KeygenPureSat.handle`. -/
theorem hop1Keygen_resp_bits_le_ansBound (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (ReachP : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          cliGameAnsBudget S ℓ qep gq :=
  hop1Keygen_resp_bits_le_ansBound_of S ℓ qep b qStart w n hwWin hA (ReachP := ReachP) rfl
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

/-- `CompXB` for `cliAdapterHop1KeygenPureSat.init`. -/
theorem hop1Keygen_compXB_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    CompXB A E EC P_sat.init (exactX A E EC P_sat.init) :=
  compXB_exactX_on A (hop1EMF ℓ w)
    (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA)
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).init

/-- `CompXB` for `cliAdapterHop1KeygenPureSat.finish`. -/
theorem hop1Keygen_compXB_finish (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    CompXB A E EC P_sat.finish (exactX A E EC P_sat.finish) :=
  compXB_exactX_on A (hop1EMF ℓ w)
    (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA)
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).finish

/-- `CompXB` for `cliAdapterHop1KeygenPureSat.handle`. -/
theorem hop1Keygen_compXB_handle (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    CompXB A E EC P_sat.handle (exactX A E EC P_sat.handle) :=
  compXB_exactX_on A (hop1EMF ℓ w)
    (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA)
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).handle

private theorem hop1Keygen_exactX_init_le_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {initC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [.unit] (.prod .unit σ)}
    (hσ : σ = satStateTyLocal S ℓ)
    (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hwWin)) initC)
    (hInit : initC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [.unit] (.prod .unit τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init) hσ.symm) :
    exactX A (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt)
        (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
      initC (.cons () .nil) ≤ 50000 := by
  have h1 := hop1Keygen_exactX_le_dynX hwWin hA qc initC hU (.cons () .nil)
  dsimp only at h1
  refine h1.trans ?_
  cases hσ
  let ρ_init_e2e : Env [Ty.unit (S := e2eSig ℓ)] := Env.cons (t := .unit) () .nil
  have hmap : (.cons () .nil : Env [Ty.unit (S := atomicSig ℓ X25519Pt)]) =
      mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ_init_e2e := rfl
  rw [hInit, hmap]
  refine (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 ρ_init_e2e).trans_le ?_
  have h0 : dynX (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init ρ_init_e2e = 0 := by
    dsimp only [cliAdapterHop1KeygenProg, dynX]
    exact exprWork_eq_zero_of_noOps _ _ _ rfl
  rw [h0]
  exact Nat.zero_le _

/-- `exactX ≤ 50000` on `cliAdapterHop1KeygenPureSat.init`. -/
theorem hop1Keygen_exactX_init_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    exactX A E EC P_sat.init (.cons () .nil) ≤ 50000 :=
  hop1Keygen_exactX_init_le_of S ℓ b qStart w hwWin hA qc rfl
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).init
    (pSatKeygen_init_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

private theorem hop1Keygen_exactX_finish_le_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {finC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, .bool] .bool}
    (hσ : σ = satStateTyLocal S ℓ)
    (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hwWin)) finC)
    (hFin : finC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) [τ, .bool] .bool)
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish) hσ.symm) :
    ∀ s bOut,
      exactX A (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt)
          (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
        finC (.cons s (.cons bOut .nil)) ≤ 5000 := by
  intro s bOut
  have h1 := hop1Keygen_exactX_le_dynX hwWin hA qc finC hU (.cons s (.cons bOut .nil))
  dsimp only at h1
  refine h1.trans ?_
  cases hσ
  rw [hFin, rho_finish_keygen_local S ℓ s bOut]
  refine (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
    (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) (.cons bOut .nil))).trans_le ?_
  have h0 : dynX (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) (.cons bOut .nil)) = 0 := by
    dsimp only [cliAdapterHop1KeygenProg, dynX]
    exact exprWork_eq_zero_of_noOps _ _ _ rfl
  rw [h0]
  exact Nat.zero_le _

/-- `exactX ≤ 5000` on `cliAdapterHop1KeygenPureSat.finish`. -/
theorem hop1Keygen_exactX_finish_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    ∀ s bOut, exactX A E EC P_sat.finish (.cons s (.cons bOut .nil)) ≤ 5000 :=
  hop1Keygen_exactX_finish_le_of S ℓ b qStart w hwWin hA qc rfl
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).finish
    (pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

private theorem hop1Keygen_dynX_roQuery_le_of (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    (hσ : σ = satStateTyLocal S ℓ)
    (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hwWin)) handleC)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm)
    (s : σ.denote) (sec : SignalPqxdh.Bytes)
    (hlen : (BitCodec.encode (Sum.inl (Sum.inl (KeyIndQuery.roQuery sec)) :
      (BhCliGA S ℓ).Domain)).length ≤ n) :
    exactX A (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt)
        (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
      handleC
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc
        (.inl (.inl (.roQuery sec)))) .nil)) ≤
      97 * (n + 1) + 60000006 := by
  let gq : (BhCliGA S ℓ).Domain := .inl (.inl (.roQuery sec))
  have h1 := hop1Keygen_exactX_le_dynX hwWin hA qc handleC hU
    (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))
  dsimp only at h1
  refine h1.trans ?_
  cases hσ
  rw [hHandle, rho_handle_keygen_local S ℓ w s gq]
  refine (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).trans_le ?_
  let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  let kq := CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) (KeyIndQuery.roQuery (S := S) sec)
  let qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote :=
    .inl (.inl kq)
  change dynX (e2eAnsPred S ℓ w (hwPos hwWin) A)
    (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
    (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
    (.cons s₀ (.cons qv .nil)) ≤ _
  unfold cliAdapterHop1KeygenHandle
  refine (dynX_caseSum_le (B₀ := 0) (B := 97 * (n + 1) + 60000006)
    (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
    (fun kc hqv => ?_)
    (fun _ hisq => by dsimp only [qv, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hisq; cases hisq)).trans
    (by linarith)
  dsimp only [qv, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hqv
  cases Sum.inl.inj hqv.symm
  unfold cliAdapterKiOrCtlArmHop1Keygen
  refine (dynX_caseSum_le (B₀ := 0) (B := 97 * (n + 1) + 60000006)
    (le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))
    (fun kq' hkc => ?_)
    (fun _ hkc => by dsimp only [Expr.eval, Expr.v0, env_get_zero] at hkc; cases hkc)).trans
    (by linarith)
  dsimp only [Expr.eval, Expr.v0, env_get_zero] at hkc
  cases Sum.inl.inj hkc.symm
  refine (dynX_ite_le (B₀ := 0) (B := 97 * (n + 1) + 60000006)
    (le_of_eq (exprWork_isRoQueryExpr_zero .v0 _ rfl))
    (fun _ => ?_) (fun hfalse => ?_)).trans (by linarith)
  · refine (dynX_bind_query_le (B₁ := 97 * (n + 1) + 60000006) (B₂ := 0) ?_
      (fun _ _ => by dsimp only [dynX]; exact le_of_eq (exprWork_eq_zero_of_noOps _ _ _ rfl))).trans
      (by linarith)
    dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero]
    rw [Nat.zero_add, e2eSiteD_ki_eq S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6) kq]
    have hxq := hQ.1 kq
    have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
        (.inl (.inr (.inr .ki))) kq)).length ≤ n + 1 := by
      have he : BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ
          (.inl (.inr (.inr .ki))) kq) =
          true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki kq) := rfl
      rw [he, List.length_cons]
      have hbh := encode_bh_ki_len_le (KeyIndQuery.roQuery (S := S) sec) (gq := gq) rfl hlen
      linarith
    linarith
  · dsimp only [kq, isRoQueryExpr, CryptoVerification.E2E.Costed.keyIndQenc,
      Expr.eval, Expr.v0, env_get_zero] at hfalse
    cases hfalse

private theorem hop1Keygen_step_budget_kind1_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    (hσ : σ = satStateTyLocal S ℓ)
    (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hwWin)) handleC)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm)
    (hcRo : ∀ (s : σ.denote) (sec : SignalPqxdh.Bytes),
      costAtS handleC
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc
          (.inl (.inl (.roQuery sec)))) .nil)) ≤ 200) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let XS := exactX A E EC handleC
    ∀ (s : σ.denote) (gq : (BhCliGA S ℓ).Domain),
      bhQueryKind gq = 1 →
      (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS handleC ρ + XS ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
        hop1KFuel1 (sessionIOBound ℓ qep n) := by
  dsimp only
  intro s gq hKind hlen
  obtain ⟨sec, rfl⟩ := bhQueryKind_eq_one_iff gq hKind
  exact kind1_budget_arith hwWin.2 (hcRo s sec)
    (hop1Keygen_dynX_roQuery_le_of S ℓ b qStart w n hwWin hA hQ hσ hU hHandle s sec hlen) rfl rfl

/-- Kind-1 (`roQuery`) per-step budget on `cliAdapterHop1KeygenPureSat.handle`. -/
theorem hop1Keygen_step_budget_kind1 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    let XS := exactX A E EC P_sat.handle
    ∀ (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain),
      bhQueryKind gq = 1 →
      (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + XS ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
        hop1KFuel1 (sessionIOBound ℓ qep n) :=
  hop1Keygen_step_budget_kind1_of S ℓ qep b qStart w n hwWin hA hQ rfl
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).handle
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))
    (cliAdapterHop1KeygenPureSat_costAtS_roQuery_le S ℓ b qStart w (hwPos hwWin))

private theorem hop1Keygen_exactX_handle_le_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = satStateTyLocal S ℓ)
    (hR : ∀ m s, ReachP m s →
      let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) (castDen hσ s)
      ((∀ e ∈ s₀.2.2.1, e.2.1.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.2.1, e.2.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.2.2.1,
         BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)) ∧
      InstTblBytesBounded w s₀.1 ∧
      (∀ i, Fits w i → ∀ om, s₀.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2))
    (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hwWin)) handleC)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm)
    (m : ℕ) (s : σ.denote) (hReach : ReachP m s)
    (gq : (BhCliGA S ℓ).Domain) (hlen : (BitCodec.encode gq).length ≤ n) :
    exactX A (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt)
        (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
      handleC
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) ≤
      16000 * (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost +
        220 * n + 125000000000 := by
  have h1 := hop1Keygen_exactX_le_dynX hwWin hA qc handleC hU
    (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))
  dsimp only at h1
  refine h1.trans ?_
  cases hσ
  obtain ⟨hDrvBytes, hInstBytes, hOrigBytes⟩ := hR m s hReach
  rw [hHandle, rho_handle_keygen_local S ℓ w s gq]
  exact (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).trans_le
    (dynX_e2e_handle_keygen_le S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQ
      (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
      hDrvBytes hInstBytes hOrigBytes hlen)

private theorem hop1Keygen_step_budget_kind0_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = satStateTyLocal S ℓ)
    (hR : ∀ m s, ReachP m s →
      let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) (castDen hσ s)
      ((∀ e ∈ s₀.2.2.1, e.2.1.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.2.1, e.2.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.2.2.1,
         BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)) ∧
      InstTblBytesBounded w s₀.1 ∧
      (∀ i, Fits w i → ∀ om, s₀.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2))
    (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hwWin)) handleC)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm)
    (hcEq : handleC.cost = (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let XS := exactX A E EC handleC
    ∀ (m : ℕ) (s : σ.denote) (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      bhQueryKind gq = 0 →
      (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS handleC ρ + XS ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
        hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) := by
  dsimp only
  intro m s gq hReach _ hlen
  have hcA : costAtS handleC
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) ≤
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost :=
    (costAtS_le_cost _ _).trans_eq hcEq
  have hxs := hop1Keygen_exactX_handle_le_of S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQ
    hσ hR hU hHandle m s hReach gq hlen
  exact kind0_budget_arith_keygen hwWin.2 hℓ hcA hxs rfl

/-- Kind-0 per-step budget on `cliAdapterHop1KeygenPureSat.handle` for any reachable state predicate
implying the driver/instance/orig-header byte bounds. -/
theorem hop1Keygen_step_budget_kind0 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    (ReachP : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop)
    (hR : ∀ m s, ReachP m s →
      let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
      ((∀ e ∈ s₀.2.2.1, e.2.1.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.2.1, e.2.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.2.2.1,
         BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)) ∧
      InstTblBytesBounded w s₀.1 ∧
      (∀ i, Fits w i → ∀ om, s₀.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2)) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    let XS := exactX A E EC P_sat.handle
    ∀ (m : ℕ) (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      bhQueryKind gq = 0 →
      (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + XS ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
        hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) :=
  hop1Keygen_step_budget_kind0_of S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQ
    (ReachP := ReachP) rfl hR
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).handle
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))
    (cliAdapterHop1KeygenPureSat_exact_metrics S ℓ b qStart w (hwPos hwWin)).2.1

end PureSatPublicWrappers

end Computational.Proofs.LibsignalCli.Keygen.Hop1PureWireStep
