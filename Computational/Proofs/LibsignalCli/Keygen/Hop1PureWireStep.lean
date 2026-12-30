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
import Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.GenOKCAt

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
open _root_.ByteSpecs (toBEBytes)
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits OracleRangeCodec
  RAMWordWindow)
open _root_.SignalPqxdh (HandshakeHdr KeyIndQuery KeyIndResponse PreKeyBundleInput QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.LibsignalSession (GhostState PublicKey)
open CryptoVerification.E2E (BHDRCtlQuery BinState Bytes CliGameAdversary bhCtlUnStart bhQueryKind
  cliGameAdversaryReassoc cliGameSmSpec ofU8 toU8)
open CryptoVerification.E2E.Abstract (BhCliGA cliGameAnsBudget sessionAnsSlack
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG)
open CryptoVerification.E2E.Costed (B BV256 E2EPureOp E2ESort FinT PB PU32 U32
  boolToParty bundleOfV bundleT bundleV drKeyOfV e2eAdapterCodec e2eAdapterIface e2eAdapterOps
  e2eCtlSpec e2eDrSpec e2ePureOps e2eSig hdrOfV hdrT hdrV keyIndQT keyIndQdec keyIndQenc keyIndRT
  partyToBool recvResultDec recvResultT sidT sidV)
open CryptoVerification.LibsignalSpqrV1 (msgPreamble)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty Var atomicPureOps atomicSig
  binStIo bits e2eEncodeSessionRecord ghostStIo keyIndRdec)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (castDen pureOp_cost_eq pureOp_dom_eq toAtomicVal ιPureOp)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (byte1ToNatE capOkBytesExpr cliQuery
  e2eBhAdapterCodec e2eBhAdapterIface initRegIdExpr isEmptyBytesExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterInstMetaT adapterNoneSmRespExpr
  adapterPureOp cost_adapterPureOp keyIndQdec_keyIndQenc sidOfV_sidV)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff wireQDom_mono
  wireQDom_of_wireCoins)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX sitesOK_true)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries (AllQueriesP allQueriesP_bind
  allQueriesP_comp_bind allQueriesP_comp_caseOpt allQueriesP_comp_caseSum
  allQueriesP_comp_caseSum_inl allQueriesP_comp_caseSum_inr allQueriesP_comp_ite
  allQueriesP_comp_query allQueriesP_comp_ret allQueriesP_mono allQueriesP_pure
  allQueriesP_query_inl allQueriesP_simulateQ_stateT)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij (bhAdapterToQ)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (BundleBytesBounded HdrBytesBounded
  Hop1AnsPredSpec Hop1QueryXQSpec Hop1WidthCore InstTblBytesBounded cliNatTSS e2eOpWeight
  hop1ActiveAns_finite hop1DomPred hop1EMF_opTableOKSize hop1KindMatchDomPred ofAtomicVal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterCompileIfaceR adapterSampCodeR
  adapterWireBijR e2eBhAdapterCodecSat hop1ActiveTag hop1EMF hop1KFuel1)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (AllKiQueriesFit AllSmIdxLt M_id_on
  M_opk_on M_send_on M_spk_on)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (OpFreeExpr
  env_get_succ env_get_zero exprCalls_true_all exprWork_eq_zero_of_opFree)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (natToBits_length_le_iff rrFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compXB_exactX_on
  exactX_le_dynX_size_on)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (bv256LowU32Expr byteAt32ToNatExpr
  clampScalar25519Expr cliAdapterChArmKeygen cliAdapterDlArmKeygen cliAdapterHop1KeygenAtomic_eval_eq
  cliAdapterHop1KeygenHandle cliAdapterHop1KeygenProg cliAdapterIjArmKeygen cliAdapterKeygenStateTy
  cliAdapterKiOrCtlArmHop1Keygen cliAdapterSmDispatchKeygen cliAdapterTrArmKeygen
  cliDslBA_hop1Keygen drvMirrorKeygenTy guardPromoteKeygenExpr isUninitGenOpkExpr natToByte1Expr
  shiftBundleDownExpr shiftBundleDownPure shiftBundleUpExpr shiftHdrDownExpr shiftHdrDownPure
  shiftHdrUpExpr shiftPu32DownExpr shiftPu32UpExpr sidInitPrinExpr stepBaseMirrorKeygenNonInitExpr
  translateKeyIndQDownExpr translateKeyIndQDownPure translateKeyIndRUpExpr)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (
  binStIo_e2eEncodeSessionRecord_three_mul_le bits_lt_256_of_lt_two_pow_192 clampSatGq
  cliAdapterHop1KeygenPureSat cliAdapterHop1KeygenPureSat_costAtS_roQuery_le
  cliAdapterHop1KeygenPureSat_exact_metrics cliAdapterHop1KeygenPureSat_queriesIn_active
  compOps_cliAdapterHop1KeygenProg dynX_fullLiftC_samp_eq e2eAnsPred e2eAnsPred_ch_iff
  e2eAnsPred_cr_iff e2eAnsPred_ctl_iff e2eAnsPred_dl_iff e2eAnsPred_ij_iff e2eAnsPred_ki_iff
  e2eAnsPred_tr_iff e2eQDom e2eQDom_ch_iff e2eQDom_cr_iff e2eQDom_ctl_iff e2eQDom_dl_iff
  e2eQDom_ij_iff e2eQDom_ki_iff e2eQDom_tr_iff e2eSiteD e2eSiteD_ch_eq e2eSiteD_cr_eq
  e2eSiteD_ctl_eq e2eSiteD_dl_eq e2eSiteD_ij_eq e2eSiteD_ki_eq e2eSiteD_tr_eq encode_bytes_length
  encode_e2eEncodeSessionRecord_length_le encode_nat_len_formula ghostStIo_three_mul_le
  gsupp_fullLiftC_samp_iff hdr_io_le_of_bounded hop1KeygenKFuel0
  hop1WidthCore_bounds pSatKeygen_finish_eq_fullLiftC pSatKeygen_handle_eq_fullLiftC pSatKeygen_init_eq_fullLiftC
  parsePreKeyWire_out_props partneredInnerBytes_length_le pureOp_ioW_eq qenc_clampSatGq_props
  rdec_sat_toAtomicVal simpleCompWithSamp_cliAdapterHop1KeygenProg
  splitWhisperWire_length_le wireQDom_fullLiftC_samp_iff wrapPreKeyWire_length_le
  wrapWhisperWire_length_le)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach (DrvKeygenBytesBounded
  OrigInstTblBytesBounded gsupp_wireEval_bind_query gsupp_wireEval_bind_ret
  gsupp_wireEval_bind_sample gsupp_wireEval_caseOpt gsupp_wireEval_caseSum
  gsupp_wireEval_caseSum_inl gsupp_wireEval_caseSum_inr gsupp_wireEval_ite gsupp_wireEval_ret
  hop1KeygenSatStateTy keyIndRdec_bytes_le_15000_keygen parsePreKeyWire_expr_len_le
  partneredInnerBytes_expr_len_le rho_finish_keygen_state_eq_mapEnv rho_handle_keygen_state_eq_mapEnv
  splitWhisperWire_expr_len_le)

section WireStepLocalHelpers
variable {S : Setup} {ℓ n : ℕ}

private theorem encode_nat_len_le_of_lt_pow {k i : ℕ} (hi : i < 2 ^ k) :
    (BitCodec.encode i).length ≤ 2 * k + 2 := by
  have h1 := (natToBits_length_le_iff k i).2 hi
  have h2 := encode_nat_len_formula i
  omega

private theorem encode_uint32_len (x : UInt32) : (BitCodec.encode x).length = 32 :=
  encode_bitVec_length x.toBitVec

private theorem encode_party_len (p : Party) : (BitCodec.encode p).length = 1 := by
  cases p
  all_goals rfl

private theorem encode_opt_bv512_len_le (r : Option (BitVec 512)) :
    (BitCodec.encode r).length ≤ 513 := by
  cases r with
  | none => decide
  | some bv =>
    change (true :: BitCodec.encode bv).length ≤ 513
    rw [List.length_cons, encode_bitVec_length]

private theorem reductionDsl_keyIndQdec_eq_costed (x : (keyIndQT S (ℓ := ℓ)).denote) :
    _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := X25519Pt) x = keyIndQdec (ℓ := ℓ) x := by
  rcases x with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, b⟩ | ⟨u, i, b⟩ |
    ⟨k, j, o, h⟩ | ⟨k, j, l, h⟩ | sid | s | ⟨⟩ | sid | sk | ⟨u, j⟩
  all_goals first
    | rfl
    | (rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
       all_goals rfl)

private theorem reductionDsl_keyIndQdec_keyIndQenc (q : KeyIndQuery S) :
    _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := X25519Pt) (keyIndQenc (ℓ := ℓ) q) = q :=
  (reductionDsl_keyIndQdec_eq_costed _).trans (keyIndQdec_keyIndQenc q)

private theorem costed_keyIndRdec_eq (kr : (keyIndRT (ℓ := ℓ)).denote) :
    CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) kr = keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) kr := by
  rcases kr with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _
  all_goals rfl

private theorem encode_bh_ki_len_le (q_ki : KeyIndQuery S)
    (hlen : (BitCodec.encode (Sum.inl (Sum.inl q_ki) : (BhCliGA S ℓ).Domain)).length ≤ n) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki (keyIndQenc (ℓ := ℓ) q_ki))).length ≤ n := by
  dsimp only [bhAdapterToQ]
  rwa [reductionDsl_keyIndQdec_keyIndQenc]

private theorem encode_bh_ctl_len_le (cq : BHDRCtlQuery S)
    (hlen : (BitCodec.encode (Sum.inl (Sum.inr cq) : (BhCliGA S ℓ).Domain)).length ≤ n) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ctl (sidV (ℓ := ℓ) (bhCtlUnStart cq)))).length ≤ n := by
  cases cq with
  | startDR s =>
    have hSid : _root_.ReductionDsl.sidOfV (ℓ := ℓ) (Pt := X25519Pt) (sidV (ℓ := ℓ) s) = s := by
      cases s
      all_goals rfl
    dsimp only [bhCtlUnStart, bhAdapterToQ]
    rwa [hSid]

private theorem encode_bh_sm_len_le {i : ℕ} {p : Bool} {pfx rest : List Bool} {B : ℕ}
    (hi : i < 2 ^ 190) (hrest : pfx.length + rest.length ≤ B) :
    (true :: (BitCodec.encode i ++ (pfx ++ (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++ rest)))).length ≤
      B + 384 := by
  have := encode_nat_len_le_of_lt_pow hi
  have := encode_party_len (_root_.ReductionDsl.boolToParty p)
  simp only [List.length_cons, List.length_append]
  omega

private theorem encode_bh_tr_len_le
    (x : ((adapterCompileIfaceR S ℓ 64 (by decide)).dom (.inl (.inr (.inr .tr)))).denote) (hi : x.1 < 2 ^ 190) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .tr x)).length ≤ 8 * ℓ + 910 := by
  rcases x with ⟨i, p, m, r⟩
  have := encode_plain_length ℓ m
  have := encode_opt_bv512_len_le r
  exact encode_bh_sm_len_le (B := 8 * ℓ + 526) (pfx := [false, false, false, false])
    (rest := BitCodec.encode m ++ BitCodec.encode r) hi (by
      simp only [List.length_cons, List.length_nil, List.length_append]
      omega)

private theorem encode_bh_ch_len_le
    (x : ((adapterCompileIfaceR S ℓ 64 (by decide)).dom (.inl (.inr (.inr .ch)))).denote) (hi : x.1 < 2 ^ 190) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ch x)).length ≤ 16 * ℓ + 910 := by
  rcases x with ⟨i, p, m0, m1, r⟩
  have := encode_plain_length ℓ m0
  have := encode_plain_length ℓ m1
  have := encode_opt_bv512_len_le r
  exact encode_bh_sm_len_le (B := 16 * ℓ + 526) (pfx := [false, false, false, true])
    (rest := BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r)) hi (by
      simp only [List.length_cons, List.length_nil, List.length_append]
      omega)

private theorem encode_bh_dlIj_len_le (isDl : Bool) (i : ℕ) (p : Bool) (c' : Bytes)
    (hi : i < 2 ^ 190) (hc' : 9 * c'.length ≤ n + 2) :
    (BitCodec.encode (if isDl then bhAdapterToQ S ℓ X25519Pt .dl (i, (p, c'))
      else bhAdapterToQ S ℓ X25519Pt .ij (i, (p, c')))).length ≤ n + 391 := by
  cases isDl
  all_goals
    first
      | refine encode_bh_sm_len_le (B := n + 7) (pfx := [false, true]) (rest := BitCodec.encode c') hi ?_
      | refine encode_bh_sm_len_le (B := n + 7) (pfx := [false, false, true]) (rest := BitCodec.encode c') hi ?_
    rw [encode_bytes_length]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem encode_bh_cr_len_le (i : ℕ) (p : Bool) (hi : i < 2 ^ 190) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .cr (i, p))).length ≤ 386 := by
  have := encode_nat_len_le_of_lt_pow hi
  have := encode_party_len (_root_.ReductionDsl.boolToParty p)
  change (true :: (BitCodec.encode i ++ (true :: BitCodec.encode (_root_.ReductionDsl.boolToParty p)))).length ≤ _
  simp only [List.length_cons, List.length_append]
  omega

private theorem encode_bundle_u32_map_len (f : UInt32 → UInt32) (b : PreKeyBundleInput) :
    (BitCodec.encode ({ b with
      spkId := f b.spkId
      opkB? := b.opkB?.map (fun (id, pk) => (f id, pk))
      pqspkId := f b.pqspkId } : PreKeyBundleInput)).length = (BitCodec.encode b).length := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  have hOpk : (BitCodec.encode (opkB?.map fun (id, pk) => (f id, pk))).length = (BitCodec.encode opkB?).length := by
    cases opkB? with
    | none => rfl
    | some p =>
      change (true :: (BitCodec.encode (f p.1) ++ BitCodec.encode p.2)).length =
        (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length
      simp only [List.length_cons, List.length_append, encode_uint32_len]
  change (BitCodec.encode ikB ++ BitCodec.encode (f spkId) ++ BitCodec.encode spkB ++ BitCodec.encode spkSig ++
    BitCodec.encode (opkB?.map fun (id, pk) => (f id, pk)) ++ BitCodec.encode (f pqspkId) ++
    BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length =
    (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++ BitCodec.encode spkSig ++
      BitCodec.encode opkB? ++ BitCodec.encode pqspkId ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length
  simp only [List.length_append, encode_uint32_len, hOpk]

private theorem encode_hdr_u32_map_len (f : UInt32 → UInt32) (h : HandshakeHdr) :
    (BitCodec.encode ({ h with
      spkId := f h.spkId
      opkId? := h.opkId?.map f
      pqspkId := f h.pqspkId } : HandshakeHdr)).length = (BitCodec.encode h).length := by
  rcases h with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  have hOpk : (BitCodec.encode (opkId?.map f)).length = (BitCodec.encode opkId?).length := by
    cases opkId? with
    | none => rfl
    | some id =>
      change (true :: BitCodec.encode (f id)).length = (true :: BitCodec.encode id).length
      simp only [List.length_cons, encode_uint32_len]
  change (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode (f spkId) ++
    BitCodec.encode (opkId?.map f) ++ BitCodec.encode (f pqspkId) ++ BitCodec.encode kemCt).length =
    (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode spkId ++
      BitCodec.encode opkId? ++ BitCodec.encode pqspkId ++ BitCodec.encode kemCt).length
  simp only [List.length_append, encode_uint32_len, hOpk]

private theorem encode_sm_dlIj_len {S : Setup} {St : Type} {ℓ : ℕ} (isDl : Bool) (idx : ℕ) (p : Party) (c : Bytes) :
    (BitCodec.encode (Sum.inr (idx,
        (if isDl then Sum.inl (Sum.inl (Sum.inr (p, c))) else Sum.inl (Sum.inr (p, c)) :
          (CryptoGames.SM.spec St (Plain ℓ) (BitVec 512) Bytes).Domain)) :
        (SignalPqxdh.keyIndSpec S + e2eCtlSpec (BHDRCtlQuery S) + e2eDrSpec St ℓ).Domain)).length =
      1 + (BitCodec.encode idx).length + (if isDl then 3 else 2) + 1 + (9 * c.length + 1) := by
  have hp := encode_party_len p
  have hc := encode_bytes_length c
  cases isDl
  all_goals
    first
      | change (true :: (BitCodec.encode idx ++
          (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)))).length = _
      | change (true :: (BitCodec.encode idx ++ (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)))).length = _
    simp only [List.length_cons, List.length_append, Bool.false_eq_true, ↓reduceIte, hp, hc]
    omega

end WireStepLocalHelpers

/-! ## §1. Query-Fit & `.ki` Query-Fit on `cliDslBA_hop1Keygen` -/

section QueryFitKeygen

private theorem encode_translateKeyIndQDownPure_len {S : Setup} (kq : KeyIndQuery S) :
    (BitCodec.encode (translateKeyIndQDownPure kq)).length = (BitCodec.encode kq).length := by
  cases kq with
  | initiateOPK u i b | initiateNoOPK u i b =>
    change (_ ++ BitCodec.encode (shiftBundleDownPure b)).length = (_ ++ BitCodec.encode b).length
    simp only [List.length_append]
    unfold shiftBundleDownPure
    rw [encode_bundle_u32_map_len (· - 1) b]
  | acceptOPK k j o h | acceptNoOPK k j l h =>
    change (_ ++ BitCodec.encode (shiftHdrDownPure h)).length = (_ ++ BitCodec.encode h).length
    simp only [List.length_append]
    unfold shiftHdrDownPure
    rw [encode_hdr_u32_map_len (· - 1) h]
  | _ => rfl

private theorem eval_translateKeyIndQDownExpr_local {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S)) (ρ : Env Γ)
    (kq : KeyIndQuery S) (he : e.eval ρ = keyIndQenc (ℓ := ℓ) kq) :
    keyIndQdec (ℓ := ℓ) ((translateKeyIndQDownExpr e).eval ρ) = translateKeyIndQDownPure kq := by
  have hBnd : ∀ {Γ' : List (Ty (e2eSig ℓ))} (e' : Expr (e2eAdapterOps ℓ decT encT) Γ' bundleT)
      (ρ' : Env Γ') (b : PreKeyBundleInput), e'.eval ρ' = bundleV (ℓ := ℓ) b →
      (shiftBundleDownExpr e').eval ρ' = bundleV (ℓ := ℓ) (shiftBundleDownPure b) := fun e' ρ' b hb => by
    unfold shiftBundleDownExpr shiftBundleDownPure
    rw [Expr.eval, hb]
    rcases b with ⟨_, _, _, _, opkB?, _, _, _⟩
    cases opkB?
    all_goals rfl
  have hHdr : ∀ {Γ' : List (Ty (e2eSig ℓ))} (e' : Expr (e2eAdapterOps ℓ decT encT) Γ' hdrT)
      (ρ' : Env Γ') (h : HandshakeHdr), e'.eval ρ' = hdrV (ℓ := ℓ) h →
      (shiftHdrDownExpr e').eval ρ' = hdrV (ℓ := ℓ) (shiftHdrDownPure h) := fun e' ρ' h hh => by
    unfold shiftHdrDownExpr shiftHdrDownPure
    rw [Expr.eval, hh]
    rcases h with ⟨_, _, _, opkId?, _, _⟩
    cases opkId?
    all_goals rfl
  have hVal : (translateKeyIndQDownExpr e).eval ρ = keyIndQenc (ℓ := ℓ) (translateKeyIndQDownPure kq) := by
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    cases kq with
    | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
      dsimp only [translateKeyIndQDownPure, keyIndQenc, Expr.eval, Expr.v0, env_get_zero]
      rw [hBnd _ _ _ rfl]
    | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ =>
      dsimp only [translateKeyIndQDownPure, keyIndQenc, Expr.eval, Expr.v0, env_get_zero]
      rw [hHdr _ _ _ rfl]
    | _ => rfl
  exact (congrArg _ hVal).trans (keyIndQdec_keyIndQenc (translateKeyIndQDownPure kq))

private theorem encode_bh_ki_down_len {S : Setup} {ℓ : ℕ} (kq : KeyIndQuery S) :
    (BitCodec.encode (Sum.inl (Sum.inl (translateKeyIndQDownPure kq)) : (BhG S ℓ).Domain)).length =
      (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhCliG S ℓ).Domain)).length := by
  change (false :: false :: BitCodec.encode (translateKeyIndQDownPure kq)).length =
    (false :: false :: BitCodec.encode kq).length
  simp only [List.length_cons, encode_translateKeyIndQDownPure_len]

private def Hop1KeygenTgtOK (S : Setup) (ℓ n qStart : ℕ) (q : (BhG S ℓ).Domain) : Prop :=
  (BitCodec.encode q).length ≤ n + 18 * ℓ + 25000 ∧
  (match q with
   | .inl (.inl kq) => (BitCodec.encode kq).length ≤ n
   | _ => True) ∧
  (match q with
   | .inr ⟨i, _⟩ => i < qStart
   | _ => True)

private theorem allQueriesP_hop1Keygen_sm {S : Setup} {ℓ n qStart : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (isDl : Bool) (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod .nat (.prod .bool (B 32))))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes) (hIdx : (e.eval ρ).1 = idx)
    (hBase : (BitCodec.encode idx).length + 9 * c.length + 5 ≤ n)
    (hLen : (e.eval ρ).2.2.length ≤ c.length + 20 ∨ (isDl = true ∧ (e.eval ρ).2.2.length ≤ 2 * ℓ + 2688)) :
    match isDl with
    | true => AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
        ((Comp.query (I := e2eBhAdapterIface S ℓ) .dl e).eval ρ)
    | false => AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
        ((Comp.query (I := e2eBhAdapterIface S ℓ) .ij e).eval ρ) := by
  have h := encode_sm_dlIj_len (S := S) (St := GhostState Bytes) (ℓ := ℓ) isDl idx
    (boolToParty (e.eval ρ).2.1) (e.eval ρ).2.2
  rw [← hIdx] at h hIdxLt hBase
  cases isDl with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    refine allQueriesP_comp_query rfl ⟨(by
      rw [h]
      rcases hLen with hL | ⟨hEq, _⟩
      · omega
      · cases hEq), trivial, hIdxLt⟩
  | true =>
    simp only [↓reduceIte] at h
    refine allQueriesP_comp_query rfl ⟨(by
      rw [h]
      rcases hLen with hL | ⟨_, hL⟩
      · omega
      · omega), trivial, hIdxLt⟩

private theorem wrapPreKeyWire_expr_len_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .wrapPreKeyWire)) (ρ : Env Γ) :
    ((adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .wrapPreKeyWire e).eval ρ).length ≤ 2 * ℓ + 2688 :=
  wrapPreKeyWire_length_le (e.eval ρ)

private theorem wrapWhisperWire_expr_len_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)) (ρ : Env Γ) :
    ((adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .wrapWhisperWire e).eval ρ).length ≤
      (e.eval ρ).length + 1 :=
  wrapWhisperWire_length_le (e.eval ρ)

private theorem allQueriesP_comp_sample_e2e {S : Setup} {ℓ : ℕ} {P : (BhG S ℓ).Domain → Prop}
    {Γ : List (Ty (e2eSig ℓ))} {s : (e2eBhAdapterIface S ℓ).smp.Samp}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2eBhAdapterIface S ℓ).smp.sDom s)} {ρ : Env Γ} :
    AllQueriesP (G := BhG S ℓ) P ((Comp.sample (I := e2eBhAdapterIface S ℓ) s e).eval ρ) := by
  dsimp only [Comp.eval]
  have hAux : ∀ {α : Type} (p : ProbComp α),
      AllQueriesP (G := BhG S ℓ) P (simulateQ (QueryImpl.mk fun u => (e2eBhAdapterIface S ℓ).fwdU u) p) := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind _ _ ih =>
      rw [simulateQ_query_bind]
      exact fun r => ih r
  exact hAux _

section DlIjAllQ
attribute [local irreducible] Comp.eval

local macro "close_dlIj_leaf" idx:ident "," hIdxLt:ident "," c:ident "," hBase:ident : tactic =>
  `(tactic| (
    first
      | with_reducible
          refine allQueriesP_comp_bind (allQueriesP_hop1Keygen_sm false _ _ $idx $hIdxLt $c ?_ $hBase (Or.inl ?_))
            (fun _ => allQueriesP_comp_ret _ _)
      | with_reducible
          refine allQueriesP_comp_bind (allQueriesP_hop1Keygen_sm true _ _ $idx $hIdxLt $c ?_ $hBase ?_)
            (fun _ => allQueriesP_comp_ret _ _)
    on_goal 1 =>
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ]
    try (have hsw := splitWhisperWire_expr_len_le (by with_reducible assumption)
         dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ] at hsw)
    try (have hpp := parsePreKeyWire_expr_len_le (by with_reducible assumption)
         dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hpp)
    try (have hpi := partneredInnerBytes_expr_len_le (by with_reducible assumption)
         dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ] at hpi)
    dsimp only [Expr.eval, Expr.rename, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
      adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, env_get_zero, env_get_succ]
    first
      | exact Or.inl (by
          try clear s $hBase
          first | omega | exact (wrapWhisperWire_length_le _).trans (by omega))
      | with_reducible exact Or.inr ⟨rfl, wrapPreKeyWire_length_le _⟩
      | (try clear s $hBase
         first | omega | exact (wrapWhisperWire_length_le _).trans (by omega))))

private theorem cliAdapterHop1KeygenHandle_allQueriesP {S : Setup} {ℓ n : ℕ} (b : QueryBudget)
    (qStart : ℕ) (s : (cliAdapterKeygenStateTy S ℓ).denote) (t : (BhCliG S ℓ).Domain)
    (ht : (BitCodec.encode t).length ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).eval
        (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))) := by
  unfold cliAdapterHop1KeygenHandle
  rcases t with (kq | cq) | ⟨idx, sq⟩
  · have hkq : (BitCodec.encode kq).length ≤ n := by
      change (false :: false :: BitCodec.encode kq).length ≤ n at ht
      simp only [List.length_cons] at ht
      omega
    refine allQueriesP_comp_caseSum_inl (x := .inl (keyIndQenc kq)) rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen cliQuery
    refine allQueriesP_comp_caseSum_inl (x := keyIndQenc kq) rfl ?_
    refine allQueriesP_comp_ite
      (fun _ => allQueriesP_comp_bind (allQueriesP_comp_query (q := .inl (.inl kq))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Env.get, keyIndQdec_keyIndQenc])
        ⟨by omega, hkq, trivial⟩) (fun _ => allQueriesP_comp_ret _ _))
      (fun _ => allQueriesP_comp_ite (fun _ => allQueriesP_comp_ret _ _) fun _ =>
        allQueriesP_comp_caseSum (fun u hEqU => ?_) (fun rest hEqR => ?_))
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqU
      refine allQueriesP_comp_bind (allQueriesP_comp_query (q := .inl (.inl kq))
        (by
          simp only [Expr.eval, Expr.v0, env_get_zero]
          rw [← hEqU]
          exact congrArg (fun x => Sum.inr (Sum.inl (Sum.inl x))) (keyIndQdec_keyIndQenc kq))
        ⟨by omega, hkq, trivial⟩) fun _ => allQueriesP_comp_caseSum (fun _ _ => allQueriesP_comp_ret _ _)
          (fun _ _ => allQueriesP_comp_caseSum
            (fun _ _ => allQueriesP_comp_bind allQueriesP_comp_sample_e2e (fun _ => allQueriesP_comp_ret _ _))
            (fun _ _ => allQueriesP_comp_ret _ _))
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqR
      have hDownLen := encode_translateKeyIndQDownPure_len kq
      have hDownOutLen := encode_bh_ki_down_len (ℓ := ℓ) kq
      refine allQueriesP_comp_bind (allQueriesP_comp_query (q := .inl (.inl (translateKeyIndQDownPure kq)))
        (by
          simp only [e2eBhAdapterIface, e2eAdapterIface]
          rw [eval_translateKeyIndQDownExpr_local (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
            (.inr .v0) _ kq (by
              simp only [Expr.eval, Expr.v0, env_get_zero]
              exact hEqR.symm)])
        ⟨by omega, by omega, trivial⟩) (fun _ => allQueriesP_comp_ret _ _)
  · cases cq with
    | startDR sid =>
      refine allQueriesP_comp_caseSum_inl (x := .inr (sidV sid)) rfl ?_
      unfold cliAdapterKiOrCtlArmHop1Keygen cliQuery
      refine allQueriesP_comp_caseSum_inr (y := sidV sid) rfl
        (allQueriesP_comp_bind (allQueriesP_comp_query (q := .inl (.inr (.startDR sid)))
          (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Env.get, sidOfV_sidV])
          ⟨by omega, trivial, trivial⟩) fun _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
            fun _ _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) (fun _ _ => allQueriesP_comp_ret _ _))
  · refine allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _))
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    have hSmOpt : ∀ {Γ' u t₁ t₂} {g : (e2eBhAdapterIface S ℓ).Tag}
        {eO : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' (.opt u)}
        {eN : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t₂}
        {eQ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (u :: Γ') ((e2eBhAdapterIface S ℓ).dom g)}
        {eO2 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) ((e2eBhAdapterIface S ℓ).cod g :: u :: Γ') (.opt t₁)}
        {eN2 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) ((e2eBhAdapterIface S ℓ).cod g :: u :: Γ') t₂}
        {eS2 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (t₁ :: (e2eBhAdapterIface S ℓ).cod g :: u :: Γ') t₂}
        {ρ' : Env Γ'} (q : (BhG S ℓ).Domain),
        (∀ x, (e2eBhAdapterIface S ℓ).enc g (eQ.eval (.cons x ρ')) = .inr q) →
        Hop1KeygenTgtOK S ℓ n qStart q →
        AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
          ((Comp.caseOpt eO (.ret eN) (.bind (.query g eQ) (.caseOpt eO2 (.ret eN2) (.ret eS2)))).eval ρ') :=
      fun q hEq hOK => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun x _ =>
        allQueriesP_comp_bind (allQueriesP_comp_query (q := q) (hEq x) hOK) fun _ =>
          allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) (fun _ _ => allQueriesP_comp_ret _ _)
    unfold cliAdapterSmDispatchKeygen
    rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · refine allQueriesP_comp_caseSum_inl rfl ?_
      unfold cliAdapterTrArmKeygen cliQuery
      exact hSmOpt (.inr (idx, .inl (.inl (.inl (.inl (p, m, r)))))) (fun _ => by
        simp only [Expr.eval, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
        cases p
        all_goals rfl) ⟨by omega, trivial, hIdxLt⟩
    · refine allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inl rfl ?_)
      unfold cliAdapterChArmKeygen cliQuery
      exact hSmOpt (.inr (idx, .inl (.inl (.inl (.inr (p, m0, m1, r)))))) (fun _ => by
        simp only [Expr.eval, Expr.v1, Expr.v3, env_get_zero, env_get_succ]
        cases p
        all_goals rfl) ⟨by omega, trivial, hIdxLt⟩
    · have hdl_in := encode_sm_dlIj_len (S := S) (St := BinState) (ℓ := ℓ) true idx p c
      simp only [↓reduceIte] at hdl_in
      have hBase : (BitCodec.encode idx).length + 9 * c.length + 5 ≤ n := by omega
      refine allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inl rfl ?_))
      unfold cliAdapterDlArmKeygen
      e2e_allq_walk
      all_goals close_dlIj_leaf idx, hIdxLt, c, hBase
    · have hij_in := encode_sm_dlIj_len (S := S) (St := BinState) (ℓ := ℓ) false idx p c
      simp only [Bool.false_eq_true, ↓reduceIte] at hij_in
      have hBase : (BitCodec.encode idx).length + 9 * c.length + 5 ≤ n := by omega
      refine allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inr rfl
        (allQueriesP_comp_caseSum_inl rfl ?_)))
      unfold cliAdapterIjArmKeygen
      e2e_allq_walk
      all_goals close_dlIj_leaf idx, hIdxLt, c, hBase
    · refine allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inr rfl
        (allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inr rfl ?_)))
      unfold adapterCrArm
      exact hSmOpt (.inr (idx, .inr p)) (fun _ => by
        simp only [Expr.eval, Expr.v1, Expr.v5, env_get_zero, env_get_succ]
        cases p
        all_goals rfl) ⟨by omega, trivial, hIdxLt⟩

end DlIjAllQ

private theorem allQueriesFit_triple_of_tgtOK {S : Setup} {ℓ qep n qStart : ℕ} {α : Type}
    (oa : OracleComp (unifSpec + BhG S ℓ) α) (hOK : AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart) oa) :
    AllQueriesFit (sessionIOBound ℓ qep n) oa ∧
      AllKiQueriesFit S (fun q =>
        match q with
        | .inl (.inl kq) => some kq
        | _ => none) n oa ∧
      AllSmIdxLt S ℓ qStart oa := by
  have hIO : n + 18 * ℓ + 25000 ≤ sessionIOBound ℓ qep n := by
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    omega
  refine ⟨allQueriesP_mono (fun _ h => h.1.trans hIO) hOK,
    allQueriesP_mono (fun q h => by
      rcases q with (kq | _) | _
      · exact h.2.1
      · trivial
      · trivial) hOK, ?_⟩
  have hSm := allQueriesP_mono (fun _ h => h.2.2) hOK
  clear hOK hIO
  revert hSm
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _
    trivial
  | query_bind q _ ih =>
    intro hSm
    rcases q with _ | (_ | ⟨i, sq⟩)
    · exact fun v => ih v (hSm v)
    · exact fun v => ih v (hSm.2 v)
    · exact ⟨hSm.1, fun v => ih v (hSm.2 v)⟩

/-- Per-step query-fit, `.ki` query-fit, and `AllSmIdxLt` for `cliAdapterHop1KeygenHandle`. -/
theorem cliAdapterHop1KeygenHandle_allQueriesFit (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (s : (cliAdapterKeygenStateTy S ℓ).denote) (t : (BhCliG S ℓ).Domain)
    (ht : (BitCodec.encode t).length ≤ n) :
    let step := (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).eval
      (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))
    AllQueriesFit (sessionIOBound ℓ qep n) step ∧
      AllKiQueriesFit S (fun q => match q with | .inl (.inl kq) => some kq | _ => none) n step ∧
      AllSmIdxLt S ℓ qStart step :=
  allQueriesFit_triple_of_tgtOK _ (cliAdapterHop1KeygenHandle_allQueriesP b qStart s t ht)

/-- Unconditional query-fit, `.ki` query-fit, and `AllSmIdxLt` for `cliDslBA_hop1Keygen`. -/
theorem cliDslBA_hop1Keygen_allQueriesFit (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hfit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesFit (sessionIOBound ℓ qep n) (cliDslBA_hop1Keygen S ℓ b qStart A) ∧
      AllKiQueriesFit S (fun q => match q with | .inl (.inl kq) => some kq | _ => none) n
        (cliDslBA_hop1Keygen S ℓ b qStart A) ∧
      AllSmIdxLt S ℓ qStart (cliDslBA_hop1Keygen S ℓ b qStart A) :=
  allQueriesFit_triple_of_tgtOK _ (by
    unfold cliDslBA_hop1Keygen
    rw [cliAdapterHop1KeygenAtomic_eval_eq]
    unfold CostedReduction.eval
    dsimp only [cliAdapterHop1KeygenProg, Comp.eval]
    rw [pure_bind]
    exact allQueriesP_bind (allQueriesP_simulateQ_stateT
      (fun u _ => allQueriesP_bind (allQueriesP_query_inl _ u) fun _ => allQueriesP_pure _ _)
      (fun t s ht => allQueriesP_bind (cliAdapterHop1KeygenHandle_allQueriesP b qStart s t ht) fun _ =>
        allQueriesP_pure _ _)
      hfit _) fun _ => allQueriesP_pure _ _)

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
  generalize cliDslBA_hop1Keygen S ℓ b qStart A = oa at hKi ⊢
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t _ ih =>
    rcases t with _ | ((kq | _) | _)
    · exact fun v => ih v (hKi v)
    · exact ⟨hKi.1, fun v => ih v (hKi.2 v)⟩
    · exact ⟨trivial, fun v => ih v (hKi.2 v)⟩
    · exact ⟨trivial, fun v => ih v (hKi.2 v)⟩

end QueryFitKeygen

/-! ## §2. `e2e`-Level `WireQDom` & Response Bit-Length Bounds for `cliAdapterHop1KeygenProg` -/

section WireQDomAndRespBitsE2E

private theorem hop1KindMatchDomPred_of_bhAdapterToQ {S : Setup} {ℓ w nIO : ℕ} {hw0 : 0 < w}
    {k : Fin 2} (g₀ : _root_.ReductionDsl.E2EAdapterTag)
    (x : ((adapterCompileIfaceR S ℓ w hw0).dom (.inl (.inr (.inr g₀)))).denote)
    (hk : bhQueryKind (bhAdapterToQ S ℓ X25519Pt g₀ x) = k)
    (hlen : (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt g₀ x)).length ≤ nIO) :
    hop1KindMatchDomPred S ℓ w nIO hw0 k (.inl (.inr (.inr g₀))) x := by
  have heq : BitCodec.encode (⟨.inl (.inr (.inr g₀)), x⟩ :
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain) =
      true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt g₀ x) := rfl
  exact ⟨by
    rw [heq, List.length_cons]
    omega, bhAdapterToQ S ℓ X25519Pt g₀ x, hk, heq⟩

section WireQDomComb
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
  {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {Γ : List (Ty S₀)}

private theorem wireQDom_ite_of {t : Ty S₀} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hc : b.eval ρ = true → WireQDom I A Q (wireEval c ρ))
    (hd : b.eval ρ = false → WireQDom I A Q (wireEval d ρ)) :
    WireQDom I A Q (wireEval (.ite b c d) ρ) := by
  dsimp only [wireEval]
  cases h : b.eval ρ
  · exact hd h
  · exact hc h

private theorem wireQDom_caseOpt_of {u t : Ty S₀} {e : Expr O Γ (.opt u)}
    {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (hn : e.eval ρ = none → WireQDom I A Q (wireEval n ρ))
    (hs : ∀ x, e.eval ρ = some x → WireQDom I A Q (wireEval s (.cons x ρ))) :
    WireQDom I A Q (wireEval (.caseOpt e n s) ρ) := by
  dsimp only [wireEval]
  cases h : e.eval ρ with
  | none => exact hn h
  | some x => exact hs x h

private theorem wireQDom_caseSum_of {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ}
    (hl : ∀ x, e.eval ρ = .inl x → WireQDom I A Q (wireEval l (.cons x ρ)))
    (hr : ∀ y, e.eval ρ = .inr y → WireQDom I A Q (wireEval r (.cons y ρ))) :
    WireQDom I A Q (wireEval (.caseSum e l r) ρ) := by
  dsimp only [wireEval]
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr y => exact hr y h

private theorem wireQDom_caseSum_inl {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ} {x : u₁.denote}
    (he : e.eval ρ = .inl x) (hl : WireQDom I A Q (wireEval l (.cons x ρ))) :
    WireQDom I A Q (wireEval (.caseSum e l r) ρ) :=
  wireQDom_caseSum_of (fun _ hx => Sum.inl.inj (he.symm.trans hx) ▸ hl) (fun _ hy => nomatch he.symm.trans hy)

private theorem wireQDom_caseSum_inr {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ} {y : u₂.denote}
    (he : e.eval ρ = .inr y) (hr : WireQDom I A Q (wireEval r (.cons y ρ))) :
    WireQDom I A Q (wireEval (.caseSum e l r) ρ) :=
  wireQDom_caseSum_of (fun _ hx => nomatch he.symm.trans hx) (fun _ hy => Sum.inr.inj (he.symm.trans hy) ▸ hr)

private theorem wireQDom_bind_query_of {t : Ty S₀} {g : I.Tag} {e : Expr O Γ (I.dom g)}
    {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ}
    (hq : Q g (e.eval ρ)) (hk : ∀ y, A g (e.eval ρ) y → WireQDom I A Q (wireEval k (.cons y ρ))) :
    WireQDom I A Q (wireEval (.bind (.query g e) k) ρ) := by
  change WireQDom I A Q ((wireEval (.query g e) ρ) >>= fun x => wireEval k (.cons x ρ))
  rw [wireQDom_bind_iff]
  exact ⟨⟨hq, fun _ _ => trivial⟩, fun y hy => hk y (gsupp_query_inr_subset _ g (e.eval ρ) hy)⟩

private theorem wireQDom_bind_ret_of {u t : Ty S₀} {e : Expr O Γ u} {k : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (hk : WireQDom I A Q (wireEval k (.cons (e.eval ρ) ρ))) :
    WireQDom I A Q (wireEval (.bind (.ret e) k) ρ) := by
  change WireQDom I A Q ((wireEval (.ret e) ρ) >>= fun x => wireEval k (.cons x ρ))
  rw [wireQDom_bind_iff]
  exact ⟨trivial, fun x hx => by rwa [(mem_gsupp_pure_iff _ _).1 hx]⟩

private theorem wireQDom_bind_sample_of {t : Ty S₀} {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)}
    {k : Comp O I (I.smp.sTy s :: Γ) t} {ρ : Env Γ}
    (hk : ∀ x, WireQDom I A Q (wireEval k (.cons x ρ))) :
    WireQDom I A Q (wireEval (.bind (.sample s e) k) ρ) := by
  change WireQDom I A Q ((wireEval (.sample s e) ρ) >>= fun x => wireEval k (.cons x ρ))
  rw [wireQDom_bind_iff]
  exact ⟨by
    dsimp only [wireEval]
    exact wireQDom_of_wireCoins _ _, fun x _ => hk x⟩

private theorem wireQDom_ret_of {t : Ty S₀} {e : Expr O Γ t} {ρ : Env Γ} :
    WireQDom I A Q (wireEval (.ret e) ρ) := trivial

private theorem wireQDom_smOpt {u t₁ t₂ : Ty S₀} {g : I.Tag} {eOpt : Expr O Γ (.opt u)} {eN : Expr O Γ t₂}
    {eQ : Expr O (u :: Γ) (I.dom g)} {eOpt2 : Expr O (I.cod g :: u :: Γ) (.opt t₁)}
    {eN2 : Expr O (I.cod g :: u :: Γ) t₂} {eS2 : Expr O (t₁ :: I.cod g :: u :: Γ) t₂} {ρ : Env Γ}
    (hQ : ∀ x, Q g (eQ.eval (.cons x ρ))) :
    WireQDom I A Q
      (wireEval (.caseOpt eOpt (.ret eN) (.bind (.query g eQ) (.caseOpt eOpt2 (.ret eN2) (.ret eS2)))) ρ) :=
  wireQDom_caseOpt_of (fun _ => wireQDom_ret_of) fun x _ =>
    wireQDom_bind_query_of (hQ x) fun _ _ =>
      wireQDom_caseOpt_of (fun _ => wireQDom_ret_of) (fun _ _ => wireQDom_ret_of)

end WireQDomComb

section WireQDomWalk
attribute [local irreducible] wireEval e2eQDom

local macro "wq_dlIj_walk" hDlDom:term "," hDlWrapDom:term "," hIjDom:term : tactic =>
  `(tactic| repeat' (first
    | exact wireQDom_ret_of
    | refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
    | refine wireQDom_caseOpt_of (fun _ => ?_) (fun _ _ => ?_)
    | refine wireQDom_bind_ret_of ?_
    | (refine wireQDom_bind_query_of ?_ (fun _ _ => wireQDom_ret_of)
       try (have hsw := splitWhisperWire_expr_len_le (by with_reducible assumption)
            dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ] at hsw)
       try (have hpp := parsePreKeyWire_expr_len_le (by with_reducible assumption)
            dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hpp)
       try (have hpi := partneredInnerBytes_expr_len_le (by with_reducible assumption)
            dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ] at hpi)
       dsimp only [Expr.eval, Expr.rename, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
         env_get_zero, env_get_succ]
       first
         | exact $hDlWrapDom _ _ (wrapPreKeyWire_expr_len_le _ _)
         | (refine $hIjDom _ _ (le_trans (Nat.mul_le_mul_left 9 (wrapWhisperWire_expr_len_le _ _)) ?_)
            dsimp only [Expr.eval, Expr.rename, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
              env_get_zero, env_get_succ]
            try clear s₀ $hDlDom $hDlWrapDom $hIjDom
            omega)
         | (refine $hIjDom _ _ ?_
            try clear s₀ $hDlDom $hDlWrapDom $hIjDom
            omega)
         | (refine $hDlDom _ _ ?_
            try clear s₀ $hDlDom $hDlWrapDom $hIjDom
            omega))))

private theorem wireQDom_e2e_handle_kindMatch_keygen (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) {gq : (BhCliGA S ℓ).Domain}
    (hlen : (BitCodec.encode gq).length ≤ n) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eQDom S ℓ w (hwPos hwWin)
        (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq)))
      (wireEval (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))) := by
  let hw0 := hwPos hwWin
  let nIO := sessionIOBound ℓ qep n
  let Q := hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq)
  obtain ⟨hqSub2, hnIOFit, _, hn_le_nIO, _, hnIO_sub20, _, _⟩ := hop1WidthCore_bounds hwWin hWC
  obtain ⟨_, _, hSmLen⟩ := qenc_clampSatGq_props hwWin hℓ (lt_of_le_of_lt hn_le_nIO hnIOFit)
    (le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)) gq hlen
  have h190 : 2 ^ (w - 2) ≤ 2 ^ 190 := Nat.pow_le_pow_right (by decide) (by
    have := hwWin.2
    omega)
  have hNIO_b : 16 * ℓ + 910 ≤ nIO ∧ 18 * ℓ + 24581 ≤ nIO ∧ n + 391 ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    exact ⟨by linarith, by linarith, by linarith⟩
  change WireQDom _ (e2eAnsPred S ℓ w hw0 A) (e2eQDom S ℓ w hw0 Q)
    (wireEval (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
      (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)))
  unfold cliAdapterHop1KeygenHandle
  rcases gq with (q_ki | cq) | ⟨idx, sq⟩
  · refine wireQDom_caseSum_inl rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine wireQDom_caseSum_inl rfl ?_
    have hqDom : e2eQDom S ℓ w hw0 Q .ki (keyIndQenc (ℓ := ℓ) q_ki) :=
      (e2eQDom_ki_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .ki _
        (by
          dsimp only [bhAdapterToQ]
          rw [reductionDsl_keyIndQdec_keyIndQenc])
        ((encode_bh_ki_len_le q_ki hlen).trans hn_le_nIO))
    refine wireQDom_ite_of (fun _ => wireQDom_bind_query_of hqDom (fun _ _ => wireQDom_ret_of))
      (fun _ => wireQDom_ite_of (fun _ => wireQDom_ret_of) fun _ =>
        wireQDom_caseSum_of (fun u hEqU => ?_) (fun rest hEqR => ?_))
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqU
      refine wireQDom_bind_query_of (by
        dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]
        rw [← hEqU]
        exact hqDom) fun _ _ => wireQDom_caseSum_of (fun _ _ => wireQDom_ret_of) fun _ _ =>
          wireQDom_caseSum_of (fun _ _ => wireQDom_bind_sample_of (fun _ => wireQDom_ret_of))
            (fun _ _ => wireQDom_ret_of)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqR
      have hDown : bhAdapterToQ S ℓ X25519Pt .ki
          ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) (.inr .v0)).eval
          (.cons rest (.cons (keyIndQenc q_ki) (.cons (t := .sum (keyIndQT S) (sidT S)) (.inl (keyIndQenc q_ki))
            (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w (.inl (.inl q_ki)))) .nil)))))) =
          .inl (.inl (translateKeyIndQDownPure q_ki)) := by
        dsimp only [bhAdapterToQ]
        rw [reductionDsl_keyIndQdec_eq_costed, eval_translateKeyIndQDownExpr_local (S := S) (ℓ := ℓ)
          (decT := x25519DecT) (encT := x25519EncT) (.inr .v0) _ q_ki (by
            simp only [Expr.eval, Expr.v0, Env.get]
            exact hEqR.symm)]
      exact wireQDom_bind_query_of ((e2eQDom_ki_iff S ℓ w hw0 Q _).2
        (hop1KindMatchDomPred_of_bhAdapterToQ .ki _ (hDown ▸ (by
            cases q_ki
            all_goals rfl))
          (hDown ▸ (le_of_eq (encode_bh_ki_down_len (ℓ := ℓ) q_ki)).trans (hlen.trans hn_le_nIO))))
        (fun _ _ => wireQDom_ret_of)
  · refine wireQDom_caseSum_inl rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine wireQDom_caseSum_inr rfl (wireQDom_bind_query_of ((e2eQDom_ctl_iff S ℓ w hw0 Q _).2
      (hop1KindMatchDomPred_of_bhAdapterToQ .ctl _ rfl ((encode_bh_ctl_len_le cq hlen).trans hn_le_nIO)))
      fun _ _ => wireQDom_caseOpt_of (fun _ => wireQDom_ret_of) fun _ _ =>
        wireQDom_caseOpt_of (fun _ => wireQDom_ret_of) (fun _ _ => wireQDom_ret_of))
  · refine wireQDom_caseSum_inr rfl (wireQDom_ite_of (fun hlt_b => ?_) (fun _ => wireQDom_ret_of))
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hlt_b
    let idx' := min idx (2 ^ (w - 2))
    have hi190 : idx' < 2 ^ 190 := lt_of_lt_of_le (of_decide_eq_true hlt_b) (hqSub2.trans h190)
    obtain ⟨hdl_c, hij_c⟩ := hSmLen idx sq rfl
    have hDlDom : ∀ p c', 9 * c'.length ≤ n + 2 → e2eQDom S ℓ w hw0 Q .dl (idx', (p, c')) := fun p c' hc' =>
      (e2eQDom_dl_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .dl _ rfl
        ((encode_bh_dlIj_len_le true idx' p c' hi190 hc').trans hNIO_b.2.2))
    have hDlWrapDom : ∀ p c', c'.length ≤ 2 * ℓ + 2688 → e2eQDom S ℓ w hw0 Q .dl (idx', (p, c')) := fun p c' hc' =>
      (e2eQDom_dl_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .dl _ rfl
        ((encode_bh_dlIj_len_le (n := 18 * ℓ + 24190) true idx' p c' hi190 (by omega)).trans (by linarith)))
    have hIjDom : ∀ p c', 9 * c'.length ≤ n + 2 → e2eQDom S ℓ w hw0 Q .ij (idx', (p, c')) := fun p c' hc' =>
      (e2eQDom_ij_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .ij _ rfl
        ((encode_bh_dlIj_len_le false idx' p c' hi190 hc').trans hNIO_b.2.2))
    unfold cliAdapterSmDispatchKeygen
    rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · refine wireQDom_caseSum_inl rfl ?_
      unfold cliAdapterTrArmKeygen
      exact wireQDom_smOpt fun _ => (e2eQDom_tr_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .tr _ rfl
        ((encode_bh_tr_len_le (S := S) (ℓ := ℓ) (idx', (partyToBool p, m, r)) hi190).trans (by linarith)))
    · refine wireQDom_caseSum_inr rfl (wireQDom_caseSum_inl rfl ?_)
      unfold cliAdapterChArmKeygen
      exact wireQDom_smOpt fun _ => (e2eQDom_ch_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .ch _ rfl
        ((encode_bh_ch_len_le (S := S) (ℓ := ℓ) (idx', (partyToBool p, m0, m1, r)) hi190).trans hNIO_b.1))
    · have hc_n := hdl_c (partyToBool p) c rfl
      refine wireQDom_caseSum_inr rfl (wireQDom_caseSum_inr rfl (wireQDom_caseSum_inl rfl ?_))
      unfold cliAdapterDlArmKeygen
      wq_dlIj_walk hDlDom, hDlWrapDom, hIjDom
    · have hc_n := hij_c (partyToBool p) c rfl
      refine wireQDom_caseSum_inr rfl (wireQDom_caseSum_inr rfl
        (wireQDom_caseSum_inr rfl (wireQDom_caseSum_inl rfl ?_)))
      unfold cliAdapterIjArmKeygen
      wq_dlIj_walk hDlDom, hDlWrapDom, hIjDom
    · refine wireQDom_caseSum_inr rfl (wireQDom_caseSum_inr rfl
        (wireQDom_caseSum_inr rfl (wireQDom_caseSum_inr rfl ?_)))
      unfold adapterCrArm
      exact wireQDom_smOpt fun _ => (e2eQDom_cr_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .cr _ rfl
        ((encode_bh_cr_len_le (S := S) (ℓ := ℓ) idx' (partyToBool p) hi190).trans (by linarith)))

end WireQDomWalk

private theorem clampScalar25519Expr_length_le {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (PB 32)) (ρ : Env Γ) :
    ((clampScalar25519Expr e).eval ρ).length ≤ (e.eval ρ).length := by
  let sk : List UInt8 := e.eval ρ
  let bs : Bytes := ofU8 sk
  let ρ₂ := Env.cons (t := B 32) bs (Env.cons (t := PB 32) sk ρ)
  unfold clampScalar25519Expr
  change (if decide (bs.length = 32) = true then
    toU8 ((natToByte1Expr _).eval ρ₂ ++ ((bs.drop 1).take 30) ++ (natToByte1Expr _).eval ρ₂) else sk).length ≤ sk.length
  by_cases h : bs.length = 32
  · have h32 : sk.length = 32 := by simpa [bs, ofU8] using h
    simp only [h, decide_true, ↓reduceIte, toU8, List.length_map]
    rw [List.length_append, List.length_append]
    have h2 := List.length_take_le 30 (bs.drop 1)
    have h3 : ((natToByte1Expr (Expr.mulK 8 (.divK 8 (byteAt32ToNatExpr (decT := decT) (encT :=
      encT) .v0 0)))).eval ρ₂).length ≤ 1 := List.length_take_le _ _
    have h4 : ((natToByte1Expr (Expr.add (.modK 64 (byteAt32ToNatExpr (decT := decT) (encT :=
      encT) .v0 31)) (.nat 64))).eval ρ₂).length ≤ 1 := List.length_take_le _ _
    omega
  · simp [h]

private theorem encode_translateKeyIndRUpExpr_len_le {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT) (ρ : Env Γ) :
    (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) ((translateKeyIndRUpExpr e).eval ρ))).length ≤
    (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) (e.eval ρ))).length := by
  have hU8 : ∀ xs : List UInt8, (BitCodec.encode xs).length = 9 * xs.length + 1 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      change (true :: (BitCodec.encode b ++ BitCodec.encode bs)).length = _
      have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b.toBitVec
      simp only [List.length_cons, List.length_append, hb, ih]
      omega
  have hShB : ∀ {Γ'} (e' : Expr (e2eAdapterOps ℓ decT encT) Γ' bundleT) (ρ' : Env Γ'),
      (BitCodec.encode (bundleOfV (ℓ := ℓ) ((shiftBundleUpExpr e').eval ρ'))).length =
        (BitCodec.encode (bundleOfV (ℓ := ℓ) (e'.eval ρ'))).length := fun e' ρ' => by
    unfold shiftBundleUpExpr
    rcases h : e'.eval ρ' with ⟨_, _, _, _, opkB?, _, _, _⟩
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]
    rw [h]
    cases opkB?
    all_goals exact encode_bundle_u32_map_len (· + 1) (bundleOfV (ℓ := ℓ) _)
  have hShH : ∀ {Γ'} (e' : Expr (e2eAdapterOps ℓ decT encT) Γ' hdrT) (ρ' : Env Γ'),
      (BitCodec.encode (hdrOfV (ℓ := ℓ) ((shiftHdrUpExpr e').eval ρ'))).length =
        (BitCodec.encode (hdrOfV (ℓ := ℓ) (e'.eval ρ'))).length := fun e' ρ' => by
    unfold shiftHdrUpExpr
    rcases h : e'.eval ρ' with ⟨_, _, _, opkId?, _, _⟩
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]
    rw [h]
    cases opkId?
    all_goals exact encode_hdr_u32_map_len (· + 1) (hdrOfV (ℓ := ℓ) _)
  have hCl : ∀ {Γ'} (e' : Expr (e2eAdapterOps ℓ decT encT) Γ' (PB 32)) (ρ' : Env Γ'),
      (BitCodec.encode ((clampScalar25519Expr e').eval ρ')).length ≤ (BitCodec.encode (e'.eval ρ')).length :=
    fun e' ρ' => by
      simp only [hU8]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 (clampScalar25519Expr_length_le e' ρ')) 1
  unfold translateKeyIndRUpExpr
  rw [Expr.eval]
  generalize e.eval ρ = v
  rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨a, b⟩ | bnd | hdr | ⟨k, hdr⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | sk
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode ((clampScalar25519Expr (.fst .v0)).eval (.cons (a, b) _)) ++
        BitCodec.encode ((clampScalar25519Expr (.snd .v0)).eval (.cons (a, b) _))).length ≤
      (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length
    simp only [List.length_append]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (hCl (.fst .v0) (.cons (a, b) _)))
      (hCl (.snd .v0) (.cons (a, b) _))
  · change (BitCodec.encode (4 : ℕ) ++
        BitCodec.encode (bundleOfV (ℓ := ℓ) ((shiftBundleUpExpr .v0).eval (.cons bnd _)))).length ≤
      (BitCodec.encode (4 : ℕ) ++ BitCodec.encode (bundleOfV (ℓ := ℓ) bnd)).length
    simp only [List.length_append, hShB .v0 (.cons bnd _)]
    exact le_rfl
  · change (BitCodec.encode (5 : ℕ) ++
        BitCodec.encode (hdrOfV (ℓ := ℓ) ((shiftHdrUpExpr .v0).eval (.cons hdr _)))).length ≤
      (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (hdrOfV (ℓ := ℓ) hdr)).length
    simp only [List.length_append, hShH .v0 (.cons hdr _)]
    exact le_rfl
  · change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode (drKeyOfV k) ++
        BitCodec.encode (hdrOfV (ℓ := ℓ) ((shiftHdrUpExpr (.snd .v0)).eval (.cons (k, hdr) _)))).length ≤
      (BitCodec.encode (6 : ℕ) ++ BitCodec.encode (drKeyOfV k) ++ BitCodec.encode (hdrOfV (ℓ := ℓ) hdr)).length
    simp only [List.length_append, hShH (.snd .v0) (.cons (k, hdr) _)]
    exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode ((clampScalar25519Expr .v0).eval (.cons sk _))).length ≤
      (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length
    simp only [List.length_append]
    exact Nat.add_le_add le_rfl (hCl .v0 (.cons sk _))

private def cliHop1KeygenTightRespBound (S : Setup) (ℓ : ℕ) : (BhCliGA S ℓ).Domain → ℕ
  | .inl (.inl _) => 2 ^ 17
  | .inl (.inr _) => 512
  | .inr ⟨_, .inl (.inl (.inl _))⟩ => 18 * ℓ + 2 ^ 15
  | .inr ⟨_, .inl (.inl (.inr _))⟩ | .inr ⟨_, .inl (.inr _)⟩ => 8 * ℓ + 1024
  | .inr ⟨_, .inr _⟩ => 18 * ℓ + 2 ^ 26 + 2 ^ 23

private theorem wire_some_bits_le {S : Setup} {ℓ : ℕ} (idx : ℕ)
    (sq : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hsq : (∃ x, sq = .inl (.inl (.inl (.inl x)))) ∨ (∃ x, sq = .inl (.inl (.inl (.inr x)))))
    (b1 b2 : Bool) (ct : Bytes) (regA : U32.denote) (hdr : (hdrT (ℓ := ℓ)).denote) :
    let wire := if b1 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
      else if b2 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
      else (e2ePureOps ℓ).eval .wrapPreKeyWire (regA, (hdr, ct))
    let gq : (BhCliGA S ℓ).Domain := Sum.inr ⟨idx, sq⟩
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq (.inr (some wire, (none, none))))).length ≤
      cliHop1KeygenTightRespBound S ℓ gq := by
  have hW : ((e2ePureOps ℓ).eval .wrapWhisperWire ct).length ≤ 2 * ℓ + 2688 := by
    dsimp only [e2ePureOps, E2EPureOp.eval]
    split_ifs
    · simp
    · exact (List.length_take_le _ _).trans (by omega)
  have hL : (if b1 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
      else if b2 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
      else (e2ePureOps ℓ).eval .wrapPreKeyWire (regA, (hdr, ct))).length ≤ 2 * ℓ + 2688 := by
    split_ifs
    · exact hW
    · exact hW
    · exact wrapPreKeyWire_length_le (ℓ := ℓ) (regA, (hdr, ct))
  rcases hsq with ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals
    change (true :: BitCodec.encode _).length ≤ 18 * ℓ + 2 ^ 15
    rw [List.length_cons, encode_bytes_length]
    omega

private theorem rr_bits_le {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w) (idx : ℕ)
    (sq : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hsq : (∃ x, sq = .inl (.inl (.inr x))) ∨ (∃ x, sq = .inl (.inr x)))
    (rr : Option (recvResultT (ℓ := ℓ)).denote)
    (hrr : rrFitsW w (rr.map (_root_.ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) :
    let gq : (BhCliGA S ℓ).Domain := Sum.inr ⟨idx, sq⟩
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq (.inr (none, (rr, none))))).length ≤
      cliHop1KeygenTightRespBound S ℓ gq := by
  have hNat386 : ∀ {k : ℕ}, Fits w k → (BitCodec.encode k).length ≤ 386 := fun {k} hk =>
    encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hwWin.2))
  have hle : (BitCodec.encode (rr.map (recvResultDec (ℓ := ℓ)))).length ≤ 8 * ℓ + 1024 := by
    rcases rr with _ | (⟨⟩ | ⟨t, i, m?⟩)
    · exact Nat.le_add_left 1 _
    · exact Nat.le_add_left 2 _
    · dsimp only [rrFitsW, Option.map, _root_.ReductionDsl.recvResultDec] at hrr
      have htL := hNat386 hrr.1
      have hiL := hNat386 hrr.2
      have hmL : (BitCodec.encode m?).length ≤ 8 * ℓ + 1 := by
        cases m? with
        | none => exact Nat.le_add_left 1 _
        | some m =>
          change (true :: BitCodec.encode m).length ≤ _
          rw [List.length_cons, encode_plain_length ℓ m]
      change (true :: true :: (BitCodec.encode t ++ (BitCodec.encode i ++ BitCodec.encode m?))).length ≤ _
      simp only [List.length_cons, List.length_append]
      omega
  rcases hsq with ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals exact hle

section WireEvalIrred
attribute [local irreducible] wireEval gsupp

local macro "rb_walk" hNone:ident "," hRR:ident : tactic =>
  `(tactic| repeat' (first
    | refine gsupp_wireEval_ite (fun _ => ?_) (fun _ => ?_)
    | refine gsupp_wireEval_caseOpt (fun _ => ?_) (fun _ _ => ?_)
    | refine gsupp_wireEval_bind_ret ?_
    | refine gsupp_wireEval_bind_query (fun _ _ => ?_)
    | (refine gsupp_wireEval_ret ?_
       dsimp only [Expr.eval, Expr.v0, env_get_zero, adapterNoneSmRespExpr]
       first
         | exact $hNone
         | exact $hRR _ _ (by assumption))))

private theorem resp_bits_e2e_handle_keygen (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain) :
    ∀ y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))),
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq y.1)).length ≤ cliHop1KeygenTightRespBound S ℓ gq := by
  obtain ⟨hKi, hCtl, _, _, hDl0, hIj0, hCr⟩ := hA
  let hw0 := hwPos hwWin
  unfold cliAdapterHop1KeygenHandle
  rcases gq with (q_ki | cq) | ⟨idx, sq⟩
  · refine gsupp_wireEval_caseSum_inl rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine gsupp_wireEval_caseSum_inl rfl ?_
    have hNoneKi : (BitCodec.encode (KeyIndResponse.noneResp)).length ≤ 2 ^ 17 :=
      (encode_nat_len_le_of_lt_pow (k := 1) (by decide : 0 < 2 ^ 1)).trans (by decide)
    have hUp : ∀ {Γ'} (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' keyIndRT)
        (ρ' : Env Γ') (kr : keyIndRT.denote),
        e.eval ρ' = kr →
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) kr)).length ≤ 2 ^ 17 →
        (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ)
          ((translateKeyIndRUpExpr e).eval ρ'))).length ≤ 2 ^ 17 := fun e ρ' kr hEq hLen =>
      (encode_translateKeyIndRUpExpr_len_le (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT) e ρ').trans (by
        rw [hEq, costed_keyIndRdec_eq]
        exact hLen)
    refine gsupp_wireEval_ite
      (fun _ => gsupp_wireEval_bind_query fun kr hkr => gsupp_wireEval_ret ?_)
      (fun _ => gsupp_wireEval_ite (fun _ => gsupp_wireEval_ret hNoneKi) fun _ =>
        gsupp_wireEval_caseSum (fun u _ => ?_) (fun rest _ => ?_))
    · have := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr)
      change (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) kr)).length ≤ _
      rwa [costed_keyIndRdec_eq]
    · refine gsupp_wireEval_bind_query fun kr hkr => ?_
      have hklen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr)
      refine gsupp_wireEval_caseSum (fun _ _ => gsupp_wireEval_ret hNoneKi) fun r1 hkr1 => ?_
      dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hkr1
      refine gsupp_wireEval_caseSum (fun p hr1p => ?_) (fun r2 _ => gsupp_wireEval_ret (hUp .v2 _ kr rfl hklen))
      dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hr1p
      refine gsupp_wireEval_bind_sample fun _ => gsupp_wireEval_ret ?_
      change (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) (.inr (.inl p)))).length ≤ _
      rw [show (Sum.inr (Sum.inl p) : keyIndRT.denote) = kr by rw [hkr1, hr1p], costed_keyIndRdec_eq]
      exact hklen
    · exact gsupp_wireEval_bind_query fun kr hkr =>
        gsupp_wireEval_ret (hUp .v0 _ kr rfl (hKi _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr)))
  · refine gsupp_wireEval_caseSum_inl rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_bind_query fun rCtl hrCtl => ?_)
    have hclen := hCtl _ rCtl ((e2eAnsPred_ctl_iff S ℓ w hw0 A _ rCtl).1 hrCtl)
    refine gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret (by
      change ([false] : List Bool).length ≤ 512
      decide)) fun idx0 hrSome => ?_
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hrSome
    subst hrSome
    have hSome : (BitCodec.encode (some idx0)).length ≤ 512 := by
      have := hwWin.2
      omega
    exact gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret hSome) (fun _ _ => gsupp_wireEval_ret hSome)
  · have hNone : (@BitCodec.encode ((BhCliGA S ℓ).Range (.inr ⟨idx, sq⟩)) (OracleRangeCodec.codec _)
        ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec (.inr ⟨idx, sq⟩) (.inr (none, (none, none))))).length ≤
        cliHop1KeygenTightRespBound S ℓ (.inr ⟨idx, sq⟩) := by
      rcases sq with (((_ | _) | _) | _) | _
      all_goals
        change ([false] : List Bool).length ≤ cliHop1KeygenTightRespBound S ℓ _
        dsimp only [cliHop1KeygenTightRespBound]
        rw [List.length_singleton]
        omega
    refine gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_ite (fun _ => ?_) (fun _ => gsupp_wireEval_ret hNone))
    unfold cliAdapterSmDispatchKeygen
    rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · refine gsupp_wireEval_caseSum_inl rfl ?_
      unfold cliAdapterTrArmKeygen
      exact gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret hNone) fun _ _ =>
        gsupp_wireEval_bind_query fun _ _ => gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret hNone)
          fun ct _ => gsupp_wireEval_ret (wire_some_bits_le idx _ (Or.inl ⟨_, rfl⟩) _ _ ct _ _)
    · refine gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_caseSum_inl rfl ?_)
      unfold cliAdapterChArmKeygen
      exact gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret hNone) fun _ _ =>
        gsupp_wireEval_bind_query fun _ _ => gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret hNone)
          fun ct _ => gsupp_wireEval_ret (wire_some_bits_le idx _ (Or.inr ⟨_, rfl⟩) _ _ ct _ _)
    · have hRR := fun x rr (hrr : e2eAnsPred S ℓ w hw0 A .dl x rr) =>
        rr_bits_le (S := S) hwWin idx (.inl (.inl (.inr (p, c)))) (Or.inl ⟨(p, c), rfl⟩) rr
          (hDl0 _ rr ((e2eAnsPred_dl_iff S ℓ w hw0 A x rr).1 hrr)).2
      refine gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_caseSum_inl rfl ?_))
      unfold cliAdapterDlArmKeygen
      rb_walk hNone, hRR
    · have hRR := fun x rr (hrr : e2eAnsPred S ℓ w hw0 A .ij x rr) =>
        rr_bits_le (S := S) hwWin idx (.inl (.inr (p, c))) (Or.inr ⟨(p, c), rfl⟩) rr
          (hIj0 _ rr ((e2eAnsPred_ij_iff S ℓ w hw0 A x rr).1 hrr)).2
      refine gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_caseSum_inr rfl
        (gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_caseSum_inl rfl ?_)))
      unfold cliAdapterIjArmKeygen
      rb_walk hNone, hRR
    · refine gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_caseSum_inr rfl
        (gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_caseSum_inr rfl ?_)))
      unfold adapterCrArm
      refine gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret hNone) fun inst _ =>
        gsupp_wireEval_bind_query fun gOpt hgOpt =>
          gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret hNone) fun gSt hgEq => gsupp_wireEval_ret ?_
      dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hgEq
      subst hgEq
      have hg_bits := hCr _ (some gSt) ((e2eAnsPred_cr_iff S ℓ w hw0 A _ (some gSt)).1 hgOpt)
      have hs_g : (BitCodec.encode (some gSt)).length = (BitCodec.encode gSt).length + 1 := List.length_cons
      have hbs := encode_e2eEncodeSessionRecord_length_le (ℓ := ℓ) (Pt := X25519Pt) (inst.1, gSt)
      change (true :: BitCodec.encode (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) (inst.1, gSt))).length ≤ _
      rw [List.length_cons]
      dsimp only [cliHop1KeygenTightRespBound] at hbs ⊢
      omega

end WireEvalIrred

end WireQDomAndRespBitsE2E

/-! ## §3. `e2e`-Level `exprWork` & `dynX` Step-Budget Bounds for `cliAdapterHop1KeygenProg` -/

section StepBudgetsE2E

private theorem hop1Keygen_exactX_le_dynX {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) Γ t)
    (hU : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cm) (ρ : Env Γ) :
    exactX A (hop1EMF ℓ w) (concreteExtCodeC (O :=
      atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc) cm ρ ≤
      dynX A (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) (fun g x => qc.XQ g x + 6)) cm ρ :=
  exactX_le_dynX_size_on A (hop1EMF ℓ w)
    (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA) (hop1EMF_opTableOKSize ℓ w hwWin)
    (fun _ _ => 6) (fun g x => qc.XQ g x + 6) (fun _ _ => True) (fun e ρ' _ => exprCalls_true_all e ρ')
    (fun s' _ e ρ' _ => by
      change (adapterSampCodeR S ℓ w (hwPos hwWin)).XS s' (e.eval ρ') + 6 ≤ 6
      rw [show (adapterSampCodeR S ℓ w (hwPos hwWin)).XS s' (e.eval ρ') = 0 from by
        unfold adapterSampCodeR
        exact unifSampCodeR_XS _ rfl s' (e.eval ρ')])
    (fun _ _ _ _ _ => le_rfl) cm hU ρ (sitesOK_true A cm ρ)

private theorem ew0 {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) (h : OpFreeExpr e = true) :
    exprWork wF e ρ ≤ 0 := le_of_eq (exprWork_eq_zero_of_opFree wF e ρ h)

private theorem csSup_image_le_of_forall {α : Type} {S₀ : Set α} (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ S₀, f x ≤ B) : sSup (f '' S₀) ≤ B := by
  by_cases hne : (f '' S₀).Nonempty
  · exact csSup_le hne (by
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, sSup_empty]
    exact Nat.zero_le B

private theorem add_lin_le {a₁ b₁ a₂ b₂ a b n : ℕ} (ha : a₁ + a₂ ≤ a) (hb : b₁ + b₂ ≤ b) :
    (a₁ * n + b₁) + (a₂ * n + b₂) ≤ a * n + b :=
  (show (a₁ * n + b₁) + (a₂ * n + b₂) = (a₁ + a₂) * n + (b₁ + b₂) by
    rw [Nat.add_mul]
    omega) ▸ Nat.add_le_add (Nat.mul_le_mul_right n ha) hb

private theorem lin_le_lin {a₁ b₁ a₂ b₂ n : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ * n + b₁ ≤ a₂ * n + b₂ :=
  Nat.add_le_add (Nat.mul_le_mul_right n ha) hb

section DynXComb
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
variable {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S₀)} {t : Ty S₀}

private theorem dynX_ret_le {e : Expr O Γ t} {ρ : Env Γ} {B : ℕ} (he : exprWork W.f e ρ ≤ B) :
    dynX A W (.ret e) ρ ≤ B := he

private theorem dynX_ret0_le {e : Expr O Γ t} {ρ : Env Γ} {B : ℕ} (he : exprWork W.f e ρ ≤ 0) :
    dynX A W (.ret e) ρ ≤ B := he.trans (Nat.zero_le B)

private theorem dynX_ite_le {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {B₀ B : ℕ}
    (hb : exprWork W.f b ρ ≤ B₀) (hc : b.eval ρ = true → dynX A W c ρ ≤ B)
    (hd : b.eval ρ = false → dynX A W d ρ ≤ B) :
    dynX A W (.ite b c d) ρ ≤ B₀ + B := by
  dsimp only [dynX]
  refine Nat.add_le_add hb ?_
  cases h : b.eval ρ
  · exact hd h
  · exact hc h

private theorem dynX_caseOpt_le {u : Ty S₀} {e : Expr O Γ (.opt u)} {n : Comp O I Γ t}
    {s : Comp O I (u :: Γ) t} {ρ : Env Γ} {B₀ B : ℕ} (he : exprWork W.f e ρ ≤ B₀)
    (hn : e.eval ρ = none → dynX A W n ρ ≤ B) (hs : ∀ x, e.eval ρ = some x → dynX A W s (.cons x ρ) ≤ B) :
    dynX A W (.caseOpt e n s) ρ ≤ B₀ + B := by
  dsimp only [dynX]
  refine Nat.add_le_add he ?_
  cases h : e.eval ρ with
  | none => exact hn h
  | some x => exact hs x h

private theorem dynX_caseSum0_le {u₁ u₂ : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ} {B : ℕ}
    (he : exprWork W.f e ρ ≤ 0) (hl : ∀ x, e.eval ρ = .inl x → dynX A W l (.cons x ρ) ≤ B)
    (hr : ∀ y, e.eval ρ = .inr y → dynX A W r (.cons y ρ) ≤ B) :
    dynX A W (.caseSum e l r) ρ ≤ B := by
  refine (Nat.add_le_add he ?_).trans (Nat.zero_add B).le
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr y => exact hr y h

private theorem dynX_bind_query_le {g : I.Tag} {e : Expr O Γ (I.dom g)}
    {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (heq : exprWork W.f e ρ + W.q g (e.eval ρ) ≤ B₁)
    (hk : ∀ y, A g (e.eval ρ) y → dynX A W k (.cons y ρ) ≤ B₂) :
    dynX A W (.bind (.query g e) k) ρ ≤ B₁ + B₂ :=
  Nat.add_le_add heq (csSup_image_le_of_forall _ B₂ fun y hy => hk y (gsupp_query_inr_subset _ g (e.eval ρ) hy))

private theorem dynX_bind_sample_le {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)}
    {k : Comp O I (I.smp.sTy s :: Γ) t} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (hes : exprWork W.f e ρ + W.s s (e.eval ρ) ≤ B₁) (hk : ∀ x, dynX A W k (.cons x ρ) ≤ B₂) :
    dynX A W (.bind (.sample s e) k) ρ ≤ B₁ + B₂ :=
  Nat.add_le_add hes (csSup_image_le_of_forall _ B₂ fun x _ => hk x)

private theorem dynX_bind_ret0_le {u : Ty S₀} {e : Expr O Γ u} {k : Comp O I (u :: Γ) t}
    {ρ : Env Γ} {B : ℕ} (he : exprWork W.f e ρ ≤ 0) (hk : dynX A W k (.cons (e.eval ρ) ρ) ≤ B) :
    dynX A W (.bind (.ret e) k) ρ ≤ B :=
  (Nat.add_le_add he (csSup_image_le_of_forall _ B fun x hx => by rwa [(mem_gsupp_pure_iff _ _).1 hx])).trans
    (Nat.zero_add B).le

private theorem dynX_ite0_le {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {B : ℕ}
    (hb : exprWork W.f b ρ ≤ 0) (hc : b.eval ρ = true → dynX A W c ρ ≤ B)
    (hd : b.eval ρ = false → dynX A W d ρ ≤ B) :
    dynX A W (.ite b c d) ρ ≤ B :=
  (dynX_ite_le hb hc hd).trans (Nat.zero_add B).le

private theorem dynX_caseOpt0_le {u : Ty S₀} {e : Expr O Γ (.opt u)} {n : Comp O I Γ t}
    {s : Comp O I (u :: Γ) t} {ρ : Env Γ} {B : ℕ} (he : exprWork W.f e ρ ≤ 0)
    (hn : e.eval ρ = none → dynX A W n ρ ≤ B) (hs : ∀ x, e.eval ρ = some x → dynX A W s (.cons x ρ) ≤ B) :
    dynX A W (.caseOpt e n s) ρ ≤ B :=
  (dynX_caseOpt_le he hn hs).trans (Nat.zero_add B).le

private theorem dynX_caseSum0_inl {u₁ u₂ : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ} {B : ℕ} {x : u₁.denote}
    (he0 : exprWork W.f e ρ ≤ 0) (he : e.eval ρ = .inl x) (hl : dynX A W l (.cons x ρ) ≤ B) :
    dynX A W (.caseSum e l r) ρ ≤ B :=
  dynX_caseSum0_le he0 (fun _ hx => Sum.inl.inj (he.symm.trans hx) ▸ hl) (fun _ hy => nomatch he.symm.trans hy)

private theorem dynX_caseSum0_inr {u₁ u₂ : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ} {B : ℕ} {y : u₂.denote}
    (he0 : exprWork W.f e ρ ≤ 0) (he : e.eval ρ = .inr y) (hr : dynX A W r (.cons y ρ) ≤ B) :
    dynX A W (.caseSum e l r) ρ ≤ B :=
  dynX_caseSum0_le he0 (fun _ hx => nomatch he.symm.trans hx) (fun _ hy => Sum.inr.inj (he.symm.trans hy) ▸ hr)

private theorem dynX_bind_query0_le {g : I.Tag} {e : Expr O Γ (I.dom g)}
    {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ} {B : ℕ}
    (heq : exprWork W.f e ρ + W.q g (e.eval ρ) ≤ B)
    (hk : ∀ y, A g (e.eval ρ) y → dynX A W k (.cons y ρ) ≤ 0) :
    dynX A W (.bind (.query g e) k) ρ ≤ B :=
  (dynX_bind_query_le heq hk).trans (Nat.add_zero B).le

private theorem dynX_ite_sub {cond : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {a₀ b₀ a b n : ℕ}
    (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hG : exprWork W.f cond ρ ≤ a₀ * n + b₀)
    (hc : cond.eval ρ = true → dynX A W c ρ ≤ (a - a₀) * n + (b - b₀))
    (hd : cond.eval ρ = false → dynX A W d ρ ≤ (a - a₀) * n + (b - b₀)) :
    dynX A W (.ite cond c d) ρ ≤ a * n + b :=
  (dynX_ite_le hG hc hd).trans (add_lin_le (by omega) (by omega))

private theorem dynX_caseOpt_sub {u : Ty S₀} {e : Expr O Γ (.opt u)} {n_c : Comp O I Γ t}
    {s_c : Comp O I (u :: Γ) t} {ρ : Env Γ} {a₀ b₀ a b n : ℕ} (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (hG : exprWork W.f e ρ ≤ a₀ * n + b₀) (hn : e.eval ρ = none → dynX A W n_c ρ ≤ (a - a₀) * n + (b - b₀))
    (hs : ∀ x, e.eval ρ = some x → dynX A W s_c (.cons x ρ) ≤ (a - a₀) * n + (b - b₀)) :
    dynX A W (.caseOpt e n_c s_c) ρ ≤ a * n + b :=
  (dynX_caseOpt_le hG hn hs).trans (add_lin_le (by omega) (by omega))

end DynXComb

private theorem exprWork_isRoQueryExpr_zero {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (ρ : Env Γ) (he : OpFreeExpr e = true) : exprWork (e2eOpWeight ℓ w) (isRoQueryExpr e) ρ = 0 :=
  exprWork_eq_zero_of_opFree _ _ _ (by
    unfold isRoQueryExpr
    simp only [OpFreeExpr, Expr.v0, Bool.and_true]
    exact he)

private def isEqOp : E2EPureOp → Bool
  | .bytesEq _ _ | .pbytesEq _ _ => true
  | _ => false

private theorem exprWork_pureOp_eq (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))} (p : E2EPureOp) (hp : isEqOp p = false)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p)) (ρ : Env Γ) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) p e) ρ =
      exprWork (e2eOpWeight ℓ w) e ρ + (1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p (e.eval ρ)) := by
  refine congrArg (exprWork (e2eOpWeight ℓ w) e ρ + ·) ?_
  dsimp only [e2eOpWeight]
  have hc := pureOp_cost_eq ℓ X25519Pt p
  dsimp only [Ops.cost, atomicPureOps, e2ePureOps] at hc
  have hsz : compSz ℓ X25519Pt w (ιPureOp p)
      (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ (e.eval ρ))) =
      (atomicPureOps ℓ X25519Pt).ioW (ιPureOp p)
        (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ (e.eval ρ))) := by
    cases p
    all_goals first | rfl | cases hp
  have hio := pureOp_ioW_eq ℓ p (e.eval ρ)
  dsimp only [Ops.cost, Ops.ioW, atomicPureOps, e2ePureOps] at hc hsz hio ⊢
  rw [hc]
  exact congrArg (1600 * E2EPureOp.cost ℓ p + 1600 * ·) (hsz.trans hio)

private theorem exprWork_pureOp_opFree_eq (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))} (p : E2EPureOp) (hp : isEqOp p = false)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p)) (ρ : Env Γ)
    (he : OpFreeExpr e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) p e) ρ =
      1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p (e.eval ρ) := by
  rw [exprWork_pureOp_eq ℓ w p hp e ρ, exprWork_eq_zero_of_opFree _ e ρ he, Nat.zero_add]

private theorem exprWork_pureOp_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))} (p : E2EPureOp) (hp : isEqOp p = false)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p)) (ρ : Env Γ) {B₁ B₂ : ℕ}
    (he : exprWork (e2eOpWeight ℓ w) e ρ ≤ B₁)
    (hop : 1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p (e.eval ρ) ≤ B₂) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) p e) ρ ≤ B₁ + B₂ := by
  rw [exprWork_pureOp_eq ℓ w p hp e ρ]
  exact Nat.add_le_add he hop

private theorem loopX_le_mul_on {α : Type} (K c : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs.take K, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum := List.sum_le_sum hf
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  exact (h1.trans_eq h2).trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

section ExprWorkComb
variable {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ} {Γ : List (Ty S₀)}

private theorem exprWork_caseOpt_le {u t : Ty S₀} {e : Expr O Γ (.opt u)} {n : Expr O Γ t}
    {s : Expr O (u :: Γ) t} {ρ : Env Γ} {B₀ B : ℕ} (he : exprWork wF e ρ ≤ B₀) (hn : exprWork wF n ρ ≤ B)
    (hs : ∀ v, exprWork wF s (.cons v ρ) ≤ B) : exprWork wF (.caseOpt e n s) ρ ≤ B₀ + B := by
  dsimp only [exprWork]
  refine Nat.add_le_add he ?_
  cases e.eval ρ with
  | none => exact hn
  | some v => exact hs v

private theorem exprWork_caseSum0_le {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Expr O (u₁ :: Γ) t} {r : Expr O (u₂ :: Γ) t} {ρ : Env Γ} {B : ℕ} (he : exprWork wF e ρ ≤ 0)
    (hl : ∀ x, e.eval ρ = .inl x → exprWork wF l (.cons x ρ) ≤ B)
    (hr : ∀ y, e.eval ρ = .inr y → exprWork wF r (.cons y ρ) ≤ B) :
    exprWork wF (.caseSum e l r) ρ ≤ B := by
  refine (Nat.add_le_add he ?_).trans (Nat.zero_add B).le
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr y => exact hr y h

private theorem exprWork_ite_le {t : Ty S₀} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {B₀ B : ℕ}
    (hc : exprWork wF c ρ ≤ B₀) (ha : exprWork wF a ρ ≤ B) (hb : exprWork wF b ρ ≤ B) :
    exprWork wF (.ite c a b) ρ ≤ B₀ + B := Nat.add_le_add hc (Nat.max_le.2 ⟨ha, hb⟩)

private theorem exprWork_anyB_le {u : Ty S₀} {K : ℕ} {l : Expr O Γ (.list u)} {q : Expr O (u :: Γ) .bool}
    {ρ : Env Γ} {B₀ c : ℕ} (hl : exprWork wF l ρ ≤ B₀)
    (hq : ∀ x ∈ (l.eval ρ).take K, exprWork wF q (.cons x ρ) ≤ c) :
    exprWork wF (.anyB K l q) ρ ≤ B₀ + K * c := Nat.add_le_add hl (loopX_le_mul_on K c (l.eval ρ) _ hq)

private theorem exprWork_pair0_le {u t : Ty S₀} {a : Expr O Γ u} {b : Expr O Γ t} {ρ : Env Γ} {B : ℕ}
    (ha : exprWork wF a ρ ≤ 0) (hb : exprWork wF b ρ ≤ B) :
    exprWork wF (.pair a b) ρ ≤ B := (Nat.add_le_add ha hb).trans (Nat.zero_add B).le

private theorem exprWork_pair_r0_le {u t : Ty S₀} {a : Expr O Γ u} {b : Expr O Γ t} {ρ : Env Γ} {B : ℕ}
    (ha : exprWork wF a ρ ≤ B) (hb : exprWork wF b ρ ≤ 0) :
    exprWork wF (.pair a b) ρ ≤ B := (Nat.add_le_add ha hb).trans (Nat.add_zero B).le

private theorem exprWork_inl_le {u₁ u₂ : Ty S₀} {e : Expr O Γ u₁} {ρ : Env Γ} {B : ℕ}
    (h : exprWork wF e ρ ≤ B) : exprWork wF (Expr.inl (u := u₂) e) ρ ≤ B := h

private theorem exprWork_inr_le {u₁ u₂ : Ty S₀} {e : Expr O Γ u₂} {ρ : Env Γ} {B : ℕ}
    (h : exprWork wF e ρ ≤ B) : exprWork wF (Expr.inr (t := u₁) e) ρ ≤ B := h

end ExprWorkComb

local macro "op_io_omega" : tactic =>
  `(tactic| (
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
      Ty.io, e2eSig, E2ESort.io]
    try simp only [PNat.val_ofNat]
    omega))

section OpWork
variable (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}

private theorem op_work_finEq {m : ℕ} (hm : m ≤ 2 ^ 32)
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (FinT m) (FinT m)))
    (ρ : Env Γ) (ha : OpFreeExpr a = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.finEq m) a) ρ ≤ 10000 := by
  rw [exprWork_pureOp_opFree_eq ℓ w (.finEq m) rfl a ρ ha]
  rcases a.eval ρ with ⟨x, y⟩
  have := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le x.isLt (hm.trans (by norm_num)))
  have := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le y.isLt (hm.trans (by norm_num)))
  op_io_omega

private theorem op_work_finVal {m : ℕ} (hm : m ≤ 2 ^ 32)
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (FinT m)) (ρ : Env Γ) (ha : OpFreeExpr a = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.finVal m) a) ρ ≤ 10000 := by
  rw [exprWork_pureOp_opFree_eq ℓ w (.finVal m) rfl a ρ ha]
  have := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le (a.eval ρ).isLt (hm.trans (by norm_num)))
  op_io_omega

private theorem op_work_ofNat32 (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (ρ : Env Γ) {B : ℕ}
    (ha : exprWork (e2eOpWeight ℓ w) a ρ ≤ B) (hv : a.eval ρ < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .u32OfNat a) ρ ≤ B + 10000 ∧
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .pu32OfNat a) ρ ≤ B + 10000 := by
  have := bits_lt_256_of_lt_two_pow_192 hv
  refine ⟨exprWork_pureOp_le ℓ w .u32OfNat rfl a ρ ha ?_, exprWork_pureOp_le ℓ w .pu32OfNat rfl a ρ ha ?_⟩
  all_goals op_io_omega

private theorem op_work_pu32Eq (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod PU32 PU32))
    (ρ : Env Γ) {B : ℕ} (ha : exprWork (e2eOpWeight ℓ w) a ρ ≤ B) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .pu32Eq a) ρ ≤ B + 10000 :=
  exprWork_pureOp_le ℓ w .pu32Eq rfl a ρ ha (by op_io_omega)

private theorem op_work_pbytesEq (hw64 : 64 ≤ w) (m₁ m₂ : ℕ+)
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (PB m₁) (PB m₂)))
    (ρ : Env Γ) (ha : OpFreeExpr a = true) (hlen : (a.eval ρ).1.length ≤ 15000) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.pbytesEq m₁ m₂) a) ρ ≤ 1600 * (m₁ + m₂) + 376000 := by
  change exprWork (e2eOpWeight ℓ w) a ρ + e2eOpWeight ℓ w (.inl (.pbytesEq m₁ m₂)) (a.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_opFree _ a ρ ha, Nat.zero_add]
  have h2 : min (a.eval ρ).1.length (a.eval ρ).2.length / w ≤ 15000 / 64 :=
    (Nat.div_le_div_right ((Nat.min_le_left _ _).trans hlen)).trans (Nat.div_le_div_left hw64 (by norm_num))
  change 1600 * (m₁ + m₂) + 1600 * (min (a.eval ρ).1.length (a.eval ρ).2.length / w + 1) ≤ _
  omega

private theorem op_work_bytesLen (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32))
    (ρ : Env Γ) (he : OpFreeExpr e = true) (hfit : (e.eval ρ).length < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.bytesLen 32) e) ρ ≤ 50 * (e.eval ρ).length + 30000 := by
  rw [exprWork_pureOp_opFree_eq ℓ w (.bytesLen 32) rfl e ρ he]
  have hB32 : bits (32 : ℕ+) = 6 := by decide
  have hb := bits_lt_256_of_lt_two_pow_192 hfit
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
    Ty.io, e2eSig, E2ESort.io]
  rw [hB32, show ((32 : ℕ+) : ℕ) = 32 from rfl]
  omega

private theorem op_work_bytesDrop (m : ℕ+) (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod .nat (B m)))
    (ρ : Env Γ) {B₀ L : ℕ} (he : exprWork (e2eOpWeight ℓ w) e ρ ≤ B₀)
    (hk : (e.eval ρ).1 < 2 ^ 192) (hl : (e.eval ρ).2.length ≤ L) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.bytesDrop m) e) ρ ≤
      B₀ + (1600 * (m : ℕ) + 100 * L + 12800) := by
  refine exprWork_pureOp_le ℓ w (.bytesDrop m) rfl e ρ he ?_
  have := bits_lt_256_of_lt_two_pow_192 hk
  have : ((e.eval ρ).2.drop (e.eval ρ).1).length ≤ L := List.length_drop.le.trans (by omega)
  op_io_omega

private theorem op_work_bytesTakeK (m k : ℕ+) (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B m))
    (ρ : Env Γ) {B₀ L : ℕ} (he : exprWork (e2eOpWeight ℓ w) e ρ ≤ B₀) (hl : (e.eval ρ).length ≤ L) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.bytesTakeK m k) e) ρ ≤
      B₀ + (1600 * ((m : ℕ) + (k : ℕ)) + 50 * L + 50 * (k : ℕ) + 6400) := by
  refine exprWork_pureOp_le ℓ w (.bytesTakeK m k) rfl e ρ he ?_
  have : ((e.eval ρ).take (k : ℕ)).length ≤ (k : ℕ) := List.length_take_le _ _
  op_io_omega

private theorem op_work_bytesCat (a b : ℕ+) (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (B a) (B b)))
    (ρ : Env Γ) {B₀ L₁ L₂ : ℕ} (he : exprWork (e2eOpWeight ℓ w) e ρ ≤ B₀)
    (hl1 : (e.eval ρ).1.length ≤ L₁) (hl2 : (e.eval ρ).2.length ≤ L₂) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.bytesCat a b) e) ρ ≤
      B₀ + (1600 * ((a : ℕ) + (b : ℕ)) + 100 * (L₁ + L₂) + 12800) := by
  refine exprWork_pureOp_le ℓ w (.bytesCat a b) rfl e ρ he ?_
  have : ((e.eval ρ).1 ++ (e.eval ρ).2).length ≤ L₁ + L₂ := by
    rw [List.length_append]
    omega
  op_io_omega

private theorem exprWork_shiftPu32_le (up : Bool) (x : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ PU32)
    (ρ : Env Γ) (hx : OpFreeExpr x = true) :
    exprWork (e2eOpWeight ℓ w) (cond up (shiftPu32UpExpr x) (shiftPu32DownExpr x)) ρ ≤ 25000 := by
  cases up
  all_goals
    dsimp only [cond, shiftPu32DownExpr, shiftPu32UpExpr]
    rw [exprWork_pureOp_eq ℓ w .u32ToPu32 rfl, exprWork_pureOp_eq ℓ w _ rfl]
    dsimp only [exprWork]
    rw [exprWork_pureOp_opFree_eq ℓ w .pu32ToU32 rfl _ _ hx,
      exprWork_pureOp_opFree_eq ℓ w (.u32Lit 1#32) rfl _ _ rfl]
    op_io_omega

private theorem exprWork_shiftBundle_le (up : Bool) (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ bundleT)
    (ρ : Env Γ) (hb : OpFreeExpr b = true) :
    exprWork (e2eOpWeight ℓ w) (cond up (shiftBundleUpExpr b) (shiftBundleDownExpr b)) ρ ≤ 80000 := by
  have hP := fun {Γ'} x ρ' hx => exprWork_shiftPu32_le ℓ w up (Γ := Γ') x ρ' hx
  have h0 := ew0 (wF := e2eOpWeight ℓ w) b ρ hb
  cases up
  all_goals
    dsimp only [cond, shiftBundleDownExpr, shiftBundleUpExpr, Expr.v0, exprWork] at hP ⊢
    have h1 := hP (Expr.fst (.snd (.var .zero))) (.cons (b.eval ρ) ρ) rfl
    have h2 := hP (Expr.fst (.snd (.snd (.snd (.snd (.snd (.var .zero))))))) (.cons (b.eval ρ) ρ) rfl
    dsimp only [Expr.eval, env_get_zero, env_get_succ]
    cases (b.eval ρ).2.2.2.2.1 with
    | none =>
      dsimp only [Option.elim]
      omega
    | some x =>
      dsimp only [Option.elim, Expr.v0, exprWork]
      have := hP (.fst (.var .zero)) (.cons x (.cons (b.eval ρ) ρ)) rfl
      omega

private theorem exprWork_shiftHdr_le (up : Bool) (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ hdrT)
    (ρ : Env Γ) (hh : OpFreeExpr h = true) :
    exprWork (e2eOpWeight ℓ w) (cond up (shiftHdrUpExpr h) (shiftHdrDownExpr h)) ρ ≤ 80000 := by
  have hP := fun {Γ'} x ρ' hx => exprWork_shiftPu32_le ℓ w up (Γ := Γ') x ρ' hx
  have h0 := ew0 (wF := e2eOpWeight ℓ w) h ρ hh
  cases up
  all_goals
    dsimp only [cond, shiftHdrDownExpr, shiftHdrUpExpr, Expr.v0, exprWork] at hP ⊢
    have h1 := hP (Expr.fst (.snd (.snd (.var .zero)))) (.cons (h.eval ρ) ρ) rfl
    have h2 := hP (Expr.fst (.snd (.snd (.snd (.snd (.var .zero)))))) (.cons (h.eval ρ) ρ) rfl
    dsimp only [Expr.eval, env_get_zero, env_get_succ]
    cases (h.eval ρ).2.2.2.1 with
    | none =>
      dsimp only [Option.elim]
      omega
    | some x =>
      dsimp only [Option.elim, Expr.v0]
      have := hP (.var .zero) (.cons x (.cons (h.eval ρ) ρ)) rfl
      omega

end OpWork

section TranslateWorkWalk
attribute [local irreducible] exprWork

private theorem exprWork_translateKeyIndQDownExpr_le {S : Setup} (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (ρ : Env Γ) (hkq : OpFreeExpr kq = true) :
    exprWork (e2eOpWeight ℓ w) (translateKeyIndQDownExpr kq) ρ ≤ 80000 := by
  unfold translateKeyIndQDownExpr
  refine exprWork_caseSum0_le (ew0 kq ρ hkq) (fun _ _ => (ew0 _ _ rfl).trans (Nat.zero_le _)) fun _ _ => ?_
  repeat' (first
    | refine exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => ?_) (fun _ _ => ?_)
    | refine exprWork_inl_le ?_
    | refine exprWork_inr_le ?_
    | exact exprWork_pair0_le (ew0 _ _ rfl) (exprWork_pair0_le (ew0 _ _ rfl)
        (exprWork_shiftBundle_le ℓ w false _ _ rfl))
    | exact exprWork_pair0_le (ew0 _ _ rfl) (exprWork_pair0_le (ew0 _ _ rfl) (exprWork_pair0_le (ew0 _ _ rfl)
        (exprWork_shiftHdr_le ℓ w false _ _ rfl)))
    | exact (ew0 _ _ rfl).trans (Nat.zero_le _))

end TranslateWorkWalk

private theorem eval_byte1ToNatE_lt_256 {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 1)) (ρ : Env Γ) :
    ((byte1ToNatE e).eval ρ : ℕ) < 256 := by
  unfold byte1ToNatE
  dsimp only [Expr.eval, Expr.v0, env_get_zero, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, e2ePureOps,
    E2EPureOp.eval]
  split
  · exact Nat.zero_lt_succ 255
  · rename_i x hx
    split at hx
    · exact Option.some.inj hx ▸ ‹CryptoVerification.LibsignalSpqrV1.MsgPreamble›.version.isLt
    · cases hx

section KeygenExprWork
variable (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}

private theorem exprWork_byte1ToNatE_le (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 1))
    (ρ : Env Γ) {B : ℕ} (he : exprWork (e2eOpWeight ℓ w) e ρ ≤ B) (hlen : (e.eval ρ).length ≤ 1) :
    exprWork (e2eOpWeight ℓ w) (byte1ToNatE e) ρ ≤ B + 200000 := by
  have hCatLen : (e.eval ρ ++ [1#8, 0#8]).length ≤ 3 := by
    rw [List.length_append]
    exact Nat.add_le_add_right hlen 2
  unfold byte1ToNatE
  have hLit : exprWork (e2eOpWeight ℓ w)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesLit 2 [1#8, 0#8]) .unit) ρ ≤ 15000 := by
    rw [exprWork_pureOp_opFree_eq ℓ w (.bytesLit 2 [1#8, 0#8]) rfl .unit ρ rfl]
    have : ([1#8, 0#8] : Bytes).length = 2 := rfl
    op_io_omega
  have hCat := op_work_bytesCat ℓ w 1 2 (.pair e (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit)) ρ
    (L₁ := 1) (L₂ := 2) (Nat.add_le_add he hLit) hlen (show ([1#8, 0#8] : Bytes).length ≤ 2 by decide)
  have hWid : exprWork (e2eOpWeight ℓ w) (adapterPureOp (.bytesWiden 3 29) _) ρ ≤ B + 110000 :=
    (exprWork_pureOp_le ℓ w (.bytesWiden 3 29) rfl _ ρ hCat (B₂ := 70000) (by
      change 1600 * (e2ePureOps ℓ).cost (.bytesWiden 3 29) +
        1600 * (e2ePureOps ℓ).ioW (.bytesWiden 3 29) (e.eval ρ ++ [1#8, 0#8]) ≤ 70000
      op_io_omega)).trans (by
      simp only [PNat.val_ofNat]
      omega)
  refine (exprWork_caseOpt_le (B₀ := B + 150000) (B := 25000)
    ((exprWork_pureOp_le ℓ w .spqrParsePreamble rfl _ ρ hWid (B₂ := 40000) ?_).trans (by omega))
    (Nat.zero_le _) fun v => ?_).trans (by omega)
  · have hcod : ((e2ePureOps ℓ).cod .spqrParsePreamble).io
        ((e2ePureOps ℓ).eval .spqrParsePreamble (e.eval ρ ++ [1#8, 0#8])) ≤ 12 := by
      dsimp only [e2ePureOps, E2EPureOp.eval]
      cases msgPreamble (e.eval ρ ++ [1#8, 0#8]) with
      | error _ =>
        change (1 : ℕ) ≤ 12
        decide
      | ok p =>
        change 1 + (1 + 1 + (1 + 1 + (1 + 1 + ((p.remaining.take _).length + 31) / 32 + 1))) ≤ 12
        have := (List.length_take_le (e.eval ρ ++ [1#8, 0#8]).length p.remaining).trans hCatLen
        omega
    change 1600 * 4 + 1600 * ((((e.eval ρ ++ [1#8, 0#8]).length + 31) / 32 + 1) +
      ((e2ePureOps ℓ).cod .spqrParsePreamble).io ((e2ePureOps ℓ).eval .spqrParsePreamble (e.eval ρ ++ [1#8, 0#8]))) ≤ _
    omega
  · rw [exprWork_pureOp_opFree_eq ℓ w .u8ToNat rfl _ _ rfl]
    have := bits_lt_256_of_lt_two_pow_192 (lt_trans v.1.isLt (by norm_num))
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]
    op_io_omega

private theorem exprWork_byteAt32ToNatExpr_le (bs : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32))
    (k : ℕ) (ρ : Env Γ) (hbs : OpFreeExpr bs = true) (hk : k < 2 ^ 192) (hlen : (bs.eval ρ).length ≤ 15000) :
    exprWork (e2eOpWeight ℓ w) (byteAt32ToNatExpr bs k) ρ ≤ 2700000 := by
  unfold byteAt32ToNatExpr
  have wDrop := op_work_bytesDrop ℓ w 32 (.pair (.nat k) bs) ρ (L := 15000)
    (ew0 _ ρ (Bool.and_eq_true_iff.2 ⟨rfl, hbs⟩)) hk hlen
  have wTake := op_work_bytesTakeK ℓ w 32 1 _ ρ (L := 15000) wDrop (List.length_drop.le.trans (by omega))
  exact (exprWork_byte1ToNatE_le ℓ w _ ρ wTake (List.length_take_le _ _)).trans (by
    simp only [PNat.val_ofNat]
    omega)

private theorem exprWork_natToByte1Expr_le (n : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (ρ : Env Γ)
    {B : ℕ} (hn : exprWork (e2eOpWeight ℓ w) n ρ ≤ B) (hv : n.eval ρ < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (natToByte1Expr n) ρ ≤ B + 60000 := by
  unfold natToByte1Expr
  have hBeLen : (toBEBytes 4
      ((adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .u32OfNat n).eval ρ)).length = 4 := by
    simp [toBEBytes]
  have wBe : exprWork (e2eOpWeight ℓ w) (adapterPureOp .u32BeBytes _) ρ ≤ B + 22000 :=
    (exprWork_pureOp_le ℓ w .u32BeBytes rfl _ ρ (op_work_ofNat32 ℓ w n ρ hn hv).1 (B₂ := 12000)
      (by op_io_omega)).trans (by omega)
  have wDrop := op_work_bytesDrop ℓ w 4 (.pair (.nat 3) (adapterPureOp .u32BeBytes (adapterPureOp .u32OfNat n))) ρ
    (L := 4) (Nat.add_le_add (ew0 (.nat 3) ρ rfl) wBe) (show (3 : ℕ) < 2 ^ 192 by norm_num) (le_of_eq hBeLen)
  exact (op_work_bytesTakeK ℓ w 4 1 _ ρ (L := 4) wDrop
    ((List.length_drop.le.trans (Nat.sub_le _ _)).trans (le_of_eq hBeLen))).trans (by
      simp only [PNat.val_ofNat]
      omega)

private theorem exprWork_bv256LowU32Expr_le (r : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ BV256) (ρ : Env Γ)
    (hr : OpFreeExpr r = true) :
    exprWork (e2eOpWeight ℓ w) (bv256LowU32Expr r) ρ ≤ 11000000 := by
  unfold bv256LowU32Expr
  have wToB : exprWork (e2eOpWeight ℓ w)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .bv256ToBytes32 r) ρ ≤ 60000 := by
    rw [exprWork_pureOp_opFree_eq ℓ w .bv256ToBytes32 rfl r ρ hr]
    have hBsLen : (keyToBytes32 (r.eval ρ)).length = 32 := by simp [keyToBytes32]
    op_io_omega
  refine (Nat.add_le_add wToB (d := 10940000) ?_).trans (by omega)
  let ρ₁ := Env.cons (t := B 32) (keyToBytes32 (r.eval ρ)) ρ
  have wk := fun k (hk : k < 2 ^ 192) => exprWork_byteAt32ToNatExpr_le ℓ w .v0 k ρ₁ rfl hk (by
    dsimp only [ρ₁, Expr.eval, Expr.v0, env_get_zero]
    simp [keyToBytes32])
  have hlt := fun k => (eval_byte1ToNatE_lt_256 _ ρ₁ :
    (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 k).eval ρ₁ < 256)
  have hArith : ∀ a b c d : ℕ, a < 256 → b < 256 → c < 256 → d < 256 →
      a + 256 * (b + 256 * (c + 256 * d)) < 2 ^ 192 :=
    fun _ _ _ _ _ _ _ _ => lt_of_lt_of_le (show _ < 4294967296 by omega) (by norm_num)
  refine ((op_work_ofNat32 ℓ w _ ρ₁ (B := 10800000) ?_ ?_).1).trans (by omega)
  · have := wk 0 (by norm_num)
    have := wk 1 (by norm_num)
    have := wk 2 (by norm_num)
    have := wk 3 (by norm_num)
    dsimp only [exprWork]
    omega
  · exact hArith _ _ _ _ (hlt 0) (hlt 1) (hlt 2) (hlt 3)

private theorem exprWork_clampScalar25519Expr_le (sk : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (PB 32))
    (ρ : Env Γ) (hsk : OpFreeExpr sk = true) (hlen : (sk.eval ρ).length ≤ 15000) :
    exprWork (e2eOpWeight ℓ w) (clampScalar25519Expr sk) ρ ≤ 11000000 := by
  unfold clampScalar25519Expr
  refine (Nat.add_le_add (ew0 sk ρ hsk) (d := 11000000) ?_).trans (by omega)
  let ρ₁ := Env.cons (t := PB 32) (sk.eval ρ) ρ
  let bsV : Bytes := ofU8 (sk.eval ρ)
  let ρ₂ := Env.cons (t := B 32) bsV ρ₁
  have hBsLen : bsV.length ≤ 15000 := (show (ofU8 (sk.eval ρ)).length = (sk.eval ρ).length by simp [ofU8]).le.trans hlen
  have wP2B : exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT :=
    x25519EncT) (.pbytesToBytes 32) .v0) ρ₁ ≤ 1600000 := by
    rw [exprWork_pureOp_opFree_eq ℓ w (.pbytesToBytes 32) rfl .v0 ρ₁ rfl]
    have : (ofU8 (sk.eval ρ)).length ≤ 15000 := hBsLen
    dsimp only [ρ₁, Expr.eval, Expr.v0, env_get_zero]
    op_io_omega
  refine (Nat.add_le_add wP2B (d := 9400000) ?_).trans (by omega)
  have wCond : exprWork (e2eOpWeight ℓ w) (.eqN (adapterPureOp (.bytesLen 32) .v0) (.nat 32)) ρ₂ ≤ 800000 := by
    have := op_work_bytesLen ℓ w .v0 ρ₂ rfl (lt_of_le_of_lt hBsLen (by norm_num))
    dsimp only [ρ₂, exprWork, Expr.eval, Expr.v0, env_get_zero, env_get_succ] at this ⊢
    omega
  refine (exprWork_ite_le (B := 8600000) wCond ?_ (Nat.zero_le _)).trans (by omega)
  have wB0 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 0 ρ₂ rfl (by norm_num) hBsLen
  have wB31 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 31 ρ₂ rfl (by norm_num) hBsLen
  have hm0 : ((byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0).eval ρ₂ : ℕ) < 256 :=
    eval_byte1ToNatE_lt_256 _ ρ₂
  let eLo : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 1) :=
    natToByte1Expr (.mulK 8 (.divK 8 (byteAt32ToNatExpr .v0 0)))
  let eMid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 30) :=
    adapterPureOp (.bytesTakeK 32 30) (adapterPureOp (.bytesDrop 32) (.pair (.nat 1) .v0))
  let eHi : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 1) :=
    natToByte1Expr (.add (.modK 64 (byteAt32ToNatExpr .v0 31)) (.nat 64))
  have wLo : exprWork (e2eOpWeight ℓ w) eLo ρ₂ ≤ 2760000 :=
    exprWork_natToByte1Expr_le ℓ w _ ρ₂ (by simpa only [exprWork] using wB0)
      (lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.mul_div_le _ 8) hm0) (by norm_num))
  have wMid := op_work_bytesTakeK ℓ w 32 30 _ ρ₂ (L := 15000)
    (op_work_bytesDrop ℓ w 32 (.pair (.nat 1) .v0) ρ₂ (L := 15000) (ew0 _ ρ₂ rfl)
      (show (1 : ℕ) < 2 ^ 192 by norm_num) hBsLen)
    ((List.length_drop.le.trans (Nat.sub_le _ _)).trans hBsLen)
  have wHi : exprWork (e2eOpWeight ℓ w) eHi ρ₂ ≤ 2760000 :=
    exprWork_natToByte1Expr_le ℓ w _ ρ₂ (by
      change exprWork (e2eOpWeight ℓ w) (byteAt32ToNatExpr .v0 31) ρ₂ + 0 ≤ 2700000
      omega) (lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mod_lt _ (by decide)) 64) (by norm_num))
  have h1 : (eLo.eval ρ₂).length ≤ 1 := List.length_take_le _ _
  have h2 : (eMid.eval ρ₂).length ≤ 30 := List.length_take_le _ _
  have h3 : (eHi.eval ρ₂).length ≤ 1 := List.length_take_le _ _
  have wCat2 := op_work_bytesCat ℓ w 31 1 (.pair (adapterPureOp (.bytesCat 1 30) (.pair eLo eMid)) eHi) ρ₂
    (L₁ := 31) (L₂ := 1) (Nat.add_le_add (op_work_bytesCat ℓ w 1 30 (.pair eLo eMid) ρ₂ (L₁ := 1) (L₂ := 30)
      (Nat.add_le_add wLo wMid) h1 h2) wHi) (by
        change (eLo.eval ρ₂ ++ eMid.eval ρ₂).length ≤ 31
        rw [List.length_append]
        omega) h3
  have hB2P : ∀ (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 32)) {B₀ : ℕ},
      exprWork (e2eOpWeight ℓ w) a ρ₂ ≤ B₀ → (a.eval ρ₂).length ≤ 32 →
      exprWork (e2eOpWeight ℓ w) (adapterPureOp (.bytesToPbytes 32) a) ρ₂ ≤ B₀ + 440000 := fun a _ ha hlenA =>
    exprWork_pureOp_le ℓ w (.bytesToPbytes 32) rfl a ρ₂ ha (by
      have htu : (toU8 (a.eval ρ₂)).length = (a.eval ρ₂).length := by simp [toU8]
      op_io_omega)
  exact (hB2P _ wCat2 (by
    change ((eLo.eval ρ₂ ++ eMid.eval ρ₂) ++ eHi.eval ρ₂).length ≤ 32
    rw [List.length_append, List.length_append]
    omega)).trans (by
      simp only [PNat.val_ofNat]
      omega)

private theorem exprWork_translateKeyIndRUpExpr_le (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT)
    (ρ : Env Γ) (hkr : OpFreeExpr kr = true)
    (hLen : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) (kr.eval ρ))).length ≤ 2 ^ 17) :
    exprWork (e2eOpWeight ℓ w) (translateKeyIndRUpExpr kr) ρ ≤ 23000000 := by
  obtain ⟨_, _, hCorr, _, _, hSpk⟩ := keyIndRdec_bytes_le_15000_keygen (kr.eval ρ) hLen
  have hZ : ∀ {Γ' t} (e' : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t) (ρ' : Env Γ'),
      OpFreeExpr e' = true → exprWork (e2eOpWeight ℓ w) e' ρ' ≤ 23000000 :=
    fun e' ρ' h => (ew0 e' ρ' h).trans (Nat.zero_le _)
  unfold translateKeyIndRUpExpr
  refine exprWork_caseSum0_le (ew0 kr ρ hkr) (fun _ _ => hZ _ _ rfl) fun _ h1 =>
    exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => hZ _ _ rfl) fun _ h2 =>
    exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => hZ _ _ rfl) fun _ h3 =>
    exprWork_caseSum0_le (ew0 _ _ rfl) (fun p h4 => ?_) fun _ h4 =>
    exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => (exprWork_shiftBundle_le ℓ w true .v0 _ rfl).trans (by decide))
      fun _ h5 =>
    exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => (exprWork_shiftHdr_le ℓ w true .v0 _ rfl).trans (by decide))
      fun _ h6 =>
    exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ =>
      (Nat.add_le_add (ew0 _ _ rfl) (exprWork_shiftHdr_le ℓ w true (.snd .v0) _ rfl)).trans (by decide)) fun _ h7 =>
    exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => hZ _ _ rfl) fun _ h8 =>
    exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => hZ _ _ rfl) fun _ h9 =>
    exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => hZ _ _ rfl) fun sk h10 => ?_
  · dsimp only [Expr.eval, Expr.v0, env_get_zero] at h2 h3 h4
    obtain ⟨ha, hb⟩ := hCorr p.1 p.2 (by rw [h1, h2, h3, h4])
    exact (Nat.add_le_add
      (exprWork_clampScalar25519Expr_le ℓ w (.fst .v0) _ rfl
        (by simpa only [Expr.eval, Expr.v0, env_get_zero] using ha))
      (exprWork_clampScalar25519Expr_le ℓ w (.snd .v0) _ rfl (by
        simpa only [Expr.eval, Expr.v0, env_get_zero] using hb))).trans (by decide)
  · dsimp only [Expr.eval, Expr.v0, env_get_zero] at h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact (exprWork_clampScalar25519Expr_le ℓ w .v0 _ rfl (by
      simpa only [Expr.eval, Expr.v0, env_get_zero] using
        hSpk sk (by rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]))).trans (by decide)

end KeygenExprWork

private theorem exprWork_sidEqExpr_le {S : Setup} (ℓ w : ℕ) (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S))
    (ρ : Env Γ) (hs₁ : OpFreeExpr s₁ = true) (hs₂ : OpFreeExpr s₂ = true) :
    exprWork (e2eOpWeight ℓ w) (sidEqExpr s₁ s₂) ρ ≤ 30000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  unfold sidEqExpr
  refine (Nat.add_le_add (Nat.add_le_add (ew0 s₁ ρ hs₁) (ew0 s₂ ρ hs₂)) (d := 30000) ?_).trans (by omega)
  repeat (first
    | refine exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => ?_) (fun _ _ => ?_)
    | exact (ew0 (.bool false) _ rfl).trans (Nat.zero_le _)
    | exact (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (op_work_finEq ℓ w hSOpk _ _ rfl)).trans (by omega)
    | exact (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (op_work_finEq ℓ w hSNo _ _ rfl)).trans (by omega)
    | exact (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (Nat.add_le_add (op_work_finEq ℓ w hRecv _ _ rfl)
        (op_work_finEq ℓ w hOpk _ _ rfl))).trans (by omega)
    | exact (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (Nat.add_le_add (op_work_finEq ℓ w hRecv _ _ rfl)
        (op_work_finEq ℓ w hNoOpk _ _ rfl))).trans (by omega))

private theorem exprWork_initRegIdExpr_le {S : Setup} (ℓ w : ℕ) (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S))
    (ρ : Env Γ) (hs : OpFreeExpr s = true) :
    exprWork (e2eOpWeight ℓ w) (initRegIdExpr s) ρ ≤ 25000 := by
  have hId := hS.1
  have hFst : ∀ {Γ' : List (Ty (e2eSig ℓ))} {u : Ty (e2eSig ℓ)} {ρ' : Env (.prod (FinT S.N_id) u :: Γ')},
      exprWork (e2eOpWeight ℓ w) (adapterPureOp .u32OfNat (adapterPureOp (.finVal S.N_id) (.fst .v0))) ρ' ≤ 25000 := by
    intro Γ' u ρ'
    refine ((op_work_ofNat32 ℓ w _ ρ' (op_work_finVal ℓ w hId (.fst .v0) ρ' rfl) ?_).1).trans (by omega)
    exact lt_of_lt_of_le (ρ'.get .zero).1.isLt (hId.trans (by norm_num))
  unfold initRegIdExpr
  refine exprWork_caseSum0_le (ew0 s ρ hs) (fun _ _ => hFst) fun y _ =>
    exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => hFst) fun w0 _ => by
      rw [exprWork_pureOp_opFree_eq ℓ w (.u32Lit 0#32) rfl .unit (.cons w0 (.cons y ρ)) rfl]
      op_io_omega

private theorem cliAdapterHop1KeygenHandle_cost_ge (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    10 * M_send_on S b + 3200 * M_spk_on S b + 64 * M_id_on S b + 96 * M_opk_on S b ≤
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost := by
  have hStep : ∀ {a₁ a₂ c d e : ℕ}, a₁ ≤ c → a₂ ≤ e → a₁ + a₂ ≤ c + max d e + 1 :=
    fun {_ _ _ d e} h1 h2 => le_trans (Nat.add_le_add h1 (le_trans h2 (le_max_right d e))) (Nat.le_add_right _ 1)
  have hFind : ∀ {k M a c : ℕ}, k ≤ c + 1 → k * M ≤ a + M * (c + 1) + 1 := fun {k M _ _} hk => by
    rw [Nat.mul_comm k M]
    exact le_trans (Nat.mul_le_mul_left M hk) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))
  let gpE := guardPromoteKeygenExpr S b (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
    (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S),
      cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd .v4)) .v2
  have h1 : 10 * M_send_on S b + 3200 * M_spk_on S b + 64 * M_id_on S b + 96 * M_opk_on S b ≤ gpE.cost := by
    dsimp only [gpE, guardPromoteKeygenExpr]
    refine le_trans ?_ (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))
    rw [Nat.add_assoc (10 * M_send_on S b), Nat.add_assoc (10 * M_send_on S b), Nat.add_assoc (3200 * M_spk_on S b)]
    refine hStep (hFind (by
        dsimp only [sidEqExpr, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, cost_adapterPureOp, E2EPureOp.cost]
        omega))
      (hStep (hFind (by
        dsimp only [Expr.cost, Expr.v0, Expr.v1, cost_adapterPureOp, E2EPureOp.cost, PNat.val_ofNat]
        decide))
      (hStep (hFind (by
        dsimp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2, cost_adapterPureOp, E2EPureOp.cost, PNat.val_ofNat]
        decide))
        (le_trans (hFind (by
            dsimp only [Expr.cost, Expr.v0, Expr.v1, Expr.v3, cost_adapterPureOp, E2EPureOp.cost, PNat.val_ofNat]
            decide))
          (le_trans (le_max_right _ _) (le_trans (Nat.le_add_left _ _)
            (le_trans (Nat.le_add_right _ 1) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1))))))))
  exact h1.trans ((show gpE.cost ≤ (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT).cost by
      dsimp only [gpE]
      unfold cliAdapterKiOrCtlArmHop1Keygen
      change _ ≤ _ + max _ (_ + (_ + max _ (_ + max _ _ + 1) + 1) + 1) + 1
      omega).trans (by
      change _ ≤ (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).cost
      unfold cliAdapterHop1KeygenHandle
      change _ ≤ _ + max _ _ + 1
      omega))

private theorem exprWork_guardPromoteKeygenExpr_le (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S))
    (ρ : Env Γ) (hdrv : OpFreeExpr drv = true) (hsid : OpFreeExpr sid = true)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) (drv.eval ρ)) :
    exprWork (e2eOpWeight ℓ w) (guardPromoteKeygenExpr S b drv sid) ρ ≤
      16000 * (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost + 200000 := by
  have hw64 := hwWin.1
  have ⟨hId, hRecv, hOpk, _, _, _⟩ := hS
  have hCostGe := cliAdapterHop1KeygenHandle_cost_ge S ℓ b qStart
  suffices hRaw : exprWork (e2eOpWeight ℓ w) (guardPromoteKeygenExpr S b drv sid) ρ ≤
      30000 * M_send_on S b + 6000000 * M_spk_on S b + 520000 * M_id_on S b + 650000 * M_opk_on S b + 200000 by
    linarith
  have hCF : ∀ {Γ' : List (Ty (e2eSig ℓ))} {u t : Ty (e2eSig ℓ)} {K c B : ℕ}
      {l : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' (.list u)} {q : Expr _ (u :: Γ') .bool}
      {n : Expr _ Γ' t} {s : Expr _ (u :: Γ') t} {ρ' : Env Γ'},
      OpFreeExpr l = true → (∀ x ∈ (l.eval ρ').take K, exprWork (e2eOpWeight ℓ w) q (.cons x ρ') ≤ c) →
      exprWork (e2eOpWeight ℓ w) n ρ' ≤ B → (∀ v, exprWork (e2eOpWeight ℓ w) s (.cons v ρ') ≤ B) →
      exprWork (e2eOpWeight ℓ w) (.caseOpt (.findB K l q) n s) ρ' ≤ c * K + B :=
    fun hl hq hn hs =>
      (exprWork_caseOpt_le (Nat.add_le_add (ew0 _ _ hl) (loopX_le_mul_on _ _ _ _ hq)) hn hs).trans (by
        rw [Nat.zero_add, Nat.mul_comm])
  have hFinPu32 : ∀ {Γ' : List (Ty (e2eSig ℓ))} {m : ℕ} (hm : m ≤ 2 ^ 32)
      (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' (FinT m)) (ρ' : Env Γ'), OpFreeExpr a = true →
      exprWork (e2eOpWeight ℓ w) (adapterPureOp .pu32OfNat (adapterPureOp (.finVal m) a)) ρ' ≤ 20000 :=
    fun hm a ρ' ha => (op_work_ofNat32 ℓ w _ ρ' (op_work_finVal ℓ w hm a ρ' ha)
      (lt_of_lt_of_le (a.eval ρ').isLt (hm.trans (by norm_num)))).2
  unfold guardPromoteKeygenExpr
  refine (Nat.add_le_add (Nat.add_le_add (ew0 drv ρ hdrv) (ew0 sid ρ hsid))
    (d := 30000 * M_send_on S b + 6000000 * M_spk_on S b + 520000 * M_id_on S b + 650000 * M_opk_on S b + 200000)
    ?_).trans (by omega)
  refine (hCF rfl (c := 30000)
      (B := 6000000 * M_spk_on S b + 520000 * M_id_on S b + 650000 * M_opk_on S b + 200000)
      (fun _ _ => exprWork_sidEqExpr_le ℓ w hS _ _ _ rfl rfl) (Nat.zero_le _)
    fun sbh => (hCF rfl (c := 6000000)
        (B := 520000 * M_id_on S b + 650000 * M_opk_on S b + 200000) (fun be hbe => ?_) (Nat.zero_le _)
      fun ujSpk => (hCF rfl (c := 500000)
          (B := 20000 * M_id_on S b + 650000 * M_opk_on S b + 200000) (fun pe hpe => ?_) (Nat.zero_le _)
        fun prinEntry => ?_).trans (by omega)).trans (by omega)).trans (by omega)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hbe
    obtain ⟨hbe1, hbe2⟩ := hDrvBytes.2.1 be (List.mem_of_mem_take hbe)
    have j2 := hFinPu32 hRecv (.snd (.fst .v0)) (.cons be (.cons sbh (.cons ((Expr.pair drv sid).eval ρ) ρ))) rfl
    refine (Nat.add_le_add
      (op_work_pbytesEq ℓ w hw64 32 32 _ _ rfl (by simpa only [Expr.eval, Expr.v0, Expr.v1, Env.get] using hbe1))
      (Nat.add_le_add
        (op_work_pbytesEq ℓ w hw64 1568 1568 _ _ rfl (by simpa only [Expr.eval, Expr.v0, Expr.v1, Env.get] using hbe2))
        (Nat.add_le_add (op_work_pu32Eq ℓ w _ _ (Nat.add_le_add (ew0 _ _ rfl) j2))
          (op_work_pu32Eq ℓ w _ _ (Nat.add_le_add (ew0 _ _ rfl) j2))))).trans ?_
    simp only [PNat.val_ofNat]
    linarith
  · dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hpe
    refine (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (op_work_pbytesEq ℓ w hw64 32 32 _ _ rfl
      (by simpa only [Expr.eval, Expr.v0, Expr.v2, Env.get] using hDrvBytes.1 pe (List.mem_of_mem_take hpe)))).trans ?_
    simp only [PNat.val_ofNat]
    linarith
  · refine (exprWork_ite_le (B₀ := 650000 * M_opk_on S b) (B := 20000 * M_id_on S b + 200000)
      ((exprWork_caseOpt_le (B₀ := 0) (B := M_opk_on S b * 650000) (ew0 _ _ rfl) (Nat.zero_le _) fun opkPair =>
        (exprWork_anyB_le (ew0 _ _ rfl) (c := 650000) fun oe hoe => ?_).trans (by omega)).trans (by linarith))
      ?_ (Nat.zero_le _)).trans (by linarith)
    · dsimp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ] at hoe
      have hoeB := hDrvBytes.2.2.1 oe (List.mem_of_mem_take hoe)
      let ρ_oe := Env.cons oe
        (.cons opkPair (.cons prinEntry (.cons ujSpk (.cons sbh (.cons ((Expr.pair drv sid).eval ρ) ρ)))))
      have o3 : exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT)
          .pu32ToNat (.fst .v1)) ρ_oe ≤ 60000 := by
        rw [exprWork_pureOp_opFree_eq ℓ w .pu32ToNat rfl (.fst .v1) ρ_oe rfl]
        have : bits (UInt32.toNat opkPair.1) / 256 = 0 :=
          bits_lt_256_of_lt_two_pow_192 (lt_trans opkPair.1.toBitVec.isLt (by norm_num))
        dsimp only [ρ_oe, Expr.eval, Expr.v1, env_get_zero, env_get_succ]
        op_io_omega
      refine (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (Nat.add_le_add (op_work_finEq ℓ w hRecv _ _ rfl)
        (Nat.add_le_add (op_work_pu32Eq ℓ w _ ρ_oe (Nat.add_le_add
          (hFinPu32 hOpk (.snd (.snd (.fst .v0))) ρ_oe rfl) (ew0 _ _ rfl)))
          (Nat.add_le_add (Nat.add_le_add (op_work_finVal ℓ w hOpk (.snd (.snd (.fst .v0))) ρ_oe rfl) o3)
            (op_work_pbytesEq ℓ w hw64 32 32 _ ρ_oe rfl
              (by simpa only [ρ_oe, Expr.eval, Expr.v0, Expr.v1, Env.get] using hoeB)))))).trans ?_
      simp only [PNat.val_ofNat]
      linarith
    · let ρ_p := Env.cons prinEntry (.cons ujSpk (.cons sbh (.cons ((Expr.pair drv sid).eval ρ) ρ)))
      have wOrig := exprWork_initRegIdExpr_le ℓ w hS (.snd .v3) ρ_p rfl
      have wRand := (exprWork_caseOpt_le (B₀ := 0) (B := 10000 * M_id_on S b + 25000)
        (ew0 (sidInitPrinExpr (decT := x25519DecT) (encT := x25519EncT) (.snd .v3)) ρ_p rfl)
        (wOrig.trans (by omega)) fun _ =>
        hCF (l := .fst (.fst .v4)) (q := adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) .v1))
          (n := (initRegIdExpr (decT := x25519DecT) (encT := x25519EncT) (.snd .v3)).rename Var.succ)
          (s := .snd (.snd .v0)) rfl (c := 10000) (B := 25000) (fun _ _ => op_work_finEq ℓ w hId _ _ rfl)
          (exprWork_initRegIdExpr_le ℓ w hS (.snd .v4) _ rfl) (fun _ => Nat.zero_le _)).trans (Nat.zero_add _).le
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add wRand (Nat.add_le_add (ew0 _ _ rfl)
        (Nat.add_le_add wRand (exprWork_shiftHdr_le ℓ w true (.snd (.snd .v2)) ρ_p rfl)))) (ew0 _ _ rfl))
        (Nat.add_le_add wOrig (ew0 _ _ rfl))).trans (by linarith)

section LargeOpWork
variable (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}

private theorem op_work_wrapWhisperWire (hℓ : ℓ < 10 ^ 6)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)) (ρ : Env Γ) (he : OpFreeExpr e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .wrapWhisperWire e) ρ ≤ 100 * (e.eval ρ).length + 101000000 := by
  rw [exprWork_pureOp_opFree_eq ℓ w .wrapWhisperWire rfl e ρ he]
  have := wrapWhisperWire_length_le (ℓ := ℓ) (e.eval ρ)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io] at this ⊢
  omega

private theorem op_work_wrapPreKeyWire_gen (L : ℕ) (hℓ : ℓ < 10 ^ 6)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .wrapPreKeyWire)) (ρ : Env Γ)
    (he : OpFreeExpr e = true) (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.1) (hct : (e.eval ρ).2.2.length ≤ L) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .wrapPreKeyWire e) ρ ≤ 50 * L + 250000000 := by
  rw [exprWork_pureOp_opFree_eq ℓ w .wrapPreKeyWire rfl e ρ he]
  have hout := wrapPreKeyWire_length_le (ℓ := ℓ) (e.eval ρ)
  have hhio := hdr_io_le_of_bounded hhdr
  rcases hx : e.eval ρ with ⟨regIdA, hdr, inner⟩
  rw [hx] at hhio hct hout
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io]
    at hhio hct hout ⊢
  omega

private theorem op_work_splitWhisperWire (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32))
    (ρ : Env Γ) (he : OpFreeExpr e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .splitWhisperWire e) ρ ≤ 100 * (e.eval ρ).length + 20000 := by
  rw [exprWork_pureOp_opFree_eq ℓ w .splitWhisperWire rfl e ρ he]
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io]
  cases hout : E2EPureOp.eval ℓ .splitWhisperWire (e.eval ρ) with
  | none =>
    dsimp only [Ty.io]
    omega
  | some body =>
    have := splitWhisperWire_length_le (e.eval ρ) body hout
    dsimp only [Ty.io, e2eSig, E2ESort.io]
    omega

private theorem op_work_parsePreKeyWire (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32))
    (ρ : Env Γ) (he : OpFreeExpr e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .parsePreKeyWire e) ρ ≤ 100 * (e.eval ρ).length + 2700000 := by
  rw [exprWork_pureOp_opFree_eq ℓ w .parsePreKeyWire rfl e ρ he]
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io]
  cases hout : E2EPureOp.eval ℓ .parsePreKeyWire (e.eval ρ) with
  | none =>
    dsimp only [Ty.io]
    omega
  | some out =>
    obtain ⟨hhdr, hin⟩ := parsePreKeyWire_out_props (e.eval ρ) out hout
    have hhio := hdr_io_le_of_bounded hhdr
    dsimp only [Ty.io, e2eSig, E2ESort.io] at hhio ⊢
    omega

private theorem op_work_checkShortCiphertext (L : ℕ)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (B 32) (.opt (B 32))))
    (ρ : Env Γ) (he : OpFreeExpr e = true) (hc : (e.eval ρ).1.length ≤ L)
    (hi : ∀ inner, (e.eval ρ).2 = some inner → inner.length ≤ L) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .checkShortCiphertext e) ρ ≤ 100 * L + 25000 := by
  rw [exprWork_pureOp_opFree_eq ℓ w .checkShortCiphertext rfl e ρ he]
  rcases hx : e.eval ρ with ⟨c, _ | inner⟩
  all_goals
    rw [hx] at hc hi
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io]
      at hc hi ⊢
    try have := hi inner rfl
    omega

private theorem op_work_partneredInnerBytes
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .partneredInnerBytes)) (ρ : Env Γ)
    (he : OpFreeExpr e = true) (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.2.1) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .partneredInnerBytes e) ρ ≤ 100 * (e.eval ρ).2.2.2.length + 2800000 := by
  rw [exprWork_pureOp_opFree_eq ℓ w .partneredInnerBytes rfl e ρ he]
  have hhio := hdr_io_le_of_bounded hhdr
  rcases hx : e.eval ρ with ⟨bobAcc, regIdA, hdr, c⟩
  rw [hx] at hhio
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io] at hhio ⊢
  cases hout : E2EPureOp.eval ℓ .partneredInnerBytes (bobAcc, regIdA, hdr, c) with
  | none =>
    dsimp only [Ty.io]
    omega
  | some out =>
    have hle := partneredInnerBytes_length_le (bobAcc, regIdA, hdr, c) out hout
    dsimp only [Ty.io, e2eSig, E2ESort.io] at hle ⊢
    omega

private theorem op_work_encodeSessionRecord (hℓ : ℓ < 10 ^ 6)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .encodeSessionRecord)) (ρ : Env Γ)
    (he : OpFreeExpr e = true) (hhdr : HdrBytesBounded 15000 (e.eval ρ).1.2.2.2)
    (hg : (BitCodec.encode (e.eval ρ).2).length ≤ 18 * ℓ + 2 ^ 26) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .encodeSessionRecord e) ρ ≤ 91000000000 := by
  rw [exprWork_pureOp_opFree_eq ℓ w .encodeSessionRecord rfl e ρ he]
  have hhio := hdr_io_le_of_bounded hhdr
  have hgio := ghostStIo_three_mul_le (e.eval ρ).2
  have hbio := binStIo_e2eEncodeSessionRecord_three_mul_le (ℓ := ℓ) (Pt := X25519Pt) (e.eval ρ)
  rcases hx : e.eval ρ with ⟨⟨regA, regB, bobR, hdr⟩, g⟩
  rw [hx] at hhio hg hgio hbio
  dsimp only at hhio hg hgio hbio
  change 1600 * 24576 +
    1600 * ((1 + (1 + 1 + (1 + 1 + (1 + 1 + hdrT.io hdr))) + ghostStIo g) +
      binStIo (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) ((regA, (regB, (bobR, hdr))), g))) ≤ _
  linarith

end LargeOpWork

local macro "siteD_nonKi" S:ident "," ℓ:ident "," w:ident "," hwWin:ident "," hQ:ident "," tag:ident ","
  hEq:term "," x:term "," hlen:term : tactic =>
  `(tactic| (
    refine ($hEq _ _ _ _ _ _).trans_le ?_
    have _hxq := ($hQ).2 (.inl (.inr (.inr .$tag))) trivial $x
    have _hbij : (BitCodec.encode ((adapterWireBijR $S $ℓ $w (hwPos $hwWin)).toQ (.inl (.inr
      (.inr .$tag))) $x)).length =
        (BitCodec.encode (bhAdapterToQ $S $ℓ X25519Pt .$tag $x)).length + 1 := by
      change (true :: BitCodec.encode (bhAdapterToQ $S $ℓ X25519Pt .$tag $x)).length = _
      rw [List.length_cons]
    have _hlen : (BitCodec.encode (bhAdapterToQ $S $ℓ X25519Pt .$tag $x)).length ≤ _ := $hlen
    linarith))

private theorem e2eSiteD_ki_le {S : Setup} (ℓ w n : ℕ) (hwWin : RAMWordWindow w)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    (x : (keyIndQT S (ℓ := ℓ)).denote)
    (hlen : (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki x)).length ≤ n) :
    (e2eSiteD S ℓ w (hwPos hwWin) (fun g y => qc.XQ g y + 6)).q .ki x ≤ 97 * (n + 1) + 60000006 := by
  rw [e2eSiteD_ki_eq]
  have hxq := hQ.1 x
  have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .ki))) x)).length ≤
      n + 1 := by
    change (true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki x)).length ≤ n + 1
    rw [List.length_cons]
    omega
  linarith

private theorem dynX_wrap_pair_le {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))} {Γ : List (Ty (e2eSig ℓ))}
    (isDl : Bool) (idxVal B_op B_q : ℕ)
    {idxE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat}
    {pE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .bool}
    {cE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (hIdx : OpFreeExpr idxE = true) (hpF : OpFreeExpr pE = true) (hIdxEq : idxE.eval ρ = idxVal)
    (hOpW : exprWork (e2eOpWeight ℓ w) cE ρ ≤ B_op)
    (hq : match isDl with
      | true => (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl (idxVal, (pE.eval ρ, cE.eval ρ)) ≤ B_q
      | false => (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij
          (idxVal, (pE.eval ρ, cE.eval ρ)) ≤ B_q) :
    match isDl with
    | true =>
      exprWork (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).f (.pair idxE (.pair pE cE)) ρ +
        (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl
          ((Expr.pair idxE (.pair pE cE)).eval ρ) ≤ B_op + B_q
    | false =>
      exprWork (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).f (.pair idxE (.pair pE cE)) ρ +
        (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij
          ((Expr.pair idxE (.pair pE cE)).eval ρ) ≤ B_op + B_q := by
  have hev : (Expr.pair idxE (.pair pE cE)).eval ρ = (idxVal, (pE.eval ρ, cE.eval ρ)) := by
    rw [← hIdxEq]
    rfl
  cases isDl
  all_goals
    rw [hev]
    exact Nat.add_le_add ((Nat.add_le_add (ew0 idxE ρ hIdx) (Nat.add_le_add (ew0 pE ρ hpF) hOpW)).trans (by omega)) hq

private theorem exprWork_ijCapCheck_le (ℓ w n : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    {cE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)}
    {optE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.opt (B 32))} {ρ : Env Γ}
    (hcF : OpFreeExpr cE = true) (hoF : OpFreeExpr optE = true)
    (hc_n : 9 * (cE.eval ρ).length + 7 ≤ n) (hc192 : (cE.eval ρ).length < 2 ^ 192)
    (hi : ∀ inner, optE.eval ρ = some inner → inner.length ≤ (cE.eval ρ).length) :
    exprWork (e2eOpWeight ℓ w) (.and (capOkBytesExpr cE)
      (adapterPureOp .checkShortCiphertext (.pair cE optE))) ρ ≤ 18 * n + 55000 := by
  have c1 := op_work_bytesLen ℓ w cE ρ hcF hc192
  have c2 := op_work_checkShortCiphertext ℓ w (cE.eval ρ).length (.pair cE optE) ρ
    (Bool.and_eq_true_iff.2 ⟨hcF, hoF⟩) le_rfl hi
  dsimp only [capOkBytesExpr, exprWork] at c1 c2 ⊢
  omega

section DynXWalk
attribute [local irreducible] dynX

private theorem dynX_send_post_le {S : Setup} {ℓ w : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hwWin : RAMWordWindow w) {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))} {Γ : List (Ty (e2eSig ℓ))}
    {tL tR1 tR2 tσ : Ty (e2eSig ℓ)} {sNone : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (.opt (B 32) :: adapterInstMetaT (ℓ := ℓ) :: Γ)
      (.prod (.sum tL (.prod (.opt (B 32)) (.prod (.opt tR1) (.opt tR2)))) tσ)}
    {b1 b2 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: .opt (B 32) :: adapterInstMetaT (ℓ := ℓ) :: Γ) .bool}
    {sE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: .opt (B 32) :: adapterInstMetaT (ℓ := ℓ) :: Γ) tσ}
    {y : Option Bytes} {inst : (adapterInstMetaT (ℓ := ℓ)).denote} {ρ : Env Γ}
    (hsN : OpFreeExpr sNone = true) (hb1 : OpFreeExpr b1 = true) (hb2 : OpFreeExpr b2 = true)
    (hs : OpFreeExpr sE = true) (hhdr : HdrBytesBounded 15000 inst.1.2.2.2)
    (hAns : ∀ ct, y = some ct → (BitCodec.encode (some ct)).length ≤ 18 * ℓ + 2 ^ 26) :
    dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (.caseOpt .v0 (.ret sNone) (.ret (.pair (.inr (t := tL)
        (.pair (.some (.ite b1 (adapterPureOp .wrapWhisperWire .v0) (.ite b2 (adapterPureOp .wrapWhisperWire .v0)
          (adapterPureOp .wrapPreKeyWire (.pair (.fst (.fst .v2))
            (.pair (.snd (.snd (.snd (.fst .v2)))) .v0))))))
        (.pair (.none (t := tR1)) (.none (t := tR2))))) sE)))
      (.cons (t := .opt (B 32)) y (.cons inst ρ)) ≤ 3000000000 := by
  refine dynX_caseOpt0_le (ew0 _ _ rfl) (fun _ => dynX_ret0_le (ew0 sNone (.cons y (.cons inst ρ)) hsN))
    fun ct hct => dynX_ret_le ?_
  dsimp only [Expr.eval, Expr.v0, env_get_zero] at hct
  let ρ' : Env (B 32 :: .opt (B 32) :: adapterInstMetaT (ℓ := ℓ) :: Γ) :=
    Env.cons ct (Env.cons (t := .opt (B 32)) y (.cons inst ρ))
  have hct95 : ((Expr.v0 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) _ (B 32)).eval ρ').length ≤ 9500000 := by
    have hb := hAns ct hct
    change (true :: BitCodec.encode ct).length ≤ _ at hb
    rw [List.length_cons, encode_bytes_length] at hb
    dsimp only [ρ', Expr.eval, Expr.v0, env_get_zero]
    linarith
  have w1 : exprWork (e2eOpWeight ℓ w) (adapterPureOp .wrapWhisperWire .v0) ρ' ≤ 2000000000 :=
    (op_work_wrapWhisperWire ℓ w hℓ .v0 ρ' rfl).trans (by linarith)
  have w2 : exprWork (e2eOpWeight ℓ w)
      (adapterPureOp .wrapPreKeyWire (.pair (.fst (.fst .v2)) (.pair (.snd (.snd (.snd (.fst .v2)))) .v0))) ρ' ≤
      2000000000 :=
    (op_work_wrapPreKeyWire_gen ℓ w 9500000 hℓ
      (.pair (.fst (.fst .v2)) (.pair (.snd (.snd (.snd (.fst .v2)))) .v0)) ρ' rfl hhdr hct95).trans (by linarith)
  exact (Nat.add_le_add (b := 2000000000) (d := 0) (Nat.add_le_add (b := 2000000000) (d := 0)
    ((exprWork_ite_le (B₀ := 0) (B := 2000000000) (ew0 b1 ρ' hb1) w1
      ((exprWork_ite_le (B₀ := 0) (B := 2000000000) (ew0 b2 ρ' hb2) w1 w2).trans (by omega))).trans (by omega))
    (ew0 _ _ rfl)) (ew0 sE ρ' hs)).trans (by omega)

private theorem exprWork_isEmptyBytesExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)) (ρ : Env Γ)
    (hF : OpFreeExpr e = true) (h192 : (e.eval ρ).length < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (isEmptyBytesExpr e) ρ ≤ 50 * (e.eval ρ).length + 30000 := by
  have c1 := op_work_bytesLen ℓ w e ρ hF h192
  dsimp only [isEmptyBytesExpr, exprWork] at c1 ⊢
  omega

section DynXArmWalk
attribute [local irreducible] exprWork

local macro "dx_eval_omega" hqDl:ident "," hqIj:ident : tactic =>
  `(tactic| (
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      env_get_zero, env_get_succ]
    try clear s₀ qv hInstBytes hOrigBytes $hqDl $hqIj
    omega))

local macro "dx_ijW" ℓ:ident "," w:ident "," n:ident "," idx':ident "," hwWin:ident "," hℓ:ident ","
    hqDl:ident "," hqIj:ident : tactic =>
  `(tactic| (
    refine (dynX_bind_query0_le (B := 142 * $n + 33600000000) ?_
      (fun _ _ => dynX_ret0_le (ew0 _ _ rfl))).trans (lin_le_lin (by decide) (by decide))
    refine (dynX_wrap_pair_le $hwWin false $idx' (12 * $n + 200000000) (130 * $n + 33400000000)
      (cE := adapterPureOp .wrapWhisperWire _) rfl rfl rfl ?_ ?_).trans
        (add_lin_le (a := 142) (b := 33600000000) (by decide) (by decide))
    · exact (op_work_wrapWhisperWire $ℓ $w $hℓ _ _ rfl).trans (by dx_eval_omega $hqDl, $hqIj)
    · exact $hqIj _ _ ((Nat.mul_le_mul_left 9 (wrapWhisperWire_expr_len_le _ _)).trans
        (by dx_eval_omega $hqDl, $hqIj))))

local macro "dx_qleaf" n:ident "," hq:ident : tactic =>
  `(tactic| (
    refine (dynX_bind_query0_le (B := 130 * $n + 33400000000) ?_
      (fun _ _ => dynX_ret0_le (ew0 _ _ rfl))).trans (lin_le_lin (by decide) (by decide))
    refine (Nat.add_le_add (ew0 _ _ rfl) (by
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
        env_get_zero, env_get_succ]
      exact $hq _ _ (by
        try clear s₀ qv hInstBytes hOrigBytes $hq
        omega))).trans (Nat.zero_add _).le))

local macro "dx_dlIj_walk" ℓ:ident "," w:ident "," n:ident "," idx':ident "," hwWin:ident "," hℓ:ident ","
    hc192:ident "," hqIj:ident "," hqDl:ident : tactic =>
  `(tactic| repeat' (first
    | exact dynX_ret0_le (ew0 _ _ rfl)
    | exact dynX_bind_ret0_le (ew0 _ _ rfl) (dynX_ret0_le (ew0 _ _ rfl))
    | refine dynX_bind_ret0_le (ew0 _ _ rfl) ?_
    | refine dynX_ite0_le (ew0 _ _ rfl) (fun _ => ?_) (fun _ => ?_)
    | refine dynX_caseOpt0_le (ew0 _ _ rfl) (fun _ => ?_) (fun _ _ => ?_)
    | (refine dynX_caseOpt_sub (a₀ := 12) (b₀ := 2700000) (by decide) (by decide)
         ((op_work_parsePreKeyWire $ℓ $w _ _ rfl).trans (by dx_eval_omega $hqDl, $hqIj))
         (fun _ => ?_) (fun _ hPPK => ?_)
       on_goal 2 =>
         have _hin_le := parsePreKeyWire_expr_len_le hPPK
         dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ] at _hin_le)
    | (refine dynX_caseOpt_sub (a₀ := 12) (b₀ := 20000) (by decide) (by decide)
         ((op_work_splitWhisperWire $ℓ $w _ _ rfl).trans (by dx_eval_omega $hqDl, $hqIj))
         (fun _ => ?_) (fun _ hSW => ?_)
       on_goal 2 =>
         have _hb_le := splitWhisperWire_expr_len_le hSW
         dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ] at _hb_le)
    | (refine dynX_caseOpt_sub (a₀ := 12) (b₀ := 2800000) (by decide) (by decide)
         ((op_work_partneredInnerBytes $ℓ $w _ _ rfl (by
           dsimp only [Expr.eval, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
           assumption)).trans (by dx_eval_omega $hqDl, $hqIj))
         (fun _ => ?_) (fun _ hPib => ?_)
       on_goal 2 =>
         have _hInLe := partneredInnerBytes_expr_len_le hPib
         dsimp only [Expr.eval, Expr.v3, Expr.v5, env_get_zero, env_get_succ] at _hInLe)
    | refine dynX_ite_sub (a₀ := 6) (b₀ := 30000) (by decide) (by decide)
        ((exprWork_isEmptyBytesExpr_le $ℓ $w _ _ rfl
          (lt_of_le_of_lt (by dx_eval_omega $hqDl, $hqIj) $hc192)).trans (by dx_eval_omega $hqDl, $hqIj))
        (fun _ => ?_) (fun _ => ?_)
    | (refine dynX_ite_sub (a₀ := 18) (b₀ := 55000) (by decide) (by decide) ?_ (fun _ => ?_) (fun _ => ?_)
       on_goal 1 =>
         refine exprWork_ijCapCheck_le $ℓ $w $n rfl rfl (by dx_eval_omega $hqDl, $hqIj)
           (lt_of_le_of_lt (by dx_eval_omega $hqDl, $hqIj) $hc192) fun _ hOpt => ?_
         dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at hOpt ⊢
         cases hOpt
         all_goals first | assumption | dx_eval_omega $hqDl, $hqIj)
    | dx_ijW $ℓ, $w, $n, $idx', $hwWin, $hℓ, $hqDl, $hqIj
    | dx_qleaf $n, $hqIj
    | dx_qleaf $n, $hqDl))

private theorem dynX_dlIj_arms_le {S : Setup} (ℓ w n idx' : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) (hisqFit : Fits w idx')
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s₀.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2)
    (p : Party) (c : Bytes) (qv : (e2eBhAdapterCodec S ℓ).Q.denote) (hc192 : c.length < 2 ^ 192)
    (hqDl : ∀ p' c', 9 * c'.length ≤ n + 2 →
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl (idx', (p', c')) ≤ 130 * n + 33400000000)
    (hqIj : ∀ p' c', 9 * c'.length ≤ n + 2 →
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij (idx', (p', c')) ≤ 130 * n + 33400000000) :
    (9 * c.length + 8 ≤ n →
      (∀ p' c', c'.length ≤ 2 * ℓ + 2688 →
        (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl (idx', (p', c')) ≤ 36000000000) →
      dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
        (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons (partyToBool p, c) (.cons (.inl (partyToBool p, c)) (.cons (.inr (.inl (partyToBool p, c)))
          (.cons (idx', .inr (.inr (.inl (partyToBool p, c)))) (.cons s₀ (.cons qv .nil)))))) ≤
        190 * n + 40000000000) ∧
    (9 * c.length + 7 ≤ n →
      dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
        (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons (partyToBool p, c) (.cons (.inl (partyToBool p, c)) (.cons (.inr (.inl (partyToBool p, c)))
          (.cons (.inr (.inr (.inl (partyToBool p, c))))
            (.cons (idx', .inr (.inr (.inr (.inl (partyToBool p, c))))) (.cons s₀ (.cons qv .nil))))))) ≤
        218 * n + 35000000000) := by
  refine ⟨fun hc_n hqDlWrap => ?_, fun hc_n => ?_⟩
  · unfold cliAdapterDlArmKeygen
    refine dynX_ite0_le (ew0 _ _ rfl) (fun _ => ?_) (fun _ => ?_)
    · refine dynX_caseOpt0_le (ew0 _ _ rfl) (fun _ => dynX_ret0_le (ew0 _ _ rfl)) fun inst hInst => ?_
      dsimp only [Expr.eval, Expr.v3, Expr.v4, env_get_zero, env_get_succ] at hInst
      have hhdr1 := hInstBytes idx' hisqFit inst hInst
      refine dynX_caseOpt0_le (ew0 _ _ rfl) (fun _ => dynX_ret0_le (ew0 _ _ rfl)) fun orig hOrig => ?_
      dsimp only [Expr.eval, Expr.v4, Expr.v5, env_get_zero, env_get_succ] at hOrig
      have hhdr0 := hOrigBytes idx' hisqFit orig hOrig
      dx_dlIj_walk ℓ, w, n, idx', hwWin, hℓ, hc192, hqIj, hqDl
      refine (dynX_bind_query0_le (B := 6 * n + 36250000000) ?_
        (fun _ _ => dynX_ret0_le (ew0 _ _ rfl))).trans (lin_le_lin (by decide) (by decide))
      refine (dynX_wrap_pair_le hwWin true idx' (6 * n + 250000000) 36000000000
        (cE := adapterPureOp .wrapPreKeyWire _) ?_ ?_ ?_ ?_ ?_).trans ?_
      · rfl
      · rfl
      · rfl
      · exact (op_work_wrapPreKeyWire_gen ℓ w c.length hℓ _ _ rfl (by
            dsimp only [Expr.eval, Expr.rename, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, env_get_zero, env_get_succ]
            exact hhdr0) (by
            dsimp only [Expr.eval, Expr.rename, Function.comp_apply, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
              env_get_zero, env_get_succ]
            omega)).trans (by omega)
      · exact hqDlWrap _ _ (wrapPreKeyWire_expr_len_le _ _)
      · omega
    · dx_dlIj_walk ℓ, w, n, idx', hwWin, hℓ, hc192, hqIj, hqDl
  · unfold cliAdapterIjArmKeygen
    dx_dlIj_walk ℓ, w, n, idx', hwWin, hℓ, hc192, hqIj, hqDl
    -- Remaining branch: partneredInnerBytes needs hInstBytes from the outer inst caseOpt
    rename_i inst hInst _ _ _
    dsimp only [Expr.eval, Expr.v5, Expr.v6, env_get_zero, env_get_succ] at hInst
    have hhdrB := hInstBytes idx' hisqFit inst hInst
    dx_dlIj_walk ℓ, w, n, idx', hwWin, hℓ, hc192, hqIj, hqDl

end DynXArmWalk

private theorem dynX_e2e_handle_keygen_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s₀.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2)
    {gq : (BhCliGA S ℓ).Domain} (hlen : (BitCodec.encode gq).length ≤ n) :
    dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)) ≤
      16000 * (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost + 220 * n + 125000000000 := by
  obtain ⟨hqSub2, hnIOFit, _, hn_le_nIO, _, hnIO_sub20, _, _⟩ := hop1WidthCore_bounds hwWin hWC
  have hn192 : n < 2 ^ 192 :=
    lt_of_lt_of_le (lt_of_le_of_lt hn_le_nIO hnIOFit) (Nat.pow_le_pow_right (by decide) hwWin.2)
  have h190 : 2 ^ (w - 2) ≤ 2 ^ 190 := Nat.pow_le_pow_right (by decide) (by
    have := hwWin.2
    omega)
  have hqStartFit : Fits w qStart :=
    lt_of_le_of_lt hqSub2 (Nat.pow_lt_pow_right (by decide) (by
      have := hwWin.1
      omega))
  obtain ⟨_, _, hSmLen⟩ := qenc_clampSatGq_props hwWin hℓ (lt_of_le_of_lt hn_le_nIO hnIOFit)
    (le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)) gq hlen
  have hCostGe := cliAdapterHop1KeygenHandle_cost_ge S ℓ b qStart
  obtain ⟨hKi, _, hTr, hCh, _, _, hCr⟩ := hA
  let hc := (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost
  let B_tot := 16000 * hc + 220 * n + 125000000000
  change dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
    (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT) _ ≤ B_tot
  unfold cliAdapterHop1KeygenHandle
  rcases gq with (q_ki | cq) | ⟨idx, sq⟩
  · refine dynX_caseSum0_inl (ew0 _ _ rfl) rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine dynX_caseSum0_inl (ew0 _ _ rfl) rfl ?_
    have hqW := e2eSiteD_ki_le ℓ w n hwWin qc hQ (keyIndQenc (ℓ := ℓ) q_ki) (encode_bh_ki_len_le q_ki hlen)
    have hqW0 : ∀ {Γ'} (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' (keyIndQT S)) (ρ' : Env Γ'),
        OpFreeExpr e = true → e.eval ρ' = keyIndQenc (ℓ := ℓ) q_ki →
        exprWork (e2eOpWeight ℓ w) e ρ' +
          (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ki (e.eval ρ') ≤
          97 * (n + 1) + 60000006 := fun e ρ' he hEq => by
      rw [hEq]
      exact (Nat.add_le_add (ew0 e ρ' he) hqW).trans (Nat.zero_add _).le
    refine (dynX_ite0_le (B := 97 * (n + 1) + 90000000 + M_id_on S b * 10000)
      (le_of_eq (exprWork_isRoQueryExpr_zero .v0 _ rfl))
      (fun _ => (dynX_bind_query0_le (hqW0 .v0 _ rfl rfl) (fun _ _ => dynX_ret0_le (ew0 _ _ rfl))).trans (by omega))
      (fun _ => ?_)).trans (by
        dsimp only [B_tot, hc]
        clear * - hCostGe
        omega)
    refine le_trans (dynX_ite_le (B₀ := M_id_on S b * 10000) (B := 97 * (n + 1) + 90000000) (by
        unfold isUninitGenOpkExpr
        refine (Nat.add_le_add (ew0 _ _ rfl) (d := M_id_on S b * 10000) ?_).trans (by omega)
        refine exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => Nat.zero_le _) fun _ _ => ?_
        repeat (first
          | exact Nat.zero_le _
          | exact (exprWork_anyB_le (B₀ := 0) (c := 10000) (ew0 _ _ rfl) fun _ _ =>
              op_work_finEq ℓ w hS.1 _ _ rfl).trans (by omega)
          | refine exprWork_caseSum0_le (ew0 _ _ rfl) (fun _ _ => ?_) (fun _ _ => ?_)))
      (fun _ => dynX_ret0_le (ew0 _ _ rfl)) fun _ =>
      dynX_caseSum0_le (ew0 _ _ rfl) (fun u hEqU => ?_) (fun rest hEqR => ?_)) (by
        clear * -
        omega)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqU
      refine (dynX_bind_query_le (B₁ := 97 * (n + 1) + 60000006) (B₂ := 24000000)
        (hqW0 (.inl .v0) _ rfl (by simpa only [Expr.eval, Expr.v0, env_get_zero] using hEqU.symm))
        fun kr hkr => ?_).trans (by
          clear * -
          omega)
      have hkrLen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w (hwPos hwWin) A _ kr).1 hkr)
      refine dynX_caseSum0_le (ew0 _ _ rfl) (fun _ _ => dynX_ret0_le (ew0 _ _ rfl)) fun _ _ =>
        dynX_caseSum0_le (ew0 _ _ rfl)
          (fun _ _ => (dynX_bind_sample_le (B₁ := 6) (B₂ := 12000000) (by
            dsimp only [e2eSiteD, exprWork]
            omega) fun _ => dynX_ret_le (exprWork_pair0_le (ew0 _ _ rfl)
              (exprWork_pair0_le (ew0 _ _ rfl) (exprWork_pair0_le (ew0 _ _ rfl)
                (exprWork_pair_r0_le (le_trans (Nat.add_le_add (ew0 _ _ rfl)
                  (Nat.add_le_add (exprWork_pair0_le (ew0 _ _ rfl) (exprWork_pair0_le (ew0 _ _ rfl)
                    (exprWork_bv256LowU32Expr_le ℓ w .v0 _ rfl))) (ew0 _ _ rfl))) (by decide))
                  (ew0 _ _ rfl)))))).trans (by decide))
          (fun _ _ => dynX_ret_le (exprWork_pair_r0_le ((exprWork_translateKeyIndRUpExpr_le ℓ w .v2 _ rfl (by
            dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]
            exact hkrLen)).trans (by decide)) (ew0 _ _ rfl)))
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqR
      refine (dynX_bind_query_le (B₁ := 97 * (n + 1) + 60100000) (B₂ := 24000000) ?_
        fun kr hkr => by
          have hkrLen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w (hwPos hwWin) A _ kr).1 hkr)
          have hQ := exprWork_translateKeyIndQDownExpr_le ℓ w (.inr .v1)
            (.cons kr (.cons rest (.cons (keyIndQenc q_ki) (.cons (t := .sum (keyIndQT S) (sidT S))
              (.inl (keyIndQenc q_ki)) (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc
                (clampSatGq w (.inl (.inl q_ki)))) .nil)))))) rfl
          refine dynX_ret_le (le_trans (Nat.add_le_add (exprWork_translateKeyIndRUpExpr_le ℓ w .v0 _ rfl (by
            dsimp only [Expr.eval, Expr.v0, env_get_zero]
            exact hkrLen))
            (Nat.add_le_add (ew0 _ _ rfl) (Nat.add_le_add (ew0 _ _ rfl) (d := 80000) (by
              unfold stepBaseMirrorKeygenNonInitExpr
              exact (Nat.add_le_add (Nat.add_le_add (ew0 _ _ rfl)
                (Nat.add_le_add hQ (ew0 _ _ rfl))) (ew0 _ _ rfl)).trans (by decide))))) (by decide))).trans (by
                  clear * -
                  omega)
      refine (Nat.add_le_add (exprWork_translateKeyIndQDownExpr_le ℓ w (.inr .v0) _ rfl)
        (e2eSiteD_ki_le ℓ w n hwWin qc hQ _ ?_)).trans (by
          clear * -
          omega)
      dsimp only [bhAdapterToQ]
      rw [reductionDsl_keyIndQdec_eq_costed, eval_translateKeyIndQDownExpr_local (S := S) (ℓ := ℓ)
        (decT := x25519DecT) (encT := x25519EncT) (.inr .v0) _ q_ki (by
          simp only [Expr.eval, Expr.v0, env_get_zero]
          exact hEqR.symm)]
      exact (le_of_eq (encode_bh_ki_down_len (ℓ := ℓ) q_ki)).trans hlen
  · refine dynX_caseSum0_inl (ew0 _ _ rfl) rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine dynX_caseSum0_inr (ew0 _ _ rfl) rfl ?_
    have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ctl
        (sidV (ℓ := ℓ) (bhCtlUnStart cq)) ≤ 130 * (n + 1) + 33300000000 := by
      siteD_nonKi S, ℓ, w, hwWin, hQ, ctl, e2eSiteD_ctl_eq, (sidV (ℓ := ℓ) (bhCtlUnStart cq)),
        (encode_bh_ctl_len_le cq hlen)
    exact (dynX_bind_query_le (B₁ := 130 * (n + 1) + 33300000000) (B₂ := 16000 * hc + 200000)
      (by
        dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero, env_get_succ]
        exact (Nat.zero_add _).le.trans hqW)
      (fun _ _ => dynX_caseOpt0_le (ew0 _ _ rfl) (fun _ => dynX_ret0_le (ew0 _ _ rfl))
        (fun _ _ => (dynX_caseOpt_le (B₀ := 16000 * hc + 200000) (B := 0)
          (exprWork_guardPromoteKeygenExpr_le S ℓ b qStart w hwWin hS (.snd (.snd .v4)) .v2 _ rfl rfl (by
            dsimp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ]
            exact hDrvBytes))
          (fun _ => dynX_ret0_le (ew0 _ _ rfl))
          (fun _ _ => dynX_ret0_le (ew0 _ _ rfl))).trans (Nat.add_zero _).le))).trans (by
            dsimp only [B_tot]
            clear * -
            omega)
  · refine dynX_caseSum0_inr (ew0 _ _ rfl) rfl
      (dynX_ite0_le (ew0 _ _ rfl) (fun hlt_b => ?_) (fun _ => dynX_ret0_le (ew0 _ _ rfl)))
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hlt_b
    let idx' := min idx (2 ^ (w - 2))
    have hlt : idx' < qStart := of_decide_eq_true hlt_b
    have hisqFit : Fits w idx' := lt_trans hlt hqStartFit
    have hi190 : idx' < 2 ^ 190 := lt_of_lt_of_le hlt (hqSub2.trans h190)
    obtain ⟨hdl_c, hij_c⟩ := hSmLen idx sq rfl
    have hqDl : ∀ p' c', 9 * c'.length ≤ n + 2 → (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl
        (idx', (p', c')) ≤ 130 * n + 33400000000 := fun p' c' hc' => by
      siteD_nonKi S, ℓ, w, hwWin, hQ, dl, e2eSiteD_dl_eq, (idx', (p', c')),
        (encode_bh_dlIj_len_le true idx' p' c' hi190 hc')
    have hqIj : ∀ p' c', 9 * c'.length ≤ n + 2 → (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij
        (idx', (p', c')) ≤ 130 * n + 33400000000 := fun p' c' hc' => by
      siteD_nonKi S, ℓ, w, hwWin, hQ, ij, e2eSiteD_ij_eq, (idx', (p', c')),
        (encode_bh_dlIj_len_le false idx' p' c' hi190 hc')
    refine le_trans ?_ (show 220 * n + 125000000000 ≤ B_tot by
      dsimp only [B_tot]
      omega)
    unfold cliAdapterSmDispatchKeygen
    rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · refine dynX_caseSum0_inl (ew0 _ _ rfl) rfl ?_
      unfold cliAdapterTrArmKeygen
      refine (dynX_caseOpt0_le (B := 39000000000) (ew0 _ _ rfl) (fun _ => dynX_ret0_le (ew0 _ _ rfl))
        fun inst hInst => dynX_bind_query_le (B₁ := 36000000000) (B₂ := 3000000000) ?_ fun y hy =>
          dynX_send_post_le hℓ hwWin rfl rfl rfl rfl
            (hInstBytes idx' hisqFit inst (by
              dsimp only [Expr.eval, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at hInst
              exact hInst))
            (fun ct hct => hTr _ (some ct) ((e2eAnsPred_tr_iff S ℓ w (hwPos hwWin) A _ (some ct)).1
              (hct ▸ hy)))).trans (by omega)
      refine (Nat.add_le_add (ew0 _ _ rfl) ?_).trans (Nat.zero_add _).le
      change (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .tr (idx', (partyToBool p, m, r)) ≤ _
      siteD_nonKi S, ℓ, w, hwWin, hQ, tr, e2eSiteD_tr_eq, (idx', (partyToBool p, m, r)),
        (encode_bh_tr_len_le (S := S) (ℓ := ℓ) (idx', (partyToBool p, m, r)) hi190)
    · refine dynX_caseSum0_inr (ew0 _ _ rfl) rfl (dynX_caseSum0_inl (ew0 _ _ rfl) rfl ?_)
      unfold cliAdapterChArmKeygen
      refine (dynX_caseOpt0_le (B := 39000000000) (ew0 _ _ rfl) (fun _ => dynX_ret0_le (ew0 _ _ rfl))
        fun inst hInst => dynX_bind_query_le (B₁ := 36000000000) (B₂ := 3000000000) ?_ fun y hy =>
          dynX_send_post_le hℓ hwWin rfl rfl rfl rfl
            (hInstBytes idx' hisqFit inst (by
              dsimp only [Expr.eval, Expr.v2, Expr.v3, env_get_zero, env_get_succ] at hInst
              exact hInst))
            (fun ct hct => hCh _ (some ct) ((e2eAnsPred_ch_iff S ℓ w (hwPos hwWin) A _ (some ct)).1
              (hct ▸ hy)))).trans (by omega)
      refine (Nat.add_le_add (ew0 _ _ rfl) ?_).trans (Nat.zero_add _).le
      change (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ch (idx', (partyToBool p, m0, m1, r)) ≤ _
      siteD_nonKi S, ℓ, w, hwWin, hQ, ch, e2eSiteD_ch_eq, (idx', (partyToBool p, m0, m1, r)),
        (encode_bh_ch_len_le (S := S) (ℓ := ℓ) (idx', (partyToBool p, m0, m1, r)) hi190)
    · have hc_n := hdl_c (partyToBool p) c rfl
      refine dynX_caseSum0_inr (ew0 _ _ rfl) rfl (dynX_caseSum0_inr (ew0 _ _ rfl) rfl
        (dynX_caseSum0_inl (ew0 _ _ rfl) rfl ?_))
      exact ((dynX_dlIj_arms_le ℓ w n idx' hwWin hℓ s₀ hisqFit hInstBytes hOrigBytes p c _
          (lt_of_le_of_lt (by omega) hn192) hqDl hqIj).1 hc_n fun p' c' hc' => by
            siteD_nonKi S, ℓ, w, hwWin, hQ, dl, e2eSiteD_dl_eq, (idx', (p', c')),
              (encode_bh_dlIj_len_le (n := 18 * ℓ + 24190) true idx' p' c' hi190 (by omega))).trans
        (lin_le_lin (by decide : 190 ≤ 220) (by decide : 40000000000 ≤ 125000000000))
    · have hc_n := hij_c (partyToBool p) c rfl
      refine dynX_caseSum0_inr (ew0 _ _ rfl) rfl (dynX_caseSum0_inr (ew0 _ _ rfl) rfl
        (dynX_caseSum0_inr (ew0 _ _ rfl) rfl (dynX_caseSum0_inl (ew0 _ _ rfl) rfl ?_)))
      exact ((dynX_dlIj_arms_le ℓ w n idx' hwWin hℓ s₀ hisqFit hInstBytes hOrigBytes p c _
          (lt_of_le_of_lt (by omega) hn192) hqDl hqIj).2 hc_n).trans
        (lin_le_lin (by decide : 218 ≤ 220) (by decide : 35000000000 ≤ 125000000000))
    · refine dynX_caseSum0_inr (ew0 _ _ rfl) rfl (dynX_caseSum0_inr (ew0 _ _ rfl) rfl
        (dynX_caseSum0_inr (ew0 _ _ rfl) rfl (dynX_caseSum0_inr (ew0 _ _ rfl) rfl ?_)))
      unfold adapterCrArm
      refine (dynX_caseOpt0_le (B := 124500000000) (ew0 _ _ rfl) (fun _ => dynX_ret0_le (ew0 _ _ rfl))
        fun inst hInst => ?_).trans (by omega)
      dsimp only [Expr.eval, Expr.v4, Expr.v5, env_get_zero, env_get_succ] at hInst
      have hhdrB := hInstBytes idx' hisqFit inst hInst
      have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .cr
          (idx', partyToBool p) ≤ 33500000000 := by
        siteD_nonKi S, ℓ, w, hwWin, hQ, cr, e2eSiteD_cr_eq, (idx', partyToBool p),
          (encode_bh_cr_len_le (S := S) (ℓ := ℓ) idx' (partyToBool p) hi190)
      exact (dynX_bind_query_le (B₁ := 33500000000) (B₂ := 91000000000)
        (by
          dsimp only [exprWork, Expr.eval, Expr.v1, Expr.v5, env_get_zero, env_get_succ]
          exact (Nat.zero_add _).le.trans hqW)
        fun y hy => dynX_caseOpt0_le (ew0 _ _ rfl) (fun _ => dynX_ret0_le (ew0 _ _ rfl)) fun gSt hgSt => by
          dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hgSt
          rw [hgSt] at hy
          have hg_bits := hCr _ (some gSt) ((e2eAnsPred_cr_iff S ℓ w (hwPos hwWin) A _ (some gSt)).1 hy)
          have hs : (BitCodec.encode (some gSt)).length = (BitCodec.encode gSt).length + 1 := List.length_cons
          exact dynX_ret_le (exprWork_pair_r0_le (exprWork_pair0_le (ew0 _ _ rfl)
            (exprWork_pair0_le (ew0 _ _ rfl) (op_work_encodeSessionRecord ℓ w hℓ _ _ rfl
              (by
                dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]
                exact hhdrB)
              (by
                dsimp only [Expr.eval, Expr.v0, env_get_zero]
                omega)))) (ew0 _ _ rfl))).trans (by decide)

end DynXWalk

end StepBudgetsE2E

/-! ## §4. Public `cliAdapterHop1KeygenPureSat` WireQDom, Response-Bits, `CompXB`, & Step-Budget Wrappers -/

section PureSatPublicWrappers
attribute [local irreducible] wireEval gsupp dynX

private theorem hop1Keygen_exactX_handle_le_of_dynX {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart w B : ℕ}
    (hwWin : RAMWordWindow w) {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote) (gq : (BhCliGA S ℓ).Domain)
    (hDyn : dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
        (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)) ≤ B) :
    exactX A (hop1EMF ℓ w) (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt)
      (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
      (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) ≤ B := by
  refine (hop1Keygen_exactX_le_dynX hwWin hA qc _
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).handle _).trans ?_
  change dynX A (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) (fun g x => qc.XQ g x + 6))
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
    (Env.cons (t := hop1KeygenSatStateTy S ℓ) s
      (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) ≤ B
  rw [pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin), rho_handle_keygen_state_eq_mapEnv S ℓ w s gq]
  exact (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).trans_le hDyn

/-- `WireQDom` on `cliAdapterHop1KeygenPureSat.init`. -/
theorem hop1Keygen_wireQDom_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ)
    (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) :
    WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
      (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).init (.cons () .nil)) := by
  rw [pSatKeygen_init_eq_fullLiftC S ℓ b qStart w hw0]
  exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A (hop1DomPred S ℓ w nIO hw0)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 (.cons () .nil)).2 wireQDom_ret_of

/-- `WireQDom` on `cliAdapterHop1KeygenPureSat.finish`. -/
theorem hop1Keygen_wireQDom_finish (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ)
    (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) :
    ∀ s bOut, WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
      (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish (.cons s (.cons bOut .nil))) := by
  intro s bOut
  change WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
    (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish
      (Env.cons (t := hop1KeygenSatStateTy S ℓ) s (.cons bOut .nil)))
  rw [pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w hw0, rho_finish_keygen_state_eq_mapEnv S ℓ s bOut]
  exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A (hop1DomPred S ℓ w nIO hw0)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.2 _).2 wireQDom_ret_of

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
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
  intro _ s gq _ hlen
  change WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
    (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
    (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
      (Env.cons (t := hop1KeygenSatStateTy S ℓ) s
        (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))
  rw [pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin), rho_handle_keygen_state_eq_mapEnv S ℓ w s gq]
  exact (wireQDom_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).2
    (wireQDom_e2e_handle_kindMatch_keygen S ℓ qep b qStart qDR w n hwWin hℓ hWC A _ hlen)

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
  fun m s gq hR hlen =>
    wireQDom_mono _ (fun _ _ ⟨hL, bq, _, hE⟩ => ⟨hL, bq, hE⟩)
      (hop1Keygen_wireQDom_handle_kindMatch S ℓ qep b qStart qDR w n hwWin hℓ hWC A ReachP m s gq hR hlen)

private theorem hop1Keygen_resp_bits_of_bound (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (B : (BhCliGA S ℓ).Domain → ℕ) (hB : ∀ gq, cliHop1KeygenTightRespBound S ℓ gq ≤ B gq)
    (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote) (gq : (BhCliGA S ℓ).Domain) :
    ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
      (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (OracleRangeCodec.codec gq)
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤ B gq := by
  intro v hv
  change v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
    (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
      (Env.cons (t := hop1KeygenSatStateTy S ℓ) s
        (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) at hv
  rw [pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin), rho_handle_keygen_state_eq_mapEnv S ℓ w s gq] at hv
  obtain ⟨y, hy, hv_eq⟩ := (gsupp_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _ v).1 hv
  have hv1 : v.1 = toAtomicVal ℓ X25519Pt (e2eBhAdapterCodec S ℓ).R y.1 := congrArg Prod.fst hv_eq
  rw [hv1, rdec_sat_toAtomicVal S ℓ w gq y.1]
  exact (resp_bits_e2e_handle_keygen S ℓ b qStart w hwWin hA _ gq y hy).trans (hB gq)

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
  fun _ s gq _ _ => hop1Keygen_resp_bits_of_bound S ℓ b qStart w hwWin hA
    (fun _ => 18 * ℓ + 2 ^ 26 + 2 ^ 23) (fun g => by
      rcases g with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩
      all_goals dsimp only [cliHop1KeygenTightRespBound]
      all_goals omega) s gq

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
  fun _ s gq _ _ => hop1Keygen_resp_bits_of_bound S ℓ b qStart w hwWin hA
    (cliGameAnsBudget S ℓ qep) (fun g => by
      rcases g with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩
      all_goals dsimp only [cliHop1KeygenTightRespBound, cliGameAnsBudget]
      all_goals omega) s gq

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
  compXB_exactX_on A (hop1EMF ℓ w) (concreteExtCodeC (O :=
    atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA) _ (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).init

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
  compXB_exactX_on A (hop1EMF ℓ w) (concreteExtCodeC (O :=
    atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA) _ (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).finish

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
  compXB_exactX_on A (hop1EMF ℓ w) (concreteExtCodeC (O :=
    atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA) _ (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).handle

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
    exactX A E EC P_sat.init (.cons () .nil) ≤ 50000 := by
  refine (hop1Keygen_exactX_le_dynX hwWin hA qc _
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).init _).trans ?_
  rw [pSatKeygen_init_eq_fullLiftC S ℓ b qStart w (hwPos hwWin)]
  exact (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6) _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 (Env.cons (t := .unit) () .nil)).trans_le
    (dynX_ret0_le (ew0 _ _ rfl))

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
    ∀ s bOut, exactX A E EC P_sat.finish (.cons s (.cons bOut .nil)) ≤ 5000 := by
  dsimp only
  intro s bOut
  refine (hop1Keygen_exactX_le_dynX hwWin hA qc _
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).finish _).trans ?_
  change dynX _ _ _ (Env.cons (t := hop1KeygenSatStateTy S ℓ) s (.cons bOut .nil)) ≤ _
  rw [pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w (hwPos hwWin), rho_finish_keygen_state_eq_mapEnv S ℓ s bOut]
  exact (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6) _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.2 _).trans_le (dynX_ret0_le (ew0 _ _ rfl))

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
        hop1KFuel1 (sessionIOBound ℓ qep n) := by
  dsimp only
  intro s gq hKind hlen
  obtain ⟨sec, rfl⟩ : ∃ sec, gq = .inl (.inl (.roQuery sec)) := by
    rcases gq with (q_ki | _) | _
    · cases q_ki
      all_goals first | exact ⟨_, rfl⟩ | cases hKind
    · cases hKind
    · cases hKind
  have hcH := cliAdapterHop1KeygenPureSat_costAtS_roQuery_le S ℓ b qStart w (hwPos hwWin) s sec
  have hxs := hop1Keygen_exactX_handle_le_of_dynX (B := 97 * (n + 1) + 60000006) hwWin hA qc s
    (.inl (.inl (.roQuery sec))) (by
    let kq := keyIndQenc (ℓ := ℓ) (KeyIndQuery.roQuery (S := S) sec)
    change dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT) (.cons _ (.cons (.inl (.inl kq)) .nil)) ≤
      97 * (n + 1) + 60000006
    unfold cliAdapterHop1KeygenHandle
    refine dynX_caseSum0_inl (ew0 _ _ rfl) rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine dynX_caseSum0_inl (ew0 _ _ rfl) rfl
      (dynX_ite0_le (le_of_eq (exprWork_isRoQueryExpr_zero .v0 _ rfl))
        (fun _ => dynX_bind_query0_le ?_ (fun _ _ => dynX_ret0_le (ew0 _ _ rfl))) (fun hfalse => by cases hfalse))
    dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero, env_get_succ]
    rw [Nat.zero_add]
    exact e2eSiteD_ki_le ℓ w n hwWin qc hQ kq (encode_bh_ki_len_le (KeyIndQuery.roQuery (S := S) sec) hlen))
  have hw := hwWin.2
  unfold hop1KFuel1 bhQueryTD cliNatTSS sessionIOBound sessionGameAnsBound sessionAnsSlack
  linarith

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
        hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) := by
  dsimp only
  intro m s gq hReach _ hlen
  obtain ⟨hDrvBytes, hInstBytes, hOrigBytes⟩ := hR m s hReach
  let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
  have hcA := (costAtS_le_cost _ ρ).trans_eq
    (cliAdapterHop1KeygenPureSat_exact_metrics S ℓ b qStart w (hwPos hwWin)).2.1
  have hxs := hop1Keygen_exactX_handle_le_of_dynX hwWin hA qc s gq
    (dynX_e2e_handle_keygen_le S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQ _
      hDrvBytes hInstBytes hOrigBytes hlen)
  have hw := hwWin.2
  unfold hop1KeygenKFuel0 bhQueryTD cliNatTSS sessionIOBound sessionGameAnsBound sessionAnsSlack
  linarith

end PureSatPublicWrappers

end Computational.Proofs.LibsignalCli.Keygen.Hop1PureWireStep
