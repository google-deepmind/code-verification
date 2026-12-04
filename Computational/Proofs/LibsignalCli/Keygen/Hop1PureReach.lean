/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift -- proof-setup: allow-public-import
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
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Reachable State Invariant & Word-Width Fits for `keygen` Hop-1

Untrusted, proofs only (`Computational/Proofs/`).

Keygen mirror of `CliHop1PureBoundsReach` for `Hop1PureLift.cliAdapterHop1KeygenPureSat`:
1. Extended reachable-state invariant `Hop1KeygenReach` (`DrvKeygenMirrorBounded`,
   `DrvKeygenBytesBounded`, `InstTblBytesBounded`, and `OrigInstTblBytesBounded` for the 5th
   mirror field `origInstMetaTbl : .tbl (.opt (.prod U32 hdrT))`).
2. `exprFitsW` for all 13 new `E2EPureOp`s (`u32BeBytes`, `bytesTakeK`, `bytesDrop`, `bytesCat`,
   `bv256ToBytes32`, `u32Add`, `u32Sub`, `u8ToNat`, `bytesToPbytes`, `pbytesToBytes`,
   `bytesWiden`, `pu32ToU32`, `u32ToPu32`, `bytesLit`, `spqrParsePreamble`) and all keygen pure
   expressions (`clampScalar25519Expr`, `bv256LowU32Expr`, `shift*Expr`, `translateKeyInd*Expr`,
   `isUninitGenOpkExpr`, `stepBaseMirrorKeygenNonInitExpr`, `guardPromoteKeygenExpr`).
3. `compFitsW` on `init`, `finish`, and `handle` (`hop1Keygen_compFitsW_{init,finish,handle}`),
   including `.sample (.base E2EUnifBase.bv256) .unit` in `.initPrin` via
   `Hop1PureLift.compFitsW_fullLiftC_samp_iff`.
4. `Hop1KeygenReach` preservation on `init` and `handle` (`hop1KeygenReach_{init,step}`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (KeyIndResponse QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.SignalSession (stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery Bytes bhCtlUnStart e2eBhAdapterCodec e2eBhAdapterIface
  ofU8 toU8)
open CryptoVerification.E2E.Abstract (BhCliGA sessionIOBound)
open CryptoVerification.E2E.Costed (B BV256 BinStT E2EAdapterTag E2EPureOp E2EUnifBase FinT PB
  PU32 U8 U32 bundleOfV bundleT bundleV e2eAdapterCodec e2eAdapterIface e2eAdapterOps e2ePureOps
  e2eSig hdrOfV hdrT hdrV keyIndQT keyIndRT sidT smQT)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicPureOps atomicSig bits binStIo
  e2eEncodeSessionRecord ghostStIo keyIndRdec)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (castDen mapEnv mapTy toAtomicVal toDen ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (byte1ToNatE capOkBytesExpr cliQuery
  initRegIdExpr isEmptyBytesExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterInstMetaT
  adapterNoneSmRespExpr adapterPureOp)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (mem_gsupp_bind_iff
  mem_gsupp_pure_iff valFitsW_castDen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (BundleBytesBounded HdrBytesBounded
  Hop1AnsPredSpec Hop1WidthCore InstTblBytesBounded IsPureLeftOp e2eEnc hop1ActiveAns_valFitsW
  ofAtomicVal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterCompileIfaceR e2eBhAdapterCodecSat
  hop1ActiveTag)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (M_id_on M_on M_opk_on M_send_on M_spk_on)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (bv256LowU32Expr byteAt32ToNatExpr
  clampScalar25519Expr cliAdapterChArmKeygen cliAdapterDlArmKeygen cliAdapterHop1KeygenHandle
  cliAdapterHop1KeygenProg cliAdapterIjArmKeygen cliAdapterKeygenStateTy
  cliAdapterKiOrCtlArmHop1Keygen cliAdapterSmDispatchKeygen cliAdapterTrArmKeygen
  cliAliceUpdateStateKeygenExpr cliBobUpdateStateKeygenExpr drvMirrorKeygenTy
  guardPromoteKeygenExpr isUninitGenOpkExpr natToByte1Expr shiftBundleDownExpr shiftBundleUpExpr
  shiftHdrDownExpr shiftHdrUpExpr shiftPu32DownExpr shiftPu32UpExpr sidInitPrinExpr
  stepBaseMirrorKeygenNonInitExpr translateKeyIndQDownExpr translateKeyIndRUpExpr)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (SimpleCompWithSamp
  binStIo_e2eEncodeSessionRecord_three_mul_le bits_lt_256_of_lt_two_pow_192 clampSatGq
  cliAdapterHop1KeygenPureSat compFitsW_fullLiftC_samp_iff compFitsW_gsupp_valFitsW_samp
  compOps_cliAdapterHop1KeygenProg e2eAnsPred e2eAnsPred_ch_iff e2eAnsPred_cr_iff
  e2eAnsPred_ki_iff e2eAnsPred_tr_iff encode_bytes_length encode_e2eEncodeSessionRecord_length_le
  fullLiftC ghostStIo_three_mul_le gsupp_fullLiftC_samp_iff hdr_io_le_of_bounded
  hop1WidthCore_bounds ofAtomicVal_toAtomicVal pSatKeygen_finish_eq_fullLiftC
  pSatKeygen_handle_eq_fullLiftC pSatKeygen_init_eq_fullLiftC parsePreKeyWire_out_props
  partneredInnerBytes_length_le qenc_clampSatGq_props qenc_sat_eq_toAtomicVal
  simpleCompWithSamp_cliAdapterHop1KeygenProg splitWhisperWire_length_le toAtomicVal_ofAtomicVal
  toCompTag toCompTag_cod_eq valFitsW_toAtomicVal_iff wrapPreKeyWire_length_le
  wrapWhisperWire_length_le)

/-! ## §1. Keygen State Reachability Invariant (`Hop1KeygenReach`) -/

section ReachDefs

private theorem fits_of_lt_64 {w k : ℕ} (hwWin : RAMWordWindow w) (hk : k < 2 ^ 64) :
    Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hwWin.1)

private theorem e2eEnc_bytes_length {ℓ : ℕ} (k : ℕ+) (bs : Bytes) :
    (e2eEnc ℓ (.bytes k) bs).length = 9 * bs.length + 1 :=
  encode_bytes_length bs

private theorem e2eEnc_pbytes_length {ℓ : ℕ} (k : ℕ+) (pb : SignalPqxdh.Bytes) :
    (e2eEnc ℓ (.pbytes k) pb).length = 9 * pb.length + 1 :=
  bytes_encode_length pb

/-- List-length caps on the 4 online mirror lists inside `drvMirrorKeygenTy S ℓ`. -/
@[expose] def DrvKeygenMirrorBounded {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (d : (drvMirrorKeygenTy S ℓ).denote) : Prop :=
  d.1.length ≤ M_id_on S b ∧
  d.2.1.length ≤ M_spk_on S b ∧
  d.2.2.1.length ≤ M_opk_on S b ∧
  d.2.2.2.1.length ≤ M_send_on S b

/-- Byte-length bounds on the 4 online mirror lists inside `drvMirrorKeygenTy S ℓ`. -/
@[expose] def DrvKeygenBytesBounded (w : ℕ) {S : Setup} {ℓ : ℕ}
    (d : (drvMirrorKeygenTy S ℓ).denote) : Prop :=
  (∀ e ∈ d.1, e.2.1.length ≤ 15000) ∧
  (∀ e ∈ d.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
  (∀ e ∈ d.2.2.1, e.2.length ≤ 15000) ∧
  (∀ e ∈ d.2.2.2.1, BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)

/-- Byte-length bound on every `some (origRegIdA, hdr0)` entry in `origInstMetaTbl`. -/
@[expose] def OrigInstTblBytesBounded (w : ℕ) {ℓ : ℕ}
    (m : ℕ → Option ((U32 (ℓ := ℓ)).denote × (hdrT (ℓ := ℓ)).denote)) : Prop :=
  ∀ i, Fits w i → ∀ om, m i = some om → HdrBytesBounded 15000 om.2

/-- Atomic-signature state type of `cliAdapterHop1KeygenPureSat`. -/
abbrev hop1KeygenSatStateTy (S : Setup) (ℓ : ℕ) : Ty (atomicSig ℓ X25519Pt) :=
  mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (cliAdapterKeygenStateTy S ℓ)

theorem pSatKeygen_σ_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ = hop1KeygenSatStateTy S ℓ := rfl

/-- Reachable state invariant over `hop1KeygenSatStateTy S ℓ`. -/
@[expose] def Hop1KeygenReachState (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (s : (hop1KeygenSatStateTy S ℓ).denote) : Prop :=
  let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) (hop1KeygenSatStateTy S ℓ) s ∧
  DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2 ∧
  DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2 ∧
  InstTblBytesBounded w (ℓ := ℓ) s₀.1 ∧
  OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2

theorem hop1KeygenReachState_iff_e2e (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (s : (hop1KeygenSatStateTy S ℓ).denote) :
    Hop1KeygenReachState S ℓ b w s ↔
      let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
      ValFitsW w (e2eEnc ℓ) (cliAdapterKeygenStateTy S ℓ) s₀ ∧
      DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2 ∧
      DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2 ∧
      InstTblBytesBounded w (ℓ := ℓ) s₀.1 ∧
      OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2 := by
  dsimp only [Hop1KeygenReachState]
  have hs := toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  have h1 : ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) (hop1KeygenSatStateTy S ℓ) s =
      ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) (hop1KeygenSatStateTy S ℓ)
        (toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ)
          (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)) := by
    rw [hs]
  rw [h1]
  exact and_congr_left' (valFitsW_toAtomicVal_iff ℓ w (cliAdapterKeygenStateTy S ℓ) _)

/-- Step-indexed reachable state invariant for `cliAdapterHop1KeygenPureSat`. -/
@[expose] def Hop1KeygenReach (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w)
    (_m : ℕ) (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote) : Prop :=
  Hop1KeygenReachState S ℓ b w (castDen (pSatKeygen_σ_eq S ℓ b qStart w hw0) s)

theorem hop1KeygenReach_valFitsW {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart w : ℕ} {hw0 : 0 < w}
    {m : ℕ} {s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote}
    (h : Hop1KeygenReach S ℓ b qStart w hw0 m s) :
    ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
      (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ s :=
  (valFitsW_castDen (pSatKeygen_σ_eq S ℓ b qStart w hw0) s).2 h.1

theorem rho_finish_keygen_state_eq_mapEnv (S : Setup) (ℓ : ℕ)
    (s : (hop1KeygenSatStateTy S ℓ).denote) (bOut : Bool) :
    (Env.cons s (.cons bOut .nil) : Env [hop1KeygenSatStateTy S ℓ, .bool]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) (.cons bOut .nil) :
        Env [cliAdapterKeygenStateTy S ℓ, .bool]) := by
  have hs := toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  dsimp only [mapEnv]
  exact congrArg₂ Env.cons hs.symm rfl

theorem rho_handle_keygen_state_eq_mapEnv (S : Setup) (ℓ w : ℕ)
    (s : (hop1KeygenSatStateTy S ℓ).denote)
    (gq : (BhCliGA S ℓ).Domain) :
    (Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil) :
      Env [hop1KeygenSatStateTy S ℓ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
        (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil) :
        Env [cliAdapterKeygenStateTy S ℓ,
          (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) := by
  have hs := toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  have hq := qenc_sat_eq_toAtomicVal S ℓ w gq
  dsimp only [mapEnv]
  exact congrArg₂ Env.cons hs.symm (congrArg₂ Env.cons hq rfl)

end ReachDefs

/-! ## §2. Pure-Op & Expression `exprFitsW` Helpers (Old + 13 Keygen Ops) -/

section OpAndExprFits

private theorem fits_pbytesEq_headroom {w a b : ℕ} (hwWin : RAMWordWindow w)
    (ha : a ≤ 15000) (hb : b ≤ 2 ^ (w - 20)) :
    Fits w (opFitsK * w * (1 + ((a + 31) / 32 + 1) + ((b + 31) / 32 + 1) + 1 + 1)) := by
  show opFitsK * w * (1 + ((a + 31) / 32 + 1) + ((b + 31) / 32 + 1) + 1 + 1) < 2 ^ w
  have hw64 : 64 ≤ w := hwWin.1
  have hw192 : w ≤ 192 := hwWin.2
  have hpow20 : 2 ^ w = 1048576 * 2 ^ (w - 20) := by
    have hwEq : w = 20 + (w - 20) := by omega
    have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    conv_lhs => rw [hwEq, Nat.pow_add, h20]
  have h44 : 2 ^ 44 ≤ 2 ^ (w - 20) := Nat.pow_le_pow_right (by decide) (by omega)
  have h44_num : 1500000 ≤ 2 ^ 44 := by norm_num
  have hkw : opFitsK * w ≤ 3072 := by unfold opFitsK; omega
  have hinner : 1 + ((a + 31) / 32 + 1) + ((b + 31) / 32 + 1) + 1 + 1 ≤
      475 + 2 ^ (w - 20) / 32 := by
    generalize 2 ^ (w - 20) = P at hb
    omega
  have hmul : opFitsK * w * (1 + ((a + 31) / 32 + 1) + ((b + 31) / 32 + 1) + 1 + 1) ≤
      3072 * (475 + 2 ^ (w - 20) / 32) := Nat.mul_le_mul hkw hinner
  have h44_le : 1500000 ≤ 2 ^ (w - 20) := h44_num.trans h44
  generalize 2 ^ (w - 20) = P at hpow20 h44_le hmul
  omega

private theorem fits_small_op_io {w io : ℕ} (hwWin : RAMWordWindow w) (hio : io ≤ 1024) :
    Fits w (opFitsK * w * (io + 1)) := by
  show opFitsK * w * (io + 1) < 2 ^ w
  have hw192 : w ≤ 192 := hwWin.2
  have h1 : opFitsK * w * (io + 1) ≤ 16 * 192 * 1025 := by
    unfold opFitsK; exact Nat.mul_le_mul (by omega) (by omega)
  exact fits_of_lt_64 hwWin (lt_of_le_of_lt h1 (by norm_num))

private theorem valFitsW_hdr_of_bounded {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {h : (hdrT (ℓ := ℓ)).denote} (hh : HdrBytesBounded 15000 h) :
    ValFitsW w (e2eEnc ℓ) hdrT h := by
  obtain ⟨h1, h2, h3⟩ := hh
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have fpb : ∀ {k : ℕ+} {pb : SignalPqxdh.Bytes}, pb.length ≤ 15000 →
      ValFitsW w (e2eEnc ℓ) (PB k) pb := by
    intro k pb hlen
    change Fits w (e2eEnc ℓ (.pbytes k) pb).length
    rw [e2eEnc_pbytes_length]
    exact fits_of_lt_64 hwWin (by omega)
  refine ⟨fpb h1, fpb h2, f32, ?_, f32, fpb h3⟩
  cases h.2.2.2.1 with
  | none => trivial
  | some _ => exact f32

private theorem bundleBytesBounded_of_encode_le {ℓ K : ℕ}
    (b : SignalPqxdh.PreKeyBundleInput)
    (hLen : (BitCodec.encode b).length ≤ 9 * K + 1) :
    BundleBytesBounded K (bundleV (ℓ := ℓ) b) := by
  have henc : (BitCodec.encode b).length =
      (BitCodec.encode b.ikB).length +
      (BitCodec.encode b.spkId).length +
      (BitCodec.encode b.spkB).length +
      (BitCodec.encode b.spkSig).length +
      (BitCodec.encode b.opkB?).length +
      (BitCodec.encode b.pqspkId).length +
      (BitCodec.encode b.pqspkB).length +
      (BitCodec.encode b.pqspkSig).length := by
    change (BitCodec.encode b.ikB ++ BitCodec.encode b.spkId ++ BitCodec.encode b.spkB ++
      BitCodec.encode b.spkSig ++ BitCodec.encode b.opkB? ++ BitCodec.encode b.pqspkId ++
      BitCodec.encode b.pqspkB ++ BitCodec.encode b.pqspkSig).length = _
    simp only [List.length_append]
  rw [bytes_encode_length, bytes_encode_length, bytes_encode_length,
    bytes_encode_length, bytes_encode_length] at henc
  dsimp only [BundleBytesBounded, bundleV]
  refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
  intro p hp
  have hbopk : b.opkB? = some p := hp
  rw [hbopk] at henc
  have hopk_len : (BitCodec.encode (some p)).length = 1 + 32 + (9 * p.2.length + 1) := by
    change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length = _
    simp only [List.length_cons, List.length_append]
    rw [bytes_encode_length p.2]
    have hp1 : (BitCodec.encode p.1).length = 32 := rfl
    omega
  rw [hopk_len] at henc
  omega

private theorem hdrBytesBounded_of_encode_le {ℓ K : ℕ}
    (h : SignalPqxdh.HandshakeHdr)
    (hLen : (BitCodec.encode h).length ≤ 9 * K + 1) :
    HdrBytesBounded K (hdrV (ℓ := ℓ) h) := by
  have henc : (BitCodec.encode h).length =
      (BitCodec.encode h.ikAPk).length +
      (BitCodec.encode h.ekAPk).length +
      (BitCodec.encode h.spkId).length +
      (BitCodec.encode h.opkId?).length +
      (BitCodec.encode h.pqspkId).length +
      (BitCodec.encode h.kemCt).length := by
    change (BitCodec.encode h.ikAPk ++ BitCodec.encode h.ekAPk ++ BitCodec.encode h.spkId ++
      BitCodec.encode h.opkId? ++ BitCodec.encode h.pqspkId ++ BitCodec.encode h.kemCt).length = _
    simp only [List.length_append]
  rw [bytes_encode_length, bytes_encode_length, bytes_encode_length] at henc
  dsimp only [HdrBytesBounded, hdrV]
  exact ⟨by omega, by omega, by omega⟩

/-- Extended byte-length bounds on `keyIndRdec kr` (adds `.corrResp` and `.spkSkResp` for
`clampScalar25519Expr` in `translateKeyIndRUpExpr`). -/
theorem keyIndRdec_bytes_le_15000_keygen {ℓ : ℕ}
    (kr : (keyIndRT (ℓ := ℓ)).denote)
    (hkr : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) kr)).length ≤ 2 ^ 17) :
    (∀ ik s, kr = .inr (.inl (ik, s)) → ik.length ≤ 15000) ∧
    (∀ pk, kr = .inr (.inr (.inl pk)) → pk.length ≤ 15000) ∧
    (∀ ik s, kr = .inr (.inr (.inr (.inl (ik, s)))) → ik.length ≤ 15000 ∧ s.length ≤ 15000) ∧
    (∀ bnd, kr = .inr (.inr (.inr (.inr (.inl bnd)))) →
      bnd.2.2.1.length ≤ 15000 ∧ bnd.2.2.2.2.2.2.1.length ≤ 15000) ∧
    (∀ h, kr = .inr (.inr (.inr (.inr (.inr (.inl h))))) → HdrBytesBounded 15000 h) ∧
    (∀ sk, kr = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) →
      sk.length ≤ 15000) := by
  have h15k : 2 ^ 17 ≤ 9 * 15000 + 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ik s rfl
    dsimp only [keyIndRdec] at hkr
    have henc : (BitCodec.encode (KeyIndResponse.initPrinResp ik s)).length =
        (BitCodec.encode (1 : ℕ)).length + (9 * ik.length + 1) + (9 * s.length + 1) := by
      change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode ik ++ BitCodec.encode s).length = _
      simp only [List.length_append]
      rw [bytes_encode_length ik, bytes_encode_length s]
    generalize (2 : ℕ) ^ 17 = P17 at h15k hkr
    omega
  · rintro pk rfl
    dsimp only [keyIndRdec] at hkr
    have henc : (BitCodec.encode (KeyIndResponse.pkResp pk)).length =
        (BitCodec.encode (2 : ℕ)).length + (9 * pk.length + 1) := by
      change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length = _
      simp only [List.length_append]
      rw [bytes_encode_length pk]
    generalize (2 : ℕ) ^ 17 = P17 at h15k hkr
    omega
  · rintro ik s rfl
    dsimp only [keyIndRdec] at hkr
    have henc : (BitCodec.encode (KeyIndResponse.corrResp ik s)).length =
        (BitCodec.encode (3 : ℕ)).length + (9 * ik.length + 1) + (9 * s.length + 1) := by
      change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode ik ++ BitCodec.encode s).length = _
      simp only [List.length_append]
      rw [bytes_encode_length ik, bytes_encode_length s]
    generalize (2 : ℕ) ^ 17 = P17 at h15k hkr
    omega
  · rintro bnd rfl
    dsimp only [keyIndRdec] at hkr
    let b0 := bundleOfV (ℓ := ℓ) bnd
    have henc : (BitCodec.encode (KeyIndResponse.bundleResp b0)).length =
        (BitCodec.encode (4 : ℕ)).length + (BitCodec.encode b0).length := by
      change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode b0).length = _
      simp only [List.length_append]
    have hkr' : (BitCodec.encode (KeyIndResponse.bundleResp b0)).length ≤ 2 ^ 17 := hkr
    rw [henc] at hkr'
    have hbnd := bundleBytesBounded_of_encode_le (ℓ := ℓ) (K := 15000) b0 (by omega)
    exact ⟨hbnd.2.1, hbnd.2.2.2.2.1⟩
  · rintro h rfl
    dsimp only [keyIndRdec] at hkr
    let h0 := hdrOfV (ℓ := ℓ) h
    have henc : (BitCodec.encode (KeyIndResponse.hdrResp h0)).length =
        (BitCodec.encode (5 : ℕ)).length + (BitCodec.encode h0).length := by
      change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode h0).length = _
      simp only [List.length_append]
    have hkr' : (BitCodec.encode (KeyIndResponse.hdrResp h0)).length ≤ 2 ^ 17 := hkr
    rw [henc] at hkr'
    exact hdrBytesBounded_of_encode_le (ℓ := ℓ) (K := 15000) h0 (by omega)
  · rintro sk rfl
    dsimp only [keyIndRdec] at hkr
    have henc : (BitCodec.encode (KeyIndResponse.spkSkResp sk)).length =
        (BitCodec.encode (10 : ℕ)).length + (9 * sk.length + 1) := by
      change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length = _
      simp only [List.length_append]
      rw [bytes_encode_length sk]
    generalize (2 : ℕ) ^ 17 = P17 at h15k hkr
    omega

private theorem exprFitsW_caseSum_of {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Γ : List (Ty S₀)} {t₁ t₂ u : Ty S₀}
    {e : Expr O Γ (.sum t₁ t₂)} {l : Expr O (t₁ :: Γ) u} {r : Expr O (t₂ :: Γ) u} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ)
    (hl : ∀ x, exprFitsW w enc l (.cons x ρ))
    (hr : ∀ y, exprFitsW w enc r (.cons y ρ)) :
    exprFitsW w enc (.caseSum e l r) ρ := by
  refine ⟨he, ?_⟩
  cases e.eval ρ with
  | inl x => exact hl x
  | inr y => exact hr y

private theorem exprFitsW_caseSum_eq {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Γ : List (Ty S₀)} {t₁ t₂ u : Ty S₀}
    {e : Expr O Γ (.sum t₁ t₂)} {l : Expr O (t₁ :: Γ) u} {r : Expr O (t₂ :: Γ) u} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ)
    (hl : ∀ x, e.eval ρ = .inl x → exprFitsW w enc l (.cons x ρ))
    (hr : ∀ y, e.eval ρ = .inr y → exprFitsW w enc r (.cons y ρ)) :
    exprFitsW w enc (.caseSum e l r) ρ := by
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr y => exact hr y h

private theorem exprFitsW_caseOpt_of {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Γ : List (Ty S₀)} {t u : Ty S₀}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ)
    (hn : exprFitsW w enc n ρ)
    (hs : ∀ x, exprFitsW w enc s (.cons x ρ)) :
    exprFitsW w enc (.caseOpt e n s) ρ := by
  refine ⟨he, ?_⟩
  cases e.eval ρ with
  | none => exact hn
  | some x => exact hs x

private theorem exprFitsW_caseOpt_eq {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Γ : List (Ty S₀)} {t u : Ty S₀}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ)
    (hn : exprFitsW w enc n ρ)
    (hs : ∀ x, e.eval ρ = some x → exprFitsW w enc s (.cons x ρ)) :
    exprFitsW w enc (.caseOpt e n s) ρ := by
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | none => exact hn
  | some x => exact hs x h

private theorem exprFitsW_ite_of {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Γ : List (Ty S₀)} {u : Ty S₀}
    {c : Expr O Γ .bool} {a b : Expr O Γ u} {ρ : Env Γ}
    (hc : exprFitsW w enc c ρ)
    (ha : exprFitsW w enc a ρ)
    (hb : exprFitsW w enc b ρ) :
    exprFitsW w enc (.ite c a b) ρ := by
  refine ⟨hc, ?_⟩
  cases c.eval ρ <;> [exact hb; exact ha]

private theorem exprFitsW_ite_eq {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Γ : List (Ty S₀)} {u : Ty S₀}
    {c : Expr O Γ .bool} {a b : Expr O Γ u} {ρ : Env Γ}
    (hc : exprFitsW w enc c ρ)
    (ha : c.eval ρ = true → exprFitsW w enc a ρ)
    (hb : c.eval ρ = false → exprFitsW w enc b ρ) :
    exprFitsW w enc (.ite c a b) ρ := by
  refine ⟨hc, ?_⟩
  cases h : c.eval ρ <;> [exact hb h; exact ha h]

private theorem exprFitsW_letE_of {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Γ : List (Ty S₀)} {t u : Ty S₀}
    {a : Expr O Γ t} {b : Expr O (t :: Γ) u} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ)
    (hb : exprFitsW w enc b (.cons (a.eval ρ) ρ)) :
    exprFitsW w enc (.letE a b) ρ := ⟨ha, hb⟩

private theorem exprFitsW_adapterPureOp {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (p : E2EPureOp)
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p))
    (ρ : Env Γ)
    (ha : exprFitsW w (e2eEnc ℓ) a ρ)
    (hVal : ValFitsW w (e2eEnc ℓ) ((e2ePureOps ℓ).cod p) ((e2ePureOps ℓ).eval p (a.eval ρ)))
    (hIo : Fits w (opFitsK * w * ((e2ePureOps ℓ).ioW p (a.eval ρ) + 1))) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp p a) ρ :=
  ⟨ha, hVal, hIo⟩

-- Existing small-op `exprFitsW` helpers
private theorem op_fits_finEq {ℓ w m : ℕ} (hwWin : RAMWordWindow w) (hm : m ≤ 2 ^ 32)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (FinT m) (FinT m))}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.finEq m) a) ρ := by
  refine exprFitsW_adapterPureOp (.finEq m) a ρ ha trivial ?_
  rcases a.eval ρ with ⟨x, y⟩
  have hx : bits x.val / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le x.isLt (hm.trans (by norm_num)))
  have hy : bits y.val / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le y.isLt (hm.trans (by norm_num)))
  refine fits_small_op_io hwWin ?_
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_finVal {ℓ w m : ℕ} (hwWin : RAMWordWindow w) (hm : m ≤ 2 ^ 32)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (FinT m)}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.finVal m) a) ρ ∧ Fits w (a.eval ρ).val := by
  have hxFit : Fits w (a.eval ρ).val :=
    fits_of_lt_64 hwWin (lt_of_lt_of_le (a.eval ρ).isLt (hm.trans (by norm_num)))
  have hx : bits (a.eval ρ).val / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le (a.eval ρ).isLt (hm.trans (by norm_num)))
  refine ⟨exprFitsW_adapterPureOp (.finVal m) a ρ ha hxFit ?_, hxFit⟩
  refine fits_small_op_io hwWin ?_
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_pu32OfNat {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hv : Fits w (a.eval ρ)) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .pu32OfNat a) ρ := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have hb : bits (a.eval ρ) / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hwWin.2))
  refine exprFitsW_adapterPureOp .pu32OfNat a ρ ha f32 (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_u32OfNat {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hv : Fits w (a.eval ρ)) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32OfNat a) ρ := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have hb : bits (a.eval ρ) / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hwWin.2))
  refine exprFitsW_adapterPureOp .u32OfNat a ρ ha f32 (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_pu32ToNat {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ PU32}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .pu32ToNat a) ρ := by
  have hu : (a.eval ρ).toNat < 2 ^ 32 := (a.eval ρ).toBitVec.isLt
  have huFit : Fits w (a.eval ρ).toNat := fits_of_lt_64 hwWin (lt_of_lt_of_le hu (by norm_num))
  have hb : bits (a.eval ρ).toNat / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hu (by norm_num))
  refine exprFitsW_adapterPureOp .pu32ToNat a ρ ha huFit (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_pu32Eq {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod PU32 PU32)}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .pu32Eq a) ρ := by
  refine exprFitsW_adapterPureOp .pu32Eq a ρ ha trivial (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_u32Lit {ℓ w : ℕ} (hwWin : RAMWordWindow w) (v : BitVec 32)
    {Γ : List (Ty (e2eSig ℓ))} {ρ : Env Γ} :
    exprFitsW w (e2eEnc ℓ)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.u32Lit v) .unit) ρ := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  refine exprFitsW_adapterPureOp (.u32Lit v) .unit ρ trivial f32 (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_pbytesEq {ℓ w : ℕ} (hwWin : RAMWordWindow w) (m₁ m₂ : ℕ+)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (PB m₁) (PB m₂))}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ)
    (h1 : (a.eval ρ).1.length ≤ 15000) (h2 : (a.eval ρ).2.length ≤ 2 ^ (w - 20)) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.pbytesEq m₁ m₂) a) ρ := by
  refine exprFitsW_adapterPureOp (.pbytesEq m₁ m₂) a ρ ha trivial ?_
  rcases h : a.eval ρ with ⟨x, y⟩
  rw [h] at h1 h2
  simpa only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io] using fits_pbytesEq_headroom hwWin h1 h2

-- 13 new keygen pure ops
private theorem op_fits_pu32ToU32 {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ PU32}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .pu32ToU32 a) ρ := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  refine exprFitsW_adapterPureOp .pu32ToU32 a ρ ha f32 (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_u32ToPu32 {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ U32}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32ToPu32 a) ρ := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  refine exprFitsW_adapterPureOp .u32ToPu32 a ρ ha f32 (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_u32Add {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod U32 U32)}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32Add a) ρ := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  refine exprFitsW_adapterPureOp .u32Add a ρ ha f32 (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_u32Sub {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod U32 U32)}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32Sub a) ρ := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  refine exprFitsW_adapterPureOp .u32Sub a ρ ha f32 (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_u8ToNat {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ U8}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .u8ToNat a) ρ := by
  have hu : (a.eval ρ).toNat < 256 := (a.eval ρ).isLt
  have huFit : Fits w (a.eval ρ).toNat := fits_of_lt_64 hwWin (lt_of_lt_of_le hu (by norm_num))
  have hb : bits (a.eval ρ).toNat / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hu (by norm_num))
  refine exprFitsW_adapterPureOp .u8ToNat a ρ ha huFit (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_u32BeBytes {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ U32}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32BeBytes a) ρ := by
  have hlen : (_root_.CryptoGames.HMAC.toBEBytes 4 (a.eval ρ)).length = 4 := by
    simp [_root_.CryptoGames.HMAC.toBEBytes]
  have hval : ValFitsW w (e2eEnc ℓ) (B 4) (_root_.CryptoGames.HMAC.toBEBytes 4 (a.eval ρ)) := by
    change Fits w (e2eEnc ℓ (.bytes 4) _).length
    rw [e2eEnc_bytes_length, hlen]
    exact fits_of_lt_64 hwWin (by norm_num)
  refine exprFitsW_adapterPureOp .u32BeBytes a ρ ha hval (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  rw [hlen]; omega

private theorem op_fits_bv256ToBytes32 {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ BV256}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .bv256ToBytes32 a) ρ := by
  have hlen : (_root_.CryptoGames.HMAC.keyToBytes32 (a.eval ρ)).length = 32 := by
    simp [_root_.CryptoGames.HMAC.keyToBytes32]
  have hval : ValFitsW w (e2eEnc ℓ) (B 32) (_root_.CryptoGames.HMAC.keyToBytes32 (a.eval ρ)) := by
    change Fits w (e2eEnc ℓ (.bytes 32) _).length
    rw [e2eEnc_bytes_length, hlen]
    exact fits_of_lt_64 hwWin (by norm_num)
  refine exprFitsW_adapterPureOp .bv256ToBytes32 a ρ ha hval (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  rw [hlen]; omega

private theorem op_fits_bytesLit_small {ℓ w : ℕ} (hwWin : RAMWordWindow w) (m : ℕ+) (v : Bytes)
    (hv : v.length ≤ 32) {Γ : List (Ty (e2eSig ℓ))} {ρ : Env Γ} :
    exprFitsW w (e2eEnc ℓ)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesLit m v) .unit) ρ := by
  have hval : ValFitsW w (e2eEnc ℓ) (B m) v := by
    change Fits w (e2eEnc ℓ (.bytes m) v).length
    rw [e2eEnc_bytes_length]
    exact fits_of_lt_64 hwWin (by omega)
  refine exprFitsW_adapterPureOp (.bytesLit m v) .unit ρ trivial hval (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_bytesWiden_small {ℓ w : ℕ} (hwWin : RAMWordWindow w) (m d : ℕ+)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B m)}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesWiden m d) a) ρ := by
  have hval : ValFitsW w (e2eEnc ℓ) (B (m + d)) (a.eval ρ) := by
    change Fits w (e2eEnc ℓ (.bytes (m + d)) _).length
    rw [e2eEnc_bytes_length]
    exact fits_of_lt_64 hwWin (by omega)
  refine exprFitsW_adapterPureOp (.bytesWiden m d) a ρ ha hval (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_bytesDrop_small {ℓ w : ℕ} (hwWin : RAMWordWindow w) (m : ℕ+)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod .nat (B m))}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ)
    (hk : (a.eval ρ).1 ≤ 32) (hlen : (a.eval ρ).2.length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesDrop m) a) ρ := by
  have hd : ((a.eval ρ).2.drop (a.eval ρ).1).length ≤ 32 := by simp; omega
  have hb : bits (a.eval ρ).1 / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_le_of_lt hk (by norm_num))
  have hval : ValFitsW w (e2eEnc ℓ) (B m) ((a.eval ρ).2.drop (a.eval ρ).1) := by
    change Fits w (e2eEnc ℓ (.bytes m) _).length
    rw [e2eEnc_bytes_length]
    exact fits_of_lt_64 hwWin (by omega)
  refine exprFitsW_adapterPureOp (.bytesDrop m) a ρ ha hval (fits_small_op_io hwWin ?_)
  rcases h : a.eval ρ with ⟨k, bs⟩
  rw [h] at hk hlen hd hb
  dsimp only at hk hlen hd hb
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_bytesTakeK_small {ℓ w : ℕ} (hwWin : RAMWordWindow w) (m k : ℕ+)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B m)}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesTakeK m k) a) ρ := by
  have ht : ((a.eval ρ).take k).length ≤ 32 := (List.length_take_le' _ _).trans hlen
  have hval : ValFitsW w (e2eEnc ℓ) (B k) ((a.eval ρ).take k) := by
    change Fits w (e2eEnc ℓ (.bytes k) _).length
    rw [e2eEnc_bytes_length]
    exact fits_of_lt_64 hwWin (by omega)
  refine exprFitsW_adapterPureOp (.bytesTakeK m k) a ρ ha hval (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_bytesCat_small {ℓ w : ℕ} (hwWin : RAMWordWindow w) (m n : ℕ+)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (B m) (B n))}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ)
    (h1 : (a.eval ρ).1.length ≤ 32) (h2 : (a.eval ρ).2.length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesCat m n) a) ρ := by
  have hc : ((a.eval ρ).1 ++ (a.eval ρ).2).length ≤ 64 := by rw [List.length_append]; omega
  have hval : ValFitsW w (e2eEnc ℓ) (B (m + n)) ((a.eval ρ).1 ++ (a.eval ρ).2) := by
    change Fits w (e2eEnc ℓ (.bytes (m + n)) _).length
    rw [e2eEnc_bytes_length]
    exact fits_of_lt_64 hwWin (by omega)
  refine exprFitsW_adapterPureOp (.bytesCat m n) a ρ ha hval (fits_small_op_io hwWin ?_)
  rcases h : a.eval ρ with ⟨x, y⟩
  rw [h] at h1 h2 hc
  dsimp only at h1 h2 hc
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_spqrParsePreamble_small {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .spqrParsePreamble a) ρ := by
  have f8 : Fits w 8 := fits_of_lt_64 hwWin (by norm_num)
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have f64 : Fits w 64 := fits_of_lt_64 hwWin (by norm_num)
  refine exprFitsW_adapterPureOp .spqrParsePreamble a ρ ha ?_ (fits_small_op_io hwWin ?_)
  · dsimp only [e2ePureOps, E2EPureOp.eval]
    cases CryptoVerification.LibsignalSpqrV1.msgPreamble (a.eval ρ) with
    | error _ => trivial
    | ok p =>
        refine ⟨f8, f64, f32, ?_⟩
        change Fits w (e2eEnc ℓ (.bytes 32) (p.remaining.take (a.eval ρ).length)).length
        rw [e2eEnc_bytes_length]
        have hr : (p.remaining.take (a.eval ρ).length).length ≤ 32 :=
          (List.length_take_le _ _).trans hlen
        exact fits_of_lt_64 hwWin (by omega)
  · change ((e2ePureOps ℓ).dom .spqrParsePreamble).io (a.eval ρ) +
      ((e2ePureOps ℓ).cod .spqrParsePreamble).io
        ((e2ePureOps ℓ).eval .spqrParsePreamble (a.eval ρ)) ≤ 1024
    have hdom : ((e2ePureOps ℓ).dom .spqrParsePreamble).io (a.eval ρ) =
        ((a.eval ρ).length + 31) / 32 + 1 := rfl
    rw [hdom]
    dsimp only [e2ePureOps, E2EPureOp.eval]
    cases CryptoVerification.LibsignalSpqrV1.msgPreamble (a.eval ρ) with
    | error _ =>
        have hcod : ((e2ePureOps ℓ).cod .spqrParsePreamble).io none = 1 := rfl
        rw [hcod]; omega
    | ok p =>
        have hr : (p.remaining.take (a.eval ρ).length).length ≤ 32 :=
          (List.length_take_le _ _).trans hlen
        have hcod : ((e2ePureOps ℓ).cod .spqrParsePreamble).io
            (some (p.version, (p.epoch, (p.index, p.remaining.take (a.eval ρ).length)))) =
            1 + (1 + 1 + (1 + 1 + (1 + 1 +
              (((p.remaining.take (a.eval ρ).length).length + 31) / 32 + 1)))) := rfl
        rw [hcod]; omega

private theorem op_fits_pbytesToBytes_15000 {ℓ w : ℕ} (hwWin : RAMWordWindow w) (m : ℕ+)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (PB m)}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 15000) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.pbytesToBytes m) a) ρ := by
  have hou : (ofU8 (a.eval ρ)).length = (a.eval ρ).length := by simp [ofU8]
  have hval : ValFitsW w (e2eEnc ℓ) (B m) (ofU8 (a.eval ρ)) := by
    change Fits w (e2eEnc ℓ (.bytes m) (ofU8 (a.eval ρ))).length
    rw [e2eEnc_bytes_length, hou]
    exact fits_of_lt_64 hwWin (by omega)
  refine exprFitsW_adapterPureOp (.pbytesToBytes m) a ρ ha hval (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  rw [hou]; omega

private theorem op_fits_bytesToPbytes_small {ℓ w : ℕ} (hwWin : RAMWordWindow w) (m : ℕ+)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B m)}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesToPbytes m) a) ρ := by
  have htu : (toU8 (a.eval ρ)).length = (a.eval ρ).length := by simp [toU8]
  have hval : ValFitsW w (e2eEnc ℓ) (PB m) (toU8 (a.eval ρ)) := by
    change Fits w (e2eEnc ℓ (.pbytes m) (toU8 (a.eval ρ))).length
    rw [e2eEnc_pbytes_length, htu]
    exact fits_of_lt_64 hwWin (by omega)
  refine exprFitsW_adapterPureOp (.bytesToPbytes m) a ρ ha hval (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  rw [htu]; omega

private theorem op_fits_bytesLen_15000 {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)}
    {ρ : Env Γ} (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 15000) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesLen 32) a) ρ := by
  have hv : Fits w (a.eval ρ).length := fits_of_lt_64 hwWin (by omega)
  have hb : bits (a.eval ρ).length / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_le_of_lt hlen (by norm_num))
  refine exprFitsW_adapterPureOp (.bytesLen 32) a ρ ha hv (fits_small_op_io hwWin ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

-- Keygen pure expression `exprFitsW` helpers
private theorem exprFitsW_byte1ToNatE {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 1)) (ρ : Env Γ)
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ 1) :
    exprFitsW w (e2eEnc ℓ) (byte1ToNatE e) ρ ∧ ((byte1ToNatE e).eval ρ : ℕ) < 256 := by
  have f0 : Fits w 0 := fits_of_lt_64 hwWin (by norm_num)
  let eLit : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 2) :=
    adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit
  have hLit : exprFitsW w (e2eEnc ℓ) eLit ρ :=
    op_fits_bytesLit_small (ℓ := ℓ) hwWin 2 [1#8, 0#8] (by decide) (ρ := ρ)
  let eCat : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 3) :=
    adapterPureOp (.bytesCat 1 2) (.pair e eLit)
  have hCat : exprFitsW w (e2eEnc ℓ) eCat ρ :=
    op_fits_bytesCat_small hwWin 1 2 (a := .pair e eLit) (ρ := ρ) ⟨he, hLit⟩
      (by change (e.eval ρ).length ≤ 32; omega)
      (by change ([1#8, 0#8] : Bytes).length ≤ 32; decide)
  have hCatLen : (eCat.eval ρ).length ≤ 32 := by
    change (e.eval ρ ++ [1#8, 0#8]).length ≤ 32
    rw [List.length_append]; simp; omega
  have hWid := op_fits_bytesWiden_small hwWin 3 29 hCat hCatLen
  have hPre := op_fits_spqrParsePreamble_small hwWin hWid hCatLen
  unfold byte1ToNatE
  refine ⟨exprFitsW_caseOpt_of hPre f0 (fun _ => op_fits_u8ToNat hwWin trivial), ?_⟩
  dsimp only [Expr.eval]
  cases hEv : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .spqrParsePreamble
      (adapterPureOp (.bytesWiden 3 29) eCat)).eval ρ with
  | none => norm_num
  | some p =>
      change p.1.toNat < 256
      exact p.1.isLt

private theorem exprFitsW_byteAt32ToNatExpr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (bs : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)) (ρ : Env Γ)
    (k : ℕ) (hk : k ≤ 32)
    (hbs : exprFitsW w (e2eEnc ℓ) bs ρ) (hlen : (bs.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (byteAt32ToNatExpr bs k) ρ ∧ ((byteAt32ToNatExpr bs k).eval ρ : ℕ) < 256 := by
  have fk : Fits w k := fits_of_lt_64 hwWin (by omega)
  have hDrop := op_fits_bytesDrop_small hwWin 32 (a := .pair (.nat k) bs) (ρ := ρ) ⟨fk, hbs⟩ hk hlen
  have hDropLen : ((adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesDrop 32)
      (.pair (.nat k) bs)).eval ρ).length ≤ 32 := by
    change ((bs.eval ρ).drop k).length ≤ 32
    simp; omega
  have hTake := op_fits_bytesTakeK_small hwWin 32 1 hDrop hDropLen
  have hTakeLen : ((adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesTakeK 32 1)
      (adapterPureOp (.bytesDrop 32) (.pair (.nat k) bs))).eval ρ).length ≤ 1 := by
    change (((bs.eval ρ).drop k).take 1).length ≤ 1
    exact List.length_take_le _ _
  unfold byteAt32ToNatExpr
  exact exprFitsW_byte1ToNatE hwWin _ ρ hTake hTakeLen

private theorem exprFitsW_natToByte1Expr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (n : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (ρ : Env Γ)
    (hn : exprFitsW w (e2eEnc ℓ) n ρ) (hv : Fits w (n.eval ρ)) :
    exprFitsW w (e2eEnc ℓ) (natToByte1Expr n) ρ ∧ ((natToByte1Expr n).eval ρ).length ≤ 1 := by
  have f3 : Fits w 3 := fits_of_lt_64 hwWin (by norm_num)
  let eU : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ U32 := adapterPureOp .u32OfNat n
  have hU : exprFitsW w (e2eEnc ℓ) eU ρ := op_fits_u32OfNat hwWin hn hv
  let eBe : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 4) := adapterPureOp .u32BeBytes eU
  have hBe : exprFitsW w (e2eEnc ℓ) eBe ρ := op_fits_u32BeBytes hwWin hU
  have hBeLen : (eBe.eval ρ).length ≤ 32 := by
    change (_root_.CryptoGames.HMAC.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).length ≤ 32
    simp [_root_.CryptoGames.HMAC.toBEBytes]
  have hDrop := op_fits_bytesDrop_small hwWin 4 (a := .pair (.nat 3) eBe) (ρ := ρ)
    ⟨f3, hBe⟩ (show (3 : ℕ) ≤ 32 by decide) hBeLen
  have hDropLen : ((adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesDrop 4)
      (.pair (.nat 3) eBe)).eval ρ).length ≤ 32 := by
    change ((_root_.CryptoGames.HMAC.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3).length ≤ 32
    simp [_root_.CryptoGames.HMAC.toBEBytes]
  have hTake := op_fits_bytesTakeK_small hwWin 4 1 hDrop hDropLen
  unfold natToByte1Expr
  refine ⟨hTake, ?_⟩
  change (((_root_.CryptoGames.HMAC.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3).take 1).length ≤ 1
  exact List.length_take_le _ _

private theorem exprFitsW_clampScalar25519Expr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (sk : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (PB 32)) (ρ : Env Γ)
    (hsk : exprFitsW w (e2eEnc ℓ) sk ρ) (hlen : (sk.eval ρ).length ≤ 15000) :
    exprFitsW w (e2eEnc ℓ) (clampScalar25519Expr sk) ρ := by
  have f1 : Fits w 1 := fits_of_lt_64 hwWin (by norm_num)
  have f8 : Fits w 8 := fits_of_lt_64 hwWin (by norm_num)
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have f64 : Fits w 64 := fits_of_lt_64 hwWin (by norm_num)
  unfold clampScalar25519Expr
  refine exprFitsW_letE_of hsk ?_
  let ρ1 : Env (PB 32 :: Γ) := .cons (sk.eval ρ) ρ
  have hToB := op_fits_pbytesToBytes_15000 hwWin 32 (a := .v0) (ρ := ρ1) trivial hlen
  refine exprFitsW_letE_of hToB ?_
  let bs : Bytes := ofU8 (sk.eval ρ)
  let ρ2 : Env (B 32 :: PB 32 :: Γ) := .cons bs ρ1
  have hbsLen15 : bs.length ≤ 15000 := by simp [bs, ofU8, hlen]
  have hCond : exprFitsW w (e2eEnc ℓ)
      (.eqN (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesLen 32) .v0) (.nat 32))
      ρ2 :=
    ⟨op_fits_bytesLen_15000 hwWin (a := .v0) (ρ := ρ2) trivial hbsLen15, f32⟩
  refine exprFitsW_ite_eq hCond (fun hEq => ?_) (fun _ => trivial)
  have hbs32 : bs.length = 32 := of_decide_eq_true hEq
  have hbsLe32 : bs.length ≤ 32 := by omega
  obtain ⟨hb0Fit, hb0Lt⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ2) 0 (by omega)
    trivial hbsLe32
  let eB0 := byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) (Γ := B 32 :: PB 32 :: Γ) .v0 0
  let eB0' : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) .nat :=
    .mulK 8 (.divK 8 eB0)
  have hb0'Lt : eB0'.eval ρ2 < 2 ^ 64 := by
    have h1 : eB0'.eval ρ2 = 8 * (eB0.eval ρ2 / 8) := rfl
    have h2 : 8 * (eB0.eval ρ2 / 8) < 256 := Nat.lt_of_le_of_lt (Nat.mul_div_le _ 8) hb0Lt
    exact lt_trans (h1 ▸ h2) (by norm_num)
  have hb0'Fit : exprFitsW w (e2eEnc ℓ) eB0' ρ2 :=
    ⟨f8, ⟨f8, hb0Fit⟩, fits_of_lt_64 hwWin hb0'Lt⟩
  have hb0'Val : Fits w (eB0'.eval ρ2) := fits_of_lt_64 hwWin hb0'Lt
  obtain ⟨hB0Byte, hB0Len⟩ := exprFitsW_natToByte1Expr hwWin eB0' ρ2 hb0'Fit hb0'Val
  let eDrop1 := adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesDrop 32)
    (.pair (.nat 1) (.v0 : Expr _ (B 32 :: PB 32 :: Γ) (B 32)))
  have hDrop1 : exprFitsW w (e2eEnc ℓ) eDrop1 ρ2 :=
    op_fits_bytesDrop_small hwWin 32 (a := .pair (.nat 1) .v0) (ρ := ρ2)
      ⟨f1, trivial⟩ (show (1 : ℕ) ≤ 32 by decide) hbsLe32
  have hDrop1Len : (eDrop1.eval ρ2).length ≤ 32 := by
    change (bs.drop 1).length ≤ 32; simp; omega
  let eMid := adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesTakeK 32 30) eDrop1
  have hMid : exprFitsW w (e2eEnc ℓ) eMid ρ2 := op_fits_bytesTakeK_small hwWin 32 30 hDrop1 hDrop1Len
  have hMidLen : (eMid.eval ρ2).length ≤ 30 := by
    change ((bs.drop 1).take 30).length ≤ 30; exact List.length_take_le _ _
  obtain ⟨hb31Fit, hb31Lt⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ2) 31 (by omega)
    trivial hbsLe32
  let eB31 := byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) (Γ := B 32 :: PB 32 :: Γ) .v0 31
  let eB31' : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) .nat :=
    .add (.modK 64 eB31) (.nat 64)
  have hb31'Lt : eB31'.eval ρ2 < 2 ^ 64 := by
    have h1 : eB31'.eval ρ2 = eB31.eval ρ2 % 64 + 64 := rfl
    have h2 : eB31.eval ρ2 % 64 + 64 < 256 :=
      (Nat.add_lt_add_right (Nat.mod_lt (eB31.eval ρ2) (by decide : 0 < 64)) 64).trans
        (by norm_num : 64 + 64 < 256)
    exact lt_trans (h1 ▸ h2) (by norm_num)
  have hb31'Fit : exprFitsW w (e2eEnc ℓ) eB31' ρ2 :=
    ⟨⟨f64, hb31Fit⟩, f64, fits_of_lt_64 hwWin hb31'Lt⟩
  have hb31'Val : Fits w (eB31'.eval ρ2) := fits_of_lt_64 hwWin hb31'Lt
  obtain ⟨hB31Byte, hB31Len⟩ := exprFitsW_natToByte1Expr hwWin eB31' ρ2 hb31'Fit hb31'Val
  let eCat1 := adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesCat 1 30)
    (.pair (natToByte1Expr eB0') eMid)
  have hCat1 : exprFitsW w (e2eEnc ℓ) eCat1 ρ2 :=
    op_fits_bytesCat_small hwWin 1 30 (a := .pair (natToByte1Expr eB0') eMid) (ρ := ρ2)
      ⟨hB0Byte, hMid⟩ (hB0Len.trans (by decide)) (hMidLen.trans (by decide))
  have hCat1Len : (eCat1.eval ρ2).length ≤ 31 := by
    change (((natToByte1Expr eB0').eval ρ2) ++ (eMid.eval ρ2)).length ≤ 31
    rw [List.length_append]; omega
  let eCat2 := adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesCat 31 1)
    (.pair eCat1 (natToByte1Expr eB31'))
  have hCat2 : exprFitsW w (e2eEnc ℓ) eCat2 ρ2 :=
    op_fits_bytesCat_small hwWin 31 1 (a := .pair eCat1 (natToByte1Expr eB31')) (ρ := ρ2)
      ⟨hCat1, hB31Byte⟩ (hCat1Len.trans (by decide)) (hB31Len.trans (by decide))
  have hCat2Len : (eCat2.eval ρ2).length ≤ 32 := by
    change ((eCat1.eval ρ2) ++ ((natToByte1Expr eB31').eval ρ2)).length ≤ 32
    rw [List.length_append]; omega
  exact op_fits_bytesToPbytes_small hwWin 32 hCat2 hCat2Len

private theorem exprFitsW_bv256LowU32Expr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (r : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ BV256) (ρ : Env Γ)
    (hr : exprFitsW w (e2eEnc ℓ) r ρ) :
    exprFitsW w (e2eEnc ℓ) (bv256LowU32Expr r) ρ := by
  have f256 : Fits w 256 := fits_of_lt_64 hwWin (by norm_num)
  unfold bv256LowU32Expr
  refine exprFitsW_letE_of (op_fits_bv256ToBytes32 hwWin hr) ?_
  let bs : Bytes := _root_.CryptoGames.HMAC.keyToBytes32 (r.eval ρ)
  let ρ1 : Env (B 32 :: Γ) := .cons bs ρ
  have hbs32 : bs.length ≤ 32 := by simp [bs, _root_.CryptoGames.HMAC.keyToBytes32]
  obtain ⟨hb0, h0⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ1) 0 (by omega) trivial hbs32
  obtain ⟨hb1, h1⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ1) 1 (by omega) trivial hbs32
  obtain ⟨hb2, h2⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ1) 2 (by omega) trivial hbs32
  obtain ⟨hb3, h3⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ1) 3 (by omega) trivial hbs32
  let v0 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0).eval ρ1
  let v1 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 1).eval ρ1
  let v2 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 2).eval ρ1
  let v3 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 3).eval ρ1
  have hv0 : v0 < 256 := h0
  have hv1 : v1 < 256 := h1
  have hv2 : v2 < 256 := h2
  have hv3 : v3 < 256 := h3
  have hM3 : Fits w (256 * v3) := fits_of_lt_64 hwWin (by omega)
  have hA2 : Fits w (v2 + 256 * v3) := fits_of_lt_64 hwWin (by omega)
  have hM2 : Fits w (256 * (v2 + 256 * v3)) := fits_of_lt_64 hwWin (by omega)
  have hA1 : Fits w (v1 + 256 * (v2 + 256 * v3)) := fits_of_lt_64 hwWin (by omega)
  have hM1 : Fits w (256 * (v1 + 256 * (v2 + 256 * v3))) := fits_of_lt_64 hwWin (by omega)
  have hA0 : Fits w (v0 + 256 * (v1 + 256 * (v2 + 256 * v3))) := fits_of_lt_64 hwWin (by omega)
  exact op_fits_u32OfNat hwWin ⟨hb0, ⟨f256, ⟨hb1, ⟨f256, ⟨hb2, ⟨f256, hb3, hM3⟩, hA2⟩, hM2⟩, hA1⟩, hM1⟩, hA0⟩ hA0

private theorem exprFitsW_shiftPu32UpExpr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (x : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ PU32) (ρ : Env Γ)
    (hx : exprFitsW w (e2eEnc ℓ) x ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftPu32UpExpr x) ρ :=
  op_fits_u32ToPu32 hwWin (op_fits_u32Add hwWin ⟨op_fits_pu32ToU32 hwWin hx, op_fits_u32Lit hwWin 1#32⟩)

private theorem exprFitsW_shiftPu32DownExpr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (x : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ PU32) (ρ : Env Γ)
    (hx : exprFitsW w (e2eEnc ℓ) x ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftPu32DownExpr x) ρ :=
  op_fits_u32ToPu32 hwWin (op_fits_u32Sub hwWin ⟨op_fits_pu32ToU32 hwWin hx, op_fits_u32Lit hwWin 1#32⟩)

private theorem exprFitsW_shiftBundleUpExpr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ bundleT) (ρ : Env Γ)
    (hb : exprFitsW w (e2eEnc ℓ) b ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftBundleUpExpr b) ρ := by
  unfold shiftBundleUpExpr
  refine exprFitsW_letE_of hb ⟨trivial, exprFitsW_shiftPu32UpExpr hwWin _ _ trivial,
    trivial, trivial,
    exprFitsW_caseOpt_of trivial trivial (fun _ => ⟨exprFitsW_shiftPu32UpExpr hwWin _ _ trivial, trivial⟩),
    exprFitsW_shiftPu32UpExpr hwWin _ _ trivial, trivial⟩

private theorem exprFitsW_shiftBundleDownExpr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ bundleT) (ρ : Env Γ)
    (hb : exprFitsW w (e2eEnc ℓ) b ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftBundleDownExpr b) ρ := by
  unfold shiftBundleDownExpr
  refine exprFitsW_letE_of hb ⟨trivial, exprFitsW_shiftPu32DownExpr hwWin _ _ trivial,
    trivial, trivial,
    exprFitsW_caseOpt_of trivial trivial (fun _ => ⟨exprFitsW_shiftPu32DownExpr hwWin _ _ trivial, trivial⟩),
    exprFitsW_shiftPu32DownExpr hwWin _ _ trivial, trivial⟩

private theorem exprFitsW_shiftHdrUpExpr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ hdrT) (ρ : Env Γ)
    (hh : exprFitsW w (e2eEnc ℓ) h ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftHdrUpExpr h) ρ := by
  unfold shiftHdrUpExpr
  refine exprFitsW_letE_of hh ⟨trivial, trivial, exprFitsW_shiftPu32UpExpr hwWin _ _ trivial,
    exprFitsW_caseOpt_of trivial trivial (fun _ => exprFitsW_shiftPu32UpExpr hwWin _ _ trivial),
    exprFitsW_shiftPu32UpExpr hwWin _ _ trivial, trivial⟩

private theorem exprFitsW_shiftHdrDownExpr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ hdrT) (ρ : Env Γ)
    (hh : exprFitsW w (e2eEnc ℓ) h ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftHdrDownExpr h) ρ := by
  unfold shiftHdrDownExpr
  refine exprFitsW_letE_of hh ⟨trivial, trivial, exprFitsW_shiftPu32DownExpr hwWin _ _ trivial,
    exprFitsW_caseOpt_of trivial trivial (fun _ => exprFitsW_shiftPu32DownExpr hwWin _ _ trivial),
    exprFitsW_shiftPu32DownExpr hwWin _ _ trivial, trivial⟩

theorem shiftHdrUpExpr_preserves_hdrBytes {ℓ K : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ hdrT) (ρ : Env Γ)
    (hh : HdrBytesBounded K (h.eval ρ)) :
    HdrBytesBounded K ((shiftHdrUpExpr h).eval ρ) := hh

theorem shiftBundleDownExpr_preserves_bundleBytes {ℓ K : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ bundleT) (ρ : Env Γ)
    (hb : BundleBytesBounded K (b.eval ρ)) :
    BundleBytesBounded K ((shiftBundleDownExpr b).eval ρ) := by
  unfold shiftBundleDownExpr
  dsimp only [BundleBytesBounded, Expr.eval, Expr.v0]; simp only [Env.get]
  refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  intro p hp
  cases hop : (b.eval ρ).2.2.2.2.1 with
  | none => rw [hop] at hp; exact nomatch hp
  | some q =>
      rw [hop] at hp
      injection hp with hEq
      rw [← hEq]
      exact hb.2.2.2.1 q hop

private theorem exprFitsW_translateKeyIndQDownExpr {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)) (ρ : Env Γ)
    (hkq : exprFitsW w (e2eEnc ℓ) kq ρ) :
    exprFitsW w (e2eEnc ℓ) (translateKeyIndQDownExpr kq) ρ := by
  unfold translateKeyIndQDownExpr
  exact exprFitsW_caseSum_of hkq (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial
      (fun _ => ⟨trivial, trivial, exprFitsW_shiftBundleDownExpr hwWin _ _ trivial⟩) fun _ =>
    exprFitsW_caseSum_of trivial
      (fun _ => ⟨trivial, trivial, exprFitsW_shiftBundleDownExpr hwWin _ _ trivial⟩) fun _ =>
    exprFitsW_caseSum_of trivial
      (fun _ => ⟨trivial, trivial, trivial, exprFitsW_shiftHdrDownExpr hwWin _ _ trivial⟩) fun _ =>
    exprFitsW_caseSum_of trivial
      (fun _ => ⟨trivial, trivial, trivial, exprFitsW_shiftHdrDownExpr hwWin _ _ trivial⟩)
      (fun _ => trivial)

private theorem exprFitsW_translateKeyIndRUpExpr {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))}
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) (ρ : Env Γ)
    (hkr : exprFitsW w (e2eEnc ℓ) kr ρ)
    (hLen : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) (kr.eval ρ))).length ≤ 2 ^ 17) :
    exprFitsW w (e2eEnc ℓ) (translateKeyIndRUpExpr kr) ρ := by
  obtain ⟨_, _, hCorr, _, _, hSpk⟩ := keyIndRdec_bytes_le_15000_keygen (kr.eval ρ) hLen
  unfold translateKeyIndRUpExpr
  refine exprFitsW_caseSum_eq hkr (fun _ _ => trivial) fun r1 hr1 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun r2 hr2 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun r3 hr3 =>
    exprFitsW_caseSum_eq trivial (fun p hp => ?_) fun r4 hr4 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => exprFitsW_shiftBundleUpExpr hwWin _ _ trivial) fun r5 hr5 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => exprFitsW_shiftHdrUpExpr hwWin _ _ trivial) fun r6 hr6 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => ⟨trivial, exprFitsW_shiftHdrUpExpr hwWin _ _ trivial⟩) fun r7 hr7 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun r8 hr8 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun r9 hr9 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun sk hsk => ?_
  · dsimp only [Expr.eval, Expr.v0] at hr2 hr3 hp; simp only [Env.get] at hr2 hr3 hp
    have hEq : kr.eval ρ = .inr (.inr (.inr (.inl p))) := by rw [hr1, hr2, hr3, hp]
    obtain ⟨h1, h2⟩ := hCorr p.1 p.2 hEq
    exact ⟨exprFitsW_clampScalar25519Expr hwWin (.fst .v0) _ trivial h1,
           exprFitsW_clampScalar25519Expr hwWin (.snd .v0) _ trivial h2⟩
  · dsimp only [Expr.eval, Expr.v0] at hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hsk; simp only [Env.get] at hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hsk
    have hEq : kr.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) := by
      rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hsk]
    exact exprFitsW_clampScalar25519Expr hwWin .v0 _ trivial (hSpk sk hEq)

private theorem exprFitsW_isRoQueryExpr {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (ρ : Env Γ) (he : exprFitsW w (e2eEnc ℓ) e ρ) :
    exprFitsW w (e2eEnc ℓ) (isRoQueryExpr e) ρ := by
  unfold isRoQueryExpr
  exact exprFitsW_caseSum_of he (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) (fun _ => trivial)

private theorem exprFitsW_isUninitGenOpkExpr {S : Setup} {ℓ w : ℕ} (b : QueryBudget)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)) (ρ : Env Γ)
    (hdrv : exprFitsW w (e2eEnc ℓ) drv ρ)
    (hkqRen : exprFitsW w (e2eEnc ℓ) (kq.rename Var.succ) (.cons (drv.eval ρ) ρ))
    (hbqFit : b.q_total + 1 < 2 ^ w) :
    exprFitsW w (e2eEnc ℓ) (isUninitGenOpkExpr S b drv kq) ρ := by
  have fId : Fits w (M_id_on S b) := by
    show M_id_on S b < 2 ^ w; unfold M_id_on M_on; omega
  unfold isUninitGenOpkExpr
  refine exprFitsW_letE_of hdrv ?_
  exact exprFitsW_caseSum_of hkqRen (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    exprFitsW_caseSum_of trivial
      (fun _ => ⟨fId, trivial, fun _ _ => op_fits_finEq hwWin hS.1 ⟨trivial, trivial⟩⟩)
      (fun _ => trivial)

private theorem exprFitsW_sidEqExpr {S : Setup} {ℓ w : ℕ}
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S))
    (ρ : Env Γ)
    (hs₁ : exprFitsW w (e2eEnc ℓ) s₁ ρ) (hs₂ : exprFitsW w (e2eEnc ℓ) s₂ ρ) :
    exprFitsW w (e2eEnc ℓ) (sidEqExpr s₁ s₂) ρ := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  unfold sidEqExpr
  refine ⟨⟨hs₁, hs₂⟩, ?_⟩
  refine exprFitsW_caseSum_of trivial
    (fun _ => exprFitsW_caseSum_of trivial
      (fun _ => ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩,
                 op_fits_finEq hwWin hSOpk ⟨trivial, trivial⟩⟩)
      (fun _ => trivial))
    (fun _ => exprFitsW_caseSum_of trivial
      (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
        (fun _ => exprFitsW_caseSum_of trivial
          (fun _ => ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩,
                     op_fits_finEq hwWin hSNo ⟨trivial, trivial⟩⟩)
          (fun _ => trivial)))
      (fun _ => exprFitsW_caseSum_of trivial
        (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
          (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
            (fun _ => exprFitsW_caseSum_of trivial
              (fun _ => ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩,
                         op_fits_finEq hwWin hRecv ⟨trivial, trivial⟩,
                         op_fits_finEq hwWin hOpk ⟨trivial, trivial⟩⟩)
              (fun _ => trivial))))
        (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
          (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
            (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
              (fun _ => ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩,
                         op_fits_finEq hwWin hRecv ⟨trivial, trivial⟩,
                         op_fits_finEq hwWin hNoOpk ⟨trivial, trivial⟩⟩))))))

private theorem exprFitsW_initRegIdExpr {S : Setup} {ℓ w : ℕ}
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S))
    (ρ : Env Γ) (hs : exprFitsW w (e2eEnc ℓ) s ρ) :
    exprFitsW w (e2eEnc ℓ) (initRegIdExpr s) ρ := by
  obtain ⟨hId, _, _, _, _, _⟩ := hS
  unfold initRegIdExpr
  refine exprFitsW_caseSum_of hs
    (fun x => by
      obtain ⟨hf, hv⟩ := op_fits_finVal hwWin hId (a := .fst .v0) (ρ := .cons x ρ) trivial
      exact op_fits_u32OfNat hwWin hf hv)
    (fun y => exprFitsW_caseSum_of trivial
      (fun z => by
        obtain ⟨hf, hv⟩ := op_fits_finVal hwWin hId (a := .fst .v0)
          (ρ := .cons z (.cons y ρ)) trivial
        exact op_fits_u32OfNat hwWin hf hv)
      (fun _ => op_fits_u32Lit hwWin 0#32))

private theorem exprFitsW_sidInitPrinExpr {S : Setup} {ℓ w : ℕ}
    {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S))
    (ρ : Env Γ) (hs : exprFitsW w (e2eEnc ℓ) s ρ) :
    exprFitsW w (e2eEnc ℓ) (sidInitPrinExpr s) ρ := by
  unfold sidInitPrinExpr
  exact exprFitsW_caseSum_of hs (fun _ => trivial)
    (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial) (fun _ => trivial))

private theorem translateKeyIndQDownExpr_preserves_sendBundles {S : Setup} {ℓ K : ℕ}
    {Γ : List (Ty (e2eSig ℓ))}
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)) (ρ : Env Γ)
    (hkq1 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) →
      BundleBytesBounded K bnd)
    (hkq2 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) →
      BundleBytesBounded K bnd) :
    (∀ u i bnd, (translateKeyIndQDownExpr kq).eval ρ =
      .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) → BundleBytesBounded K bnd) ∧
    (∀ u i bnd, (translateKeyIndQDownExpr kq).eval ρ =
      .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) → BundleBytesBounded K bnd) := by
  unfold translateKeyIndQDownExpr
  dsimp only [Expr.eval, Expr.v0]; simp only [Env.get]
  rcases hq : kq.eval ρ with
      u | (u | (uj | (ujo | (⟨u0, i0, b0⟩ | (⟨u0, i0, b0⟩ | (uib | (uib | rest)))))))
  · exact ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  · exact ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  · exact ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  · exact ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  · refine ⟨(fun u i bnd h => ?_), (fun _ _ _ h => nomatch h)⟩
    injection h with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
    injection h4 with h5; injection h5 with _ h6; injection h6 with _ hEq
    rw [← hEq]
    exact shiftBundleDownExpr_preserves_bundleBytes (.snd (.snd .v0)) _ (hkq1 u0 i0 b0 hq)
  · refine ⟨(fun _ _ _ h => nomatch h), (fun u i bnd h => ?_)⟩
    injection h with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
    injection h4 with h5; injection h5 with h6; injection h6 with _ h7; injection h7 with _ hEq
    rw [← hEq]
    exact shiftBundleDownExpr_preserves_bundleBytes (.snd (.snd .v0)) _ (hkq2 u0 i0 b0 hq)
  · exact ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  · exact ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  · exact ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

private theorem exprFitsW_stepBaseMirrorKeygenNonInitExpr (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT)
    (ρ : Env Γ)
    (hdrv : exprFitsW w (e2eEnc ℓ) drv ρ)
    (hkq : exprFitsW w (e2eEnc ℓ) kq ρ)
    (hkr : exprFitsW w (e2eEnc ℓ) kr ρ)
    (hBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b (drv.eval ρ))
    (hqTotFit : b.q_total + 1 < 2 ^ w) :
    exprFitsW w (e2eEnc ℓ) (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) ρ := by
  have fSpk : Fits w (M_spk_on S b) := by
    show M_spk_on S b < 2 ^ w; unfold M_spk_on M_on; omega
  have fOpk : Fits w (M_opk_on S b) := by
    show M_opk_on S b < 2 ^ w; unfold M_opk_on M_on; omega
  have fSend : Fits w (M_send_on S b) := by
    show M_send_on S b < 2 ^ w; unfold M_send_on M_on; omega
  have c2 : Fits w ((drv.eval ρ).2.1.length + 1) := by
    have := hBnd.2.1; unfold M_spk_on M_on at this; show _ < 2 ^ w; omega
  have c3 : Fits w ((drv.eval ρ).2.2.1.length + 1) := by
    have := hBnd.2.2.1; unfold M_opk_on M_on at this; show _ < 2 ^ w; omega
  have c4 : Fits w ((drv.eval ρ).2.2.2.1.length + 1) := by
    have := hBnd.2.2.2; unfold M_send_on M_on at this; show _ < 2 ^ w; omega
  unfold stepBaseMirrorKeygenNonInitExpr
  refine ⟨⟨hdrv, hkq, hkr⟩, ?_⟩
  refine exprFitsW_caseSum_of trivial (fun _ => trivial)
    (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
      (fun _ => exprFitsW_caseSum_of trivial
        (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
          (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
            (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
              (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
                (fun _ => exprFitsW_caseSum_of trivial
                  (fun _ => ⟨trivial, ⟨fSpk, ⟨trivial, trivial, trivial⟩, trivial, c2⟩, trivial⟩)
                  (fun _ => trivial))))))
        (fun _ => exprFitsW_caseSum_of trivial
          (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
            (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
              (fun _ => exprFitsW_caseSum_of trivial
                (fun _ => ⟨trivial, trivial, ⟨fOpk, ⟨trivial, trivial⟩, trivial, c3⟩, trivial⟩)
                (fun _ => trivial))))
          (fun _ => exprFitsW_caseSum_of trivial
            (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
              (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
                (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
                  (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
                    (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
                      (fun _ => exprFitsW_caseSum_of trivial
                        (fun _ => ⟨trivial, trivial, trivial,
                          ⟨fSend, ⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial, c4⟩, trivial⟩)
                        (fun _ => trivial)))))))
            (fun _ => exprFitsW_caseSum_of trivial
              (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
                (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
                  (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
                    (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
                      (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial)
                        (fun _ => exprFitsW_caseSum_of trivial
                          (fun _ => ⟨trivial, trivial, trivial,
                            ⟨fSend, ⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial, c4⟩, trivial⟩)
                          (fun _ => trivial)))))))
              (fun _ => trivial))))))

private theorem stepBaseMirrorKeygenNonInitExpr_preserves_bounded {S : Setup} {ℓ : ℕ}
    (b : QueryBudget) {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT)
    (ρ : Env Γ)
    (hBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b (drv.eval ρ)) :
    DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b
      ((stepBaseMirrorKeygenNonInitExpr S b drv kq kr).eval ρ) := by
  unfold stepBaseMirrorKeygenNonInitExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; simp only [Env.get]
  rcases kq.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _)))))
  · exact hBnd
  · exact hBnd
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | _))))
    · exact hBnd
    · exact hBnd
    · exact hBnd
    · exact hBnd
    · exact ⟨hBnd.1, List.length_take_le _ _, hBnd.2.2.1, hBnd.2.2.2⟩
    · exact hBnd
  · rcases kr.eval ρ with _ | (_ | (_ | _))
    · exact hBnd
    · exact hBnd
    · exact ⟨hBnd.1, hBnd.2.1, List.length_take_le _ _, hBnd.2.2.2⟩
    · exact hBnd
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _)))))
    · exact hBnd
    · exact hBnd
    · exact hBnd
    · exact hBnd
    · exact hBnd
    · exact ⟨hBnd.1, hBnd.2.1, hBnd.2.2.1, List.length_take_le _ _⟩
    · exact hBnd
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _)))))
    · exact hBnd
    · exact hBnd
    · exact hBnd
    · exact hBnd
    · exact hBnd
    · exact ⟨hBnd.1, hBnd.2.1, hBnd.2.2.1, List.length_take_le _ _⟩
    · exact hBnd
  · exact hBnd

private theorem stepBaseMirrorKeygenNonInitExpr_preserves_origTbl {S : Setup} {ℓ : ℕ}
    (b : QueryBudget) {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT)
    (ρ : Env Γ) :
    ((stepBaseMirrorKeygenNonInitExpr S b drv kq kr).eval ρ).2.2.2.2 = (drv.eval ρ).2.2.2.2 := by
  unfold stepBaseMirrorKeygenNonInitExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; simp only [Env.get]
  rcases kq.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _)))))
  · rfl
  · rfl
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | _)))) <;> rfl
  · rcases kr.eval ρ with _ | (_ | (_ | _)) <;> rfl
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;> rfl
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;> rfl
  · rfl

private theorem stepBaseMirrorKeygenNonInitExpr_preserves_bytes (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT)
    (ρ : Env Γ)
    (hdrv : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) (drv.eval ρ))
    (hkq1 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) →
      BundleBytesBounded (2 ^ (w - 20)) bnd)
    (hkq2 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) →
      BundleBytesBounded (2 ^ (w - 20)) bnd)
    (hkr : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) (kr.eval ρ))).length ≤ 2 ^ 17) :
    DrvKeygenBytesBounded w (S := S) (ℓ := ℓ)
      ((stepBaseMirrorKeygenNonInitExpr S b drv kq kr).eval ρ) := by
  obtain ⟨_, r2, _, r3, r4, _⟩ := keyIndRdec_bytes_le_15000_keygen (kr.eval ρ) hkr
  unfold stepBaseMirrorKeygenNonInitExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; simp only [Env.get]
  rcases hq : kq.eval ρ with
      u | (u | (uj | (ujo | (uib | (uib | rest)))))
  · exact hdrv
  · exact hdrv
  · rcases hr : kr.eval ρ with _ | (_ | (_ | (_ | (bnd | _))))
    · exact hdrv
    · exact hdrv
    · exact hdrv
    · exact hdrv
    · refine ⟨hdrv.1, ?_, hdrv.2.2⟩
      intro e he
      rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | he0
      · exact r3 bnd hr
      · exact hdrv.2.1 e he0
    · exact hdrv
  · rcases hr : kr.eval ρ with _ | (_ | (pk | _))
    · exact hdrv
    · exact hdrv
    · refine ⟨hdrv.1, hdrv.2.1, ?_, hdrv.2.2.2⟩
      intro e he
      rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | he0
      · exact r2 pk hr
      · exact hdrv.2.2.1 e he0
    · exact hdrv
  · rcases hr : kr.eval ρ with _ | (_ | (_ | (_ | (_ | (hdr | _)))))
    · exact hdrv
    · exact hdrv
    · exact hdrv
    · exact hdrv
    · exact hdrv
    · refine ⟨hdrv.1, hdrv.2.1, hdrv.2.2.1, ?_⟩
      intro e he
      rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | he0
      · exact ⟨hkq1 uib.1 uib.2.1 uib.2.2 hq, r4 hdr hr⟩
      · exact hdrv.2.2.2 e he0
    · exact hdrv
  · rcases hr : kr.eval ρ with _ | (_ | (_ | (_ | (_ | (hdr | _)))))
    · exact hdrv
    · exact hdrv
    · exact hdrv
    · exact hdrv
    · exact hdrv
    · refine ⟨hdrv.1, hdrv.2.1, hdrv.2.2.1, ?_⟩
      intro e he
      rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | he0
      · exact ⟨hkq2 uib.1 uib.2.1 uib.2.2 hq, r4 hdr hr⟩
      · exact hdrv.2.2.2 e he0
    · exact hdrv
  · exact hdrv

private theorem eval_caseOpt_none_eq_some {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)}
    {t u : Ty S₀} {e : Expr O Γ (.opt t)} {s : Expr O (t :: Γ) (.opt u)}
    {ρ : Env Γ} {y : u.denote}
    (h : (Expr.caseOpt e .none s).eval ρ = some y) :
    ∃ x, e.eval ρ = some x ∧ s.eval (.cons x ρ) = some y := by
  dsimp only [Expr.eval] at h
  cases h1 : e.eval ρ with
  | none => rw [h1] at h; cases h
  | some x => rw [h1] at h; exact ⟨x, rfl, h⟩

private theorem eval_ite_some_none_eq_some {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)}
    {u : Ty S₀} {c : Expr O Γ .bool} {a : Expr O Γ u} {ρ : Env Γ} {y : u.denote}
    (h : (Expr.ite c (.some a) .none).eval ρ = some y) :
    a.eval ρ = y := by
  dsimp only [Expr.eval] at h
  cases hc : c.eval ρ
  · rw [hc] at h; simp at h
  · rw [hc] at h; simpa using h

private theorem guardPromoteKeygenExpr_fits_and_hdr (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S))
    (ρ : Env Γ)
    (hdrv : exprFitsW w (e2eEnc ℓ) drv ρ)
    (hsid : exprFitsW w (e2eEnc ℓ) sid ρ)
    (hBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) (drv.eval ρ))
    (hqTotFit : b.q_total + 1 < 2 ^ w) :
    exprFitsW w (e2eEnc ℓ) (guardPromoteKeygenExpr S b drv sid) ρ ∧
    (∀ res, (guardPromoteKeygenExpr S b drv sid).eval ρ = some res →
      HdrBytesBounded 15000 res.1.1.2.2.2 ∧ HdrBytesBounded 15000 res.2.2) := by
  have hId := hS.1
  have hRecv := hS.2.1
  have hOpk := hS.2.2.1
  have fId : Fits w (M_id_on S b) := by
    show M_id_on S b < 2 ^ w; unfold M_id_on M_on; omega
  have fSpk : Fits w (M_spk_on S b) := by
    show M_spk_on S b < 2 ^ w; unfold M_spk_on M_on; omega
  have fOpk : Fits w (M_opk_on S b) := by
    show M_opk_on S b < 2 ^ w; unfold M_opk_on M_on; omega
  have fSend : Fits w (M_send_on S b) := by
    show M_send_on S b < 2 ^ w; unfold M_send_on M_on; omega
  unfold guardPromoteKeygenExpr
  refine ⟨?_, ?_⟩
  · refine exprFitsW_letE_of ⟨hdrv, hsid⟩ ?_
    let ρ1 : Env (.prod (drvMirrorKeygenTy S ℓ) (sidT S) :: Γ) :=
      .cons ((Expr.pair drv sid).eval ρ) ρ
    have hFindSend : exprFitsW (O := e2eAdapterOps ℓ x25519DecT x25519EncT) w (e2eEnc ℓ)
        (.findB (M_send_on S b) (.fst (.snd (.snd (.snd (.fst .v0)))))
          (sidEqExpr (Pt := X25519Pt) (decT := x25519DecT) (encT := x25519EncT)
            (.fst .v0) (.snd .v1))) ρ1 :=
      ⟨fSend, trivial, fun _ _ => exprFitsW_sidEqExpr hwWin hS (.fst .v0) (.snd .v1) _ trivial trivial⟩
    refine exprFitsW_caseOpt_eq hFindSend trivial fun sbh hSend => ?_
    dsimp only [ρ1, Expr.eval, Expr.v0] at hSend; simp only [Env.get] at hSend
    have hsbh_mem : sbh ∈ (drv.eval ρ).2.2.2.1 :=
      List.mem_of_mem_take (List.mem_of_find?_eq_some hSend)
    obtain ⟨hbndB, _⟩ := hBytes.2.2.2 sbh hsbh_mem
    let ρ2 := Env.cons sbh ρ1
    have hFindSpk : exprFitsW (O := e2eAdapterOps ℓ x25519DecT x25519EncT) w (e2eEnc ℓ)
        (.findB (M_spk_on S b) (.fst (.snd (.fst .v1)))
          (.and (adapterPureOp (.pbytesEq 32 32)
              (.pair (.fst (.snd .v0))
                (.fst (.snd (.snd (.fst (.snd .v1)))))))
            (.and (adapterPureOp (.pbytesEq 1568 1568)
                (.pair (.snd (.snd .v0))
                  (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.snd .v1)))))))))))
              (.and (adapterPureOp .pu32Eq
                  (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
                    (adapterPureOp .pu32OfNat
                      (adapterPureOp (.finVal S.N_recv) (.snd (.fst .v0))))))
                (adapterPureOp .pu32Eq
                  (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))
                    (adapterPureOp .pu32OfNat
                      (adapterPureOp (.finVal S.N_recv) (.snd (.fst .v0)))))))))) ρ2 := by
      refine ⟨fSpk, trivial, fun be hbe => ?_⟩
      dsimp only [ρ2, ρ1, Expr.eval, Expr.v1] at hbe; simp only [Env.get] at hbe
      have hbe_mem : be ∈ (drv.eval ρ).2.1 := List.mem_of_mem_take hbe
      obtain ⟨hbe1, hbe2⟩ := hBytes.2.1 be hbe_mem
      obtain ⟨hfJ, hvJ⟩ := op_fits_finVal hwWin hRecv (a := .snd (.fst .v0))
        (ρ := .cons be ρ2) trivial
      have hjU32 := op_fits_pu32OfNat hwWin hfJ hvJ
      exact ⟨op_fits_pbytesEq hwWin 32 32 ⟨trivial, trivial⟩ hbe1 hbndB.2.1,
        op_fits_pbytesEq hwWin 1568 1568 ⟨trivial, trivial⟩ hbe2 hbndB.2.2.2.2.1,
        op_fits_pu32Eq hwWin ⟨trivial, hjU32⟩,
        op_fits_pu32Eq hwWin ⟨trivial, hjU32⟩⟩
    refine exprFitsW_caseOpt_eq hFindSpk trivial fun ujSpk _ => ?_
    let ρ3 := Env.cons ujSpk ρ2
    have hFindId : exprFitsW (O := e2eAdapterOps ℓ x25519DecT x25519EncT) w (e2eEnc ℓ)
        (.findB (M_id_on S b) (.fst (.fst .v2))
          (.and (adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) (.fst (.fst .v1))))
            (adapterPureOp (.pbytesEq 32 32)
              (.pair (.fst (.snd .v0)) (.fst (.fst (.snd .v2))))))) ρ3 := by
      refine ⟨fId, trivial, fun pe hpe => ?_⟩
      dsimp only [ρ3, ρ2, ρ1, Expr.eval, Expr.v2] at hpe; simp only [Env.get] at hpe
      have hpe_mem : pe ∈ (drv.eval ρ).1 := List.mem_of_mem_take hpe
      have hpeB := hBytes.1 pe hpe_mem
      exact ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩,
        op_fits_pbytesEq hwWin 32 32 ⟨trivial, trivial⟩ hpeB hbndB.1⟩
    refine exprFitsW_caseOpt_eq hFindId trivial fun idEntry _ => ?_
    let ρ4 := Env.cons idEntry ρ3
    have hOpkOk : exprFitsW (O := e2eAdapterOps ℓ x25519DecT x25519EncT) w (e2eEnc ℓ)
        (.caseOpt (.fst (.snd (.snd (.snd (.snd (.fst (.snd .v2)))))))
          (.bool true)
          (.anyB (M_opk_on S b) (.fst (.snd (.snd (.fst .v4))))
            (.and (adapterPureOp (.finEq S.N_id) (.pair (.fst (.fst .v0)) (.fst (.fst .v3))))
              (.and (adapterPureOp (.finEq S.N_recv)
                  (.pair (.fst (.snd (.fst .v0))) (.snd (.fst .v3))))
                (.and (adapterPureOp .pu32Eq
                    (.pair (adapterPureOp .pu32OfNat
                        (adapterPureOp (.finVal S.N_opk) (.snd (.snd (.fst .v0)))))
                      (.fst .v1)))
                  (.and (.eqN (adapterPureOp (.finVal S.N_opk) (.snd (.snd (.fst .v0))))
                      (adapterPureOp .pu32ToNat (.fst .v1)))
                    (adapterPureOp (.pbytesEq 32 32) (.pair (.snd .v0) (.snd .v1))))))))) ρ4 := by
      refine exprFitsW_caseOpt_eq trivial trivial fun opkPair hop => ?_
      dsimp only [ρ4, ρ3, ρ2, Expr.eval, Expr.v2] at hop; simp only [Env.get] at hop
      have hopB : opkPair.2.length ≤ 2 ^ (w - 20) := hbndB.2.2.2.1 opkPair hop
      refine ⟨fOpk, trivial, fun oe hoe => ?_⟩
      dsimp only [ρ4, ρ3, ρ2, ρ1, Expr.eval, Expr.v4] at hoe; simp only [Env.get] at hoe
      have hoe_mem : oe ∈ (drv.eval ρ).2.2.1 := List.mem_of_mem_take hoe
      have hoeB := hBytes.2.2.1 oe hoe_mem
      obtain ⟨hfO, hvO⟩ := op_fits_finVal hwWin hOpk
        (a := .snd (.snd (.fst .v0)))
        (ρ := .cons oe (.cons opkPair ρ4)) trivial
      exact ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩,
        op_fits_finEq hwWin hRecv ⟨trivial, trivial⟩,
        op_fits_pu32Eq hwWin ⟨op_fits_pu32OfNat hwWin hfO hvO, trivial⟩,
        ⟨hfO, op_fits_pu32ToNat hwWin trivial⟩,
        op_fits_pbytesEq hwWin 32 32 ⟨trivial, trivial⟩ hoeB hopB⟩
    have hOrigRegA := exprFitsW_initRegIdExpr hwWin hS (.snd .v3) ρ4 trivial
    have hRandRegA : exprFitsW (O := e2eAdapterOps ℓ x25519DecT x25519EncT) w (e2eEnc ℓ)
        (.caseOpt (sidInitPrinExpr (.snd .v3))
          (initRegIdExpr (.snd .v3))
          (.caseOpt
            (.findB (M_id_on S b) (.fst (.fst .v4))
              (adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) .v1)))
            ((initRegIdExpr (.snd .v3)).rename Var.succ)
            (.snd (.snd .v0)))) ρ4 := by
      refine exprFitsW_caseOpt_of (exprFitsW_sidInitPrinExpr (.snd .v3) ρ4 trivial) hOrigRegA
        fun uA => ?_
      refine exprFitsW_caseOpt_of
        ⟨fId, trivial, fun _ _ => op_fits_finEq hwWin hId ⟨trivial, trivial⟩⟩
        ?_ (fun _ => trivial)
      exact exprFitsW_initRegIdExpr hwWin hS (.snd .v4) (.cons uA ρ4) trivial
    have hHdr1 := exprFitsW_shiftHdrUpExpr hwWin (.snd (.snd .v2)) ρ4 trivial
    exact exprFitsW_ite_of hOpkOk
      ⟨⟨⟨hRandRegA, trivial, hRandRegA, hHdr1⟩, trivial⟩, hOrigRegA, trivial⟩ trivial
  · intro res hEv
    have hEv0 : (Expr.caseOpt _ .none _).eval (.cons ((Expr.pair drv sid).eval ρ) ρ) =
        some res := hEv
    obtain ⟨sbh, hSend, hEv1⟩ := eval_caseOpt_none_eq_some hEv0
    obtain ⟨ujSpk, _, hEv2⟩ := eval_caseOpt_none_eq_some hEv1
    obtain ⟨idEntry, _, hEv3⟩ := eval_caseOpt_none_eq_some hEv2
    have hEq := eval_ite_some_none_eq_some hEv3
    rw [← hEq]
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2] at hSend ⊢; simp only [Env.get] at hSend ⊢
    have hsbh_mem : sbh ∈ (drv.eval ρ).2.2.2.1 :=
      List.mem_of_mem_take (List.mem_of_find?_eq_some hSend)
    have hhdr0 : HdrBytesBounded 15000 sbh.2.2 := (hBytes.2.2.2 sbh hsbh_mem).2
    exact ⟨shiftHdrUpExpr_preserves_hdrBytes (.snd (.snd .v2)) _ hhdr0, hhdr0⟩

private theorem op_fits_bytesLen {ℓ w nIO : ℕ} (hwWin : RAMWordWindow w)
    (hnIOFit : Fits w nIO)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)}
    {ρ : Env Γ} (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesLen 32) e) ρ := by
  have hv : Fits w (e.eval ρ).length := lt_of_le_of_lt hlen hnIOFit
  have hb : bits (e.eval ρ).length / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hwWin.2))
  refine exprFitsW_adapterPureOp (.bytesLen 32) e ρ he hv (hOpHead _ ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_fits_wrapWhisperWire {ℓ w nIO : ℕ}
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)}
    {ρ : Env Γ} (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ 2 * nIO + 2 ^ 26) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .wrapWhisperWire e) ρ := by
  have hout := wrapWhisperWire_length_le (ℓ := ℓ) (e.eval ρ)
  have hval : ValFitsW w (e2eEnc ℓ) (B 32)
      ((e2ePureOps ℓ).eval .wrapWhisperWire (e.eval ρ)) := by
    change Fits w (e2eEnc ℓ (.bytes 32) _).length
    rw [e2eEnc_bytes_length]
    exact hBlob _ (by omega)
  refine exprFitsW_adapterPureOp .wrapWhisperWire e ρ he hval (hOpHead _ ?_)
  have hdom_io : ((e2ePureOps ℓ).dom .wrapWhisperWire).io (e.eval ρ) =
      ((e.eval ρ).length + 31) / 32 + 1 := rfl
  have hcod_io : ((e2ePureOps ℓ).cod .wrapWhisperWire).io
      ((e2ePureOps ℓ).eval .wrapWhisperWire (e.eval ρ)) =
      (((e2ePureOps ℓ).eval .wrapWhisperWire (e.eval ρ)).length + 31) / 32 + 1 := rfl
  change ((e2ePureOps ℓ).dom .wrapWhisperWire).io (e.eval ρ) +
    ((e2ePureOps ℓ).cod .wrapWhisperWire).io
      ((e2ePureOps ℓ).eval .wrapWhisperWire (e.eval ρ)) ≤ _
  rw [hdom_io, hcod_io]
  have h26_28 : (2 : ℕ) ^ 26 + 10 ≤ 2 ^ 28 := by norm_num
  generalize (2 : ℕ) ^ 26 = P26 at hlen h26_28
  generalize (2 : ℕ) ^ 28 = P28 at h26_28 ⊢
  omega

private theorem op_fits_wrapPreKeyWire {ℓ w nIO : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .wrapPreKeyWire)}
    {ρ : Env Γ} (he : exprFitsW w (e2eEnc ℓ) e ρ)
    (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.1)
    (hinner : (e.eval ρ).2.2.length ≤ 2 * nIO + 2 ^ 26) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .wrapPreKeyWire e) ρ := by
  have hout := wrapPreKeyWire_length_le (ℓ := ℓ) (e.eval ρ)
  have h28_num : 2 * 10 ^ 6 + 2688 ≤ 2 ^ 28 := by norm_num
  have hval : ValFitsW w (e2eEnc ℓ) (B 32)
      ((e2ePureOps ℓ).eval .wrapPreKeyWire (e.eval ρ)) := by
    change Fits w (e2eEnc ℓ (.bytes 32) _).length
    rw [e2eEnc_bytes_length]
    refine hBlob _ ?_
    generalize (2 : ℕ) ^ 28 = P28 at h28_num ⊢
    omega
  have hhio := hdr_io_le_of_bounded hhdr
  refine exprFitsW_adapterPureOp .wrapPreKeyWire e ρ he hval (hOpHead _ ?_)
  change ((e2ePureOps ℓ).dom .wrapPreKeyWire).io (e.eval ρ) +
    ((e2ePureOps ℓ).cod .wrapPreKeyWire).io
      ((e2ePureOps ℓ).eval .wrapPreKeyWire (e.eval ρ)) ≤ _
  rcases hx : e.eval ρ with ⟨regIdA, hdr, inner⟩
  rw [hx] at hhio hinner hout
  dsimp only at hhio hinner
  have hdom_io : ((e2ePureOps ℓ).dom .wrapPreKeyWire).io (regIdA, hdr, inner) =
      1 + 1 + (1 + hdrT.io hdr + ((inner.length + 31) / 32 + 1)) := rfl
  have hcod_io : ((e2ePureOps ℓ).cod .wrapPreKeyWire).io
      ((e2ePureOps ℓ).eval .wrapPreKeyWire (regIdA, hdr, inner)) =
      (((e2ePureOps ℓ).eval .wrapPreKeyWire (regIdA, hdr, inner)).length + 31) / 32 + 1 := rfl
  rw [hdom_io, hcod_io]
  have h26_28 : (2 : ℕ) ^ 26 + 5000000 ≤ 2 ^ 28 := by norm_num
  generalize (2 : ℕ) ^ 26 = P26 at hinner h26_28
  generalize (2 : ℕ) ^ 28 = P28 at h26_28 ⊢
  omega

private theorem op_fits_splitWhisperWire {ℓ w nIO : ℕ}
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)}
    {ρ : Env Γ} (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .splitWhisperWire e) ρ := by
  refine exprFitsW_adapterPureOp .splitWhisperWire e ρ he ?_ (hOpHead _ ?_)
  · cases hout : (e2ePureOps ℓ).eval .splitWhisperWire (e.eval ρ) with
    | none => trivial
    | some body =>
        have hbl := splitWhisperWire_length_le (e.eval ρ) body hout
        change Fits w (e2eEnc ℓ (.bytes 32) body).length
        rw [e2eEnc_bytes_length]
        exact hBlob _ (by omega)
  · have hdom_io : ((e2ePureOps ℓ).dom .splitWhisperWire).io (e.eval ρ) =
        ((e.eval ρ).length + 31) / 32 + 1 := rfl
    change ((e2ePureOps ℓ).dom .splitWhisperWire).io (e.eval ρ) +
      ((e2ePureOps ℓ).cod .splitWhisperWire).io
        ((e2ePureOps ℓ).eval .splitWhisperWire (e.eval ρ)) ≤ _
    rw [hdom_io]
    cases hout : (e2ePureOps ℓ).eval .splitWhisperWire (e.eval ρ) with
    | none =>
        have hcod_io : ((e2ePureOps ℓ).cod .splitWhisperWire).io none = 1 := rfl
        rw [hcod_io]
        omega
    | some body =>
        have hbl := splitWhisperWire_length_le (e.eval ρ) body hout
        have hcod_io : ((e2ePureOps ℓ).cod .splitWhisperWire).io (some body) =
            1 + ((body.length + 31) / 32 + 1) := rfl
        rw [hcod_io]
        omega

private theorem op_fits_parsePreKeyWire {ℓ w nIO : ℕ} (hwWin : RAMWordWindow w)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)}
    {ρ : Env Γ} (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .parsePreKeyWire e) ρ := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  refine exprFitsW_adapterPureOp .parsePreKeyWire e ρ he ?_ (hOpHead _ ?_)
  · cases hout : (e2ePureOps ℓ).eval .parsePreKeyWire (e.eval ρ) with
    | none => trivial
    | some out =>
        obtain ⟨hhdr, hin⟩ := parsePreKeyWire_out_props (e.eval ρ) out hout
        refine ⟨f32, valFitsW_hdr_of_bounded hwWin hhdr, ?_⟩
        change Fits w (e2eEnc ℓ (.bytes 32) out.2.2).length
        rw [e2eEnc_bytes_length]
        exact hBlob _ (by omega)
  · have hdom_io : ((e2ePureOps ℓ).dom .parsePreKeyWire).io (e.eval ρ) =
        ((e.eval ρ).length + 31) / 32 + 1 := rfl
    change ((e2ePureOps ℓ).dom .parsePreKeyWire).io (e.eval ρ) +
      ((e2ePureOps ℓ).cod .parsePreKeyWire).io
        ((e2ePureOps ℓ).eval .parsePreKeyWire (e.eval ρ)) ≤ _
    rw [hdom_io]
    cases hout : (e2ePureOps ℓ).eval .parsePreKeyWire (e.eval ρ) with
    | none =>
        have hcod_io : ((e2ePureOps ℓ).cod .parsePreKeyWire).io none = 1 := rfl
        rw [hcod_io]
        omega
    | some out =>
        obtain ⟨hhdr, hin⟩ := parsePreKeyWire_out_props (e.eval ρ) out hout
        have hhio := hdr_io_le_of_bounded hhdr
        have hcod_io : ((e2ePureOps ℓ).cod .parsePreKeyWire).io (some out) =
            1 + (1 + 1 + (1 + hdrT.io out.2.1 + ((out.2.2.length + 31) / 32 + 1))) := rfl
        rw [hcod_io]
        omega

private theorem op_fits_checkShortCiphertext {ℓ w nIO : ℕ}
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (B 32) (.opt (B 32)))}
    {ρ : Env Γ} (he : exprFitsW w (e2eEnc ℓ) e ρ)
    (hc : (e.eval ρ).1.length ≤ nIO)
    (hi : ∀ inner, (e.eval ρ).2 = some inner → inner.length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .checkShortCiphertext e) ρ := by
  refine exprFitsW_adapterPureOp .checkShortCiphertext e ρ he trivial (hOpHead _ ?_)
  have h28 : (10 : ℕ) ≤ 2 ^ 28 := by norm_num
  rcases hx : e.eval ρ with ⟨c, inner?⟩
  rw [hx] at hc hi
  dsimp only at hc hi
  cases inner? with
  | none =>
      change (1 + ((c.length + 31) / 32 + 1) + 1) + 1 ≤ _
      generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢
      omega
  | some inner =>
      have hin := hi inner rfl
      change (1 + ((c.length + 31) / 32 + 1) + (1 + ((inner.length + 31) / 32 + 1))) + 1 ≤ _
      generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢
      omega

private theorem op_fits_partneredInnerBytes {ℓ w nIO : ℕ}
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .partneredInnerBytes)}
    {ρ : Env Γ} (he : exprFitsW w (e2eEnc ℓ) e ρ)
    (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.2.1)
    (hc : (e.eval ρ).2.2.2.length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .partneredInnerBytes e) ρ := by
  have hhio := hdr_io_le_of_bounded hhdr
  have h28 : (2000 : ℕ) ≤ 2 ^ 28 := by norm_num
  refine exprFitsW_adapterPureOp .partneredInnerBytes e ρ he ?_ (hOpHead _ ?_)
  · cases hout : (e2ePureOps ℓ).eval .partneredInnerBytes (e.eval ρ) with
    | none => trivial
    | some out =>
        have hbl := partneredInnerBytes_length_le (e.eval ρ) out hout
        change Fits w (e2eEnc ℓ (.bytes 32) out).length
        rw [e2eEnc_bytes_length]
        refine hBlob _ ?_
        generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢
        omega
  · rcases hx : e.eval ρ with ⟨bobAcc, regIdA, hdr, c⟩
    rw [hx] at hhio hc
    dsimp only at hhio hc
    have hdom_io : ((e2ePureOps ℓ).dom .partneredInnerBytes).io (bobAcc, regIdA, hdr, c) =
        1 + 1 + (1 + 1 + (1 + hdrT.io hdr + ((c.length + 31) / 32 + 1))) := rfl
    cases hout : (e2ePureOps ℓ).eval .partneredInnerBytes (bobAcc, regIdA, hdr, c) with
    | none =>
        change ((e2ePureOps ℓ).dom .partneredInnerBytes).io (bobAcc, regIdA, hdr, c) +
          ((e2ePureOps ℓ).cod .partneredInnerBytes).io
            ((e2ePureOps ℓ).eval .partneredInnerBytes (bobAcc, regIdA, hdr, c)) ≤ _
        rw [hdom_io, hout]
        change _ + 1 ≤ _
        generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢
        omega
    | some out =>
        have hbl : out.length ≤ c.length :=
          partneredInnerBytes_length_le (bobAcc, regIdA, hdr, c) out hout
        change ((e2ePureOps ℓ).dom .partneredInnerBytes).io (bobAcc, regIdA, hdr, c) +
          ((e2ePureOps ℓ).cod .partneredInnerBytes).io
            ((e2ePureOps ℓ).eval .partneredInnerBytes (bobAcc, regIdA, hdr, c)) ≤ _
        rw [hdom_io, hout]
        change _ + (1 + ((out.length + 31) / 32 + 1)) ≤ _
        generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢
        omega

private theorem op_fits_encodeSessionRecord {ℓ w nIO : ℕ} (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .encodeSessionRecord)}
    {ρ : Env Γ} (he : exprFitsW w (e2eEnc ℓ) e ρ)
    (hhdr : HdrBytesBounded 15000 (e.eval ρ).1.2.2.2)
    (hg : (BitCodec.encode (e.eval ρ).2).length ≤ 18 * ℓ + 2 ^ 26) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .encodeSessionRecord e) ρ := by
  let inp := e.eval ρ
  have hbs_len := encode_e2eEncodeSessionRecord_length_le (ℓ := ℓ) (Pt := X25519Pt) inp
  have hval : ValFitsW w (e2eEnc ℓ) BinStT
      ((e2ePureOps ℓ).eval .encodeSessionRecord inp) := by
    change Fits w (BitCodec.encode (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) inp)).length
    exact fits_of_lt_64 hwWin (by
      have h1 : 18 * 10 ^ 6 + 2 ^ 26 + 6912002 < 2 ^ 64 := by norm_num
      have h2 : 18 * ℓ + 2 ^ 26 + 6912002 ≤ 18 * 10 ^ 6 + 2 ^ 26 + 6912002 := by
        generalize (2 : ℕ) ^ 26 = P26
        omega
      exact lt_of_le_of_lt (hbs_len.trans (Nat.add_le_add_right hg _ |>.trans h2)) h1)
  have hhio := hdr_io_le_of_bounded hhdr
  have hgio := ghostStIo_three_mul_le inp.2
  have hbio := binStIo_e2eEncodeSessionRecord_three_mul_le (ℓ := ℓ) (Pt := X25519Pt) inp
  refine exprFitsW_adapterPureOp .encodeSessionRecord e ρ he hval (hOpHead _ ?_)
  change ((e2ePureOps ℓ).dom .encodeSessionRecord).io (e.eval ρ) +
    ((e2ePureOps ℓ).cod .encodeSessionRecord).io
      ((e2ePureOps ℓ).eval .encodeSessionRecord (e.eval ρ)) ≤ _
  dsimp only [inp] at hgio hbio
  generalize hx : e.eval ρ = v at hhio hg hgio hbio ⊢
  rcases v with ⟨⟨regA, regB, bobR, hdr⟩, g⟩
  dsimp only at hhio hg hgio hbio
  have hdom_io : ((e2ePureOps ℓ).dom .encodeSessionRecord).io
      ((regA, (regB, (bobR, hdr))), g) =
      1 + (1 + 1 + (1 + 1 + (1 + 1 + hdrT.io hdr))) + ghostStIo g := rfl
  have hcod_io : ((e2ePureOps ℓ).cod .encodeSessionRecord).io
      ((e2ePureOps ℓ).eval .encodeSessionRecord ((regA, (regB, (bobR, hdr))), g)) =
      binStIo (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt)
        ((regA, (regB, (bobR, hdr))), g)) := rfl
  rw [hdom_io, hcod_io]
  have hg_num : 18 * ℓ + 2 ^ 26 ≤ 85108864 := by
    have : 18 * 10 ^ 6 + 2 ^ 26 ≤ 85108864 := by norm_num
    generalize (2 : ℕ) ^ 26 = P26 at this ⊢
    omega
  have hg' : (BitCodec.encode g).length ≤ 85108864 := hg.trans hg_num
  have hpow28 : (60000000 : ℕ) ≤ 2 ^ 28 := by norm_num
  generalize (2 : ℕ) ^ 28 = P28 at hpow28 ⊢
  omega

end OpAndExprFits

/-! ## §3. `compFitsW` for `init`, `finish`, and `handle` -/

section ReachAndFits

private theorem rho_init_eq_mapEnv (ℓ : ℕ) :
    (Env.cons () .nil : Env (S := atomicSig ℓ X25519Pt) [.unit]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (Env.cons () .nil : Env (S := e2eSig ℓ) [.unit]) := rfl

private theorem hop1Keygen_compFitsW_init_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {initC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [.unit] (.prod .unit σ)}
    (hσ : σ = hop1KeygenSatStateTy S ℓ)
    (hInit : initC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [.unit] (.prod .unit τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init) hσ.symm) :
    compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A initC (.cons () .nil) := by
  cases hσ
  rw [hInit, rho_init_eq_mapEnv ℓ]
  refine (compFitsW_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 (.cons () .nil)).2 ?_
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem hop1Keygen_compFitsW_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
      (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil) :=
  hop1Keygen_compFitsW_init_of S ℓ b qStart w hwWin A rfl
    (pSatKeygen_init_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

private theorem hop1Keygen_compFitsW_finish_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) {qTot : ℕ}
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {finC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, .bool] .bool}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = hop1KeygenSatStateTy S ℓ)
    (hFin : finC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) [τ, .bool] .bool)
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish) hσ.symm) :
    ∀ m s bOut, m ≤ qTot → ReachP m s →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A finC (.cons s (.cons bOut .nil)) := by
  let hw0 := hwPos hwWin
  cases hσ
  rw [hFin]
  intro m s bOut _ _
  rw [rho_finish_keygen_state_eq_mapEnv S ℓ s bOut]
  refine (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.2 _).2 ?_
  exact trivial

theorem hop1Keygen_compFitsW_finish (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) {qTot : ℕ}
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    ∀ m s bOut, m ≤ qTot → Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) m s →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
        (.cons s (.cons bOut .nil)) :=
  hop1Keygen_compFitsW_finish_of S ℓ b qStart w hwWin A rfl
    (pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

private theorem compFitsW_ite_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hb : exprFitsW w enc b ρ)
    (hc : b.eval ρ = true → compFitsW w enc A c ρ)
    (hd : b.eval ρ = false → compFitsW w enc A d ρ) :
    compFitsW w enc A (.ite b c d) ρ := by
  refine ⟨hb, ?_⟩
  cases h : b.eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hd h
  · simp only [↓reduceIte]; exact hc h

private theorem compFitsW_caseOpt_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ (.opt u)}
    {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ)
    (hn : e.eval ρ = none → compFitsW w enc A n ρ)
    (hs : ∀ x, e.eval ρ = some x → compFitsW w enc A s (.cons x ρ)) :
    compFitsW w enc A (.caseOpt e n s) ρ := by
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | none => exact hn h
  | some x => exact hs x h

private theorem compFitsW_caseSum_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ)
    (hl : ∀ x, e.eval ρ = .inl x → compFitsW w enc A l (.cons x ρ))
    (hr : ∀ y, e.eval ρ = .inr y → compFitsW w enc A r (.cons y ρ)) :
    compFitsW w enc A (.caseSum e l r) ρ := by
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr y => exact hr y h

private theorem compFitsW_bind_query_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {g : I.Tag} {e : Expr O Γ (I.dom g)}
    {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ)
    (hAns : ∀ y, A g (e.eval ρ) y → ValFitsW w enc (I.cod g) y)
    (hk : ∀ y, A g (e.eval ρ) y → compFitsW w enc A k (.cons y ρ)) :
    compFitsW w enc A (.bind (.query g e) k) ρ := by
  refine ⟨⟨he, hAns⟩, fun y hy => ?_⟩
  have hyA : A g (e.eval ρ) y := gsupp_query_inr_subset _ g (e.eval ρ) hy
  exact ⟨hAns y hyA, hk y hyA⟩

private theorem compFitsW_bind_ret_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ u} {k : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ)
    (hv : ValFitsW w enc u (e.eval ρ))
    (hk : compFitsW w enc A k (.cons (e.eval ρ) ρ)) :
    compFitsW w enc A (.bind (.ret e) k) ρ := by
  refine ⟨he, fun x hx => ?_⟩
  rw [(mem_gsupp_pure_iff _ _).1 hx]
  exact ⟨hv, hk⟩

private theorem compFitsW_bind_sample_bv256_of {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (e2eAdapterIface S ℓ BHDRCtlQuery.startDR)}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {k : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (BV256 :: Γ) t}
    {ρ : Env Γ}
    (hk : ∀ x : BitVec 256, compFitsW w (e2eEnc ℓ) A k (.cons x ρ)) :
    compFitsW w (e2eEnc ℓ) A
      (.bind (.sample (I := e2eAdapterIface S ℓ BHDRCtlQuery.startDR)
        (.base E2EUnifBase.bv256) .unit) k) ρ := by
  have f256 : ∀ x : BitVec 256, ValFitsW w (e2eEnc ℓ) BV256 x := by
    intro x
    change Fits w (BitCodec.encode x).length
    rw [encode_bitVec_length]
    exact fits_of_lt_64 hwWin (by norm_num)
  exact ⟨⟨trivial, fun x _ => f256 x⟩, fun x _ => ⟨f256 x, hk x⟩⟩

private theorem exprFitsW_noneSm_pair {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) :
    exprFitsW w (e2eEnc ℓ)
      (Expr.pair (t := (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R)
        adapterNoneSmRespExpr e) ρ :=
  ⟨⟨trivial, trivial, trivial⟩, he⟩

private theorem exprFitsW_someRr_pair {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)}
    (r : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ
      (.opt CryptoVerification.E2E.Costed.recvResultT))
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) {ρ : Env Γ}
    (hr : exprFitsW w (e2eEnc ℓ) r ρ)
    (he : exprFitsW w (e2eEnc ℓ) e ρ) :
    exprFitsW w (e2eEnc ℓ)
      (Expr.pair (t := (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R)
        (.inr (.pair .none (.pair r .none))) e) ρ :=
  ⟨⟨trivial, hr, trivial⟩, he⟩

private theorem exprFitsW_cliBobUpdateStateKeygenExpr {S : Setup} {ℓ w : ℕ}
    {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ))
    (instIdxVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) .nat)
    (instVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) (adapterInstMetaT (ℓ := ℓ)))
    (mRegIdVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) U32)
    (ρ : Env (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ)) :
    exprFitsW w (e2eEnc ℓ)
      (cliBobUpdateStateKeygenExpr (decT := x25519DecT) (encT := x25519EncT)
        σVar instIdxVar instVar mRegIdVar) ρ := by
  unfold cliBobUpdateStateKeygenExpr
  refine exprFitsW_caseOpt_of trivial trivial fun _ => ?_
  refine exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ => ?_
  exact ⟨⟨trivial, trivial, ⟨⟨trivial, trivial,
    exprFitsW_ite_of (c := .not (.snd (.var (.succ (.succ instVar))))) trivial trivial trivial,
    trivial⟩, trivial⟩⟩, trivial⟩

private theorem exprFitsW_cliAliceUpdateStateKeygenExpr {S : Setup} {ℓ w : ℕ}
    {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ))
    (instIdxVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) .nat)
    (ρ : Env (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ)) :
    exprFitsW w (e2eEnc ℓ)
      (cliAliceUpdateStateKeygenExpr (decT := x25519DecT) (encT := x25519EncT)
        σVar instIdxVar) ρ := by
  unfold cliAliceUpdateStateKeygenExpr
  refine exprFitsW_caseOpt_of trivial trivial fun _ => ?_
  refine exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ => ?_
  exact ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩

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
    {e : Expr O Γ (.opt u)} {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.caseOpt e n s) ρ)) :
    (e.eval ρ = none ∧ y ∈ gsupp I A (wireEval n ρ)) ∨
    ∃ x, e.eval ρ = some x ∧ y ∈ gsupp I A (wireEval s (.cons x ρ)) := by
  dsimp only [wireEval] at hy
  cases h : e.eval ρ with
  | none => rw [h] at hy; exact Or.inl ⟨rfl, hy⟩
  | some x => rw [h] at hy; exact Or.inr ⟨x, rfl, hy⟩

private theorem mem_gsupp_wireEval_caseSum {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀}
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t}
    {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.caseSum e l r) ρ)) :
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

private theorem mem_gsupp_wireEval_bind_sample {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)} {k : Comp O I (I.smp.sTy s :: Γ) t}
    {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind (.sample s e) k) ρ)) :
    ∃ x : (I.smp.sTy s).denote, y ∈ gsupp I A (wireEval k (.cons x ρ)) := by
  obtain ⟨x, _, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  exact ⟨x, hyk⟩

private theorem compFitsW_kiOrCtlArmKeygen (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hKiA : ∀ x y, A (.inl (.inr (.inr .ki))) x y →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17)
    (hE2EAnsV : ∀ (g : E2EAdapterTag) x y,
      e2eAnsPred S ℓ w (hwPos hwWin) A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (kc : (Ty.sum (keyIndQT S) (sidT S)).denote)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2)
    (hbqFit : b.q_total + 1 < 2 ^ w) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT)
      (.cons kc (.cons s (.cons qv .nil))) := by
  let hw0 := hwPos hwWin
  have fId : Fits w (M_id_on S b) := by
    show M_id_on S b < 2 ^ w; unfold M_id_on M_on; omega
  have c1 : Fits w (s.2.2.1.length + 1) := by
    have := hMirBnd.1; unfold M_id_on M_on at this; show _ < 2 ^ w; omega
  unfold cliAdapterKiOrCtlArmHop1Keygen
  refine compFitsW_caseSum_of trivial (fun kq _ => ?_) (fun sid _ => ?_)
  · refine compFitsW_ite_of (exprFitsW_isRoQueryExpr (w := w) (.v0) _ trivial)
      (fun _ => compFitsW_bind_query_of trivial (fun y hy => hE2EAnsV .ki _ y hy)
        (fun _ _ => ⟨trivial, trivial⟩))
      fun _ => ?_
    refine compFitsW_ite_of
      (exprFitsW_isUninitGenOpkExpr b hwWin hS (.snd (.snd .v2)) .v0 _ trivial trivial hbqFit)
      (fun _ => ⟨trivial, trivial⟩) fun _ => ?_
    refine compFitsW_caseSum_of trivial (fun u _ => ?_) (fun kqRest _ => ?_)
    · refine compFitsW_bind_query_of trivial (fun y hy => hE2EAnsV .ki _ y hy) fun kr hkr_e2e => ?_
      have hkr_len : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) kr)).length ≤ 2 ^ 17 :=
        hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
      refine compFitsW_caseSum_of trivial (fun _ _ => ⟨trivial, trivial⟩) fun r1 _ => ?_
      refine compFitsW_caseSum_of trivial (fun iks _ => ?_) fun r2 _ => ?_
      · refine compFitsW_bind_sample_bv256_of hwWin fun x => ?_
        exact ⟨trivial, trivial, trivial,
          ⟨fId, ⟨trivial, trivial, exprFitsW_bv256LowU32Expr hwWin .v0 _ trivial⟩, trivial, c1⟩,
          trivial⟩
      · exact ⟨exprFitsW_translateKeyIndRUpExpr hwWin .v2 _ trivial hkr_len, trivial⟩
    · refine compFitsW_bind_query_of
        (exprFitsW_translateKeyIndQDownExpr hwWin (.inr .v0) _ trivial)
        (fun y hy => hE2EAnsV .ki _ y hy) fun kr hkr_e2e => ?_
      have hkr_len : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) kr)).length ≤ 2 ^ 17 :=
        hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
      exact ⟨exprFitsW_translateKeyIndRUpExpr hwWin .v0 _ trivial hkr_len, trivial, trivial,
        exprFitsW_stepBaseMirrorKeygenNonInitExpr S ℓ b w (.snd (.snd .v4))
          (translateKeyIndQDownExpr (.inr .v1)) .v0 _
          trivial (exprFitsW_translateKeyIndQDownExpr hwWin (.inr .v1) _ trivial) trivial
          hMirBnd hbqFit⟩
  · refine compFitsW_bind_query_of trivial (fun y hy => hE2EAnsV .ctl _ y hy)
      fun y _ => ?_
    refine compFitsW_caseOpt_of trivial (fun _ => ⟨trivial, trivial⟩) fun idx _ => ?_
    let ρ_ctl := Env.cons idx (.cons y (.cons sid (.cons kc (.cons s (.cons qv .nil)))))
    have hGuard := (guardPromoteKeygenExpr_fits_and_hdr S ℓ b w hwWin hS
      (.snd (.snd .v4)) .v2 ρ_ctl trivial trivial hDrvBytes hbqFit).1
    exact compFitsW_caseOpt_of hGuard (fun _ => ⟨trivial, trivial⟩)
      (fun _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)

private theorem ct_len_of_bits_le {ℓ nIO : ℕ} (hℓ : ℓ < 10 ^ 6) (h28_le_nIO : 2 ^ 28 ≤ nIO)
    {ct : Bytes} (hct_bits : (BitCodec.encode (some ct)).length ≤ 18 * ℓ + 2 ^ 26) :
    ct.length ≤ 2 * nIO + 2 ^ 26 := by
  have hs : (BitCodec.encode (some ct)).length = 9 * ct.length + 2 := by
    change (true :: BitCodec.encode ct).length = _
    rw [List.length_cons, encode_bytes_length]
  have h1 : 18 * 10 ^ 6 ≤ 2 * 2 ^ 28 := by norm_num
  have h2 : 18 * ℓ ≤ 2 * nIO := by
    calc 18 * ℓ ≤ 18 * 10 ^ 6 := Nat.mul_le_mul_left _ (le_of_lt hℓ)
      _ ≤ 2 * 2 ^ 28 := h1
      _ ≤ 2 * nIO := Nat.mul_le_mul_left _ h28_le_nIO
  generalize (2 : ℕ) ^ 26 = P26 at hct_bits ⊢
  omega

private theorem compFitsW_trArmKeygen (S : Setup) (ℓ w nIO : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (h28_le_nIO : 2 ^ 28 ≤ nIO)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hTr : ∀ x (y : Option Bytes),
      A (.inl (.inr (.inr .tr))) x y → (BitCodec.encode y).length ≤ 18 * ℓ + 2 ^ 26)
    (hE2EAnsV : ∀ (g : E2EAdapterTag) x y,
      e2eAnsPred S ℓ w (hwPos hwWin) A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote)
    (trP : _)
    (hisqFit : Fits w isq.1)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons trP (.cons isq (.cons s (.cons qv .nil)))) := by
  unfold cliAdapterTrArmKeygen
  refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial)
    fun inst hInst => ?_
  dsimp only [Expr.eval, Expr.v1, Expr.v2] at hInst; simp only [Env.get] at hInst
  have hhdrB : HdrBytesBounded 15000 inst.1.2.2.2 := hInstBytes isq.1 hisqFit inst hInst
  refine compFitsW_bind_query_of ⟨trivial, trivial⟩
    (fun y hy => hE2EAnsV .tr _ y hy) fun y hy => ?_
  refine compFitsW_caseOpt_of trivial (fun _ => exprFitsW_noneSm_pair _ trivial) fun ct hct => ?_
  dsimp only [Expr.eval, Expr.v0] at hct; simp only [Env.get] at hct
  subst hct
  have hct_len := ct_len_of_bits_le hℓ h28_le_nIO
    (hTr _ (some ct) ((e2eAnsPred_tr_iff S ℓ w (hwPos hwWin) A _ (some ct)).1 hy))
  exact ⟨⟨exprFitsW_ite_of trivial
    (op_fits_wrapWhisperWire hOpHead hBlob trivial hct_len)
    (exprFitsW_ite_of ⟨trivial, trivial⟩
      (op_fits_wrapWhisperWire hOpHead hBlob trivial hct_len)
      (op_fits_wrapPreKeyWire hℓ hOpHead hBlob ⟨trivial, trivial, trivial⟩
        hhdrB hct_len)), trivial, trivial⟩, trivial⟩

private theorem compFitsW_chArmKeygen (S : Setup) (ℓ w nIO : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (h28_le_nIO : 2 ^ 28 ≤ nIO)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hCh : ∀ x (y : Option Bytes),
      A (.inl (.inr (.inr .ch))) x y → (BitCodec.encode y).length ≤ 18 * ℓ + 2 ^ 26)
    (hE2EAnsV : ∀ (g : E2EAdapterTag) x y,
      e2eAnsPred S ℓ w (hwPos hwWin) A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote)
    (rest1 chP : _)
    (hisqFit : Fits w isq.1)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons chP (.cons rest1 (.cons isq (.cons s (.cons qv .nil))))) := by
  unfold cliAdapterChArmKeygen
  refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial)
    fun inst hInst => ?_
  dsimp only [Expr.eval, Expr.v2, Expr.v3] at hInst; simp only [Env.get] at hInst
  have hhdrB : HdrBytesBounded 15000 inst.1.2.2.2 := hInstBytes isq.1 hisqFit inst hInst
  refine compFitsW_bind_query_of ⟨trivial, trivial⟩
    (fun y hy => hE2EAnsV .ch _ y hy) fun y hy => ?_
  refine compFitsW_caseOpt_of trivial (fun _ => exprFitsW_noneSm_pair _ trivial) fun ct hct => ?_
  dsimp only [Expr.eval, Expr.v0] at hct; simp only [Env.get] at hct
  subst hct
  have hct_len := ct_len_of_bits_le hℓ h28_le_nIO
    (hCh _ (some ct) ((e2eAnsPred_ch_iff S ℓ w (hwPos hwWin) A _ (some ct)).1 hy))
  exact ⟨⟨exprFitsW_ite_of trivial
    (op_fits_wrapWhisperWire hOpHead hBlob trivial hct_len)
    (exprFitsW_ite_of ⟨trivial, trivial⟩
      (op_fits_wrapWhisperWire hOpHead hBlob trivial hct_len)
      (op_fits_wrapPreKeyWire hℓ hOpHead hBlob ⟨trivial, trivial, trivial⟩
        hhdrB hct_len)), trivial, trivial⟩, trivial⟩

private theorem compFitsW_dlArmKeygen (S : Setup) (ℓ w nIO : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hnIOFit : Fits w nIO)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hE2EAnsV : ∀ (g : E2EAdapterTag) x y,
      e2eAnsPred S ℓ w (hwPos hwWin) A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote)
    (rest1 rest2 : _)
    (dlP : (Ty.prod .bool (B (ℓ := ℓ) 32)).denote)
    (hisqFit : Fits w isq.1)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2)
    (hc_le : dlP.2.length ≤ nIO) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons dlP (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))) := by
  have fZero : Fits w 0 := fits_of_lt_64 hwWin (by norm_num)
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have hc_le_w : dlP.2.length ≤ 2 * nIO + 2 ^ 26 := by
    generalize (2 : ℕ) ^ 26 = P26; omega
  unfold cliAdapterDlArmKeygen
  refine compFitsW_ite_of trivial (fun _ => ?_) (fun _ => ?_)
  · refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial)
      fun inst hInst => ?_
    dsimp only [Expr.eval, Expr.v3, Expr.v4] at hInst; simp only [Env.get] at hInst
    have hhdr1B : HdrBytesBounded 15000 inst.1.2.2.2 := hInstBytes isq.1 hisqFit inst hInst
    refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial)
      fun origMeta hOrig => ?_
    dsimp only [Expr.eval, Expr.v4, Expr.v5] at hOrig; simp only [Env.get] at hOrig
    have hhdr0B : HdrBytesBounded 15000 origMeta.2 := hOrigBytes isq.1 hisqFit origMeta hOrig
    refine compFitsW_caseOpt_of (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial hc_le)
      (fun _ => ?_) (fun out hPPK => ?_)
    · refine compFitsW_caseOpt_of (op_fits_splitWhisperWire hOpHead hBlob trivial hc_le)
        (fun _ => compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_noneSm_pair _ trivial))
        fun body hSW => ?_
      dsimp only [Expr.eval, Expr.v2] at hSW
      have hb_le : body.length ≤ dlP.2.length := splitWhisperWire_length_le dlP.2 body hSW
      refine compFitsW_caseOpt_of
        (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial (hb_le.trans hc_le))
        (fun _ => compFitsW_ite_of
          ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hb_le.trans hc_le), fZero⟩
          (fun _ => compFitsW_bind_query_of
            ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial (hb_le.trans hc_le_w)⟩
            (fun y hy => hE2EAnsV .ij _ y hy)
            (fun _ _ => exprFitsW_noneSm_pair _ trivial))
          (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩
            (fun y hy => hE2EAnsV .dl _ y hy)
            (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial)))
        (fun _ _ => compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_noneSm_pair _ trivial))
    · dsimp only [Expr.eval, Expr.v2] at hPPK
      obtain ⟨_, hin_le⟩ := parsePreKeyWire_out_props dlP.2 out hPPK
      refine compFitsW_ite_of
        ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hin_le.trans hc_le), fZero⟩
        (fun _ => compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial (hin_le.trans hc_le_w)⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_noneSm_pair _ trivial))
        fun _ => ?_
      refine compFitsW_caseOpt_of
        (op_fits_partneredInnerBytes hOpHead hBlob ⟨trivial, trivial, trivial, trivial⟩ hhdr1B hc_le)
        (fun _ => compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_noneSm_pair _ trivial))
        fun inner' hPIB => ?_
      dsimp only [adapterPureOp, Expr.eval, Expr.v1, Expr.v2, Expr.v3] at hPIB; simp only [Env.get] at hPIB
      have hinner'_le : inner'.length ≤ dlP.2.length :=
        partneredInnerBytes_length_le (inst.2, (inst.1.1, (inst.1.2.2.2, dlP.2))) inner' hPIB
      refine compFitsW_bind_ret_of trivial hisqFit ?_
      refine compFitsW_bind_ret_of trivial f32 ?_
      refine compFitsW_bind_query_of
        ⟨trivial, trivial,
          op_fits_wrapPreKeyWire hℓ hOpHead hBlob ⟨trivial, trivial, trivial⟩
            hhdr0B (hinner'_le.trans hc_le_w)⟩
        (fun y hy => hE2EAnsV .dl _ y hy) fun _ _ => ?_
      exact exprFitsW_someRr_pair _ _ trivial (exprFitsW_cliBobUpdateStateKeygenExpr _ _ _ _ _)
  · refine compFitsW_caseOpt_of (op_fits_splitWhisperWire hOpHead hBlob trivial hc_le)
      (fun _ => compFitsW_ite_of ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial hc_le, fZero⟩
        (fun _ => compFitsW_bind_query_of ⟨trivial, trivial⟩
          (fun y hy => hE2EAnsV .dl _ y hy)
          (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
        (fun _ => exprFitsW_noneSm_pair _ trivial))
      fun body hSW => ?_
    dsimp only [Expr.eval, Expr.v0] at hSW
    have hb_le : body.length ≤ dlP.2.length := splitWhisperWire_length_le dlP.2 body hSW
    refine compFitsW_ite_of
      ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hb_le.trans hc_le), fZero⟩
      (fun _ => exprFitsW_noneSm_pair _ trivial)
      fun _ => ?_
    refine compFitsW_bind_ret_of trivial hisqFit ?_
    refine compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩
      (fun y hy => hE2EAnsV .dl _ y hy) fun _ _ => ?_
    exact exprFitsW_someRr_pair _ _ trivial (exprFitsW_cliAliceUpdateStateKeygenExpr _ _ _)

private theorem compFitsW_ijArmKeygen (S : Setup) (ℓ w nIO : ℕ) (hwWin : RAMWordWindow w)
    (hnIOFit : Fits w nIO)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hE2EAnsV : ∀ (g : E2EAdapterTag) x y,
      e2eAnsPred S ℓ w (hwPos hwWin) A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote)
    (rest1 rest2 rest3 : _)
    (ijP : (Ty.prod .bool (B (ℓ := ℓ) 32)).denote)
    (hisqFit : Fits w isq.1)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hc_le : ijP.2.length ≤ nIO) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
        (.cons isq (.cons s (.cons qv .nil))))))) := by
  have fCap : Fits w stdinCapBytes := fits_of_lt_64 hwWin (by unfold stdinCapBytes; norm_num)
  have fZero : Fits w 0 := fits_of_lt_64 hwWin (by norm_num)
  have hc_le_w : ijP.2.length ≤ 2 * nIO + 2 ^ 26 := by
    generalize (2 : ℕ) ^ 26 = P26; omega
  unfold cliAdapterIjArmKeygen
  refine compFitsW_ite_of trivial (fun _ => ?_) (fun _ => ?_)
  · refine compFitsW_caseOpt_of (op_fits_splitWhisperWire hOpHead hBlob trivial hc_le)
      (fun _ => ?_) (fun body hSW => ?_)
    · refine compFitsW_caseOpt_of (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial hc_le)
        (fun _ => compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_noneSm_pair _ trivial))
        fun out hPPK => ?_
      dsimp only [Expr.eval, Expr.v0] at hPPK
      obtain ⟨_, hin_le⟩ := parsePreKeyWire_out_props ijP.2 out hPPK
      refine compFitsW_ite_of
        ⟨⟨fCap, op_fits_bytesLen hwWin hnIOFit hOpHead trivial hc_le⟩,
          op_fits_checkShortCiphertext hOpHead ⟨trivial, trivial⟩ hc_le
            (fun _ h => by
              dsimp only [Expr.eval, Expr.v0] at h; simp only [Env.get] at h
              rw [← Option.some.inj h]; exact hin_le.trans hc_le)⟩
        (fun _ => ?_)
        (fun _ => compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_noneSm_pair _ trivial))
      refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial)
        fun inst hInst => ?_
      dsimp only [Expr.eval, Expr.v5, Expr.v6] at hInst; simp only [Env.get] at hInst
      have hhdr1B : HdrBytesBounded 15000 inst.1.2.2.2 := hInstBytes isq.1 hisqFit inst hInst
      refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial)
        fun origMeta _ => ?_
      refine compFitsW_ite_of trivial
        (fun _ => compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_noneSm_pair _ trivial))
        fun _ => ?_
      refine compFitsW_caseOpt_of
        (op_fits_partneredInnerBytes hOpHead hBlob ⟨trivial, trivial, trivial, trivial⟩ hhdr1B hc_le)
        (fun _ => compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_noneSm_pair _ trivial))
        fun inner' hPIB => ?_
      dsimp only [adapterPureOp, Expr.eval, Expr.v1, Expr.v3] at hPIB; simp only [Env.get] at hPIB
      have hinner'_le : inner'.length ≤ ijP.2.length :=
        partneredInnerBytes_length_le (true, (inst.1.1, (inst.1.2.2.2, ijP.2))) inner' hPIB
      refine compFitsW_ite_of
        ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hinner'_le.trans hc_le), fZero⟩
        (fun _ => compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
        fun _ => ?_
      exact compFitsW_caseOpt_of
        (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial (hinner'_le.trans hc_le))
        (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
        (fun _ _ => compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial (hinner'_le.trans hc_le_w)⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
    · dsimp only [Expr.eval, Expr.v0] at hSW
      have hb_le : body.length ≤ ijP.2.length := splitWhisperWire_length_le ijP.2 body hSW
      refine compFitsW_ite_of
        ⟨⟨fCap, op_fits_bytesLen hwWin hnIOFit hOpHead trivial hc_le⟩,
          op_fits_checkShortCiphertext hOpHead ⟨trivial, trivial⟩ hc_le
            (fun _ h => nomatch h)⟩
        (fun _ => compFitsW_caseOpt_of
          (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial (hb_le.trans hc_le))
          (fun _ => compFitsW_ite_of
            ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hb_le.trans hc_le), fZero⟩
            (fun _ => compFitsW_bind_query_of
              ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
              (fun y hy => hE2EAnsV .ij _ y hy)
              (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
            (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩
              (fun y hy => hE2EAnsV .ij _ y hy)
              (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial)))
          (fun _ _ => compFitsW_bind_query_of
            ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial (hb_le.trans hc_le_w)⟩
            (fun y hy => hE2EAnsV .ij _ y hy)
            (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial)))
        (fun _ => compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_noneSm_pair _ trivial))
  · refine compFitsW_caseOpt_of (op_fits_splitWhisperWire hOpHead hBlob trivial hc_le)
      (fun _ => exprFitsW_noneSm_pair _ trivial)
      fun body hSW => ?_
    dsimp only [Expr.eval, Expr.v0] at hSW
    have hb_le : body.length ≤ ijP.2.length := splitWhisperWire_length_le ijP.2 body hSW
    refine compFitsW_ite_of
      ⟨⟨fCap, op_fits_bytesLen hwWin hnIOFit hOpHead trivial hc_le⟩,
        op_fits_checkShortCiphertext hOpHead ⟨trivial, trivial⟩ hc_le
          (fun _ h => nomatch h)⟩
      (fun _ => compFitsW_caseOpt_of
        (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial (hb_le.trans hc_le))
        (fun _ => compFitsW_ite_of
          ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hb_le.trans hc_le), fZero⟩
          (fun _ => compFitsW_bind_query_of
            ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
            (fun y hy => hE2EAnsV .ij _ y hy)
            (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
          fun _ => compFitsW_bind_ret_of trivial hisqFit
            (compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩
              (fun y hy => hE2EAnsV .ij _ y hy) fun _ _ =>
              exprFitsW_someRr_pair _ _ trivial (exprFitsW_cliAliceUpdateStateKeygenExpr _ _ _)))
        (fun _ _ => compFitsW_bind_ret_of trivial hisqFit
          (compFitsW_bind_query_of
            ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial (hb_le.trans hc_le_w)⟩
            (fun y hy => hE2EAnsV .ij _ y hy) fun _ _ =>
            exprFitsW_someRr_pair _ _ trivial (exprFitsW_cliAliceUpdateStateKeygenExpr _ _ _))))
      (fun _ => exprFitsW_noneSm_pair _ trivial)

private theorem compFitsW_crArmKeygen (S : Setup) (ℓ w nIO : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hCr : ∀ x (y : Option (GhostState Bytes)),
      A (.inl (.inr (.inr .cr))) x y → (BitCodec.encode y).length ≤ 18 * ℓ + 2 ^ 26)
    (hE2EAnsV : ∀ (g : E2EAdapterTag) x y,
      e2eAnsPred S ℓ w (hwPos hwWin) A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote)
    (rest1 rest2 rest3 : _)
    (crP : Bool)
    (hisqFit : Fits w isq.1)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (adapterCrArm S ℓ BHDRCtlQuery.startDR bhCtlUnStart x25519DecT x25519EncT
        (drvMirrorKeygenTy S ℓ))
      (.cons crP (.cons rest3 (.cons rest2 (.cons rest1
        (.cons isq (.cons s (.cons qv .nil))))))) := by
  unfold adapterCrArm
  refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial)
    fun inst hInst => ?_
  dsimp only [Expr.eval, Expr.v4, Expr.v5] at hInst; simp only [Env.get] at hInst
  have hhdrB : HdrBytesBounded 15000 inst.1.2.2.2 := hInstBytes isq.1 hisqFit inst hInst
  refine compFitsW_bind_query_of ⟨trivial, trivial⟩
    (fun y hy => hE2EAnsV .cr _ y hy) fun y hy => ?_
  refine compFitsW_caseOpt_of trivial (fun _ => exprFitsW_noneSm_pair _ trivial) fun gSt hgSt => ?_
  dsimp only [Expr.eval, Expr.v0] at hgSt; simp only [Env.get] at hgSt
  subst hgSt
  have hg_bits : (BitCodec.encode (some gSt)).length ≤ 18 * ℓ + 2 ^ 26 :=
    hCr _ (some gSt) ((e2eAnsPred_cr_iff S ℓ w (hwPos hwWin) A _ (some gSt)).1 hy)
  have hg_len : (BitCodec.encode gSt).length ≤ 18 * ℓ + 2 ^ 26 := by
    have hs : (BitCodec.encode (some gSt)).length = (BitCodec.encode gSt).length + 1 := by
      change (true :: BitCodec.encode gSt).length = _
      exact List.length_cons
    generalize (2 : ℕ) ^ 26 = P26 at hg_bits ⊢
    omega
  exact ⟨⟨trivial, trivial,
    op_fits_encodeSessionRecord hwWin hℓ hOpHead ⟨trivial, trivial⟩ hhdrB hg_len⟩,
    trivial⟩

private theorem compFitsW_e2e_handleKeygen (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s₀.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2)
    {gq : (BhCliGA S ℓ).Domain}
    (hlen : (BitCodec.encode gq).length ≤ n) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)) := by
  let hw0 := hwPos hwWin
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨_, hnIOFit, hqTotFit, hn_le_nIO, h28_le_nIO, hnIO_sub20, hOpHead, hBlob⟩ :=
    hop1WidthCore_bounds hwWin hWC
  have hnFit : Fits w n := lt_of_le_of_lt hn_le_nIO hnIOFit
  have hnSub20 : n ≤ 2 ^ (w - 20) := le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)
  have hqStartFit : Fits w qStart := by show qStart < 2 ^ w; omega
  have hbqFit : b.q_total + 1 < 2 ^ w := by omega
  have hAnsV := hop1ActiveAns_valFitsW hwWin hS hℓ hA
  have hE2EAnsV : ∀ (g : E2EAdapterTag) x y, e2eAnsPred S ℓ w hw0 A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y := by
    intro g x y hy
    have htag : (@hop1ActiveTag S ℓ w hw0) (toCompTag S ℓ w hw0 g) := trivial
    have hv := hAnsV (toCompTag S ℓ w hw0 g) _ _ htag hy
    exact (valFitsW_toAtomicVal_iff ℓ w _ y).1
      ((valFitsW_castDen (toCompTag_cod_eq S ℓ w hw0 g) _).1 hv)
  obtain ⟨hKiA, _, hTr, hCh, _, _, hCr⟩ := hA
  obtain ⟨_, _, hSmLen⟩ := qenc_clampSatGq_props hwWin hℓ hnFit hnSub20 gq hlen
  let qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote :=
    (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)
  change compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w hw0 A)
    (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
    (.cons s₀ (.cons qv .nil))
  unfold cliAdapterHop1KeygenHandle
  refine compFitsW_caseSum_of trivial
    (fun kc _ => compFitsW_kiOrCtlArmKeygen S ℓ b w hwWin hS hKiA hE2EAnsV s₀ qv kc
      hMirBnd hDrvBytes hbqFit)
    fun isq hisq => ?_
  dsimp only [Expr.eval, Expr.v1] at hisq; simp only [Env.get] at hisq
  refine compFitsW_ite_of ⟨trivial, hqStartFit⟩
    (fun hlt_b => ?_)
    (fun _ => exprFitsW_noneSm_pair _ trivial)
  dsimp only [Expr.eval, Expr.v0] at hlt_b; simp only [Env.get] at hlt_b
  have hlt : isq.1 < qStart := of_decide_eq_true hlt_b
  have hisqFit : Fits w isq.1 := lt_trans hlt hqStartFit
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
  refine compFitsW_caseSum_of trivial
    (fun trP _ => compFitsW_trArmKeygen S ℓ w nIO hwWin hℓ h28_le_nIO hOpHead hBlob hTr hE2EAnsV
      s₀ qv isq trP hisqFit hInstBytes)
    (fun rest1 hsq1 => ?_)
  dsimp only [Expr.eval, Expr.v0] at hsq1; simp only [Env.get] at hsq1
  refine compFitsW_caseSum_of trivial
    (fun chP _ => compFitsW_chArmKeygen S ℓ w nIO hwWin hℓ h28_le_nIO hOpHead hBlob hCh hE2EAnsV
      s₀ qv isq rest1 chP hisqFit hInstBytes)
    (fun rest2 hsq2 => ?_)
  dsimp only [Expr.eval, Expr.v0] at hsq2; simp only [Env.get] at hsq2
  refine compFitsW_caseSum_of trivial
    (fun dlP hsq3 => ?_)
    (fun rest3 hsq3 => ?_)
  · dsimp only [Expr.eval, Expr.v0] at hsq3; simp only [Env.get] at hsq3
    have hdl_eq : CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = .inr (.inr (.inl dlP)) := by
      have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq := congrArg Prod.snd hisq_eq
      rw [← h2, hsq1, hsq2, hsq3]
    have hc_le_n : 9 * dlP.2.length + 8 ≤ n := hdl_c dlP.1 dlP.2 hdl_eq
    exact compFitsW_dlArmKeygen S ℓ w nIO hwWin hℓ hnIOFit hOpHead hBlob hE2EAnsV
      s₀ qv isq rest1 rest2 dlP hisqFit hInstBytes hOrigBytes (by omega)
  · dsimp only [Expr.eval, Expr.v0] at hsq3; simp only [Env.get] at hsq3
    refine compFitsW_caseSum_of trivial
      (fun ijP hsq4 => ?_)
      (fun crP _ => compFitsW_crArmKeygen S ℓ w nIO hwWin hℓ hOpHead hCr hE2EAnsV
        s₀ qv isq rest1 rest2 rest3 crP hisqFit hInstBytes)
    dsimp only [Expr.eval, Expr.v0] at hsq4; simp only [Env.get] at hsq4
    have hij_eq : CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq =
        .inr (.inr (.inr (.inl ijP))) := by
      have h2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq := congrArg Prod.snd hisq_eq
      rw [← h2, hsq1, hsq2, hsq3, hsq4]
    have hc_le_n : 9 * ijP.2.length + 7 ≤ n := hij_c ijP.1 ijP.2 hij_eq
    exact compFitsW_ijArmKeygen S ℓ w nIO hwWin hnIOFit hOpHead hBlob hE2EAnsV
      s₀ qv isq rest1 rest2 rest3 ijP hisqFit hInstBytes (by omega)

private theorem hop1Keygen_compFitsW_handle_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = hop1KeygenSatStateTy S ℓ)
    (hR : ∀ m s, ReachP m s ↔ Hop1KeygenReachState S ℓ b w (castDen hσ s))
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      m < b.q_total + qStart + qDR →
      ReachP (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A handleC
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) := by
  let hw0 := hwPos hwWin
  cases hσ
  rw [hHandle]
  intro m s gq _ hReach hlen
  obtain ⟨_, hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩ := (hR (m + 1) s).1 hReach
  rw [rho_handle_keygen_state_eq_mapEnv S ℓ w s gq]
  exact (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).2
    (compFitsW_e2e_handleKeygen S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA
      (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
      hMirBnd hDrvBytes hInstBytes hOrigBytes hlen)

theorem hop1Keygen_compFitsW_handle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      m < b.q_total + qStart + qDR →
      Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) :=
  hop1Keygen_compFitsW_handle_of S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA rfl
    (fun _ _ => Iff.rfl)
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

/-! ## §4. `Hop1KeygenReach` Preservation (`init` & `step`) -/

private theorem hop1KeygenReach_init_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w qTot : ℕ)
    (hwWin : RAMWordWindow w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (cInit : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) [.unit] (.prod .unit (cliAdapterKeygenStateTy S ℓ)))
    (hSimple : SimpleCompWithSamp cInit)
    (hOps : CompOps (IsPureLeftOp ℓ) cInit)
    (hcInit : cInit = .ret (.pair .unit
      (.pair (.tconst .none)
        (.pair (.tconst (.bool false))
          (.pair .nil (.pair .nil (.pair .nil (.pair .nil (.tconst .none)))))))))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {initC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [.unit] (.prod .unit σ)}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = hop1KeygenSatStateTy S ℓ)
    (hR : ∀ m s, ReachP m s ↔ Hop1KeygenReachState S ℓ b w (castDen hσ s))
    (hInit : initC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [.unit] (.prod .unit τ))
      (fullLiftC S ℓ w (hwPos hwWin) cInit) hσ.symm) :
    ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (wireEval initC (.cons () .nil)),
      ReachP qTot v.2 := by
  cases hσ
  rw [hInit, rho_init_eq_mapEnv ℓ]
  intro v hv
  obtain ⟨y, hy, hv_eq⟩ := (gsupp_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A
    cInit hSimple hOps (.cons () .nil) v).1 hv
  rw [hcInit] at hy
  have hy_eq : y = ((), ((fun _ => none), ((fun _ => false),
      ([], ([], ([], ([], (fun _ => none)))))))) :=
    (mem_gsupp_pure_iff _ _).1 hy
  have hv2_raw : v.2 = toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) y.2 :=
    congrArg Prod.snd hv_eq
  have hv2 : ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) v.2 = y.2 :=
    (congrArg (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ)) hv2_raw).trans
      (ofAtomicVal_toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) y.2)
  have hFit0 : Fits w 0 := fits_of_lt_64 hwWin (by norm_num)
  refine (hR qTot v.2).2 ((hop1KeygenReachState_iff_e2e S ℓ b w v.2).2 ?_)
  dsimp only
  rw [hv2, hy_eq]
  dsimp only
  exact ⟨⟨fun _ _ => trivial, fun _ _ => trivial,
    ⟨hFit0, fun _ h => False.elim (List.not_mem_nil h)⟩,
    ⟨hFit0, fun _ h => False.elim (List.not_mem_nil h)⟩,
    ⟨hFit0, fun _ h => False.elim (List.not_mem_nil h)⟩,
    ⟨hFit0, fun _ h => False.elim (List.not_mem_nil h)⟩,
    fun _ _ => trivial⟩,
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
    ⟨fun _ h => False.elim (List.not_mem_nil h),
     fun _ h => False.elim (List.not_mem_nil h),
     fun _ h => False.elim (List.not_mem_nil h),
     fun _ h => False.elim (List.not_mem_nil h)⟩,
    (fun _ _ _ h => nomatch h),
    (fun _ _ _ h => nomatch h)⟩

theorem hop1KeygenReach_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w qTot : ℕ)
    (hwWin : RAMWordWindow w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil)),
      Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) qTot v.2 :=
  hop1KeygenReach_init_of S ℓ b w qTot hwWin A
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 rfl rfl
    (fun _ _ => Iff.rfl)
    (pSatKeygen_init_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

private theorem reach_inv_kiOrCtlArmKeygen (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hKiA : ∀ x y, A (.inl (.inr (.inr .ki))) x y →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (kc : (Ty.sum (keyIndQT S) (sidT S)).denote)
    (gq : (BhCliGA S ℓ).Domain)
    (hqv_def : qv = (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq))
    (hqv : qv = .inl kc)
    (hKiBnd : ∀ q_ki, gq = .inl (.inl q_ki) →
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) → BundleBytesBounded (2 ^ (w - 20)) bnd) ∧
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) → BundleBytesBounded (2 ^ (w - 20)) bnd))
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2)
    (hbqFit : b.q_total + 1 < 2 ^ w)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT)
        (.cons kc (.cons s (.cons qv .nil))))) :
    DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b y.2.2.2 ∧
    DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) y.2.2.2 ∧
    InstTblBytesBounded w (ℓ := ℓ) y.2.1 ∧
    OrigInstTblBytesBounded w (ℓ := ℓ) y.2.2.2.2.2.2.2 := by
  let hw0 := hwPos hwWin
  have hUnchanged : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2 ∧
      DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2 ∧
      InstTblBytesBounded w (ℓ := ℓ) s.1 ∧
      OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2 :=
    ⟨hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩
  unfold cliAdapterKiOrCtlArmHop1Keygen at hy
  rcases mem_gsupp_wireEval_caseSum hy with ⟨kq, hkc, hy1⟩ | ⟨sid, _, hy1⟩
  · dsimp only [Expr.eval, Expr.v0] at hkc; simp only [Env.get] at hkc
    have hgq_ki : ∃ q_ki, gq = .inl (.inl q_ki) ∧
        kq = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki := by
      rw [hqv_def, hkc] at hqv
      rcases gq with (q_ki | _) | _
      · dsimp only [clampSatGq, e2eAdapterCodec] at hqv
        exact ⟨q_ki, rfl, Sum.inl.inj (Sum.inl.inj hqv.symm)⟩
      · dsimp only [clampSatGq, e2eAdapterCodec] at hqv; cases hqv
      · dsimp only [clampSatGq, e2eAdapterCodec] at hqv; cases hqv
    obtain ⟨q_ki, hgq_eq, hkq_eq⟩ := hgq_ki
    obtain ⟨hkq1, hkq2⟩ := hKiBnd q_ki hgq_eq
    rcases mem_gsupp_wireEval_ite hy1 with ⟨_, hy2⟩ | ⟨_, hy2⟩
    · obtain ⟨_, _, hy3⟩ := mem_gsupp_wireEval_bind_query hy2
      rw [eq_of_mem_gsupp_wireEval_ret hy3]
      exact hUnchanged
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · rw [eq_of_mem_gsupp_wireEval_ret hy3]
        exact hUnchanged
      · rcases mem_gsupp_wireEval_caseSum hy3 with ⟨u, _, hy4⟩ | ⟨kqRest, hkq_inr, hy4⟩
        · obtain ⟨kr, hkr_e2e, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
          have hkr_len := hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
          rcases mem_gsupp_wireEval_caseSum hy5 with ⟨_, _, hy6⟩ | ⟨r1, hr1, hy6⟩
          · rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hUnchanged
          · rcases mem_gsupp_wireEval_caseSum hy6 with ⟨iks, hiks, hy7⟩ | ⟨_, _, hy7⟩
            · dsimp only [Expr.eval, Expr.v0] at hr1 hiks; simp only [Env.get] at hr1 hiks
              have hkr_eq : kr = .inr (.inl iks) := by rw [hr1, hiks]
              have hik_le : iks.1.length ≤ 15000 :=
                (keyIndRdec_bytes_le_15000_keygen kr hkr_len).1 iks.1 iks.2 hkr_eq
              obtain ⟨x, hy8⟩ := mem_gsupp_wireEval_bind_sample hy7
              rw [eq_of_mem_gsupp_wireEval_ret hy8]
              refine ⟨⟨List.length_take_le _ _, hMirBnd.2.1, hMirBnd.2.2.1, hMirBnd.2.2.2⟩,
                ⟨?_, hDrvBytes.2.1, hDrvBytes.2.2.1, hDrvBytes.2.2.2⟩,
                hInstBytes, hOrigBytes⟩
              intro e he
              dsimp only [Expr.eval, Expr.v0, Expr.v1] at he
              rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | he0
              · exact hik_le
              · exact hDrvBytes.1 e he0
            · rw [eq_of_mem_gsupp_wireEval_ret hy7]; exact hUnchanged
        · dsimp only [Expr.eval, Expr.v0] at hkq_inr; simp only [Env.get] at hkq_inr
          obtain ⟨kr, hkr_e2e, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
          have hkr_len := hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
          rw [eq_of_mem_gsupp_wireEval_ret hy5]
          have hShiftBnd := translateKeyIndQDownExpr_preserves_sendBundles (K := 2 ^ (w - 20))
            (.inr .v1)
            (.cons kr (.cons kqRest (.cons kq (.cons kc (.cons s (.cons qv .nil))))))
            (fun u i bnd h => hkq1 u i bnd (hkq_eq.symm.trans (hkq_inr.trans h)))
            (fun u i bnd h => hkq2 u i bnd (hkq_eq.symm.trans (hkq_inr.trans h)))
          refine ⟨stepBaseMirrorKeygenNonInitExpr_preserves_bounded b
              (.snd (.snd .v4)) (translateKeyIndQDownExpr (.inr .v1)) .v0 _ hMirBnd,
            stepBaseMirrorKeygenNonInitExpr_preserves_bytes S ℓ b w
              (.snd (.snd .v4)) (translateKeyIndQDownExpr (.inr .v1)) .v0 _ hDrvBytes
              hShiftBnd.1 hShiftBnd.2 hkr_len,
            hInstBytes, ?_⟩
          have hOrigEq := stepBaseMirrorKeygenNonInitExpr_preserves_origTbl b
            (.snd (.snd .v4)) (translateKeyIndQDownExpr (.inr .v1)) .v0
            (.cons kr (.cons kqRest (.cons kq (.cons kc (.cons s (.cons qv .nil))))))
          change OrigInstTblBytesBounded w (ℓ := ℓ)
            ((stepBaseMirrorKeygenNonInitExpr S b (.snd (.snd .v4))
              (translateKeyIndQDownExpr (.inr .v1)) .v0).eval _).2.2.2.2
          rw [hOrigEq]
          exact hOrigBytes
  · obtain ⟨rCtl, _, hy2⟩ := mem_gsupp_wireEval_bind_query hy1
    rcases mem_gsupp_wireEval_caseOpt hy2 with ⟨_, hy3⟩ | ⟨idx, _, hy3⟩
    · rw [eq_of_mem_gsupp_wireEval_ret hy3]; exact hUnchanged
    · let ρ_gp := Env.cons idx (.cons rCtl (.cons sid (.cons kc (.cons s (.cons qv .nil)))))
      have hGuardHdr := (guardPromoteKeygenExpr_fits_and_hdr S ℓ b w hwWin hS
        (.snd (.snd .v4)) .v2 ρ_gp trivial trivial hDrvBytes hbqFit).2
      rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨res, hgp, hy4⟩
      · rw [eq_of_mem_gsupp_wireEval_ret hy4]; exact hUnchanged
      · rw [eq_of_mem_gsupp_wireEval_ret hy4]
        obtain ⟨hmeta1Hdr, horigHdr⟩ := hGuardHdr res hgp
        refine ⟨hMirBnd, hDrvBytes, ?_, ?_⟩
        · intro j hj inst0 hset
          dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hset; simp only [Env.get] at hset
          by_cases hji : j = idx
          · simp only [hji, ↓reduceIte] at hset
            injection hset with hEq
            rw [← hEq]
            exact hmeta1Hdr
          · simp only [hji, ↓reduceIte] at hset
            exact hInstBytes j hj inst0 hset
        · intro j hj orig0 hset
          dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hset; simp only [Env.get] at hset
          by_cases hji : j = idx
          · simp only [hji, ↓reduceIte] at hset
            injection hset with hEq
            rw [← hEq]
            exact horigHdr
          · simp only [hji, ↓reduceIte] at hset
            exact hOrigBytes j hj orig0 hset

private theorem reach_inv_dlArmKeygen (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    {hwWin : RAMWordWindow w}
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote)
    (rest1 rest2 : _)
    (dlP : (Ty.prod .bool (B (ℓ := ℓ) 32)).denote)
    (hisqFit : Fits w isq.1)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons dlP (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))))) :
    DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b y.2.2.2 ∧
    DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) y.2.2.2 ∧
    InstTblBytesBounded w (ℓ := ℓ) y.2.1 ∧
    OrigInstTblBytesBounded w (ℓ := ℓ) y.2.2.2.2.2.2.2 := by
  have hUnchanged : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2 ∧
      DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2 ∧
      InstTblBytesBounded w (ℓ := ℓ) s.1 ∧
      OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2 :=
    ⟨hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩
  unfold cliAdapterDlArmKeygen at hy
  rcases mem_gsupp_wireEval_ite hy with ⟨_, hy1⟩ | ⟨_, hy1⟩
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨inst, hInst, hy2⟩
    · rw [eq_of_mem_gsupp_wireEval_ret hy2]; exact hUnchanged
    · dsimp only [Expr.eval, Expr.v3, Expr.v4] at hInst; simp only [Env.get] at hInst
      have hhdr1B : HdrBytesBounded 15000 inst.1.2.2.2 := hInstBytes isq.1 hisqFit inst hInst
      rcases mem_gsupp_wireEval_caseOpt hy2 with ⟨_, hy3⟩ | ⟨origMeta, _, hy3⟩
      · rw [eq_of_mem_gsupp_wireEval_ret hy3]; exact hUnchanged
      · rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨out, _, hy4⟩
        · rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨_, _, hy5⟩
          · obtain ⟨_, _, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hUnchanged
          · rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨_, _, hy6⟩
            · rcases mem_gsupp_wireEval_ite hy6 with ⟨_, hy7⟩ | ⟨_, hy7⟩ <;>
                (obtain ⟨_, _, hy8⟩ := mem_gsupp_wireEval_bind_query hy7;
                 rw [eq_of_mem_gsupp_wireEval_ret hy8]; exact hUnchanged)
            · obtain ⟨_, _, hy7⟩ := mem_gsupp_wireEval_bind_query hy6
              rw [eq_of_mem_gsupp_wireEval_ret hy7]; exact hUnchanged
        · rcases mem_gsupp_wireEval_ite hy4 with ⟨_, hy5⟩ | ⟨_, hy5⟩
          · obtain ⟨_, _, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hUnchanged
          · rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨_, _, hy6⟩
            · obtain ⟨_, _, hy7⟩ := mem_gsupp_wireEval_bind_query hy6
              rw [eq_of_mem_gsupp_wireEval_ret hy7]; exact hUnchanged
            · have hy7 := mem_gsupp_wireEval_bind_ret (mem_gsupp_wireEval_bind_ret hy6)
              obtain ⟨rr, _, hy8⟩ := mem_gsupp_wireEval_bind_query hy7
              rw [eq_of_mem_gsupp_wireEval_ret hy8]
              dsimp only [cliBobUpdateStateKeygenExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
                Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]; simp only [Env.get]
              cases rr with
              | none => exact hUnchanged
              | some rrVal =>
                  cases rrVal with
                  | inl _ => exact hUnchanged
                  | inr _ =>
                      refine ⟨hMirBnd, hDrvBytes, ?_, hOrigBytes⟩
                      intro j hj inst0 hset
                      dsimp only at hset
                      by_cases hji : j = isq.1
                      · simp only [hji, ↓reduceIte] at hset
                        injection hset with hEq
                        rw [← hEq]
                        exact hhdr1B
                      · simp only [hji, ↓reduceIte] at hset
                        exact hInstBytes j hj inst0 hset
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · obtain ⟨_, _, hy4⟩ := mem_gsupp_wireEval_bind_query hy3
        rw [eq_of_mem_gsupp_wireEval_ret hy4]; exact hUnchanged
      · rw [eq_of_mem_gsupp_wireEval_ret hy3]; exact hUnchanged
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · rw [eq_of_mem_gsupp_wireEval_ret hy3]; exact hUnchanged
      · have hy4 := mem_gsupp_wireEval_bind_ret hy3
        obtain ⟨rr, _, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
        rw [eq_of_mem_gsupp_wireEval_ret hy5]
        dsimp only [cliAliceUpdateStateKeygenExpr, Expr.eval, Expr.v0]; simp only [Env.get]
        cases rr with
        | none => exact hUnchanged
        | some rrVal => cases rrVal <;> exact hUnchanged

private theorem reach_inv_ijArmKeygen_bob (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    {hwWin : RAMWordWindow w}
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote)
    (rest1 rest2 rest3 : _)
    (ijP : (Ty.prod .bool (B (ℓ := ℓ) 32)).denote)
    (hb : ijP.1 = true)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
          (.cons isq (.cons s (.cons qv .nil))))))))) :
    DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b y.2.2.2 ∧
    DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) y.2.2.2 ∧
    InstTblBytesBounded w (ℓ := ℓ) y.2.1 ∧
    OrigInstTblBytesBounded w (ℓ := ℓ) y.2.2.2.2.2.2.2 := by
  have hUnchanged : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2 ∧
      DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2 ∧
      InstTblBytesBounded w (ℓ := ℓ) s.1 ∧
      OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2 :=
    ⟨hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩
  unfold cliAdapterIjArmKeygen at hy
  rcases mem_gsupp_wireEval_ite hy with ⟨_, hy1⟩ | ⟨hF, _⟩
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rcases mem_gsupp_wireEval_caseOpt hy2 with ⟨_, hy3⟩ | ⟨_, _, hy3⟩
      · obtain ⟨_, _, hy4⟩ := mem_gsupp_wireEval_bind_query hy3
        rw [eq_of_mem_gsupp_wireEval_ret hy4]; exact hUnchanged
      · rcases mem_gsupp_wireEval_ite hy3 with ⟨_, hy4⟩ | ⟨_, hy4⟩
        · rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨_, _, hy5⟩
          · rw [eq_of_mem_gsupp_wireEval_ret hy5]; exact hUnchanged
          · rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨_, _, hy6⟩
            · rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hUnchanged
            · rcases mem_gsupp_wireEval_ite hy6 with ⟨_, hy7⟩ | ⟨_, hy7⟩
              · obtain ⟨_, _, hy8⟩ := mem_gsupp_wireEval_bind_query hy7
                rw [eq_of_mem_gsupp_wireEval_ret hy8]; exact hUnchanged
              · rcases mem_gsupp_wireEval_caseOpt hy7 with ⟨_, hy8⟩ | ⟨_, _, hy8⟩
                · obtain ⟨_, _, hy9⟩ := mem_gsupp_wireEval_bind_query hy8
                  rw [eq_of_mem_gsupp_wireEval_ret hy9]; exact hUnchanged
                · rcases mem_gsupp_wireEval_ite hy8 with ⟨_, hy9⟩ | ⟨_, hy9⟩
                  · obtain ⟨_, _, hy10⟩ := mem_gsupp_wireEval_bind_query hy9
                    rw [eq_of_mem_gsupp_wireEval_ret hy10]; exact hUnchanged
                  · rcases mem_gsupp_wireEval_caseOpt hy9 with ⟨_, hy10⟩ | ⟨_, _, hy10⟩ <;>
                      (obtain ⟨_, _, hy11⟩ := mem_gsupp_wireEval_bind_query hy10;
                       rw [eq_of_mem_gsupp_wireEval_ret hy11]; exact hUnchanged)
        · obtain ⟨_, _, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
          rw [eq_of_mem_gsupp_wireEval_ret hy5]; exact hUnchanged
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨_, _, hy4⟩
        · rcases mem_gsupp_wireEval_ite hy4 with ⟨_, hy5⟩ | ⟨_, hy5⟩ <;>
            (obtain ⟨_, _, hy6⟩ := mem_gsupp_wireEval_bind_query hy5;
             rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hUnchanged)
        · obtain ⟨_, _, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
          rw [eq_of_mem_gsupp_wireEval_ret hy5]; exact hUnchanged
      · obtain ⟨_, _, hy4⟩ := mem_gsupp_wireEval_bind_query hy3
        rw [eq_of_mem_gsupp_wireEval_ret hy4]; exact hUnchanged
  · exfalso; dsimp only [Expr.eval, Expr.v0] at hF; simp only [Env.get, hb] at hF; cases hF

private theorem reach_inv_ijArmKeygen_alice (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    {hwWin : RAMWordWindow w}
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote)
    (rest1 rest2 rest3 : _)
    (ijP : (Ty.prod .bool (B (ℓ := ℓ) 32)).denote)
    (hb : ijP.1 = false)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
          (.cons isq (.cons s (.cons qv .nil))))))))) :
    DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b y.2.2.2 ∧
    DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) y.2.2.2 ∧
    InstTblBytesBounded w (ℓ := ℓ) y.2.1 ∧
    OrigInstTblBytesBounded w (ℓ := ℓ) y.2.2.2.2.2.2.2 := by
  have hUnchanged : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2 ∧
      DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2 ∧
      InstTblBytesBounded w (ℓ := ℓ) s.1 ∧
      OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2 :=
    ⟨hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩
  unfold cliAdapterIjArmKeygen at hy
  rcases mem_gsupp_wireEval_ite hy with ⟨hT, _⟩ | ⟨_, hy1⟩
  · exfalso; dsimp only [Expr.eval, Expr.v0] at hT; simp only [Env.get, hb] at hT; cases hT
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rw [eq_of_mem_gsupp_wireEval_ret hy2]; exact hUnchanged
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨_, _, hy4⟩
        · rcases mem_gsupp_wireEval_ite hy4 with ⟨_, hy5⟩ | ⟨_, hy5⟩
          · obtain ⟨_, _, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hUnchanged
          · have hy6 := mem_gsupp_wireEval_bind_ret hy5
            obtain ⟨rr, _, hy7⟩ := mem_gsupp_wireEval_bind_query hy6
            rw [eq_of_mem_gsupp_wireEval_ret hy7]
            dsimp only [cliAliceUpdateStateKeygenExpr, Expr.eval, Expr.v0]; simp only [Env.get]
            cases rr with
            | none => exact hUnchanged
            | some rrVal => cases rrVal <;> exact hUnchanged
        · have hy5 := mem_gsupp_wireEval_bind_ret hy4
          obtain ⟨rr, _, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
          rw [eq_of_mem_gsupp_wireEval_ret hy6]
          dsimp only [cliAliceUpdateStateKeygenExpr, Expr.eval, Expr.v0]; simp only [Env.get]
          cases rr with
          | none => exact hUnchanged
          | some rrVal => cases rrVal <;> exact hUnchanged
      · rw [eq_of_mem_gsupp_wireEval_ret hy3]; exact hUnchanged

private theorem reach_inv_ijArmKeygen (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    {hwWin : RAMWordWindow w}
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote)
    (rest1 rest2 rest3 : _)
    (ijP : (Ty.prod .bool (B (ℓ := ℓ) 32)).denote)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1
          (.cons isq (.cons s (.cons qv .nil))))))))) :
    DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b y.2.2.2 ∧
    DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) y.2.2.2 ∧
    InstTblBytesBounded w (ℓ := ℓ) y.2.1 ∧
    OrigInstTblBytesBounded w (ℓ := ℓ) y.2.2.2.2.2.2.2 := by
  cases hb : ijP.1
  · exact reach_inv_ijArmKeygen_alice (hwWin := hwWin) S ℓ b w s qv isq rest1 rest2 rest3 ijP hb
      hMirBnd hDrvBytes hInstBytes hOrigBytes hy
  · exact reach_inv_ijArmKeygen_bob (hwWin := hwWin) S ℓ b w s qv isq rest1 rest2 rest3 ijP hb
      hMirBnd hDrvBytes hInstBytes hOrigBytes hy

private theorem reach_inv_e2e_handleKeygen (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hKiA : ∀ x y, A (.inl (.inr (.inr .ki))) x y →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote)
    (gq : (BhCliGA S ℓ).Domain)
    (hKiBnd : ∀ q_ki, gq = .inl (.inl q_ki) →
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) → BundleBytesBounded (2 ^ (w - 20)) bnd) ∧
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) → BundleBytesBounded (2 ^ (w - 20)) bnd))
    (hqStartFit : Fits w qStart)
    (hbqFit : b.q_total + 1 < 2 ^ w)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s₀.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)))) :
    DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b y.2.2.2 ∧
    DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) y.2.2.2 ∧
    InstTblBytesBounded w (ℓ := ℓ) y.2.1 ∧
    OrigInstTblBytesBounded w (ℓ := ℓ) y.2.2.2.2.2.2.2 := by
  have hUnchanged : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2 ∧
      DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2 ∧
      InstTblBytesBounded w (ℓ := ℓ) s₀.1 ∧
      OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2 :=
    ⟨hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩
  let qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote :=
    (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)
  unfold cliAdapterHop1KeygenHandle at hy
  rcases mem_gsupp_wireEval_caseSum hy with ⟨kc, hqv, hy1⟩ | ⟨isq, _, hy1⟩
  · dsimp only [Expr.eval, Expr.v1] at hqv; simp only [Env.get] at hqv
    exact reach_inv_kiOrCtlArmKeygen S ℓ b w hwWin hS hKiA s₀ qv kc gq rfl hqv hKiBnd
      hMirBnd hDrvBytes hInstBytes hOrigBytes hbqFit hy1
  · rcases mem_gsupp_wireEval_ite hy1 with ⟨hlt_b, hy2⟩ | ⟨_, hy2⟩
    · dsimp only [Expr.eval, Expr.v0] at hlt_b; simp only [Env.get] at hlt_b
      have hlt : isq.1 < qStart := of_decide_eq_true hlt_b
      have hisqFit : Fits w isq.1 := lt_trans hlt hqStartFit
      unfold cliAdapterSmDispatchKeygen at hy2
      rcases mem_gsupp_wireEval_caseSum hy2 with ⟨trP, _, hy3⟩ | ⟨rest1, _, hy3⟩
      · unfold cliAdapterTrArmKeygen at hy3
        rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨_, _, hy4⟩
        · rw [eq_of_mem_gsupp_wireEval_ret hy4]; exact hUnchanged
        · obtain ⟨_, _, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
          rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨_, _, hy6⟩ <;>
            (rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hUnchanged)
      · rcases mem_gsupp_wireEval_caseSum hy3 with ⟨chP, _, hy4⟩ | ⟨rest2, _, hy4⟩
        · unfold cliAdapterChArmKeygen at hy4
          rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨_, _, hy5⟩
          · rw [eq_of_mem_gsupp_wireEval_ret hy5]; exact hUnchanged
          · obtain ⟨_, _, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rcases mem_gsupp_wireEval_caseOpt hy6 with ⟨_, hy7⟩ | ⟨_, _, hy7⟩ <;>
              (rw [eq_of_mem_gsupp_wireEval_ret hy7]; exact hUnchanged)
        · rcases mem_gsupp_wireEval_caseSum hy4 with ⟨dlP, _, hy5⟩ | ⟨rest3, _, hy5⟩
          · exact reach_inv_dlArmKeygen (hwWin := hwWin) S ℓ b w s₀ qv isq rest1 rest2 dlP
              hisqFit hMirBnd hDrvBytes hInstBytes hOrigBytes hy5
          · rcases mem_gsupp_wireEval_caseSum hy5 with ⟨ijP, _, hy6⟩ | ⟨crP, _, hy6⟩
            · exact reach_inv_ijArmKeygen (hwWin := hwWin) S ℓ b w s₀ qv isq rest1 rest2 rest3 ijP
                hMirBnd hDrvBytes hInstBytes hOrigBytes hy6
            · unfold adapterCrArm at hy6
              rcases mem_gsupp_wireEval_caseOpt hy6 with ⟨_, hy7⟩ | ⟨_, _, hy7⟩
              · rw [eq_of_mem_gsupp_wireEval_ret hy7]; exact hUnchanged
              · obtain ⟨_, _, hy8⟩ := mem_gsupp_wireEval_bind_query hy7
                rcases mem_gsupp_wireEval_caseOpt hy8 with ⟨_, hy9⟩ | ⟨_, _, hy9⟩ <;>
                  (rw [eq_of_mem_gsupp_wireEval_ret hy9]; exact hUnchanged)
    · rw [eq_of_mem_gsupp_wireEval_ret hy2]; exact hUnchanged

private theorem hop1KeygenReach_step_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop}
    (hσ : σ = hop1KeygenSatStateTy S ℓ)
    (hR : ∀ m s, ReachP m s ↔ Hop1KeygenReachState S ℓ b w (castDen hσ s))
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm) :
    ∀ m s, m < b.q_total + qStart + qDR →
      ReachP (m + 1) s →
      ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
            (wireEval handleC
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          ReachP m v.2 := by
  let hw0 := hwPos hwWin
  cases hσ
  rw [hHandle]
  obtain ⟨_, hnIOFit, hqTotFit, hn_le_nIO, _, hnIO_sub20, _, _⟩ :=
    hop1WidthCore_bounds hwWin hWC
  have hnFit : Fits w n := lt_of_le_of_lt hn_le_nIO hnIOFit
  have hnSub20 : n ≤ 2 ^ (w - 20) := le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)
  have hbqFit : b.q_total + 1 < 2 ^ w := by omega
  have hqStartFit : Fits w qStart := by show qStart < 2 ^ w; omega
  intro m s _ hReach gq hlen v hv
  obtain ⟨hsFitE2E, hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩ :=
    (hop1KeygenReachState_iff_e2e S ℓ b w s).1 ((hR (m + 1) s).1 hReach)
  have hcf_e2e := compFitsW_e2e_handleKeygen S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA
    (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
    hMirBnd hDrvBytes hInstBytes hOrigBytes hlen
  obtain ⟨hqFitE2E, hKiBnd, _⟩ := qenc_clampSatGq_props hwWin hℓ hnFit hnSub20 gq hlen
  rw [rho_handle_keygen_state_eq_mapEnv S ℓ w s gq] at hv
  obtain ⟨y, hy, hv_eq⟩ := (gsupp_fullLiftC_samp_iff S ℓ w hw0 A
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _ v).1 hv
  have hyFitE2E := compFitsW_gsupp_valFitsW_samp (w := w) (enc := e2eEnc ℓ)
    (A := e2eAnsPred S ℓ w hw0 A)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
      (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))
    ⟨hsFitE2E, hqFitE2E, trivial⟩ hcf_e2e y hy
  have hv2_raw : v.2 = toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) y.2 :=
    congrArg Prod.snd hv_eq
  have hv2 : ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) v.2 = y.2 :=
    (congrArg (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ)) hv2_raw).trans
      (ofAtomicVal_toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) y.2)
  refine (hR m v.2).2 ((hop1KeygenReachState_iff_e2e S ℓ b w v.2).2 ?_)
  dsimp only
  rw [hv2]
  exact ⟨hyFitE2E.2, reach_inv_e2e_handleKeygen S ℓ b qStart w hwWin hS hA.1
    (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) gq hKiBnd hqStartFit hbqFit
    hMirBnd hDrvBytes hInstBytes hOrigBytes hy⟩

theorem hop1KeygenReach_step (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) :
    ∀ m s, m < b.q_total + qStart + qDR →
      Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) (m + 1) s →
      ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
            (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) m v.2 :=
  hop1KeygenReach_step_of S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA rfl
    (fun _ _ => Iff.rfl)
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

end ReachAndFits

end Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach
