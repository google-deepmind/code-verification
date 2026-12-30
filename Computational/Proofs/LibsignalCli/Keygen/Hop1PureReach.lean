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
2. `exprFitsW` for all 13 new `E2EPureOp`s and all keygen pure expressions.
3. `compFitsW` on `init`, `finish`, and `handle` (`hop1Keygen_compFitsW_{init,finish,handle}`).
4. `Hop1KeygenReach` preservation on `init` and `handle` (`hop1KeygenReach_{init,step}`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach

open scoped BigOperators
open _root_.ByteSpecs (toBEBytes)
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.LibsignalSpqrV1 (msgPreamble)
open CryptoVerification.SignalSession (stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery Bytes bhCtlUnStart ofU8 toU8)
open CryptoVerification.E2E.Abstract (BhCliGA sessionIOBound)
open CryptoVerification.E2E.Costed (B BV256 E2EAdapterTag E2EPureOp E2ESort FinT PB
  PU32 U32 bundleT e2eAdapterCodec e2eAdapterIface e2eAdapterOps e2ePureOps
  e2eSig hdrT keyIndQT keyIndQenc keyIndRT recvResultT sidT sidV)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicSig binStIo
  bits e2eEncodeSessionRecord ghostStIo keyIndRdec)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (castDen mapEnv mapTy toAtomicVal toDen ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (byte1ToNatE capOkBytesExpr e2eBhAdapterCodec
  initRegIdExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterInstMetaT
  adapterNoneSmRespExpr adapterPureOp)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (mem_gsupp_bind_iff
  mem_gsupp_pure_iff valFitsW_castDen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (BundleBytesBounded HdrBytesBounded
  Hop1AnsPredSpec Hop1WidthCore InstTblBytesBounded e2eEnc hop1ActiveAns_valFitsW ofAtomicVal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterCompileIfaceR e2eBhAdapterCodecSat)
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
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (
  binStIo_e2eEncodeSessionRecord_three_mul_le bits_lt_256_of_lt_two_pow_192 clampSatGq
  cliAdapterHop1KeygenPureSat compFitsW_fullLiftC_samp_iff compFitsW_gsupp_valFitsW_samp
  compOps_cliAdapterHop1KeygenProg e2eAnsPred e2eAnsPred_ch_iff e2eAnsPred_cr_iff
  e2eAnsPred_ki_iff e2eAnsPred_tr_iff encode_bytes_length encode_e2eEncodeSessionRecord_length_le
  ghostStIo_three_mul_le gsupp_fullLiftC_samp_iff hdr_io_le_of_bounded
  hop1WidthCore_bounds ofAtomicVal_toAtomicVal pSatKeygen_finish_eq_fullLiftC
  pSatKeygen_handle_eq_fullLiftC pSatKeygen_init_eq_fullLiftC parsePreKeyWire_out_props
  partneredInnerBytes_length_le qenc_clampSatGq_props qenc_sat_eq_toAtomicVal
  simpleCompWithSamp_cliAdapterHop1KeygenProg splitWhisperWire_length_le toAtomicVal_ofAtomicVal
  toCompTag toCompTag_cod_eq valFitsW_toAtomicVal_iff wrapPreKeyWire_length_le
  wrapWhisperWire_length_le)

/-! ## §1. Keygen State Reachability Invariant (`Hop1KeygenReach`) -/

section ReachDefs

private theorem fits_of_lt_64 {w k : ℕ} (hwWin : RAMWordWindow w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hwWin.1)

/-- List-length caps on the 4 online mirror lists inside `drvMirrorKeygenTy S ℓ`. -/
@[expose] def DrvKeygenMirrorBounded {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (d : (drvMirrorKeygenTy S ℓ).denote) : Prop :=
  d.1.length ≤ M_id_on S b ∧ d.2.1.length ≤ M_spk_on S b ∧
  d.2.2.1.length ≤ M_opk_on S b ∧ d.2.2.2.1.length ≤ M_send_on S b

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
  have h1 : ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) (hop1KeygenSatStateTy S ℓ) s =
      ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) (hop1KeygenSatStateTy S ℓ)
        (toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ)
          (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)) := by
    rw [toAtomicVal_ofAtomicVal]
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
        Env [cliAdapterKeygenStateTy S ℓ, .bool]) :=
  congrArg₂ Env.cons (toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s).symm rfl

theorem rho_handle_keygen_state_eq_mapEnv (S : Setup) (ℓ w : ℕ)
    (s : (hop1KeygenSatStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain) :
    (Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil) :
      Env [hop1KeygenSatStateTy S ℓ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
        (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil) :
        Env [cliAdapterKeygenStateTy S ℓ,
          (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) :=
  congrArg₂ Env.cons (toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s).symm
    (congrArg₂ Env.cons (qenc_sat_eq_toAtomicVal S ℓ w gq) rfl)

end ReachDefs

/-! ## §1b. Backward-Chaining Support Combinators on `gsupp (wireEval _ _)` -/

section WireEvalGsupp
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
  {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀} {ρ : Env Γ} {P : t.denote → Prop}

/-- Support elimination for `wireEval (.ret e) ρ`. -/
theorem gsupp_wireEval_ret {e : Expr O Γ t} (h : P (e.eval ρ)) :
    ∀ y ∈ gsupp I A (wireEval (.ret e) ρ), P y := fun _ hy =>
  (mem_gsupp_pure_iff _ _).1 hy ▸ h

/-- Support elimination for `wireEval (.ite b c d) ρ`. -/
theorem gsupp_wireEval_ite {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    (hc : b.eval ρ = true → ∀ y ∈ gsupp I A (wireEval c ρ), P y)
    (hd : b.eval ρ = false → ∀ y ∈ gsupp I A (wireEval d ρ), P y) :
    ∀ y ∈ gsupp I A (wireEval (.ite b c d) ρ), P y := by
  dsimp only [wireEval]
  cases h : b.eval ρ
  · exact hd h
  · exact hc h

/-- Support elimination for `wireEval (.caseOpt e n s) ρ`. -/
theorem gsupp_wireEval_caseOpt {u : Ty S₀} {e : Expr O Γ (.opt u)} {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t}
    (hn : e.eval ρ = none → ∀ y ∈ gsupp I A (wireEval n ρ), P y)
    (hs : ∀ x, e.eval ρ = some x → ∀ y ∈ gsupp I A (wireEval s (.cons x ρ)), P y) :
    ∀ y ∈ gsupp I A (wireEval (.caseOpt e n s) ρ), P y := by
  dsimp only [wireEval]
  cases h : e.eval ρ with
  | none => exact hn h
  | some x => exact hs x h

/-- Support elimination for `wireEval (.caseSum e l r) ρ`. -/
theorem gsupp_wireEval_caseSum {u₁ u₂ : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t}
    (hl : ∀ x, e.eval ρ = .inl x → ∀ y ∈ gsupp I A (wireEval l (.cons x ρ)), P y)
    (hr : ∀ x, e.eval ρ = .inr x → ∀ y ∈ gsupp I A (wireEval r (.cons x ρ)), P y) :
    ∀ y ∈ gsupp I A (wireEval (.caseSum e l r) ρ), P y := by
  dsimp only [wireEval]
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr x => exact hr x h

/-- Left-branch support elimination for `wireEval (.caseSum e l r) ρ`. -/
theorem gsupp_wireEval_caseSum_inl {u₁ u₂ : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {x : u₁.denote}
    (he : e.eval ρ = .inl x) (hl : ∀ y ∈ gsupp I A (wireEval l (.cons x ρ)), P y) :
    ∀ y ∈ gsupp I A (wireEval (.caseSum e l r) ρ), P y :=
  gsupp_wireEval_caseSum (fun _ hx => Sum.inl.inj (he.symm.trans hx) ▸ hl) (fun _ hy => nomatch he.symm.trans hy)

/-- Right-branch support elimination for `wireEval (.caseSum e l r) ρ`. -/
theorem gsupp_wireEval_caseSum_inr {u₁ u₂ : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {x : u₂.denote}
    (he : e.eval ρ = .inr x) (hr : ∀ y ∈ gsupp I A (wireEval r (.cons x ρ)), P y) :
    ∀ y ∈ gsupp I A (wireEval (.caseSum e l r) ρ), P y :=
  gsupp_wireEval_caseSum (fun _ hx => nomatch he.symm.trans hx) (fun _ hy => Sum.inr.inj (he.symm.trans hy) ▸ hr)

/-- Support elimination for `wireEval (.bind (.ret e) k) ρ`. -/
theorem gsupp_wireEval_bind_ret {u : Ty S₀} {e : Expr O Γ u} {k : Comp O I (u :: Γ) t}
    (hk : ∀ y ∈ gsupp I A (wireEval k (.cons (e.eval ρ) ρ)), P y) :
    ∀ y ∈ gsupp I A (wireEval (.bind (.ret e) k) ρ), P y := fun y hy =>
  let ⟨_, hx, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  hk y ((mem_gsupp_pure_iff _ _).1 hx ▸ hyk)

/-- Support elimination for `wireEval (.bind (.query g e) k) ρ`. -/
theorem gsupp_wireEval_bind_query {g : I.Tag} {e : Expr O Γ (I.dom g)} {k : Comp O I (I.cod g :: Γ) t}
    (hk : ∀ r, A g (e.eval ρ) r → ∀ y ∈ gsupp I A (wireEval k (.cons r ρ)), P y) :
    ∀ y ∈ gsupp I A (wireEval (.bind (.query g e) k) ρ), P y := fun y hy =>
  let ⟨r, hr, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  hk r (gsupp_query_inr_subset _ g (e.eval ρ) hr) y hyk

/-- Support elimination for `wireEval (.bind (.sample s e) k) ρ`. -/
theorem gsupp_wireEval_bind_sample {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)} {k : Comp O I (I.smp.sTy s :: Γ) t}
    (hk : ∀ x, ∀ y ∈ gsupp I A (wireEval k (.cons x ρ)), P y) :
    ∀ y ∈ gsupp I A (wireEval (.bind (.sample s e) k) ρ), P y := fun y hy =>
  let ⟨x, _, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  hk x y hyk

end WireEvalGsupp

/-! ## §2. Pure-Op & Expression `exprFitsW` Helpers (Old + 13 Keygen Ops) -/

section OpAndExprFits

private theorem env_get_zero {S₀ : Sig} {t : Ty S₀} {Γ : List (Ty S₀)} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {u t : Ty S₀} {Γ : List (Ty S₀)} (x : u.denote) (ρ : Env Γ) (v : Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

variable {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))}

private theorem fits_M_on {b : QueryBudget} {k : ℕ} (h : b.q_total + 1 < 2 ^ w) :
    Fits w (min (M_on b) k) := by
  show min (M_on b) k < 2 ^ w
  unfold M_on
  omega

private theorem fits_small_op_io {io : ℕ} (hwWin : RAMWordWindow w) (hio : io ≤ 1024) :
    Fits w (opFitsK * w * (io + 1)) := by
  have hw192 : w ≤ 192 := hwWin.2
  have h1 : opFitsK * w * (io + 1) ≤ 16 * 192 * 1025 := by
    unfold opFitsK
    exact Nat.mul_le_mul (by omega) (by omega)
  exact fits_of_lt_64 hwWin (lt_of_le_of_lt h1 (by norm_num))

local macro "small_io_tac" hwWin:term : tactic => `(tactic| (
  refine fits_small_op_io ($hwWin:term) ?_
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig, E2ESort.io]
  omega))

private theorem valFitsW_bytes_15000 (hwWin : RAMWordWindow w) {k : ℕ+} {bs : Bytes}
    (h : bs.length ≤ 15000) : ValFitsW w (e2eEnc ℓ) (B k) bs :=
  fits_of_lt_64 hwWin ((encode_bytes_length bs).trans_lt (by omega))

private theorem valFitsW_pbytes_15000 (hwWin : RAMWordWindow w) {k : ℕ+} {pb : SignalPqxdh.Bytes}
    (h : pb.length ≤ 15000) : ValFitsW w (e2eEnc ℓ) (PB k) pb :=
  fits_of_lt_64 hwWin ((bytes_encode_length pb).trans_lt (by omega))

private theorem valFitsW_bytes_of_hBlob {nIO : ℕ}
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {k : ℕ+} {bs : Bytes} (h : bs.length ≤ 2 * nIO + 2 ^ 28) :
    ValFitsW w (e2eEnc ℓ) (B k) bs := by
  change Fits w (BitCodec.encode bs).length
  rw [encode_bytes_length]
  exact hBlob _ h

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
  have h1b : ∀ (tag : ℕ) (a : SignalPqxdh.Bytes),
      (BitCodec.encode tag ++ BitCodec.encode a).length ≤ 2 ^ 17 → a.length ≤ 15000 := fun _ _ h => by
    rw [List.length_append, bytes_encode_length] at h
    omega
  have h2b : ∀ (tag : ℕ) (a b : SignalPqxdh.Bytes),
      (BitCodec.encode tag ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 2 ^ 17 →
      a.length ≤ 15000 ∧ b.length ≤ 15000 := fun _ _ _ h => by
    rw [List.length_append, List.length_append, bytes_encode_length, bytes_encode_length] at h
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ik s rfl
    exact (h2b 1 ik s hkr).1
  · rintro pk rfl
    exact h1b 2 pk hkr
  · rintro ik s rfl
    exact h2b 3 ik s hkr
  · rintro bnd rfl
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode bnd.1 ++ BitCodec.encode bnd.2.1 ++
      BitCodec.encode bnd.2.2.1 ++ BitCodec.encode bnd.2.2.2.1 ++ BitCodec.encode bnd.2.2.2.2.1 ++
      BitCodec.encode bnd.2.2.2.2.2.1 ++ BitCodec.encode bnd.2.2.2.2.2.2.1 ++
      BitCodec.encode bnd.2.2.2.2.2.2.2)).length ≤ _ at hkr
    have h1 := bytes_encode_length bnd.2.2.1
    have h2 := bytes_encode_length bnd.2.2.2.2.2.2.1
    simp only [List.length_append] at hkr
    exact ⟨by omega, by omega⟩
  · rintro h rfl
    change (BitCodec.encode (5 : ℕ) ++ (BitCodec.encode h.1 ++ BitCodec.encode h.2.1 ++
      BitCodec.encode h.2.2.1 ++ BitCodec.encode h.2.2.2.1 ++ BitCodec.encode h.2.2.2.2.1 ++
      BitCodec.encode h.2.2.2.2.2)).length ≤ _ at hkr
    have h1 := bytes_encode_length h.1
    have h2 := bytes_encode_length h.2.1
    have h3 := bytes_encode_length h.2.2.2.2.2
    simp only [List.length_append] at hkr
    exact ⟨by omega, by omega, by omega⟩
  · rintro sk rfl
    exact h1b 10 sk hkr

section ExprFitsComb
variable {S₀ : Sig} {O : Ops S₀} {w : ℕ} {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool}
variable {Δ : List (Ty S₀)} {u : Ty S₀} {ρ : Env Δ}

private theorem exprFitsW_caseSum_eq {t₁ t₂ : Ty S₀} {e : Expr O Δ (.sum t₁ t₂)}
    {l : Expr O (t₁ :: Δ) u} {r : Expr O (t₂ :: Δ) u}
    (he : exprFitsW w enc e ρ) (hl : ∀ x, e.eval ρ = .inl x → exprFitsW w enc l (.cons x ρ))
    (hr : ∀ y, e.eval ρ = .inr y → exprFitsW w enc r (.cons y ρ)) : exprFitsW w enc (.caseSum e l r) ρ := by
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr y => exact hr y h

private theorem exprFitsW_caseOpt_eq {t : Ty S₀} {e : Expr O Δ (.opt t)} {n : Expr O Δ u}
    {s : Expr O (t :: Δ) u} (he : exprFitsW w enc e ρ) (hn : exprFitsW w enc n ρ)
    (hs : ∀ x, e.eval ρ = some x → exprFitsW w enc s (.cons x ρ)) : exprFitsW w enc (.caseOpt e n s) ρ := by
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | none => exact hn
  | some x => exact hs x h

private theorem exprFitsW_ite_eq {c : Expr O Δ .bool} {a b : Expr O Δ u} (hc : exprFitsW w enc c ρ)
    (ha : c.eval ρ = true → exprFitsW w enc a ρ) (hb : c.eval ρ = false → exprFitsW w enc b ρ) :
    exprFitsW w enc (.ite c a b) ρ := by
  refine ⟨hc, ?_⟩
  cases h : c.eval ρ with
  | false => exact hb h
  | true => exact ha h

end ExprFitsComb

private theorem exprFitsW_adapterPureOp (p : E2EPureOp)
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p)) (ρ : Env Γ)
    (ha : exprFitsW w (e2eEnc ℓ) a ρ)
    (hVal : ValFitsW w (e2eEnc ℓ) ((e2ePureOps ℓ).cod p) ((e2ePureOps ℓ).eval p (a.eval ρ)))
    (hIo : Fits w (opFitsK * w * ((e2ePureOps ℓ).ioW p (a.eval ρ) + 1))) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp p a) ρ := ⟨ha, hVal, hIo⟩

private theorem exprFitsW_adapterPureOp_conj (p : E2EPureOp)
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p)) (ρ : Env Γ)
    (ha : exprFitsW w (e2eEnc ℓ) a ρ)
    (h : ValFitsW w (e2eEnc ℓ) ((e2ePureOps ℓ).cod p) ((e2ePureOps ℓ).eval p (a.eval ρ)) ∧
      Fits w (opFitsK * w * ((e2ePureOps ℓ).ioW p (a.eval ρ) + 1))) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp p a) ρ := ⟨ha, h.1, h.2⟩

-- Fixed-word pure-op `exprFitsW` dispatch covering all 10 unconditional small ops.
private def IsFixedFitsOp : E2EPureOp → Prop
  | .u32Lit _ | .pu32Eq | .pu32ToU32 | .u32ToPu32 | .u32Add | .u32Sub
  | .u8ToNat | .pu32ToNat | .u32BeBytes | .bv256ToBytes32 => True
  | _ => False

private theorem op_fits_fixed (hwWin : RAMWordWindow w) (p : E2EPureOp) (hp : IsFixedFitsOp p)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp p a) ρ := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  cases p with
  | u32Lit _ | pu32Eq | pu32ToU32 | u32ToPu32 | u32Add | u32Sub =>
    refine exprFitsW_adapterPureOp _ a ρ ha ?_ ?_
    · first | exact trivial | exact f32
    · small_io_tac hwWin
  | pu32ToNat | u8ToNat =>
    have hu : (a.eval ρ).toNat < 2 ^ 32 := by
      first | exact (a.eval ρ).toBitVec.isLt | exact lt_trans (a.eval ρ).isLt (by norm_num)
    have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hu (by norm_num))
    refine exprFitsW_adapterPureOp _ a ρ ha (fits_of_lt_64 hwWin (lt_of_lt_of_le hu (by norm_num))) ?_
    small_io_tac hwWin
  | u32BeBytes | bv256ToBytes32 =>
    have hlen : ((e2ePureOps ℓ).eval _ (a.eval ρ)).length ≤ 32 := by
      first
      | exact (show (toBEBytes 4 (a.eval ρ)).length ≤ 32 by simp [toBEBytes])
      | exact (show (keyToBytes32 (a.eval ρ)).length ≤ 32 by simp [keyToBytes32])
    refine exprFitsW_adapterPureOp _ a ρ ha (valFitsW_bytes_15000 hwWin (hlen.trans (by decide))) ?_
    dsimp only [e2ePureOps, E2EPureOp.eval] at hlen
    small_io_tac hwWin
  | _ => exact False.elim hp

private theorem op_fits_finEq {m : ℕ} (hwWin : RAMWordWindow w) (hm : m ≤ 2 ^ 32)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (FinT m) (FinT m))} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp (.finEq m) a) ρ := by
  refine exprFitsW_adapterPureOp (.finEq m) a ρ ha trivial ?_
  rcases a.eval ρ with ⟨x, y⟩
  have hx := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le x.isLt (hm.trans (by norm_num)))
  have hy := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le y.isLt (hm.trans (by norm_num)))
  small_io_tac hwWin

private theorem op_fits_finVal {m : ℕ} (hwWin : RAMWordWindow w) (hm : m ≤ 2 ^ 32)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (FinT m)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.finVal m) a) ρ ∧ Fits w (a.eval ρ).val := by
  have hxFit : Fits w (a.eval ρ).val :=
    fits_of_lt_64 hwWin (lt_of_lt_of_le (a.eval ρ).isLt (hm.trans (by norm_num)))
  have hx := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le (a.eval ρ).isLt (hm.trans (by norm_num)))
  refine ⟨exprFitsW_adapterPureOp (.finVal m) a ρ ha hxFit ?_, hxFit⟩
  small_io_tac hwWin

private theorem valFitsW_bv (hwWin : RAMWordWindow w) {k : ℕ} (x : BitVec k) (hk : k ≤ 64) :
    Fits w (BitCodec.encode x).length := by
  rw [encode_bitVec_length]
  exact fits_of_lt_64 hwWin (by omega)

private theorem op_fits_ofNat32 (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hv : Fits w (a.eval ρ)) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32OfNat a) ρ ∧
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .pu32OfNat a) ρ := by
  have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hwWin.2))
  refine ⟨exprFitsW_adapterPureOp .u32OfNat a ρ ha (valFitsW_bv hwWin _ (by decide)) ?_,
    exprFitsW_adapterPureOp .pu32OfNat a ρ ha (valFitsW_bv hwWin _ (by decide)) ?_⟩
  all_goals small_io_tac hwWin

private theorem op_fits_pbytesEq (hwWin : RAMWordWindow w) (m₁ m₂ : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (PB m₁) (PB m₂))} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (h1 : (a.eval ρ).1.length ≤ 15000) (h2 : (a.eval ρ).2.length ≤ 2 ^ (w - 20)) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.pbytesEq m₁ m₂) a) ρ := by
  refine exprFitsW_adapterPureOp (.pbytesEq m₁ m₂) a ρ ha trivial ?_
  rcases h : a.eval ρ with ⟨x, y⟩
  rw [h] at h1 h2
  dsimp only at h1 h2
  have hw64 : 64 ≤ w := hwWin.1
  have hw192 : w ≤ 192 := hwWin.2
  have hpow20 : 2 ^ w = 1048576 * 2 ^ (w - 20) := by
    have hwEq : w = 20 + (w - 20) := by omega
    have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    conv_lhs => rw [hwEq, Nat.pow_add, h20]
  have h44_le : 1500000 ≤ 2 ^ (w - 20) :=
    (by norm_num : 1500000 ≤ 2 ^ 44).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hkw : opFitsK * w ≤ 3072 := by
    unfold opFitsK
    omega
  have hinner : 1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1) + 1 + 1 ≤ 475 + 2 ^ (w - 20) / 32 := by
    generalize 2 ^ (w - 20) = P at h2
    omega
  have hmul := Nat.mul_le_mul hkw hinner
  show opFitsK * w * (1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1) + 1 + 1) < 2 ^ w
  generalize 2 ^ (w - 20) = P at hpow20 h44_le hmul
  omega

private theorem op_fits_bytesDrop_small (hwWin : RAMWordWindow w) (m : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod .nat (B m))} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hk : (a.eval ρ).1 ≤ 32) (hlen : (a.eval ρ).2.length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesDrop m) a) ρ := by
  have hd : ((a.eval ρ).2.drop (a.eval ρ).1).length ≤ 32 := List.length_drop.le.trans (by omega)
  have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_le_of_lt hk (by norm_num))
  refine exprFitsW_adapterPureOp (.bytesDrop m) a ρ ha (valFitsW_bytes_15000 hwWin (hd.trans (by decide))) ?_
  rcases h : a.eval ρ with ⟨k, bs⟩
  rw [h] at hk hlen hd hb
  dsimp only at hk hlen hd hb
  small_io_tac hwWin

private theorem op_fits_bytesTakeK_small (hwWin : RAMWordWindow w) (m k : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B m)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesTakeK m k) a) ρ := by
  have ht : ((a.eval ρ).take k).length ≤ 32 := (List.length_take_le' _ _).trans hlen
  refine exprFitsW_adapterPureOp (.bytesTakeK m k) a ρ ha (valFitsW_bytes_15000 hwWin (ht.trans (by decide))) ?_
  small_io_tac hwWin

private theorem op_fits_bytesCat_small (hwWin : RAMWordWindow w) (m n : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (B m) (B n))} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (h1 : (a.eval ρ).1.length ≤ 32) (h2 : (a.eval ρ).2.length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesCat m n) a) ρ := by
  have hc : ((a.eval ρ).1 ++ (a.eval ρ).2).length ≤ 64 := by
    rw [List.length_append]
    omega
  refine exprFitsW_adapterPureOp (.bytesCat m n) a ρ ha (valFitsW_bytes_15000 hwWin (hc.trans (by decide))) ?_
  rcases h : a.eval ρ with ⟨x, y⟩
  rw [h] at h1 h2 hc
  dsimp only at h1 h2 hc
  small_io_tac hwWin

-- Keygen pure expression `exprFitsW` helpers
private theorem exprFitsW_byte1ToNatE (hwWin : RAMWordWindow w)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 1)) (ρ : Env Γ)
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ 1) :
    exprFitsW w (e2eEnc ℓ) (byte1ToNatE e) ρ ∧ ((byte1ToNatE e).eval ρ : ℕ) < 256 := by
  let eCat := adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesCat 1 2)
    (.pair e (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit))
  have hCatLen : (eCat.eval ρ).length ≤ 32 := by
    change (e.eval ρ ++ [1#8, 0#8]).length ≤ 32
    rw [List.length_append]
    exact Nat.add_le_add_right (hlen.trans (by decide : 1 ≤ 30)) 2
  have hWid : exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesWiden 3 29) eCat) ρ :=
    exprFitsW_adapterPureOp (.bytesWiden 3 29) eCat ρ
      (op_fits_bytesCat_small hwWin 1 2 ⟨he, exprFitsW_adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit ρ trivial
        (valFitsW_bytes_15000 hwWin (show ([1#8, 0#8] : Bytes).length ≤ 15000 by decide))
        (by
          have : ([1#8, 0#8] : Bytes).length = 2 := rfl
          small_io_tac hwWin)⟩
        (hlen.trans (by decide)) (show ([1#8, 0#8] : Bytes).length ≤ 32 by decide))
      (valFitsW_bytes_15000 hwWin (hCatLen.trans (by decide))) (fits_small_op_io hwWin (by
        change ((eCat.eval ρ).length + 31) / 32 + 1 + (((eCat.eval ρ).length + 31) / 32 + 1) ≤ 1024
        omega))
  have hSpqrFn : ∀ (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)),
      exprFitsW w (e2eEnc ℓ) a ρ → (a.eval ρ).length ≤ 32 →
      exprFitsW w (e2eEnc ℓ) (adapterPureOp .spqrParsePreamble a) ρ := fun a ha hlenA => by
    refine exprFitsW_adapterPureOp_conj .spqrParsePreamble a ρ ha ?_
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig, E2ESort.io]
    cases msgPreamble (a.eval ρ) with
    | error _ => exact ⟨trivial, fits_small_op_io hwWin (by
        dsimp only [Ty.io]
        omega)⟩
    | ok p =>
      have hr : (p.remaining.take (a.eval ρ).length).length ≤ 32 := (List.length_take_le _ _).trans hlenA
      exact ⟨⟨valFitsW_bv hwWin p.version (by decide), valFitsW_bv hwWin p.epoch (by decide),
        valFitsW_bv hwWin p.index (by decide), valFitsW_bytes_15000 hwWin (hr.trans (by decide))⟩,
        fits_small_op_io hwWin (by
          dsimp only [Ty.io, e2eSig, E2ESort.io]
          omega)⟩
  have hSpqr := hSpqrFn _ hWid hCatLen
  unfold byte1ToNatE
  refine ⟨exprFitsW_caseOpt_eq hSpqr (fits_of_lt_64 hwWin (by norm_num))
      (fun _ _ => op_fits_fixed hwWin .u8ToNat trivial trivial), ?_⟩
  dsimp only [Expr.eval]
  cases (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .spqrParsePreamble
      (adapterPureOp (.bytesWiden 3 29) eCat)).eval ρ with
  | none => norm_num
  | some p => exact p.1.isLt

private theorem exprFitsW_byteAt32ToNatExpr (hwWin : RAMWordWindow w)
    (bs : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)) (ρ : Env Γ)
    (k : ℕ) (hk : k ≤ 32) (hbs : exprFitsW w (e2eEnc ℓ) bs ρ) (hlen : (bs.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (byteAt32ToNatExpr bs k) ρ ∧ ((byteAt32ToNatExpr bs k).eval ρ : ℕ) < 256 :=
  exprFitsW_byte1ToNatE hwWin _ ρ
    (op_fits_bytesTakeK_small hwWin 32 1
      (op_fits_bytesDrop_small hwWin 32 (a := .pair (.nat k) bs) (ρ := ρ) ⟨fits_of_lt_64 hwWin (by omega), hbs⟩ hk hlen)
      (List.length_drop.le.trans (by omega)))
    (List.length_take_le _ _)

private theorem exprFitsW_natToByte1Expr (hwWin : RAMWordWindow w)
    (n : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (ρ : Env Γ)
    (hn : exprFitsW w (e2eEnc ℓ) n ρ) (hv : Fits w (n.eval ρ)) :
    exprFitsW w (e2eEnc ℓ) (natToByte1Expr n) ρ ∧ ((natToByte1Expr n).eval ρ).length ≤ 1 := by
  have hu : (toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).length ≤ 32 := by simp [toBEBytes]
  exact ⟨op_fits_bytesTakeK_small hwWin 4 1
      (op_fits_bytesDrop_small hwWin 4 (a := .pair (.nat 3) (adapterPureOp .u32BeBytes (adapterPureOp .u32OfNat n)))
        (ρ := ρ) ⟨fits_of_lt_64 hwWin (by norm_num), op_fits_fixed hwWin .u32BeBytes trivial
          (op_fits_ofNat32 hwWin hn hv).1⟩ (show (3 : ℕ) ≤ 32 by decide) hu)
      (show ((toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3).length ≤ 32 from
        (List.length_drop.le.trans (Nat.sub_le _ _)).trans hu),
    List.length_take_le _ _⟩

private theorem exprFitsW_clampScalar25519Expr (hwWin : RAMWordWindow w)
    (sk : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (PB 32)) (ρ : Env Γ)
    (hsk : exprFitsW w (e2eEnc ℓ) sk ρ) (hlen : (sk.eval ρ).length ≤ 15000) :
    exprFitsW w (e2eEnc ℓ) (clampScalar25519Expr sk) ρ := by
  have fSmall : ∀ k < 100, Fits w k := fun _ hk => fits_of_lt_64 hwWin (hk.trans (by norm_num))
  let bs : Bytes := ofU8 (sk.eval ρ)
  let ρ2 : Env (B 32 :: PB 32 :: Γ) := .cons bs (.cons (sk.eval ρ) ρ)
  have hbsLen : bs.length ≤ 15000 := by simpa [bs, ofU8] using hlen
  have hP2B : exprFitsW w (e2eEnc ℓ)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.pbytesToBytes 32) .v0) (.cons (sk.eval ρ) ρ) :=
    exprFitsW_adapterPureOp (.pbytesToBytes 32) .v0 _ trivial (valFitsW_bytes_15000 hwWin hbsLen)
      (fits_small_op_io hwWin (by
        change ((sk.eval ρ).length + 31) / 32 + 1 + ((bs.length + 31) / 32 + 1) ≤ 1024
        omega))
  have hBLen : exprFitsW w (e2eEnc ℓ)
      (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesLen 32) .v0) ρ2 := by
    have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_le_of_lt hbsLen (by norm_num))
    exact exprFitsW_adapterPureOp (.bytesLen 32) .v0 ρ2 trivial (fits_of_lt_64 hwWin (by
      change bs.length < 2 ^ 64
      omega))
      (fits_small_op_io hwWin (by
        change (bs.length + 31) / 32 + 1 + (bits bs.length / 256 + 1) ≤ 1024
        omega))
  unfold clampScalar25519Expr
  refine ⟨hsk, hP2B, exprFitsW_ite_eq ⟨hBLen, fSmall 32 (by decide)⟩ (fun hEq => ?_) (fun _ => trivial)⟩
  have hbsLe32 : bs.length ≤ 32 := (of_decide_eq_true hEq).le
  let eB0 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 1) :=
    natToByte1Expr (.mulK 8 (.divK 8 (byteAt32ToNatExpr .v0 0)))
  let eMid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 30) :=
    adapterPureOp (.bytesTakeK 32 30) (adapterPureOp (.bytesDrop 32) (.pair (.nat 1) .v0))
  let eB31 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 1) :=
    natToByte1Expr (.add (.modK 64 (byteAt32ToNatExpr .v0 31)) (.nat 64))
  obtain ⟨hb0Fit, hb0Lt⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ2) 0 (by decide) trivial hbsLe32
  have hb0'Fit : Fits w (8 * ((byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0).eval ρ2 / 8)) :=
    fits_of_lt_64 hwWin ((Nat.lt_of_le_of_lt (Nat.mul_div_le _ 8) hb0Lt).trans (by norm_num))
  obtain ⟨hB0Byte, hB0Len⟩ := exprFitsW_natToByte1Expr hwWin (.mulK 8 (.divK 8 (byteAt32ToNatExpr .v0 0)))
    ρ2 ⟨fSmall 8 (by decide), ⟨fSmall 8 (by decide), hb0Fit⟩, hb0'Fit⟩ hb0'Fit
  have hMid := op_fits_bytesTakeK_small hwWin 32 30
    (op_fits_bytesDrop_small hwWin 32 (a := .pair (.nat 1) .v0) (ρ := ρ2) ⟨fSmall 1 (by decide), trivial⟩
      (show (1 : ℕ) ≤ 32 by decide) hbsLe32) (show (bs.drop 1).length ≤ 32 from List.length_drop.le.trans (by omega))
  obtain ⟨hb31Fit, _⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ2) 31 (by decide) trivial hbsLe32
  have hb31'Fit : Fits w ((byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 31).eval ρ2 % 64 + 64) :=
    fits_of_lt_64 hwWin ((Nat.add_lt_add_right (Nat.mod_lt _ (by decide)) 64).trans (by norm_num))
  obtain ⟨hB31Byte, hB31Len⟩ := exprFitsW_natToByte1Expr hwWin (.add (.modK 64 (byteAt32ToNatExpr .v0 31)) (.nat 64))
    ρ2 ⟨⟨fSmall 64 (by decide), hb31Fit⟩, fSmall 64 (by decide), hb31'Fit⟩ hb31'Fit
  have hMidLen : (eMid.eval ρ2).length ≤ 30 := List.length_take_le _ _
  have hCat1Len : (eB0.eval ρ2 ++ eMid.eval ρ2).length ≤ 31 := by
    rw [List.length_append]
    exact Nat.add_le_add hB0Len hMidLen
  have hCat2Len : ((eB0.eval ρ2 ++ eMid.eval ρ2) ++ eB31.eval ρ2).length ≤ 32 := by
    rw [List.length_append]
    exact Nat.add_le_add hCat1Len hB31Len
  have hCat2 := op_fits_bytesCat_small hwWin 31 1
    (a := .pair (adapterPureOp (.bytesCat 1 30) (.pair eB0 eMid)) eB31) (ρ := ρ2)
    ⟨op_fits_bytesCat_small hwWin 1 30 (a := .pair eB0 eMid) (ρ := ρ2) ⟨hB0Byte, hMid⟩
      (hB0Len.trans (by decide)) (hMidLen.trans (by decide)), hB31Byte⟩
    (hCat1Len.trans (by decide)) (hB31Len.trans (by decide))
  have hB2P : ∀ (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 32)),
      exprFitsW w (e2eEnc ℓ) a ρ2 → (a.eval ρ2).length ≤ 32 →
      exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesToPbytes 32) a) ρ2 := fun a ha hlenA =>
    exprFitsW_adapterPureOp (.bytesToPbytes 32) a ρ2 ha
      (valFitsW_pbytes_15000 hwWin (by
        change (toU8 (a.eval ρ2)).length ≤ 15000
        rw [show (toU8 (a.eval ρ2)).length = (a.eval ρ2).length by simp [toU8]]
        omega))
      (fits_small_op_io hwWin (by
        have htu : (toU8 (a.eval ρ2)).length = (a.eval ρ2).length := by simp [toU8]
        change ((a.eval ρ2).length + 31) / 32 + 1 + ((toU8 (a.eval ρ2)).length + 31) / 32 + 1 ≤ 1024
        omega))
  exact hB2P _ hCat2 hCat2Len

private theorem exprFitsW_bv256LowU32Expr (hwWin : RAMWordWindow w)
    (r : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ BV256) (ρ : Env Γ)
    (hr : exprFitsW w (e2eEnc ℓ) r ρ) : exprFitsW w (e2eEnc ℓ) (bv256LowU32Expr r) ρ := by
  have f256 : Fits w 256 := fits_of_lt_64 hwWin (by norm_num)
  unfold bv256LowU32Expr
  refine ⟨op_fits_fixed hwWin .bv256ToBytes32 trivial hr, ?_⟩
  let ρ1 : Env (B 32 :: Γ) := .cons (keyToBytes32 (r.eval ρ)) ρ
  have hb := fun k (hk : k ≤ 3) => exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ1) k (by omega) trivial (by
    change (keyToBytes32 (r.eval ρ)).length ≤ 32
    simp [keyToBytes32])
  have hArith : ∀ a b K : ℕ, K < 2 ^ 32 → a < 256 → b < K →
      256 * b < 2 ^ 64 ∧ a + 256 * b < 2 ^ 64 ∧ a + 256 * b < 256 * K :=
    fun _ _ _ _ _ _ => ⟨by omega, by omega, by omega⟩
  have hStep : ∀ {e₁ e₂ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: Γ) .nat} {K : ℕ},
      K < 2 ^ 32 → exprFitsW w (e2eEnc ℓ) e₁ ρ1 → (e₁.eval ρ1 : ℕ) < 256 →
      exprFitsW w (e2eEnc ℓ) e₂ ρ1 → (e₂.eval ρ1 : ℕ) < K →
      exprFitsW w (e2eEnc ℓ) (.add e₁ (.mulK 256 e₂)) ρ1 ∧
        ((Expr.add e₁ (.mulK 256 e₂)).eval ρ1 : ℕ) < 256 * K := fun {e₁ e₂ K} hK h1 hl1 h2 hl2 =>
    let ⟨ha, hb, hc⟩ := hArith (e₁.eval ρ1) (e₂.eval ρ1) K hK hl1 hl2
    ⟨⟨h1, ⟨f256, h2, fits_of_lt_64 hwWin ha⟩, fits_of_lt_64 hwWin hb⟩, hc⟩
  obtain ⟨hf2, hl2⟩ := hStep (by decide : 256 < 2 ^ 32) (hb 2 (by decide)).1 (hb 2 (by decide)).2
    (hb 3 (by decide)).1 (hb 3 (by decide)).2
  obtain ⟨hf1, hl1⟩ := hStep (by decide : 256 * 256 < 2 ^ 32) (hb 1 (by decide)).1 (hb 1 (by decide)).2 hf2 hl2
  obtain ⟨hf0, hl0⟩ := hStep (by decide : 256 * (256 * 256) < 2 ^ 32) (hb 0 (by decide)).1 (hb 0 (by decide)).2 hf1 hl1
  exact (op_fits_ofNat32 hwWin hf0 (fits_of_lt_64 hwWin (hl0.trans (by norm_num)))).1

private theorem exprFitsW_shiftPu32 (hwWin : RAMWordWindow w) (up : Bool)
    (x : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ PU32) (ρ : Env Γ) (hx : exprFitsW w (e2eEnc ℓ) x ρ) :
    exprFitsW w (e2eEnc ℓ) (if up then shiftPu32UpExpr x else shiftPu32DownExpr x) ρ := by
  have hP := op_fits_fixed hwWin .pu32ToU32 trivial hx
  have h1 := op_fits_fixed hwWin (.u32Lit 1#32) (a := .unit) (ρ := ρ) trivial trivial
  cases up with
  | false => exact op_fits_fixed hwWin .u32ToPu32 trivial (op_fits_fixed hwWin .u32Sub trivial ⟨hP, h1⟩)
  | true => exact op_fits_fixed hwWin .u32ToPu32 trivial (op_fits_fixed hwWin .u32Add trivial ⟨hP, h1⟩)

private theorem exprFitsW_shiftBundle (hwWin : RAMWordWindow w) (up : Bool)
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ bundleT) (ρ : Env Γ) (hb : exprFitsW w (e2eEnc ℓ) b ρ) :
    exprFitsW w (e2eEnc ℓ) (if up then shiftBundleUpExpr b else shiftBundleDownExpr b) ρ := by
  have hS := fun {Γ' : List (Ty (e2eSig ℓ))} {x} {ρ' : Env Γ'} => exprFitsW_shiftPu32 hwWin up x ρ'
  cases up
  all_goals
    exact ⟨hb, trivial, hS trivial, trivial, trivial,
      exprFitsW_caseOpt_eq trivial trivial (fun _ _ => ⟨hS trivial, trivial⟩), hS trivial, trivial⟩

private theorem exprFitsW_shiftHdr (hwWin : RAMWordWindow w) (up : Bool)
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ hdrT) (ρ : Env Γ) (hh : exprFitsW w (e2eEnc ℓ) h ρ) :
    exprFitsW w (e2eEnc ℓ) (if up then shiftHdrUpExpr h else shiftHdrDownExpr h) ρ := by
  have hS := fun {Γ' : List (Ty (e2eSig ℓ))} {x} {ρ' : Env Γ'} => exprFitsW_shiftPu32 hwWin up x ρ'
  cases up
  all_goals
    exact ⟨hh, trivial, trivial, hS trivial, exprFitsW_caseOpt_eq trivial trivial (fun _ _ => hS trivial),
      hS trivial, trivial⟩

theorem shiftHdrUpExpr_preserves_hdrBytes {ℓ K : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ hdrT) (ρ : Env Γ)
    (hh : HdrBytesBounded K (h.eval ρ)) : HdrBytesBounded K ((shiftHdrUpExpr h).eval ρ) := hh

theorem shiftBundleDownExpr_preserves_bundleBytes {ℓ K : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ bundleT) (ρ : Env Γ)
    (hb : BundleBytesBounded K (b.eval ρ)) : BundleBytesBounded K ((shiftBundleDownExpr b).eval ρ) := by
  unfold shiftBundleDownExpr
  dsimp only [BundleBytesBounded, Expr.eval, Expr.v0]
  simp only [Env.get]
  refine ⟨hb.1, hb.2.1, hb.2.2.1, fun p hp => ?_, hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  cases hop : (b.eval ρ).2.2.2.2.1 with
  | none => simp [hop] at hp
  | some q =>
    simp only [hop, Option.some.injEq] at hp
    exact hp ▸ hb.2.2.2.1 q hop

private theorem exprFitsW_translateKeyIndQDownExpr (hwWin : RAMWordWindow w)
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)) (ρ : Env Γ)
    (hkq : exprFitsW w (e2eEnc ℓ) kq ρ) : exprFitsW w (e2eEnc ℓ) (translateKeyIndQDownExpr kq) ρ := by
  unfold translateKeyIndQDownExpr
  refine exprFitsW_caseSum_eq hkq (fun _ _ => trivial) fun _ _ => ?_
  repeat (first
    | exact trivial
    | exact ⟨trivial, trivial, exprFitsW_shiftBundle hwWin false _ _ trivial⟩
    | exact ⟨trivial, trivial, trivial, exprFitsW_shiftHdr hwWin false _ _ trivial⟩
    | refine exprFitsW_caseSum_eq trivial (fun _ _ => ?_) (fun _ _ => ?_))

private theorem exprFitsW_translateKeyIndRUpExpr (hwWin : RAMWordWindow w)
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) (ρ : Env Γ)
    (hkr : exprFitsW w (e2eEnc ℓ) kr ρ)
    (hLen : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) (kr.eval ρ))).length ≤ 2 ^ 17) :
    exprFitsW w (e2eEnc ℓ) (translateKeyIndRUpExpr kr) ρ := by
  obtain ⟨_, _, hCorr, _, _, hSpk⟩ := keyIndRdec_bytes_le_15000_keygen (kr.eval ρ) hLen
  unfold translateKeyIndRUpExpr
  refine ⟨hkr, ?_⟩
  rcases hEq : kr.eval ρ with ⟨⟩ | ⟨_, _⟩ | _ | ⟨a, b⟩ | bnd | hdr | ⟨k, hdr⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | sk
  all_goals dsimp only [exprFitsW, Expr.eval, Expr.v0, env_get_zero]
  all_goals simp only [true_and]
  · exact ⟨exprFitsW_clampScalar25519Expr hwWin (.fst .v0) _ trivial (hCorr a b hEq).1,
      exprFitsW_clampScalar25519Expr hwWin (.snd .v0) _ trivial (hCorr a b hEq).2⟩
  · exact exprFitsW_shiftBundle hwWin true .v0 _ trivial
  · exact exprFitsW_shiftHdr hwWin true .v0 _ trivial
  · exact exprFitsW_shiftHdr hwWin true (.snd .v0) _ trivial
  · exact exprFitsW_clampScalar25519Expr hwWin .v0 _ trivial (hSpk sk hEq)

private theorem exprFitsW_sidEqExpr (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    (s₁ s₂ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) (ρ : Env Γ)
    (hs₁ : exprFitsW w (e2eEnc ℓ) s₁ ρ) (hs₂ : exprFitsW w (e2eEnc ℓ) s₂ ρ) :
    exprFitsW w (e2eEnc ℓ) (sidEqExpr s₁ s₂) ρ := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  unfold sidEqExpr
  refine ⟨⟨hs₁, hs₂⟩, ?_⟩
  repeat (first
    | exact trivial
    | exact ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩, op_fits_finEq hwWin hSOpk ⟨trivial, trivial⟩⟩
    | exact ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩, op_fits_finEq hwWin hSNo ⟨trivial, trivial⟩⟩
    | exact ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩, op_fits_finEq hwWin hRecv ⟨trivial, trivial⟩,
        op_fits_finEq hwWin hOpk ⟨trivial, trivial⟩⟩
    | exact ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩, op_fits_finEq hwWin hRecv ⟨trivial, trivial⟩,
        op_fits_finEq hwWin hNoOpk ⟨trivial, trivial⟩⟩
    | refine exprFitsW_caseSum_eq trivial (fun _ _ => ?_) (fun _ _ => ?_))

private theorem exprFitsW_initRegIdExpr (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) (ρ : Env Γ)
    (hs : exprFitsW w (e2eEnc ℓ) s ρ) : exprFitsW w (e2eEnc ℓ) (initRegIdExpr s) ρ := by
  unfold initRegIdExpr
  refine exprFitsW_caseSum_eq hs
    (fun x _ => let ⟨hf, hv⟩ := op_fits_finVal hwWin hS.1 (a := .fst .v0) (ρ := .cons x ρ) trivial
      (op_fits_ofNat32 hwWin hf hv).1)
    (fun y _ => exprFitsW_caseSum_eq trivial
      (fun x _ => let ⟨hf, hv⟩ := op_fits_finVal hwWin hS.1 (a := .fst .v0) (ρ := .cons x (.cons y ρ)) trivial
        (op_fits_ofNat32 hwWin hf hv).1)
      (fun _ _ => op_fits_fixed hwWin (.u32Lit 0#32) trivial trivial))

private theorem translateKeyIndQDownExpr_preserves_sendBundles {K : ℕ}
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)) (ρ : Env Γ)
    (hkq1 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) → BundleBytesBounded K bnd)
    (hkq2 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) → BundleBytesBounded K bnd) :
    (∀ u i bnd, (translateKeyIndQDownExpr kq).eval ρ = .inr (.inr (.inr (.inr (.inl (u, (i,
      bnd)))))) → BundleBytesBounded K bnd) ∧
    (∀ u i bnd, (translateKeyIndQDownExpr kq).eval ρ = .inr (.inr (.inr (.inr (.inr (.inl (u, (i,
      bnd))))))) → BundleBytesBounded K bnd) := by
  unfold translateKeyIndQDownExpr
  dsimp only [Expr.eval, Expr.v0]
  simp only [Env.get]
  rcases hq : kq.eval ρ with _ | (_ | (_ | (_ | (⟨u0, i0, b0⟩ | (⟨u0, i0, b0⟩ | (_ | (_ | _)))))))
  all_goals dsimp only
  all_goals simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_implies]
  all_goals try exact ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  · refine ⟨fun u i bnd h => ?_, fun _ _ _ => trivial⟩
    simp only [Prod.mk.injEq] at h
    rw [← h.2.2]
    exact shiftBundleDownExpr_preserves_bundleBytes (.snd (.snd .v0)) _ (hkq1 u0 i0 b0 hq)
  · refine ⟨fun _ _ _ => trivial, fun u i bnd h => ?_⟩
    simp only [Prod.mk.injEq] at h
    rw [← h.2.2]
    exact shiftBundleDownExpr_preserves_bundleBytes (.snd (.snd .v0)) _ (hkq2 u0 i0 b0 hq)

private theorem exprFitsW_stepBaseMirrorKeygenNonInitExpr (b : QueryBudget)
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) (ρ : Env Γ)
    (hdrv : exprFitsW w (e2eEnc ℓ) drv ρ) (hkq : exprFitsW w (e2eEnc ℓ) kq ρ)
    (hkr : exprFitsW w (e2eEnc ℓ) kr ρ)
    (hBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b (drv.eval ρ))
    (hqTotFit : b.q_total + 1 < 2 ^ w) :
    exprFitsW w (e2eEnc ℓ) (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) ρ := by
  have hLenFit : ∀ {n k : ℕ}, n ≤ min (M_on b) k → Fits w (n + 1) := fun {n k} hn => by
    show n + 1 < 2 ^ w
    unfold M_on at hn
    omega
  unfold stepBaseMirrorKeygenNonInitExpr
  refine ⟨⟨hdrv, hkq, hkr⟩, ?_⟩
  repeat (first
    | exact trivial
    | exact ⟨trivial, ⟨fits_M_on hqTotFit, ⟨trivial, trivial, trivial⟩, trivial, hLenFit hBnd.2.1⟩, trivial⟩
    | exact ⟨trivial, trivial, ⟨fits_M_on hqTotFit, ⟨trivial, trivial⟩, trivial, hLenFit hBnd.2.2.1⟩, trivial⟩
    | exact ⟨trivial, trivial, trivial,
        ⟨fits_M_on hqTotFit, ⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial, hLenFit hBnd.2.2.2⟩, trivial⟩
    | refine exprFitsW_caseSum_eq trivial (fun _ _ => ?_) (fun _ _ => ?_))

private theorem stepBaseMirrorKeygenNonInitExpr_preserves_reach (b : QueryBudget)
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) (ρ : Env Γ)
    (hBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b (drv.eval ρ))
    (hdrv : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) (drv.eval ρ))
    (hkq1 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inl (u, (i,
      bnd)))))) → BundleBytesBounded (2 ^ (w - 20)) bnd)
    (hkq2 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl (u, (i,
      bnd))))))) → BundleBytesBounded (2 ^ (w - 20)) bnd)
    (hkr : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) (kr.eval ρ))).length ≤ 2 ^ 17) :
    let d' := (stepBaseMirrorKeygenNonInitExpr S b drv kq kr).eval ρ
    DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b d' ∧
    DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) d' ∧
    d'.2.2.2.2 = (drv.eval ρ).2.2.2.2 := by
  obtain ⟨_, r2, _, r3, r4, _⟩ := keyIndRdec_bytes_le_15000_keygen (kr.eval ρ) hkr
  have hTakeCons : ∀ {α : Type} {P : α → Prop} {K : ℕ} {x : α} {xs : List α},
      P x → (∀ e ∈ xs, P e) → ∀ e ∈ (x :: xs).take K, P e := fun hx hxs e he =>
    (List.mem_cons.1 (List.mem_of_mem_take he)).elim (· ▸ hx) (hxs e)
  dsimp only
  unfold stepBaseMirrorKeygenNonInitExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  simp only [Env.get]
  rcases hq : kq.eval ρ with _ | (_ | (_ | (_ | (uib | (uib | _)))))
  all_goals try exact ⟨hBnd, hdrv, rfl⟩
  · rcases hr : kr.eval ρ with _ | (_ | (_ | (_ | (bnd | _))))
    all_goals try exact ⟨hBnd, hdrv, rfl⟩
    exact ⟨⟨hBnd.1, List.length_take_le _ _, hBnd.2.2.1, hBnd.2.2.2⟩,
      ⟨hdrv.1, hTakeCons (r3 bnd hr) hdrv.2.1, hdrv.2.2⟩, rfl⟩
  · rcases hr : kr.eval ρ with _ | (_ | (pk | _))
    all_goals try exact ⟨hBnd, hdrv, rfl⟩
    exact ⟨⟨hBnd.1, hBnd.2.1, List.length_take_le _ _, hBnd.2.2.2⟩,
      ⟨hdrv.1, hdrv.2.1, hTakeCons (r2 pk hr) hdrv.2.2.1, hdrv.2.2.2⟩, rfl⟩
  all_goals
    rcases hr : kr.eval ρ with _ | (_ | (_ | (_ | (_ | (hdr | _)))))
    all_goals try exact ⟨hBnd, hdrv, rfl⟩
    exact ⟨⟨hBnd.1, hBnd.2.1, hBnd.2.2.1, List.length_take_le _ _⟩,
      ⟨hdrv.1, hdrv.2.1, hdrv.2.2.1, hTakeCons ⟨by first | exact hkq1 _ _ _ hq | exact hkq2 _ _ _ hq, r4 hdr hr⟩
        hdrv.2.2.2⟩, rfl⟩

private theorem guardPromoteKeygenExpr_fits_and_hdr (b : QueryBudget) (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) (ρ : Env Γ)
    (hdrv : exprFitsW w (e2eEnc ℓ) drv ρ) (hsid : exprFitsW w (e2eEnc ℓ) sid ρ)
    (hBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) (drv.eval ρ))
    (hqTotFit : b.q_total + 1 < 2 ^ w) :
    exprFitsW w (e2eEnc ℓ) (guardPromoteKeygenExpr S b drv sid) ρ ∧
    (∀ res, (guardPromoteKeygenExpr S b drv sid).eval ρ = some res →
      HdrBytesBounded 15000 res.1.1.2.2.2 ∧ HdrBytesBounded 15000 res.2.2) := by
  unfold guardPromoteKeygenExpr
  refine ⟨?_, ?_⟩
  · refine ⟨⟨hdrv, hsid⟩, ?_⟩
    let ρ0 : Env (.prod (drvMirrorKeygenTy S ℓ) (sidT S) :: Γ) := .cons (drv.eval ρ, sid.eval ρ) ρ
    refine exprFitsW_caseOpt_eq ⟨fits_M_on hqTotFit, trivial,
      fun _ _ => exprFitsW_sidEqExpr hwWin hS (.fst .v0) (.snd .v1) _ trivial trivial⟩
      trivial fun sbh hSend => ?_
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hSend
    obtain ⟨hbndB, _⟩ := hBytes.2.2.2 sbh (List.mem_of_mem_take (List.mem_of_find?_eq_some hSend))
    refine exprFitsW_caseOpt_eq ⟨fits_M_on hqTotFit, trivial, fun be hbe => ?_⟩ trivial fun ujSpk _ => ?_
    · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hbe
      obtain ⟨hbe1, hbe2⟩ := hBytes.2.1 be (List.mem_of_mem_take hbe)
      obtain ⟨hfJ, hvJ⟩ := op_fits_finVal hwWin hS.2.1 (a := .snd (.fst .v0))
        (ρ := .cons be (.cons sbh ρ0)) trivial
      have hjU32 := (op_fits_ofNat32 hwWin hfJ hvJ).2
      exact ⟨op_fits_pbytesEq hwWin 32 32 ⟨trivial, trivial⟩ hbe1 hbndB.2.1,
        op_fits_pbytesEq hwWin 1568 1568 ⟨trivial, trivial⟩ hbe2 hbndB.2.2.2.2.1,
        op_fits_fixed hwWin .pu32Eq trivial ⟨trivial, hjU32⟩,
        op_fits_fixed hwWin .pu32Eq trivial ⟨trivial, hjU32⟩⟩
    · refine exprFitsW_caseOpt_eq ⟨fits_M_on hqTotFit, trivial, fun pe hpe => ?_⟩ trivial fun idEntry _ => ?_
      · dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hpe
        exact ⟨op_fits_finEq hwWin hS.1 ⟨trivial, trivial⟩,
          op_fits_pbytesEq hwWin 32 32 ⟨trivial, trivial⟩ (hBytes.1 pe (List.mem_of_mem_take hpe)) hbndB.1⟩
      · let ρ3 := Env.cons idEntry (.cons ujSpk (.cons sbh ρ0))
        have hOrigRegA := exprFitsW_initRegIdExpr hwWin hS (.snd .v3) ρ3 trivial
        refine exprFitsW_ite_eq (exprFitsW_caseOpt_eq trivial trivial fun opkPair hop => ?_)
          (fun _ => ?_) (fun _ => trivial)
        · dsimp only [ρ3, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hop
          refine ⟨fits_M_on hqTotFit, trivial, fun oe hoe => ?_⟩
          dsimp only [ρ3, Expr.eval, Expr.v4, env_get_zero, env_get_succ] at hoe
          obtain ⟨hfO, hvO⟩ := op_fits_finVal hwWin hS.2.2.1 (a := .snd (.snd (.fst .v0)))
            (ρ := .cons oe (.cons opkPair ρ3)) trivial
          exact ⟨op_fits_finEq hwWin hS.1 ⟨trivial, trivial⟩,
            op_fits_finEq hwWin hS.2.1 ⟨trivial, trivial⟩,
            op_fits_fixed hwWin .pu32Eq trivial ⟨(op_fits_ofNat32 hwWin hfO hvO).2, trivial⟩,
            ⟨hfO, op_fits_fixed hwWin .pu32ToNat trivial trivial⟩,
            op_fits_pbytesEq hwWin 32 32 ⟨trivial, trivial⟩
              (hBytes.2.2.1 oe (List.mem_of_mem_take hoe)) (hbndB.2.2.2.1 opkPair hop)⟩
        · have hSidInit : exprFitsW w (e2eEnc ℓ)
              (sidInitPrinExpr (decT := x25519DecT) (encT := x25519EncT) (.snd .v3)) ρ3 :=
            exprFitsW_caseSum_eq trivial (fun _ _ => trivial)
              (fun _ _ => exprFitsW_caseSum_eq trivial (fun _ _ => trivial) (fun _ _ => trivial))
          have hRandRegA := exprFitsW_caseOpt_eq hSidInit hOrigRegA fun uA _ =>
            exprFitsW_caseOpt_eq (e := .findB (M_id_on S b) (.fst (.fst .v4))
                (adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) .v1)))
              (n := Expr.rename (fun {_} => Var.succ) (initRegIdExpr (.snd .v3))) (s := .snd (.snd .v0))
              ⟨fits_M_on hqTotFit, trivial, fun _ _ => op_fits_finEq hwWin hS.1 ⟨trivial, trivial⟩⟩
              (exprFitsW_initRegIdExpr hwWin hS (.snd .v4) (.cons uA ρ3) trivial) (fun _ _ => trivial)
          exact ⟨⟨⟨hRandRegA, trivial, hRandRegA, exprFitsW_shiftHdr hwWin true (.snd (.snd .v2)) ρ3 trivial⟩,
            trivial⟩, hOrigRegA, trivial⟩
  · intro res hEv
    have hOpt : ∀ {Δ t u} {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Δ (.opt t)}
        {s : Expr _ (t :: Δ) (.opt u)} {ρ' : Env Δ} {y : u.denote},
        (Expr.caseOpt e .none s).eval ρ' = some y → ∃ x, e.eval ρ' = some x ∧ s.eval (.cons x ρ') = some y :=
      fun {Δ t u e s ρ' y} h => by
        cases h1 : e.eval ρ' with
        | none => simp [Expr.eval, h1] at h
        | some x => exact ⟨x, rfl, by simpa [Expr.eval, h1] using h⟩
    have hIte : ∀ {Δ u} {c : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Δ .bool}
        {t : Expr _ Δ (.opt u)} {ρ' : Env Δ} {y : u.denote},
        (Expr.ite c t .none).eval ρ' = some y → t.eval ρ' = some y := fun {Δ u c t ρ' y} h => by
      cases hc : c.eval ρ' with
      | false => simp [Expr.eval, hc] at h
      | true => simpa [Expr.eval, hc] using h
    obtain ⟨sbh, hSend, hEv1⟩ := hOpt hEv
    obtain ⟨_, _, hEv2⟩ := hOpt hEv1
    obtain ⟨_, _, hEv3⟩ := hOpt hEv2
    have hRes := Option.some.inj (hIte hEv3)
    rw [← hRes]
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at hSend ⊢
    have hhdr0 := (hBytes.2.2.2 sbh (List.mem_of_mem_take (List.mem_of_find?_eq_some hSend))).2
    exact ⟨shiftHdrUpExpr_preserves_hdrBytes (.snd (.snd .v2)) _ hhdr0, hhdr0⟩

-- Large-op `exprFitsW` helpers
section LargeOpFits
variable {nIO : ℕ}
  (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
  (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))

include hOpHead in
private theorem op_fits_bytesLen (hwWin : RAMWordWindow w) (hnIOFit : Fits w nIO)
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesLen 32) e) ρ := by
  have hv : Fits w (e.eval ρ).length := lt_of_le_of_lt hlen hnIOFit
  have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hwWin.2))
  refine exprFitsW_adapterPureOp (.bytesLen 32) e ρ he hv (hOpHead _ ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig, E2ESort.io]
  omega

include hOpHead hBlob in
private theorem op_fits_wrapWhisperWire
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ 2 * nIO + 2 ^ 26) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .wrapWhisperWire e) ρ := by
  have hout := wrapWhisperWire_length_le (ℓ := ℓ) (e.eval ρ)
  refine exprFitsW_adapterPureOp .wrapWhisperWire e ρ he (valFitsW_bytes_of_hBlob hBlob (by omega)) (hOpHead _ ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io] at hout ⊢
  omega

include hOpHead hBlob in
private theorem op_fits_wrapPreKeyWire (hℓ : ℓ < 10 ^ 6)
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .wrapPreKeyWire)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.1)
    (hinner : (e.eval ρ).2.2.length ≤ 2 * nIO + 2 ^ 26) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .wrapPreKeyWire e) ρ := by
  have hout := wrapPreKeyWire_length_le (ℓ := ℓ) (e.eval ρ)
  have hhio := hdr_io_le_of_bounded hhdr
  refine exprFitsW_adapterPureOp .wrapPreKeyWire e ρ he (valFitsW_bytes_of_hBlob hBlob (by omega)) (hOpHead _ ?_)
  rcases hx : e.eval ρ with ⟨regIdA, hdr, inner⟩
  rw [hx] at hhio hinner hout
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io] at hhio hinner hout ⊢
  omega

include hOpHead hBlob in
private theorem op_fits_splitWhisperWire
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .splitWhisperWire e) ρ := by
  refine exprFitsW_adapterPureOp_conj .splitWhisperWire e ρ he ?_
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io]
  cases hout : E2EPureOp.eval ℓ .splitWhisperWire (e.eval ρ) with
  | none => exact ⟨trivial, hOpHead _ (by
      dsimp only [Ty.io]
      omega)⟩
  | some body =>
    have hbl := splitWhisperWire_length_le (e.eval ρ) body hout
    exact ⟨valFitsW_bytes_of_hBlob hBlob (by omega), hOpHead _ (by
      dsimp only [Ty.io, e2eSig, E2ESort.io]
      omega)⟩

include hOpHead hBlob in
private theorem op_fits_parsePreKeyWire (hwWin : RAMWordWindow w)
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .parsePreKeyWire e) ρ := by
  refine exprFitsW_adapterPureOp_conj .parsePreKeyWire e ρ he ?_
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io]
  cases hout : E2EPureOp.eval ℓ .parsePreKeyWire (e.eval ρ) with
  | none => exact ⟨trivial, hOpHead _ (by
      dsimp only [Ty.io]
      omega)⟩
  | some out =>
    obtain ⟨hhdr, hin⟩ := parsePreKeyWire_out_props (e.eval ρ) out hout
    have hhio := hdr_io_le_of_bounded hhdr
    have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
    refine ⟨⟨valFitsW_bv hwWin out.1 (by decide),
      ⟨valFitsW_pbytes_15000 hwWin hhdr.1, valFitsW_pbytes_15000 hwWin hhdr.2.1, f32, ?_,
        f32, valFitsW_pbytes_15000 hwWin hhdr.2.2⟩,
      valFitsW_bytes_of_hBlob hBlob (by omega)⟩, hOpHead _ (by
        dsimp only [Ty.io, e2eSig, E2ESort.io] at hhio ⊢
        omega)⟩
    cases out.2.1.2.2.2.1 with
    | none => trivial
    | some _ => exact f32

include hOpHead in
private theorem op_fits_checkShortCiphertext
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (B 32) (.opt (B 32)))} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hc : (e.eval ρ).1.length ≤ nIO)
    (hi : ∀ inner, (e.eval ρ).2 = some inner → inner.length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .checkShortCiphertext e) ρ := by
  refine exprFitsW_adapterPureOp .checkShortCiphertext e ρ he trivial (hOpHead _ ?_)
  rcases hx : e.eval ρ with ⟨c, _ | inner⟩
  all_goals
    rw [hx] at hc hi
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io] at hc hi ⊢
    try have := hi inner rfl
    omega

include hOpHead hBlob in
private theorem op_fits_partneredInnerBytes
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .partneredInnerBytes)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.2.1)
    (hc : (e.eval ρ).2.2.2.length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .partneredInnerBytes e) ρ := by
  have hhio := hdr_io_le_of_bounded hhdr
  refine exprFitsW_adapterPureOp_conj .partneredInnerBytes e ρ he ?_
  rcases hx : e.eval ρ with ⟨bobAcc, regIdA, hdr, c⟩
  rw [hx] at hhio hc
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io] at hhio hc ⊢
  cases hout : E2EPureOp.eval ℓ .partneredInnerBytes (bobAcc, regIdA, hdr, c) with
  | none => exact ⟨trivial, hOpHead _ (by
      dsimp only [Ty.io]
      omega)⟩
  | some out =>
    have hbl := partneredInnerBytes_length_le (bobAcc, regIdA, hdr, c) out hout
    dsimp only at hbl
    exact ⟨valFitsW_bytes_of_hBlob hBlob (by omega), hOpHead _ (by
      dsimp only [Ty.io, e2eSig, E2ESort.io] at hbl ⊢
      omega)⟩

include hOpHead in
private theorem op_fits_encodeSessionRecord (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .encodeSessionRecord)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hhdr : HdrBytesBounded 15000 (e.eval ρ).1.2.2.2)
    (hg : (BitCodec.encode (e.eval ρ).2).length ≤ 18 * ℓ + 2 ^ 26) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .encodeSessionRecord e) ρ := by
  have hbs_len := encode_e2eEncodeSessionRecord_length_le (ℓ := ℓ) (Pt := X25519Pt) (e.eval ρ)
  have hhio := hdr_io_le_of_bounded hhdr
  have hgio := ghostStIo_three_mul_le (e.eval ρ).2
  have hbio := binStIo_e2eEncodeSessionRecord_three_mul_le (ℓ := ℓ) (Pt := X25519Pt) (e.eval ρ)
  refine exprFitsW_adapterPureOp .encodeSessionRecord e ρ he (fits_of_lt_64 hwWin (by
    change (BitCodec.encode (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) (e.eval ρ))).length < 2 ^ 64
    omega)) (hOpHead _ ?_)
  rcases hx : e.eval ρ with ⟨⟨regA, regB, bobR, hdr⟩, g⟩
  rw [hx] at hhio hg hgio hbio
  dsimp only at hhio hg hgio hbio
  change (1 + (1 + 1 + (1 + 1 + (1 + 1 + hdrT.io hdr))) + ghostStIo g) +
    binStIo (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) ((regA, (regB, (bobR, hdr))), g)) ≤ _
  omega

end LargeOpFits

end OpAndExprFits

/-! ## §3. `compFitsW` & `Hop1KeygenReach` Preservation (`init`, `finish`, `handle`) -/

section ReachAndFits

private theorem rho_init_eq_mapEnv (ℓ : ℕ) :
    (Env.cons () .nil : Env (S := atomicSig ℓ X25519Pt) [.unit]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (Env.cons () .nil : Env (S := e2eSig ℓ) [.unit]) := rfl

theorem hop1Keygen_compFitsW_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
      (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil) := by
  rw [pSatKeygen_init_eq_fullLiftC S ℓ b qStart w (hwPos hwWin), rho_init_eq_mapEnv ℓ]
  exact (compFitsW_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 (.cons () .nil)).2
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem hop1Keygen_compFitsW_finish (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) {qTot : ℕ} (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    ∀ m s bOut, m ≤ qTot → Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) m s →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
        (.cons s (.cons bOut .nil)) := by
  intro _ s bOut _ _
  change compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
    (Env.cons (t := hop1KeygenSatStateTy S ℓ) s (.cons bOut .nil))
  rw [pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w (hwPos hwWin),
    rho_finish_keygen_state_eq_mapEnv S ℓ s bOut]
  exact (compFitsW_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.2 _).2 trivial

section CompFitsComb
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
variable {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}

private theorem compFitsW_ite_of {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hb : exprFitsW w enc b ρ) (hc : b.eval ρ = true → compFitsW w enc A c ρ)
    (hd : b.eval ρ = false → compFitsW w enc A d ρ) : compFitsW w enc A (.ite b c d) ρ := by
  refine ⟨hb, ?_⟩
  cases h : b.eval ρ with
  | false => exact hd h
  | true => exact hc h

private theorem compFitsW_caseOpt_of {u : Ty S₀} {e : Expr O Γ (.opt u)} {n : Comp O I Γ t}
    {s : Comp O I (u :: Γ) t} {ρ : Env Γ} (he : exprFitsW w enc e ρ)
    (hn : e.eval ρ = none → compFitsW w enc A n ρ)
    (hs : ∀ x, e.eval ρ = some x → compFitsW w enc A s (.cons x ρ)) :
    compFitsW w enc A (.caseOpt e n s) ρ := by
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | none => exact hn h
  | some x => exact hs x h

private theorem compFitsW_caseSum_of {u₁ u₂ : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ) (hl : ∀ x, e.eval ρ = .inl x → compFitsW w enc A l (.cons x ρ))
    (hr : ∀ y, e.eval ρ = .inr y → compFitsW w enc A r (.cons y ρ)) :
    compFitsW w enc A (.caseSum e l r) ρ := by
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr y => exact hr y h

private theorem compFitsW_bind_query_of {g : I.Tag} {e : Expr O Γ (I.dom g)}
    {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ} (he : exprFitsW w enc e ρ)
    (hAns : ∀ y, A g (e.eval ρ) y → ValFitsW w enc (I.cod g) y)
    (hk : ∀ y, A g (e.eval ρ) y → compFitsW w enc A k (.cons y ρ)) :
    compFitsW w enc A (.bind (.query g e) k) ρ :=
  ⟨⟨he, hAns⟩, fun y hy => ⟨hAns y (gsupp_query_inr_subset _ g (e.eval ρ) hy),
    hk y (gsupp_query_inr_subset _ g (e.eval ρ) hy)⟩⟩

private theorem compFitsW_bind_ret_of {u : Ty S₀} {e : Expr O Γ u} {k : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ) (hv : ValFitsW w enc u (e.eval ρ))
    (hk : compFitsW w enc A k (.cons (e.eval ρ) ρ)) : compFitsW w enc A (.bind (.ret e) k) ρ := by
  refine ⟨he, fun x hx => ?_⟩
  rw [(mem_gsupp_pure_iff _ _).1 hx]
  exact ⟨hv, hk⟩

private theorem compFitsW_bind_sample_of {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)}
    {k : Comp O I (I.smp.sTy s :: Γ) t} {ρ : Env Γ} (he : exprFitsW w enc e ρ)
    (hSamp : ∀ x, ValFitsW w enc (I.smp.sTy s) x) (hk : ∀ x, compFitsW w enc A k (.cons x ρ)) :
    compFitsW w enc A (.bind (.sample s e) k) ρ :=
  ⟨⟨he, fun x _ => hSamp x⟩, fun x _ => ⟨hSamp x, hk x⟩⟩

private theorem compFitsW_ret_of {e : Expr O Γ t} {ρ : Env Γ} (he : exprFitsW w enc e ρ) :
    compFitsW w enc A (.ret e) ρ := he

private theorem compFitsW_caseSum_inl {u₁ u₂ : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ} {x : u₁.denote}
    (he : exprFitsW w enc e ρ) (hEq : e.eval ρ = .inl x) (hl : compFitsW w enc A l (.cons x ρ)) :
    compFitsW w enc A (.caseSum e l r) ρ :=
  compFitsW_caseSum_of he (fun _ hx => Sum.inl.inj (hEq.symm.trans hx) ▸ hl) (fun _ hy => nomatch hEq.symm.trans hy)

private theorem compFitsW_caseSum_inr {u₁ u₂ : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ} {y : u₂.denote}
    (he : exprFitsW w enc e ρ) (hEq : e.eval ρ = .inr y) (hr : compFitsW w enc A r (.cons y ρ)) :
    compFitsW w enc A (.caseSum e l r) ρ :=
  compFitsW_caseSum_of he (fun _ hx => nomatch hEq.symm.trans hx) (fun _ hy => Sum.inr.inj (hEq.symm.trans hy) ▸ hr)

end CompFitsComb

private theorem exprFitsW_noneSm_pair {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) {ρ : Env Γ} (he : exprFitsW w (e2eEnc ℓ) e ρ) :
    exprFitsW w (e2eEnc ℓ) (Expr.pair (t := (e2eBhAdapterCodec S ℓ).R) adapterNoneSmRespExpr e) ρ :=
  ⟨⟨trivial, trivial, trivial⟩, he⟩

private theorem exprFitsW_someRr_pair {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (r : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.opt recvResultT))
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) {ρ : Env Γ}
    (hr : exprFitsW w (e2eEnc ℓ) r ρ) (he : exprFitsW w (e2eEnc ℓ) e ρ) :
    exprFitsW w (e2eEnc ℓ)
      (Expr.pair (t := (e2eBhAdapterCodec S ℓ).R) (.inr (.pair .none (.pair r .none))) e) ρ :=
  ⟨⟨trivial, hr, trivial⟩, he⟩

section CompFitsDlIj
attribute [local irreducible] compFitsW

/-- Output byte-length bound for `adapterPureOp .splitWhisperWire e` evaluated in an environment. -/
theorem splitWhisperWire_expr_len_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ} {body : Bytes}
    (h : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .splitWhisperWire e).eval ρ = some body) :
    body.length ≤ (e.eval ρ).length := splitWhisperWire_length_le (e.eval ρ) body h

/-- Inner ciphertext byte-length bound for `adapterPureOp .parsePreKeyWire e` evaluated in an environment. -/
theorem parsePreKeyWire_expr_len_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ} {out : _}
    (h : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .parsePreKeyWire e).eval ρ = some out) :
    out.2.2.length ≤ (e.eval ρ).length := (parsePreKeyWire_out_props (e.eval ρ) out h).2

/-- Inner ciphertext byte-length bound for `adapterPureOp .partneredInnerBytes e` evaluated in an environment. -/
theorem partneredInnerBytes_expr_len_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .partneredInnerBytes)}
    {ρ : Env Γ} {inner' : Bytes}
    (h : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .partneredInnerBytes e).eval ρ = some inner') :
    inner'.length ≤ (e.eval ρ).2.2.2.length := partneredInnerBytes_length_le (e.eval ρ) inner' h

local macro "cf_dlIj_walk" hwWin:ident "," hnIOFit:ident "," hOpHead:ident "," hBlob:ident ","
    hE2EAnsV:ident "," fZero:ident "," hisqFit:ident : tactic =>
  `(tactic| repeat' (first
    | refine compFitsW_ret_of (exprFitsW_noneSm_pair _ (by exact trivial))
    | refine compFitsW_ret_of (exprFitsW_someRr_pair _ _ (by exact trivial) (by exact trivial))
    | refine compFitsW_ret_of
        (exprFitsW_someRr_pair _ _ (by exact trivial)
          (exprFitsW_caseOpt_eq trivial trivial fun _ _ =>
            exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun _ _ =>
              ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩))
    | refine compFitsW_bind_ret_of (by exact trivial) $hisqFit ?_
    | refine compFitsW_ite_of (by exact trivial) (fun _ => ?_) (fun _ => ?_)
    | refine compFitsW_ite_of ⟨op_fits_bytesLen $hOpHead $hwWin $hnIOFit (by exact trivial) (by
        dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]
        omega), $fZero⟩ (fun _ => ?_) (fun _ => ?_)
    | (refine compFitsW_caseOpt_of (op_fits_parsePreKeyWire $hOpHead $hBlob $hwWin (by exact trivial) (by
         dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
         omega)) (fun _ => ?_) (fun _ hPPK => ?_)
       on_goal 2 =>
         have _hin_le := parsePreKeyWire_expr_len_le hPPK
         dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ] at _hin_le)
    | (refine compFitsW_caseOpt_of (op_fits_splitWhisperWire $hOpHead $hBlob (by exact trivial) (by
         dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
         omega)) (fun _ => ?_) (fun _ hSW => ?_)
       on_goal 2 =>
         have _hb_le := splitWhisperWire_expr_len_le hSW
         dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ] at _hb_le)
    | refine compFitsW_caseOpt_of (by exact ⟨trivial, trivial⟩)
        (fun _ => compFitsW_ret_of (exprFitsW_noneSm_pair _ (by exact trivial))) (fun _ _ => ?_)
    | (refine compFitsW_caseOpt_of (op_fits_partneredInnerBytes $hOpHead $hBlob ?_ ?_ ?_)
         (fun _ => ?_) (fun _ hPIB => ?_)
       on_goal 1 => exact ⟨trivial, trivial, trivial, trivial⟩
       on_goal 1 =>
         dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
         with_reducible assumption
       on_goal 1 =>
         dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, env_get_zero, env_get_succ]
         omega
       on_goal 2 =>
         have _hinner_le := partneredInnerBytes_expr_len_le hPIB
         dsimp only [Expr.eval, Expr.v3, Expr.v5, env_get_zero, env_get_succ] at _hinner_le)
    | refine compFitsW_bind_query_of ⟨by exact trivial, by exact trivial,
        op_fits_wrapWhisperWire $hOpHead $hBlob (by exact trivial) (by
          dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, env_get_zero, env_get_succ]
          omega)⟩ (fun y hy => $hE2EAnsV _ _ y hy) (fun _ _ => ?_)
    | refine compFitsW_bind_query_of (by exact ⟨trivial, trivial, trivial⟩) (fun y hy => $hE2EAnsV _ _ y hy)
        (fun _ _ => ?_)
    | refine compFitsW_bind_query_of (by exact ⟨trivial, trivial⟩) (fun y hy => $hE2EAnsV _ _ y hy) (fun _ _ => ?_)))

private theorem compFitsW_e2e_handleKeygen (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s₀.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2)
    {gq : (BhCliGA S ℓ).Domain} (hlen : (BitCodec.encode gq).length ≤ n) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)) := by
  let hw0 := hwPos hwWin
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨_, hnIOFit, hqTotFit, hn_le_nIO, h28_le_nIO, hnIO_sub20, hOpHead, hBlob⟩ := hop1WidthCore_bounds hwWin hWC
  have hqStartFit : Fits w qStart := by
    show qStart < 2 ^ w
    omega
  have hbqFit : b.q_total + 1 < 2 ^ w := by omega
  have fZero : Fits w 0 := fits_of_lt_64 hwWin (by norm_num)
  have hE2EAnsV : ∀ (g : E2EAdapterTag) x y, e2eAnsPred S ℓ w hw0 A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y := fun g x y hy =>
    (valFitsW_toAtomicVal_iff ℓ w _ y).1 ((valFitsW_castDen (toCompTag_cod_eq S ℓ w hw0 g) _).1
      (hop1ActiveAns_valFitsW hwWin hS hℓ hA (toCompTag S ℓ w hw0 g) _ _ trivial hy))
  have hSendOpt : ∀ {Γ : List (Ty (e2eSig ℓ))} {inst : (adapterInstMetaT (ℓ := ℓ)).denote} {ρ : Env Γ}
      {y : Option Bytes}
      {b1 b2 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT)
        (B 32 :: .opt (B 32) :: adapterInstMetaT (ℓ := ℓ) :: Γ) .bool}
      {sNone : Expr _ (.opt (B 32) :: adapterInstMetaT (ℓ := ℓ) :: Γ) (cliAdapterKeygenStateTy S ℓ)}
      {sSome : Expr _ (B 32 :: .opt (B 32) :: adapterInstMetaT (ℓ := ℓ) :: Γ) (cliAdapterKeygenStateTy S ℓ)},
      exprFitsW w (e2eEnc ℓ) sNone (.cons y (.cons inst ρ)) →
      (∀ ct, y = some ct →
        exprFitsW w (e2eEnc ℓ) b1 (.cons ct (.cons y (.cons inst ρ))) ∧
        exprFitsW w (e2eEnc ℓ) b2 (.cons ct (.cons y (.cons inst ρ))) ∧
        exprFitsW w (e2eEnc ℓ) sSome (.cons ct (.cons y (.cons inst ρ))) ∧
        HdrBytesBounded 15000 inst.1.2.2.2 ∧
        (BitCodec.encode (some ct)).length ≤ 18 * ℓ + 2 ^ 26) →
      compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w hw0 A)
        (.caseOpt .v0 (.ret (.pair (t := (e2eBhAdapterCodec S ℓ).R) adapterNoneSmRespExpr sNone))
          (.ret (.pair (t := (e2eBhAdapterCodec S ℓ).R)
            (.inr (.pair (.some (.ite b1 (adapterPureOp .wrapWhisperWire .v0)
              (.ite b2 (adapterPureOp .wrapWhisperWire .v0)
                (adapterPureOp .wrapPreKeyWire (.pair (.fst (.fst .v2))
                  (.pair (.snd (.snd (.snd (.fst .v2)))) .v0)))))) (.pair .none .none))) sSome)))
        (.cons y (.cons inst ρ)) := fun hsN hSome =>
    compFitsW_caseOpt_of trivial (fun _ => compFitsW_ret_of (exprFitsW_noneSm_pair _ hsN)) fun ct hct => by
      simp only [Expr.eval, Expr.v0, Env.get] at hct
      obtain ⟨hb1, hb2, hsS, hhdrB, hbits⟩ := hSome ct hct
      have hct_len : ct.length ≤ 2 * nIO + 2 ^ 26 := by
        change (true :: BitCodec.encode ct).length ≤ _ at hbits
        rw [List.length_cons, encode_bytes_length] at hbits
        omega
      exact compFitsW_ret_of ⟨⟨exprFitsW_ite_eq hb1 (fun _ => op_fits_wrapWhisperWire hOpHead hBlob trivial hct_len)
        (fun _ => exprFitsW_ite_eq hb2 (fun _ => op_fits_wrapWhisperWire hOpHead hBlob trivial hct_len)
          (fun _ => op_fits_wrapPreKeyWire hOpHead hBlob hℓ ⟨trivial, trivial, trivial⟩ hhdrB hct_len)),
        trivial, trivial⟩, hsS⟩
  obtain ⟨hKiA, _, hTr, hCh, _, _, hCr⟩ := hA
  obtain ⟨_, _, hSmLen⟩ := qenc_clampSatGq_props hwWin hℓ (lt_of_le_of_lt hn_le_nIO hnIOFit)
    (le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)) gq hlen
  change compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w hw0 A)
    (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
    (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))
  unfold cliAdapterHop1KeygenHandle
  rcases gq with (q_ki | cq) | ⟨idx, sq⟩
  · refine compFitsW_caseSum_inl trivial rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine compFitsW_caseSum_inl trivial rfl (compFitsW_ite_of (by
      unfold isRoQueryExpr
      refine exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun _ _ => ?_
      repeat (first | exact trivial | refine exprFitsW_caseSum_eq trivial (fun _ _ => ?_) (fun _ _ => ?_)))
      (fun _ => compFitsW_bind_query_of trivial (fun y hy => hE2EAnsV .ki _ y hy)
        (fun _ _ => compFitsW_ret_of ⟨trivial, trivial⟩))
      fun _ => compFitsW_ite_of (by
          unfold isUninitGenOpkExpr
          refine ⟨trivial, exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun _ _ => ?_⟩
          repeat (first
            | exact trivial
            | exact ⟨fits_M_on hbqFit, trivial, fun _ _ => op_fits_finEq hwWin hS.1 ⟨trivial, trivial⟩⟩
            | refine exprFitsW_caseSum_eq trivial (fun _ _ => ?_) (fun _ _ => ?_)))
        (fun _ => compFitsW_ret_of ⟨trivial, trivial⟩)
        fun _ => compFitsW_caseSum_of trivial (fun _ _ => ?_) (fun _ _ => ?_))
    · refine compFitsW_bind_query_of trivial (fun y hy => hE2EAnsV .ki _ y hy) fun kr hkr_e2e => ?_
      have hkr_len := hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
      refine compFitsW_caseSum_of trivial (fun _ _ => compFitsW_ret_of ⟨trivial, trivial⟩) fun _ _ =>
        compFitsW_caseSum_of trivial
          (fun _ _ => compFitsW_bind_sample_of trivial (fun (x : BitVec 256) => by
            change Fits w (BitCodec.encode x).length
            rw [encode_bitVec_length]
            exact fits_of_lt_64 hwWin (by norm_num)) fun _ =>
            compFitsW_ret_of ⟨trivial, trivial, trivial,
              ⟨fits_M_on hbqFit, ⟨trivial, trivial, exprFitsW_bv256LowU32Expr hwWin .v0 _ trivial⟩,
                trivial, by
                  have := hMirBnd.1
                  unfold M_id_on M_on at this
                  show s₀.2.2.1.length + 1 < 2 ^ w
                  omega⟩, trivial⟩)
          (fun _ _ => compFitsW_ret_of ⟨exprFitsW_translateKeyIndRUpExpr hwWin .v2 _ trivial hkr_len, trivial⟩)
    · refine compFitsW_bind_query_of (exprFitsW_translateKeyIndQDownExpr hwWin (.inr .v0) _ trivial)
        (fun y hy => hE2EAnsV .ki _ y hy) fun kr hkr_e2e => ?_
      have hkr_len := hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
      exact compFitsW_ret_of ⟨exprFitsW_translateKeyIndRUpExpr hwWin .v0 _ trivial hkr_len, trivial, trivial,
        exprFitsW_stepBaseMirrorKeygenNonInitExpr b (.snd (.snd .v4))
          (translateKeyIndQDownExpr (.inr .v1)) .v0 _ trivial
          (exprFitsW_translateKeyIndQDownExpr hwWin (.inr .v1) _ trivial) trivial hMirBnd hbqFit⟩
  · refine compFitsW_caseSum_inl trivial rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine compFitsW_caseSum_inr trivial rfl (compFitsW_bind_query_of trivial (fun y hy => hE2EAnsV .ctl _ y hy)
      fun _ _ => compFitsW_caseOpt_of trivial (fun _ => compFitsW_ret_of ⟨trivial, trivial⟩) fun _ _ =>
        compFitsW_caseOpt_of (by
          refine (guardPromoteKeygenExpr_fits_and_hdr b hwWin hS (.snd (.snd .v4)) .v2 _ ?_ ?_ ?_ hbqFit).1
          · exact trivial
          · exact trivial
          · simpa only [Expr.eval, Expr.v4, Env.get] using hDrvBytes)
          (fun _ => compFitsW_ret_of ⟨trivial, trivial⟩) (fun _ _ => compFitsW_ret_of ⟨trivial,
            ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩))
  · refine compFitsW_caseSum_inr trivial rfl
      (compFitsW_ite_of ⟨trivial, hqStartFit⟩ (fun hlt_b => ?_)
        (fun _ => compFitsW_ret_of (exprFitsW_noneSm_pair _ trivial)))
    simp only [Expr.eval, Expr.v0, Env.get] at hlt_b
    have hisqFit : Fits w (min idx (2 ^ (w - 2))) := lt_trans (of_decide_eq_true hlt_b) hqStartFit
    obtain ⟨hdl_c, hij_c⟩ := hSmLen idx sq rfl
    unfold cliAdapterSmDispatchKeygen
    rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · refine compFitsW_caseSum_inl trivial rfl ?_
      unfold cliAdapterTrArmKeygen
      exact compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => compFitsW_ret_of (exprFitsW_noneSm_pair _ trivial))
        fun inst hInst => compFitsW_bind_query_of ⟨trivial, trivial⟩ (fun y hy => hE2EAnsV .tr _ y hy) fun y hy =>
          hSendOpt trivial fun ct hct => ⟨trivial, ⟨trivial, trivial⟩, trivial,
            hInstBytes _ hisqFit inst (by simpa only [Expr.eval, Expr.v1, Expr.v2, Env.get] using hInst),
            hTr _ (some ct) ((e2eAnsPred_tr_iff S ℓ w hw0 A _ (some ct)).1 (hct ▸ hy))⟩
    · refine compFitsW_caseSum_inr trivial rfl (compFitsW_caseSum_inl trivial rfl ?_)
      unfold cliAdapterChArmKeygen
      exact compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => compFitsW_ret_of (exprFitsW_noneSm_pair _ trivial))
        fun inst hInst => compFitsW_bind_query_of ⟨trivial, trivial⟩ (fun y hy => hE2EAnsV .ch _ y hy) fun y hy =>
          hSendOpt trivial fun ct hct => ⟨trivial, ⟨trivial, trivial⟩, trivial,
            hInstBytes _ hisqFit inst (by simpa only [Expr.eval, Expr.v2, Expr.v3, Env.get] using hInst),
            hCh _ (some ct) ((e2eAnsPred_ch_iff S ℓ w hw0 A _ (some ct)).1 (hct ▸ hy))⟩
    · refine compFitsW_caseSum_inr trivial rfl
        (compFitsW_caseSum_inr trivial rfl (compFitsW_caseSum_inl trivial rfl ?_))
      have hc_le : c.length ≤ nIO := by
        have := hdl_c _ c rfl
        omega
      unfold cliAdapterDlArmKeygen
      refine compFitsW_ite_of trivial (fun _ => ?_) (fun _ => by
        cf_dlIj_walk hwWin, hnIOFit, hOpHead, hBlob, hE2EAnsV, fZero, hisqFit)
      refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => compFitsW_ret_of (exprFitsW_noneSm_pair _ trivial))
        fun inst hInst => ?_
      dsimp only [Expr.eval, Expr.v3, Expr.v4, env_get_zero, env_get_succ] at hInst
      have hhdr1B := hInstBytes _ hisqFit inst hInst
      refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => compFitsW_ret_of (exprFitsW_noneSm_pair _ trivial))
        fun origMeta hOrig => ?_
      dsimp only [Expr.eval, Expr.v4, Expr.v5, env_get_zero, env_get_succ] at hOrig
      have hhdr0B := hOrigBytes _ hisqFit origMeta hOrig
      cf_dlIj_walk hwWin, hnIOFit, hOpHead, hBlob, hE2EAnsV, fZero, hisqFit
      exact compFitsW_bind_ret_of trivial (valFitsW_bv hwWin _ (by decide))
        (compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapPreKeyWire hOpHead hBlob hℓ
          (by exact ⟨trivial, trivial, trivial⟩) hhdr0B (by
            dsimp only [Expr.eval, Expr.rename, Expr.v0, Function.comp_apply, env_get_zero, env_get_succ]
            omega)⟩
          (fun y hy => hE2EAnsV .dl _ y hy) fun _ _ => compFitsW_ret_of
            (exprFitsW_someRr_pair _ _ trivial
              (exprFitsW_caseOpt_eq trivial trivial fun _ _ =>
                exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun _ _ =>
                  ⟨⟨trivial, trivial, ⟨⟨trivial, trivial,
                    exprFitsW_ite_eq trivial (fun _ => trivial) (fun _ => trivial),
                    trivial⟩, trivial⟩⟩, trivial⟩)))
    · refine compFitsW_caseSum_inr trivial rfl (compFitsW_caseSum_inr trivial rfl
        (compFitsW_caseSum_inr trivial rfl (compFitsW_caseSum_inl trivial rfl ?_)))
      have hc_le : c.length ≤ nIO := by
        have := hij_c _ c rfl
        omega
      have hCapIte : ∀ {Γ' t} {ρ' : Env Γ'} {cE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' (B 32)}
          {optE : Expr _ Γ' (.opt (B 32))} {tE fE : Comp _ _ Γ' t},
          (cE.eval ρ').length ≤ nIO → (∀ inner, optE.eval ρ' = some inner → inner.length ≤ nIO) →
          exprFitsW w (e2eEnc ℓ) cE ρ' → exprFitsW w (e2eEnc ℓ) optE ρ' →
          compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w hw0 A) tE ρ' →
          compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w hw0 A) fE ρ' →
          compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w hw0 A)
            (.ite (.and (capOkBytesExpr cE)
              (adapterPureOp .checkShortCiphertext (.pair cE optE))) tE fE) ρ' :=
        fun hc hi hcf hof ht hf => compFitsW_ite_of ⟨⟨fits_of_lt_64 hwWin (by
            unfold stdinCapBytes
            norm_num),
          op_fits_bytesLen hOpHead hwWin hnIOFit hcf hc⟩,
          op_fits_checkShortCiphertext hOpHead ⟨hcf, hof⟩ hc hi⟩ (fun _ => ht) (fun _ => hf)
      unfold cliAdapterIjArmKeygen
      cf_dlIj_walk hwWin, hnIOFit, hOpHead, hBlob, hE2EAnsV, fZero, hisqFit
      all_goals
        refine hCapIte (by
          dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]
          omega) (fun _ h => by
            have := congrArg (Option.elim · 0 List.length) h
            dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ, Option.elim] at this
            omega) (by exact trivial) (by exact trivial) ?_ (by
            cf_dlIj_walk hwWin, hnIOFit, hOpHead, hBlob, hE2EAnsV, fZero, hisqFit)
      · refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => compFitsW_ret_of (exprFitsW_noneSm_pair _ trivial))
          fun inst hInst => ?_
        dsimp only [Expr.eval, Expr.v5, Expr.v6, env_get_zero, env_get_succ] at hInst
        have hhdr1B := hInstBytes _ hisqFit inst hInst
        cf_dlIj_walk hwWin, hnIOFit, hOpHead, hBlob, hE2EAnsV, fZero, hisqFit
      · cf_dlIj_walk hwWin, hnIOFit, hOpHead, hBlob, hE2EAnsV, fZero, hisqFit
      · cf_dlIj_walk hwWin, hnIOFit, hOpHead, hBlob, hE2EAnsV, fZero, hisqFit
    · refine compFitsW_caseSum_inr trivial rfl (compFitsW_caseSum_inr trivial rfl
        (compFitsW_caseSum_inr trivial rfl (compFitsW_caseSum_inr trivial rfl ?_)))
      unfold adapterCrArm
      refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => compFitsW_ret_of (exprFitsW_noneSm_pair _ trivial))
        fun inst hInst => ?_
      simp only [Expr.eval, Expr.v4, Expr.v5, Env.get] at hInst
      refine compFitsW_bind_query_of ⟨trivial, trivial⟩ (fun y hy => hE2EAnsV .cr _ y hy) fun y hy =>
        compFitsW_caseOpt_of trivial (fun _ => compFitsW_ret_of (exprFitsW_noneSm_pair _ trivial)) fun gSt hgSt => by
          simp only [Expr.eval, Expr.v0, Env.get] at hgSt
          subst hgSt
          have hg_bits := hCr _ (some gSt) ((e2eAnsPred_cr_iff S ℓ w hw0 A _ (some gSt)).1 hy)
          change (true :: BitCodec.encode gSt).length ≤ _ at hg_bits
          rw [List.length_cons] at hg_bits
          exact compFitsW_ret_of ⟨⟨trivial, trivial, op_fits_encodeSessionRecord hOpHead hwWin hℓ ⟨trivial, trivial⟩
            (hInstBytes _ hisqFit inst hInst) (by
              change (BitCodec.encode gSt).length ≤ 18 * ℓ + 2 ^ 26
              omega)⟩, trivial⟩

theorem hop1Keygen_compFitsW_handle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), m < b.q_total + qStart + qDR →
      Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) := by
  intro _ s gq _ hReach hlen
  obtain ⟨_, hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩ := hReach
  change compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
    (Env.cons (t := hop1KeygenSatStateTy S ℓ) s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))
  rw [pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin), rho_handle_keygen_state_eq_mapEnv S ℓ w s gq]
  exact (compFitsW_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).2
    (compFitsW_e2e_handleKeygen S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA _ hMirBnd hDrvBytes hInstBytes
      hOrigBytes hlen)

end CompFitsDlIj

theorem hop1KeygenReach_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w qTot : ℕ)
    (hwWin : RAMWordWindow w) (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil)),
      Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) qTot v.2 := by
  intro v hv
  rw [pSatKeygen_init_eq_fullLiftC S ℓ b qStart w (hwPos hwWin), rho_init_eq_mapEnv ℓ] at hv
  obtain ⟨y, hy, hv_eq⟩ := (gsupp_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 (.cons () .nil) v).1 hv
  have hy_eq : y = ((), ((fun _ => none), ((fun _ => false), ([], ([], ([], ([], (fun _ => none)))))))) :=
    (mem_gsupp_pure_iff _ _).1 hy
  have hv2 : ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) v.2 = y.2 :=
    (congrArg (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ)) (congrArg Prod.snd hv_eq)).trans
      (ofAtomicVal_toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) y.2)
  have hFit0 : Fits w 0 := fits_of_lt_64 hwWin (by norm_num)
  refine (hop1KeygenReachState_iff_e2e S ℓ b w v.2).2 ?_
  dsimp only
  rw [hv2, hy_eq]
  exact ⟨⟨fun _ _ => trivial, fun _ _ => trivial, ⟨hFit0, (fun _ h => nomatch h)⟩,
    ⟨hFit0, (fun _ h => nomatch h)⟩, ⟨hFit0, (fun _ h => nomatch h)⟩, ⟨hFit0, (fun _ h => nomatch h)⟩,
    fun _ _ => trivial⟩, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
    (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

section WireEvalIrred
attribute [local irreducible] wireEval gsupp

private abbrev ReachInv4 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (s : (cliAdapterKeygenStateTy S ℓ).denote) : Prop :=
  DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2 ∧
  DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2 ∧
  InstTblBytesBounded w (ℓ := ℓ) s.1 ∧
  OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2

private theorem tbl_set_preserves {α : Type} {P : α → Prop} {w : ℕ}
    {m : ℕ → Option α} (hm : ∀ j, Fits w j → ∀ v, m j = some v → P v)
    {idx : ℕ} {v₀ : α} (hv₀ : P v₀) :
    ∀ j, Fits w j → ∀ v, (if j = idx then some v₀ else m j) = some v → P v := fun j hj v hset => by
  split_ifs at hset with hji
  · exact Option.some.inj hset ▸ hv₀
  · exact hm j hj v hset

private theorem gsupp_wireEval_ret_snd {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    {e₁ : Expr O Γ t₁} {e₂ : Expr O Γ t₂} {ρ : Env Γ} {P : t₂.denote → Prop} (h : P (e₂.eval ρ)) :
    ∀ y ∈ gsupp I A (wireEval (.ret (.pair e₁ e₂)) ρ), P y.2 :=
  gsupp_wireEval_ret (t := .prod t₁ t₂) (P := fun y => P y.2) h

section RetStateUpd
variable {S : Setup} {ℓ : ℕ} {b : QueryBudget} {w : ℕ} {ι : Type} {T : OracleSpec ι}
  {I : Iface (e2eSig ℓ) T} {A : AnsPred I} {Γ : List (Ty (e2eSig ℓ))} {t₁ : Ty (e2eSig ℓ)}

private theorem gsupp_wireEval_ret_alice
    {e₁ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (.opt recvResultT :: Γ) t₁}
    {σVar : Var (.opt recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ)} {idxVar : Var (.opt recvResultT :: Γ) .nat}
    {ρ : Env (.opt recvResultT :: Γ)} {s₀ : (cliAdapterKeygenStateTy S ℓ).denote}
    (hUnch : ReachInv4 S ℓ b w s₀) (hσ : ρ.get σVar = s₀) :
    ∀ y ∈ gsupp I A (wireEval (.ret (.pair e₁
      (cliAliceUpdateStateKeygenExpr (decT := x25519DecT) (encT := x25519EncT) σVar idxVar))) ρ),
      ReachInv4 S ℓ b w y.2 := by
  refine gsupp_wireEval_ret_snd ?_
  cases ρ with
  | cons rr ρ' =>
    dsimp only [cliAliceUpdateStateKeygenExpr, Expr.eval, Expr.v0, env_get_zero, env_get_succ]
    rcases rr with _ | (_ | _)
    all_goals simpa only [hσ] using hUnch

private theorem gsupp_wireEval_ret_bob
    {e₁ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (.opt recvResultT :: Γ) t₁}
    {σVar : Var (.opt recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ)}
    {idxVar : Var (.opt recvResultT :: Γ) .nat}
    {instVar : Var (.opt recvResultT :: Γ) (adapterInstMetaT (ℓ := ℓ))}
    {mRegVar : Var (.opt recvResultT :: Γ) U32}
    {ρ : Env (.opt recvResultT :: Γ)} {s₀ : (cliAdapterKeygenStateTy S ℓ).denote}
    {inst : (adapterInstMetaT (ℓ := ℓ)).denote}
    (hUnch : ReachInv4 S ℓ b w s₀) (hhdr1B : HdrBytesBounded 15000 inst.1.2.2.2)
    (hσ : ρ.get σVar = s₀) (hInst : ρ.get instVar = inst) :
    ∀ y ∈ gsupp I A (wireEval (.ret (.pair e₁
      (cliBobUpdateStateKeygenExpr (decT := x25519DecT) (encT := x25519EncT) σVar idxVar instVar mRegVar))) ρ),
      ReachInv4 S ℓ b w y.2 := by
  refine gsupp_wireEval_ret_snd ?_
  cases ρ with
  | cons rr ρ' =>
    dsimp only [cliBobUpdateStateKeygenExpr, Expr.eval, Expr.v0, env_get_zero, env_get_succ]
    rcases rr with _ | (_ | _)
    · simpa only [hσ] using hUnch
    · simpa only [hσ] using hUnch
    · dsimp only
      rw [hσ]
      exact ⟨hUnch.1, hUnch.2.1, tbl_set_preserves hUnch.2.2.1 (hInst.symm ▸ hhdr1B), hUnch.2.2.2⟩

end RetStateUpd

local macro "reach_walk" hUnch:term : tactic =>
  `(tactic| repeat' (first
    | with_reducible refine gsupp_wireEval_ite (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine gsupp_wireEval_caseOpt (fun _ => ?_) (fun _ _ => ?_)
    | (with_reducible refine gsupp_wireEval_bind_ret ?_
       refine gsupp_wireEval_bind_query (fun _ _ => gsupp_wireEval_ret_alice $hUnch rfl))
    | refine gsupp_wireEval_bind_query (fun _ _ => ?_)
    | (with_reducible refine gsupp_wireEval_ret_snd ?_
       exact $hUnch)))

private theorem reach_inv_kiCtl_kg (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hKiA : ∀ x y, A (.inl (.inr (.inr .ki))) x y →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) (gqL : SignalPqxdh.KeyIndQuery S ⊕ BHDRCtlQuery S)
    (hKiBnd : ∀ q_ki, gqL = .inl q_ki →
      (∀ u i bnd, keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) → BundleBytesBounded (2 ^ (w - 20)) bnd) ∧
      (∀ u i bnd, keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) → BundleBytesBounded (2 ^ (w - 20)) bnd))
    (hbqFit : b.q_total + 1 < 2 ^ w) (hUnch : ReachInv4 S ℓ b w s₀) :
    ∀ y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT)
        (.cons (gqL.elim (fun q => .inl (keyIndQenc q)) (fun cq => .inr (sidV (bhCtlUnStart cq))))
          (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w (.inl gqL))) .nil)))),
    ReachInv4 S ℓ b w y.2 := by
  let hw0 := hwPos hwWin
  have ⟨hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩ := hUnch
  unfold cliAdapterKiOrCtlArmHop1Keygen
  rcases gqL with q_ki | cq
  · dsimp only [Sum.elim]
    refine gsupp_wireEval_caseSum_inl rfl ?_
    obtain ⟨hkq1, hkq2⟩ := hKiBnd q_ki rfl
    refine gsupp_wireEval_ite (fun _ => gsupp_wireEval_bind_query (fun _ _ => gsupp_wireEval_ret hUnch)) fun _ =>
      gsupp_wireEval_ite (fun _ => gsupp_wireEval_ret hUnch) fun _ =>
        gsupp_wireEval_caseSum (fun u _ => ?_) (fun kqRest hkq_inr => ?_)
    · refine gsupp_wireEval_bind_query fun kr hkr_e2e => ?_
      have hkr_len := hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
      refine gsupp_wireEval_caseSum (fun _ _ => gsupp_wireEval_ret hUnch) fun r1 hr1 =>
        gsupp_wireEval_caseSum (fun iks hiks => ?_) (fun _ _ => gsupp_wireEval_ret hUnch)
      simp only [Expr.eval, Expr.v0, Env.get] at hr1 hiks
      have hik_le := (keyIndRdec_bytes_le_15000_keygen kr hkr_len).1 iks.1 iks.2 (by rw [hr1, hiks])
      refine gsupp_wireEval_bind_sample fun _ => gsupp_wireEval_ret ?_
      refine ⟨⟨List.length_take_le _ _, hMirBnd.2.1, hMirBnd.2.2.1, hMirBnd.2.2.2⟩,
        ⟨fun e he => ?_, hDrvBytes.2.1, hDrvBytes.2.2.1, hDrvBytes.2.2.2⟩, hInstBytes, hOrigBytes⟩
      dsimp only [Expr.eval, Expr.v0, Expr.v1] at he
      rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | h0
      · exact hik_le
      · exact hDrvBytes.1 e h0
    · simp only [Expr.eval, Expr.v0, Env.get] at hkq_inr
      refine gsupp_wireEval_bind_query fun kr hkr_e2e => gsupp_wireEval_ret ?_
      have hkr_len := hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
      have hShiftBnd := translateKeyIndQDownExpr_preserves_sendBundles (K := 2 ^ (w - 20)) (.inr .v1)
        (.cons kr (.cons kqRest (.cons (keyIndQenc q_ki) (.cons (t := .sum (keyIndQT S) (sidT S))
          (.inl (keyIndQenc q_ki)) (.cons s₀
            (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w (.inl (.inl q_ki)))) .nil))))))
        (fun u i bnd h => hkq1 u i bnd (hkq_inr.trans (by simpa only [Expr.eval, Expr.v1, Env.get] using h)))
        (fun u i bnd h => hkq2 u i bnd (hkq_inr.trans (by simpa only [Expr.eval, Expr.v1, Env.get] using h)))
      obtain ⟨hM', hB', hO'⟩ := stepBaseMirrorKeygenNonInitExpr_preserves_reach b
        (.snd (.snd .v4)) (translateKeyIndQDownExpr (.inr .v1)) .v0 _
        (by simpa only [Expr.eval, Expr.v4, Env.get] using hMirBnd)
        (by simpa only [Expr.eval, Expr.v4, Env.get] using hDrvBytes)
        hShiftBnd.1 hShiftBnd.2 hkr_len
      refine ⟨hM', hB', hInstBytes, ?_⟩
      change OrigInstTblBytesBounded w (ℓ := ℓ) ((stepBaseMirrorKeygenNonInitExpr S b (.snd (.snd .v4))
        (translateKeyIndQDownExpr (.inr .v1)) .v0).eval _).2.2.2.2
      rw [hO']
      exact hOrigBytes
  · cases cq with
    | startDR sid =>
      dsimp only [Sum.elim]
      refine gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_bind_query fun rCtl _ =>
        gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret hUnch) fun idx _ =>
          gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret hUnch) fun res hgp => gsupp_wireEval_ret ?_)
      obtain ⟨hmeta1Hdr, horigHdr⟩ := (guardPromoteKeygenExpr_fits_and_hdr b hwWin hS (.snd (.snd .v4)) .v2 _
        (by exact trivial) (by exact trivial) (by simpa only [Expr.eval, Expr.v4, Env.get] using hDrvBytes)
        hbqFit).2 res hgp
      exact ⟨hMirBnd, hDrvBytes, tbl_set_preserves hInstBytes hmeta1Hdr, tbl_set_preserves hOrigBytes horigHdr⟩

private theorem reach_inv_e2e_handleKeygen (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hKiA : ∀ x y, A (.inl (.inr (.inr .ki))) x y →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain)
    (hKiBnd : ∀ q_ki, gq = .inl (.inl q_ki) →
      (∀ u i bnd, keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) → BundleBytesBounded (2 ^ (w - 20)) bnd) ∧
      (∀ u i bnd, keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) → BundleBytesBounded (2 ^ (w - 20)) bnd))
    (hqStartFit : Fits w qStart) (hbqFit : b.q_total + 1 < 2 ^ w)
    (hUnch : ReachInv4 S ℓ b w s₀) :
    ∀ y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))),
    ReachInv4 S ℓ b w y.2 := by
  unfold cliAdapterHop1KeygenHandle
  rcases gq with gqL | ⟨idx, sq⟩
  · exact gsupp_wireEval_caseSum_inl
      (x := gqL.elim (fun q => .inl (keyIndQenc q)) (fun cq => .inr (sidV (bhCtlUnStart cq))))
      (by
        cases gqL
        all_goals rfl)
      (reach_inv_kiCtl_kg S ℓ b w hwWin hS hKiA s₀ gqL (fun q h => hKiBnd q (congrArg Sum.inl h)) hbqFit hUnch)
  · refine gsupp_wireEval_caseSum_inr rfl (gsupp_wireEval_ite (fun hlt_b => ?_) (fun _ => gsupp_wireEval_ret hUnch))
    simp only [Expr.eval, Expr.v0, Env.get] at hlt_b
    have hisqFit : Fits w (min idx (2 ^ (w - 2))) := lt_trans (of_decide_eq_true hlt_b) hqStartFit
    unfold cliAdapterSmDispatchKeygen
    refine gsupp_wireEval_caseSum (fun _ _ => ?_) fun _ _ =>
      gsupp_wireEval_caseSum (fun _ _ => ?_) fun _ _ =>
        gsupp_wireEval_caseSum (fun _ _ => ?_) fun _ _ =>
          gsupp_wireEval_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
    · unfold cliAdapterTrArmKeygen
      reach_walk hUnch
    · unfold cliAdapterChArmKeygen
      reach_walk hUnch
    · unfold cliAdapterDlArmKeygen
      refine gsupp_wireEval_ite (fun _ => ?_) (fun _ => by reach_walk hUnch)
      refine gsupp_wireEval_caseOpt (fun _ => gsupp_wireEval_ret hUnch) fun inst hInst => ?_
      simp only [Expr.eval, Expr.v3, Expr.v4, Env.get] at hInst
      have hhdr1B := hUnch.2.2.1 _ hisqFit inst hInst
      repeat' (first
        | with_reducible refine gsupp_wireEval_ite (fun _ => ?_) (fun _ => ?_)
        | with_reducible refine gsupp_wireEval_caseOpt (fun _ => ?_) (fun _ _ => ?_)
        | (with_reducible refine gsupp_wireEval_bind_ret (gsupp_wireEval_bind_ret ?_)
           exact gsupp_wireEval_bind_query fun _ _ => gsupp_wireEval_ret_bob hUnch hhdr1B rfl rfl)
        | refine gsupp_wireEval_bind_query (fun _ _ => ?_)
        | (with_reducible refine gsupp_wireEval_ret_snd ?_
           exact hUnch))
    · unfold cliAdapterIjArmKeygen
      reach_walk hUnch
    · unfold adapterCrArm
      reach_walk hUnch

theorem hop1KeygenReach_step (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) :
    ∀ m s, m < b.q_total + qStart + qDR →
      Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) (m + 1) s →
      ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
            (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) m v.2 := by
  let hw0 := hwPos hwWin
  obtain ⟨_, hnIOFit, hqTotFit, hn_le_nIO, _, hnIO_sub20, _, _⟩ := hop1WidthCore_bounds hwWin hWC
  have hbqFit : b.q_total + 1 < 2 ^ w := by omega
  have hqStartFit : Fits w qStart := by
    show qStart < 2 ^ w
    omega
  intro _ s _ hReach gq hlen v hv
  obtain ⟨hsFitE2E, hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩ := (hop1KeygenReachState_iff_e2e S ℓ b w s).1 hReach
  have hcf_e2e := compFitsW_e2e_handleKeygen S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA _ hMirBnd hDrvBytes
    hInstBytes hOrigBytes hlen
  obtain ⟨hqFitE2E, hKiBnd, _⟩ := qenc_clampSatGq_props hwWin hℓ (lt_of_le_of_lt hn_le_nIO hnIOFit)
    (le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)) gq hlen
  change v ∈ gsupp (adapterCompileIfaceR S ℓ w hw0) A
    (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle
      (Env.cons (t := hop1KeygenSatStateTy S ℓ) s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) at hv
  rw [pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w hw0, rho_handle_keygen_state_eq_mapEnv S ℓ w s gq] at hv
  obtain ⟨y, hy, hv_eq⟩ := (gsupp_fullLiftC_samp_iff S ℓ w hw0 A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _ v).1 hv
  have hyFitE2E := compFitsW_gsupp_valFitsW_samp (w := w) (enc := e2eEnc ℓ) (A := e2eAnsPred S ℓ w hw0 A)
    _ (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
      (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))
    ⟨hsFitE2E, hqFitE2E, trivial⟩ hcf_e2e y hy
  have hv2 : ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) v.2 = y.2 :=
    (congrArg (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ)) (congrArg Prod.snd hv_eq)).trans
      (ofAtomicVal_toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) y.2)
  refine (hop1KeygenReachState_iff_e2e S ℓ b w v.2).2 ?_
  dsimp only
  rw [hv2]
  exact ⟨hyFitE2E.2, reach_inv_e2e_handleKeygen S ℓ b qStart w hwWin hS hA.1 _ gq hKiBnd
    hqStartFit hbqFit ⟨hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩ y hy⟩

end WireEvalIrred

end ReachAndFits

end Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach
