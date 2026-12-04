/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LiftReExprSOK  -- proof-setup: allow-public-import LiftOpHooks, mkFig8CapHooks, aExprL, aWorkL, and liftReE_sound appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import liftReE_pair and liftBaseSamp_ok appear in exported proofs/signatures
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import hybSessStTy, saltSlotStAtomTy, routerStTy, initRouterStExpr, ensureSessInit, and liftFsExpr appear in exported signatures
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Native.SessLay

/-!
# SR-10 Multi-FS Router Macro Certificates, State Invariants, and Regime A/B Budgets (`RouterMacroCerts`)

**Not trusted.** Purely additive building blocks over `LiftReExprSOK` and `RouterSubstExt`
(crediting AR's 3-field `HybStInv` invariant design in `OuterDFReachWFRouter.lean`, upgraded here
to handle non-deterministic tabled-op answer predicates via `Sat (aEnc ℓ Pt)` and
query-counter-indexed `Shp` bounds with blob cap `K` independent of `n`):

1. **`ofCaps K L N`**: 3-parameter uniform shape decoupling blob bit-length (`K`, e.g. `capPrim`),
   list-length ceiling (`L`, e.g. `u`), and natural-number ceiling (`N`, e.g. `u * (maxSkip + 1)`).
2. **`FsMultiRouterBudget w K u ℓ qR j`**: parametric word-fit hypothesis with explicit **`≥ 4×`
   slack** plus **machine-checked satisfiability witnesses** at:
   - **Regime A:** `w = 64`, `n = 2^20` (`ℓ < 10^6`, `K = 18 * ℓ + 2^23`, `u, qR ≤ 2^20`).
   - **Regime B:** `w = 192`, `n = 2^130` (both `ℓ < 10^6` and wide `ℓ ≤ 2^130`, `K ≤ 2^140`).
3. **Router State Invariants**: `HybSessInv`, `SaltSlotInv`, `SlotSessInv`, and `RouterStInv`,
   monotone in `(K, u)` (`mono`) with initialization witness `RouterStInv.init`.
4. **Generic `liftReE` Composition Rules**: `liftReE_renameM` and `liftReE_letE` (so compiled
   `compilePureExpr M (.op o a)` sites compose cleanly without unfolding `aead*Expr` inside
   callers).
5. **Per-Macro `SessOK` Certificates**: `hybOpMacro` & `swOpMacro` atomic expressions
   (`lPubOfExpr`, `mapRrWithPubExpr`, `chainGenExpr`, `lIdsExpr`, `lHeaderExpr`, `fitPlainExpr`,
   `eqPlainExpr`, `eqSaltExpr`, `saltOfSlotAdExpr`, `eqFig8PubAdExpr`, `eqSlotAdExpr`,
   `eqWireSaltCtExpr`, `eqWireSignalHdrExpr`, `signalEncodeSerOnlyExpr`, `aeadKEncExpr`,
   `aeadKDecExpr`, `aeadREncExpr`, `aeadRDecExpr`, `initHybSessStExpr`).
6. **Sampler & Init Subroutines**: `sampleU64Comp`, `sampleMsgKeyComp`, `sampleIdealComp`,
   `initRealSessComp`, `initSlotSessComp`, and `ensureSessInit`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort AtomicSymOp AtomicUnifBase BV128 BV256
  Comp Env Expr Iface Ops Sig Ty UniformSamplerTag Var atomicBaseSamplers atomicFig8Ops
  atomicFsOps atomicGroupOps atomicPtEncOps atomicPureOps atomicSessionOps atomicSig
  atomicSymOps coinOnlyBaseIface derivedMsgKeysT fig8PubAdT fsaeadHeaderIface lctT lpubT PlainT
  slotAdT U64 wireSaltCtT wireSignalHdrT)

namespace Computational.Proofs.WordRAM.Session.RouterMacroCerts

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr eqFig8PubAdExpr eqPlainExpr eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr
  eqWireSignalHdrExpr exprWkTop1 fitPlainExpr idKeyLitExpr lHeaderExpr lIdsExpr lPubOfExpr opPtEncPk
  opPure opSym pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (emptySaltSlotAtomExpr ensureSessInit
  hybSessStTy initHybSessStExpr initRealSessComp initRouterStExpr initSlotSessComp liftBaseSamp
  liftFsCoinComp liftFsExpr mapRrWithPubExpr realEntryTy renEmpty renId1 routerStTy
  saltSlotStAtomTy slotEntryTy slotSessStTy)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genOpHooks lenCap ofB overrideHooks)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_ret_of_qFree liftReX
  SessOK.liftRe_bind SessOK.liftRe_caseOpt SessOK.liftRe_ret SessOK.liftRe_sample_bool)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_iter_any
  SessOK.liftRe_renameM SessOK.liftRe_sample_bv128 SessOK.liftRe_sample_bv256)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (LiftOpHooks aExprL aWorkL exprFig8QFree
  liftReE_sound liftReE_sound_le mkFig8CapHooks mkFig8OpHooks)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length isSessPureOverride
  ofCapAndNat sessCap sessPureHooks sessPureShp)

/-! ## 1. Decoupled 3-Parameter Shape `ofCaps` (`K`, `L`, `N`) -/

section Shapes

/-- Uniform value shape decoupling base blob bit-length cap `K` (blocks `K + 2`, bits `K`),
list-length ceiling `L`, and natural-number ceiling `N`. Keeps `K` independent of the security/time
parameter `n` while permitting large list/nat counters up to `2^w - 1`. -/
@[expose] def ofCaps {ℓ : ℕ} {Pt : Type} (K L N : ℕ) : (t : Ty (atomicSig ℓ Pt)) → Shp t
  | .base _ => ((K + 2 : ℕ), K)
  | .unit => ()
  | .bool => ()
  | .nat => N
  | .opt t => ofCaps K L N t
  | .prod t u => (ofCaps K L N t, ofCaps K L N u)
  | .sum t u => (ofCaps K L N t, ofCaps K L N u)
  | .list t => (L, ofCaps K L N t)
  | .tbl t => ofCaps K L N t

theorem ofCaps_le {ℓ : ℕ} {Pt : Type} {K₁ K₂ L₁ L₂ N₁ N₂ : ℕ}
    (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂) (hN : N₁ ≤ N₂) :
    ∀ t : Ty (atomicSig ℓ Pt), Shp.Le t (ofCaps K₁ L₁ N₁ t) (ofCaps K₂ L₂ N₂ t)
  | .base _ => ⟨Nat.add_le_add_right hK 2, hK⟩
  | .unit | .bool => trivial
  | .nat => hN
  | .opt t | .tbl t => ofCaps_le hK hL hN t
  | .prod t u | .sum t u => ⟨ofCaps_le hK hL hN t, ofCaps_le hK hL hN u⟩
  | .list t => ⟨hL, ofCaps_le hK hL hN t⟩

theorem caps_ofCaps {ℓ w K L N : ℕ} {Pt : Type}
    (hK : Fits w K) (hL : Fits w L) (hN : Fits w N) :
    ∀ t : Ty (atomicSig ℓ Pt), Caps w t (ofCaps K L N t)
  | .base _ => hK
  | .unit | .bool => trivial
  | .nat => hN
  | .opt t | .tbl t => caps_ofCaps hK hL hN t
  | .prod t u | .sum t u => ⟨caps_ofCaps hK hL hN t, caps_ofCaps hK hL hN u⟩
  | .list t => ⟨hL, caps_ofCaps hK hL hN t⟩

/-- Greatest `w`-bit unsigned natural (`2^w - 1`). Matches any adversary-supplied `.nat` under
`ValFitsW w enc .nat`. -/
@[expose] def maxWNat (w : ℕ) : ℕ := 2 ^ w - 1

theorem fits_maxWNat {w : ℕ} (_hw : 0 < w) : Fits w (maxWNat w) := by
  unfold Fits maxWNat
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  omega

theorem le_maxWNat_of_fits {w n : ℕ} (h : Fits w n) : n ≤ maxWNat w := by
  unfold Fits at h; unfold maxWNat; omega

theorem sat_bv256 {ℓ K : ℕ} {Pt : Type} [BitCodec Pt] (hK : 256 ≤ K) (v : BitVec 256) :
    Sat (aEnc ℓ Pt) BV256 (K + 2, K) v := by
  refine ⟨?_, ?_⟩
  · change 1 ≤ K + 2; omega
  · change (BitCodec.encode v).length ≤ K
    rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bitvec_len 256 v]
    exact hK

theorem sat_bv128 {ℓ K : ℕ} {Pt : Type} [BitCodec Pt] (hK : 128 ≤ K) (v : BitVec 128) :
    Sat (aEnc ℓ Pt) BV128 (K + 2, K) v := by
  refine ⟨?_, ?_⟩
  · change 1 ≤ K + 2; omega
  · change (BitCodec.encode v).length ≤ K
    rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bitvec_len 128 v]
    exact hK

theorem sat_u8 {ℓ K : ℕ} {Pt : Type} [BitCodec Pt] (hK : 8 ≤ K) (v : BitVec 8) :
    Sat (aEnc ℓ Pt) ReductionDsl.U8 (K + 2, K) v := by
  refine ⟨by change 1 ≤ K + 2; omega, ?_⟩
  change (BitCodec.encode v).length ≤ K
  rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bitvec_len 8 v]; exact hK

theorem sat_u32 {ℓ K : ℕ} {Pt : Type} [BitCodec Pt] (hK : 32 ≤ K) (v : BitVec 32) :
    Sat (aEnc ℓ Pt) ReductionDsl.U32 (K + 2, K) v := by
  refine ⟨by change 1 ≤ K + 2; omega, ?_⟩
  change (BitCodec.encode v).length ≤ K
  rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bitvec_len 32 v]; exact hK

theorem sat_u64 {ℓ K : ℕ} {Pt : Type} [BitCodec Pt] (hK : 64 ≤ K) (v : BitVec 64) :
    Sat (aEnc ℓ Pt) U64 (K + 2, K) v := by
  refine ⟨by change 1 ≤ K + 2; omega, ?_⟩
  change (BitCodec.encode v).length ≤ K
  rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bitvec_len 64 v]; exact hK

theorem sat_pk {ℓ K : ℕ} {Pt : Type} [BitCodec Pt] (hK : 256 ≤ K)
    (v : CryptoGames.LibsignalSession.PublicKey) :
    Sat (aEnc ℓ Pt) ReductionDsl.PK (K + 2, K) v := by
  refine ⟨by change 2 ≤ K + 2; omega, ?_⟩
  change (BitCodec.encode v.bytes).length ≤ K
  rw [Computational.Proofs.WordRAM.Native.SessLay.vector_bv8_length]; omega

theorem sat_idKey {ℓ K : ℕ} {Pt : Type} [BitCodec Pt] (hK : 256 ≤ K)
    (v : IdentityKey) :
    Sat (aEnc ℓ Pt) ReductionDsl.IdKey (K + 2, K) v := by
  refine ⟨by change 2 ≤ K + 2; omega, ?_⟩
  change (BitCodec.encode v.publicKey.bytes).length ≤ K
  rw [Computational.Proofs.WordRAM.Native.SessLay.vector_bv8_length]; omega

theorem sat_plain {ℓ K : ℕ} {Pt : Type} [BitCodec Pt] (hK : 8 * ℓ ≤ K)
    (v : PlainT (ℓ := ℓ) (Pt := Pt) |>.denote) :
    Sat (aEnc ℓ Pt) PlainT (K + 2, K) v := by
  refine ⟨by change ℓ / 32 + 1 ≤ K + 2; omega, ?_⟩
  change (BitCodec.encode v).length ≤ K
  rw [Computational.Proofs.WordRAM.Native.SessLay.vector_bv8_length]; exact hK

theorem bits_maxWNat {w : ℕ} (hw : 0 < w) : ReductionDsl.bits (maxWNat w) ≤ w := by
  unfold ReductionDsl.bits maxWNat
  by_cases h0 : 2 ^ w - 1 = 0
  · rw [h0]; simp; omega
  · have hlt : 2 ^ w - 1 < 2 ^ w := by have : 1 ≤ 2 ^ w := Nat.one_le_two_pow; omega
    have hlog : Nat.log 2 (2 ^ w - 1) < w := by
      by_contra hge
      have hge' : w ≤ Nat.log 2 (2 ^ w - 1) := by omega
      have h1 : 2 ^ w ≤ 2 ^ Nat.log 2 (2 ^ w - 1) := Nat.pow_le_pow_right (by decide) hge'
      have h2 : 2 ^ Nat.log 2 (2 ^ w - 1) ≤ 2 ^ w - 1 := Nat.pow_log_le_self 2 h0
      omega
    omega

theorem pow2_ge_mul_sq {w : ℕ} (hw : 64 ≤ w) :
    256 * (w + 64) * (w + 64) < 2 ^ w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq : (k + 1 + 64) * (k + 1 + 64) ≤ 2 * ((k + 64) * (k + 64)) := by nlinarith
    nlinarith

theorem bits_mul32_le {n : ℕ} (hn : 16 ≤ n) :
    ReductionDsl.bits (32 * (n + 2)) ≤ n := by
  unfold ReductionDsl.bits
  have hlt : 32 * (n + 2) < 2 ^ (n - 1) := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk1, Nat.pow_succ]
      omega
  have hne : 32 * (n + 2) ≠ 0 := by omega
  have hlog : Nat.log 2 (32 * (n + 2)) < n - 1 := by
    by_contra hge
    have hge' : n - 1 ≤ Nat.log 2 (32 * (n + 2)) := by omega
    have h1 : 2 ^ (n - 1) ≤ 2 ^ Nat.log 2 (32 * (n + 2)) := Nat.pow_le_pow_right (by decide) hge'
    have h2 : 2 ^ Nat.log 2 (32 * (n + 2)) ≤ 32 * (n + 2) := Nat.pow_log_le_self 2 hne
    omega
  omega

theorem fits_opIo_of_w {w : ℕ} (hw : 64 ≤ w) {c : ℕ} (hc : c ≤ w + 64) :
    Fits w (opFitsK * w * c) := by
  show 16 * w * c < 2 ^ w
  have hq := pow2_ge_mul_sq hw
  have h1 : 16 * w * c ≤ 16 * (w + 64) * (w + 64) := by nlinarith
  nlinarith

end Shapes

/-! ## 2. Parametric Word Budget & Machine-Checked Regime A/B Witnesses (≥4× Slack) -/

section Budget

/-- Joint word-size and numeric slack predicate for the multi-session FS-AEAD router
`routerQueryMacro` at step counter `u`, word width `w`, tabled-answer bit cap `K`,
message-length parameter `ℓ`, query budget `qR`, and target session index `j`.

All inequalities include at least **4× slack** (`4 * ... < 2 ^ w`). -/
@[expose] def FsMultiRouterBudget (w K u ℓ qR j : ℕ) : Prop :=
  64 ≤ w ∧
  9 * ℓ + 4096 ≤ K ∧
  4 * (768 * (K + ℓ) + 16 * w * (8 * K + ℓ + 4096)) < 2 ^ w ∧
  4 * ((u + 1) * (maxForwardJumps + 1) + 2 * qR + 8) < 2 ^ w ∧
  Fits w j

theorem FsMultiRouterBudget.fits_cap {w K u ℓ qR j : ℕ}
    (h : FsMultiRouterBudget w K u ℓ qR j) : Fits w K := by
  rcases h with ⟨_, _, h3, _, _⟩
  show K < 2 ^ w; omega

theorem FsMultiRouterBudget.fits_nat {w K u ℓ qR j : ℕ}
    (h : FsMultiRouterBudget w K u ℓ qR j) :
    Fits w ((u + 1) * (maxForwardJumps + 1) + 2 * qR + 8) := by
  rcases h with ⟨_, _, _, h4, _⟩
  show (u + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w; omega

theorem FsMultiRouterBudget.fits_qSim {w K u ℓ qR j : ℕ}
    (h : FsMultiRouterBudget w K u ℓ qR j) : Fits w (2 * qR + 4) := by
  rcases h with ⟨_, _, _, h4, _⟩
  show 2 * qR + 4 < 2 ^ w; omega

theorem FsMultiRouterBudget.fits_opIo {w K u ℓ qR j : ℕ}
    (h : FsMultiRouterBudget w K u ℓ qR j) {c : ℕ} (hc : c ≤ 8 * K + ℓ + 4096) :
    Fits w (opFitsK * w * c) := by
  rcases h with ⟨_, _, h3, _, _⟩
  show 16 * w * c < 2 ^ w
  have : 16 * w * c ≤ 16 * w * (8 * K + ℓ + 4096) := Nat.mul_le_mul_left _ hc
  omega

theorem FsMultiRouterBudget.fits_authCutoff {w K u ℓ qR j : ℕ} (la : Bool)
    (h : FsMultiRouterBudget w K u ℓ qR j) :
    Fits w (CryptoGames.LibsignalSession.maxForwardJumps + 1 + qR + 1) := by
  rcases h with ⟨_, _, _, h4, _⟩
  show maxForwardJumps + 1 + qR + 1 < 2 ^ w
  have : maxForwardJumps + 1 ≤ (u + 1) * (maxForwardJumps + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos u)
  have _ := la
  omega

/-- **Regime A satisfiability witness** (`w = 64`, `n = 2^20`, concrete router caps with `≥ 4×`
slack; in fact `> 10^7×` slack). -/
theorem fsMultiRouterBudget_regimeA (K u ℓ qR j : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hKlo : 9 * ℓ + 4096 ≤ K) (hKhi : K ≤ 18 * ℓ + 2 ^ 23)
    (hu : u ≤ 2 ^ 20) (hq : qR ≤ 2 ^ 20) (hj : j ≤ 2 ^ 45) :
    FsMultiRouterBudget 64 K u ℓ qR j := by
  unfold FsMultiRouterBudget Fits maxForwardJumps
  have h1 : 4 * (768 * (K + ℓ) + 16 * 64 * (8 * K + ℓ + 4096)) < 2 ^ 64 := by
    have : 2 ^ 64 = 18446744073709551616 := by norm_num
    have : 2 ^ 23 = 8388608 := by norm_num
    omega
  have h2 : 4 * ((u + 1) * (25000 + 1) + 2 * qR + 8) < 2 ^ 64 := by
    have : 2 ^ 64 = 18446744073709551616 := by norm_num
    have : 2 ^ 20 = 1048576 := by norm_num
    omega
  have h3 : j < 2 ^ 64 := by
    have : 2 ^ 45 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  exact ⟨by omega, hKlo, h1, h2, h3⟩

/-- **Regime B satisfiability witness** (`w = 192`, `n = 2^130`, `ℓ ≤ 2^130`, `K ≤ 2^140`
with massive slack `> 2^30×`). -/
theorem fsMultiRouterBudget_regimeB (K u ℓ qR j : ℕ)
    (hℓ : ℓ ≤ 2 ^ 130) (hKlo : 9 * ℓ + 4096 ≤ K) (hKhi : K ≤ 2 ^ 140)
    (hu : u ≤ 2 ^ 130) (hq : qR ≤ 2 ^ 130) (hj : j ≤ 2 ^ 160) :
    FsMultiRouterBudget 192 K u ℓ qR j := by
  unfold FsMultiRouterBudget Fits maxForwardJumps
  have h130_140 : 2 ^ 130 ≤ 2 ^ 140 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4096 : 4096 ≤ 2 ^ 140 := by
    calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ 140 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 4 * (768 * (K + ℓ) + 16 * 192 * (8 * K + ℓ + 4096)) < 2 ^ 192 := by
    have hk : K + ℓ ≤ 2 * 2 ^ 140 := by
      have : K + ℓ ≤ 2 ^ 140 + 2 ^ 140 := Nat.add_le_add hKhi (hℓ.trans h130_140)
      omega
    have hm : 8 * K + ℓ + 4096 ≤ 10 * 2 ^ 140 := by
      have h8 : 8 * K ≤ 8 * 2 ^ 140 := Nat.mul_le_mul_left 8 hKhi
      have hl' : ℓ ≤ 2 ^ 140 := hℓ.trans h130_140
      omega
    have ha : 4 * (768 * (K + ℓ) + 16 * 192 * (8 * K + ℓ + 4096)) ≤ 2 ^ 18 * 2 ^ 140 := by
      calc 4 * (768 * (K + ℓ) + 16 * 192 * (8 * K + ℓ + 4096))
          ≤ 4 * (768 * (2 * 2 ^ 140) + 16 * 192 * (10 * 2 ^ 140)) :=
            Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.mul_le_mul_left _ hk) (Nat.mul_le_mul_left _ hm))
        _ = (4 * (768 * 2 + 16 * 192 * 10)) * 2 ^ 140 := by ring
        _ ≤ 2 ^ 18 * 2 ^ 140 := Nat.mul_le_mul_right _ (by decide)
    calc 4 * (768 * (K + ℓ) + 16 * 192 * (8 * K + ℓ + 4096))
        ≤ 2 ^ 18 * 2 ^ 140 := ha
      _ = 2 ^ 158 := by rw [← Nat.pow_add]
      _ < 2 ^ 192 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : 4 * ((u + 1) * (25000 + 1) + 2 * qR + 8) < 2 ^ 192 := by
    have h1_130 : 1 ≤ 2 ^ 130 := Nat.one_le_two_pow
    have h8_130 : 8 ≤ 8 * 2 ^ 130 := Nat.le_mul_of_pos_right 8 h1_130
    have hup : u + 1 ≤ 2 * 2 ^ 130 := by omega
    have ha : 4 * ((u + 1) * (25000 + 1) + 2 * qR + 8) ≤ 2 ^ 18 * 2 ^ 130 := by
      calc 4 * ((u + 1) * (25000 + 1) + 2 * qR + 8)
          ≤ 4 * ((2 * 2 ^ 130) * 25001 + 2 * 2 ^ 130 + 8 * 2 ^ 130) :=
            Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.add_le_add
              (Nat.mul_le_mul_right _ hup) (Nat.mul_le_mul_left 2 hq)) h8_130)
        _ = (4 * (2 * 25001 + 2 + 8)) * 2 ^ 130 := by ring
        _ ≤ 2 ^ 18 * 2 ^ 130 := Nat.mul_le_mul_right _ (by decide)
    calc 4 * ((u + 1) * (25000 + 1) + 2 * qR + 8)
        ≤ 2 ^ 18 * 2 ^ 130 := ha
      _ = 2 ^ 148 := by rw [← Nat.pow_add]
      _ < 2 ^ 192 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hjLt : j < 2 ^ 192 :=
    lt_of_le_of_lt hj (Nat.pow_lt_pow_right (by omega) (by omega))
  exact ⟨by omega, hKlo, h1, h2, hjLt⟩

end Budget

/-! ## 3. Non-Deterministic-Safe Router & Session State Shapes / Invariants -/

section StateInvariants

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Canonical `Shp` for `lpubT` (`(pn, pq, salt, addrs)`): base blobs bounded by `K`. -/
@[expose] def lpubShp (K : ℕ) : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) :=
  ofCaps K 0 0 lpubT

/-- Canonical `Shp` for `fig8PubAdT` (`(header, lpub)`): arbitrary header epoch `≤ maxNat`. -/
@[expose] def fig8PubAdShp (K maxNat : ℕ) : Shp (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) :=
  ofCaps K 0 maxNat fig8PubAdT

/-- Canonical `Shp` for `slotAdT` (`(i, fig8PubAd)`): arbitrary `i, epoch ≤ maxNat`. -/
@[expose] def slotAdShp (K maxNat : ℕ) : Shp (slotAdT (ℓ := ℓ) (Pt := Pt)) :=
  ofCaps K 0 maxNat slotAdT

/-- Canonical `Shp` for `wireSaltCtT` (`((ser, tag), salt)`): base blobs bounded by `K`. -/
@[expose] def wireSaltCtShp (K : ℕ) : Shp (wireSaltCtT (ℓ := ℓ) (Pt := Pt)) :=
  ofCaps K 0 0 wireSaltCtT

/-- Canonical `Shp` for `recTy` inside `hybSessStTy` (`(idx, ad, msg, (idx, ct))`). -/
@[expose] def hybRecShp (K maxNat : ℕ) :
    Shp (Ty.prod .nat (.prod fig8PubAdT (.prod PlainT (.prod .nat wireSaltCtT))) :
      Ty (atomicSig ℓ Pt)) :=
  (maxNat, (fig8PubAdShp K maxNat, ((K + 2, K), (maxNat, wireSaltCtShp K))))

/-- Semantic base + counter invariant on a single hybrid session state `s : hybSessStTy`
after `u` router queries, parameterized by blob cap `K` (`18*ℓ + 2^23` in concrete runs,
independent of `n`) and external-nat ceiling `maxNat` (`maxWNat w = 2^w - 1`).

Combines AR's 3-field `HybStInv` (`lastSent ≤ u`, `recvIdx ≤ u * (maxSkip + 1)`, and
`∀ idx, skipped idx = true → idx ≤ u * (maxSkip + 1)`) with `nKeys ≤ u * (maxSkip + 1)`,
`corrAt ≤ u`, list length caps `inTransit.length ≤ u`, `challs.length ≤ u`, and `Sat` blob bounds
on all base leaves. -/
@[expose] def HybSessInv (K u maxNat : ℕ) (s : (hybSessStTy ℓ Pt).denote) : Prop :=
  let hs := s.1
  let meta_ := hs.1.1
  let trans := hs.2.1
  let chain := hs.2.2
  -- Counter bounds (exact 3-field + nKeys + corrAt):
  meta_.1.2 ≤ u ∧
  (∀ c, meta_.2.1 = some c → c ≤ u) ∧
  meta_.2.2 ≤ u * (maxForwardJumps + 1) ∧
  chain.1.1 ≤ u * (maxForwardJumps + 1) ∧
  (∀ idx, chain.2.2 idx = true → idx ≤ u * (maxForwardJumps + 1)) ∧
  -- List lengths & base blob caps:
  trans.1.length ≤ u ∧
  trans.2.length ≤ u ∧
  (∀ r ∈ trans.1,
    r.1 ≤ u ∧ r.2.2.2.1 ≤ u ∧
    Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp K maxNat) r.2.1 ∧
    Sat (aEnc ℓ Pt) PlainT (K + 2, K) r.2.2.1 ∧
    Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp K) r.2.2.2.2) ∧
  (∀ c ∈ trans.2, c ≤ u) ∧
  (∀ i mk, chain.1.2 i = some mk → Sat (aEnc ℓ Pt) BV256 (K + 2, K) mk) ∧
  (∀ ck, chain.2.1 = some ck → Sat (aEnc ℓ Pt) BV256 (K + 2, K) ck) ∧
  (match s.2 with
    | .inl _ => True
    | .inr (.inl w) => Sat (aEnc ℓ Pt) BV256 (K + 2, K) w
    | .inr (.inr (pos, w', mk)) =>
      pos ≤ u * (maxForwardJumps + 1) ∧
      Sat (aEnc ℓ Pt) BV256 (K + 2, K) w' ∧
      Sat (aEnc ℓ Pt) BV256 (K + 2, K) mk)

theorem HybSessInv.mono {K₁ K₂ u₁ u₂ m₁ m₂ : ℕ} (hK : K₁ ≤ K₂) (hu : u₁ ≤ u₂) (hm : m₁ ≤ m₂)
    {s : (hybSessStTy ℓ Pt).denote} (h : HybSessInv K₁ u₁ m₁ s) :
    HybSessInv K₂ u₂ m₂ s := by
  have hmul : u₁ * (maxForwardJumps + 1) ≤ u₂ * (maxForwardJumps + 1) :=
    Nat.mul_le_mul_right _ hu
  have had := ofCaps_le (ℓ := ℓ) (Pt := Pt) (L₁ := 0) (L₂ := 0) hK le_rfl hm fig8PubAdT
  have hct := ofCaps_le (ℓ := ℓ) (Pt := Pt) (L₁ := 0) (L₂ := 0) (N₁ := 0) (N₂ := 0) hK le_rfl le_rfl wireSaltCtT
  rcases s with ⟨hs, sl⟩
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1.trans hu, fun c hc => (h2 c hc).trans hu, h3.trans hmul, h4.trans hmul,
    fun i hi => (h5 i hi).trans hmul, h6.trans hu, h7.trans hu, fun r hr => ?_,
    fun c hc => (h9 c hc).trans hu, fun i mk hi => ?_, fun ck hck => ?_, ?_⟩
  · obtain ⟨r1, r2, r3, r4, r5⟩ := h8 r hr
    exact ⟨r1.trans hu, r2.trans hu,
      sat_mono (aEnc ℓ Pt) _ _ _ _ had r3,
      sat_mono (aEnc ℓ Pt) PlainT _ _ _ ⟨Nat.add_le_add_right hK 2, hK⟩ r4,
      sat_mono (aEnc ℓ Pt) _ _ _ _ hct r5⟩
  · exact sat_mono (aEnc ℓ Pt) BV256 _ _ _ ⟨Nat.add_le_add_right hK 2, hK⟩ (h10 i mk hi)
  · exact sat_mono (aEnc ℓ Pt) BV256 _ _ _ ⟨Nat.add_le_add_right hK 2, hK⟩ (h11 ck hck)
  · rcases sl with _ | w | ⟨pos, w', mk⟩
    · exact trivial
    · exact sat_mono (aEnc ℓ Pt) BV256 _ _ _ ⟨Nat.add_le_add_right hK 2, hK⟩ h12
    · exact ⟨h12.1.trans hmul,
        sat_mono (aEnc ℓ Pt) BV256 _ _ _ ⟨Nat.add_le_add_right hK 2, hK⟩ h12.2.1,
        sat_mono (aEnc ℓ Pt) BV256 _ _ _ ⟨Nat.add_le_add_right hK 2, hK⟩ h12.2.2⟩

/-- Single salt-slot OTCCA state invariant after `u` queries: challenge entry `(a, ct)` respects
blob cap `K`, key table length `≤ u`, and keys respect `K`. -/
@[expose] def SaltSlotInv (K u maxNat : ℕ) (ss : (saltSlotStAtomTy ℓ Pt).denote) : Prop :=
  (match ss.1 with
    | none => True
    | some (ad, ct) =>
      Sat (aEnc ℓ Pt) slotAdT (slotAdShp K maxNat) ad ∧
      Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp K) ct) ∧
  ss.2.length ≤ u ∧
  ∀ e ∈ ss.2,
    Sat (aEnc ℓ Pt) BV256 (K + 2, K) e.1 ∧
    Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps K 0 0 derivedMsgKeysT) e.2

theorem SaltSlotInv.mono {K₁ K₂ u₁ u₂ m₁ m₂ : ℕ} (hK : K₁ ≤ K₂) (hu : u₁ ≤ u₂) (hm : m₁ ≤ m₂)
    {ss : (saltSlotStAtomTy ℓ Pt).denote} (h : SaltSlotInv K₁ u₁ m₁ ss) :
    SaltSlotInv K₂ u₂ m₂ ss := by
  rcases ss with ⟨ch, tbl⟩
  rcases h with ⟨hch, hlen, htbl⟩
  refine ⟨?_, hlen.trans hu, fun e he => ?_⟩
  · rcases ch with _ | ⟨ad, ct⟩
    · exact trivial
    · exact ⟨sat_mono (aEnc ℓ Pt) _ _ _ _
          (ofCaps_le (L₁ := 0) (L₂ := 0) hK le_rfl hm slotAdT) hch.1,
        sat_mono (aEnc ℓ Pt) _ _ _ _
          (ofCaps_le (L₁ := 0) (L₂ := 0) (N₁ := 0) (N₂ := 0) hK le_rfl le_rfl wireSaltCtT) hch.2⟩
  · exact ⟨sat_mono (aEnc ℓ Pt) BV256 _ _ _ ⟨Nat.add_le_add_right hK 2, hK⟩ (htbl e he).1,
      sat_mono (aEnc ℓ Pt) _ _ _ _
        (ofCaps_le (L₁ := 0) (L₂ := 0) (N₁ := 0) (N₂ := 0) hK le_rfl le_rfl derivedMsgKeysT)
        (htbl e he).2⟩

theorem SaltSlotInv.empty (K u maxNat : ℕ) :
    SaltSlotInv (ℓ := ℓ) (Pt := Pt) K u maxNat (none, []) :=
  ⟨trivial, Nat.zero_le u, fun _ h => absurd h List.not_mem_nil⟩

/-- Per-session slot hybrid state invariant `(hybSt, saltTbl)`. -/
@[expose] def SlotSessInv (K u maxNat : ℕ) (st : (slotSessStTy ℓ Pt).denote) : Prop :=
  HybSessInv K u maxNat st.1 ∧ ∀ slotIdx, SaltSlotInv K u maxNat (st.2 slotIdx)

theorem SlotSessInv.mono {K₁ K₂ u₁ u₂ m₁ m₂ : ℕ} (hK : K₁ ≤ K₂) (hu : u₁ ≤ u₂) (hm : m₁ ≤ m₂)
    {st : (slotSessStTy ℓ Pt).denote} (h : SlotSessInv K₁ u₁ m₁ st) :
    SlotSessInv K₂ u₂ m₂ st :=
  ⟨h.1.mono hK hu hm, fun i => (h.2 i).mono hK hu hm⟩

/-- Full multi-session router table invariant on `rSt : (routerStTy ℓ Pt).denote`. -/
@[expose] def RouterStInv (K u maxNat : ℕ) (rSt : (routerStTy ℓ Pt).denote) : Prop :=
  (∀ s hst, (rSt.1 s).2 = some hst → HybSessInv K u maxNat hst) ∧
  (∀ s st, (rSt.2 s).2 = some st → SlotSessInv K u maxNat st)

theorem RouterStInv.mono {K₁ K₂ u₁ u₂ m₁ m₂ : ℕ} (hK : K₁ ≤ K₂) (hu : u₁ ≤ u₂) (hm : m₁ ≤ m₂)
    {rSt : (routerStTy ℓ Pt).denote} (h : RouterStInv K₁ u₁ m₁ rSt) :
    RouterStInv K₂ u₂ m₂ rSt :=
  ⟨fun s hst hs => (h.1 s hst hs).mono hK hu hm,
   fun s st hs => (h.2 s st hs).mono hK hu hm⟩

theorem RouterStInv.init {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (K maxNat : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    RouterStInv (ℓ := ℓ) (Pt := Pt) K 0 maxNat
      ((initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := Γ)).eval ρ) :=
  ⟨fun _ _ h => by simp [initRouterStExpr, Expr.eval] at h,
   fun _ _ h => by simp [initRouterStExpr, Expr.eval] at h⟩

theorem HybSessInv.init [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    (K u maxNat : ℕ) (b : Bool) :
    HybSessInv (ℓ := ℓ) (Pt := Pt) K u maxNat
      ((initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam).eval (.cons b .nil)) := by
  have heq : (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam).eval (.cons b .nil) =
      ((((((b, 0), (none, 0)), (false, (false, false))),
        (([], []), ((0, fun _ => none), (none, fun _ => false)))), .inl ()) :
        (hybSessStTy ℓ Pt).denote) := rfl
  rw [heq]
  have hne : ∀ c : ℕ, (none : Option ℕ) = some c → c ≤ u := fun _ h => by cases h
  have hsk : ∀ idx : ℕ, false = true → idx ≤ u * (maxForwardJumps + 1) :=
    fun _ h => by cases h
  have hnil2 : ∀ c ∈ ([] : List ℕ), c ≤ u := fun _ h => absurd h List.not_mem_nil
  have hkey : ∀ (i : ℕ) (mk : BitVec 256), (none : Option (BitVec 256)) = some mk →
      Sat (aEnc ℓ Pt) BV256 (K + 2, K) mk := fun _ _ h => by cases h
  have hck : ∀ ck : BitVec 256, (none : Option (BitVec 256)) = some ck →
      Sat (aEnc ℓ Pt) BV256 (K + 2, K) ck := fun _ h => by cases h
  exact ⟨Nat.zero_le u, hne, Nat.zero_le _, Nat.zero_le _, hsk,
    Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
    hnil2, hkey, hck, trivial⟩

end StateInvariants

/-! ## 4. Generic `liftReE` Renaming & `letE` Composition Helpers -/

section LiftReECompose

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

/-- Weakening `SessOK` for a `liftReE` expression along an arbitrary de Bruijn renaming.
Directly delegates to `LiftReTabledSOK.SessOK.liftRe_renameM` because `(.ret e).renameM f = .ret (e.renameM f)`. -/
theorem SessOK.liftReE_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    SessOK w enc A Wd P' (liftReE C K Dh encPt encT decT lam I hw0 (e.renameM f)) Q' B :=
  LiftReTabledSOK.SessOK.liftRe_renameM f (c := .ret e) h hpull

/-- Specialize a unary macro `m : Expr _ [a] b` to the top variable of `a :: Γ` (`Expr.wkTop1`). -/
theorem SessOK.liftReE_wkTop1 {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : a.denote → Prop} {Q : a.denote → b.denote → Prop} {B : ℕ}
    {m : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a] b}
    (h : SessOK w enc A Wd (fun ρ => P (envHd ρ))
      (liftReE C K Dh encPt encT decT lam I hw0 m)
      (fun ρ y => Q (envHd ρ) y) B) :
    SessOK w enc A Wd (fun ρ : Env (a :: Γ) => P (envHd ρ))
      (liftReE C K Dh encPt encT decT lam I hw0 (m.renameM renId1))
      (fun ρ y => Q (envHd ρ) y) B :=
  SessOK.liftReE_renameM renId1 h
    (fun ρ' hp hρ' => by
      rcases ρ' with _ | ⟨x, _⟩
      exact ⟨.cons x .nil, hp, ⟨hρ'.1, trivial⟩,
        fun _ v => match v with | .zero => rfl, fun _ hy => hy⟩)

/-- Helper: `liftReC` of a single unary `Comp` macro weakened by `compWkTop1` (`renId1`). -/
theorem SessOK.liftRe_renId1 {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : a.denote → Prop} {Q : a.denote → b.denote → Prop} {B : ℕ}
    {m : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [a] b}
    (h : SessOK w enc A Wd (fun ρ => P (envHd ρ))
      (liftReC C K Dh encPt encT decT lam I hw0 m)
      (fun ρ y => Q (envHd ρ) y) B) :
    SessOK w enc A Wd (fun ρ : Env (a :: Γ) => P (envHd ρ))
      (liftReC C K Dh encPt encT decT lam I hw0 (m.renameM renId1))
      (fun ρ y => Q (envHd ρ) y) B :=
  LiftReTabledSOK.SessOK.liftRe_renameM renId1 h
    (fun ρ' hp hρ' => by
      rcases ρ' with _ | ⟨x, _⟩
      exact ⟨.cons x .nil, hp, ⟨hρ'.1, trivial⟩,
        fun _ v => match v with | .zero => rfl, fun _ hy => hy⟩)

/-- Helper: `liftReC` of a binary `[a, b] → c` handler weakened by `renId2`. -/
theorem SessOK.liftRe_renId2 {a b c : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : a.denote → b.denote → Prop} {Q : a.denote → b.denote → c.denote → Prop} {B : ℕ}
    {m : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [a, b] c}
    (h : SessOK w enc A Wd (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam I hw0 m)
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B) :
    SessOK w enc A Wd (fun ρ : Env (a :: b :: Γ) => P (envHd ρ) (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam I hw0
        (m.renameM Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renId2))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  LiftReTabledSOK.SessOK.liftRe_renameM
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renId2 h
    (fun ρ' hp hρ' => by
      rcases ρ' with _ | ⟨x, _ | ⟨y, _⟩⟩
      exact ⟨.cons x (.cons y .nil), hp, ⟨hρ'.1, hρ'.2.1, trivial⟩,
        fun _ v => match v with | .zero => rfl | .succ .zero => rfl, fun _ hy => hy⟩)

/-- `SessOK` for `liftReE (.letE e b)` combining arbitrary (`qFree` or tabled) `e` and `b`. -/
theorem SessOK.liftReE_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {Be Bb : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) t)
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qa Be)
    (hb : SessOK w enc A Wd (fun ρ' : Env (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 b) (fun ρ' y => Q (envTl ρ') y) Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.letE e b)) Q (Be + Bb) := by
  by_cases hqe : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · by_cases hqb : LiftQFree (W := W) C K Dh encPt encT decT lam b
    · have hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.letE e b) := by
        change (Computational.Proofs.ReductionDsl.OpQuery.qFree _
          (liftReX C K Dh encPt encT decT lam e) &&
          Computational.Proofs.ReductionDsl.OpQuery.qFree _
          (liftReX C K Dh encPt encT decT lam b)) = true
        exact Bool.and_eq_true_iff.mpr ⟨hqe, hqb⟩
      rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.letE e b) hq]
      have he' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e)) Qa Be := by
        simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hqe] using he
      have hb' : SessOK w enc A Wd
          (fun ρ' : Env (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
          (.ret (liftReX C K Dh encPt encT decT lam b)) (fun ρ' y => Q (envTl ρ') y) Bb := by
        simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 b hqb] using hb
      exact SessOK.ret A Wd
        (fun ρ hp hρ => by
          have ⟨hfe, _, hqe'⟩ := LiftReTabledSOK.SessOK.ret_dest he' ρ hp hρ
          have hfv := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val
            w enc _ ρ hρ hfe
          exact ⟨hfe, (LiftReTabledSOK.SessOK.ret_dest hb'
            (.cons ((liftReX C K Dh encPt encT decT lam e).eval ρ) ρ) ⟨hp, hqe'⟩ ⟨hfv, hρ⟩).1⟩)
        (fun ρ hp hρ => by
          have ⟨hfe, _, hqe'⟩ := LiftReTabledSOK.SessOK.ret_dest he' ρ hp hρ
          have hfv := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val
            w enc _ ρ hρ hfe
          exact (LiftReTabledSOK.SessOK.ret_dest hb'
            (.cons ((liftReX C K Dh encPt encT decT lam e).eval ρ) ρ) ⟨hp, hqe'⟩ ⟨hfv, hρ⟩).2.2)
        (fun ρ hp hρ => by
          have ⟨hfe, hwe, hqe'⟩ := LiftReTabledSOK.SessOK.ret_dest he' ρ hp hρ
          have hfv := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val
            w enc _ ρ hρ hfe
          have hwb := (LiftReTabledSOK.SessOK.ret_dest hb'
            (.cons ((liftReX C K Dh encPt encT decT lam e).eval ρ) ρ) ⟨hp, hqe'⟩ ⟨hfv, hρ⟩).2.1
          exact Nat.add_le_add hwe hwb)
    · have hqf : Computational.Proofs.ReductionDsl.OpQuery.qFree
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.letE e b)) = false := by
        refine Bool.eq_false_iff.mpr fun hq => ?_
        change (Computational.Proofs.ReductionDsl.OpQuery.qFree _
          (liftReX C K Dh encPt encT decT lam e) &&
          Computational.Proofs.ReductionDsl.OpQuery.qFree _
          (liftReX C K Dh encPt encT decT lam b)) = true at hq
        exact hqb (Bool.and_eq_true_iff.mp hq).2
      have h1 :
          Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I)
            (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ W)
            (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I)
            (.ret (liftReX C K Dh encPt encT decT lam (.letE e b))) =
          .bind
            (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I)
              (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ W)
              (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
              (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I)
              (liftReX C K Dh encPt encT decT lam e))
            (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I)
              (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ W)
              (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
              (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I)
              (liftReX C K Dh encPt encT decT lam b)) := by
        change Computational.Proofs.ReductionDsl.OpQuery.guardQ
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.letE e b)) _ = _
        dsimp only [Computational.Proofs.ReductionDsl.OpQuery.guardQ]
        rw [hqf]; rfl
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.letE e b) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
            (liftReE C K Dh encPt encT decT lam I hw0 b) := by
        have hdrop : ∀ {x y : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            (withAtomicSmp (Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I)
              (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid
                (SessionPrim.sessPrimSpec ℓ Pt) W)
              (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT
                decT lam)
              (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I))) Γ t}
            (heq : x = y) (hx : _),
            Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
              (Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC x hx) =
            Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
              (Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC y (heq ▸ hx)) := by
          intro x y heq hx; subst heq; rfl
        exact (hdrop h1 _).trans rfl
      rw [hEq]
      exact SessOK.bind he hb
  · have hqf : Computational.Proofs.ReductionDsl.OpQuery.qFree
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam (.letE e b)) = false := by
      refine Bool.eq_false_iff.mpr fun hq => ?_
      change (Computational.Proofs.ReductionDsl.OpQuery.qFree _
        (liftReX C K Dh encPt encT decT lam e) &&
        Computational.Proofs.ReductionDsl.OpQuery.qFree _
        (liftReX C K Dh encPt encT decT lam b)) = true at hq
      exact hqe (Bool.and_eq_true_iff.mp hq).1
    have h1 :
        Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I)
          (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ W)
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I)
          (.ret (liftReX C K Dh encPt encT decT lam (.letE e b))) =
        .bind
          (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I)
            (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ W)
            (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I)
            (liftReX C K Dh encPt encT decT lam e))
          (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I)
            (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ W)
            (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I)
            (liftReX C K Dh encPt encT decT lam b)) := by
      change Computational.Proofs.ReductionDsl.OpQuery.guardQ
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam (.letE e b)) _ = _
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.guardQ]
      rw [hqf]; rfl
    have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.letE e b) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
          (liftReE C K Dh encPt encT decT lam I hw0 b) := by
      have hdrop : ∀ {x y : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I)
            (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid
              (SessionPrim.sessPrimSpec ℓ Pt) W)
            (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT
              decT lam)
            (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I))) Γ t}
          (heq : x = y) (hx : _),
          Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
            (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
            (Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC x hx) =
          Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
            (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
            (Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC y (heq ▸ hx)) := by
        intro x y heq hx; subst heq; rfl
      exact (hdrop h1 _).trans rfl
    rw [hEq]
    exact SessOK.bind he hb

end LiftReECompose

/-! ## 5. Atomic `FsAtomicOps` Macro Certificates via `LiftReExprSOK` -/

section MacroCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

/-- Check `mkFig8CapHooks` operator sound hypothesis shorthand (purely symbolic in `opW` and `capK`). -/
abbrev RouterHooks (capK capN : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) :
    LiftOpHooks ℓ Pt C Dh encPt encT lam :=
  mkFig8CapHooks ℓ capK capN Pt C Dh encPt encT lam opW

private theorem cap_fits_small {w capK u ℓ qR j c : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j) (hc : c ≤ 768 * (capK + ℓ)) :
    Fits w c := by
  obtain ⟨_, _, hOpB, _, _⟩ := hB
  change c < 2 ^ w; omega

section FitHelpers
set_option linter.unusedSectionVars false

private theorem fit_bv128ToBytes16 {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (s : ℕ × ℕ) (hs1 : s.1 ≤ capK + 2) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl .bv128ToBytes16)) s :=
  ⟨cap_fits_small hB (by have := hB.2.1; change 9 * 16 + 1 ≤ _; omega), hB.fits_opIo (by
    change (1 + ((16 * (s.1 + 16) + 31) / 32 + 1)) + 1 ≤ _
    have := hB.2.1; omega)⟩

private theorem fit_bytesTakeK16_8 {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (s : ℕ × ℕ) (hs1 : s.1 ≤ 4) (_hs2 : s.2 ≤ 200) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl (.bytesTakeK 16 8))) s :=
  ⟨cap_fits_small hB (by
    have : min (9 * 8 + 1) s.2 ≤ 73 := Nat.min_le_left _ _
    have := hB.2.1; change min (9 * 8 + 1) s.2 ≤ _; omega),
   hB.fits_opIo (by
    change (((16 * s.1 + 31) / 32 + 1) + ((8 * (s.1 + (16 + 8)) + 31) / 32 + 1)) + 1 ≤ _
    omega)⟩

private theorem fit_bytesToU64Le {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (s : ℕ × ℕ) (hs1 : s.1 ≤ 4) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl .bytesToU64Le)) s :=
  ⟨cap_fits_small hB (by have := hB.2.1; change 768 * 1 ≤ _; omega),
   hB.fits_opIo (by
    change (((8 * s.1 + 31) / 32 + 1) + 1) + 1 ≤ _
    omega)⟩

private theorem fit_bytesLit {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (bw : ℕ+) (bs : Bytes) (hbs : bs.length ≤ 100) (hbw : (bw : ℕ) ≤ 100) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl (.bytesLit bw bs))) () :=
  ⟨cap_fits_small hB (by have := hB.2.1; change 9 * bs.length + 1 ≤ _; omega),
   hB.fits_opIo (by
    change (1 + ((bw.val * (0 + (bw.val + bs.length)) + 31) / 32 + 1)) + 1 ≤ _
    rw [Nat.zero_add]
    have hmul : bw.val * (bw.val + bs.length) ≤ 100 * 200 := Nat.mul_le_mul hbw (by omega)
    omega)⟩

private theorem fit_pbytesLit {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (bw : ℕ+) (bs : List UInt8) (hbs : bs.length ≤ 64) (hbw : (bw : ℕ) ≤ 64) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl (.pbytesLit bw bs))) () :=
  ⟨cap_fits_small hB (by have := hB.2.1; change 9 * bs.length + 1 ≤ _; omega),
   hB.fits_opIo (by
    change (1 + ((bw.val * (0 + (bw.val + bs.length)) + 31) / 32 + 1)) + 1 ≤ _
    rw [Nat.zero_add]
    have hmul : bw.val * (bw.val + bs.length) ≤ 64 * 128 := Nat.mul_le_mul hbw (by omega)
    omega)⟩

private theorem fit_pkOfPbytes {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (s : ℕ × ℕ) (hs1 : s.1 ≤ 4) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl .pkOfPbytes)) s :=
  ⟨cap_fits_small hB (by change 768 * 2 ≤ _; have := hB.2.1; omega),
   hB.fits_opIo (by change (((32 * s.1 + 31) / 32 + 1) + 2) + 1 ≤ _; omega)⟩

private theorem fit_idKeyOfPbytes {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (s : ℕ × ℕ) (hs1 : s.1 ≤ 4) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl .idKeyOfPbytes)) s :=
  ⟨cap_fits_small hB (by change 768 * 2 ≤ _; have := hB.2.1; omega),
   hB.fits_opIo (by change (((32 * s.1 + 31) / 32 + 1) + 2) + 1 ≤ _; omega)⟩

private theorem fit_pkLit {Γ : List (Ty (atomicSig ℓ Pt))} {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (ε : AEnv Γ) (pk : CryptoGames.LibsignalSession.PublicKey) :
    (aExprL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      capK capN opW) ε (liftFsExpr (pkLitExpr ℓ Pt C encT pk))).2 := by
  refine ⟨⟨trivial, fit_pbytesLit hB opW 32 _ (by
      show (pk.bytes.toList.map _).length ≤ 64
      simp [List.length_map, List.Vector.toList_length]) (by decide)⟩,
    fit_pkOfPbytes hB opW _ (by
      show ((pk.bytes.toList.map _).length + 32 - 1) / 32 ≤ 4
      simp [List.length_map, List.Vector.toList_length])⟩

private theorem fit_idKeyLit {Γ : List (Ty (atomicSig ℓ Pt))} {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (ε : AEnv Γ) (ik : IdentityKey) :
    (aExprL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      capK capN opW) ε (liftFsExpr (idKeyLitExpr ℓ Pt C encT ik))).2 := by
  refine ⟨⟨trivial, fit_pbytesLit hB opW 32 _ (by
      show (ik.publicKey.bytes.toList.map _).length ≤ 64
      simp [List.length_map, List.Vector.toList_length]) (by decide)⟩,
    fit_idKeyOfPbytes hB opW _ (by
      show ((ik.publicKey.bytes.toList.map _).length + 32 - 1) / 32 ≤ 4
      simp [List.length_map, List.Vector.toList_length])⟩

private theorem fit_u8Lit {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) (v : BitVec 8) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl (.u8Lit v))) () :=
  ⟨cap_fits_small hB (by change 768 * 1 ≤ _; have := hB.2.1; omega),
   hB.fits_opIo (by change (1 + 1) + 1 ≤ _; omega)⟩

private theorem fit_bv256Lit {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) (v : BitVec 256) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl (.bv256Lit v))) () :=
  ⟨cap_fits_small hB (by change 768 * 1 ≤ _; have := hB.2.1; omega),
   hB.fits_opIo (by change (1 + 1) + 1 ≤ _; omega)⟩

private theorem fit_u64LeBytes {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (s : ℕ × ℕ) (hs1 : s.1 ≤ capK + 2) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl .u64LeBytes)) s :=
  ⟨cap_fits_small hB (by have := hB.2.1; change 9 * 8 + 1 ≤ _; omega),
   hB.fits_opIo (by change (1 + ((8 * (s.1 + 8) + 31) / 32 + 1)) + 1 ≤ _; omega)⟩

private theorem fit_u32OfNat {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (n : ℕ) (hn : ReductionDsl.bits n ≤ w) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl .u32OfNat)) n :=
  ⟨cap_fits_small hB (by change 768 * 1 ≤ _; have := hB.2.1; omega),
   fits_opIo_of_w hB.1 (by change (ReductionDsl.bits n / 256 + 1 + 1) + 1 ≤ w + 64; omega)⟩

private theorem fit_bytesEq32 {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (a b : ℕ × ℕ) (ha : a.1 ≤ capK + 64) (hb : b.1 ≤ capK + 64) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl (.bytesEq 32 32))) (a, b) :=
  ⟨trivial, hB.fits_opIo (by
    change (((32 * max a.1 b.1 + 31) / 32 + 1) + ((32 * max a.1 b.1 + 31) / 32 + 1) + 1 + 1) + 1 ≤ _
    omega)⟩

private theorem fit_fixedEq {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) :
    (∀ s : (ℕ × ℕ) × (ℕ × ℕ),
      LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) capK capN opW) (.inl (.inl .u8Eq)) s) ∧
    (∀ s : (ℕ × ℕ) × (ℕ × ℕ),
      LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) capK capN opW) (.inl (.inl .u32Eq)) s) ∧
    (∀ s : (ℕ × ℕ) × (ℕ × ℕ),
      LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) capK capN opW) (.inl (.inl .u64Eq)) s) ∧
    (∀ s : (ℕ × ℕ) × (ℕ × ℕ),
      LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) capK capN opW) (.inl (.inl .bv256Eq)) s) ∧
    (∀ s : (ℕ × ℕ) × (ℕ × ℕ),
      LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) capK capN opW) (.inl (.inl .pkEq)) s) :=
  ⟨fun _ => ⟨trivial, hB.fits_opIo (by change (1 + 1 + 1 + 1) + 1 ≤ _; omega)⟩,
   fun _ => ⟨trivial, hB.fits_opIo (by change (1 + 1 + 1 + 1) + 1 ≤ _; omega)⟩,
   fun _ => ⟨trivial, hB.fits_opIo (by change (1 + 1 + 1 + 1) + 1 ≤ _; omega)⟩,
   fun _ => ⟨trivial, hB.fits_opIo (by change (1 + 1 + 1 + 1) + 1 ≤ _; omega)⟩,
   fun _ => ⟨trivial, hB.fits_opIo (by change (2 + 2 + 1 + 1) + 1 ≤ _; omega)⟩⟩

private theorem fit_bytesAppend8 {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (a b : ℕ × ℕ) (ha1 : a.1 ≤ capK + 2) (ha2 : a.2 ≤ capK) (hb1 : b.1 ≤ 4) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl .bytesAppend8)) (a, b) :=
  ⟨cap_fits_small hB (by have := hB.2.1; change a.2 + 72 ≤ _; omega),
   hB.fits_opIo (by
    change (((32 * max a.1 b.1 + 31) / 32 + 1) + ((8 * max a.1 b.1 + 31) / 32 + 1) + 1 +
      ((32 * (max a.1 b.1 + 2) + 31) / 32 + 1)) + 1 ≤ _
    omega)⟩

private theorem fit_signalMsgParse {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (s : ℕ × ℕ) (hs1 : s.1 ≤ capK + 8) (hs2 : s.2 ≤ capK + 100) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl .signalMsgParse)) s := by
  have hc0 : Fits w (capK + 100) := cap_fits_small hB (by have := hB.2.1; omega)
  have hc8 : Fits w 8 := cap_fits_small hB (by have := hB.2.1; omega)
  have hc32 : Fits w 32 := cap_fits_small hB (by have := hB.2.1; omega)
  have hc256 : Fits w 256 := cap_fits_small hB (by have := hB.2.1; omega)
  have hcs : Fits w s.2 := lt_of_le_of_lt hs2 hc0
  refine ⟨⟨⟨hc8, hc256, hc32, hc32⟩, hcs, hcs, hcs⟩, hB.fits_opIo ?_⟩
  change (((32 * s.1 + 31) / 32 + 1) +
    ((1 + (2 + (1 + 1 + 1) + 1) + 1 +
      (((32 * (s.1 + (ℓ / 32 + 18)) + 31) / 32 + 1) +
        (((32 * (s.1 + (ℓ / 32 + 18)) + 31) / 32 + 1) +
          (((32 * (s.1 + (ℓ / 32 + 18)) + 31) / 32 + 1 + 1) + 1) + 1) + 1)) + 1)) + 1 ≤ _
  omega

private theorem fit_bytesLen32 {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (s : ℕ × ℕ) (hs1 : s.1 ≤ capK + 2) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl (.bytesLen 32))) s :=
  ⟨cap_fits_small hB (by change 32 * s.1 ≤ _; have := hB.2.1; omega),
   hB.fits_opIo (by
    have hb32 : ReductionDsl.bits 32 = 6 := by decide
    change (((32 * s.1 + 31) / 32 + 1) +
      ((s.1 + ((32 + 31) / 32 + ReductionDsl.bits 32 + 1)) / 256 + 1)) + 1 ≤ _
    rw [hb32]; omega)⟩

private theorem fit_bytesTake32 {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (n : ℕ) (s : ℕ × ℕ) (hn : ReductionDsl.bits n ≤ capK + 2) (hs1 : s.1 ≤ capK + 2)
    (hs2 : s.2 ≤ capK) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl (.bytesTake 32))) (n, s) :=
  ⟨cap_fits_small hB (by
    have h1 : min (9 * n + 1) s.2 ≤ s.2 := Nat.min_le_right _ _
    have := hB.2.1; change min (9 * n + 1) s.2 ≤ _; omega),
   hB.fits_opIo (by
    change (((max (ReductionDsl.bits n) s.1 / 256 + 1) +
      ((32 * max (ReductionDsl.bits n) s.1 + 31) / 32 + 1) + 1) +
      ((32 * (max (ReductionDsl.bits n) s.1 + (32 + 1)) + 31) / 32 + 1)) + 1 ≤ _
    omega)⟩

private theorem fit_bytesDrop32 {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (n : ℕ) (s : ℕ × ℕ) (hn : ReductionDsl.bits n ≤ capK + 2) (hs1 : s.1 ≤ capK + 2)
    (hs2 : s.2 ≤ capK) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl (.bytesDrop 32))) (n, s) :=
  ⟨cap_fits_small hB (by change s.2 ≤ _; have := hB.2.1; omega),
   hB.fits_opIo (by
    change (((max (ReductionDsl.bits n) s.1 / 256 + 1) +
      ((32 * max (ReductionDsl.bits n) s.1 + 31) / 32 + 1) + 1) +
      ((32 * (max (ReductionDsl.bits n) s.1 + (32 + 1)) + 31) / 32 + 1)) + 1 ≤ _
    omega)⟩

private theorem fit_bytesTakeK32_8 {capK u qR j capN : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (s : ℕ × ℕ) (hs1 : s.1 ≤ capK + 2) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capK capN opW) (.inl (.inl (.bytesTakeK 32 8))) s :=
  ⟨cap_fits_small hB (by
    have h1 : min (9 * 8 + 1) s.2 ≤ 73 := Nat.min_le_left _ _
    have := hB.2.1; change min (9 * 8 + 1) s.2 ≤ _; omega),
   hB.fits_opIo (by
    change (((32 * s.1 + 31) / 32 + 1) + ((8 * (s.1 + (32 + 8)) + 31) / 32 + 1)) + 1 ≤ _
    omega)⟩

end FitHelpers

private theorem initHybSessStExpr_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) :
    initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam =
      (.pair (.pair (.pair (.pair (.pair (.var .zero) (.nat 0)) (.pair .none (.nat 0)))
        (.pair (.bool false) (.pair (.bool false) (.bool false))))
        (.pair (.pair .nil .nil) (.pair (.pair (.nat 0) (.tconst .none))
          (.pair .none (.tconst (.bool false)))))) (.inl .unit)) := rfl

theorem initRealSessComp_sessOK {Bbool : ℕ} (capK u maxNat : ℕ)
    {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    (hBool : Wdf.s UniformSamplerTag.bool () ≤ Bbool) :
    SessOK w (aEnc ℓ Pt) Af Wdf (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (initRealSessComp ℓ Pt C Dh encPt encT idOf lam))
      (fun _ s => HybSessInv (ℓ := ℓ) (Pt := Pt) capK u maxNat s) Bbool := by
  dsimp only [initRealSessComp]
  rw [initHybSessStExpr_eq]
  have h0 : Fits w 0 := Nat.two_pow_pos w
  refine (SessOK.liftRe_bind (Bc := 0 + Bbool) (Bk := 0)
    (SessOK.liftRe_sample_bool (Be := 0) (Bs := Bbool) .unit rfl
      (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hBool⟩)
      (fun _ _ _ _ _ => ⟨trivial, trivial⟩))
    (SessOK.liftRe_ret (B := 0) _ (by unfold LiftQFree; rw [LiftReExprSOK.qFree_liftReX_eq]; rfl)
      (fun _ _ _ => by simp [exprFitsW, Fits, liftReX, h0])
      (fun ρ _ _ => by
        rcases ρ with _ | ⟨b, _⟩
        exact HybSessInv.init (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) capK u maxNat b)
      (fun _ _ _ => by
        change 0 ≤ 0; exact Nat.zero_le _))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem initSlotSessComp_sessOK {Bbool : ℕ} (capK u maxNat : ℕ)
    {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    (hBool : Wdf.s UniformSamplerTag.bool () ≤ Bbool) :
    SessOK w (aEnc ℓ Pt) Af Wdf (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)))
      (fun _ st => SlotSessInv (ℓ := ℓ) (Pt := Pt) capK u maxNat st) Bbool := by
  dsimp only [initSlotSessComp]
  have heq : (.pair (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam)
      (.tconst (emptySaltSlotAtomExpr ℓ Pt C Dh encPt encT lam)) :
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.bool] (slotSessStTy ℓ Pt)) =
      .pair
        (.pair (.pair (.pair (.pair (.pair (.var .zero) (.nat 0)) (.pair .none (.nat 0)))
          (.pair (.bool false) (.pair (.bool false) (.bool false))))
          (.pair (.pair .nil .nil) (.pair (.pair (.nat 0) (.tconst .none))
            (.pair .none (.tconst (.bool false)))))) (.inl .unit))
        (.tconst (.pair .none .nil)) := rfl
  rw [heq]
  have h0 : Fits w 0 := Nat.two_pow_pos w
  refine (SessOK.liftRe_bind (Bc := 0 + Bbool) (Bk := 0)
    (SessOK.liftRe_sample_bool (Be := 0) (Bs := Bbool) .unit rfl
      (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hBool⟩)
      (fun _ _ _ _ _ => ⟨trivial, trivial⟩))
    (SessOK.liftRe_ret (B := 0) _ (by unfold LiftQFree; rw [LiftReExprSOK.qFree_liftReX_eq]; rfl)
      (fun _ _ _ => by simp [exprFitsW, Fits, liftReX, h0])
      (fun ρ _ _ => by
        rcases ρ with _ | ⟨b, _⟩
        exact ⟨HybSessInv.init (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) capK u maxNat b,
          fun _ => SaltSlotInv.empty capK u maxNat⟩)
      (fun _ _ _ => by
        change 0 ≤ 0; exact Nat.zero_le _))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Lifted `SessOK` for `ensureSessInit mkInit`: preserves state invariant `SInv` whether `optSt`
is `none` (calls `mkInit`) or `some s`. -/
theorem ensureSessInit_sessOK {sTy : Ty (atomicSig ℓ Pt)}
    {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {SInv : sTy.denote → Prop} {Binit : ℕ}
    (hInit : SessOK w (aEnc ℓ Pt) Af Wdf (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 mkInit) (fun _ s => SInv s) Binit) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.opt sTy] => ∀ s, envHd ρ = some s → SInv s)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (ensureSessInit ℓ Pt C Dh encPt encT lam mkInit))
      (fun _ s => SInv s) Binit := by
  dsimp only [ensureSessInit]
  have hNone : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.opt sTy] => (∀ s, envHd ρ = some s → SInv s) ∧ envHd ρ = none)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (mkInit.renameM renEmpty))
      (fun _ s => SInv s) Binit :=
    SessOK.liftRe_renameM renEmpty hInit (fun ρ' _ _ =>
      ⟨.nil, trivial, trivial, fun _ v => False.elim (by cases v), fun _ hy => hy⟩)
  have hSome : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ' : Env [sTy, .opt sTy] =>
        (∀ s, envHd (envTl ρ') = some s → SInv s) ∧ envHd (envTl ρ') = some (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.ret (.var .zero)))
      (fun _ s => SInv s) 0 :=
    SessOK.liftRe_ret (B := 0) _ rfl
      (fun _ _ _ => by simp [exprFitsW])
      (fun ρ' h _ => by rcases ρ' with _ | ⟨s, _ | ⟨o, _⟩⟩; exact h.1 s h.2)
      (fun _ _ _ => Nat.zero_le _)
  refine (LiftReTabledSOK.SessOK.liftRe_caseOpt_any (Be := 0) (Bn := Binit) (Bs := 0)
    (.var .zero)
    (SessOK.liftRe_ret (B := 0) (Q := fun ρ y => envHd ρ = y) _ rfl
      (fun _ _ _ => by simp [exprFitsW])
      (fun ρ _ _ => by rcases ρ with _ | ⟨o, _⟩; rfl)
      (fun _ _ _ => Nat.zero_le _))
    hNone hSome).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Generic `sampleU64Comp` certificate on `fsaeadHeaderIface ℓ Pt` (pure `bv128` sample + `bytesTakeK`). -/
theorem sampleU64Comp_sessOK {Γ : List (Ty (atomicSig ℓ Pt))}
    {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {capK u qR j Bs128 : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hs : Wdf.s (UniformSamplerTag.base AtomicBaseUnif.bv128) () ≤ Bs128)
    (h128 : ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv128) ()), ValFitsW w (aEnc ℓ Pt) BV128 y)
    (εTail : AEnv Γ) (Bret : ℕ)
    (hBret : aWorkL w (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW)
      (.cons (capK + 2, capK) εTail)
      (liftFsExpr (opPure ℓ Pt C encT .bytesToU64Le
        (opPure ℓ Pt C encT (.bytesTakeK 16 8)
          (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))) ≤ Bret) :
    SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ : Env Γ => EnvSat (aEnc ℓ Pt) εTail ρ)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (sampleU64Comp ℓ Pt C encT
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
      (fun _ _ => True) (Bs128 + Bret) := by
  dsimp only [sampleU64Comp, liftFsCoinComp, liftBaseSamp]
  have h128K : 128 ≤ capK := by have := hB.2.1; omega
  have hret := liftReE_sound (RouterHooks capK (maxWNat w) opW) hH
    (liftFsExpr (opPure ℓ Pt C encT .bytesToU64Le
      (opPure ℓ Pt C encT (.bytesTakeK 16 8)
        (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero)))))
    (.cons (capK + 2, capK) εTail)
    ⟨⟨⟨trivial, fit_bv128ToBytes16 hB opW (capK + 2, capK) le_rfl⟩,
      fit_bytesTakeK16_8 hB opW (1, 9 * 16 + 1) (by omega) (by omega)⟩,
      fit_bytesToU64Le hB opW (1, min (9 * 8 + 1) (9 * 16 + 1)) (by omega)⟩
  refine (SessOK.liftRe_bind (Bc := 0 + Bs128) (Bk := Bret)
    (Qb := fun _ _ => True)
    (SessOK.liftRe_sample_bv128 (Be := 0) (Bs := Bs128) .unit rfl
      (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hs⟩)
      (fun _ _ _ y hy => ⟨h128 y hy, sat_bv128 h128K y⟩))
    (hret.conseq
      (P' := fun ρ' : Env (BV128 :: Γ) =>
        EnvSat (aEnc ℓ Pt) εTail (envTl ρ') ∧
          Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) (envHd ρ'))
      (Q' := fun _ _ => True)
      (fun ρ' h => by rcases ρ' with _ | ⟨x, ρ⟩; exact ⟨h.2, h.1⟩)
      (fun _ _ _ _ => trivial) hBret)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- Generic `sampleMsgKeyComp` certificate (`derivedMsgKeysT`, 2× `bv256` + 1× `bv128`). -/
theorem sampleMsgKeyComp_sessOK {Γ : List (Ty (atomicSig ℓ Pt))}
    {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {capK Bs128 Bs256 : ℕ} (hK : 256 ≤ capK)
    (hs128 : Wdf.s (UniformSamplerTag.base AtomicBaseUnif.bv128) () ≤ Bs128)
    (hs256 : Wdf.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs256)
    (h128 : ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv128) ()), ValFitsW w (aEnc ℓ Pt) BV128 y)
    (h256 : ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ()), ValFitsW w (aEnc ℓ Pt) BV256 y) :
    SessOK w (aEnc ℓ Pt) Af Wdf (fun _ : Env Γ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (sampleMsgKeyComp ℓ Pt C encT
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
      (fun _ mk => Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) mk)
      (Bs256 + Bs128 + Bs256) := by
  dsimp only [sampleMsgKeyComp, liftFsCoinComp, liftBaseSamp]
  refine (SessOK.liftRe_bind (Bc := 0 + Bs256) (Bk := (0 + Bs128) + ((0 + Bs256) + 0))
    (SessOK.liftRe_sample_bv256 (Be := 0) (Bs := Bs256) .unit rfl
      (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hs256⟩)
      (fun _ _ _ y hy => ⟨h256 y hy, trivial⟩))
    (SessOK.liftRe_bind (Bc := 0 + Bs128) (Bk := (0 + Bs256) + 0)
      (SessOK.liftRe_sample_bv128 (Be := 0) (Bs := Bs128) .unit rfl
        (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hs128⟩)
        (fun _ _ _ y hy => ⟨h128 y hy, trivial⟩))
      (SessOK.liftRe_bind (Bc := 0 + Bs256) (Bk := 0)
        (SessOK.liftRe_sample_bv256 (Be := 0) (Bs := Bs256) .unit rfl
          (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hs256⟩)
          (fun _ _ _ y hy => ⟨h256 y hy, trivial⟩))
        (SessOK.liftRe_ret (B := 0) _ rfl
          (fun _ _ _ => by change ((True ∧ True) ∧ True); exact ⟨⟨trivial, trivial⟩, trivial⟩)
          (fun ρ _ _ => by
            rcases ρ with _ | ⟨macK, _ | ⟨iv, _ | ⟨ek, _⟩⟩⟩
            exact ⟨⟨sat_bv256 hK ek, sat_bv128 (by omega) iv⟩, sat_bv256 hK macK⟩)
          (fun _ _ _ => Nat.zero_le _))))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

end MacroCerts

/-! ## 6. Atomic Macro Expression Certificates (`liftReE_sound` via `RouterHooks`) -/

section MacroExprCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

/-- Reusable unary macro `aExprL` soundness certificate:
`chainGenExpr` (`BV256 → BV256 × BV256`, 2× `hmacSha256Op 1`). -/
theorem chainGenExpr_aOk {capK u qR j : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) :
    (aExprL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      capK (maxWNat w) opW)
      (.cons (capK + 2, capK) .nil)
      (liftFsExpr (chainGenExpr ℓ Pt C encT (.var .zero)))).2 :=
  ⟨trivial,
    ⟨⟨⟨trivial, ⟨trivial, fit_bytesLit hB opW 1 _ (by simp) (by decide)⟩⟩, trivial⟩,
     ⟨⟨trivial, ⟨trivial, fit_bytesLit hB opW 1 _ (by simp) (by decide)⟩⟩, trivial⟩⟩⟩

theorem chainGenExpr_sessOK {capK u qR j : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [BV256] => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ))
      (liftReE C K Dh encPt encT decT lam I hw0
        (liftFsExpr (chainGenExpr ℓ Pt C encT (.var .zero))))
      (fun _ p => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) p.1 ∧
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) p.2)
      (aWorkL w (RouterHooks capK (maxWNat w) opW) (.cons (capK + 2, capK) .nil)
        (liftFsExpr (chainGenExpr ℓ Pt C encT (.var .zero)))) := by
  have hs := liftReE_sound (RouterHooks capK (maxWNat w) opW) hH
    (liftFsExpr (chainGenExpr ℓ Pt C encT (.var .zero)))
    (.cons (capK + 2, capK) .nil) (chainGenExpr_aOk hB opW)
  exact hs.conseq (fun ρ h => by rcases ρ with _ | ⟨x, _ | _⟩; exact ⟨h, trivial⟩)
    (fun _ y _ hy => hy) le_rfl

/-- `eqPlainExpr` (`PlainT × PlainT → Bool`, pure). -/
theorem eqPlainExpr_sessOK {capK u qR j : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod PlainT PlainT] =>
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2)
      (liftReE C K Dh encPt encT decT lam I hw0
        (liftFsExpr (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
      (fun _ _ => True)
      (aWorkL w (RouterHooks capK (maxWNat w) opW)
        (.cons ((capK + 2, capK), (capK + 2, capK)) .nil)
        (liftFsExpr (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) := by
  refine (liftReE_sound (RouterHooks capK (maxWNat w) opW) hH
    (liftFsExpr (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
    (.cons ((capK + 2, capK), (capK + 2, capK)) .nil) ?_).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨a, b⟩, _ | _⟩; exact ⟨⟨h.1, h.2⟩, trivial⟩)
    (fun _ _ _ _ => trivial) le_rfl
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, hB.fits_opIo ?_⟩⟩
  change (((max (capK + 2) (capK + 2) + 1) + (max (capK + 2) (capK + 2) + 1) + 1) + 1) + 1 ≤ _
  omega

/-- `eqSaltExpr` (`BV256 × BV256 → Bool`, pure). -/
theorem eqSaltExpr_sessOK {capK u qR j : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 BV256] =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2)
      (liftReE C K Dh encPt encT decT lam I hw0
        (liftFsExpr (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
      (fun _ _ => True)
      (aWorkL w (RouterHooks capK (maxWNat w) opW)
        (.cons ((capK + 2, capK), (capK + 2, capK)) .nil)
        (liftFsExpr (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) := by
  refine (liftReE_sound (RouterHooks capK (maxWNat w) opW) hH
    (liftFsExpr (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
    (.cons ((capK + 2, capK), (capK + 2, capK)) .nil) ?_).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨a, b⟩, _ | _⟩; exact ⟨⟨h.1, h.2⟩, trivial⟩)
    (fun _ _ _ _ => trivial) le_rfl
  exact ⟨⟨trivial, trivial⟩, (fit_fixedEq hB opW).2.2.2.1 _⟩

/-- `saltOfSlotAdExpr` (`slotAdT → BV256`, projection-only, zero ops). -/
theorem saltOfSlotAdExpr_sessOK {capK : ℕ} :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
      (liftReE C K Dh encPt encT decT lam I hw0
        (liftFsExpr (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))))
      (fun _ s => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) s) 0 :=
  SessOK.liftRe_ret (B := 0) _ rfl
    (fun _ _ _ => by simp [exprFitsW, saltOfSlotAdExpr, liftFsExpr, liftReX])
    (fun ρ h _ => by
      rcases ρ with _ | ⟨ad, _⟩
      exact h.2.2.2.2.1)
    (fun _ _ _ => Nat.zero_le _)

set_option maxHeartbeats 800000 in
/-- Macro `aExprL` checker helper: expands `aExprL` on one macro in `FsAtomicOps` using `fs_aexprL`. -/
theorem lPubOfExpr_sessOK {capK u qR j : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [wireSaltCtT] =>
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) (envHd ρ))
      (liftReE C K Dh encPt encT decT lam I hw0
        (liftFsExpr (lPubOfExpr ℓ Pt C encT (.var .zero))))
      (fun _ o => Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capK + 72)) o)
      (aWorkL w (RouterHooks capK (maxWNat w) opW) (.cons (wireSaltCtShp capK) .nil)
        (liftFsExpr (lPubOfExpr ℓ Pt C encT (.var .zero)))) := by
  have hKlo := hB.2.1
  have hbytes : ∀ (bs : Bytes),
      (aEnc ℓ Pt (.bytes 32) bs).length ≤ capK + 72 →
      Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 72 + 2, capK + 72) bs := by
    intro bs hlen
    rw [aEnc_bytes_length] at hlen
    exact ⟨by change (bs.length + 31) / 32 ≤ capK + 72 + 2; omega, by
      rw [aEnc_bytes_length]; exact hlen⟩
  refine (liftReE_sound (RouterHooks capK (maxWNat w) opW) hH
    (liftFsExpr (lPubOfExpr ℓ Pt C encT (.var .zero)))
    (.cons (wireSaltCtShp capK) .nil) ?_).conseq
    (fun ρ h => by rcases ρ with _ | ⟨x, _ | _⟩; exact ⟨h, trivial⟩)
    (fun _ o _ ho => by
      rcases o with _ | ⟨pn, pq, salt, addrs⟩
      · exact trivial
      · refine ⟨sat_u32 (by omega) pn, hbytes pq ?_, sat_bv256 (by omega) salt, ?_⟩
        · exact ho.2.1.2
        · cases addrs with
          | none => exact trivial
          | some a => exact hbytes a ho.2.2.2.2) le_rfl
  exact ⟨trivial,
    ⟨⟨⟨⟨trivial, ⟨trivial, fit_bytesLit hB opW 8 (List.replicate 8 0#8) (by simp) (by decide)⟩⟩,
        fit_bytesAppend8 hB opW _ _ le_rfl le_rfl (by
          change ((List.replicate 8 0#8).length + 8 - 1) / 8 ≤ 4
          simp only [List.length_replicate]; omega)⟩,
      fit_signalMsgParse hB opW _ (by change max (capK + 2) ((8 + 8 - 1) / 8) + 2 ≤ _; omega)
        (by change capK + 72 ≤ _; omega)⟩,
     trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩

/-- Canonical `Shp` for `wireSignalHdrT` (`(sHdr, (pq, addrs))`). -/
@[expose] def wireSignalHdrShp (K : ℕ) : Shp (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)) :=
  ofCaps K 0 0 wireSignalHdrT

/-- `lHeaderExpr` (`slotAdT → wireSignalHdrT`, uses `opPtEncPk`). -/
theorem lHeaderExpr_sessOK {capK u qR j : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [slotAdT] =>
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
      (liftReE C K Dh encPt encT decT lam I hw0
        (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var .zero))))
      (fun _ h => Sat (aEnc ℓ Pt) wireSignalHdrT (wireSignalHdrShp capK) h)
      (aWorkL w (RouterHooks capK (maxWNat w) opW) (.cons (slotAdShp capK (maxWNat w)) .nil)
        (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var .zero)))) := by
  have hKlo := hB.2.1
  have hbm : ReductionDsl.bits (maxWNat w) ≤ w := bits_maxWNat hw0
  have hq : 256 * (w + 64) * (w + 64) < 2 ^ w := pow2_ge_mul_sq hB.1
  refine (liftReE_sound (RouterHooks capK (maxWNat w) opW) hH
    (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var .zero)))
    (.cons (slotAdShp capK (maxWNat w)) .nil) ?_).conseq
    (fun ρ h => by rcases ρ with _ | ⟨x, _ | _⟩; exact ⟨h, trivial⟩)
    (fun _ y _ hy => by
      rcases y with ⟨⟨ver, rk, ctr, pctr⟩, pq, addrs⟩
      exact ⟨⟨sat_u8 (by omega) ver, sat_pk (by omega) rk,
        sat_u32 (by omega) ctr, sat_u32 (by omega) pctr⟩, ⟨hy.2.1, hy.2.2⟩⟩) le_rfl
  have h1 : Fits w 1 := cap_fits_small hB (by omega)
  exact ⟨trivial,
    ⟨⟨⟨trivial, fit_u8Lit hB opW _⟩,
      ⟨⟨trivial, fit_pkLit hB opW _ _, ⟨trivial, trivial⟩⟩,
       ⟨⟨⟨trivial, h1⟩, fit_u32OfNat hB opW (maxWNat w) hbm⟩, trivial⟩⟩⟩,
     ⟨trivial, trivial⟩⟩⟩

/-- `signalEncodeSerOnlyExpr` (`wireSignalHdrT × B 32 → B 32`, uses `opSym .signalMsgEncode`). -/
theorem signalEncodeSerOnlyExpr_sessOK {capK u qR j : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod wireSignalHdrT (ReductionDsl.B 32)] =>
        Sat (aEnc ℓ Pt) wireSignalHdrT (wireSignalHdrShp capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) (envHd ρ).2)
      (liftReE C K Dh encPt encT decT lam I hw0
        (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT)))
      (fun _ ser => Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) ser)
      (aWorkL w (RouterHooks capK (maxWNat w) opW)
        (.cons (wireSignalHdrShp capK, (capK + 2, capK)) .nil)
        (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT))) := by
  have hKlo := hB.2.1
  have h8 : Fits w 8 := cap_fits_small hB (by omega)
  have h96 : Fits w 96 := cap_fits_small hB (by omega)
  have h128 : Fits w 128 := cap_fits_small hB (by omega)
  have hb96 : ReductionDsl.bits 96 ≤ capK + 2 := by
    have : ReductionDsl.bits 96 = 7 := by decide
    omega
  have hb128 : ReductionDsl.bits 128 ≤ capK + 2 := by
    have : ReductionDsl.bits 128 = 8 := by decide
    omega
  have hb32 : ReductionDsl.bits (32 * (capK + 2)) ≤ capK + 2 :=
    (bits_mul32_le (by omega)).trans (by omega)
  refine liftReE_sound_le (RouterHooks capK (maxWNat w) opW) hH
    (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT))
    (.cons (wireSignalHdrShp capK, (capK + 2, capK)) .nil) (capK + 2, capK) _
    (fun ρ h _ => by rcases ρ with _ | ⟨⟨hdr, body⟩, _ | _⟩; exact ⟨⟨h.1, h.2⟩, trivial⟩)
    ?_ ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩ le_rfl
  exact
    ⟨⟨⟨trivial,
       ⟨trivial,
        ⟨⟨h96, trivial⟩, fit_bytesTake32 hB opW 96 (capK + 2, capK) hb96 le_rfl le_rfl⟩,
        ⟨trivial, trivial, ⟨⟨h128, trivial⟩,
          fit_bytesTake32 hB opW 128 (capK + 2, capK) hb128 le_rfl le_rfl⟩⟩,
        fit_idKeyLit hB opW _ _, fit_idKeyLit hB opW _ _,
        ⟨trivial, fit_bv256Lit hB opW _⟩⟩⟩, trivial⟩,
     ⟨⟨⟨⟨trivial, fit_bytesLen32 hB opW (capK + 2, capK) le_rfl⟩, h8⟩, trivial⟩,
      fit_bytesTake32 hB opW (32 * (capK + 2)) (capK + 2, capK) hb32 le_rfl le_rfl⟩⟩

/-- `aeadKEncExpr` (`derivedMsgKeysT × (slotAdT × PlainT) → wireSaltCtT`). -/
theorem aeadKEncExpr_sessOK {capK u qR j : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT PlainT)] =>
        Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2)
      (liftReE C K Dh encPt encT decT lam I hw0
        (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf)))
      (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
      (aWorkL w (RouterHooks capK (maxWNat w) opW)
        (.cons (ofCaps capK 0 0 derivedMsgKeysT,
          (slotAdShp capK (maxWNat w), (capK + 2, capK))) .nil)
        (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf))) := by
  have hKlo := hB.2.1
  have hbm : ReductionDsl.bits (maxWNat w) ≤ w := bits_maxWNat hw0
  have hb96 : ReductionDsl.bits 96 ≤ 8 := by decide
  have hb128 : ReductionDsl.bits 128 ≤ 9 := by decide
  have hb32 : ReductionDsl.bits (32 * (capK + 2)) ≤ capK := bits_mul32_le (by omega)
  refine (liftReE_sound (RouterHooks capK (maxWNat w) opW) hH
    (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf))
    (.cons (ofCaps capK 0 0 derivedMsgKeysT,
      (slotAdShp capK (maxWNat w), (capK + 2, capK))) .nil) ?_).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨mk, ad, m⟩, _ | _⟩; exact ⟨⟨h.1, h.2.1, h.2.2⟩, trivial⟩)
    (fun _ y _ hy => by
      rcases y with ⟨⟨ser, tag⟩, salt⟩
      refine ⟨⟨?_, sat_u64 (by omega) tag⟩, sat_bv256 (by omega) salt⟩
      exact sat_mono (aEnc ℓ Pt) (ReductionDsl.B 32) _ (capK + 2, capK) ser
        ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩ hy.1.1) le_rfl
  have h1 : Fits w 1 := cap_fits_small hB (by omega)
  have h2 : Fits w 2 := cap_fits_small hB (by omega)
  have h8 : Fits w 8 := cap_fits_small hB (by omega)
  have h96 : Fits w 96 := cap_fits_small hB (by omega)
  have h128 : Fits w 128 := cap_fits_small hB (by omega)
  have hb96' : ReductionDsl.bits 96 ≤ capK + 2 := by
    have : ReductionDsl.bits 96 = 7 := by decide
    omega
  have hb128' : ReductionDsl.bits 128 ≤ capK + 2 := by
    have : ReductionDsl.bits 128 = 8 := by decide
    omega
  have hb32' : ReductionDsl.bits (32 * (capK + 2)) ≤ capK + 2 := hb32.trans (by omega)
  exact
    ⟨⟨⟨⟨⟨trivial, fit_u8Lit hB opW _⟩,
        ⟨⟨trivial, fit_pkLit hB opW _ _, ⟨trivial, trivial⟩⟩,
         ⟨⟨⟨trivial, h1⟩, fit_u32OfNat hB opW (maxWNat w) hbm⟩, trivial⟩⟩⟩,
       ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩,
        ⟨⟨h96, trivial⟩, fit_bytesTake32 hB opW 96 (capK + 2, capK) hb96' le_rfl le_rfl⟩,
        ⟨trivial, trivial, ⟨⟨h128, trivial⟩,
          fit_bytesTake32 hB opW 128 (capK + 2, capK) hb128' le_rfl le_rfl⟩⟩,
        ⟨⟨⟨h2, trivial⟩, h1⟩,
          ⟨fit_idKeyLit hB opW _ _, fit_idKeyLit hB opW _ _⟩,
          ⟨fit_idKeyLit hB opW _ _, fit_idKeyLit hB opW _ _⟩⟩,
        ⟨⟨⟨h2, trivial⟩, h1⟩,
          ⟨fit_idKeyLit hB opW _ _, fit_idKeyLit hB opW _ _⟩,
          ⟨fit_idKeyLit hB opW _ _, fit_idKeyLit hB opW _ _⟩⟩,
        trivial⟩⟩, trivial⟩,
     ⟨⟨⟨⟨⟨⟨trivial, fit_bytesLen32 hB opW (capK + 2, capK) le_rfl⟩, h8⟩, trivial⟩,
        fit_bytesTake32 hB opW (32 * (capK + 2)) (capK + 2, capK) hb32' le_rfl le_rfl⟩,
       ⟨⟨⟨⟨⟨⟨trivial, fit_bytesLen32 hB opW (capK + 2, capK) le_rfl⟩, h8⟩, trivial⟩,
          fit_bytesDrop32 hB opW (32 * (capK + 2)) (capK + 2, capK) hb32' le_rfl le_rfl⟩,
         fit_bytesTakeK32_8 hB opW (capK + 2, capK) le_rfl⟩,
        fit_bytesToU64Le hB opW (1, min (9 * 8 + 1) capK) (by omega)⟩⟩,
      trivial⟩⟩

/-- `aeadKDecExpr` (`derivedMsgKeysT × (slotAdT × wireSaltCtT) → Option PlainT`). -/
theorem aeadKDecExpr_sessOK {capK u qR j : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) (envHd ρ).2.2)
      (liftReE C K Dh encPt encT decT lam I hw0
        (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf)))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op)
      (aWorkL w (RouterHooks capK (maxWNat w) opW)
        (.cons (ofCaps capK 0 0 derivedMsgKeysT,
          (slotAdShp capK (maxWNat w), wireSaltCtShp capK)) .nil)
        (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf))) := by
  have hKlo := hB.2.1
  have hbm : ReductionDsl.bits (maxWNat w) ≤ w := bits_maxWNat hw0
  refine (liftReE_sound (RouterHooks capK (maxWNat w) opW) hH
    (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf))
    (.cons (ofCaps capK 0 0 derivedMsgKeysT,
      (slotAdShp capK (maxWNat w), wireSaltCtShp capK)) .nil) ?_).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨mk, ad, ct⟩, _ | _⟩; exact ⟨⟨h.1, h.2.1, h.2.2⟩, trivial⟩)
    (fun _ y _ _ => by cases y with | none => exact trivial | some p => exact sat_plain (by omega) p)
    le_rfl
  have h1 : Fits w 1 := cap_fits_small hB (by omega)
  have h2 : Fits w 2 := cap_fits_small hB (by omega)
  have hfe := fit_fixedEq (capN := maxWNat w) hB opW
  exact
    ⟨⟨⟨⟨trivial, ⟨trivial, fit_bytesLit hB opW 8 (List.replicate 8 0#8) (by simp) (by decide)⟩⟩,
        fit_bytesAppend8 hB opW _ _ le_rfl le_rfl (by
          change ((List.replicate 8 0#8).length + 8 - 1) / 8 ≤ 4
          simp only [List.length_replicate]; omega)⟩,
      fit_signalMsgParse hB opW _ (by change max (capK + 2) ((8 + 8 - 1) / 8) + 2 ≤ _; omega)
        (by change capK + 72 ≤ _; omega)⟩,
     trivial,
     ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, fit_u64LeBytes hB opW (capK + 2, capK) le_rfl⟩⟩,
          fit_bytesAppend8 hB opW _ _ le_rfl le_rfl (by change 1 ≤ 4; omega)⟩,
         ⟨trivial,
          ⟨⟨⟨h2, trivial⟩, h1⟩,
            ⟨fit_idKeyLit hB opW _ _, fit_idKeyLit hB opW _ _⟩,
            ⟨fit_idKeyLit hB opW _ _, fit_idKeyLit hB opW _ _⟩⟩,
          ⟨⟨⟨h2, trivial⟩, h1⟩,
            ⟨fit_idKeyLit hB opW _ _, fit_idKeyLit hB opW _ _⟩,
            ⟨fit_idKeyLit hB opW _ _, fit_idKeyLit hB opW _ _⟩⟩,
          trivial⟩⟩, trivial⟩,
       ⟨⟨⟨trivial, trivial⟩,
         ⟨trivial,
          ⟨⟨⟨trivial, fit_u8Lit hB opW _⟩,
            ⟨⟨trivial, fit_pkLit hB opW _ _, ⟨trivial, trivial⟩⟩,
             ⟨⟨⟨trivial, h1⟩, fit_u32OfNat hB opW (maxWNat w) hbm⟩, trivial⟩⟩⟩,
           ⟨trivial, trivial⟩⟩⟩⟩,
        ⟨⟨⟨trivial, trivial⟩, hfe.1 _⟩,
         ⟨⟨⟨trivial, trivial⟩, hfe.2.2.2.2 _⟩,
          ⟨⟨⟨trivial, trivial⟩, hfe.2.1 _⟩,
           ⟨⟨⟨trivial, trivial⟩, hfe.2.1 _⟩,
            ⟨⟨⟨trivial, trivial⟩, fit_bytesEq32 hB opW _ _
              (by change max (capK + 2) (((List.replicate 8 0#8).length + 8 - 1) / 8) + 2 ≤ _
                  simp only [List.length_replicate]; omega)
              (by change capK + 2 ≤ _; omega)⟩,
             ⟨trivial, ⟨trivial, trivial, trivial⟩,
              ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, fit_bytesEq32 hB opW _ _
                (by change max (capK + 2) (((List.replicate 8 0#8).length + 8 - 1) / 8) + 2 ≤ _
                    simp only [List.length_replicate]; omega)
                (by change capK + 2 ≤ _; omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, trivial⟩⟩

end MacroExprCerts

end Computational.Proofs.WordRAM.Session.RouterMacroCerts
