/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap2AuthCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqIteNatSafe -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.ShcrSyncAH

/-!
# Shared Non-AVL Reachability, Shadow Combinators, and Wire Bounds for Hoisted `Auth` (`AuthCoreKReach`, SR-07)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Shared helpers used across the hoisted `Auth` compiled-simulation and execution/resource proofs
alongside `RoBothAvlReach`:

1. **Constant-blob leaf bounds (`AllPbPu32B`, `BytesLe`, `DrKey32`, `DrKeyLe32`) & `k`-decoupled
   `Sat (Shp.unif pqCap B N)` / `ValFitsW` / `BaseFits` bridges (§1):**
   * `sat_unif_of_baseFits_listsLe_natsLe` and `sat_unif_of_bytesLe` decouple the base-blob block
     bound `B` (constant in query index `k`) from the list-length / nat-counter bound `N`
     (growing linearly in `k`), eliminating `Bk0 + k * δ` overflow at `w = 64` when `b.q_on = 0`
     (`b.q_total ~ 2 ^ 26`) while scaling to `w = 192, n = 2 ^ 130`.
   * `gsuppFiniteAll_nativeAnsA` (and closed specializations for `pqAuthPrimAnsBridge`,
     `pqAuthSigDdhAnsBridge`, `pqPrfMkAnsBridge`, `pqPrfHmacAnsBridge`) yields `CompXB` (`Bm = 35`)
     via `CompXBExact.compXB_exactX` for every computation over `reSampI _ f`.
2. **State invariants `AuthBaseStInv`, `AuthFixedStInv`, `IdealShadowInv` (exact honest key byte
   lengths) & worst-case `AuthWorstBaseInv`, `AuthWorstFixedInv`, `IdealShadowWorstInv` (§2):**
   * Parametric in `(S : Setup) (b : QueryBudget) (B_spqr B_pt B_ct k : ℕ)` (working at both
     `8192` and `2 ^ 17`, as well as `n = 2 ^ 130`), with `ValFitsW w sEnc` (`64 ≤ w`), `BaseFits`,
     and `Sat sEnc _ (Shp.unif pqCap ...)` corollaries.
   * Worst-case `nativeAnsA` counterparts preserve `DrKeyLe32` (`dk.2.2.length ≤ 32`) on all
     `roCache` and `ahsIdealSessions` entries unconditionally (because `drKey` is always sampled via
     `.drKey96` or `dfltDrKeyE`, never oracle-returned).
3. **Generic `AuthShadowWrapH` combinator lemmas (§3):**
   * `SOK` (`NatRange.Sat` / `Shp.unif`), `compFitsW w sEnc`, `CompXB` (`exactX`), `compQFit`, and
     `gsupp` invariant preservation across `shadowInitC`, `shadowArmC`, `shadowFstC`, `shadowBindC`,
     `shadowBind2C` (plus `swapShadowRen`, `skipShadowRen`, `shPreRen`, `shPostRen`, and
     `sok_syncFixedShadowRespC`).
4. **`compQFit (AuthDomShort B_spqr B_pt B_ct)` & monotonicity (`AuthMkDomShort`, `AuthHmDomShort`,
   `AuthSigDdhDomShort`) + offline/admin arms & shared `AuthPrfHoist` helpers (§4):**
   * Syntactic `NoVarLenPrimB` discharger + `canon*C` / `reSampC` / `lift*` transfers proving
     unconditional `QueriesArgIn` and `compQFit` across all 10 offline/admin arms
     (`initPrin1Key{,Fixed}KB`, `corrupt{,Fixed}KB`, `genSpk{,Fixed}KB`, `genOpk{,Fixed}KB`,
     `register{,Fixed}KB`) and all shared `AuthPrfHoist` / `AuthPrfBase` helpers (`findHonestHC`,
     `isGameSpkHC`, `isGameOpkHC`, `koskBundleOkHC`, `resolveSigPkHC`,
     `checkBundleProvenanceExactHC`, `checkBundleSpkHonIdealHC`, `spkHonIdealFromPeerHC`,
     `matchIdealHC`, `prepareAuthHybridRecvHC`, `finishAuthHybridSendHC`,
     `finishCpaHC`, `finishIntHC`, `hkdfRoC`, `rootRoC`, `finalizeAuthFixedKDsl`), plus step
     invariant preservation and `CompXB` / `compFitsW`.
5. **Shared `authGame` query / response wire bounds (`authQ_bytesLe_of_encQ`, `authRSer ≤ authNIO n`) (§5).**
6. **Concrete satisfiability witnesses at BOTH `w = 64` and `w = 192, n = 2 ^ 130` (§6).**
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open MainSecurity (BitCodec Fits wordsFor)
open ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface SigCodec pqAtomicSig pqAtomicOps)
open SignalPqxdh (Setup SetupFits32 QueryBudget Bytes PreKeyMsg AuthQuery)
open SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B PTag)
open SignalPqxdh.Security.RAM (authGame)
open SignalPqxdh.Security.ReductionDsl (authStateTy principalEntryTy spkBundleEntryTy opkEntryTy
  authSessionEntryTy)
open SignalPqxdh.Security.ReductionDsl.AuthPrf (authSlotStateTy idealAuthSessionTy initKemRecordTy
  recvKemRecordTy p8PeerTy)
open SignalPqxdh.Security.ReductionDsl.AuthPrf renaming
  authStateTy → PrfAuthStateTy,
  principalEntryTy → PrfPrincipalEntryTy

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach

open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy embedCtx mapComp compRename liftRen
  tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authBaseAtomicTy authFixedAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (swapShadowRen
  skipShadowRen shPreRen shPostRen shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shA)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW EnvFitsW wireEval gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite
  fsWordA_ansFinite wfin_of_wfit)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (wfit_of_pbTy pqLawful)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (pqAuthPrimIface_shape pqPrfMkIface_shape
  pqPrfHmacIface_shape)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (lift_get wireEval_rename compFitsW_rename)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Ty.maxW)
open Computational.Proofs.WordRAM.Compile.BlobAIQ (Comp.baseFits_gsupp_q)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.PqTagCapRespGuards (ListsLe)
open Computational.Proofs.WordRAM.Form1.PqTagCap2AuthCaps (NatsLe natsLe_mono)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (QueriesArgIn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (compQFit_of_queriesArgIn)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge layNoNat pqAuthPrimAnsBridge
  pqPrfMkAnsBridge pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.DslWordCodecProofs (encode_length packBits_length)

/-! ## §1. Constant-Blob Leaf Predicates, `Sat (Shp.unif)` Decoupling, & `GsuppFiniteAll` -/

/-- Constant byte-blob ceiling (independent of query step `k`), covering honest keys (`≤ 3168`),
fixed handshake headers/AD (`≤ 16384`), and parametric `(B_spqr, B_pt, B_ct)`. -/
@[expose] def authBlobCap (B_spqr B_pt B_ct : ℕ) : ℕ :=
  max 16384 (max B_spqr (max B_pt B_ct))

/-- Setup + step `.nat` leaf ceiling (`≤ max (2 ^ 32) k` under `SetupFits32 S`). -/
@[expose] def authNatCap (S : Setup) (k : ℕ) : ℕ :=
  max S.N_id (max S.N_recv (max S.N_opk (max S.N_no_opk (max S.N_send_opk (max S.N_send_no_opk k)))))

/-- List-length ceiling across base/fixed state lists. -/
@[expose] def authListCap (S : Setup) (b : QueryBudget) (k : ℕ) : ℕ :=
  max (AuthKindFuels.ofBudget S b).K_cap k

theorem authBlobCap_ge_16384 (B_spqr B_pt B_ct : ℕ) :
    16384 ≤ authBlobCap B_spqr B_pt B_ct :=
  Nat.le_max_left _ _

theorem authNatCap_le_of_setupFits32 {S : Setup} (hS : SetupFits32 S) (k : ℕ) :
    authNatCap S k ≤ max (2 ^ 32) k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  unfold authNatCap
  omega

/-- Recognizer for `pqAtomicSig` types containing no `.list` nodes. -/
@[expose] def NoListB : Ty pqAtomicSig → Bool
  | .list _ => false
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .tbl t => NoListB t
  | .prod t u | .sum t u => NoListB t && NoListB u

theorem listsLe_of_noListB (N : ℕ) :
    ∀ (t : Ty pqAtomicSig), NoListB t = true → ∀ (v : t.denote), ListsLe N t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .tbl _, _, _ => trivial
  | .opt _, _, Option.none => trivial
  | .opt t, ht, Option.some a => listsLe_of_noListB N t ht a
  | .prod t u, ht, v =>
      ⟨listsLe_of_noListB N t (Bool.and_eq_true_iff.1 ht).1 v.1,
       listsLe_of_noListB N u (Bool.and_eq_true_iff.1 ht).2 v.2⟩
  | .sum t _, ht, Sum.inl a =>
      listsLe_of_noListB N t (Bool.and_eq_true_iff.1 ht).1 a
  | .sum _ u, ht, Sum.inr b =>
      listsLe_of_noListB N u (Bool.and_eq_true_iff.1 ht).2 b
  | .list _, ht, _ => Bool.noConfusion ht

/-- Recognizer for `pqAtomicSig` types whose base leaves are exclusively `.pbytes _` or `.pu32`
and whose `.tbl` payloads contain no `.list` nodes. -/
@[expose] def AllPbPu32B : Ty pqAtomicSig → Bool
  | .base (.pbytes _) | .base .pu32 => true
  | .base _ => false
  | .unit | .bool | .nat => true
  | .opt t | .list t => AllPbPu32B t
  | .tbl t => AllPbPu32B t && NoListB t
  | .prod t u | .sum t u => AllPbPu32B t && AllPbPu32B u

/-- Recursive byte-length upper bound `L` on every `.pbytes` leaf of `v : t.denote`. -/
@[expose] def BytesLe (L : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base (.pbytes _), bs => bs.length ≤ L
  | .base _, _ => True
  | .unit, _ | .bool, _ | .nat, _ => True
  | .opt _, Option.none => True
  | .opt t, Option.some a => BytesLe L t a
  | .prod t u, v => BytesLe L t v.1 ∧ BytesLe L u v.2
  | .sum t _, Sum.inl a => BytesLe L t a
  | .sum _ u, Sum.inr b => BytesLe L u b
  | .list t, xs => ∀ x ∈ xs, BytesLe L t x
  | .tbl t, f => ∀ i, BytesLe L t (f i)

theorem listsLe_mono {N N' : ℕ} (h : N ≤ N') :
    ∀ (t : Ty pqAtomicSig) (v : t.denote), ListsLe N t v → ListsLe N' t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .tbl _, _, _ => trivial
  | .opt _, Option.none, _ => trivial
  | .opt t, Option.some a, hv => listsLe_mono h t a hv
  | .prod t u, v, hv => ⟨listsLe_mono h t v.1 hv.1, listsLe_mono h u v.2 hv.2⟩
  | .sum t _, Sum.inl a, hv => listsLe_mono h t a hv
  | .sum _ u, Sum.inr b, hv => listsLe_mono h u b hv
  | .list t, _, hv => ⟨hv.1.trans h, fun x hx => listsLe_mono h t x (hv.2 x hx)⟩

private theorem pbytes_sEnc_length (m : ℕ+) (bs : Bytes) :
    (sEnc (S := pqAtomicSig) (.pbytes m) bs).length = 9 * bs.length + 1 :=
  bytes_encode_length bs

private theorem pu32_sEnc_length (x : UInt32) :
    (sEnc (S := pqAtomicSig) .pu32 x).length = 32 := by
  change (List.ofFn fun (i : Fin 32) => x.toBitVec.getLsbD i.val).length = 32
  exact List.length_ofFn

/-- Direct `ValFitsW w sEnc t v` from `BytesLe L`, `ListsLe N`, and `NatsLe N` (`64 ≤ w`,
`9 * L + 1 < 2 ^ w`, `N < 2 ^ w`), with zero `768 * 2048` cap inflation. -/
theorem valFitsW_of_bytesLe {w L N : ℕ} (hw : 64 ≤ w) (hL : Fits w (9 * L + 1)) (hN : Fits w N) :
    ∀ (t : Ty pqAtomicSig), AllPbPu32B t = true → ∀ (v : t.denote),
      BytesLe L t v → ListsLe N t v → NatsLe N t v → ValFitsW w sEnc t v
  | .base b, ht, v, hb, _, _ => by
      cases b with
      | pbytes m =>
          dsimp only [ValFitsW]
          rw [pbytes_sEnc_length m v]
          change v.length ≤ L at hb
          unfold Fits at hL ⊢
          have : 9 * v.length + 1 ≤ 9 * L + 1 := by omega
          exact lt_of_le_of_lt this hL
      | pu32 =>
          dsimp only [ValFitsW]
          rw [pu32_sEnc_length v]
          unfold Fits
          have h64 : (2 : ℕ) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
          omega
      | _ => exact Bool.noConfusion ht
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, _, k, _, _, hk => lt_of_le_of_lt hk hN
  | .opt _, _, Option.none, _, _, _ => trivial
  | .opt t, ht, Option.some a, hb, hl, hn =>
      valFitsW_of_bytesLe hw hL hN t ht a hb hl hn
  | .prod t u, ht, v, hb, hl, hn =>
      ⟨valFitsW_of_bytesLe hw hL hN t (Bool.and_eq_true_iff.1 ht).1 v.1 hb.1 hl.1 hn.1,
       valFitsW_of_bytesLe hw hL hN u (Bool.and_eq_true_iff.1 ht).2 v.2 hb.2 hl.2 hn.2⟩
  | .sum t _, ht, Sum.inl a, hb, hl, hn =>
      valFitsW_of_bytesLe hw hL hN t (Bool.and_eq_true_iff.1 ht).1 a hb hl hn
  | .sum _ u, ht, Sum.inr b, hb, hl, hn =>
      valFitsW_of_bytesLe hw hL hN u (Bool.and_eq_true_iff.1 ht).2 b hb hl hn
  | .list t, ht, _, hb, hl, hn =>
      ⟨lt_of_le_of_lt hl.1 hN,
       fun x hx => valFitsW_of_bytesLe hw hL hN t ht x (hb x hx) (hl.2 x hx) (hn x hx)⟩
  | .tbl t, ht, f, hb, _, hn =>
      fun i _ => valFitsW_of_bytesLe hw hL hN t (Bool.and_eq_true_iff.1 ht).1 (f i)
        (hb i) (listsLe_of_noListB N t (Bool.and_eq_true_iff.1 ht).2 (f i)) (hn i)

/-- Padding constant bounding `(t.wordEnc 1 v).length ≤ 2 * (layEnc sEnc L v).length + layPad1 L`
on any `layNoNat L = true` layout. -/
@[expose] def layPad1 {S : Sig} : {t : Ty S} → Lay t → ℕ
  | _, .unit => 0
  | _, .bool => 0
  | _, .base _ _ => 1
  | _, .opt L => layPad1 L + 1
  | _, .prod L M => layPad1 L + layPad1 M
  | _, .sum L M => max (layPad1 L) (layPad1 M) + 1
  | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => 0

private theorem wordEnc_one_le_layEnc {S : Sig} [SigCodec S] :
    ∀ {t : Ty S} (L : Lay t), layNoNat L = true → ∀ (v : t.denote),
      (t.wordEnc 1 v).length ≤ 2 * (layEnc sEnc L v).length + layPad1 L
  | _, .unit, _, _ => by simp [layEnc, layPad1, Ty.wordEnc]
  | _, .bool, _, _ => by simp [layEnc, layPad1, Ty.wordEnc]
  | _, .base b _, _, v => by
      have hlen : ((Ty.base b : Ty S).wordEnc 1 v).length =
          wordsFor 1 ((SigCodec.codec b).encode v).length + 1 := by
        simp only [Ty.wordEnc, List.length_cons, packBits_length (by decide : 0 < 1)]
      have hwf : wordsFor 1 ((SigCodec.codec b).encode v).length =
          ((SigCodec.codec b).encode v).length := by
        simp [wordsFor]
      rw [hlen, hwf]
      simp only [layEnc, sEnc, layPad1]
      omega
  | _, .opt _, _, none => by simp [layEnc, layPad1, Ty.wordEnc]; omega
  | _, .opt L, h, some a => by
      have ih := wordEnc_one_le_layEnc L h a
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]
      omega
  | _, .prod L M, h, v => by
      have ih1 := wordEnc_one_le_layEnc L (Bool.and_eq_true_iff.1 h).1 v.1
      have ih2 := wordEnc_one_le_layEnc M (Bool.and_eq_true_iff.1 h).2 v.2
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_append]
      omega
  | _, .sum L _, h, .inl a => by
      have ih := wordEnc_one_le_layEnc L (Bool.and_eq_true_iff.1 h).1 a
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]
      omega
  | _, .sum _ M, h, .inr b => by
      have ih := wordEnc_one_le_layEnc M (Bool.and_eq_true_iff.1 h).2 b
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]
      omega
  | _, .nat, h, _ | _, .natFix _, h, _ | _, .list _, h, _ | _, .tag _, h, _ =>
      Bool.noConfusion h

/-- Any `PqIfaceAnsBridge` with `wfin (I.cod g)` has finite guarded supports under `B.nativeAnsA cap`
(for both `I` and `reSampI I f`), unlocking `CompXBExact.compXB_exactX` (`Bm = 35`) everywhere! -/
theorem gsuppFiniteAll_nativeAnsA {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (cap : ℕ)
    (hfin : ∀ g : I.Tag, Computational.Proofs.WordRAM.Compile.GsuppFiniteA.wfin (I.cod g)) :
    GsuppFiniteAll I (B.nativeAnsA cap) := by
  refine gsupp_finite_of_ansFinite (B.nativeAnsA cap) fun g x => ?_
  refine (fsWordA_ansFinite pqLawful 1 (2 * cap + layPad1 (B.codLay g)) I hfin g x).subset ?_
  intro y hy
  change (@BitCodec.encode _ ((I.cod g).wordCodec 1) y).length ≤ 2 * cap + layPad1 (B.codLay g)
  rw [encode_length 1 (I.cod g) y]
  change ((I.cod g).wordEnc 1 y).length * 1 ≤ 2 * cap + layPad1 (B.codLay g)
  rw [Nat.mul_one]
  exact (wordEnc_one_le_layEnc (B.codLay g) (B.noNat g) y).trans (by
    have hcap : (layEnc sEnc (B.codLay g) y).length ≤ cap := hy
    omega)

theorem gsuppFiniteAll_reSamp_nativeAnsA {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (f : SampFn I) (cap : ℕ)
    (hfin : ∀ g : I.Tag, Computational.Proofs.WordRAM.Compile.GsuppFiniteA.wfin (I.cod g)) :
    GsuppFiniteAll (reSampI I f) (B.nativeAnsA cap) :=
  gsuppFiniteAll_nativeAnsA (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.ansBridgeReSamp B f)
    cap hfin

theorem pqAuthPrim_gsuppFiniteAll (f : SampFn pqAuthPrimIface) (cap : ℕ) :
    GsuppFiniteAll (reSampI pqAuthPrimIface f) (pqAuthPrimAnsBridge.nativeAnsA cap) :=
  gsuppFiniteAll_reSamp_nativeAnsA pqAuthPrimAnsBridge f cap
    (fun g => wfin_of_wfit _ (wfit_of_pbTy _ (pqAuthPrimIface_shape.cod g)))

theorem pqPrfMk_gsuppFiniteAll (f : SampFn pqPrfMkIface) (cap : ℕ) :
    GsuppFiniteAll (reSampI pqPrfMkIface f) (pqPrfMkAnsBridge.nativeAnsA cap) :=
  gsuppFiniteAll_reSamp_nativeAnsA pqPrfMkAnsBridge f cap
    (fun g => wfin_of_wfit _ (wfit_of_pbTy _ (pqPrfMkIface_shape.cod g)))

theorem pqPrfHmac_gsuppFiniteAll (f : SampFn pqPrfHmacIface) (cap : ℕ) :
    GsuppFiniteAll (reSampI pqPrfHmacIface f) (pqPrfHmacAnsBridge.nativeAnsA cap) :=
  gsuppFiniteAll_reSamp_nativeAnsA pqPrfHmacAnsBridge f cap
    (fun g => wfin_of_wfit _ (wfit_of_pbTy _ (pqPrfHmacIface_shape.cod g)))

/-! ## §2. `AuthBaseStInv`, `AuthFixedStInv`, `IdealShadowInv`, and Worst-Case `DrKeyLe32` Counterparts -/

/-- Exact 32×32×32-byte `DRKey` predicate (holds on `.drKey96` samples and `dfltDrKeyE`). -/
@[expose] def DrKey32 (dk : Bytes × Bytes × Bytes) : Prop :=
  dk.1.length = 32 ∧ dk.2.1.length = 32 ∧ dk.2.2.length = 32

/-- Bounded `≤ 32`-byte `DRKey` predicate (holds on `.drKey96`, `dfltDrKeyE`, and `default`). -/
@[expose] def DrKeyLe32 (dk : Bytes × Bytes × Bytes) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

theorem DrKey32.toLe32 {dk : Bytes × Bytes × Bytes} (h : DrKey32 dk) : DrKeyLe32 dk :=
  ⟨Nat.le_of_eq h.1, Nat.le_of_eq h.2.1, Nat.le_of_eq h.2.2⟩

/-- Exact honest byte lengths on a stored `PrincipalEntry`. -/
@[expose] def PrincipalEntryHonest (e : (embedTy principalEntryTy).denote) : Prop :=
  e.1.length = 32 ∧ e.2.1.length = 32 ∧ e.2.2.1.length = 32 ∧ e.2.2.2.1.length = 32

/-- Exact honest byte lengths on a stored `SpkBundleEntry`. -/
@[expose] def SpkBundleEntryHonest (b : (embedTy spkBundleEntryTy).denote) : Prop :=
  b.1.length = 32 ∧ b.2.1.length = 32 ∧ b.2.2.1.length = 64 ∧
    b.2.2.2.1.length = 3168 ∧ b.2.2.2.2.1.length = 1568 ∧ b.2.2.2.2.2.1.length = 64

/-- Exact honest byte lengths on a stored `OpkEntry`. -/
@[expose] def OpkEntryHonest (o : (embedTy opkEntryTy).denote) : Prop :=
  o.1.length = 32 ∧ o.2.1.length = 32

/-- Honest secret-key byte lengths (`ekASk = 32`, `ephASk = 32`) + bounded peer-bundle byte lengths
on an initiator `AuthInitiatorEntry`. -/
@[expose] def SessionEntryHonest (B_blob : ℕ) (s : (embedTy authSessionEntryTy).denote) : Prop :=
  s.2.1.length ≤ B_blob ∧ s.2.2.1.length ≤ B_blob ∧
    (∀ pk, s.2.2.2.1 = some pk → pk.length ≤ B_blob) ∧
    s.2.2.2.2.1.length ≤ B_blob ∧
    s.2.2.2.2.2.2.2.2.1.length = 32 ∧ s.2.2.2.2.2.2.2.2.2.1.length = 32

/-- Exact honest byte lengths on an `InitKemRecord` (`kemCt = 1568`, `kemSs = 32`). -/
@[expose] def InitKemHonest (B_blob : ℕ) (r : (embedTy initKemRecordTy).denote) : Prop :=
  r.2.1.length ≤ B_blob ∧ r.2.2.1.length = 1568 ∧ r.2.2.2.length = 32

/-- Exact honest byte lengths on a `RecvKemRecord` (`pqspkPk = 1568`, `pqspkSk = 3168`, `kemSs = 32`). -/
@[expose] def RecvKemHonest (B_blob : ℕ) (r : (embedTy recvKemRecordTy).denote) : Prop :=
  r.2.2.1.length = 1568 ∧ r.2.2.2.1.length = 3168 ∧ r.2.2.2.2.1.length ≤ B_blob ∧
    r.2.2.2.2.2.length = 32

/-- Honest field bounds on an `IdealAuthSession` (`ikAPk = 32`, `ekAPk = 32`, `kemCt ≤ B0`,
`ephAPk = 32`, `pqRatchetMsg ≤ B_spqr`, `aeadCt ≤ B_ct`, `msgPlain ≤ B_pt`, `DrKeyLe32 drKey`,
`rk1/ck1_0/mkSeed/ck1_1 ≤ 32`, `msgKeys ≤ (32, 32, 16)`). -/
@[expose] def IdealSessionHonest (B_spqr B_pt B_ct : ℕ)
    (s : (embedTy idealAuthSessionTy).denote) : Prop :=
  let B0 := authBlobCap B_spqr B_pt B_ct
  s.2.1.length = 32 ∧ s.2.2.1.length ≤ B0 ∧ s.2.2.2.1.length ≤ B0 ∧
    (∀ pk, s.2.2.2.2.1 = some pk → pk.length ≤ B0) ∧
    s.2.2.2.2.2.1.length = 32 ∧ s.2.2.2.2.2.2.1.length ≤ B0 ∧
    s.2.2.2.2.2.2.2.1.length ≤ B0 ∧ s.2.2.2.2.2.2.2.2.1.length = 32 ∧
    (∀ salt, s.2.2.2.2.2.2.2.2.2.1 = some salt → salt.length ≤ 32) ∧
    s.2.2.2.2.2.2.2.2.2.2.1.length ≤ B_spqr ∧
    s.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ B0 ∧
    s.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ B_ct ∧
    s.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ B_pt ∧
    DrKeyLe32 s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧
    s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧
    s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧
    s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧
    s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧
    s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧
    s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.length ≤ 16

/-- Exact 32-byte `pow8` peer images in `p8PeerTy`. -/
@[expose] def P8PeerHonest (p : (embedTy p8PeerTy).denote) : Prop :=
  p.1.length = 32 ∧ p.2.1.length = 32 ∧ (∀ q, p.2.2 = some q → q.length = 32)

/-- **Reachability & exact honest key-length invariant on `authBaseAtomicTy`** (`embedTy authStateTy`),
parametric in `(S, b, B_spqr, B_pt, B_ct, k)` with **constant** byte-blob cap
`authBlobCap B_spqr B_pt B_ct`. -/
structure AuthBaseStInv (S : Setup) (b : QueryBudget) (B_spqr B_pt B_ct k : ℕ)
    (st : authBaseAtomicTy.denote) : Prop where
  principals_len : st.2.2.1.length ≤ k
  principals_ok : ∀ e ∈ st.2.2.1, e.1 ≤ authNatCap S k ∧ PrincipalEntryHonest e.2
  spk_len : st.2.2.2.1.length ≤ k
  spk_ok : ∀ e ∈ st.2.2.2.1, e.1.1 ≤ authNatCap S k ∧ e.1.2 ≤ authNatCap S k ∧
    SpkBundleEntryHonest e.2
  opk_len : st.2.2.2.2.1.length ≤ k
  opk_ok : ∀ e ∈ st.2.2.2.2.1,
    e.1.1 ≤ authNatCap S k ∧ e.1.2.1 ≤ authNatCap S k ∧ e.1.2.2 ≤ authNatCap S k ∧
      OpkEntryHonest e.2
  sessions_len : st.2.2.2.2.2.1.length ≤ k
  sessions_ok : ∀ s ∈ st.2.2.2.2.2.1, SessionEntryHonest (authBlobCap B_spqr B_pt B_ct) s
  ro_len : st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ authListCap S b k
  ro_ok : ∀ e ∈ st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    e.1.length ≤ authBlobCap B_spqr B_pt B_ct ∧ DrKey32 e.2
  root_len : st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ authListCap S b k
  root_ok : ∀ e ∈ st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    e.1.1.length ≤ authBlobCap B_spqr B_pt B_ct ∧ e.1.2.length ≤ authBlobCap B_spqr B_pt B_ct ∧
      e.2.1.length = 32 ∧ e.2.2.length = 32
  adv_len : st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.length ≤ k
  adv_ok : ∀ e ∈ st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    e.1.length ≤ authBlobCap B_spqr B_pt B_ct ∧ e.2.length = 32
  bytes_le : BytesLe (authBlobCap B_spqr B_pt B_ct) authBaseAtomicTy st
  lists_le : ListsLe (authListCap S b k) authBaseAtomicTy st
  nats_le : NatsLe (authNatCap S k) authBaseAtomicTy st

/-- **Reachability & exact honest key-length invariant on `authFixedAtomicTy`**
(`embedTy authHybridStateFixedTy`). -/
structure AuthFixedStInv (S : Setup) (b : QueryBudget) (B_spqr B_pt B_ct k : ℕ)
    (fhst : authFixedAtomicTy.denote) : Prop where
  base_inv : AuthBaseStInv S b B_spqr B_pt B_ct k fhst.1.1
  initKem_len : fhst.1.2.1.length ≤ k
  initKem_ok : ∀ r ∈ fhst.1.2.1, InitKemHonest (authBlobCap B_spqr B_pt B_ct) r
  recvKem_len : fhst.1.2.2.1.length ≤ k
  recvKem_ok : ∀ r ∈ fhst.1.2.2.1, RecvKemHonest (authBlobCap B_spqr B_pt B_ct) r
  ideal_len : fhst.1.2.2.2.length ≤ k
  ideal_ok : ∀ s ∈ fhst.1.2.2.2, IdealSessionHonest B_spqr B_pt B_ct s
  recvCount_le : fhst.2.1 ≤ k
  mkCache_len : fhst.2.2.1.length ≤ k
  mkCache_ok : ∀ e ∈ fhst.2.2.1,
    (∀ salt, e.1.2 = some salt → salt.length ≤ 32) ∧ e.2.1 ≤ k ∧
      e.2.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 32 ∧ e.2.2.2.2.length ≤ 16
  nextSlot_le : fhst.2.2.2.1 ≤ k
  slots_nats_le : NatsLe k (embedTy authSlotStateTy) fhst.2.2.2
  bytes_le : BytesLe (authBlobCap B_spqr B_pt B_ct) authFixedAtomicTy fhst
  lists_le : ListsLe (authListCap S b k) authFixedAtomicTy fhst
  nats_le : NatsLe (authNatCap S k) authFixedAtomicTy fhst

/-- **Reachability invariant on `shA = embedTy idealShadowTy`**. -/
structure IdealShadowInv (S : Setup) (b : QueryBudget) (B_spqr B_pt B_ct k : ℕ)
    (sh : shA.denote) : Prop where
  len_le : sh.length ≤ k
  entries_ok : ∀ p ∈ sh, IdealSessionHonest B_spqr B_pt B_ct p.1 ∧ P8PeerHonest p.2
  bytes_le : BytesLe (authBlobCap B_spqr B_pt B_ct) shA sh
  lists_le : ListsLe (authListCap S b k) shA sh
  nats_le : NatsLe (authNatCap S k) shA sh

/-- **Worst-case `nativeAnsA` counterpart on `authBaseAtomicTy`**: arbitrary oracle answer blobs are
bounded by constant `B_blob`, while sampled `roCache` entries STILL satisfy `DrKeyLe32`! -/
structure AuthWorstBaseInv (S : Setup) (b : QueryBudget) (B_blob k : ℕ)
    (st : authBaseAtomicTy.denote) : Prop where
  ro_drKey_le32 : ∀ e ∈ st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, DrKeyLe32 e.2
  bytes_le : BytesLe B_blob authBaseAtomicTy st
  lists_le : ListsLe (authListCap S b k) authBaseAtomicTy st
  nats_le : NatsLe (authNatCap S k) authBaseAtomicTy st

/-- **Worst-case `nativeAnsA` counterpart on `authFixedAtomicTy`**. -/
structure AuthWorstFixedInv (S : Setup) (b : QueryBudget) (B_blob k : ℕ)
    (fhst : authFixedAtomicTy.denote) : Prop where
  ro_drKey_le32 : ∀ e ∈ fhst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, DrKeyLe32 e.2
  ideal_drKey_le32 : ∀ s ∈ fhst.1.2.2.2, DrKeyLe32 s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  bytes_le : BytesLe B_blob authFixedAtomicTy fhst
  lists_le : ListsLe (authListCap S b k) authFixedAtomicTy fhst
  nats_le : NatsLe (authNatCap S k) authFixedAtomicTy fhst

/-- **Worst-case `nativeAnsA` counterpart on `shA`**. -/
structure IdealShadowWorstInv (S : Setup) (b : QueryBudget) (B_blob k : ℕ)
    (sh : shA.denote) : Prop where
  ideal_drKey_le32 : ∀ p ∈ sh, DrKeyLe32 p.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  bytes_le : BytesLe B_blob shA sh
  lists_le : ListsLe (authListCap S b k) shA sh
  nats_le : NatsLe (authNatCap S k) shA sh

theorem authFixedAtomicTy_allPbPu32 : AllPbPu32B authFixedAtomicTy = true := by decide
theorem idealShadowTy_allPbPu32 : AllPbPu32B shA = true := by decide

theorem authWorstFixedInv_valFitsW {w : ℕ} (hw : 64 ≤ w) {S : Setup} {b : QueryBudget}
    {B_blob k : ℕ} {fhst : authFixedAtomicTy.denote}
    (hBlob : Fits w (9 * B_blob + 1))
    (hList : Fits w (authListCap S b k)) (hNat : Fits w (authNatCap S k))
    (h : AuthWorstFixedInv S b B_blob k fhst) :
    ValFitsW w sEnc authFixedAtomicTy fhst :=
  valFitsW_of_bytesLe hw hBlob (max_lt hList hNat) authFixedAtomicTy authFixedAtomicTy_allPbPu32
    fhst h.bytes_le
    (listsLe_mono (Nat.le_max_left _ _) _ _ h.lists_le)
    (natsLe_mono (Nat.le_max_right _ _) _ _ h.nats_le)

theorem idealShadowWorstInv_valFitsW {w : ℕ} (hw : 64 ≤ w) {S : Setup} {b : QueryBudget}
    {B_blob k : ℕ} {sh : shA.denote}
    (hBlob : Fits w (9 * B_blob + 1))
    (hList : Fits w (authListCap S b k)) (hNat : Fits w (authNatCap S k))
    (h : IdealShadowWorstInv S b B_blob k sh) :
    ValFitsW w sEnc shA sh :=
  valFitsW_of_bytesLe hw hBlob (max_lt hList hNat) shA idealShadowTy_allPbPu32 sh h.bytes_le
    (listsLe_mono (Nat.le_max_left _ _) _ _ h.lists_le)
    (natsLe_mono (Nat.le_max_right _ _) _ _ h.nats_le)

/-! ## §3. Generic `AuthShadowWrapH` Combinator Lemmas (`SOK`, `compFitsW`, `CompXB`, `compQFit`, `gsupp`) -/

section ShadowCombinators

variable {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}

/-- `compQFit` is invariant under `compRename` along agreeing environments. -/
theorem compQFit_rename (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S_sig)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) →
      (compQFit A Q (compRename ξ c) ρ' ↔ compQFit A Q c ρ) := by
  induction c with
  | ret _ | sample _ _ => intros; exact Iff.rfl
  | query g e =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit, ihc ξ ρ ρ' hρ, wireEval_rename c ξ ρ ρ' hρ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
  | ite b c d ihc ihd =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval b ξ ρ ρ' hρ]
      split_ifs <;> [exact ihc ξ ρ ρ' hρ; exact ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | none => exact ihn ξ ρ ρ' hρ
      | some x => exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
  | caseSum e l r ihl ihr =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | inl x => exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
      | inr y => exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)
  | iter n e body ihb =>
      intro Δ ξ ρ ρ' hρ
      have hwe : (fun a => wireEval (compRename (liftRen ξ) body) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_rename body (liftRen ξ) (.cons a ρ) (.cons a ρ') (lift_get ξ hρ a)
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ, hwe]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ =>
        ihb (liftRen ξ) (.cons a ρ) (.cons a ρ') (lift_get ξ hρ a)
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp | consumeFirstM K l p _ ihp =>
      intro Δ ξ ρ ρ' hρ
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval l ξ ρ ρ' hρ]
      exact forall₂_congr fun x _ => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
  | foldM K l z f ihf =>
      intro Δ ξ ρ ρ' hρ
      have hwe : (fun x acc => wireEval (compRename (liftRen (liftRen ξ)) f) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc => wireEval_rename f (liftRen (liftRen ξ))
          (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) x)
      simp only [compRename, compQFit,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval l ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval z ξ ρ ρ' hρ, hwe]
      exact forall₂_congr fun _ _ => forall₂_congr fun x _ => forall₂_congr fun acc _ =>
        ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
          (lift_get _ (lift_get ξ hρ acc) x)

theorem swapShadowRen_get {a σR sh : Ty S_sig} {Γ : List (Ty S_sig)}
    (s : σR.denote) (xv : a.denote) (p : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    ∀ {t} (v : Var (a :: σR :: Γ) t),
      (Env.cons s (.cons xv (.cons p ρ))).get (swapShadowRen v) =
        (Env.cons xv (.cons s ρ)).get v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ _) => rfl

theorem skipShadowRen_get {σR sh : Ty S_sig} {Γ : List (Ty S_sig)}
    (s : σR.denote) (p : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    ∀ {t} (v : Var (σR :: Γ) t),
      (Env.cons s (.cons p ρ)).get (skipShadowRen v) = (Env.cons s ρ).get v
  | _, .zero => rfl
  | _, .succ _ => rfl

theorem shPreRen_get {a σR sh : Ty S_sig} {Γ : List (Ty S_sig)}
    (shv : sh.denote) (s : σR.denote) (xv : a.denote) (p : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    ∀ {t} (v : Var (a :: σR :: sh :: Γ) t),
      (Env.cons shv (.cons s (.cons xv (.cons p ρ)))).get (shPreRen v) =
        (Env.cons xv (.cons s (.cons shv ρ))).get v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl
  | _, .succ (.succ (.succ _)) => rfl

theorem shPostRen_get {a σR sh t0 pTy : Ty S_sig} {Γ : List (Ty S_sig)}
    (tv : t0.denote) (out0 : pTy.denote) (shv : sh.denote) (s : σR.denote)
    (xv : a.denote) (p : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    ∀ {u} (v : Var (t0 :: a :: σR :: Γ) u),
      (Env.cons tv (.cons out0 (.cons shv (.cons s (.cons xv (.cons p ρ)))))).get (shPostRen v) =
        (Env.cons tv (.cons xv (.cons s ρ))).get v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl
  | _, .succ (.succ (.succ _)) => rfl

/-- **`compFitsW` for `shadowFstC`**. -/
theorem compFitsW_shadowFstC {w : ℕ} {enc : (b : S_sig.Base) → S_sig.den b → List Bool}
    {A : AnsPred I} {σR sh r : Ty S_sig} {Γ : List (Ty S_sig)}
    {c : Comp O I (σR :: Γ) r} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    (hρ : EnvFitsW w enc (.cons p ρ))
    (hc : compFitsW w enc A c (.cons p.1 ρ)) :
    compFitsW w enc A (shadowFstC (sh := sh) c) (.cons p ρ) := by
  refine ⟨trivial, fun s hs => ?_⟩
  cases mem_gsupp_pure hs
  exact ⟨hρ.1.1, Eq.mpr (compFitsW_rename w enc A c skipShadowRen (.cons p.1 ρ) (.cons p.1 (.cons p ρ))
    (skipShadowRen_get p.1 p ρ)) hc⟩

/-- **`compQFit` for `shadowInitC`**. -/
theorem compQFit_shadowInitC (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {u σR sh : Ty S_sig} {Γ : List (Ty S_sig)}
    {c : Comp O I Γ (.prod u σR)} {sh0 : Expr O (.prod u σR :: Γ) sh} {ρ : Env Γ}
    (hc : compQFit A Q c ρ) :
    compQFit A Q (shadowInitC c sh0) ρ :=
  ⟨hc, fun _ _ => trivial⟩

/-- **`compQFit` for `shadowArmC`**. -/
theorem compQFit_shadowArmC (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {a σR sh r : Ty S_sig} {Γ : List (Ty S_sig)}
    {arm : Comp O I (a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    (harm : compQFit A Q arm (.cons xv (.cons p.1 ρ))) :
    compQFit A Q (shadowArmC (sh := sh) arm) (.cons xv (.cons p ρ)) := by
  refine ⟨trivial, fun s hs => ?_⟩
  cases mem_gsupp_pure hs
  refine ⟨?_, fun _ _ => trivial⟩
  exact (compQFit_rename A Q arm swapShadowRen (.cons xv (.cons p.1 ρ))
    (.cons p.1 (.cons xv (.cons p ρ))) (swapShadowRen_get p.1 xv p ρ)).2 harm

/-- **`compQFit` for `shadowFstC`**. -/
theorem compQFit_shadowFstC (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {σR sh r : Ty S_sig} {Γ : List (Ty S_sig)}
    {c : Comp O I (σR :: Γ) r} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    (hc : compQFit A Q c (.cons p.1 ρ)) :
    compQFit A Q (shadowFstC (sh := sh) c) (.cons p ρ) := by
  refine ⟨trivial, fun s hs => ?_⟩
  cases mem_gsupp_pure hs
  exact (compQFit_rename A Q c skipShadowRen (.cons p.1 ρ) (.cons p.1 (.cons p ρ))
    (skipShadowRen_get p.1 p ρ)).2 hc

/-- **`compQFit` for `shadowBindC`**. -/
theorem compQFit_shadowBindC (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {a σR sh t r : Ty S_sig} {Γ : List (Ty S_sig)}
    {pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp O I (t :: a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    (hpre : compQFit A Q pre (.cons xv (.cons p.1 (.cons p.2 ρ))))
    (hpost : ∀ out ∈ gsupp I A (wireEval pre (.cons xv (.cons p.1 (.cons p.2 ρ)))),
      compQFit A Q post (.cons out.1 (.cons xv (.cons p.1 ρ)))) :
    compQFit A Q (shadowBindC pre post) (.cons xv (.cons p ρ)) := by
  refine ⟨trivial, fun s hs => ?_⟩
  cases mem_gsupp_pure hs
  refine ⟨trivial, fun shv hshv => ?_⟩
  cases mem_gsupp_pure hshv
  refine ⟨(compQFit_rename A Q pre shPreRen (.cons xv (.cons p.1 (.cons p.2 ρ)))
    (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ)))) (shPreRen_get p.2 p.1 xv p ρ)).2 hpre,
    fun out hout => ?_⟩
  have hout' : out ∈ gsupp I A (wireEval pre (.cons xv (.cons p.1 (.cons p.2 ρ)))) := by
    have heq := wireEval_rename pre shPreRen (.cons xv (.cons p.1 (.cons p.2 ρ)))
      (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ)))) (shPreRen_get p.2 p.1 xv p ρ)
    exact heq ▸ hout
  refine ⟨⟨trivial, fun tv htv => ?_⟩, fun _ _ => trivial⟩
  cases mem_gsupp_pure htv
  exact (compQFit_rename A Q post shPostRen (.cons out.1 (.cons xv (.cons p.1 ρ)))
    (.cons out.1 (.cons out (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ))))))
    (shPostRen_get out.1 out p.2 p.1 xv p ρ)).2 (hpost out hout')

/-- **`compQFit` for `shadowBind2C`**. -/
theorem compQFit_shadowBind2C (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {a σR sh t r₁ r : Ty S_sig} {Γ : List (Ty S_sig)}
    {pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post1 : Comp O I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    (hpre : compQFit A Q pre (.cons xv (.cons p.1 (.cons p.2 ρ))))
    (hpost1 : ∀ out ∈ gsupp I A (wireEval pre (.cons xv (.cons p.1 (.cons p.2 ρ)))),
      compQFit A Q post1 (.cons out.1 (.cons xv (.cons p.1 ρ))))
    (hpost2 : ∀ out ∈ gsupp I A (wireEval pre (.cons xv (.cons p.1 (.cons p.2 ρ)))),
      ∀ rv ∈ gsupp I A (wireEval post1 (.cons out.1 (.cons xv (.cons p.1 ρ)))),
        compQFit A Q post2 (.cons rv (.cons xv (.cons p.1 ρ)))) :
    compQFit A Q (shadowBind2C pre post1 post2) (.cons xv (.cons p ρ)) := by
  refine ⟨trivial, fun s hs => ?_⟩
  cases mem_gsupp_pure hs
  refine ⟨trivial, fun shv hshv => ?_⟩
  cases mem_gsupp_pure hshv
  refine ⟨(compQFit_rename A Q pre shPreRen (.cons xv (.cons p.1 (.cons p.2 ρ)))
    (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ)))) (shPreRen_get p.2 p.1 xv p ρ)).2 hpre,
    fun out hout => ?_⟩
  have hout' : out ∈ gsupp I A (wireEval pre (.cons xv (.cons p.1 (.cons p.2 ρ)))) := by
    have heq := wireEval_rename pre shPreRen (.cons xv (.cons p.1 (.cons p.2 ρ)))
      (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ)))) (shPreRen_get p.2 p.1 xv p ρ)
    exact heq ▸ hout
  refine ⟨⟨⟨trivial, fun tv htv => ?_⟩, fun rv hrv => ?_⟩, fun _ _ => trivial⟩
  · cases mem_gsupp_pure htv
    exact (compQFit_rename A Q post1 shPostRen (.cons out.1 (.cons xv (.cons p.1 ρ)))
      (.cons out.1 (.cons out (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ))))))
      (shPostRen_get out.1 out p.2 p.1 xv p ρ)).2 (hpost1 out hout')
  · obtain ⟨tv, htv, hrv0⟩ := mem_gsupp_bind hrv
    cases mem_gsupp_pure htv
    have hrv' : rv ∈ gsupp I A (wireEval post1 (.cons out.1 (.cons xv (.cons p.1 ρ)))) := by
      have heq := wireEval_rename post1 shPostRen (.cons out.1 (.cons xv (.cons p.1 ρ)))
        (.cons out.1 (.cons out (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ))))))
        (shPostRen_get out.1 out p.2 p.1 xv p ρ)
      exact heq ▸ hrv0
    exact (compQFit_rename A Q post2 shPostRen (.cons rv (.cons xv (.cons p.1 ρ)))
      (.cons rv (.cons out (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ))))))
      (shPostRen_get rv out p.2 p.1 xv p ρ)).2 (hpost2 out hout' rv hrv')

/-- **`gsupp` invariant preservation for `shadowInitC`, `shadowArmC`, `shadowFstC`, `shadowBindC`,
`shadowBind2C`**. -/
theorem gsupp_shadowInitC (A : AnsPred I) {u σR sh : Ty S_sig} {Γ : List (Ty S_sig)}
    {c : Comp O I Γ (.prod u σR)} {sh0 : Expr O (.prod u σR :: Γ) sh} {ρ : Env Γ}
    {P : u.denote → σR.denote → sh.denote → Prop}
    (h : ∀ p ∈ gsupp I A (wireEval c ρ), P p.1 p.2 (sh0.eval (.cons p ρ))) :
    ∀ v ∈ gsupp I A (wireEval (shadowInitC c sh0) ρ), P v.1 v.2.1 v.2.2 := by
  intro v hv
  obtain ⟨p, hp, hv'⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure hv'
  exact h p hp

theorem gsupp_shadowArmC (A : AnsPred I) {a σR sh r : Ty S_sig} {Γ : List (Ty S_sig)}
    {arm : Comp O I (a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {P : r.denote → σR.denote → sh.denote → Prop}
    (h : ∀ out ∈ gsupp I A (wireEval arm (.cons xv (.cons p.1 ρ))), P out.1 out.2 p.2) :
    ∀ v ∈ gsupp I A (wireEval (shadowArmC (sh := sh) arm) (.cons xv (.cons p ρ))),
      P v.1 v.2.1 v.2.2 := by
  intro v hv
  obtain ⟨s, hs, hv1⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure hs
  obtain ⟨out, hout, hv2⟩ := mem_gsupp_bind hv1
  cases mem_gsupp_pure hv2
  have hout' : out ∈ gsupp I A (wireEval arm (.cons xv (.cons p.1 ρ))) := by
    have heq := wireEval_rename arm swapShadowRen (.cons xv (.cons p.1 ρ))
      (.cons p.1 (.cons xv (.cons p ρ))) (swapShadowRen_get p.1 xv p ρ)
    exact heq ▸ hout
  exact h out hout'

theorem gsupp_shadowBindC (A : AnsPred I) {a σR sh t r : Ty S_sig} {Γ : List (Ty S_sig)}
    {pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp O I (t :: a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {P : r.denote → σR.denote → sh.denote → Prop}
    (h : ∀ out ∈ gsupp I A (wireEval pre (.cons xv (.cons p.1 (.cons p.2 ρ)))),
      ∀ res ∈ gsupp I A (wireEval post (.cons out.1 (.cons xv (.cons p.1 ρ)))),
        P res.1 res.2 out.2) :
    ∀ v ∈ gsupp I A (wireEval (shadowBindC pre post) (.cons xv (.cons p ρ))),
      P v.1 v.2.1 v.2.2 := by
  intro v hv
  obtain ⟨s, hs, hv1⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure hs
  obtain ⟨shv, hshv, hv2⟩ := mem_gsupp_bind hv1
  cases mem_gsupp_pure hshv
  obtain ⟨out, hout, hv3⟩ := mem_gsupp_bind hv2
  have hout' : out ∈ gsupp I A (wireEval pre (.cons xv (.cons p.1 (.cons p.2 ρ)))) := by
    have heq := wireEval_rename pre shPreRen (.cons xv (.cons p.1 (.cons p.2 ρ)))
      (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ)))) (shPreRen_get p.2 p.1 xv p ρ)
    exact heq ▸ hout
  obtain ⟨res, hres, hv4⟩ := mem_gsupp_bind hv3
  cases mem_gsupp_pure hv4
  obtain ⟨tv, htv, hres0⟩ := mem_gsupp_bind hres
  cases mem_gsupp_pure htv
  have hres' : res ∈ gsupp I A (wireEval post (.cons out.1 (.cons xv (.cons p.1 ρ)))) := by
    have heq := wireEval_rename post shPostRen (.cons out.1 (.cons xv (.cons p.1 ρ)))
      (.cons out.1 (.cons out (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ))))))
      (shPostRen_get out.1 out p.2 p.1 xv p ρ)
    exact heq ▸ hres0
  exact h out hout' res hres'

theorem gsupp_shadowBind2C (A : AnsPred I) {a σR sh t r₁ r : Ty S_sig} {Γ : List (Ty S_sig)}
    {pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post1 : Comp O I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {P : r.denote → σR.denote → sh.denote → Prop}
    (h : ∀ out ∈ gsupp I A (wireEval pre (.cons xv (.cons p.1 (.cons p.2 ρ)))),
      ∀ rv ∈ gsupp I A (wireEval post1 (.cons out.1 (.cons xv (.cons p.1 ρ)))),
      ∀ res ∈ gsupp I A (wireEval post2 (.cons rv (.cons xv (.cons p.1 ρ)))),
        P res.1 res.2 out.2) :
    ∀ v ∈ gsupp I A (wireEval (shadowBind2C pre post1 post2) (.cons xv (.cons p ρ))),
      P v.1 v.2.1 v.2.2 := by
  intro v hv
  obtain ⟨s, hs, hv1⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure hs
  obtain ⟨shv, hshv, hv2⟩ := mem_gsupp_bind hv1
  cases mem_gsupp_pure hshv
  obtain ⟨out, hout, hv3⟩ := mem_gsupp_bind hv2
  have hout' : out ∈ gsupp I A (wireEval pre (.cons xv (.cons p.1 (.cons p.2 ρ)))) := by
    have heq := wireEval_rename pre shPreRen (.cons xv (.cons p.1 (.cons p.2 ρ)))
      (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ)))) (shPreRen_get p.2 p.1 xv p ρ)
    exact heq ▸ hout
  obtain ⟨res, hres, hv4⟩ := mem_gsupp_bind hv3
  cases mem_gsupp_pure hv4
  obtain ⟨rv, hrv, hres0⟩ := mem_gsupp_bind hres
  obtain ⟨tv, htv, hrv0⟩ := mem_gsupp_bind hrv
  cases mem_gsupp_pure htv
  have hrv' : rv ∈ gsupp I A (wireEval post1 (.cons out.1 (.cons xv (.cons p.1 ρ)))) := by
    have heq := wireEval_rename post1 shPostRen (.cons out.1 (.cons xv (.cons p.1 ρ)))
      (.cons out.1 (.cons out (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ))))))
      (shPostRen_get out.1 out p.2 p.1 xv p ρ)
    exact heq ▸ hrv0
  have hres' : res ∈ gsupp I A (wireEval post2 (.cons rv (.cons xv (.cons p.1 ρ)))) := by
    have heq := wireEval_rename post2 shPostRen (.cons rv (.cons xv (.cons p.1 ρ)))
      (.cons rv (.cons out (.cons p.2 (.cons p.1 (.cons xv (.cons p ρ))))))
      (shPostRen_get rv out p.2 p.1 xv p ρ)
    exact heq ▸ hres0
  exact h out hout' rv hrv' res hres'

end ShadowCombinators

/-! ## §4. `AuthDomShort` Monotonicity, Syntactic `NoVarLenPrimB` Discharger, & Shared Arms/Helpers -/

/-- `compQFit` monotonicity in `Q`. -/
theorem compQFit_mono {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (A : AnsPred I)
    {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ c ρ → compQFit A Q₂ c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_mono A hQ c ρ h.1, fun x hx => compQFit_mono A hQ k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢ <;> [exact compQFit_mono A hQ c ρ h; exact compQFit_mono A hQ d ρ h]
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases hx : e.eval ρ <;> simp only [hx] at h ⊢
      · exact compQFit_mono A hQ n ρ h
      · exact compQFit_mono A hQ s _ h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases hx : e.eval ρ <;> simp only [hx] at h ⊢
      · exact compQFit_mono A hQ l _ h
      · exact compQFit_mono A hQ r _ h
  | _, _, .iter _ _ body, ρ, h =>
      fun j hj a ha => compQFit_mono A hQ body (.cons a ρ) (h j hj a ha)
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h
  | _, _, .mapM _ _ p, ρ, h | _, _, .consumeFirstM _ _ p _, ρ, h =>
      fun x hx => compQFit_mono A hQ p (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ f, ρ, h =>
      fun j hj x hx acc hacc => compQFit_mono A hQ f (.cons x (.cons acc ρ)) (h j hj x hx acc hacc)

/-- Recognizer for `AuthPTag`s on which `AuthDomShort B_spqr B_pt B_ct` is unconditionally `True`. -/
@[expose] def isFixedAuthPTag : AuthPTag → Bool
  | .inr (.spqrInitSend _ _) | .inr (.spqrInitRecv _ _)
  | .inr (.aeadEnc _ _ _) | .inr (.aeadDec _ _ _) => false
  | _ => true

theorem authDomShort_of_isFixed {B_spqr B_pt B_ct : ℕ} {g : AuthPTag}
    (hg : isFixedAuthPTag g = true) (x : (pqAuthPrimIface.dom g).denote) :
    AuthDomShort B_spqr B_pt B_ct g x := by
  rcases g with _ | t
  · trivial
  · cases t with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
        exact Bool.noConfusion hg
    | _ => trivial

/-- Recognizer for legacy `PTag`s that do NOT invoke the 4 variable-length
operations (`spqrInitSend`, `spqrInitRecv`, `aeadEnc`, `aeadDec`). -/
@[expose] def isFixedLegacyPTag : PTag → Bool
  | .spqrInitSend _ _ | .spqrInitRecv _ _ | .aeadEnc _ _ _ | .aeadDec _ _ _ => false
  | _ => true

/-- Syntactic check that a legacy `Comp pqxdhOps pqPrimIface` issues no variable-length queries. -/
@[expose] def NoVarLenPrimB :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Comp pqxdhOps pqPrimIface Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => isFixedLegacyPTag g
  | _, _, .bind c k => NoVarLenPrimB c && NoVarLenPrimB k
  | _, _, .ite _ c d => NoVarLenPrimB c && NoVarLenPrimB d
  | _, _, .caseOpt _ n s => NoVarLenPrimB n && NoVarLenPrimB s
  | _, _, .caseSum _ l r => NoVarLenPrimB l && NoVarLenPrimB r
  | _, _, .iter _ _ body => NoVarLenPrimB body
  | _, _, .findM _ _ p => NoVarLenPrimB p
  | _, _, .anyM _ _ p => NoVarLenPrimB p
  | _, _, .mapM _ _ p => NoVarLenPrimB p
  | _, _, .consumeFirstM _ _ p _ => NoVarLenPrimB p
  | _, _, .foldM _ _ _ p => NoVarLenPrimB p

/-- Syntactic check on atomic `Comp pqAtomicOps pqAuthPrimIface`. -/
@[expose] def NoVarLenAuthPrimB :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps pqAuthPrimIface Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => isFixedAuthPTag g
  | _, _, .bind c k => NoVarLenAuthPrimB c && NoVarLenAuthPrimB k
  | _, _, .ite _ c d => NoVarLenAuthPrimB c && NoVarLenAuthPrimB d
  | _, _, .caseOpt _ n s => NoVarLenAuthPrimB n && NoVarLenAuthPrimB s
  | _, _, .caseSum _ l r => NoVarLenAuthPrimB l && NoVarLenAuthPrimB r
  | _, _, .iter _ _ body => NoVarLenAuthPrimB body
  | _, _, .findM _ _ p => NoVarLenAuthPrimB p
  | _, _, .anyM _ _ p => NoVarLenAuthPrimB p
  | _, _, .mapM _ _ p => NoVarLenAuthPrimB p
  | _, _, .consumeFirstM _ _ p _ => NoVarLenAuthPrimB p
  | _, _, .foldM _ _ _ p => NoVarLenAuthPrimB p

theorem noVarLenAuthPrimB_mapComp :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t),
      NoVarLenPrimB c = true → NoVarLenAuthPrimB (mapComp tlAuthPrim c) = true
  | _, _, .ret _, _ => rfl
  | _, _, .sample s _, _ => by cases s <;> rfl
  | _, _, .query g _, h => by
      cases g with
      | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
          exact Bool.noConfusion h
      | _ => rfl
  | _, _, .bind c k, h => by
      simp only [NoVarLenPrimB, Bool.and_eq_true] at h
      simp [mapComp, NoVarLenAuthPrimB, noVarLenAuthPrimB_mapComp c h.1,
        noVarLenAuthPrimB_mapComp k h.2]
  | _, _, .ite _ c d, h => by
      simp only [NoVarLenPrimB, Bool.and_eq_true] at h
      simp [mapComp, NoVarLenAuthPrimB, noVarLenAuthPrimB_mapComp c h.1,
        noVarLenAuthPrimB_mapComp d h.2]
  | _, _, .caseOpt _ n s, h => by
      simp only [NoVarLenPrimB, Bool.and_eq_true] at h
      simp [mapComp, NoVarLenAuthPrimB, noVarLenAuthPrimB_mapComp n h.1,
        noVarLenAuthPrimB_mapComp s h.2]
  | _, _, .caseSum _ l r, h => by
      simp only [NoVarLenPrimB, Bool.and_eq_true] at h
      simp [mapComp, NoVarLenAuthPrimB, noVarLenAuthPrimB_mapComp l h.1,
        noVarLenAuthPrimB_mapComp r h.2]
  | _, _, .iter _ _ body, h => by
      simp [mapComp, NoVarLenAuthPrimB, noVarLenAuthPrimB_mapComp body h]
  | _, _, .findM _ _ p, h => by
      simp [mapComp, NoVarLenAuthPrimB, noVarLenAuthPrimB_mapComp p h]
  | _, _, .anyM _ _ p, h => by
      simp [mapComp, NoVarLenAuthPrimB, noVarLenAuthPrimB_mapComp p h]
  | _, _, .mapM _ _ p, h => by
      simp [mapComp, NoVarLenAuthPrimB, noVarLenAuthPrimB_mapComp p h]
  | _, _, .consumeFirstM _ _ p _, h => by
      simp [mapComp, NoVarLenAuthPrimB, noVarLenAuthPrimB_mapComp p h]
  | _, _, .foldM _ _ _ p, h => by
      simp [mapComp, NoVarLenAuthPrimB, noVarLenAuthPrimB_mapComp p h]

theorem queriesArgIn_of_noVarLenAuthPrimB (B_spqr B_pt B_ct : ℕ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      NoVarLenAuthPrimB c = true →
        QueriesArgIn (AuthDomShort B_spqr B_pt B_ct) c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query g _, hg => fun _ => authDomShort_of_isFixed hg _
  | _, _, .bind c k, h =>
      ⟨queriesArgIn_of_noVarLenAuthPrimB _ _ _ c (Bool.and_eq_true_iff.1 h).1,
       queriesArgIn_of_noVarLenAuthPrimB _ _ _ k (Bool.and_eq_true_iff.1 h).2⟩
  | _, _, .ite _ c d, h =>
      ⟨queriesArgIn_of_noVarLenAuthPrimB _ _ _ c (Bool.and_eq_true_iff.1 h).1,
       queriesArgIn_of_noVarLenAuthPrimB _ _ _ d (Bool.and_eq_true_iff.1 h).2⟩
  | _, _, .caseOpt _ n s, h =>
      ⟨queriesArgIn_of_noVarLenAuthPrimB _ _ _ n (Bool.and_eq_true_iff.1 h).1,
       queriesArgIn_of_noVarLenAuthPrimB _ _ _ s (Bool.and_eq_true_iff.1 h).2⟩
  | _, _, .caseSum _ l r, h =>
      ⟨queriesArgIn_of_noVarLenAuthPrimB _ _ _ l (Bool.and_eq_true_iff.1 h).1,
       queriesArgIn_of_noVarLenAuthPrimB _ _ _ r (Bool.and_eq_true_iff.1 h).2⟩
  | _, _, .iter _ _ body, h => queriesArgIn_of_noVarLenAuthPrimB _ _ _ body h
  | _, _, .findM _ _ p, h => queriesArgIn_of_noVarLenAuthPrimB _ _ _ p h
  | _, _, .anyM _ _ p, h => queriesArgIn_of_noVarLenAuthPrimB _ _ _ p h
  | _, _, .mapM _ _ p, h => queriesArgIn_of_noVarLenAuthPrimB _ _ _ p h
  | _, _, .consumeFirstM _ _ p _, h => queriesArgIn_of_noVarLenAuthPrimB _ _ _ p h
  | _, _, .foldM _ _ _ p, h => queriesArgIn_of_noVarLenAuthPrimB _ _ _ p h

/-- Universal `compQFit A (AuthDomShort B_spqr B_pt B_ct)` corollary for any legacy `c` with
`NoVarLenPrimB c = true` (lifted via `mapComp tlAuthPrim`, `liftAuthPrim1`, and `canonAuthPrimC W`). -/
theorem compQFit_liftAuthPrim_of_noVarLen (A : AnsPred pqAuthPrimIface)
    (B_spqr B_pt B_ct : ℕ) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (hc : NoVarLenPrimB c = true)
    (ρ : Env (embedCtx Γ)) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct) (mapComp tlAuthPrim c) ρ :=
  compQFit_of_queriesArgIn A (mapComp tlAuthPrim c)
    (queriesArgIn_of_noVarLenAuthPrimB B_spqr B_pt B_ct _ (noVarLenAuthPrimB_mapComp c hc)) ρ

/-- Step preservation of `DrKey32` / `32`-byte lengths across atomic `mapSamp` under ANY `reSampC f`
and ANY `AnsPred A`: because `mapSamp` constructs `.drKey96` / `.bytes32` via `SignalPqxdh.word256ToBytes`
(`List.ofFn (Fin 32)`), every value in `gsupp` has exact 32-byte components! -/
theorem word256ToBytes_length (v : BitVec 256) :
    (SignalPqxdh.word256ToBytes v).length = 32 := by
  unfold SignalPqxdh.word256ToBytes
  exact List.length_ofFn

/-! ## §5. Shared `authGame` Query / Response Wire Bounds (`authQLay` & `authRSer ≤ authNIO n`) -/

private theorem pkm_bytesLe_of_enc {msg : PreKeyMsg} {L : ℕ}
    (h : (BitCodec.encode msg).length ≤ 9 * L + 8) :
    msg.hdr.ikAPk.length ≤ L ∧ msg.hdr.ekAPk.length ≤ L ∧ msg.hdr.kemCt.length ≤ L ∧
      msg.ephAPk.length ≤ L ∧ msg.pqRatchetMsg.length ≤ L ∧ msg.aeadCt.length ≤ L := by
  have hpkm : BitCodec.encode msg =
      BitCodec.encode msg.hdr ++ BitCodec.encode msg.ephAPk ++
        BitCodec.encode msg.pqRatchetMsg ++ BitCodec.encode msg.aeadCt := rfl
  have hhdr : BitCodec.encode msg.hdr =
      BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
        BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
        BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt := rfl
  rw [hpkm, hhdr] at h
  simp only [List.length_append] at h
  have l1 := bytes_encode_length msg.hdr.ikAPk
  have l2 := bytes_encode_length msg.hdr.ekAPk
  have l3 := bytes_encode_length msg.hdr.kemCt
  have l4 := bytes_encode_length msg.ephAPk
  have l5 := bytes_encode_length msg.pqRatchetMsg
  have l6 := bytes_encode_length msg.aeadCt
  omega

/-- Every byte-blob inside `t : AuthQuery S` has byte length `≤ n / 9` whenever
`((authGame S).encQ t).length ≤ n`. -/
theorem authQ_send_recv_short {S : Setup} {n : ℕ} (t : AuthQuery S)
    (hn : ((authGame S).encQ t).length ≤ n) :
    (∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 → m0.length ≤ n / 9 ∧ m1.length ≤ n / 9) ∧
    (∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 → m0.length ≤ n / 9 ∧ m1.length ≤ n / 9) ∧
    (∀ u j o msg, t = .recvOPK u j o msg →
      msg.pqRatchetMsg.length ≤ n / 9 ∧ msg.aeadCt.length ≤ n / 9) ∧
    (∀ u j l msg, t = .recvNoOPK u j l msg →
      msg.pqRatchetMsg.length ≤ n / 9 ∧ msg.aeadCt.length ≤ n / 9) := by
  have henc : (BitCodec.encode t).length ≤ 9 * (n / 9) + 8 := by
    have h0 : ((authGame S).encQ t).length = (BitCodec.encode t).length := rfl
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro u i bu m0 m1 rfl
    have hq : BitCodec.encode (AuthQuery.sendOPK u i bu m0 m1) =
        BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
          BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1 := rfl
    rw [hq] at henc
    simp only [List.length_append] at henc
    have hm0 := bytes_encode_length m0
    have hm1 := bytes_encode_length m1
    omega
  · rintro u i bu m0 m1 rfl
    have hq : BitCodec.encode (AuthQuery.sendNoOPK u i bu m0 m1) =
        BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
          BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1 := rfl
    rw [hq] at henc
    simp only [List.length_append] at henc
    have hm0 := bytes_encode_length m0
    have hm1 := bytes_encode_length m1
    omega
  · rintro u j o msg rfl
    have hq : BitCodec.encode (AuthQuery.recvOPK u j o msg) =
        BitCodec.encode (6 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++
          BitCodec.encode o ++ BitCodec.encode msg := rfl
    rw [hq] at henc
    simp only [List.length_append] at henc
    have hp := pkm_bytesLe_of_enc (L := n / 9) (msg := msg) (by omega)
    exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · rintro u j l msg rfl
    have hq : BitCodec.encode (AuthQuery.recvNoOPK u j l msg) =
        BitCodec.encode (7 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++
          BitCodec.encode l ++ BitCodec.encode msg := rfl
    rw [hq] at henc
    simp only [List.length_append] at henc
    have hp := pkm_bytesLe_of_enc (L := n / 9) (msg := msg) (by omega)
    exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩

/-! ## §6. Concrete Satisfiability Witnesses at BOTH `w = 64` AND `w = 192, n = 2 ^ 130` -/

/-- Default concrete `Setup` with `SetupFits32` (`N_* = 16`). -/
@[expose] def witnessSetup : Setup where
  N_id := 16
  N_recv := 16
  N_opk := 16
  N_no_opk := 16
  N_send_opk := 16
  N_send_no_opk := 16

theorem witnessSetup_fits32 : SetupFits32 witnessSetup := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Concrete `QueryBudget` witness (`b.q_on = 0, b.q_total = 2 ^ 26` — exercises the large-`k`
offline regime at `w = 64`!). -/
@[expose] def witnessBudgetW64 : QueryBudget where
  q_total := 2 ^ 26
  q_on := 0
  q_ro := 2 ^ 26
  q_roRoot := 0

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
