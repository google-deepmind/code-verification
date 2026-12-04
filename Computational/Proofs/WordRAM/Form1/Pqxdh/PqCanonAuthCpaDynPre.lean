/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaPhaseFits -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynX -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaNonStep -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkB
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaChPre
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX
import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# `(n, q_cap)`-Decoupled Reachability & Tight Output-Length Closers (`PqCanonAuthCpaDynPre`)

Untrusted proof-side module (`Computational/Proofs/`, `std3` axioms only; zero `sorry`/`admit`,
zero heartbeats/recDepth raises, zero file/section-wide linter suppressions).

Provides:
1. **`AuCpaSide` monotonicity & `(n, q_cap)`-decoupled reachability** (`AuCpaReach1`, `AuCpaReachP`,
   `AuCpaReach2`) across all `AuCpaSide S b w n` and `q_cap ≤ n ∧ q_cap ≤ 2 ^ 20` (valid at both
   Regime A `w = 64, n = 2 ^ 20` and Regime B `w = 192, n = 2 ^ 130, q_cap = 2 ^ 20` with zero
   `n ≤ ramWireMax` assumption);
2. **Response & challenge bit-encoding bounds** across `handlePre`, `chDone`, `resume`, `handlePost`,
   and `finish`, plus `≤ 3000`-bit RO response bounds (`canonAuCpa_post_ro_len`,
   `canonAuCpa_pre_ro_len`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynPre

open _root_.MainSecurity (BitCodec RAMWidthOK ramTime)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var bits bundleOfV bundleV pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput QueryBudget Setup
  authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authRT pqAuthPrimIface
  preKeyMsgT preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaDefaultChC cpaPayloadTy cpaStTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext authHybridStateFixedTy idealShadowTy
  letV recvQTy sendQTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface aiAuthPrim compRename embedTy mapComp
  mapSamp projVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap
  avlInsertAtPathC avlSearchB192C avlSearchPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authFixedShadowStTy authQueryAtomicTy authRecvQAtomicTy
  authRespAtomicTy authSendQAtomicTy corruptFixedKB dispatchAuthQ fixedHasWonE fixedRoCacheE
  fixedRootRoCacheE genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB registerFixedKB roAvlTy
  roBothAvlTy roFixedShadowArmC roListAtomicTy roRootAvlTy roRootFixedShadowArmC roRootListAtomicTy
  roRootShadowStepC roShadowStepC syncFixedShadowRespC syncRoBothC syncRoHeadB192C
  syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowBind2C shadowBindC shadowFstC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH cpaBaseArmC cpaKindChDoneC cpaKindHandlePostC cpaKindHandlePreC
   cpaKindResumeC cpaRebuildE cpaRecvArmC cpaRecvKC cpaSendSlotKB liftAuthPrim1 shA)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_le)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp canonAuthPTag
  canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (cpaH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (gsupp_canonAuthPrimReSamp_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO cpaChOK pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort (pqBaseSampFn_support_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (gsupp_shadowArmC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32 RoAvlInv
  RoBothAvlInv RoRootAvlInv roRootShadowStepC_preserves roShadowStepC_preserves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaDomShort (CpaQueryShort CpaRoBothInv
  cpaAvlHStep cpaAvlHStep_mono cpaKindHandlePostC_ok cpaKindResumeC_ok cpaQueryShort_of_encQ
  prfRoList_projVal prfRootList_projVal projVal_cpaSt_fhst projVal_fhst_base)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaChPre (cpa_chPre_inr)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX (cpa_hw0)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaLev (BLen CtxLev NatLN TyLev ValLev
  auAuthPrimCapG_canon_le maxIterC omaxOk omaxOk_omax tyAllowedB tyLevConst tyLevLeNormB tyLevOkB
  tyLevZero tyLevZero_okB valLev_leNorm)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFits (auCpaChOutShp auCpaPayShp
  auCpaPayShp_932068_ok auCpaPreOutShp auCpaRecvQShp auCpaRespShp auCpaStShp auCpaStShp_932068_ok
  checkPostB cpaArmCorrupt cpaArmCtx cpaArmGenOpk cpaArmGenSpk cpaArmInitPrin cpaArmRegister
  cpaArmRevealDh cpaArmRo cpaArmRoRoot cpaArmSendPost cpaArmSendPre gInB gYB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkB
  (check_armSendPre_false_932068 check_armSendPre_true_932068)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaNonStep (cpaYOKLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynX (CpaStateBnd)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaPhaseFits (AuCpaSide CpaPauseInv
  CpaStInv authQuery_arg_lev_ln canonAuCpa_fitsCD canonAuCpa_fitsFin canonAuCpa_fitsInit
  canonAuCpa_fitsPost canonAuCpa_fitsPre canonAuCpa_fitsRes canonAuCpa_post_noDhSecrets
  canonAuCpa_pre_noDhSecrets canonAuCpa_res_noDhSecrets cpaBaseArmC_loops_iter cpaFullStTy cpaLKey
  cpaM cpaNBase cpaNStep cpaRecv_li cpaSendPost_li cpaSendPre_li cpa_avlHeightCap_le_400
  cpa_fuels_le_cpaM loopsOkC loopsOkC_liftAuthPrim1 loopsOkC_mapComp loopsOkC_mapSamp
  loopsOkC_rename loopsOkE loopsOkE_of_noLoops loopsOkLegC loopsOkLegC_corrupt loopsOkLegC_genOpk
  loopsOkLegC_genSpk loopsOkLegC_initPrin loopsOkLegC_of_noLoops loopsOkLegE loopsOkLegE_of_noLoops
  maxIterC_liftAuthPrim1_none maxIterC_rename natLitOkC noVarAtC noVarAtC_congr
  roFixedShadowArmC_iter roFixedShadowArmC_loops roRootFixedShadowArmC_iter
  roRootFixedShadowArmC_loops runCheckPost shadowArmC_loops_iter valLev_of_no123B zeroAuthQV)

/-! ## §1. Canonical `auCpaCapG` Identity Bridges & `AuCpaSide` Monotonicity -/

theorem auAuthPrimCapG_canonAuthPTag (cap : ℕ) (g : AuthPTag) :
    auAuthPrimCapG cap (canonAuthPTag tightWidths g) = auAuthPrimCapG cap g := by
  rcases g with t | t <;> cases t <;> rfl

private theorem authNIO_mono {q n : ℕ} (hqn : q ≤ n) : authNIO q ≤ authNIO n := by
  dsimp only [authNIO]
  exact max_le (le_trans (Nat.add_le_add_right hqn _) (le_max_left _ _)) (le_max_right _ _)

private theorem authNIO_div9_mono {q n : ℕ} (hqn : q ≤ n) :
    authNIO q / 9 ≤ authNIO n / 9 :=
  Nat.div_le_div_right (authNIO_mono hqn)

private theorem ramTime_mono_n (cb q n₁ n₂ : ℕ) (h : n₁ ≤ n₂) :
    ramTime cb q n₁ ≤ ramTime cb q n₂ := by
  unfold ramTime
  exact Nat.add_le_add_right
    (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1))) _) _

private theorem pqxdhRAMTimeMin_mono_nIO (S : Setup) (b : QueryBudget) (q_off n₁ n₂ : ℕ)
    (h : n₁ ≤ n₂) :
    pqxdhRAMTimeMin S b q_off n₁ ≤ pqxdhRAMTimeMin S b q_off n₂ := by
  have hU : pqxdhRAMTime S b n₁ ≤ pqxdhRAMTime S b n₂ := ramTime_mono_n _ _ n₁ n₂ h
  have hSp : pqxdhRAMTimeSplit S b q_off n₁ ≤ pqxdhRAMTimeSplit S b q_off n₂ :=
    ramTime_mono_n _ _ n₁ n₂ h
  exact le_min (le_trans (min_le_left _ _) hU) (le_trans (min_le_right _ _) hSp)

theorem auCpaSide_mono_n {S : Setup} {b : QueryBudget} {w q n : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q ≤ n) :
    AuCpaSide S b w q := by
  refine ⟨hSide.1, hSide.2.1, hSide.2.2.1, ?_⟩
  have hNIO : authNIO q ≤ authNIO n := authNIO_mono hqn
  have hT := pqxdhRAMTimeMin_mono_nIO S b (b.q_ro + b.q_roRoot) (authNIO q) (authNIO n) hNIO
  have hW := hSide.2.2.2
  unfold RAMWidthOK at hW ⊢
  have hlog : Nat.log 2 ((2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO q) +
      authNIO q + 1) * (w + 1)) ≤
      Nat.log 2 ((2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) +
      authNIO n + 1) * (w + 1)) :=
    Nat.log_mono_right (Nat.mul_le_mul_right (w + 1) (by omega))
  omega

/-! ## §2. Tight Response Shapes, Loop Accumulators, & `(n, q_cap)` Reachability -/

/-- `k5 = 0` response shape (`≤ 1,000,000 + 2 * L4` bytes on every leaf; zero `y`-dependence). -/
@[expose] def auCpaNoYRespShp : TyLev authRespAtomicTy :=
  tyLevConst ⟨1000000, 0, 0, 0, 2, 0⟩ authRespAtomicTy

/-- Tight `resume` response shape: `k5 = 1` ONLY on `aSendFresh`/`aSendUnfresh`'s `aeadCt` leaf,
`k5 = 0` everywhere else. -/
@[expose] def auCpaTightRespShp : TyLev authRespAtomicTy :=
  let b0 : BLen := ⟨1000000, 0, 0, 0, 2, 0⟩
  let bY : BLen := ⟨1000000, 0, 0, 0, 2, 1⟩
  let pkmTight : TyLev preKeyMsgT :=
    ((b0, (b0, ((), ((), ((), b0))))), (b0, (b0, bY)))
  let unfreshTight := ((b0, (b0, b0)), (b0, (b0, pkmTight)))
  ((), (tyLevConst b0 _, (tyLevConst b0 _, (tyLevConst b0 _, (tyLevConst b0 _,
    (pkmTight, (unfreshTight, ((), (tyLevConst b0 _, (tyLevConst b0 _,
      (tyLevConst b0 _, tyLevConst b0 _)))))))))))

private theorem check_resume_tightResp (S : Setup) :
    checkPostB 932068 false
      (CtxLev.cons (t := cpaFullStTy) (auCpaStShp 932068)
        (CtxLev.cons (t := embedTy cpaPayloadTy) (auCpaPayShp 932068)
          (CtxLev.cons (t := .opt (PB authMaxWireLen)) gYB .nil)))
      (cpaKindResumeC S) (auCpaTightRespShp, auCpaStShp 932068) = true := by kernel_rfl

private theorem check_post_initPrin_noY (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 ())
      (cpaArmInitPrin S F) (auCpaNoYRespShp, auCpaStShp 932068) = true := by kernel_rfl

private theorem check_post_corrupt_noY (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 ())
      (cpaArmCorrupt S F) (auCpaNoYRespShp, auCpaStShp 932068) = true := by kernel_rfl

private theorem check_post_genSpk_noY (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 ((), ()))
      (cpaArmGenSpk S F) (auCpaNoYRespShp, auCpaStShp 932068) = true := by kernel_rfl

private theorem check_post_genOpk_noY (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 ((), ((), ())))
      (cpaArmGenOpk S F) (auCpaNoYRespShp, auCpaStShp 932068) = true := by kernel_rfl

private theorem check_post_send_true_noY (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 (tyLevConst gInB authSendQAtomicTy))
      (cpaArmSendPost S F true) (auCpaNoYRespShp, auCpaStShp 932068) = true := by kernel_rfl

private theorem check_post_send_false_noY (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 (tyLevConst gInB authSendQAtomicTy))
      (cpaArmSendPost S F false) (auCpaNoYRespShp, auCpaStShp 932068) = true := by kernel_rfl

private theorem check_post_recv_true_noY (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 auCpaRecvQShp)
      (cpaRecvArmC S F true (Γ := [(authCodec S).Q])) (auCpaNoYRespShp, auCpaStShp 932068) = true := by
  kernel_rfl

private theorem check_post_recv_false_noY (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 auCpaRecvQShp)
      (cpaRecvArmC S F false (Γ := [(authCodec S).Q])) (auCpaNoYRespShp, auCpaStShp 932068) = true := by
  kernel_rfl

private theorem check_post_ro_noY (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 gInB)
      (cpaArmRo S F) (auCpaNoYRespShp, auCpaStShp 932068) = true := by kernel_rfl

private theorem check_post_roRoot_noY (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 (gInB, gInB))
      (cpaArmRoRoot S F) (auCpaNoYRespShp, auCpaStShp 932068) = true := by kernel_rfl

private theorem check_post_revealDh_noY (S : Setup) :
    checkPostB 932068 false (cpaArmCtx 932068 ())
      (cpaArmRevealDh S) (auCpaNoYRespShp, auCpaStShp 932068) = true := by kernel_rfl

private theorem check_post_register_noY (S : Setup) :
    checkPostB 932068 false (cpaArmCtx 932068 gInB)
      (cpaArmRegister S) (auCpaNoYRespShp, auCpaStShp 932068) = true := by kernel_rfl

/-! ### Monotonicity of `ValLev` in `(L4, L5)` -/

private theorem valLev_mono_45 {L1 L2 L3 L4 L4' L5 L5' : ℕ} (h4 : L4 ≤ L4') (h5 : L5 ≤ L5') :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) (v : t.denote),
      ValLev L1 L2 L3 L4 L5 t sh v → ValLev L1 L2 L3 L4' L5' t sh v
  | .base (.pbytes _), sh, v, h | .base (.bytes _), sh, v, h => by
      change v.length ≤ sh.eval L1 L2 L3 L4 L5 at h
      show v.length ≤ sh.eval L1 L2 L3 L4' L5'
      dsimp only [BLen.eval] at h ⊢
      have hm4 := Nat.mul_le_mul_left sh.k4 h4
      have hm5 := Nat.mul_le_mul_left sh.k5 h5
      omega
  | .base .pu32, _, _, h | .base .u8, _, _, h | .base .u32, _, _, h | .base .u64, _, _, h
  | .base .bv128, _, _, h | .base .bv256, _, _, h | .base .bv512, _, _, h
  | .base (.fin _), _, _, h | .base .pk, _, _, h | .base .idKey, _, _, h
  | .base .plain, _, _, h | .base .pt, _, _, h | .base .ghostSt, _, _, h
  | .base .binSt, _, _, h | .unit, _, _, h | .bool, _, _, h | .nat, _, _, h => h
  | .opt _, _, none, _ => trivial
  | .opt t, sh, some a, h => valLev_mono_45 h4 h5 t sh a h
  | .list t, sh, l, h => fun x hx => valLev_mono_45 h4 h5 t sh x (h x hx)
  | .tbl t, sh, m, h => fun i => valLev_mono_45 h4 h5 t sh (m i) (h i)
  | .prod a b, sh, v, h =>
      ⟨valLev_mono_45 h4 h5 a sh.1 v.1 h.1, valLev_mono_45 h4 h5 b sh.2 v.2 h.2⟩
  | .sum a _, sh, .inl x, h => valLev_mono_45 h4 h5 a sh.1 x h
  | .sum _ b, sh, .inr y, h => valLev_mono_45 h4 h5 b sh.2 y h

/-! ### `(n, q_cap)`-Decoupled Reachability Invariants (`AuCpaReach{1,P,2}`) -/

/-- Stage-1 `(n, q_cap)` reachable-state invariant (`q_cap ≤ n ∧ q_cap ≤ 2 ^ 20`). -/
@[expose] def AuCpaReach1 (S : Setup) (b : QueryBudget) (n q_cap k : ℕ)
    (s : cpaFullStTy.denote) : Prop :=
  CpaStInv S b n k s ∧ CpaStInv S b q_cap k s

/-- Paused `(n, q_cap)` reachable-state invariant. -/
@[expose] def AuCpaReachP (S : Setup) (b : QueryBudget) (n q_cap k : ℕ)
    (pv : (embedTy cpaPayloadTy).denote) (s : cpaFullStTy.denote) : Prop :=
  CpaPauseInv S b n k pv s ∧ CpaPauseInv S b q_cap k pv s

/-- Stage-2 `(n, q_cap)` reachable-state invariant: full `CpaStInv` at `n` + `(L4 = q_cap / 9,
L5 = authNIO n / 9)` post-fixed-point `ValLev` + `116508`-capped RO tables. -/
@[expose] def AuCpaReach2 (S : Setup) (b : QueryBudget) (n q_cap k : ℕ)
    (s : cpaFullStTy.denote) : Prop :=
  CpaStInv S b n k s ∧
  ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) s ∧
  CpaRoBothInv 116508 k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) s

set_option linter.constructorNameAsVariable false in
theorem AuCpaReach1.toReach2 {S : Setup} {b : QueryBudget} {n q_cap k : ℕ}
    (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20) {s : cpaFullStTy.denote}
    (h : AuCpaReach1 S b n q_cap k s) :
    AuCpaReach2 S b n q_cap k s := by
  have hLK : cpaLKey q_cap ≤ 116508 := by unfold cpaLKey; omega
  have hNIO : authNIO q_cap / 9 ≤ authNIO n / 9 := authNIO_div9_mono hqn
  exact ⟨h.1, valLev_mono_45 le_rfl hNIO _ _ s h.2.lev, h.2.ro.mono hLK le_rfl le_rfl⟩

set_option linter.constructorNameAsVariable false in
/-- Extract `CpaStateBnd 14563 29127 116508 116508` from `AuCpaReach2` at arbitrary `n`. -/
theorem AuCpaReach2.toStateBnd {S : Setup} {b : QueryBudget} {n q_cap k : ℕ}
    {s : cpaFullStTy.denote} (h : AuCpaReach2 S b n q_cap k s) :
    CpaStateBnd 14563 29127 116508 116508 s.1.1.2.2 s.2 := by
  have hb := h.1.toStateBnd
  refine
    { prin_ok := hb.prin_ok
      spk_ok := hb.spk_ok
      opk_ok := hb.opk_ok
      ro_ok := fun e he => by
        have hmem : e ∈ AuthCpaDomShort.prfRoList (projVal cpaStTy s.1.1).2.2.1.1 := by
          rw [projVal_cpaSt_fhst, projVal_fhst_base, ← prfRoList_projVal]; exact he
        have hr := h.2.2.ro_ok e hmem
        obtain ⟨hd1, hd2, hd3⟩ := hr.2
        exact ⟨hr.1, ⟨by omega, by omega, by omega⟩⟩
      root_ok := fun e he => by
        have hmem : e ∈ AuthCpaDomShort.prfRootList (projVal cpaStTy s.1.1).2.2.1.1 := by
          rw [projVal_cpaSt_fhst, projVal_fhst_base, ← prfRootList_projVal]; exact he
        have hr := h.2.2.root_ok e hmem
        obtain ⟨hr1, hr2⟩ := hr.2.2
        exact ⟨hr.1, hr.2.1, by omega, by omega⟩
      mkCache_ok := hb.mkCache_ok
      sh_ok := hb.sh_ok }

theorem AuCpaReach1.toStateBnd {S : Setup} {b : QueryBudget} {n q_cap k : ℕ}
    (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20) {s : cpaFullStTy.denote}
    (h : AuCpaReach1 S b n q_cap k s) :
    CpaStateBnd 14563 29127 116508 116508 s.1.1.2.2 s.2 :=
  (h.toReach2 hqn hq20).toStateBnd

/-! ### Bit-encoding length bounds from `auCpaTightRespShp`, `auCpaNoYRespShp`, `auCpaRespShp`,
and `auCpaChOutShp` -/

private theorem tagLen_le_12 (k : ℕ) (hk : k ≤ 11) : (BitCodec.encode k).length ≤ 12 := by
  have h1 := encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
  omega

private theorem valLev_tyLevConst_mono {L4 L5 L4' L5' : ℕ} {b₁ b₂ : BLen}
    (hb : b₁.eval 0 0 0 L4 L5 ≤ b₂.eval 0 0 0 L4' L5') :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      ValLev 0 0 0 L4 L5 t (tyLevConst b₁ t) v →
      ValLev 0 0 0 L4' L5' t (tyLevConst b₂ t) v
  | .base b, v, hv => by
      cases b <;> first | exact hv | exact le_trans hv hb
  | .unit, _, h | .bool, _, h | .nat, _, h => h
  | .opt t, v, hv => by cases v with | none => trivial | some a => exact valLev_tyLevConst_mono hb t a hv
  | .list t, l, hl => fun x hx => valLev_tyLevConst_mono hb t x (hl x hx)
  | .tbl t, m, hm => fun i => valLev_tyLevConst_mono hb t (m i) (hm i)
  | .prod a b, v, hv => ⟨valLev_tyLevConst_mono hb a v.1 hv.1, valLev_tyLevConst_mono hb b v.2 hv.2⟩
  | .sum a b, v, hv => by cases v with | inl x => exact valLev_tyLevConst_mono hb a x hv | inr y => exact valLev_tyLevConst_mono hb b y hv

private theorem rdec_encode_len_of_tight {S : Setup} (q : AuthQuery S) {L4 L5 : ℕ}
    (hL4 : L4 ≤ 189326) {r : authRT.denote} (hno : NoDhSecretsAuth r)
    (hr : ValLev 0 0 0 L4 L5 authRespAtomicTy auCpaTightRespShp r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 9 * L5 + 137000000 := by
  have u32Len : ∀ x : UInt32, (BitCodec.encode x).length = 32 := fun _ => rfl
  rcases r with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | v4 | v5 | v6 | u7 | v8 | ⟨d1, d2, d3⟩ | ⟨a, b⟩ | dh
  · have ht := tagLen_le_12 0 (by decide)
    change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
  · dsimp only [ValLev, auCpaTightRespShp, tyLevConst, PqCanonAuthCpaLev.baseLevConst, BLen.eval] at hr
    have ht := tagLen_le_12 1 (by decide)
    have := bytes_encode_length a; have := bytes_encode_length b
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValLev, auCpaTightRespShp, tyLevConst, PqCanonAuthCpaLev.baseLevConst, BLen.eval] at hr
    have ht := tagLen_le_12 2 (by decide); have := bytes_encode_length pk
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValLev, auCpaTightRespShp, tyLevConst, PqCanonAuthCpaLev.baseLevConst, BLen.eval] at hr
    have ht := tagLen_le_12 3 (by decide)
    have := bytes_encode_length a; have := bytes_encode_length b
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append]; omega
  · rcases v4 with ⟨ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig⟩
    dsimp only [ValLev, auCpaTightRespShp, tyLevConst, PqCanonAuthCpaLev.baseLevConst, BLen.eval] at hr
    have ht := tagLen_le_12 4 (by decide)
    have := bytes_encode_length ik; have := bytes_encode_length spk
    have := bytes_encode_length ssig; have := bytes_encode_length pqpk
    have := bytes_encode_length pqsig
    have hop : (BitCodec.encode (bundleOfV (ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig)).opkB?).length ≤
        9 * (1000000 + 2 * L4) + 200 := by
      rcases opk? with _ | ⟨oid, ob⟩
      · change [false].length ≤ _; simp
      · have hob : ob.length ≤ 1000000 + 2 * L4 := by
          have h0 := hr.2.2.2.2.1.2; dsimp only [ValLev, BLen.eval] at h0; omega
        have := bytes_encode_length ob
        change (true :: (BitCodec.encode oid ++ BitCodec.encode ob)).length ≤ _
        simp only [List.length_cons, List.length_append, u32Len]; omega
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode sid ++
      BitCodec.encode spk ++ BitCodec.encode ssig ++
      BitCodec.encode (bundleOfV (ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig)).opkB? ++
      BitCodec.encode pqid ++ BitCodec.encode pqpk ++ BitCodec.encode pqsig)).length ≤ _
    simp only [List.length_append, u32Len]; omega
  · rcases v5 with ⟨⟨ik, ek, sid, oid?, pqid, kct⟩, eph, pqm, act⟩
    dsimp only [ValLev, auCpaTightRespShp, BLen.eval] at hr
    have ht := tagLen_le_12 5 (by decide)
    have := bytes_encode_length ik; have := bytes_encode_length ek
    have := bytes_encode_length kct; have := bytes_encode_length eph
    have := bytes_encode_length pqm; have := bytes_encode_length act
    have ho : (BitCodec.encode oid?).length ≤ 33 := by
      rcases oid? with _ | oid; · decide
      · change (true :: BitCodec.encode oid).length ≤ _; simp [u32Len]
    change (BitCodec.encode (5 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode ek ++
      BitCodec.encode sid ++ BitCodec.encode oid? ++ BitCodec.encode pqid ++
      BitCodec.encode kct ++ BitCodec.encode eph ++ BitCodec.encode pqm ++
      BitCodec.encode act)).length ≤ _
    simp only [List.length_append, u32Len]; omega
  · rcases v6 with ⟨⟨dk1, dk2, dk3⟩, a1, a2, ⟨ik, ek, sid, oid?, pqid, kct⟩, eph, pqm, act⟩
    dsimp only [ValLev, auCpaTightRespShp, tyLevConst, PqCanonAuthCpaLev.baseLevConst, BLen.eval] at hr
    have ht := tagLen_le_12 6 (by decide)
    have := bytes_encode_length dk1; have := bytes_encode_length dk2; have := bytes_encode_length dk3
    have := bytes_encode_length a1; have := bytes_encode_length a2
    have := bytes_encode_length ik; have := bytes_encode_length ek
    have := bytes_encode_length kct; have := bytes_encode_length eph
    have := bytes_encode_length pqm; have := bytes_encode_length act
    have ho : (BitCodec.encode oid?).length ≤ 33 := by
      rcases oid? with _ | oid; · decide
      · change (true :: BitCodec.encode oid).length ≤ _; simp [u32Len]
    change (BitCodec.encode (6 : ℕ) ++
      (BitCodec.encode dk1 ++ BitCodec.encode dk2 ++ BitCodec.encode dk3) ++
      BitCodec.encode a1 ++ BitCodec.encode a2 ++
      ((BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode sid ++
        BitCodec.encode oid? ++ BitCodec.encode pqid ++ BitCodec.encode kct) ++
        BitCodec.encode eph ++ BitCodec.encode pqm ++ BitCodec.encode act)).length ≤ _
    simp only [List.length_append, u32Len]; omega
  · have ht := tagLen_le_12 7 (by decide)
    change (BitCodec.encode (7 : ℕ)).length ≤ _; omega
  · rcases v8 with ⟨⟨dk1, dk2, dk3⟩, a1, a2, pt⟩
    dsimp only [ValLev, auCpaTightRespShp, tyLevConst, PqCanonAuthCpaLev.baseLevConst, BLen.eval] at hr
    have ht := tagLen_le_12 8 (by decide)
    have := bytes_encode_length dk1; have := bytes_encode_length dk2; have := bytes_encode_length dk3
    have := bytes_encode_length a1; have := bytes_encode_length a2; have := bytes_encode_length pt
    change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode dk1 ++ BitCodec.encode dk2 ++ BitCodec.encode dk3) ++
      BitCodec.encode a1 ++ BitCodec.encode a2 ++ BitCodec.encode pt).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValLev, auCpaTightRespShp, tyLevConst, PqCanonAuthCpaLev.baseLevConst, BLen.eval] at hr
    have ht := tagLen_le_12 9 (by decide)
    have := bytes_encode_length d1; have := bytes_encode_length d2; have := bytes_encode_length d3
    change (BitCodec.encode (9 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3)).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValLev, auCpaTightRespShp, tyLevConst, PqCanonAuthCpaLev.baseLevConst, BLen.eval] at hr
    have ht := tagLen_le_12 10 (by decide)
    have := bytes_encode_length a; have := bytes_encode_length b
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append]; omega
  · exact hno.elim

private theorem noY_le_tight :
    tyLevLeNormB authRespAtomicTy auCpaNoYRespShp auCpaTightRespShp = true := by kernel_rfl

private theorem rdec_encode_len_of_noY {S : Setup} (q : AuthQuery S) {L4 L5 : ℕ}
    (hL4 : L4 ≤ 116508) {r : authRT.denote} (hno : NoDhSecretsAuth r)
    (hr : ValLev 0 0 0 L4 L5 authRespAtomicTy auCpaNoYRespShp r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 137000000 := by
  have hr0 : ValLev 0 0 0 L4 0 authRespAtomicTy auCpaNoYRespShp r :=
    valLev_tyLevConst_mono (by dsimp [BLen.eval]; omega) authRespAtomicTy r hr
  have ht := valLev_leNorm (Nat.zero_le L4) authRespAtomicTy auCpaNoYRespShp auCpaTightRespShp r
    noY_le_tight hr0
  simpa using rdec_encode_len_of_tight q (hL4.trans (by decide)) hno ht

private theorem rdec_encode_len_of_respShp_cap20 {S : Setup} (q : AuthQuery S) {q_cap : ℕ}
    (hq20 : q_cap ≤ 2 ^ 20) {r : authRT.denote} (hno : NoDhSecretsAuth r)
    (hr : ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) authRespAtomicTy auCpaRespShp r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 137000000 := by
  have hq4 : q_cap / 9 ≤ 116508 := by omega
  have hq5 : authNIO q_cap / 9 ≤ 145635 := le_trans (authNIO_div9_mono hq20) (by decide)
  have hNoY : ValLev 0 0 0 189326 0 authRespAtomicTy auCpaTightRespShp r :=
    valLev_leNorm (Nat.zero_le _) _ _ _ r noY_le_tight
      (valLev_tyLevConst_mono (by dsimp [BLen.eval]; omega) _ r hr)
  simpa using rdec_encode_len_of_tight q le_rfl hno hNoY

private theorem ch_encode_len_of_chOutShp {q_cap : ℕ} (hq20 : q_cap ≤ 2 ^ 20)
    {c : Bytes × Bytes × Bytes}
    (hc : ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9)
      (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
      (auCpaChOutShp 932068) c) :
    (BitCodec.encode c).length ≤ 12000000 := by
  rcases c with ⟨ad, m0, m1⟩
  dsimp only [ValLev, auCpaChOutShp, BLen.eval] at hc
  have := bytes_encode_length ad
  have := bytes_encode_length m0
  have := bytes_encode_length m1
  change (BitCodec.encode ad ++ (BitCodec.encode m0 ++ BitCodec.encode m1)).length ≤ 12000000
  simp only [List.length_append]
  omega

/-! ### Raw `runCheckPost` output-shape extractors for `resume`, `handlePost`, & `handlePre` -/

private theorem zeroAuthQV_lev_ln (b : QueryBudget) (n k : ℕ) :
    ValLev 0 0 0 0 (authNIO n / 9) authQueryAtomicTy (tyLevZero authQueryAtomicTy)
      zeroAuthQV ∧
    NatLN (cpaNStep b n k) authQueryAtomicTy zeroAuthQV :=
  ⟨trivial, Nat.zero_le _⟩

private theorem noVarAt2_wireEval_eq {w : ℕ} (A : AnsPred pqAuthPrimIface)
    (Qp : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {a b_ty c_ty t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqAuthPrimIface [a, b_ty, c_ty] t)
    (hn : noVarAtC 2 cm = true) (x : a.denote) (y : b_ty.denote) (z1 z2 : c_ty.denote) :
    wireEval cm (.cons x (.cons y (.cons z1 .nil))) =
      wireEval cm (.cons x (.cons y (.cons z2 .nil))) :=
  (noVarAtC_congr (w := w) A Qp cm 2 (.cons x (.cons y (.cons z1 .nil)))
    (.cons x (.cons y (.cons z2 .nil)))
    (fun {_} vr hvr => by
      cases vr with
      | zero => rfl
      | succ v1 =>
        cases v1 with
        | zero => rfl
        | succ v2 =>
          cases v2 with
          | zero => exact absurd rfl hvr
          | succ v3 => nomatch v3)
    hn).1

private theorem arm_ctx_okB_932068 {a : Ty pqAtomicSig} {sa : TyLev a}
    (ha1 : tyAllowedB a = true) (ha2 : tyLevOkB a sa = true) :
    (cpaArmCtx 932068 sa).okB = true := by
  have hQ1 : tyAllowedB authQueryAtomicTy = true := by kernel_rfl
  have hQ2 : tyLevOkB authQueryAtomicTy (tyLevZero authQueryAtomicTy) = true := tyLevZero_okB _
  show (tyAllowedB a && tyLevOkB a sa &&
    (tyAllowedB cpaFullStTy && tyLevOkB cpaFullStTy (auCpaStShp 932068) &&
      (tyAllowedB authQueryAtomicTy && tyLevOkB authQueryAtomicTy (tyLevZero authQueryAtomicTy) &&
        true))) = true
  rw [ha1, ha2, auCpaStShp_932068_ok.1, auCpaStShp_932068_ok.2, hQ1, hQ2]
  rfl

private theorem mem_gsupp_wireBind {A : AnsPred pqAuthPrimIface}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a}
    {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    {ρ : Env Γ} {y : b.denote}
    (hy : y ∈ gsupp pqAuthPrimIface A (wireEval (.bind c k) ρ)) :
    ∃ x ∈ gsupp pqAuthPrimIface A (wireEval c ρ),
      y ∈ gsupp pqAuthPrimIface A (wireEval k (.cons x ρ)) :=
  mem_gsupp_bind hy

private theorem mem_gsupp_wireRet {A : AnsPred pqAuthPrimIface}
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (hy : y ∈ gsupp pqAuthPrimIface A (wireEval (.ret e) ρ)) :
    y = e.eval ρ :=
  mem_gsupp_pure hy

private theorem wireEval_caseSum_inl {Γ : List (Ty pqAtomicSig)} {a b out : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)} {x : a.denote} {ρ : Env Γ}
    {l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) out}
    {r : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) out}
    (he : e.eval ρ = .inl x) :
    wireEval (.caseSum e l r) ρ = wireEval l (.cons x ρ) := by
  dsimp only [wireEval]; rw [he]

private theorem wireEval_caseSum_inr {Γ : List (Ty pqAtomicSig)} {a b out : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)} {y : b.denote} {ρ : Env Γ}
    {l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) out}
    {r : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) out}
    (he : e.eval ρ = .inr y) :
    wireEval (.caseSum e l r) ρ = wireEval r (.cons y ρ) := by
  dsimp only [wireEval]; rw [he]

set_option linter.constructorNameAsVariable false in
/-- Generic opaque 12-arm `wireEval` reduction for `dispatchAuthQ (.var v0)`. -/
private theorem wireEval_dispatchAuthQ {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (v0 : Var Γ authQueryAtomicTy) (ρ : Env Γ) (q : AuthQuery S)
    (a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (a6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: Γ) out) :
    ρ.get v0 = (authCodec S).qenc q →
    wireEval (dispatchAuthQ (.var v0) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      match q with
      | .initPrin u => wireEval a1 (.cons u.val ρ)
      | .corruptIK u => wireEval a2 (.cons u.val ρ)
      | .genSPK u j => wireEval a3 (.cons (u.val, j.val) ρ)
      | .genOPK u j o => wireEval a4 (.cons (u.val, (j.val, o.val)) ρ)
      | .sendOPK u i bu m0 m1 =>
          wireEval a5 (.cons (u.val, (i.val, (bundleV bu, (m0, m1)))) ρ)
      | .sendNoOPK u i bu m0 m1 =>
          wireEval a6 (.cons (u.val, (i.val, (bundleV bu, (m0, m1)))) ρ)
      | .recvOPK u j o msg =>
          wireEval a7 (.cons (u.val, (j.val, (o.val, preKeyMsgV msg))) ρ)
      | .recvNoOPK u j l msg =>
          wireEval a8 (.cons (u.val, (j.val, (l.val, preKeyMsgV msg))) ρ)
      | .roQuery sec => wireEval a9 (.cons sec ρ)
      | .roRootQuery rk dh => wireEval a10 (.cons (rk, dh) ρ)
      | .revealDhSecrets => wireEval a11 (.cons () ρ)
      | .registerKey sk => wireEval a12 (.cons sk ρ) := by
  unfold dispatchAuthQ; intro hv0
  cases q with
  | initPrin _ => exact wireEval_caseSum_inl (e := .var v0) hv0
  | _ =>
      rw [wireEval_caseSum_inr (e := .var v0) hv0]
      repeat rw [wireEval_caseSum_inr (e := .v0) rfl]
      try rw [wireEval_caseSum_inl (e := .v0) rfl]
      exact wireEval_rename _ _ _ _ (fun vr => by cases vr <;> rfl)

set_option linter.constructorNameAsVariable false in
private theorem cpaArm_post_noY_valLev {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hk : k ≤ 2 * b.q_total + 4)
    {a : Ty pqAtomicSig} {sa : TyLev a} {L1 L2 L3 : ℕ}
    (h123 : L1 + L2 + L3 ≤ q_cap / 9)
    (c : Comp pqAtomicOps pqAuthPrimIface [a, cpaFullStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy cpaFullStTy))
    (ha1 : tyAllowedB a = true)
    (ha2 : tyLevOkB a sa = true)
    (hnVar : noVarAtC 2 c = true)
    (hchk : checkPostB 932068 false (cpaArmCtx 932068 sa) c
      (auCpaNoYRespShp, auCpaStShp 932068) = true)
    (hnat : natLitOkC c = true)
    (hli : loopsOkC (cpaM b) c ∧ omaxOk 400 (maxIterC c))
    (xv : a.denote) (s : cpaFullStTy.denote) (qv : authQueryAtomicTy.denote)
    (hx_lev : ValLev L1 L2 L3 (q_cap / 9) (authNIO n / 9) a sa xv)
    (hx_ln : NatLN (cpaNStep b n k) a xv)
    (hs_lev : ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s) :
    ∀ v ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (wireEval c (.cons xv (.cons s (.cons qv .nil)))),
      ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) (.prod authRespAtomicTy cpaFullStTy)
        (auCpaNoYRespShp, auCpaStShp 932068) v := by
  have hL4 : q_cap / 9 ≤ authNIO n / 9 :=
    Nat.div_le_div_right (le_trans hqn (authNIO_ge_n n))
  have hs_lev' : ValLev L1 L2 L3 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) s :=
    valLev_of_no123B _ _ s (by kernel_rfl) hs_lev
  have hZ : ValLev L1 L2 L3 (q_cap / 9) (authNIO n / 9) authQueryAtomicTy
      (tyLevZero authQueryAtomicTy) zeroAuthQV ∧
      NatLN (cpaNStep b n k) authQueryAtomicTy zeroAuthQV := by
    have hz0 := zeroAuthQV_lev_ln b n k
    exact ⟨valLev_of_no123B _ _ _ (by kernel_rfl)
      (valLev_mono_45 (Nat.zero_le _) le_rfl _ _ _ hz0.1), hz0.2⟩
  have hEq := noVarAt2_wireEval_eq (w := w)
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
    (AuthPTagArgLen (2000000 + 2 * (q_cap / 9))) c hnVar xv s qv zeroAuthQV
  have hr := runCheckPost hSide hk h123 hL4 (Or.inl ⟨rfl, rfl⟩)
    (cpaArmCtx 932068 sa) c (auCpaNoYRespShp, auCpaStShp 932068)
    (.cons xv (.cons s (.cons zeroAuthQV .nil)))
    (arm_ctx_okB_932068 ha1 ha2) hchk hnat hli.1 hli.2
    ⟨hx_lev, hs_lev', hZ.1, trivial⟩ ⟨hx_ln, hs_ln, hZ.2, trivial⟩
  intro v hv
  have hv0 := (hr.2.2.2 v (hEq ▸ hv)).1
  exact ⟨valLev_of_no123B _ _ v.1 (by kernel_rfl) hv0.1,
    valLev_of_no123B _ _ v.2 (by kernel_rfl) hv0.2⟩

set_option linter.constructorNameAsVariable false in
private theorem wireEval_cpaKindHandlePostC {S : Setup} {F : AuthKindFuels}
    (s : cpaFullStTy.denote) (q : AuthQuery S) :
    wireEval (cpaKindHandlePostC S F) (.cons s (.cons ((authCodec S).qenc q) .nil)) =
      match q with
      | .initPrin u =>
          wireEval (cpaArmInitPrin S F)
            (.cons u.val (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .corruptIK u =>
          wireEval (cpaArmCorrupt S F)
            (.cons u.val (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .genSPK u j =>
          wireEval (cpaArmGenSpk S F)
            (.cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .genOPK u j o =>
          wireEval (cpaArmGenOpk S F)
            (.cons (u.val, (j.val, o.val)) (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .sendOPK u i bu m0 m1 =>
          wireEval (cpaArmSendPost S F true)
            (.cons (u.val, (i.val, (bundleV bu, (m0, m1))))
              (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .sendNoOPK u i bu m0 m1 =>
          wireEval (cpaArmSendPost S F false)
            (.cons (u.val, (i.val, (bundleV bu, (m0, m1))))
              (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .recvOPK u j o msg =>
          wireEval (cpaRecvArmC S F true)
            (.cons (u.val, (j.val, (o.val, preKeyMsgV msg)))
              (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .recvNoOPK u j l msg =>
          wireEval (cpaRecvArmC S F false)
            (.cons (u.val, (j.val, (l.val, preKeyMsgV msg)))
              (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .roQuery sec =>
          wireEval (cpaArmRo S F)
            (.cons sec (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .roRootQuery rk dh =>
          wireEval (cpaArmRoRoot S F)
            (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .revealDhSecrets =>
          wireEval (cpaArmRevealDh S)
            (.cons () (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .registerKey sk =>
          wireEval (cpaArmRegister S)
            (.cons sk (.cons s (.cons ((authCodec S).qenc q) .nil))) :=
  wireEval_dispatchAuthQ (.succ .zero) (.cons s (.cons ((authCodec S).qenc q) .nil)) q
    (cpaArmInitPrin S F) (cpaArmCorrupt S F) (cpaArmGenSpk S F) (cpaArmGenOpk S F)
    (cpaArmSendPost S F true) (cpaArmSendPost S F false)
    (cpaRecvArmC S F true) (cpaRecvArmC S F false)
    (cpaArmRo S F) (cpaArmRoRoot S F) (cpaArmRevealDh S) (cpaArmRegister S) rfl

set_option linter.constructorNameAsVariable false in
private theorem wireEval_cpaKindHandlePreC {S : Setup} {F : AuthKindFuels}
    (s : cpaFullStTy.denote) (q : AuthQuery S) :
    wireEval (cpaKindHandlePreC S F) (.cons s (.cons ((authCodec S).qenc q) .nil)) =
      match q with
      | .initPrin u =>
          wireEval (.bind (cpaArmInitPrin S F) (.ret (.inl .v0)))
            (.cons u.val (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .corruptIK u =>
          wireEval (.bind (cpaArmCorrupt S F) (.ret (.inl .v0)))
            (.cons u.val (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .genSPK u j =>
          wireEval (.bind (cpaArmGenSpk S F) (.ret (.inl .v0)))
            (.cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .genOPK u j o =>
          wireEval (.bind (cpaArmGenOpk S F) (.ret (.inl .v0)))
            (.cons (u.val, (j.val, o.val)) (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .sendOPK u i bu m0 m1 =>
          wireEval (cpaArmSendPre S F true)
            (.cons (u.val, (i.val, (bundleV bu, (m0, m1))))
              (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .sendNoOPK u i bu m0 m1 =>
          wireEval (cpaArmSendPre S F false)
            (.cons (u.val, (i.val, (bundleV bu, (m0, m1))))
              (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .recvOPK u j o msg =>
          wireEval (.bind (cpaRecvArmC S F true) (.ret (.inl .v0)))
            (.cons (u.val, (j.val, (o.val, preKeyMsgV msg)))
              (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .recvNoOPK u j l msg =>
          wireEval (.bind (cpaRecvArmC S F false) (.ret (.inl .v0)))
            (.cons (u.val, (j.val, (l.val, preKeyMsgV msg)))
              (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .roQuery sec =>
          wireEval (.bind (cpaArmRo S F) (.ret (.inl .v0)))
            (.cons sec (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .roRootQuery rk dh =>
          wireEval (.bind (cpaArmRoRoot S F) (.ret (.inl .v0)))
            (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .revealDhSecrets =>
          wireEval (.bind (cpaArmRevealDh S) (.ret (.inl .v0)))
            (.cons () (.cons s (.cons ((authCodec S).qenc q) .nil)))
      | .registerKey sk =>
          wireEval (.bind (cpaArmRegister S) (.ret (.inl .v0)))
            (.cons sk (.cons s (.cons ((authCodec S).qenc q) .nil))) :=
  wireEval_dispatchAuthQ (.succ .zero) (.cons s (.cons ((authCodec S).qenc q) .nil)) q
    (.bind (cpaArmInitPrin S F) (.ret (.inl .v0)))
    (.bind (cpaArmCorrupt S F) (.ret (.inl .v0)))
    (.bind (cpaArmGenSpk S F) (.ret (.inl .v0)))
    (.bind (cpaArmGenOpk S F) (.ret (.inl .v0)))
    (cpaArmSendPre S F true)
    (cpaArmSendPre S F false)
    (.bind (cpaRecvArmC S F true) (.ret (.inl .v0)))
    (.bind (cpaRecvArmC S F false) (.ret (.inl .v0)))
    (.bind (cpaArmRo S F) (.ret (.inl .v0)))
    (.bind (cpaArmRoRoot S F) (.ret (.inl .v0)))
    (.bind (cpaArmRevealDh S) (.ret (.inl .v0)))
    (.bind (cpaArmRegister S) (.ret (.inl .v0))) rfl

set_option linter.constructorNameAsVariable false in
private theorem cpaPost_send_valLev {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (opk : Bool) (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hk : k ≤ 2 * b.q_total + 4)
    (cArm : Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))
    (hcArm : cArm = cpaArmSendPost S (AuthKindFuels.ofBudget S b) opk)
    (xv : authSendQAtomicTy.denote) (s : cpaFullStTy.denote) (qv : authQueryAtomicTy.denote)
    (hx_lev : ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) authSendQAtomicTy
      (tyLevConst gInB authSendQAtomicTy) xv)
    (hx_ln : NatLN (cpaNStep b n k) authSendQAtomicTy xv)
    (hs_lev : ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s) :
    let A := nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)
    ∀ v ∈ gsupp pqAuthPrimIface A (wireEval cArm (.cons xv (.cons s (.cons qv .nil)))),
      ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) authRespAtomicTy auCpaNoYRespShp v.1 ∧
      ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) v.2 := by
  subst hcArm
  intro A v hv
  let F := AuthKindFuels.ofBudget S b
  have hF := cpa_fuels_le_cpaM S b hSide
  have hAvl := cpa_avlHeightCap_le_400 hSide
  have hli := cpaSendPost_li S F opk hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.2.2.2 hAvl
  have hn : noVarAtC 2 (cpaArmSendPost S F opk) = true := by cases opk <;> kernel_rfl
  have hnat : natLitOkC (cpaArmSendPost S F opk) = true := by cases opk <;> kernel_rfl
  have hchk : checkPostB 932068 false (cpaArmCtx 932068 (tyLevConst gInB authSendQAtomicTy))
      (cpaArmSendPost S F opk) (auCpaNoYRespShp, auCpaStShp 932068) = true := by
    cases opk
    · exact check_post_send_false_noY S F
    · exact check_post_send_true_noY S F
  generalize cpaArmSendPost S F opk = c at hli hn hnat hchk hv
  exact cpaArm_post_noY_valLev (L1 := 0) (L2 := 0) (L3 := 0) hSide hqn hk (Nat.zero_le _) c
    (by kernel_rfl) (by kernel_rfl) hn hchk hnat hli xv s qv hx_lev hx_ln hs_lev hs_ln v hv

set_option linter.constructorNameAsVariable false in
private theorem cpaPost_recv_valLev {S : Setup} {b : QueryBudget} {w n q_cap k L1 L2 L3 : ℕ}
    (opk : Bool) (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hk : k ≤ 2 * b.q_total + 4)
    (h123 : L1 + L2 + L3 ≤ q_cap / 9)
    (cArm : Comp pqAtomicOps pqAuthPrimIface
      [authRecvQAtomicTy, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))
    (hcArm : cArm = cpaRecvArmC S (AuthKindFuels.ofBudget S b) opk)
    (xv : authRecvQAtomicTy.denote) (s : cpaFullStTy.denote) (qv : authQueryAtomicTy.denote)
    (hx_lev : ValLev L1 L2 L3 (q_cap / 9) (authNIO n / 9) authRecvQAtomicTy auCpaRecvQShp xv)
    (hx_ln : NatLN (cpaNStep b n k) authRecvQAtomicTy xv)
    (hs_lev : ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s) :
    let A := nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)
    ∀ v ∈ gsupp pqAuthPrimIface A
        (wireEval cArm (.cons xv (.cons s (.cons qv .nil)))),
      ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) authRespAtomicTy auCpaNoYRespShp v.1 ∧
      ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) v.2 := by
  subst hcArm
  intro A v hv
  let F := AuthKindFuels.ofBudget S b
  have hF := cpa_fuels_le_cpaM S b hSide
  have hAvl := cpa_avlHeightCap_le_400 hSide
  have hli := cpaRecv_li S F opk hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.2.1
    hF.2.2.2.2.2.2.2 hAvl
  have hn : noVarAtC 2 (cpaRecvArmC S F opk (Γ := [authQueryAtomicTy])) = true := by
    cases opk <;> kernel_rfl
  have hnat : natLitOkC (cpaRecvArmC S F opk (Γ := [authQueryAtomicTy])) = true := by
    cases opk <;> kernel_rfl
  have hchk : checkPostB 932068 false (cpaArmCtx 932068 auCpaRecvQShp)
      (cpaRecvArmC S F opk (Γ := [authQueryAtomicTy])) (auCpaNoYRespShp, auCpaStShp 932068) = true := by
    cases opk
    · exact check_post_recv_false_noY S F
    · exact check_post_recv_true_noY S F
  change v ∈ gsupp pqAuthPrimIface A
    (wireEval (cpaRecvArmC S F opk (Γ := [authQueryAtomicTy])) (.cons xv (.cons s (.cons qv .nil)))) at hv
  generalize cpaRecvArmC S F opk (Γ := [authQueryAtomicTy]) = c at hli hn hnat hchk hv
  exact cpaArm_post_noY_valLev hSide hqn hk h123 c
    (by kernel_rfl) (by kernel_rfl) hn hchk hnat hli xv s qv hx_lev hx_ln hs_lev hs_ln v hv

section IrredWireEval

attribute [local irreducible] wireEval gsupp

set_option linter.constructorNameAsVariable false in
private theorem cpaKindHandlePostC_valLev_noY {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hs_lev : ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) s)
    (hs_ln : NatLN (cpaNStep b n k) cpaFullStTy s)
    (hlen : ((authGame S).encQ q).length ≤ q_cap) :
    let F := AuthKindFuels.ofBudget S b
    let A := nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)
    ∀ v ∈ gsupp pqAuthPrimIface A
        (wireEval (cpaKindHandlePostC S F) (.cons s (.cons ((authCodec S).qenc q) .nil))),
      ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) authRespAtomicTy auCpaNoYRespShp v.1 ∧
      ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) v.2 := by
  intro F A v hv
  have hF := cpa_fuels_le_cpaM S b hSide
  have hAvl := cpa_avlHeightCap_le_400 hSide
  have h32N : 2 ^ 32 ≤ cpaNStep b n k := by
    change 4294967296 ≤ cpaNBase b n + 25000 * k; unfold cpaNBase; omega
  have h32Nq : 2 ^ 32 ≤ cpaNStep b q_cap k := by
    change 4294967296 ≤ cpaNBase b q_cap + 25000 * k; unfold cpaNBase; omega
  have hlen_n : ((authGame S).encQ q).length ≤ n := le_trans hlen hqn
  have hNIO : authNIO q_cap / 9 ≤ authNIO n / 9 := authNIO_div9_mono hqn
  rw [wireEval_cpaKindHandlePostC s q] at hv
  have hQ := authQuery_arg_lev_ln hSide.2.2.1 h32N q hlen_n
  have hQq := authQuery_arg_lev_ln hSide.2.2.1 h32Nq q hlen
  have hArm : ∀ {a : Ty pqAtomicSig} {sa : TyLev a}
      (c : Comp pqAtomicOps pqAuthPrimIface [a, cpaFullStTy, authQueryAtomicTy]
        (.prod authRespAtomicTy cpaFullStTy)),
      checkPostB 932068 false (cpaArmCtx 932068 sa) c (auCpaNoYRespShp, auCpaStShp 932068) = true →
      tyAllowedB a = true → tyLevOkB a sa = true →
      noVarAtC 2 c = true → natLitOkC c = true →
      (loopsOkC (cpaM b) c ∧ omaxOk 400 (maxIterC c)) →
      ∀ (xv : a.denote),
        ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) a sa xv →
        NatLN (cpaNStep b n k) a xv →
        v ∈ gsupp pqAuthPrimIface A
          (wireEval c (.cons xv (.cons s (.cons ((authCodec S).qenc q) .nil)))) →
        ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) authRespAtomicTy auCpaNoYRespShp v.1 ∧
        ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) v.2 :=
    fun c hchk ha1 ha2 hn hnat hli xv hx1 hx2 hv' =>
      cpaArm_post_noY_valLev (L1 := 0) (L2 := 0) (L3 := 0) hSide hqn hk (Nat.zero_le _)
        c ha1 ha2 hn hchk hnat hli xv s _ hx1 hx2 hs_lev hs_ln v hv'
  cases q with
  | initPrin u =>
      dsimp only at hv
      have hli : loopsOkC (cpaM b) (cpaArmInitPrin S F) ∧ omaxOk 400 (maxIterC (cpaArmInitPrin S F)) :=
        cpaBaseArmC_loops_iter S F (fun fhst u' => initPrin1KeyFixedKB F fhst u')
          (loopsOkLegC_initPrin F _ _ hF.2.1) (by kernel_rfl) hF.2.2.2.2.2.2.2 hAvl
      exact hArm (cpaArmInitPrin S F) (check_post_initPrin_noY S F) (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) hli u.val trivial (hQ.1 u rfl) hv
  | corruptIK u =>
      dsimp only at hv
      have hli : loopsOkC (cpaM b) (cpaArmCorrupt S F) ∧ omaxOk 400 (maxIterC (cpaArmCorrupt S F)) :=
        cpaBaseArmC_loops_iter S F (fun fhst u' => corruptFixedKB F fhst u')
          (loopsOkLegC_corrupt F _ _ hF.2.1) (by kernel_rfl) hF.2.2.2.2.2.2.2 hAvl
      exact hArm (cpaArmCorrupt S F) (check_post_corrupt_noY S F) (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) hli u.val trivial (hQ.2.1 u rfl) hv
  | genSPK u j =>
      dsimp only at hv
      have hli : loopsOkC (cpaM b) (cpaArmGenSpk S F) ∧ omaxOk 400 (maxIterC (cpaArmGenSpk S F)) :=
        cpaBaseArmC_loops_iter S F (fun fhst x' => genSpkFixedKB F fhst x')
          (loopsOkLegC_genSpk F _ _ hF.2.1) (by kernel_rfl) hF.2.2.2.2.2.2.2 hAvl
      exact hArm (cpaArmGenSpk S F) (check_post_genSpk_noY S F) (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) hli (u.val, j.val) ⟨trivial, trivial⟩ (hQ.2.2.1 u j rfl) hv
  | genOPK u j o =>
      dsimp only at hv
      have hli : loopsOkC (cpaM b) (cpaArmGenOpk S F) ∧ omaxOk 400 (maxIterC (cpaArmGenOpk S F)) :=
        cpaBaseArmC_loops_iter S F (fun fhst x' => genOpkFixedKB F fhst x')
          (loopsOkLegC_genOpk F _ _ hF.2.1) (by kernel_rfl) hF.2.2.2.2.2.2.2 hAvl
      exact hArm (cpaArmGenOpk S F) (check_post_genOpk_noY S F) (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) hli (u.val, (j.val, o.val)) ⟨trivial, trivial, trivial⟩ (hQ.2.2.2.1 u j o rfl) hv
  | sendOPK u i bu m0 m1 =>
      dsimp only at hv
      have hsndQ := hQq.2.2.2.2.1 u i bu m0 m1 rfl; have hsndN := hQ.2.2.2.2.1 u i bu m0 m1 rfl
      generalize hArm : cpaArmSendPost S F true = cArm at hv
      exact cpaPost_send_valLev true hSide hqn hk cArm hArm.symm _ s _
        (valLev_mono_45 le_rfl hNIO _ _ _ hsndQ.1) hsndN.2.1 hs_lev hs_ln v hv
  | sendNoOPK u i bu m0 m1 =>
      dsimp only at hv
      have hsndQ := hQq.2.2.2.2.2.1 u i bu m0 m1 rfl; have hsndN := hQ.2.2.2.2.2.1 u i bu m0 m1 rfl
      generalize hArm : cpaArmSendPost S F false = cArm at hv
      exact cpaPost_send_valLev false hSide hqn hk cArm hArm.symm _ s _
        (valLev_mono_45 le_rfl hNIO _ _ _ hsndQ.1) hsndN.2.1 hs_lev hs_ln v hv
  | recvOPK u j o msg =>
      dsimp only at hv
      obtain ⟨h123, hxv_q, _⟩ := hQq.2.2.2.2.2.2.1 u j o msg rfl; obtain ⟨_, _, hxv_ln⟩ := hQ.2.2.2.2.2.2.1 u j o msg rfl
      generalize hArm : cpaRecvArmC S F true = cArm at hv
      exact cpaPost_recv_valLev true hSide hqn hk h123 cArm hArm.symm _ s _
        (valLev_mono_45 le_rfl hNIO _ _ _ hxv_q) hxv_ln hs_lev hs_ln v hv
  | recvNoOPK u j l msg =>
      dsimp only at hv
      obtain ⟨h123, hxv_q, _⟩ := hQq.2.2.2.2.2.2.2.1 u j l msg rfl; obtain ⟨_, _, hxv_ln⟩ := hQ.2.2.2.2.2.2.2.1 u j l msg rfl
      generalize hArm : cpaRecvArmC S F false = cArm at hv
      exact cpaPost_recv_valLev false hSide hqn hk h123 cArm hArm.symm _ s _
        (valLev_mono_45 le_rfl hNIO _ _ _ hxv_q) hxv_ln hs_lev hs_ln v hv
  | roQuery sec =>
      dsimp only at hv
      have hli : loopsOkC (cpaM b) (cpaArmRo S F) ∧ omaxOk 400 (maxIterC (cpaArmRo S F)) := by
        unfold cpaArmRo
        exact shadowArmC_loops_iter (sh := shA)
          ⟨roFixedShadowArmC_loops _ _ (loopsOkE_of_noLoops _ (by kernel_rfl))
             (loopsOkE_of_noLoops _ (by kernel_rfl)) hF.2.2.2.2.2.2.2, loopsOkE_of_noLoops _ (by kernel_rfl)⟩
          (by rw [maxIterC, omaxOk_omax]; exact ⟨roFixedShadowArmC_iter _ _ hAvl, trivial⟩)
      have hsec : ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) (PB 192) gInB sec := by
        dsimp only [ValLev, gInB, BLen.eval]; have := hQq.2.2.2.2.2.2.2.2.1 sec rfl; omega
      exact hArm (cpaArmRo S F) (check_post_ro_noY S F) (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) hli sec hsec trivial hv
  | roRootQuery rk dh =>
      dsimp only at hv
      have hli : loopsOkC (cpaM b) (cpaArmRoRoot S F) ∧ omaxOk 400 (maxIterC (cpaArmRoRoot S F)) := by
        unfold cpaArmRoRoot
        exact shadowArmC_loops_iter (sh := shA)
          ⟨roRootFixedShadowArmC_loops _ _ (loopsOkE_of_noLoops _ (by kernel_rfl))
             (loopsOkE_of_noLoops _ (by kernel_rfl)) hF.2.2.2.2.2.2.2, loopsOkE_of_noLoops _ (by kernel_rfl)⟩
          (by rw [maxIterC, omaxOk_omax]; exact ⟨roRootFixedShadowArmC_iter _ _ hAvl, trivial⟩)
      have hpair : ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) (.prod (PB 32) (PB 32)) (gInB, gInB) (rk, dh) := by
        dsimp only [ValLev, gInB, BLen.eval]; have hp := hQq.2.2.2.2.2.2.2.2.2.1 rk dh rfl; exact ⟨by omega, by omega⟩
      exact hArm (cpaArmRoRoot S F) (check_post_roRoot_noY S F) (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) hli (rk, dh) hpair ⟨trivial, trivial⟩ hv
  | revealDhSecrets =>
      dsimp only at hv
      have hli : loopsOkC (cpaM b) (cpaArmRevealDh S) ∧ omaxOk 400 (maxIterC (cpaArmRevealDh S)) := by
        unfold cpaArmRevealDh
        exact shadowArmC_loops_iter (sh := shA) (loopsOkE_of_noLoops _ (by kernel_rfl)) trivial
      exact hArm (cpaArmRevealDh S) (check_post_revealDh_noY S) (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) hli () trivial trivial hv
  | registerKey sk =>
      dsimp only at hv
      have hli : loopsOkC (cpaM b) (cpaArmRegister S) ∧ omaxOk 400 (maxIterC (cpaArmRegister S)) :=
        cpaBaseArmC_loops_iter S F (fun fhst sk' => registerFixedKB fhst sk')
          (loopsOkLegC_of_noLoops _ (by kernel_rfl)) (by kernel_rfl) hF.2.2.2.2.2.2.2 hAvl
      have hsk : ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) (PB 32) gInB sk := by
        dsimp only [ValLev, gInB, BLen.eval]; have := hQq.2.2.2.2.2.2.2.2.2.2 sk rfl; omega
      exact hArm (cpaArmRegister S) (check_post_register_noY S) (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) hli sk hsk trivial hv

set_option linter.constructorNameAsVariable false in
private theorem cpaKindResumeC_valLev_tight {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes)
    (hp : AuCpaReachP S b n q_cap k pv s) (hy : cpaYOKLen S hSide.1 n y) :
    let A := nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)
    ∀ v ∈ gsupp pqAuthPrimIface A (wireEval (cpaKindResumeC S) (.cons s (.cons pv (.cons y .nil)))),
      ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) authRespAtomicTy auCpaTightRespShp v.1 ∧
      ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) v.2 := by
  intro A v hv
  have hL4 : q_cap / 9 ≤ authNIO n / 9 :=
    Nat.div_le_div_right (le_trans hqn (authNIO_ge_n n))
  have hNIO : authNIO q_cap / 9 ≤ authNIO n / 9 := authNIO_div9_mono hqn
  have hy_lev : ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) (.opt (PB authMaxWireLen)) gYB y := by
    rcases y with _ | bs
    · trivial
    · have hy' : ((cpaWire (authGame S)).cIn₂.encode (some bs)).length ≤ authNIO n := hy
      change (true :: BitCodec.encode bs).length ≤ authNIO n at hy'
      simp only [List.length_cons, bytes_encode_length] at hy'
      dsimp only [ValLev, gYB, BLen.eval]; omega
  have hl : loopsOkC (cpaM b) (cpaKindResumeC S) := by
    unfold cpaKindResumeC
    exact ⟨⟨loopsOkE_of_noLoops _ (by kernel_rfl),
      loopsOkC_rename _ _ (loopsOkC_mapComp _ (loopsOkLegC_of_noLoops _ (by kernel_rfl)))⟩,
      loopsOkE_of_noLoops _ (by kernel_rfl)⟩
  have hi : omaxOk 400 (maxIterC (cpaKindResumeC S)) := by
    have : maxIterC (cpaKindResumeC S) = none := by kernel_rfl
    rw [this]; trivial
  have hy_ok : tyAllowedB (.opt (PB authMaxWireLen) : Ty pqAtomicSig) = true ∧
      tyLevOkB (.opt (PB authMaxWireLen) : Ty pqAtomicSig) gYB = true :=
    ⟨by kernel_rfl, by kernel_rfl⟩
  have hchk := check_resume_tightResp S
  have hnat : natLitOkC (cpaKindResumeC S) = true := by kernel_rfl
  generalize cpaKindResumeC S = c at hl hi hchk hnat hv
  have hr := runCheckPost hSide hk (Nat.zero_le _) hL4 (Or.inl ⟨rfl, rfl⟩)
    (CtxLev.cons (t := cpaFullStTy) (auCpaStShp 932068)
      (CtxLev.cons (t := embedTy cpaPayloadTy) (auCpaPayShp 932068)
        (CtxLev.cons (t := .opt (PB authMaxWireLen)) gYB .nil)))
    c (auCpaTightRespShp, auCpaStShp 932068)
    (.cons s (.cons pv (.cons y .nil)))
    (by
      show (tyAllowedB cpaFullStTy && tyLevOkB cpaFullStTy (auCpaStShp 932068) &&
        (tyAllowedB (embedTy cpaPayloadTy) && tyLevOkB (embedTy cpaPayloadTy) (auCpaPayShp 932068) &&
          (tyAllowedB (.opt (PB authMaxWireLen) : Ty pqAtomicSig) &&
            tyLevOkB (.opt (PB authMaxWireLen) : Ty pqAtomicSig) gYB && true))) = true
      rw [auCpaStShp_932068_ok.1, auCpaStShp_932068_ok.2,
        auCpaPayShp_932068_ok.1, auCpaPayShp_932068_ok.2, hy_ok.1, hy_ok.2]; rfl)
    hchk hnat hl hi
    ⟨valLev_mono_45 le_rfl hNIO _ _ s hp.2.st.lev,
     valLev_mono_45 le_rfl hNIO _ _ pv hp.2.pv_lev, hy_lev, trivial⟩
    ⟨hp.1.st.ln, hp.1.pv_ln, (by cases y <;> trivial), trivial⟩
  exact (hr.2.2.2 v hv).1

set_option linter.constructorNameAsVariable false in
private theorem cpaPre_send_valLev {S : Setup} {b : QueryBudget} {w q_cap k : ℕ}
    (opk : Bool) (hSideQ : AuCpaSide S b w q_cap) (hk : k ≤ 2 * b.q_total + 4)
    (cArm : Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.sum (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
        (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
          (.prod (embedTy cpaPayloadTy) (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))))
    (hcArm : cArm = cpaArmSendPre S (AuthKindFuels.ofBudget S b) opk)
    (xv : authSendQAtomicTy.denote) (s : cpaFullStTy.denote) (qv : authQueryAtomicTy.denote)
    (hx_lev : ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) authSendQAtomicTy
      (tyLevConst gInB authSendQAtomicTy) xv)
    (hx_ln : NatLN (cpaNStep b q_cap k) authSendQAtomicTy xv)
    (hs_lev : ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) cpaFullStTy (auCpaStShp 932068) s)
    (hs_ln : NatLN (cpaNStep b q_cap k) cpaFullStTy s) :
    let A := nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)
    ∀ v ∈ gsupp pqAuthPrimIface A (wireEval cArm (.cons xv (.cons s (.cons qv .nil)))),
      ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) _ (auCpaPreOutShp 932068) v := by
  subst hcArm
  intro A v hv
  let F := AuthKindFuels.ofBudget S b
  have hF := cpa_fuels_le_cpaM S b hSideQ
  have hAvl := cpa_avlHeightCap_le_400 hSideQ
  have hL4 : q_cap / 9 ≤ authNIO q_cap / 9 :=
    Nat.div_le_div_right (authNIO_ge_n q_cap)
  have hZ := zeroAuthQV_lev_ln b q_cap k
  have hli := cpaSendPre_li S F opk hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.2.2.2 hAvl
  have hn : noVarAtC 2 (cpaArmSendPre S F opk) = true := by cases opk <;> kernel_rfl
  have hnat : natLitOkC (cpaArmSendPre S F opk) = true := by cases opk <;> kernel_rfl
  have hchk : checkPostB 932068 false (cpaArmCtx 932068 (tyLevConst gInB authSendQAtomicTy))
      (cpaArmSendPre S F opk) (auCpaPreOutShp 932068) = true := by
    cases opk
    · exact check_armSendPre_false_932068 S F
    · exact check_armSendPre_true_932068 S F
  generalize cpaArmSendPre S F opk = c at hli hn hnat hchk hv
  have hEq := noVarAt2_wireEval_eq (w := w) A
    (AuthPTagArgLen (2000000 + 2 * (q_cap / 9))) c hn xv s qv zeroAuthQV
  have hr := runCheckPost hSideQ hk (Nat.zero_le _) hL4 (Or.inl ⟨rfl, rfl⟩)
    (cpaArmCtx 932068 (tyLevConst gInB authSendQAtomicTy)) c
    (auCpaPreOutShp 932068)
    (.cons xv (.cons s (.cons zeroAuthQV .nil)))
    (arm_ctx_okB_932068 (by kernel_rfl) (by kernel_rfl))
    hchk hnat hli.1 hli.2
    ⟨hx_lev, hs_lev, valLev_mono_45 (Nat.zero_le _) le_rfl _ _ _ hZ.1, trivial⟩
    ⟨hx_ln, hs_ln, hZ.2, trivial⟩
  exact (hr.2.2.2 v (hEq ▸ hv)).1

private theorem cpaPre_wrapInl_valLev {q_cap : ℕ} {Γ : List (Ty pqAtomicSig)}
    (cArm : Comp pqAtomicOps pqAuthPrimIface Γ (.prod authRespAtomicTy cpaFullStTy))
    (ρ : Env Γ) {v}
    (hNoYLe : tyLevLeNormB authRespAtomicTy auCpaNoYRespShp auCpaRespShp = true)
    (hv : v ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (wireEval (Comp.bind cArm (.ret (.inl .v0))) ρ))
    (hPost : ∀ p ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (wireEval cArm ρ), ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) authRespAtomicTy auCpaNoYRespShp p.1 ∧
        ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) cpaFullStTy (auCpaStShp 932068) p.2) :
    ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) _ (auCpaPreOutShp 932068) v := by
  obtain ⟨p, hp, hret⟩ := mem_gsupp_wireBind hv
  rcases mem_gsupp_wireRet hret with rfl
  exact ⟨valLev_leNorm (Nat.zero_le _) authRespAtomicTy auCpaNoYRespShp auCpaRespShp p.1 hNoYLe (hPost p hp).1, (hPost p hp).2⟩

set_option linter.constructorNameAsVariable false in
private theorem cpaKindHandlePreC_valLev_qcap {S : Setup} {b : QueryBudget} {w q_cap k : ℕ}
    (hSideQ : AuCpaSide S b w q_cap) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hs : CpaStInv S b q_cap k s) (hlen : ((authGame S).encQ q).length ≤ q_cap) :
    let F := AuthKindFuels.ofBudget S b
    let A := nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)
    ∀ v ∈ gsupp pqAuthPrimIface A
        (wireEval (cpaKindHandlePreC S F) (.cons s (.cons ((authCodec S).qenc q) .nil))),
      ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) _ (auCpaPreOutShp 932068) v := by
  intro F A v hv
  have h32N : 2 ^ 32 ≤ cpaNStep b q_cap k := by
    change 4294967296 ≤ cpaNBase b q_cap + 25000 * k; unfold cpaNBase; omega
  have hNoYLe : tyLevLeNormB authRespAtomicTy auCpaNoYRespShp auCpaRespShp = true := by kernel_rfl
  have hPost : ∀ p ∈ gsupp pqAuthPrimIface A
      (wireEval (cpaKindHandlePostC S F) (.cons s (.cons ((authCodec S).qenc q) .nil))),
      ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) authRespAtomicTy auCpaNoYRespShp p.1 ∧
      ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) cpaFullStTy (auCpaStShp 932068) p.2 :=
    cpaKindHandlePostC_valLev_noY hSideQ le_rfl hk s q hs.lev hs.ln hlen
  rw [wireEval_cpaKindHandlePostC s q] at hPost
  rw [wireEval_cpaKindHandlePreC s q] at hv
  cases q with
  | sendOPK u i bu m0 m1 =>
      dsimp only at hv
      have hsnd := (authQuery_arg_lev_ln hSideQ.2.2.1 h32N (.sendOPK u i bu m0 m1) hlen).2.2.2.2.1
        u i bu m0 m1 rfl
      generalize hArm : cpaArmSendPre S F true = cArm at hv
      exact cpaPre_send_valLev true hSideQ hk cArm hArm.symm _ s _
        hsnd.1 hsnd.2.1 hs.lev hs.ln v hv
  | sendNoOPK u i bu m0 m1 =>
      dsimp only at hv
      have hsnd := (authQuery_arg_lev_ln hSideQ.2.2.1 h32N (.sendNoOPK u i bu m0 m1) hlen).2.2.2.2.2.1
        u i bu m0 m1 rfl
      generalize hArm : cpaArmSendPre S F false = cArm at hv
      exact cpaPre_send_valLev false hSideQ hk cArm hArm.symm _ s _
        hsnd.1 hsnd.2.1 hs.lev hs.ln v hv
  | _ =>
      dsimp only at hv hPost
      exact cpaPre_wrapInl_valLev _ _ hNoYLe hv hPost

end IrredWireEval

/-! ### Exported 6-Phase Reachability & Output-Length Closers on `canonAuCpaR2` -/

private theorem pqBaseSampFn_sub (w : ℕ) (hw0 : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw0 s x) ⊆ support (pqAuthPrimIface.smp.samp s x) :=
  fun s x => le_of_eq (pqBaseSampFn_support_eq w hw0 s x)

open Lean Elab Tactic Meta in
local elab "dyn_kernel_exact " t:term : tactic => do
  let g ← getMainGoal
  let e ← Lean.Elab.Tactic.elabTerm t none
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "dyn_kernel_exact: term has unassigned metavariables"
  g.assign e
  replaceMainGoal []

set_option linter.constructorNameAsVariable false in
private theorem init_reach_gen (S : Setup) (b : QueryBudget) (w n q_cap : ℕ)
    (hw1 hw2 : 0 < w)
    (cRaw : Comp pqAtomicOps pqAuthPrimIface [.unit] (.prod .unit cpaFullStTy))
    (h1 : compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw1)) w sEnc
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw1))
          (auAuthPrimCapG authAnsCap))
        (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw)) (.cons () .nil) ∧
      ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw1))
          (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw1))
            (auAuthPrimCapG authAnsCap))
          (wireEval (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw)) (.cons () .nil)),
        CpaStInv S b n 1 v.2)
    (h2 : compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw2)) w sEnc
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw2))
          (auAuthPrimCapG authAnsCap))
        (reSampC (pqBaseSampFn w hw2) (canonAuthPrimC tightWidths cRaw)) (.cons () .nil) ∧
      ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw2))
          (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw2))
            (auAuthPrimCapG authAnsCap))
          (wireEval (reSampC (pqBaseSampFn w hw2) (canonAuthPrimC tightWidths cRaw)) (.cons () .nil)),
        CpaStInv S b q_cap 1 v.2) :
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw1)) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw1))
        (auAuthPrimCapG authAnsCap))
      (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw)) (.cons () .nil) ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw1))
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw1))
          (auAuthPrimCapG authAnsCap))
        (wireEval (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw)) (.cons () .nil)),
      AuCpaReach1 S b n q_cap 1 v.2 := by
  cases Subsingleton.elim hw1 hw2
  exact ⟨h1.1, fun v hv => ⟨h1.2 v hv, h2.2 v hv⟩⟩

set_option linter.constructorNameAsVariable false in
/-- **1/6 (`init`)**: `compFitsW` + `AuCpaReach1 S b n q_cap 1` (`q_cap ≤ n`). -/
theorem canonAuCpa_init_reach {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).init (.cons () .nil) ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).init (.cons () .nil)),
      AuCpaReach1 S b n q_cap 1 v.2 := by
  dyn_kernel_exact
    (init_reach_gen S b w n q_cap (cpa_hw0 hSide.1) (cpa_hw0 (auCpaSide_mono_n hSide hqn).1)
      (aeadCpa1KeyKindProgH S b).init
      (canonAuCpa_fitsInit hSide)
      (canonAuCpa_fitsInit (auCpaSide_mono_n hSide hqn)))

set_option linter.constructorNameAsVariable false in
private theorem pre_reach_gen (S : Setup) (b : QueryBudget) (w n q_cap k : ℕ)
    (_hSide : AuCpaSide S b w n) (_hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (_hk : k ≤ 2 * b.q_total + 4) (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hw1 hw2 : 0 < w)
    (cRaw : Comp pqAtomicOps pqAuthPrimIface [cpaFullStTy, (authCodec S).Q]
      (.sum (.prod (authCodec S).R cpaFullStTy)
        (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
          (.prod (embedTy cpaPayloadTy) cpaFullStTy))))
    (hR : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.AuthPTagInRange tightWidths) cRaw)
    (h1 : compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw1)) w sEnc
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw1))
          (auAuthPrimCapG authAnsCap))
        (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw))
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ∧
      ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw1))
          (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw1))
            (auAuthPrimCapG authAnsCap))
          (wireEval (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw))
            (.cons s (.cons ((authCodec S).qenc q) .nil))),
        Sum.elim (fun u => CpaStInv S b n (k + 1) u.2)
          (fun p => CpaPauseInv S b n (k + 1) p.2.1 p.2.2) v)
    (h2 : compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw2)) w sEnc
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw2))
          (auAuthPrimCapG authAnsCap))
        (reSampC (pqBaseSampFn w hw2) (canonAuthPrimC tightWidths cRaw))
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ∧
      ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw2))
          (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw2))
            (auAuthPrimCapG authAnsCap))
          (wireEval (reSampC (pqBaseSampFn w hw2) (canonAuthPrimC tightWidths cRaw))
            (.cons s (.cons ((authCodec S).qenc q) .nil))),
        Sum.elim (fun u => CpaStInv S b q_cap (k + 1) u.2)
          (fun p => CpaPauseInv S b q_cap (k + 1) p.2.1 p.2.2) v)
    (hNoDh : ∀ r s',
      Sum.inl (r, s') ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw1))
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw1))
          (auAuthPrimCapG authAnsCap))
        (wireEval (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw))
          (.cons s (.cons ((authCodec S).qenc q) .nil))) →
      NoDhSecretsAuth r)
    (hCh : ∀ c pv s',
      Sum.inr (c, pv, s') ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw1))
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw1))
          (auAuthPrimCapG authAnsCap))
        (wireEval (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw))
          (.cons s (.cons ((authCodec S).qenc q) .nil))) →
      cpaChOK n c)
    (hVal : ∀ v ∈ gsupp pqAuthPrimIface
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (wireEval cRaw (.cons s (.cons ((authCodec S).qenc q) .nil))),
      ValLev 0 0 0 (q_cap / 9) (authNIO q_cap / 9) _ (auCpaPreOutShp 932068) v) :
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw1))
      (auAuthPrimCapG authAnsCap)
    let ρ := Env.cons s (.cons ((authCodec S).qenc q) .nil)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw1)) w sEnc A
      (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw)) ρ ∧
    (∀ r s', Sum.inl (r, s') ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw1)) A
        (wireEval (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw)) ρ) →
      NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 137000000 ∧
        AuCpaReach1 S b n q_cap (k + 1) s') ∧
    (∀ c pv s', Sum.inr (c, pv, s') ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw1)) A
        (wireEval (reSampC (pqBaseSampFn w hw1) (canonAuthPrimC tightWidths cRaw)) ρ) →
      (BitCodec.encode c).length ≤ 12000000 ∧
        cpaChOK n c ∧
        AuCpaReachP S b n q_cap (k + 1) pv s') := by
  cases Subsingleton.elim hw1 hw2
  intro A ρ
  refine ⟨h1.1, fun r s' hv => ?_, fun c pv s' hv => ?_⟩
  · have hno := hNoDh r s' hv
    have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw1)
      (pqBaseSampFn_sub w hw1) tightWidths (auAuthPrimCapG authAnsCap)
      (auAuthPrimCapG_canon_le authAnsCap) cRaw hR ρ hv
    have hvl := hVal (.inl (r, s')) hv_raw
    exact ⟨hno, rdec_encode_len_of_respShp_cap20 q hq20 hno hvl.1,
      h1.2 (.inl (r, s')) hv, h2.2 (.inl (r, s')) hv⟩
  · have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw1)
      (pqBaseSampFn_sub w hw1) tightWidths (auAuthPrimCapG authAnsCap)
      (auAuthPrimCapG_canon_le authAnsCap) cRaw hR ρ hv
    have hvl := hVal (.inr (c, pv, s')) hv_raw
    exact ⟨ch_encode_len_of_chOutShp hq20 hvl.1, hCh c pv s' hv,
      h1.2 (.inr (c, pv, s')) hv, h2.2 (.inr (c, pv, s')) hv⟩

set_option linter.constructorNameAsVariable false in
/-- **2/6 (`handlePre`)**: `compFitsW` + `.inl` response bound (`≤ 137M` bits) + `.inr` challenge
bound (`≤ 12M` bits & `cpaChOK n`) + `AuCpaReach1` / `AuCpaReachP` (`q_cap ≤ n ∧ q_cap ≤ 2 ^ 20`). -/
theorem canonAuCpa_pre_reach {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (hk : k ≤ 2 * b.q_total + 4) (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hs : AuCpaReach1 S b n q_cap k s) (hlen : ((authGame S).encQ q).length ≤ q_cap) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let ρ := Env.cons s (.cons ((authCodec S).qenc q) .nil)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).handlePre ρ ∧
    (∀ r s', Sum.inl (r, s') ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (canonAuCpaR2 S b w hw0).handlePre ρ) →
      NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 137000000 ∧
        AuCpaReach1 S b n q_cap (k + 1) s') ∧
    (∀ c pv s', Sum.inr (c, pv, s') ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (canonAuCpaR2 S b w hw0).handlePre ρ) →
      (BitCodec.encode c).length ≤ 12000000 ∧
        cpaChOK n c ∧
        AuCpaReachP S b n q_cap (k + 1) pv s') := by
  dyn_kernel_exact
    (pre_reach_gen S b w n q_cap k hSide hqn hq20 hk s q
      (cpa_hw0 hSide.1) (cpa_hw0 (auCpaSide_mono_n hSide hqn).1)
      (aeadCpa1KeyKindProgH S b).handlePre
      (cpaH_inRange S b).handlePre
      (canonAuCpa_fitsPre hSide hk s q hs.1 (le_trans hlen hqn))
      (canonAuCpa_fitsPre (auCpaSide_mono_n hSide hqn) hk s q hs.2 hlen)
      (canonAuCpa_pre_noDhSecrets S b w (cpa_hw0 hSide.1)
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (cpa_hw0 hSide.1)))
          (auAuthPrimCapG authAnsCap))
        s ((authCodec S).qenc q))
      (fun c pv s' hv => cpa_chPre_inr S b (cpa_hw0 hSide.1)
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (cpa_hw0 hSide.1)))
          (auAuthPrimCapG authAnsCap))
        s q (le_trans hlen hqn) hv)
      (cpaKindHandlePreC_valLev_qcap (auCpaSide_mono_n hSide hqn) hk s q hs.2 hlen))

set_option linter.constructorNameAsVariable false in
/-- **3/6 (`chDone`)**: `compFitsW` + constant challenge bit-length `≤ 200`. -/
theorem canonAuCpa_cd_reach {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (bb : Bool) (hs : CpaStInv S b n k s) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).chDone (.cons s (.cons bb .nil)) ∧
    ∀ c ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (canonAuCpaR2 S b w hw0).chDone (.cons s (.cons bb .nil))),
      (BitCodec.encode c).length ≤ 200 := by
  have hfits := canonAuCpa_fitsCD hSide hk s bb hs
  refine ⟨hfits, fun c hc => ?_⟩
  have hc_raw : c ∈ gsupp pqAuthPrimIface
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (wireEval (shadowFstC (sh := shA) cpaKindChDoneC) (.cons s (.cons bb .nil))) :=
    gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w (cpa_hw0 hSide.1))
      (pqBaseSampFn_sub w (cpa_hw0 hSide.1)) tightWidths (auAuthPrimCapG authAnsCap)
      (auAuthPrimCapG_canon_le authAnsCap) _
      (cpaH_inRange S b).chDone (.cons s (.cons bb .nil)) hc
  dsimp only [shadowFstC, cpaKindChDoneC, cpaDefaultChC, mapComp, compRename] at hc_raw
  obtain ⟨s1, _, hc0⟩ := mem_gsupp_bind hc_raw
  obtain ⟨st0, _, hc1⟩ := mem_gsupp_bind hc0
  have hc_eq : c = ([], ([0], [0])) := mem_gsupp_pure hc1
  rw [hc_eq]
  decide

set_option linter.constructorNameAsVariable false in
private theorem res_reach_gen (S : Setup) (b : QueryBudget) (w n q_cap k : ℕ)
    (hSide : AuCpaSide S b w n) (_hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (_hk : k ≤ 2 * b.q_total + 4) (q : AuthQuery S)
    (cRaw : Comp pqAtomicOps pqAuthPrimIface
      [.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, embedTy cpaPayloadTy,
        .opt (PB authMaxWireLen)]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))
    (hR : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.AuthPTagInRange tightWidths) cRaw)
    (hFits : ∀ (s : cpaFullStTy.denote) (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes),
      CpaPauseInv S b n k pv s → cpaYOKLen S hSide.1 n y →
      let hw0 := cpa_hw0 hSide.1
      let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
        (auAuthPrimCapG authAnsCap)
      let ρ := Env.cons s (.cons pv (.cons y .nil))
      compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC tightWidths cRaw)) ρ ∧
      ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC tightWidths cRaw)) ρ),
        CpaStInv S b n (k + 1) v.2)
    (hNoDh : ∀ (hw0 : 0 < w)
      (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
      (s : cpaFullStTy.denote) (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes),
      ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC tightWidths cRaw))
          (.cons s (.cons pv (.cons y .nil)))),
        NoDhSecretsAuth v.1)
    (hVal : ∀ (s : cpaFullStTy.denote) (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes),
      AuCpaReachP S b n q_cap k pv s → cpaYOKLen S hSide.1 n y →
      ∀ v ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (wireEval cRaw (.cons s (.cons pv (.cons y .nil)))),
        ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) authRespAtomicTy auCpaTightRespShp v.1 ∧
        ValLev 0 0 0 (q_cap / 9) (authNIO n / 9) cpaFullStTy (auCpaStShp 932068) v.2)
    (hOk : ∀ (s : ((embedTy cpaStTy).denote × roBothAvlTy.denote) × shA.denote)
      (pl : (embedTy cpaPayloadTy).denote) (y : (Ty.opt (PB authMaxWireLen)).denote),
      CpaRoBothInv (cpaLKey q_cap) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) s →
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaDomShort.CpaPayloadRoOk
        (cpaLKey q_cap) pl →
      Computational.Proofs.WordRAM.Compile.CompileSim.compQFit
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (Computational.Proofs.WordRAM.Form1.PqAuthAnsBg.AuthDomShort
          (q_cap / 9) (q_cap / 9) (q_cap / 9))
        cRaw (.cons s (.cons pl (.cons y .nil))) ∧
      ∀ out ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
          (wireEval cRaw (.cons s (.cons pl (.cons y .nil)))),
        CpaRoBothInv (cpaLKey q_cap) k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) out.2)
    (s : cpaFullStTy.denote) (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes)
    (hp : AuCpaReachP S b n q_cap k pv s) (hy : cpaYOKLen S hSide.1 n y) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let ρ := Env.cons s (.cons pv (.cons y .nil))
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
        (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC tightWidths cRaw)) ρ ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC tightWidths cRaw)) ρ),
      NoDhSecretsAuth v.1 ∧
      (BitCodec.encode ((authCodec S).rdec q v.1)).length ≤ authNIO n + 137000000 ∧
      AuCpaReach2 S b n q_cap (k + 1) v.2 := by
  intro hw0 A ρ
  have h1 := hFits s pv y hp.1 hy
  refine ⟨h1.1, fun v hv => ?_⟩
  have hno := hNoDh hw0 A s pv y v hv
  have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0)
    (pqBaseSampFn_sub w hw0) tightWidths (auAuthPrimCapG authAnsCap)
    (auAuthPrimCapG_canon_le authAnsCap) cRaw hR ρ hv
  have hvl := hVal s pv y hp hy v hv_raw
  have hq4 : q_cap / 9 ≤ 116508 := by omega
  have hlenR := rdec_encode_len_of_tight q (hq4.trans (by decide)) hno hvl.1
  have h9 : 9 * (authNIO n / 9) ≤ authNIO n := Nat.mul_div_le (authNIO n) 9
  have hLK : cpaLKey q_cap ≤ 116508 := by unfold cpaLKey; omega
  have hro_q := (hOk s pv y hp.2.st.ro hp.2.pv_ro).2 v hv_raw
  exact ⟨hno, by omega, h1.2 v hv, hvl.2,
    hro_q.mono hLK (Nat.le_succ k) (cpaAvlHStep_mono _ (Nat.le_succ k))⟩

set_option linter.constructorNameAsVariable false in
/-- **4/6 (`resume`)**: `compFitsW` + response bit-length `≤ authNIO n + 137000000` +
`AuCpaReach2 S b n q_cap (k + 1)` (`q_cap ≤ n ∧ q_cap ≤ 2 ^ 20`). -/
theorem canonAuCpa_res_reach {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (hk : k ≤ 2 * b.q_total + 4) (q : AuthQuery S)
    (s : cpaFullStTy.denote) (pv : (embedTy cpaPayloadTy).denote) (y : Option Bytes)
    (hp : AuCpaReachP S b n q_cap k pv s) (hy : cpaYOKLen S hSide.1 n y) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let ρ := Env.cons s (.cons pv (.cons y .nil))
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).resume ρ ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (canonAuCpaR2 S b w hw0).resume ρ),
      NoDhSecretsAuth v.1 ∧
      (BitCodec.encode ((authCodec S).rdec q v.1)).length ≤ authNIO n + 137000000 ∧
      AuCpaReach2 S b n q_cap (k + 1) v.2 := by
  revert s pv y hp hy
  dyn_kernel_exact
    (res_reach_gen S b w n q_cap k hSide hqn hq20 hk q (cpaKindResumeC S)
      (cpaH_inRange S b).resume
      (canonAuCpa_fitsRes hSide hk)
      (canonAuCpa_res_noDhSecrets S b w)
      (cpaKindResumeC_valLev_tight hSide hqn hk)
      (cpaKindResumeC_ok (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (q_cap / 9) (q_cap / 9) (q_cap / 9) (cpaLKey q_cap) k
        (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) S))

private theorem cpaQueryShort_mono_local {B1 B2 : ℕ} (h1 : B1 ≤ B2)
    {S : Setup} {q : AuthQuery S} (hq : CpaQueryShort B1 B1 B1 B1 q) :
    CpaQueryShort B2 B2 B2 B2 q := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _
  | roRootQuery _ _ =>
      dsimp only [CpaQueryShort] at hq ⊢
      exact ⟨le_trans hq.1 h1, le_trans hq.2 h1⟩
  | roQuery _ =>
      dsimp only [CpaQueryShort] at hq ⊢
      exact le_trans hq h1
  | _ => trivial

set_option linter.constructorNameAsVariable false in
/-- **5/6 (`handlePost`)**: `compFitsW` + response bit-length `≤ 137000000` +
`AuCpaReach2 S b n q_cap (k + 1)` (`q_cap ≤ n ∧ q_cap ≤ 2 ^ 20`). -/
theorem canonAuCpa_post_reach {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n) (hq20 : q_cap ≤ 2 ^ 20)
    (hk : k ≤ 2 * b.q_total + 4) (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hs : AuCpaReach2 S b n q_cap k s) (hlen : ((authGame S).encQ q).length ≤ q_cap) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let ρ := Env.cons s (.cons ((authCodec S).qenc q) .nil)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).handlePost ρ ∧
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (canonAuCpaR2 S b w hw0).handlePost ρ),
      NoDhSecretsAuth v.1 ∧
      (BitCodec.encode ((authCodec S).rdec q v.1)).length ≤ 137000000 ∧
      AuCpaReach2 S b n q_cap (k + 1) v.2 := by
  intro hw0 A ρ
  have hlen_n : ((authGame S).encQ q).length ≤ n := le_trans hlen hqn
  have h1 := canonAuCpa_fitsPost hSide hk s q hs.1 hlen_n
  refine ⟨h1.1, fun v hv => ?_⟩
  have hno := canonAuCpa_post_noDhSecrets S b w hw0 A s ((authCodec S).qenc q) v hv
  have hv_raw := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0)
    (pqBaseSampFn_sub w hw0) tightWidths (auAuthPrimCapG authAnsCap)
    (auAuthPrimCapG_canon_le authAnsCap) _
    (cpaH_inRange S b).handlePost ρ hv
  have hvl := cpaKindHandlePostC_valLev_noY hSide hqn hk s q hs.2.1 hs.1.ln hlen v hv_raw
  have hq4 : q_cap / 9 ≤ 116508 := by omega
  have hqS := cpaQueryShort_mono_local hq4 (cpaQueryShort_of_encQ q hlen)
  have hro := (cpaKindHandlePostC_ok (auAuthPrimCapG authAnsCap) 116508 116508 116508
    116508 k (cpaAvlHStep (AuthKindFuels.ofBudget S b).K_cap k) S
    (AuthKindFuels.ofBudget S b) (by unfold auAuthPrimCapG auPTagCapG authAnsCap; decide)
    (by unfold auAuthPrimCapG auPTagCapG authAnsCap; decide)
    (by unfold auAuthPrimCapG auPTagCapG; decide) s q hs.2.2 hqS).2 v hv_raw
  exact ⟨hno, rdec_encode_len_of_noY q hq4 hno hvl.1, h1.2 v hv, hvl.2, hro⟩

set_option linter.constructorNameAsVariable false in
/-- **6/6 (`finish`)**: `compFitsW` under `CpaStInv S b n k s`. -/
theorem canonAuCpa_fin_reach {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hSide : AuCpaSide S b w n) (hk : k ≤ 2 * b.q_total + 4)
    (s : cpaFullStTy.denote) (bb : Bool) (y : Option Bytes)
    (hs : CpaStInv S b n k s) (hy : cpaYOKLen S hSide.1 n y) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) w sEnc A
      (canonAuCpaR2 S b w hw0).finish (.cons s (.cons bb (.cons y .nil))) :=
  canonAuCpa_fitsFin hSide hk s bb y hs hy

/-! ## §3. Offline RO (`authQueryKind t = 1`) Tight Response Bit-Length (`≤ 3000`) & Non-Pause -/

private def IsRoAuthResp32 : authRT.denote → Prop
  | .inl _ => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk))))))))) =>
      dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))))) =>
      p.1.length ≤ 32 ∧ p.2.length ≤ 32
  | _ => False

private theorem rdec_encode_len_of_roResp32 {S : Setup} (q : AuthQuery S)
    {r : authRT.denote} (hro : IsRoAuthResp32 r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 3000 := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨d1, d2, d3⟩ | ⟨a, b⟩ | _
  · have ht := tagLen_le_12 0 (by decide)
    change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
  · exact hro.elim
  · exact hro.elim
  · exact hro.elim
  · exact hro.elim
  · exact hro.elim
  · exact hro.elim
  · exact hro.elim
  · exact hro.elim
  · dsimp only [IsRoAuthResp32] at hro
    have ht := tagLen_le_12 9 (by decide)
    have := bytes_encode_length d1; have := bytes_encode_length d2; have := bytes_encode_length d3
    change (BitCodec.encode (9 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3)).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [IsRoAuthResp32] at hro
    have ht := tagLen_le_12 10 (by decide)
    have := bytes_encode_length a; have := bytes_encode_length b
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append]; omega
  · exact hro.elim

private theorem mem_gsupp_aiBind {ι : Type} {T : _root_.OracleSpec ι}
    {Ai : AtomicIface T} {A : AnsPred Ai.toIface}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps Ai.toIface Γ a}
    {k : Comp pqAtomicOps Ai.toIface (a :: Γ) b}
    {ρ : Env Γ} {y : b.denote}
    (hy : y ∈ gsupp Ai.toIface A (wireEval (.bind c k) ρ)) :
    ∃ x ∈ gsupp Ai.toIface A (wireEval c ρ),
      y ∈ gsupp Ai.toIface A (wireEval k (.cons x ρ)) :=
  mem_gsupp_bind hy

private theorem mem_gsupp_aiRet {ι : Type} {T : _root_.OracleSpec ι}
    {Ai : AtomicIface T} {A : AnsPred Ai.toIface}
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (hy : y ∈ gsupp Ai.toIface A (wireEval (.ret e) ρ)) :
    y = e.eval ρ :=
  mem_gsupp_pure hy

private theorem mem_gsupp_aiIte {ι : Type} {T : _root_.OracleSpec ι}
    {Ai : AtomicIface T} {A : AnsPred Ai.toIface}
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ .bool}
    {t f : Comp pqAtomicOps Ai.toIface Γ out}
    {ρ : Env Γ} {y : out.denote}
    (hy : y ∈ gsupp Ai.toIface A (wireEval (.ite e t f) ρ)) :
    (e.eval ρ = true ∧ y ∈ gsupp Ai.toIface A (wireEval t ρ)) ∨
    (e.eval ρ = false ∧ y ∈ gsupp Ai.toIface A (wireEval f ρ)) := by
  dsimp only [wireEval] at hy
  cases hb : e.eval ρ
  · rw [hb] at hy; exact Or.inr ⟨rfl, hy⟩
  · rw [hb] at hy; exact Or.inl ⟨rfl, hy⟩

set_option linter.constructorNameAsVariable false in
private theorem roShadowStepC_drKey32 {ι : Type} {T : _root_.OracleSpec ι}
    (Ai : AtomicIface T) (A : AnsPred Ai.toIface) (cap : ℕ)
    {Δ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    (roListE : Expr pqAtomicOps Δ roListAtomicTy)
    (tblE : Expr pqAtomicOps Δ roAvlTy)
    (secE : Expr pqAtomicOps Δ (PB 192))
    (cStep : Comp pqAtomicOps Ai.toIface Δ
      (.prod (.prod (PB 32) (.prod (PB 32) (PB 32))) (.prod roListAtomicTy roAvlTy)))
    (hcStep : cStep = roShadowStepC Ai cap roListE tblE secE)
    (ρ : Env Δ)
    (ht : RoAvlInv L_key m hBnd (tblE.eval ρ))
    (hsec : (secE.eval ρ).length ≤ L_key)
    (step : (Ty.prod (.prod (PB 32) (.prod (PB 32) (PB 32))) (.prod roListAtomicTy roAvlTy)).denote)
    (hstep : step ∈ gsupp Ai.toIface A (wireEval cStep ρ)) :
    DrKeyBytes32 step.1 := by
  subst hcStep
  exact (roShadowStepC_preserves Ai A cap roListE tblE secE ρ rfl ht hsec hstep).1

set_option linter.constructorNameAsVariable false in
private theorem roRootShadowStepC_pair32 {ι : Type} {T : _root_.OracleSpec ι}
    (Ai : AtomicIface T) (A : AnsPred Ai.toIface) (cap : ℕ)
    {Δ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    (rootListE : Expr pqAtomicOps Δ roRootListAtomicTy)
    (tblE : Expr pqAtomicOps Δ roRootAvlTy)
    (inpE : Expr pqAtomicOps Δ (.prod (PB 32) (PB 32)))
    (cStep : Comp pqAtomicOps Ai.toIface Δ
      (.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy)))
    (hcStep : cStep = roRootShadowStepC Ai cap rootListE tblE inpE)
    (ρ : Env Δ)
    (ht : RoRootAvlInv L_key m hBnd (tblE.eval ρ))
    (hinp : (inpE.eval ρ).1.length ≤ L_key ∧ (inpE.eval ρ).2.length ≤ L_key)
    (step : (Ty.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy)).denote)
    (hstep : step ∈ gsupp Ai.toIface A (wireEval cStep ρ)) :
    Pair32Bytes32 step.1 := by
  subst hcStep
  exact (roRootShadowStepC_preserves Ai A cap rootListE tblE inpE ρ rfl ht hinp hstep).1

set_option linter.constructorNameAsVariable false in
private theorem roFixedShadowArmC_resp32 {ι : Type} {T : _root_.OracleSpec ι}
    (Ai : AtomicIface T) {A : AnsPred Ai.toIface} {L_key m hBnd : ℕ}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    (hAvl : RoBothAvlInv L_key m hBnd (fsE.eval ρ).2)
    (hsec : (secE.eval ρ).length ≤ L_key) :
    ∀ v0 ∈ gsupp Ai.toIface A (wireEval (roFixedShadowArmC Ai cap fsE secE) ρ),
      IsRoAuthResp32 v0.1 := by
  intro v0 hv0
  unfold roFixedShadowArmC at hv0
  obtain ⟨p0, hp0, hite⟩ := mem_gsupp_aiBind hv0
  have hp0_eq : p0 = (fsE.eval ρ, secE.eval ρ) := mem_gsupp_aiRet hp0
  rw [hp0_eq] at hite
  rcases mem_gsupp_aiIte hite with ⟨_, ht⟩ | ⟨_, hf⟩
  · have hv0_eq := mem_gsupp_aiRet ht
    rw [hv0_eq]; trivial
  · generalize hStepC : roShadowStepC Ai cap
      (fixedRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0) = cStep at hf
    obtain ⟨step, hstep, hret⟩ := mem_gsupp_aiBind hf
    have hv0_eq := mem_gsupp_aiRet hret
    rw [hv0_eq]
    exact roShadowStepC_drKey32 Ai A cap
      (fixedRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
      cStep hStepC.symm _ hAvl.1 hsec step hstep

set_option linter.constructorNameAsVariable false in
private theorem roRootFixedShadowArmC_resp32 {ι : Type} {T : _root_.OracleSpec ι}
    (Ai : AtomicIface T) {A : AnsPred Ai.toIface} {L_key m hBnd : ℕ}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    (hAvl : RoBothAvlInv L_key m hBnd (fsE.eval ρ).2)
    (hinp : (inpE.eval ρ).1.length ≤ L_key ∧ (inpE.eval ρ).2.length ≤ L_key) :
    ∀ v0 ∈ gsupp Ai.toIface A (wireEval (roRootFixedShadowArmC Ai cap fsE inpE) ρ),
      IsRoAuthResp32 v0.1 := by
  intro v0 hv0
  unfold roRootFixedShadowArmC at hv0
  obtain ⟨p0, hp0, hite⟩ := mem_gsupp_aiBind hv0
  have hp0_eq : p0 = (fsE.eval ρ, inpE.eval ρ) := mem_gsupp_aiRet hp0
  rw [hp0_eq] at hite
  rcases mem_gsupp_aiIte hite with ⟨_, ht⟩ | ⟨_, hf⟩
  · have hv0_eq := mem_gsupp_aiRet ht
    rw [hv0_eq]; trivial
  · generalize hStepC : roRootShadowStepC Ai cap
      (fixedRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0) = cStep at hf
    obtain ⟨step, hstep, hret⟩ := mem_gsupp_aiBind hf
    have hv0_eq := mem_gsupp_aiRet hret
    rw [hv0_eq]
    exact roRootShadowStepC_pair32 Ai A cap
      (fixedRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)
      cStep hStepC.symm _ hAvl.2 hinp step hstep

set_option linter.constructorNameAsVariable false in
private theorem cpaArmRo_resp32 {S : Setup} {F : AuthKindFuels}
    {A : AnsPred pqAuthPrimIface} {L_key m hBnd : ℕ}
    (cArm : Comp pqAtomicOps pqAuthPrimIface
      [PB 192, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))
    (hcArm : cArm = cpaArmRo S F)
    (s : cpaFullStTy.denote)
    (sec : Bytes) (qv : (authCodec S).Q.denote)
    (hs_avl : RoBothAvlInv L_key m hBnd s.1.2) (hsec : sec.length ≤ L_key) :
    ∀ v ∈ gsupp pqAuthPrimIface A
        (wireEval cArm (.cons sec (.cons s (.cons qv .nil)))),
      IsRoAuthResp32 v.1 := by
  subst hcArm
  unfold cpaArmRo
  refine gsupp_shadowArmC A (P := fun r _ _ => IsRoAuthResp32 r) (fun out hout => ?_)
  obtain ⟨w0, hw0_ro, hw_ret⟩ := mem_gsupp_bind hout
  have hw_eq := mem_gsupp_pure hw_ret
  rw [hw_eq]
  exact roFixedShadowArmC_resp32 aiAuthPrim F.K_cap
    (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0
    (.cons sec (.cons s.1 (.cons qv .nil))) hs_avl hsec w0 hw0_ro

set_option linter.constructorNameAsVariable false in
private theorem cpaArmRoRoot_resp32 {S : Setup} {F : AuthKindFuels}
    {A : AnsPred pqAuthPrimIface} {L_key m hBnd : ℕ}
    (cArm : Comp pqAtomicOps pqAuthPrimIface
      [.prod (PB 32) (PB 32), (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))
    (hcArm : cArm = cpaArmRoRoot S F)
    (s : cpaFullStTy.denote)
    (rk dh : Bytes) (qv : (authCodec S).Q.denote)
    (hs_avl : RoBothAvlInv L_key m hBnd s.1.2)
    (hinp : rk.length ≤ L_key ∧ dh.length ≤ L_key) :
    ∀ v ∈ gsupp pqAuthPrimIface A
        (wireEval cArm (.cons (rk, dh) (.cons s (.cons qv .nil)))),
      IsRoAuthResp32 v.1 := by
  subst hcArm
  unfold cpaArmRoRoot
  refine gsupp_shadowArmC A (P := fun r _ _ => IsRoAuthResp32 r) (fun out hout => ?_)
  obtain ⟨w0, hw0_ro, hw_ret⟩ := mem_gsupp_bind hout
  have hw_eq := mem_gsupp_pure hw_ret
  rw [hw_eq]
  exact roRootFixedShadowArmC_resp32 aiAuthPrim F.K_cap
    (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0
    (.cons (rk, dh) (.cons s.1 (.cons qv .nil))) hs_avl hinp w0 hw0_ro

set_option linter.constructorNameAsVariable false in
/-- Offline RO (`authQueryKind q = 1`) specialization for `handlePost`: encoded response has `≤ 3000` bits. -/
theorem canonAuCpa_post_ro_len {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n)
    (_hk : k ≤ 2 * b.q_total + 4) (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hk1 : authQueryKind q = 1)
    (hs : AuCpaReach2 S b n q_cap k s) (hlen : ((authGame S).encQ q).length ≤ q_cap) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (canonAuCpaR2 S b w hw0).handlePost
          (.cons s (.cons ((authCodec S).qenc q) .nil))),
      (BitCodec.encode ((authCodec S).rdec q v.1)).length ≤ 3000 := by
  intro hw0 A v hv
  have hv_raw : v ∈ gsupp pqAuthPrimIface
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (wireEval (cpaKindHandlePostC S (AuthKindFuels.ofBudget S b))
        (.cons s (.cons ((authCodec S).qenc q) .nil))) :=
    gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0)
      (pqBaseSampFn_sub w hw0) tightWidths (auAuthPrimCapG authAnsCap)
      (auAuthPrimCapG_canon_le authAnsCap) _
      (cpaH_inRange S b).handlePost (.cons s (.cons ((authCodec S).qenc q) .nil)) hv
  have hqS := cpaQueryShort_of_encQ q (le_trans hlen hqn)
  have hLK : n / 9 ≤ cpaLKey n := le_max_right _ _
  rw [wireEval_cpaKindHandlePostC s q] at hv_raw
  cases q with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | sendOPK _ _ _ _ _
  | sendNoOPK _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _
  | revealDhSecrets | registerKey _ =>
      simp [authQueryKind] at hk1
  | roQuery sec =>
      dsimp only at hv_raw
      generalize hArm : cpaArmRo S (AuthKindFuels.ofBudget S b) = cArm at hv_raw
      have hsec : sec.length ≤ cpaLKey n := le_trans hqS hLK
      exact rdec_encode_len_of_roResp32 (.roQuery sec)
        (cpaArmRo_resp32 cArm hArm.symm s sec _ hs.1.ro.avl_ok hsec v hv_raw)
  | roRootQuery rk dh =>
      dsimp only at hv_raw
      generalize hArm : cpaArmRoRoot S (AuthKindFuels.ofBudget S b) = cArm at hv_raw
      have hinp : rk.length ≤ cpaLKey n ∧ dh.length ≤ cpaLKey n :=
        ⟨le_trans hqS.1 hLK, le_trans hqS.2 hLK⟩
      exact rdec_encode_len_of_roResp32 (.roRootQuery rk dh)
        (cpaArmRoRoot_resp32 cArm hArm.symm s rk dh _ hs.1.ro.avl_ok hinp v hv_raw)

set_option linter.constructorNameAsVariable false in
/-- Offline RO (`authQueryKind q = 1`) specialization for `handlePre`: encoded `.inl` response has
`≤ 3000` bits and `.inr` (challenge pause) is impossible. -/
theorem canonAuCpa_pre_ro_len {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hSide : AuCpaSide S b w n) (hqn : q_cap ≤ n)
    (_hk : k ≤ 2 * b.q_total + 4) (s : cpaFullStTy.denote) (q : AuthQuery S)
    (hk1 : authQueryKind q = 1)
    (hs : AuCpaReach1 S b n q_cap k s) (hlen : ((authGame S).encQ q).length ≤ q_cap) :
    let hw0 := cpa_hw0 hSide.1
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let ρ := Env.cons s (.cons ((authCodec S).qenc q) .nil)
    (∀ r s', Sum.inl (r, s') ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (canonAuCpaR2 S b w hw0).handlePre ρ) →
      (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 3000) ∧
    (∀ c pv s', Sum.inr (c, pv, s') ∉ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (canonAuCpaR2 S b w hw0).handlePre ρ)) := by
  intro hw0 A ρ
  have hqS := cpaQueryShort_of_encQ q (le_trans hlen hqn)
  have hLK : n / 9 ≤ cpaLKey n := le_max_right _ _
  refine ⟨fun r s' hv => ?_, fun c pv s' hv => ?_⟩
  · have hv_raw : Sum.inl (r, s') ∈ gsupp pqAuthPrimIface
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (wireEval (cpaKindHandlePreC S (AuthKindFuels.ofBudget S b)) ρ) :=
      gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0)
        (pqBaseSampFn_sub w hw0) tightWidths (auAuthPrimCapG authAnsCap)
        (auAuthPrimCapG_canon_le authAnsCap) _
        (cpaH_inRange S b).handlePre ρ hv
    rw [wireEval_cpaKindHandlePreC s q] at hv_raw
    cases q with
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | sendOPK _ _ _ _ _
    | sendNoOPK _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _
    | revealDhSecrets | registerKey _ =>
        simp [authQueryKind] at hk1
    | roQuery sec =>
        dsimp only at hv_raw
        generalize hArm : cpaArmRo S (AuthKindFuels.ofBudget S b) = cArm at hv_raw
        obtain ⟨p, hp, hret⟩ := mem_gsupp_wireBind hv_raw
        rcases mem_gsupp_wireRet hret with ⟨rfl, rfl⟩
        have hsec : sec.length ≤ cpaLKey n := le_trans hqS hLK
        exact rdec_encode_len_of_roResp32 (.roQuery sec)
          (cpaArmRo_resp32 cArm hArm.symm s sec _ hs.1.ro.avl_ok hsec (r, s') hp)
    | roRootQuery rk dh =>
        dsimp only at hv_raw
        generalize hArm : cpaArmRoRoot S (AuthKindFuels.ofBudget S b) = cArm at hv_raw
        obtain ⟨p, hp, hret⟩ := mem_gsupp_wireBind hv_raw
        rcases mem_gsupp_wireRet hret with ⟨rfl, rfl⟩
        have hinp : rk.length ≤ cpaLKey n ∧ dh.length ≤ cpaLKey n :=
          ⟨le_trans hqS.1 hLK, le_trans hqS.2 hLK⟩
        exact rdec_encode_len_of_roResp32 (.roRootQuery rk dh)
          (cpaArmRoRoot_resp32 cArm hArm.symm s rk dh _ hs.1.ro.avl_ok hinp (r, s') hp)
  · have hv_raw : Sum.inr (c, pv, s') ∈ gsupp pqAuthPrimIface
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (wireEval (cpaKindHandlePreC S (AuthKindFuels.ofBudget S b)) ρ) :=
      gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0)
        (pqBaseSampFn_sub w hw0) tightWidths (auAuthPrimCapG authAnsCap)
        (auAuthPrimCapG_canon_le authAnsCap) _
        (cpaH_inRange S b).handlePre ρ hv
    rw [wireEval_cpaKindHandlePreC s q] at hv_raw
    cases q with
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | sendOPK _ _ _ _ _
    | sendNoOPK _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _
    | revealDhSecrets | registerKey _ =>
        simp [authQueryKind] at hk1
    | roQuery sec =>
        dsimp only at hv_raw
        generalize cpaArmRo S (AuthKindFuels.ofBudget S b) = cArm at hv_raw
        obtain ⟨_, _, hret⟩ := mem_gsupp_wireBind hv_raw
        cases mem_gsupp_wireRet hret
    | roRootQuery rk dh =>
        dsimp only at hv_raw
        generalize cpaArmRoRoot S (AuthKindFuels.ofBudget S b) = cArm at hv_raw
        obtain ⟨_, _, hret⟩ := mem_gsupp_wireBind hv_raw
        cases mem_gsupp_wireRet hret

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynPre
