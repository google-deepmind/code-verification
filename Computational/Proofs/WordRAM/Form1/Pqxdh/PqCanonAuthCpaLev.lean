/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaDomShort  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG
import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.ReductionDsl.AtomicSizeHonest

/-!
# Full 6-Phase `compFitsW`, Post-Fixed-Point State Shapes, & `AuCpaShortDom` for `canonAuCpaR2` (`PqCanonAuthCpaAllFits`)

**Not trusted.** Untrusted proof module (`std3` axioms only).

Proves all six per-phase `compFitsW` obligations (`init`, `handlePre`, `chDone`, `resume`,
`handlePost`, `finish`), post-fixed-point state/pause invariants (`CpaStInv`, `CpaPauseInv`,
`CpaTightStInv`, `CpaTightPauseInv`), `NoDhSecretsAuth`, `CpaStateBnd` extractors, and
`AuCpaShortDom` query-budget closure for `canonAuCpaR2 S b w (cpa_hw0 hw)` at
`auAuthPrimCapG authAnsCap` (`= auCpaCapG cpaAnsCap`) across **all** `64 ≤ w ≤ 192`, **all**
`b : QueryBudget`, **all** `SetupFits32 S`, and **arbitrary** `n : Nat` (**zero** `n ≤ ramWireMax`
hypothesis):

1. **6-Component `BLen` (`ValLev`) + Compositional `NatLN` (`compGrow` / `maxConstC` / `maxIterC`, §1):**
   Separates adversary query sub-slices `(L1, L2, L3)` with `L1 + L2 + L3 ≤ L4` (`L4 = q_cap / 9`)
   from stage-2 challenger input `L5 = authNIO n / 9`, and tracks `.nat`/`.list` magnitudes via
   parameter-free `compGrow` + `omax`-compressed `maxConstC` / `maxIterC`.
2. **Post-Fixed-Point `auCpaStShp` & `auCpaPayShp` at Both `(932068, false)` and `(33334, true)` (§2):**
   Verifies `CheckPostGen` on all 5 raw phases (`cpaKindInitC`, `cpaKindHandlePreC`,
   `cpaKindChDoneC`, `cpaKindResumeC`, `cpaKindHandlePostC`) per arm without growing byte bounds
   across steps, plus tight `(33334, true)` mode proving `AuCpaShortDom` (`pqPrimAnsBudget ≤
   auCpaTightCapG ≤ auAuthPrimCapG authAnsCap`).
3. **Universal `AuCpaSide` Word-Width Bounds (`64 ≤ w ≤ 192`, Arbitrary `n : Nat`, §3):**
   Derives `Fits w` for `cpaNStep`, `B_max`, `WidenRoom`, and `cpa_fitsFin_raw` directly from
   `RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)` with
   zero upper bound on `n`.
4. **All 6 `canonAuCpaR2` `compFitsW`s, Invariant Preservation, Extractors, & Witnesses (§4–§5).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaLev

set_option linter.constructorNameAsVariable false

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ramTime)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B Comp Env Expr Iface Ops PB Sig Ty UniformSamplerTag
  Var bits bundleV foldML iterM pqAtomicOps pqAtomicSamplers pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery AuthResponse Bytes PreKeyBundleInput PreKeyMsg QueryBudget Setup
  SetupFits32 authMaxAdLen authMaxMsgLen authMaxWireLen authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authQT authQenc pqAuthPrimIface preKeyMsgV)
open _root_.SignalPqxdh.Security (authKindCounts stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaDefaultChC cpaFinishC cpaInitC
  cpaPayloadTy cpaResumeHC cpaStTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (authHybridStateFixedTy authHybridStateTy
  authStateTy corruptFixedB genOpkFixedB genSpkFixedB idealAuthSessionTy idealShadowTy
  initPrin1KeyFixedB recvQTy registerFixedB sendQTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aop compRename embedCtx embedTy
  exprRename mapComp mapExpr mapOpExpr mapSamp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authFixedAtomicTy authFixedShadowStTy authQueryAtomicTy authRecvQAtomicTy
  authRespAtomicTy authSendQAtomicTy corruptFixedKB dispatchAuthQ emptyRoBothAvlE fixedRoCacheE
  fixedRootRoCacheE genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB registerFixedKB roAvlTy
  roBothAvlTy roFixedShadowArmC roRootAvlTy roRootFixedShadowArmC syncFixedShadowRespC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBind2C shadowBindC shadowFstC shadowInitC skipShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  aeadCpa1KeyKindProgH cpaBaseArmC cpaKindChDoneC cpaKindFinishC cpaKindHandlePostC
  cpaKindHandlePreC cpaKindInitC cpaKindResumeC cpaRecvArmC cpaRecvKC cpaRebuildE cpaSendSlotKB
  dropShadow0 dropShadow1 liftAuthPrim1 shA)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_findML_mem
  gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (sEnc_bytes_length sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (encode_bitVec_length sEnc_pu32_length)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (compFitsW_rename wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (pbVarint_length_le_bits)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length pbLay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (layNoNat pqAuthPrimAnsBridge
  valFitsW_of_layNoNat)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authQLay authQ_layEnc
  bundleLay optPbLay optPb_layEnc pbPq_layEnc preKeyMsgLay)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO pqPrimAnsBudget
  pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths PBT
  ansBridgeReSamp canonAuthPTag canonAuthPTagQuery canonAuthPrimC mapQueryComp tightWidths
  widenAeadDom widenPBE widenPBE_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (cpaH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG isVarAuthPTag
  layEnc_le_of_shortAnsAt nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen CompSim.fitsW_args
  WidenRoom compSim_mapQueryComp_inL)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (compFitsW_canonAuthPrimReSamp
  gsupp_canonAuthPrimReSamp_subset nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (widenRoom_of_ge64_le192)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (witnessSetup witnessSetup_fits32)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaDomShort (CpaPayloadRoOk CpaQueryShort
  CpaRoBothInv cpaAvlHStep cpaAvlHStep_mono cpaKindHandlePostC_ok cpaKindHandlePreC_ok
  cpaKindInitC_ok cpaKindResumeC_ok cpaQueryShort_of_encQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX (cpa_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX (cpaStateHst)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFits (cpa_fitsFin_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynX (CpaStateBnd)

/-! ## §0. Exact Cap Alignment (`auAuthPrimCapG authAnsCap = auCpaCapG cpaAnsCap`) & `AuCpaShortDom` -/

theorem auAuthPrimCapG_canon_le (cap : Nat) (t : AuthPTag) :
    auAuthPrimCapG cap (canonAuthPTag tightWidths t) ≤ auAuthPrimCapG cap t := by
  rcases t with t0 | t0 <;> cases t0 <;> rfl

/-- Tighter answer-bit cap tightening `.spqrInitSend` to `300,000` bits (`263,320` needed on
32-byte inputs), so `.spqrInitSend` outputs stay `≤ 33,334` bytes and downstream `.aeadEnc`
stays `< 7.1M ≤ 2 ^ 23` bits! -/
@[expose] def auCpaTightCapG : AuthPTag → Nat
  | .inr (.spqrInitSend _ _) => 300000
  | g => auAuthPrimCapG authAnsCap g

theorem auCpaTightCapG_canon_le (t : AuthPTag) :
    auCpaTightCapG (canonAuthPTag tightWidths t) ≤ auCpaTightCapG t := by
  rcases t with t0 | t0 <;> cases t0 <;> rfl

/-- Short query-domain predicate guaranteeing `pqPrimAnsBudget (toQ g x) ≤ auCpaTightCapG g`
across all 19 `AuthPTag`s (for `#9 AuthCpaCH` and `SC7p AuthCpaQC`). -/
@[expose] def AuCpaShortDom : (g : AuthPTag) → (pqAuthPrimIface.dom g).denote → Prop
  | .inr (.spqrInitSend _ _), (ck, r) => ck.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (ck, m) => ck.length ≤ 14563 ∧ m.length ≤ 131072
  | .inr (.aeadEnc _ _ _), (k, ad, pt) =>
      k.1.length ≤ 14563 ∧ k.2.1.length ≤ 14563 ∧ k.2.2.length ≤ 14563 ∧
      ad.length ≤ 200000 ∧ pt.length ≤ 131072
  | .inr (.aeadDec _ _ _), (k, ad, ct) =>
      k.1.length ≤ 14563 ∧ k.2.1.length ≤ 14563 ∧ k.2.2.length ≤ 14563 ∧
      ad.length ≤ 200000 ∧ ct.length ≤ 131072
  | _, _ => True

private theorem nat_tag_encode_le_12 {k : Nat} (hk : k < 31) :
    (BitCodec.encode k).length ≤ 12 := by
  have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
  omega

/-- Every `AuCpaShortDom` query satisfies `ShortAnsAt pqPrimAnsBudget → nativeAnsAG auCpaTightCapG`
(and hence `nativeAnsAG (auAuthPrimCapG authAnsCap)`). -/
theorem auCpaTightCapG_of_shortAnsAt (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (y : (pqAuthPrimIface.cod g).denote)
    (hDom : AuCpaShortDom g x)
    (hShort : _root_.MainSecurity.ShortAnsAt _root_.SignalPqxdh.primSpec pqPrimAnsBudget
      (pqAuthPrimAnsBridge.toQ g x) (pqAuthPrimAnsBridge.ansFwd g x y)) :
    nativeAnsAG pqAuthPrimAnsBridge auCpaTightCapG g x y := by
  have hlen := layEnc_le_of_shortAnsAt pqAuthPrimAnsBridge hShort
  have hlen' : (layEnc sEnc (pqAuthPrimAnsBridge.codLay g) y).length ≤ pqPrimAnsBudget (g.enc x) :=
    hlen
  let enc {α : Type} [BitCodec α] (a : α) : List Bool := BitCodec.encode a
  have h14 := nat_tag_encode_le_12 (k := 14) (by decide)
  have h15 := nat_tag_encode_le_12 (k := 15) (by decide)
  have h17 := nat_tag_encode_le_12 (k := 17) (by decide)
  have h18 := nat_tag_encode_le_12 (k := 18) (by decide)
  have h2_18 : (2 : Nat) ^ 18 = 262144 := by decide
  have h2_23 : authAnsCap = 8388608 := by decide
  rcases g with t0 | t0
  · exact @PqQuerySerG.auPTagCapG_of_layEnc_le authAnsCap (.inl t0) x y hlen'
      (fun h => by cases t0 <;> cases h)
  · cases t0 with
    | rootCreateChain =>
        exact @PqQuerySerG.auPTagCapG_of_layEnc_le authAnsCap (.inr .rootCreateChain) x y hlen'
          (fun h => by cases h)
    | chainKdfSeed =>
        exact @PqQuerySerG.auPTagCapG_of_layEnc_le authAnsCap (.inr .chainKdfSeed) x y hlen'
          (fun h => by cases h)
    | chainKdfNext =>
        exact @PqQuerySerG.auPTagCapG_of_layEnc_le authAnsCap (.inr .chainKdfNext) x y hlen'
          (fun h => by cases h)
    | deriveMsgKeys s =>
        exact @PqQuerySerG.auPTagCapG_of_layEnc_le authAnsCap (.inr (.deriveMsgKeys s)) x y hlen'
          (fun h => by cases h)
    | spqrInitSend p c =>
        rcases x with ⟨ck, r⟩
        obtain ⟨hck, hr⟩ := hDom
        have hbg : pqPrimAnsBudget (AuthPTag.enc (Sum.inr (.spqrInitSend p c)) (ck, r)) ≤ 300000 := by
          change 2 * (enc (14 : Nat) ++ enc ck ++ enc r).length + 2 ^ 18 ≤ 300000
          simp only [List.length_append, enc, h2_18]
          rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len ck,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len r]
          omega
        exact le_trans hlen' hbg
    | spqrInitRecv p c =>
        rcases x with ⟨ck, m⟩
        obtain ⟨hck, hm⟩ := hDom
        have hbg : pqPrimAnsBudget (AuthPTag.enc (Sum.inr (.spqrInitRecv p c)) (ck, m)) ≤ authAnsCap := by
          change 2 * (enc (15 : Nat) ++ enc ck ++ enc m).length + 2 ^ 18 ≤ authAnsCap
          simp only [List.length_append, enc, h2_18, h2_23]
          rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len ck,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len m]
          omega
        exact le_trans hlen' hbg
    | aeadEnc a m c =>
        rcases x with ⟨⟨k1, k2, iv⟩, ad, pt⟩
        obtain ⟨hk1, hk2, hiv, had, hpt⟩ := hDom
        dsimp only at hk1 hk2 hiv
        have hbg : pqPrimAnsBudget (AuthPTag.enc (Sum.inr (.aeadEnc a m c)) ((k1, (k2, iv)), (ad, pt))) ≤
            authAnsCap := by
          change 2 * (enc (17 : Nat) ++ (enc k1 ++ enc k2 ++ enc iv) ++ enc ad ++ enc pt).length +
            2 ^ 18 ≤ authAnsCap
          simp only [List.length_append, enc, h2_18, h2_23]
          rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len k1,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len k2,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len iv,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len ad,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len pt]
          omega
        exact le_trans hlen' hbg
    | aeadDec a c m =>
        rcases x with ⟨⟨k1, k2, iv⟩, ad, ct⟩
        obtain ⟨hk1, hk2, hiv, had, hct⟩ := hDom
        dsimp only at hk1 hk2 hiv
        have hbg : pqPrimAnsBudget (AuthPTag.enc (Sum.inr (.aeadDec a c m)) ((k1, (k2, iv)), (ad, ct))) ≤
            authAnsCap := by
          change 2 * (enc (18 : Nat) ++ (enc k1 ++ enc k2 ++ enc iv) ++ enc ad ++ enc ct).length +
            2 ^ 18 ≤ authAnsCap
          simp only [List.length_append, enc, h2_18, h2_23]
          rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len k1,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len k2,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len iv,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len ad,
              Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len ct]
          omega
        exact le_trans hlen' hbg

/-! ## §1. 6-Component `BLen` (`ValLev`) & Parameter-Free `NatLN` (`compGrow`, `maxConstC`, `maxIterC`) -/

/-- 6-component linear byte-length bound `c + k1*L1 + k2*L2 + k3*L3 + k4*L4 + k5*L5`. -/
structure BLen where
  c  : Nat
  k1 : Nat
  k2 : Nat
  k3 : Nat
  k4 : Nat
  k5 : Nat
  deriving DecidableEq

@[expose] def BLen.const (c : Nat) : BLen := ⟨c, 0, 0, 0, 0, 0⟩

@[expose] def BLen.eval (L1 L2 L3 L4 L5 : Nat) (b : BLen) : Nat :=
  b.c + b.k1 * L1 + b.k2 * L2 + b.k3 * L3 + b.k4 * L4 + b.k5 * L5

@[expose] def BLen.add (a b : BLen) : BLen :=
  ⟨a.c + b.c, a.k1 + b.k1, a.k2 + b.k2, a.k3 + b.k3, a.k4 + b.k4, a.k5 + b.k5⟩

@[expose] def BLen.join (a b : BLen) : BLen :=
  ⟨max a.c b.c, max a.k1 b.k1, max a.k2 b.k2, max a.k3 b.k3, max a.k4 b.k4, max a.k5 b.k5⟩

/-- Collapses `(L1, L2, L3)` into `L4` using `L1 + L2 + L3 ≤ L4`. -/
@[expose] def BLen.normL4 (b : BLen) : BLen :=
  ⟨b.c, 0, 0, 0, max b.k1 (max b.k2 b.k3) + b.k4, b.k5⟩

/-- Componentwise cap closed under `BLen.join` and `BLen.normL4`: keeps every byte string
`≤ 3000000 + 32 * max L4 L5`. -/
@[expose] def BLen.okB (b : BLen) : Bool :=
  decide (b.c ≤ 3000000 ∧ b.k1 ≤ 4 ∧ b.k2 ≤ 4 ∧ b.k3 ≤ 4 ∧ b.k4 ≤ 16 ∧ b.k5 ≤ 4)

@[expose] def BLen.leNormB (a b : BLen) : Bool :=
  decide (a.c ≤ b.c ∧ a.k1 ≤ b.k1 ∧ a.k2 ≤ b.k2 ∧ a.k3 ≤ b.k3 ∧ a.k4 ≤ b.k4 ∧ a.k5 ≤ b.k5) ||
  (let an := a.normL4
   decide (an.c ≤ b.c ∧ an.k1 ≤ b.k1 ∧ an.k2 ≤ b.k2 ∧ an.k3 ≤ b.k3 ∧ an.k4 ≤ b.k4 ∧ an.k5 ≤ b.k5))

theorem BLen.eval_add (L1 L2 L3 L4 L5 : Nat) (a b : BLen) :
    (a.add b).eval L1 L2 L3 L4 L5 = a.eval L1 L2 L3 L4 L5 + b.eval L1 L2 L3 L4 L5 := by
  dsimp only [BLen.add, BLen.eval]; ring

theorem BLen.eval_join_left (L1 L2 L3 L4 L5 : Nat) (a b : BLen) :
    a.eval L1 L2 L3 L4 L5 ≤ (a.join b).eval L1 L2 L3 L4 L5 := by
  dsimp only [BLen.join, BLen.eval]
  have h1 : a.k1 * L1 ≤ max a.k1 b.k1 * L1 := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have h2 : a.k2 * L2 ≤ max a.k2 b.k2 * L2 := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have h3 : a.k3 * L3 ≤ max a.k3 b.k3 * L3 := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have h4 : a.k4 * L4 ≤ max a.k4 b.k4 * L4 := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have h5 : a.k5 * L5 ≤ max a.k5 b.k5 * L5 := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have hc : a.c ≤ max a.c b.c := Nat.le_max_left _ _
  omega

theorem BLen.eval_join_right (L1 L2 L3 L4 L5 : Nat) (a b : BLen) :
    b.eval L1 L2 L3 L4 L5 ≤ (a.join b).eval L1 L2 L3 L4 L5 := by
  dsimp only [BLen.join, BLen.eval]
  have h1 : b.k1 * L1 ≤ max a.k1 b.k1 * L1 := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have h2 : b.k2 * L2 ≤ max a.k2 b.k2 * L2 := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have h3 : b.k3 * L3 ≤ max a.k3 b.k3 * L3 := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have h4 : b.k4 * L4 ≤ max a.k4 b.k4 * L4 := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have h5 : b.k5 * L5 ≤ max a.k5 b.k5 * L5 := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have hc : b.c ≤ max a.c b.c := Nat.le_max_right _ _
  omega

theorem BLen.eval_normL4 {L1 L2 L3 L4 L5 : Nat} (h123 : L1 + L2 + L3 ≤ L4) (b : BLen) :
    b.eval L1 L2 L3 L4 L5 ≤ b.normL4.eval L1 L2 L3 L4 L5 := by
  dsimp only [BLen.normL4, BLen.eval]
  set km := max b.k1 (max b.k2 b.k3)
  have hk1 : b.k1 ≤ km := Nat.le_max_left _ _
  have hk2 : b.k2 ≤ km := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hk3 : b.k3 ≤ km := le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hm : b.k1 * L1 + b.k2 * L2 + b.k3 * L3 ≤ km * L4 := by
    calc b.k1 * L1 + b.k2 * L2 + b.k3 * L3
        ≤ km * L1 + km * L2 + km * L3 :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right L1 hk1)
            (Nat.mul_le_mul_right L2 hk2)) (Nat.mul_le_mul_right L3 hk3)
      _ = km * (L1 + L2 + L3) := by ring
      _ ≤ km * L4 := Nat.mul_le_mul_left km h123
  have hd : (km + b.k4) * L4 = km * L4 + b.k4 * L4 := Nat.add_mul km b.k4 L4
  omega

theorem BLen.eval_le_of_leNormB {L1 L2 L3 L4 L5 : Nat} (h123 : L1 + L2 + L3 ≤ L4)
    {a b : BLen} (h : BLen.leNormB a b = true) :
    a.eval L1 L2 L3 L4 L5 ≤ b.eval L1 L2 L3 L4 L5 := by
  simp only [BLen.leNormB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hc, h1, h2, h3, h4, h5⟩ | ⟨hc, h1, h2, h3, h4, h5⟩
  · dsimp only [BLen.eval]
    have := Nat.mul_le_mul_right L1 h1
    have := Nat.mul_le_mul_right L2 h2
    have := Nat.mul_le_mul_right L3 h3
    have := Nat.mul_le_mul_right L4 h4
    have := Nat.mul_le_mul_right L5 h5
    omega
  · refine le_trans (BLen.eval_normL4 h123 a) ?_
    dsimp only [BLen.eval]
    have := Nat.mul_le_mul_right L1 h1
    have := Nat.mul_le_mul_right L2 h2
    have := Nat.mul_le_mul_right L3 h3
    have := Nat.mul_le_mul_right L4 h4
    have := Nat.mul_le_mul_right L5 h5
    omega

theorem BLen.okB_join {a b : BLen} (ha : a.okB = true) (hb : b.okB = true) :
    (a.join b).okB = true := by
  simp only [BLen.okB, BLen.join, decide_eq_true_eq, Nat.max_le] at ha hb ⊢
  exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2.1, hb.2.1⟩, ⟨ha.2.2.1, hb.2.2.1⟩,
    ⟨ha.2.2.2.1, hb.2.2.2.1⟩, ⟨ha.2.2.2.2.1, hb.2.2.2.2.1⟩, ⟨ha.2.2.2.2.2, hb.2.2.2.2.2⟩⟩

theorem BLen.eval_le_max {L1 L2 L3 L4 L5 L : Nat}
    (h123 : L1 + L2 + L3 ≤ L4) (h4 : L4 ≤ L) (h5 : L5 ≤ L)
    {b : BLen} (hb : b.okB = true) :
    b.eval L1 L2 L3 L4 L5 ≤ 3000000 + 32 * L := by
  simp only [BLen.okB, decide_eq_true_eq] at hb
  dsimp only [BLen.eval]
  have h1 : L1 ≤ L := by omega
  have h2 : L2 ≤ L := by omega
  have h3 : L3 ≤ L := by omega
  have m1 : b.k1 * L1 ≤ 4 * L := Nat.mul_le_mul hb.2.1 h1
  have m2 : b.k2 * L2 ≤ 4 * L := Nat.mul_le_mul hb.2.2.1 h2
  have m3 : b.k3 * L3 ≤ 4 * L := Nat.mul_le_mul hb.2.2.2.1 h3
  have m4 : b.k4 * L4 ≤ 16 * L := Nat.mul_le_mul hb.2.2.2.2.1 h4
  have m5 : b.k5 * L5 ≤ 4 * L := Nat.mul_le_mul hb.2.2.2.2.2 h5
  omega

/-- Byte-level shape per `AtomicSort` and `Ty pqAtomicSig`: `BLen` at `.pbytes`/`.bytes` leaves,
`Unit` at non-byte leaves. -/
@[reducible, expose] def BaseLev : AtomicSort → Type
  | .pbytes _ | .bytes _ => BLen
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _
  | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => Unit

@[reducible, expose] def TyLev : Ty pqAtomicSig → Type
  | .base b => BaseLev b
  | .unit | .bool | .nat => Unit
  | .opt t | .list t | .tbl t => TyLev t
  | .prod a b | .sum a b => TyLev a × TyLev b

@[expose] def baseLevZero : (b : AtomicSort) → BaseLev b
  | .pbytes _ | .bytes _ => BLen.const 0
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _
  | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => ()

@[expose] def tyLevZero : (t : Ty pqAtomicSig) → TyLev t
  | .base b => baseLevZero b
  | .unit | .bool | .nat => ()
  | .opt t | .list t | .tbl t => tyLevZero t
  | .prod a b | .sum a b => (tyLevZero a, tyLevZero b)

@[expose] def baseLevConst (c : BLen) : (b : AtomicSort) → BaseLev b
  | .pbytes _ | .bytes _ => c
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _
  | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => ()

@[expose] def tyLevConst (b : BLen) : (t : Ty pqAtomicSig) → TyLev t
  | .base s => baseLevConst b s
  | .unit | .bool | .nat => ()
  | .opt t | .list t | .tbl t => tyLevConst b t
  | .prod a u | .sum a u => (tyLevConst b a, tyLevConst b u)

@[expose] def baseLevJoin : (b : AtomicSort) → BaseLev b → BaseLev b → BaseLev b
  | .pbytes _, x, y | .bytes _, x, y => BLen.join x y
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => ()

@[expose] def tyLevJoin : (t : Ty pqAtomicSig) → TyLev t → TyLev t → TyLev t
  | .base b, x, y => baseLevJoin b x y
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => ()
  | .opt t, x, y | .list t, x, y | .tbl t, x, y => tyLevJoin t x y
  | .prod a b, x, y | .sum a b, x, y => (tyLevJoin a x.1 y.1, tyLevJoin b x.2 y.2)

@[expose] def baseLevOkB : (b : AtomicSort) → BaseLev b → Bool
  | .pbytes _, s | .bytes _, s => s.okB
  | _, _ => true

@[expose] def tyLevOkB : (t : Ty pqAtomicSig) → TyLev t → Bool
  | .base b, s => baseLevOkB b s
  | .unit, _ | .bool, _ | .nat, _ => true
  | .opt t, s | .list t, s | .tbl t, s => tyLevOkB t s
  | .prod a b, s | .sum a b, s => tyLevOkB a s.1 && tyLevOkB b s.2

@[expose] def baseLevLeNormB : (b : AtomicSort) → BaseLev b → BaseLev b → Bool
  | .pbytes _, x, y | .bytes _, x, y => BLen.leNormB x y
  | _, _, _ => true

@[expose] def tyLevLeNormB : (t : Ty pqAtomicSig) → TyLev t → TyLev t → Bool
  | .base b, x, y => baseLevLeNormB b x y
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => true
  | .opt t, x, y | .list t, x, y | .tbl t, x, y => tyLevLeNormB t x y
  | .prod a b, x, y | .sum a b, x, y => tyLevLeNormB a x.1 y.1 && tyLevLeNormB b x.2 y.2

/-- Byte-leaf satisfaction predicate (forallowed sorts `.pbytes`, `.bytes`, `.pu32`, `.bv128`, `.bv256`). -/
@[expose] def BaseAllowed : AtomicSort → Bool
  | .pbytes _ | .bytes _ | .pu32 | .bv128 | .bv256 => true
  | _ => false

@[expose] def ValLev (L1 L2 L3 L4 L5 : Nat) : (t : Ty pqAtomicSig) → TyLev t → t.denote → Prop
  | .base b, sh, v =>
      match b, sh, v with
      | .pbytes _, sh', bs => bs.length ≤ sh'.eval L1 L2 L3 L4 L5
      | .bytes _, sh', bs => bs.length ≤ sh'.eval L1 L2 L3 L4 L5
      | .pu32, _, _ | .bv128, _, _ | .bv256, _, _ => True
      | _, _, _ => False
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => True
  | .opt _, _, none => True
  | .opt t, sh, some a => ValLev L1 L2 L3 L4 L5 t sh a
  | .list t, sh, l => ∀ x ∈ l, ValLev L1 L2 L3 L4 L5 t sh x
  | .tbl t, sh, m => ∀ i, ValLev L1 L2 L3 L4 L5 t sh (m i)
  | .prod a b, sh, v => ValLev L1 L2 L3 L4 L5 a sh.1 v.1 ∧ ValLev L1 L2 L3 L4 L5 b sh.2 v.2
  | .sum a _, sh, .inl x => ValLev L1 L2 L3 L4 L5 a sh.1 x
  | .sum _ b, sh, .inr y => ValLev L1 L2 L3 L4 L5 b sh.2 y

@[expose] def tyAllowedB : Ty pqAtomicSig → Bool
  | .base b => BaseAllowed b
  | .unit | .bool | .nat => true
  | .opt t | .list t | .tbl t => tyAllowedB t
  | .prod a b | .sum a b => tyAllowedB a && tyAllowedB b

inductive CtxLev : List (Ty pqAtomicSig) → Type where
  | nil : CtxLev []
  | cons {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} : TyLev t → CtxLev Γ → CtxLev (t :: Γ)

@[expose] def CtxLev.get : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → CtxLev Γ → Var Γ t → TyLev t
  | _ :: _, _, .cons s _, .zero => s
  | _ :: _, _, .cons _ ε, .succ v => ε.get v

@[expose] def CtxLev.okB : {Γ : List (Ty pqAtomicSig)} → CtxLev Γ → Bool
  | [], .nil => true
  | t :: _, .cons s ε => tyAllowedB t && tyLevOkB t s && ε.okB

@[expose] def EnvLev (L1 L2 L3 L4 L5 : Nat) :
    {Γ : List (Ty pqAtomicSig)} → CtxLev Γ → Env Γ → Prop
  | [], .nil, .nil => True
  | t :: _, .cons s ε, .cons v ρ => ValLev L1 L2 L3 L4 L5 t s v ∧ EnvLev L1 L2 L3 L4 L5 ε ρ

theorem envLev_get {L1 L2 L3 L4 L5 : Nat} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ε : CtxLev Γ) (ρ : Env Γ) (v : Var Γ t),
      EnvLev L1 L2 L3 L4 L5 ε ρ → ValLev L1 L2 L3 L4 L5 t (ε.get v) (ρ.get v)
  | _ :: _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ ε, .cons _ ρ, .succ v, h => envLev_get ε ρ v h.2

theorem tyLevZero_okB : ∀ t : Ty pqAtomicSig, tyLevOkB t (tyLevZero t) = true
  | .base b => by cases b <;> rfl
  | .unit | .bool | .nat => rfl
  | .opt t | .list t | .tbl t => tyLevZero_okB t
  | .prod a b | .sum a b => by
      dsimp only [tyLevOkB, tyLevZero]
      rw [tyLevZero_okB a, tyLevZero_okB b]; rfl

theorem tyLevJoin_okB : ∀ (t : Ty pqAtomicSig) (x y : TyLev t),
    tyLevOkB t x = true → tyLevOkB t y = true → tyLevOkB t (tyLevJoin t x y) = true
  | .base b, x, y, hx, hy => by
      cases b <;> first | exact BLen.okB_join hx hy | rfl
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ => rfl
  | .opt t, x, y, hx, hy | .list t, x, y, hx, hy | .tbl t, x, y, hx, hy =>
      tyLevJoin_okB t x y hx hy
  | .prod a b, x, y, hx, hy | .sum a b, x, y, hx, hy => by
      simp only [tyLevOkB, Bool.and_eq_true] at hx hy ⊢
      exact ⟨tyLevJoin_okB a x.1 y.1 hx.1 hy.1, tyLevJoin_okB b x.2 y.2 hx.2 hy.2⟩

theorem valLev_join_left {L1 L2 L3 L4 L5 : Nat} :
    ∀ (t : Ty pqAtomicSig) (x y : TyLev t) (v : t.denote),
      ValLev L1 L2 L3 L4 L5 t x v → ValLev L1 L2 L3 L4 L5 t (tyLevJoin t x y) v
  | .base b, x, y, v, h => by
      cases b <;> first
        | exact le_trans h (BLen.eval_join_left L1 L2 L3 L4 L5 x y)
        | exact h
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ => trivial
  | .opt _, _, _, none, _ => trivial
  | .opt t, x, y, some a, h => valLev_join_left t x y a h
  | .list t, x, y, l, h => fun a ha => valLev_join_left t x y a (h a ha)
  | .tbl t, x, y, m, h => fun i => valLev_join_left t x y (m i) (h i)
  | .prod a b, x, y, v, h => ⟨valLev_join_left a x.1 y.1 v.1 h.1, valLev_join_left b x.2 y.2 v.2 h.2⟩
  | .sum a _, x, y, .inl u, h => valLev_join_left a x.1 y.1 u h
  | .sum _ b, x, y, .inr u, h => valLev_join_left b x.2 y.2 u h

theorem valLev_join_right {L1 L2 L3 L4 L5 : Nat} :
    ∀ (t : Ty pqAtomicSig) (x y : TyLev t) (v : t.denote),
      ValLev L1 L2 L3 L4 L5 t y v → ValLev L1 L2 L3 L4 L5 t (tyLevJoin t x y) v
  | .base b, x, y, v, h => by
      cases b <;> first
        | exact le_trans h (BLen.eval_join_right L1 L2 L3 L4 L5 x y)
        | exact h
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ => trivial
  | .opt _, _, _, none, _ => trivial
  | .opt t, x, y, some a, h => valLev_join_right t x y a h
  | .list t, x, y, l, h => fun a ha => valLev_join_right t x y a (h a ha)
  | .tbl t, x, y, m, h => fun i => valLev_join_right t x y (m i) (h i)
  | .prod a b, x, y, v, h => ⟨valLev_join_right a x.1 y.1 v.1 h.1, valLev_join_right b x.2 y.2 v.2 h.2⟩
  | .sum a _, x, y, .inl u, h => valLev_join_right a x.1 y.1 u h
  | .sum _ b, x, y, .inr u, h => valLev_join_right b x.2 y.2 u h

theorem valLev_leNorm {L1 L2 L3 L4 L5 : Nat} (h123 : L1 + L2 + L3 ≤ L4) :
    ∀ (t : Ty pqAtomicSig) (x y : TyLev t) (v : t.denote),
      tyLevLeNormB t x y = true → ValLev L1 L2 L3 L4 L5 t x v → ValLev L1 L2 L3 L4 L5 t y v
  | .base b, x, y, v, hle, hv => by
      cases b <;> first
        | exact le_trans hv (BLen.eval_le_of_leNormB h123 hle)
        | exact hv
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ | .nat, _, _, _, _, _ => trivial
  | .opt _, _, _, none, _, _ => trivial
  | .opt t, x, y, some a, hle, hv => valLev_leNorm h123 t x y a hle hv
  | .list t, x, y, l, hle, hv => fun a ha => valLev_leNorm h123 t x y a hle (hv a ha)
  | .tbl t, x, y, m, hle, hv => fun i => valLev_leNorm h123 t x y (m i) hle (hv i)
  | .prod a b, x, y, v, hle, hv => by
      simp only [tyLevLeNormB, Bool.and_eq_true] at hle
      exact ⟨valLev_leNorm h123 a x.1 y.1 v.1 hle.1 hv.1,
        valLev_leNorm h123 b x.2 y.2 v.2 hle.2 hv.2⟩
  | .sum a _, x, y, .inl u, hle, hv => by
      simp only [tyLevLeNormB, Bool.and_eq_true] at hle
      exact valLev_leNorm h123 a x.1 y.1 u hle.1 hv
  | .sum _ b, x, y, .inr u, hle, hv => by
      simp only [tyLevLeNormB, Bool.and_eq_true] at hle
      exact valLev_leNorm h123 b x.2 y.2 u hle.2 hv

/-- `.nat` and `.list`-length magnitude predicate (`≤ N`). -/
@[expose] def NatLN (N : Nat) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base _, _ | .unit, _ | .bool, _ => True
  | .nat, n => n ≤ N
  | .opt _, none => True
  | .opt t, some a => NatLN N t a
  | .list t, l => l.length ≤ N ∧ ∀ x ∈ l, NatLN N t x
  | .tbl t, m => ∀ i, NatLN N t (m i)
  | .prod a b, v => NatLN N a v.1 ∧ NatLN N b v.2
  | .sum a _, .inl x => NatLN N a x
  | .sum _ b, .inr y => NatLN N b y

@[expose] def EnvLN (N : Nat) : {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | [], .nil => True
  | t :: _, .cons v ρ => NatLN N t v ∧ EnvLN N ρ

theorem natLN_mono {N N' : Nat} (h : N ≤ N') :
    ∀ (t : Ty pqAtomicSig) (v : t.denote), NatLN N t v → NatLN N' t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, hv => le_trans hv h
  | .opt _, none, _ => trivial
  | .opt t, some a, hv => natLN_mono h t a hv
  | .list t, _, hv => ⟨le_trans hv.1 h, fun x hx => natLN_mono h t x (hv.2 x hx)⟩
  | .tbl t, _, hv => fun i => natLN_mono h t _ (hv i)
  | .prod a b, _, hv => ⟨natLN_mono h a _ hv.1, natLN_mono h b _ hv.2⟩
  | .sum a _, .inl x, hv => natLN_mono h a x hv
  | .sum _ b, .inr y, hv => natLN_mono h b y hv

theorem envLN_mono {N N' : Nat} (h : N ≤ N') :
    ∀ {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ), EnvLN N ρ → EnvLN N' ρ
  | [], .nil, _ => trivial
  | t :: _, .cons v ρ, hρ => ⟨natLN_mono h t v hρ.1, envLN_mono h ρ hρ.2⟩

theorem envLN_get {N : Nat} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ρ : Env Γ) (v : Var Γ t),
      EnvLN N ρ → NatLN N t (ρ.get v)
  | _ :: _, _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ ρ, .succ v, h => envLN_get ρ v h.2

/-- Evaluates `TyLev` across each of the 21 `AtomicPureOp`s occurring in `aeadCpa1KeyKindProgH`
(returning `none` if outside the allowed set or exceeding `BLen.okB`). -/
@[expose] def evalOpLev :
    (o : AtomicPureOp) → TyLev (pqAtomicOps.dom o) → Option (TyLev (pqAtomicOps.cod o))
  | .pbytesLit _ v, _ =>
      if v.length ≤ 64 then some (BLen.const v.length) else none
  | .bytesLit _ v, _ =>
      if v.length ≤ 64 then some (BLen.const v.length) else none
  | .pbytesCat _ _, sh =>
      let r := BLen.add sh.1 sh.2
      if r.okB then some r else none
  | .pbytesCons _ _, sh =>
      let r := BLen.add (BLen.const 1) sh
      if r.okB then some r else none
  | .pbytesWiden _ _, sh => if sh.okB then some sh else none
  | .pbytesTakeK _ k, _ =>
      if k.val ≤ 65536 then some (BLen.const k.val) else none
  | .pbytesTake _, sh => if sh.2.okB then some sh.2 else none
  | .pbytesDrop _, sh => if sh.2.okB then some sh.2 else none
  | .pbytesLen _, _ | .bytesLen _, _ => some ()
  | .pbytesEq _ _, _ | .bytesEq _ _, _ | .bytesLtOp _ _, _ => some ()
  | .pbVarint, _ => some (BLen.const 200)
  | .pbytesToBytes _, sh => if sh.okB then some sh else none
  | .bytesToPbytes _, sh => if sh.okB then some sh else none
  | .pu32Lit _, _ | .pu32OfNat, _ | .pu32ToNat, _ | .pu32Eq, _ => some ()
  | .bv256ToPbytes32, _ => some (BLen.const 32)
  | .bv128ToBytes16, _ => some (BLen.const 16)
  | _, _ => none

/-- Abstract `TyLev` evaluator for `Expr pqAtomicOps` (completely independent of `S` and `F`). -/
@[expose] def evalExprLev :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → CtxLev Γ → Expr pqAtomicOps Γ t →
      Option (TyLev t)
  | _, _, ε, .var v => some (ε.get v)
  | _, _, _, .unit | _, _, _, .bool _ | _, _, _, .nat _ => some ()
  | _, .opt u, _, .none => if tyAllowedB u then some (tyLevZero u) else none
  | _, .list u, _, .nil => if tyAllowedB u then some (tyLevZero u) else none
  | _, _, ε, .add a b | _, _, ε, .sub a b | _, _, ε, .lt a b | _, _, ε, .eqN a b
  | _, _, ε, .and a b =>
      match evalExprLev ε a, evalExprLev ε b with
      | some _, some _ => some ()
      | _, _ => none
  | _, _, _, .mulK _ _ => none
  | _, _, ε, .divK _ a | _, _, ε, .modK _ a | _, _, ε, .not a | _, _, ε, .len a =>
      match evalExprLev ε a with
      | some _ => some ()
      | none => none
  | _, _, ε, .pair a b =>
      match evalExprLev ε a, evalExprLev ε b with
      | some sa, some sb => some (sa, sb)
      | _, _ => none
  | _, _, ε, .fst a => Prod.fst <$> evalExprLev ε a
  | _, _, ε, .snd a => Prod.snd <$> evalExprLev ε a
  | _, .sum _ b, ε, .inl a =>
      if tyAllowedB b then (fun sa => (sa, tyLevZero b)) <$> evalExprLev ε a else none
  | _, .sum a _, ε, .inr b =>
      if tyAllowedB a then (fun sb => (tyLevZero a, sb)) <$> evalExprLev ε b else none
  | _, .opt u, ε, .some a => evalExprLev (t := u) ε a
  | _, t, ε, .ite c a b =>
      match evalExprLev ε c, evalExprLev ε a, evalExprLev ε b with
      | some _, some sa, some sb => some (tyLevJoin t sa sb)
      | _, _, _ => none
  | _, t, ε, @Expr.caseOpt _ _ _ u _ c a b =>
      match evalExprLev ε c with
      | some sc =>
          match evalExprLev ε a, evalExprLev (CtxLev.cons (t := u) sc ε) b with
          | some sa, some sb => some (tyLevJoin t sa sb)
          | _, _ => none
      | none => none
  | _, t, ε, .caseSum c a b =>
      match evalExprLev ε c with
      | some (sl, sr) =>
          match evalExprLev (.cons sl ε) a, evalExprLev (.cons sr ε) b with
          | some sa, some sb => some (tyLevJoin t sa sb)
          | _, _ => none
      | none => none
  | _, _, ε, .letE a b =>
      match evalExprLev ε a with
      | some sa => evalExprLev (.cons sa ε) b
      | none => none
  | _, _, ε, .op o a =>
      match evalExprLev ε a with
      | some sa => evalOpLev o sa
      | none => none
  | _, .list u, ε, .cons x l =>
      match evalExprLev ε x, evalExprLev ε l with
      | some sx, some sl => some (tyLevJoin u sx sl)
      | _, _ => none
  | _, _, ε, .take n l =>
      match evalExprLev ε n, evalExprLev ε l with
      | some _, some sl => some sl
      | _, _ => none
  | _, _, _, .appendL _ _ _ => none
  | _, _, ε, @Expr.findB _ _ _ u _ l p =>
      match evalExprLev ε l with
      | some sl =>
          match evalExprLev (CtxLev.cons (t := u) sl ε) p with
          | some _ => some sl
          | none => none
      | none => none
  | _, _, ε, @Expr.anyB _ _ _ u _ l p =>
      match evalExprLev ε l with
      | some sl =>
          match evalExprLev (CtxLev.cons (t := u) sl ε) p with
          | some _ => some ()
          | none => none
      | none => none
  | _, _, ε, @Expr.mapB _ _ _ u v _ l f =>
      match evalExprLev ε l with
      | some sl => evalExprLev (t := v) (CtxLev.cons (t := u) sl ε) f
      | none => none
  | _, _, _, .foldrB _ _ _ _ => none
  | _, .tbl u, ε, .tconst a => evalExprLev (t := u) ε a
  | _, _, ε, .tget m i =>
      match evalExprLev ε m, evalExprLev ε i with
      | some sm, some _ => some sm
      | _, _ => none
  | _, .tbl u, ε, .tset m i a =>
      match evalExprLev ε m, evalExprLev ε i, evalExprLev ε a with
      | some sm, some _, some sa => some (tyLevJoin u sm sa)
      | _, _, _ => none

/-- Option max smart constructor: `omax none y = y` and `omax x none = x` definitionally! -/
@[expose] def omax : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

@[expose] def omaxOk (M : Nat) : Option Nat → Prop
  | none => True
  | some a => a ≤ M

theorem omaxOk_omax {M : Nat} {x y : Option Nat} :
    omaxOk M (omax x y) ↔ omaxOk M x ∧ omaxOk M y := by
  cases x <;> cases y <;> simp [omax, omaxOk]

/-- Collects `.nat n` and static loop-bound constants `K` (collapsing `none` leaves in O(1)). -/
@[expose] def maxConstE : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Option Nat
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => none
  | _, _, .nat n => some n
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .cons a b => omax (maxConstE a) (maxConstE b)
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => omax (some k) (maxConstE a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a => maxConstE a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      omax (maxConstE c) (omax (maxConstE a) (maxConstE b))
  | _, _, .appendL K a b => omax (some K) (omax (maxConstE a) (maxConstE b))
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      omax (some K) (omax (maxConstE l) (maxConstE p))
  | _, _, .foldrB K l z f => omax (some K) (omax (maxConstE l) (omax (maxConstE z) (maxConstE f)))

@[expose] def oMap2 (f : Nat → Nat → Nat) : Option Nat → Option Nat → Option Nat
  | some a, some b => some (f a b)
  | _, _ => none

@[expose] def oMap3 (f : Nat → Nat → Nat → Nat) :
    Option Nat → Option Nat → Option Nat → Option Nat
  | some a, some b, some c => some (f a b c)
  | _, _, _ => none

private theorem oMap2_eq_some {f : Nat → Nat → Nat} {x y : Option Nat} {d : Nat}
    (h : oMap2 f x y = some d) : ∃ a b, x = some a ∧ y = some b ∧ d = f a b := by
  cases x <;> cases y <;> cases h; exact ⟨_, _, rfl, rfl, rfl⟩

private theorem oMap3_eq_some {f : Nat → Nat → Nat → Nat} {x y z : Option Nat} {d : Nat}
    (h : oMap3 f x y z = some d) :
    ∃ a b c, x = some a ∧ y = some b ∧ z = some c ∧ d = f a b c := by
  cases x <;> cases y <;> cases z <;> cases h; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

@[expose] def isLitOne {Γ : List (Ty pqAtomicSig)} : Expr pqAtomicOps Γ .nat → Bool
  | .nat 1 => true
  | _ => false

private theorem isLitOne_eq_true {Γ : List (Ty pqAtomicSig)} {b : Expr pqAtomicOps Γ .nat}
    (h : isLitOne b = true) : b = .nat 1 := by
  unfold isLitOne at h; split at h <;> first | rfl | cases h

/-- Parameter-free `NatLN` growth bound of an `Expr` (independent of `S` and `F`). -/
@[expose] def exprGrow : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Option Nat
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil | _, _, .nat _ => some 0
  | _, _, .add a b => if isLitOne b then oMap2 (· + ·) (exprGrow a) (some 1) else none
  | _, _, .mulK _ _ | _, _, .appendL _ _ _ | _, _, .foldrB _ _ _ _ => none
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b =>
      oMap2 max (exprGrow a) (exprGrow b)
  | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a
  | _, _, .op _ a => exprGrow a
  | _, _, .ite c a b | _, _, .tset c a b =>
      oMap3 (fun dc da db => max dc (max da db)) (exprGrow c) (exprGrow a) (exprGrow b)
  | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      oMap3 (fun dc da db => dc + max da db) (exprGrow c) (exprGrow a) (exprGrow b)
  | _, _, .letE a b => oMap2 (· + ·) (exprGrow a) (exprGrow b)
  | _, _, .cons x l => oMap2 (fun dx dl => max dx dl + 1) (exprGrow x) (exprGrow l)
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      oMap2 (· + ·) (exprGrow l) (exprGrow p)

/-- Per-tag answer byte-leaf ceiling under `auAuthPrimCapG authAnsCap` (`spqrSendCap = 932068`) or
`auCpaTightCapG` (`spqrSendCap = 33334`). -/
@[expose] def queryOutLev (spqrSendCap : Nat) (g : AuthPTag) : TyLev (pqAuthPrimIface.cod g) :=
  let cap := match g with
    | .inr (.spqrInitSend _ _) => spqrSendCap
    | .inr (.spqrInitRecv _ _) | .inr (.aeadEnc _ _ _) | .inr (.aeadDec _ _ _) => 932068
    | .inl .kemKeyGen | .inl .kemEncaps => 29127
    | _ => 14563
  tyLevConst (BLen.const cap) (pqAuthPrimIface.cod g)

/-- Checks both `AuthPTagArgLen (2000000 + 2 * L4)` (always) and the AEAD half `AuCpaAeadDom`
(when `tight = true` and `L4 ≤ 131072`; `.spqrInitSend` / `.spqrInitRecv` come from
`AuthCpaDomShort`'s `AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)`). -/
@[expose] def AuCpaAeadDom : (g : AuthPTag) → (pqAuthPrimIface.dom g).denote → Prop
  | .inr (.aeadEnc _ _ _), (k, ad, pt) =>
      k.1.length ≤ 14563 ∧ k.2.1.length ≤ 14563 ∧ k.2.2.length ≤ 14563 ∧
      ad.length ≤ 200000 ∧ pt.length ≤ 131072
  | .inr (.aeadDec _ _ _), (k, ad, ct) =>
      k.1.length ≤ 14563 ∧ k.2.1.length ≤ 14563 ∧ k.2.2.length ≤ 14563 ∧
      ad.length ≤ 200000 ∧ ct.length ≤ 131072
  | _, _ => True

@[expose] def checkQueryLev (tight : Bool) :
    (g : AuthPTag) → TyLev (pqAuthPrimIface.dom g) → Bool
  | .inl (.sigSign _), sh =>
      let b := sh.2.1.normL4
      decide (b.c ≤ 2000000 ∧ b.k4 ≤ 2 ∧ b.k5 = 0)
  | .inl (.sigVerify _), sh =>
      let b := sh.2.1.normL4
      decide (b.c ≤ 2000000 ∧ b.k4 ≤ 2 ∧ b.k5 = 0)
  | .inl (.hkdfDerive96 _), sh =>
      let b := sh.normL4
      decide (b.c ≤ 2000000 ∧ b.k4 ≤ 2 ∧ b.k5 = 0)
  | .inr (.spqrInitRecv _ _), sh =>
      let bm := sh.2.normL4
      decide (bm.c ≤ 2000000 ∧ bm.k4 ≤ 2 ∧ bm.k5 = 0)
  | .inr (.deriveMsgKeys _), sh =>
      let bs := sh.2.normL4
      decide (bs.c ≤ 2000000 ∧ bs.k4 ≤ 2 ∧ bs.k5 = 0)
  | .inr (.aeadEnc _ _ _), sh =>
      let ba := sh.2.1.normL4
      let bp := sh.2.2.normL4
      decide (ba.c ≤ 2000000 ∧ ba.k4 ≤ 2 ∧ ba.k5 = 0 ∧
              bp.c ≤ 2000000 ∧ bp.k4 ≤ 2 ∧ bp.k5 = 0) &&
      (!tight || (BLen.leNormB sh.1.1 (BLen.const 14563) &&
        BLen.leNormB sh.1.2.1 (BLen.const 14563) &&
        BLen.leNormB sh.1.2.2 (BLen.const 14563) &&
        BLen.leNormB sh.2.1 ⟨68928, 0, 0, 0, 1, 0⟩ &&
        BLen.leNormB sh.2.2 ⟨0, 0, 0, 0, 1, 0⟩))
  | .inr (.aeadDec _ _ _), sh =>
      let ba := sh.2.1.normL4
      let bc := sh.2.2.normL4
      decide (ba.c ≤ 2000000 ∧ ba.k4 ≤ 2 ∧ ba.k5 = 0 ∧
              bc.c ≤ 2000000 ∧ bc.k4 ≤ 2 ∧ bc.k5 = 0) &&
      (!tight || (BLen.leNormB sh.1.1 (BLen.const 14563) &&
        BLen.leNormB sh.1.2.1 (BLen.const 14563) &&
        BLen.leNormB sh.1.2.2 (BLen.const 14563) &&
        BLen.leNormB sh.2.1 ⟨68928, 0, 0, 0, 1, 0⟩ &&
        BLen.leNormB sh.2.2 ⟨0, 0, 0, 0, 1, 0⟩))
  | _, _ => true

/-- Abstract `TyLev` evaluator for `Comp pqAtomicOps pqAuthPrimIface` (independent of `S` and `F`,
with 2-step Kleene fixed-point checking on `.iter` and `.foldM`). -/
@[expose] def evalCompLev (spqrSendCap : Nat) (tight : Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → CtxLev Γ →
      Comp pqAtomicOps pqAuthPrimIface Γ t → Option (TyLev t)
  | _, _, ε, .ret e => evalExprLev ε e
  | _, _, ε, .bind c k =>
      match evalCompLev spqrSendCap tight ε c with
      | some sc => evalCompLev spqrSendCap tight (.cons sc ε) k
      | none => none
  | _, t, ε, .ite b c d =>
      match evalExprLev ε b, evalCompLev spqrSendCap tight ε c, evalCompLev spqrSendCap tight ε d with
      | some _, some sc, some sd => some (tyLevJoin t sc sd)
      | _, _, _ => none
  | _, t, ε, .caseOpt (t := u) e n s =>
      match evalExprLev ε e with
      | some se =>
          match evalCompLev spqrSendCap tight ε n,
                evalCompLev spqrSendCap tight (CtxLev.cons (t := u) se ε) s with
          | some sn, some ss => some (tyLevJoin t sn ss)
          | _, _ => none
      | none => none
  | _, t, ε, .caseSum e l r =>
      match evalExprLev ε e with
      | some (sl, sr) =>
          match evalCompLev spqrSendCap tight (.cons sl ε) l,
                evalCompLev spqrSendCap tight (.cons sr ε) r with
          | some sa, some sb => some (tyLevJoin t sa sb)
          | _, _ => none
      | none => none
  | _, _, ε, .sample tag e =>
      match evalExprLev ε e with
      | some _ =>
          match tag with
          | .bool => some ()
          | .index _ => some ()
          | .base .bv256 => some ()
          | .base .bv128 => some ()
          | _ => none
      | none => none
  | _, _, ε, .query g e =>
      match evalExprLev ε e with
      | some se =>
          if checkQueryLev tight g se && decide (spqrSendCap ≤ 1000000) then
            some (queryOutLev spqrSendCap g)
          else none
      | none => none
  | _, t, ε, .iter _ e body =>
      match evalExprLev ε e with
      | some s0 =>
          match evalCompLev spqrSendCap tight (.cons s0 ε) body with
          | some b0 =>
              let s1 := tyLevJoin t s0 b0
              match evalCompLev spqrSendCap tight (.cons s1 ε) body with
              | some b1 => if tyLevLeNormB t b1 s1 then some s1 else none
              | none => none
          | none => none
      | none => none
  | _, _, ε, .findM (t := u) _ l p =>
      match evalExprLev ε l with
      | some sl =>
          match evalCompLev spqrSendCap tight (CtxLev.cons (t := u) sl ε) p with
          | some _ => some sl
          | none => none
      | none => none
  | _, _, ε, .anyM (t := u) _ l p =>
      match evalExprLev ε l with
      | some sl =>
          match evalCompLev spqrSendCap tight (CtxLev.cons (t := u) sl ε) p with
          | some _ => some ()
          | none => none
      | none => none
  | _, _, _, .mapM _ _ _ => none
  | _, _, _, .consumeFirstM _ _ _ _ => none
  | _, t, ε, .foldM (t := u) _ l z f =>
      match evalExprLev ε l, evalExprLev ε z with
      | some sl, some s0 =>
          match evalCompLev spqrSendCap tight (CtxLev.cons (t := u) sl (.cons s0 ε)) f with
          | some b0 =>
              let s1 := tyLevJoin t s0 b0
              match evalCompLev spqrSendCap tight (CtxLev.cons (t := u) sl (.cons s1 ε)) f with
              | some b1 => if tyLevLeNormB t b1 s1 then some s1 else none
              | none => none
          | none => none
      | _, _ => none

/-- Collects static constants across `Comp` (excluding `.iter`/`.foldM` counts, which `maxIterC`
tracks separately). -/
@[expose] def maxConstC : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthPrimIface Γ t → Option Nat
  | _, _, .ret e => maxConstE e
  | _, _, .bind c k => omax (maxConstC c) (maxConstC k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      omax (maxConstE b) (omax (maxConstC c) (maxConstC d))
  | _, _, .sample tag e =>
      match tag with
      | .index M => omax (some M) (maxConstE e)
      | _ => maxConstE e
  | _, _, .query _ e => maxConstE e
  | _, _, .iter K e body => omax (some K) (omax (maxConstE e) (maxConstC body))
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
      omax (some K) (omax (maxConstE l) (maxConstC p))
  | _, _, .consumeFirstM K l p mk =>
      omax (some K) (omax (maxConstE l) (omax (maxConstC p) (maxConstE mk)))
  | _, _, .foldM K l z f =>
      omax (some K) (omax (maxConstE l) (omax (maxConstE z) (maxConstC f)))

/-- Collects `.iter K` and `.foldM K` loop bounds (`≤ 400` across `aeadCpa1KeyKindProgH`). -/
@[expose] def maxIterC : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthPrimIface Γ t → Option Nat
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => none
  | _, _, .bind c k => omax (maxIterC c) (maxIterC k)
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      omax (maxIterC c) (maxIterC d)
  | _, _, .iter K _ body => omax (some K) (maxIterC body)
  | _, _, .findM _ _ p | _, _, .anyM _ _ p | _, _, .mapM _ _ p | _, _, .consumeFirstM _ _ p _ =>
      maxIterC p
  | _, _, .foldM K _ _ f => omax (some K) (maxIterC f)

/-- Parameter-free `NatLN` growth bound of a `Comp` (with `hCap` bounding `.iter`/`.foldM`). -/
@[expose] def compGrow (hCap : Nat) : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthPrimIface Γ t → Option Nat
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprGrow e
  | _, _, .bind c k => oMap2 (· + ·) (compGrow hCap c) (compGrow hCap k)
  | _, _, .ite b c d =>
      oMap3 (fun db dc dd => max db (max dc dd)) (exprGrow b) (compGrow hCap c) (compGrow hCap d)
  | _, _, .caseOpt e n s | _, _, .caseSum e n s =>
      oMap3 (fun de dn ds => de + max dn ds) (exprGrow e) (compGrow hCap n) (compGrow hCap s)
  | _, _, .iter _ e body =>
      oMap2 (fun de db => de + hCap * db) (exprGrow e) (compGrow hCap body)
  | _, _, .findM _ l p | _, _, .anyM _ l p =>
      oMap2 (· + ·) (exprGrow l) (compGrow hCap p)
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ => none
  | _, _, .foldM _ l z f =>
      oMap3 (fun dl dz df => max dl dz + hCap * df) (exprGrow l) (exprGrow z) (compGrow hCap f)

/-! ### §1b. Soundness of `evalExprLev`, `exprGrow`, `evalCompLev`, and `compGrow` -/

section Soundness

private theorem bits_le_192_of_lt {n : Nat} (hn : n < 2 ^ 192) : bits n ≤ 192 := by
  unfold bits
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · decide
  · have hlog := Nat.log_lt_of_lt_pow (by omega) hn
    omega

theorem valFitsW_of_lev_ln {w L1 L2 L3 L4 L5 L N : Nat}
    (hw64 : 64 ≤ w)
    (h123 : L1 + L2 + L3 ≤ L4) (h4 : L4 ≤ L) (h5 : L5 ≤ L)
    (hByteFit : Fits w (9 * (3000000 + 32 * L) + 1))
    (hNatFit : Fits w N) :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) (v : t.denote),
      tyAllowedB t = true → tyLevOkB t sh = true →
      ValLev L1 L2 L3 L4 L5 t sh v → NatLN N t v → ValFitsW w sEnc t v
  | .base b, sh, v, hall, hok, hlev, _ => by
      have hpow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
      cases b with
      | pbytes m =>
          have hb := BLen.eval_le_max h123 h4 h5 hok
          have hv : v.length ≤ 3000000 + 32 * L := le_trans hlev hb
          show Fits w (@sEnc pqAtomicSig _ (.pbytes m) v).length
          rw [sEnc_pbytes_length]
          exact fits_mono (by omega) hByteFit
      | bytes m =>
          have hb := BLen.eval_le_max h123 h4 h5 hok
          have hv : v.length ≤ 3000000 + 32 * L := le_trans hlev hb
          show Fits w (@sEnc pqAtomicSig _ (.bytes m) v).length
          rw [sEnc_bytes_length]
          exact fits_mono (by omega) hByteFit
      | pu32 =>
          show Fits w (@sEnc pqAtomicSig _ .pu32 v).length
          rw [sEnc_pu32_length]; exact lt_of_lt_of_le (by decide : 32 < 2 ^ 64) hpow64
      | bv128 =>
          change (BitCodec.encode (α := BitVec 128) v).length < 2 ^ w
          rw [encode_bitVec_length]; exact lt_of_lt_of_le (by decide : 128 < 2 ^ 64) hpow64
      | bv256 =>
          change (BitCodec.encode (α := BitVec 256) v).length < 2 ^ w
          rw [encode_bitVec_length]; exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) hpow64
      | _ => simp [tyAllowedB, BaseAllowed] at hall
  | .unit, _, _, _, _, _, _ | .bool, _, _, _, _, _, _ => trivial
  | .nat, _, v, _, _, _, hln => fits_mono hln hNatFit
  | .opt _, _, none, _, _, _, _ => trivial
  | .opt t, sh, some a, hall, hok, hlev, hln =>
      valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit hNatFit t sh a hall hok hlev hln
  | .list t, sh, l, hall, hok, hlev, hln =>
      ⟨fits_mono hln.1 hNatFit,
       fun x hx => valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit hNatFit t sh x hall hok
         (hlev x hx) (hln.2 x hx)⟩
  | .tbl t, sh, m, hall, hok, hlev, hln =>
      fun i _ => valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit hNatFit t sh (m i) hall hok
        (hlev i) (hln i)
  | .prod a b, sh, v, hall, hok, hlev, hln => by
      simp only [tyAllowedB, tyLevOkB, Bool.and_eq_true] at hall hok
      exact ⟨valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit hNatFit a sh.1 v.1 hall.1 hok.1 hlev.1 hln.1,
        valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit hNatFit b sh.2 v.2 hall.2 hok.2 hlev.2 hln.2⟩
  | .sum a b, sh, .inl x, hall, hok, hlev, hln => by
      simp only [tyAllowedB, tyLevOkB, Bool.and_eq_true] at hall hok
      exact valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit hNatFit a sh.1 x hall.1 hok.1 hlev hln
  | .sum a b, sh, .inr y, hall, hok, hlev, hln => by
      simp only [tyAllowedB, tyLevOkB, Bool.and_eq_true] at hall hok
      exact valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit hNatFit b sh.2 y hall.2 hok.2 hlev hln

private theorem ctxLev_get_okB :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ε : CtxLev Γ) (v : Var Γ t),
      ε.okB = true → tyAllowedB t = true ∧ tyLevOkB t (ε.get v) = true
  | _ :: _, _, .cons _ _, .zero, h => by
      simp only [CtxLev.okB, Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2⟩
  | _ :: _, _, .cons _ ε, .succ v, h => by
      simp only [CtxLev.okB, Bool.and_eq_true] at h; exact ctxLev_get_okB ε v h.2

private theorem evalOpLev_sound {w L1 L2 L3 L4 L5 L N : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h123 : L1 + L2 + L3 ≤ L4) (h4 : L4 ≤ L) (h5 : L5 ≤ L)
    (hBMaxN : 3000000 + 32 * L ≤ N) (h2pow32N : 2 ^ 32 ≤ N)
    (hByteFit : Fits w (9 * (3000000 + 32 * L) + 1))
    (hOpFit : Fits w (opFitsK * w * (3000000 + 32 * L + 30)))
    (hNatFit : Fits w N)
    (o : AtomicPureOp) (sa : TyLev (pqAtomicOps.dom o)) (so : TyLev (pqAtomicOps.cod o))
    (ho : evalOpLev o sa = some so)
    (x : (pqAtomicOps.dom o).denote)
    (ha_ok : tyLevOkB (pqAtomicOps.dom o) sa = true)
    (hx_lev : ValLev L1 L2 L3 L4 L5 (pqAtomicOps.dom o) sa x)
    (hx_ln : NatLN N (pqAtomicOps.dom o) x) :
    tyAllowedB (pqAtomicOps.cod o) = true ∧
    tyLevOkB (pqAtomicOps.cod o) so = true ∧
    ValLev L1 L2 L3 L4 L5 (pqAtomicOps.cod o) so (pqAtomicOps.eval o x) ∧
    NatLN N (pqAtomicOps.cod o) (pqAtomicOps.eval o x) ∧
    ValFitsW w sEnc (pqAtomicOps.cod o) (pqAtomicOps.eval o x) ∧
    Fits w (opFitsK * w * (pqAtomicOps.ioW o x + 1)) := by
  have hN192 : N < 2 ^ 192 := lt_of_lt_of_le hNatFit (Nat.pow_le_pow_right (by decide) hw192)
  have hio : ∀ (o' : AtomicPureOp) (x' : (pqAtomicOps.dom o').denote),
      pqAtomicOps.ioW o' x' + 1 ≤ 3000000 + 32 * L + 30 →
      Fits w (opFitsK * w * (pqAtomicOps.ioW o' x' + 1)) :=
    fun _ _ h => fits_mono (Nat.mul_le_mul_left (opFitsK * w) h) hOpFit
  have hVF := valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit hNatFit
  have hBL : ∀ b : BLen, b.okB = true → b.eval L1 L2 L3 L4 L5 ≤ 3000000 + 32 * L :=
    fun _ h => BLen.eval_le_max h123 h4 h5 h
  have hConstOk : ∀ c, c ≤ 65536 → (BLen.const c).okB = true := fun c hc => by
    dsimp only [BLen.okB, BLen.const]; rw [decide_eq_true_iff]; omega
  cases o <;> dsimp only [evalOpLev] at ho
  case pbytesLit m v =>
    split_ifs at ho with hv; cases ho
    have hok := hConstOk v.length (le_trans hv (by omega))
    have hval : v.length ≤ (BLen.const v.length).eval L1 L2 L3 L4 L5 := by
      simp [BLen.const, BLen.eval]
    refine ⟨rfl, hok, hval, trivial, hVF (PB m) (BLen.const v.length) v rfl hok hval trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval]; omega
  case bytesLit m v =>
    split_ifs at ho with hv; cases ho
    have hok := hConstOk v.length (le_trans hv (by omega))
    have hval : v.length ≤ (BLen.const v.length).eval L1 L2 L3 L4 L5 := by
      simp [BLen.const, BLen.eval]
    refine ⟨rfl, hok, hval, trivial, hVF (B m) (BLen.const v.length) v rfl hok hval trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval]; omega
  case pbytesCat m1 m2 =>
    split_ifs at ho with hok; cases ho
    simp only [tyLevOkB, baseLevOkB, Bool.and_eq_true] at ha_ok
    have hb1 := le_trans hx_lev.1 (hBL _ ha_ok.1); have hb2 := le_trans hx_lev.2 (hBL _ ha_ok.2)
    have hval : ValLev L1 L2 L3 L4 L5 (PB (m1 + m2)) (sa.1.add sa.2) (x.1 ++ x.2) := by
      show (x.1 ++ x.2).length ≤ (sa.1.add sa.2).eval L1 L2 L3 L4 L5
      rw [List.length_append, BLen.eval_add]; exact Nat.add_le_add hx_lev.1 hx_lev.2
    have hbOut := le_trans hval (hBL _ hok)
    refine ⟨rfl, hok, hval, trivial, hVF _ _ _ rfl hok hval trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval]; omega
  case pbytesCons b0 m =>
    split_ifs at ho with hok; cases ho
    have hb1 := le_trans hx_lev (hBL _ ha_ok)
    have hval : ValLev L1 L2 L3 L4 L5 (PB (m + 1)) ((BLen.const 1).add sa) (b0 :: x) := by
      show (b0 :: x).length ≤ ((BLen.const 1).add sa).eval L1 L2 L3 L4 L5
      rw [List.length_cons, BLen.eval_add]
      have h1 : (BLen.const 1).eval L1 L2 L3 L4 L5 = 1 := by simp [BLen.const, BLen.eval]
      have : x.length ≤ sa.eval L1 L2 L3 L4 L5 := hx_lev; omega
    refine ⟨rfl, hok, hval, trivial, hVF _ _ _ rfl hok hval trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval, List.length_cons]; omega
  case pbytesWiden m d =>
    split_ifs at ho with hok; cases ho
    have hb1 := le_trans hx_lev (hBL _ hok)
    refine ⟨rfl, hok, hx_lev, trivial, hVF _ _ _ rfl hok hx_lev trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval]; omega
  case pbytesTakeK m k =>
    split_ifs at ho with hk; cases ho
    have hb1 := le_trans hx_lev (hBL _ ha_ok)
    have hok := hConstOk k.val hk
    have hval : ValLev L1 L2 L3 L4 L5 (PB k) (BLen.const k.val) (x.take k) := by
      show (x.take k).length ≤ _; simp only [BLen.const, BLen.eval]
      exact le_trans (List.length_take_le _ _) (by omega)
    have ht : (x.take k).length ≤ 65536 := le_trans (List.length_take_le _ _) hk
    refine ⟨rfl, hok, hval, trivial, hVF _ _ _ rfl hok hval trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval]; omega
  case pbytesTake m =>
    split_ifs at ho with hok; cases ho
    have hb2 := le_trans hx_lev.2 (hBL _ hok)
    have hn192 := bits_le_192_of_lt (lt_of_le_of_lt hx_ln.1 hN192)
    have hval : ValLev L1 L2 L3 L4 L5 (PB m) sa.2 (x.2.take x.1) :=
      le_trans (List.length_take_le' x.1 x.2) hx_lev.2
    have ht := List.length_take_le' x.1 x.2
    refine ⟨rfl, hok, hval, trivial, hVF _ _ _ rfl hok hval trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval]; omega
  case pbytesDrop m =>
    split_ifs at ho with hok; cases ho
    have hb2 := le_trans hx_lev.2 (hBL _ hok)
    have hn192 := bits_le_192_of_lt (lt_of_le_of_lt hx_ln.1 hN192)
    have hval : ValLev L1 L2 L3 L4 L5 (PB m) sa.2 (x.2.drop x.1) := by
      show (x.2.drop x.1).length ≤ _; rw [List.length_drop]; exact le_trans (Nat.sub_le _ _) hx_lev.2
    refine ⟨rfl, hok, hval, trivial, hVF _ _ _ rfl hok hval trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval, List.length_drop]; omega
  case pbytesLen m | bytesLen m =>
    cases ho
    have hb1 := le_trans hx_lev (hBL _ ha_ok)
    have hln : x.length ≤ N := le_trans hb1 hBMaxN
    have hn192 := bits_le_192_of_lt (lt_of_le_of_lt hln hN192)
    refine ⟨rfl, rfl, trivial, hln, fits_mono hln hNatFit, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval]; omega
  case pbytesEq m1 m2 | bytesEq m1 m2 | bytesLtOp m1 m2 =>
    cases ho
    simp only [tyLevOkB, baseLevOkB, Bool.and_eq_true] at ha_ok
    have hb1 := le_trans hx_lev.1 (hBL _ ha_ok.1); have hb2 := le_trans hx_lev.2 (hBL _ ha_ok.2)
    refine ⟨rfl, rfl, trivial, trivial, trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io]; omega
  case pbVarint =>
    cases ho
    have hn192 := bits_le_192_of_lt (lt_of_le_of_lt hx_ln hN192)
    have hvlen : (_root_.SignalPqxdh.pbVarint x).length ≤ 200 :=
      le_trans (pbVarint_length_le_bits x) (by omega)
    have hok : (BLen.const 200).okB = true := by decide
    have hval : ValLev L1 L2 L3 L4 L5 (PB 10) (BLen.const 200) (_root_.SignalPqxdh.pbVarint x) := by
      show (_root_.SignalPqxdh.pbVarint x).length ≤ _; simpa [BLen.const, BLen.eval] using hvlen
    refine ⟨rfl, hok, hval, trivial, hVF _ _ _ rfl hok hval trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval]; omega
  case pbytesToBytes m =>
    split_ifs at ho with hok; cases ho
    have hb1 := le_trans hx_lev (hBL _ hok)
    have hval : (CryptoVerification.E2E.ofU8 x).length ≤ sa.eval L1 L2 L3 L4 L5 := by
      dsimp only [ValLev] at hx_lev; simpa [CryptoVerification.E2E.ofU8] using hx_lev
    refine ⟨rfl, hok, hval, trivial, hVF (B m) sa _ rfl hok hval trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval, CryptoVerification.E2E.ofU8,
      List.length_map]; omega
  case bytesToPbytes m =>
    split_ifs at ho with hok; cases ho
    have hb1 := le_trans hx_lev (hBL _ hok)
    have hval : (CryptoVerification.E2E.toU8 x).length ≤ sa.eval L1 L2 L3 L4 L5 := by
      dsimp only [ValLev] at hx_lev; simpa [CryptoVerification.E2E.toU8] using hx_lev
    refine ⟨rfl, hok, hval, trivial, hVF (PB m) sa _ rfl hok hval trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval, CryptoVerification.E2E.toU8,
      List.length_map]; omega
  case pu32Lit k =>
    cases ho
    refine ⟨rfl, rfl, trivial, trivial, hVF (.base .pu32) () _ rfl rfl trivial trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io]; omega
  case pu32OfNat =>
    cases ho
    have hn192 := bits_le_192_of_lt (lt_of_le_of_lt hx_ln hN192)
    refine ⟨rfl, rfl, trivial, trivial, hVF (.base .pu32) () _ rfl rfl trivial trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io]; omega
  case pu32ToNat =>
    cases ho
    have hln : x.toNat ≤ N := le_trans (Nat.le_of_lt x.toBitVec.isLt) h2pow32N
    have hn192 := bits_le_192_of_lt (lt_of_le_of_lt hln hN192)
    refine ⟨rfl, rfl, trivial, hln, fits_mono hln hNatFit, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval]; omega
  case pu32Eq =>
    cases ho
    refine ⟨rfl, rfl, trivial, trivial, trivial, hio _ x ?_⟩
    simp only [Ops.ioW, Ty.io, AtomicSort.io]; omega
  case bv256ToPbytes32 =>
    cases ho
    have hval : (_root_.SignalPqxdh.word256ToBytes x).length ≤ (BLen.const 32).eval L1 L2 L3 L4 L5 := by
      simp [_root_.SignalPqxdh.word256ToBytes, BLen.const, BLen.eval]
    refine ⟨rfl, by decide, hval, trivial, hVF (PB 32) (BLen.const 32) _ rfl (by decide) hval trivial, hio _ x ?_⟩
    simp [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval, _root_.SignalPqxdh.word256ToBytes]
  case bv128ToBytes16 =>
    cases ho
    have hval : (_root_.ReductionDsl.toLEBytes 16 x).length ≤ (BLen.const 16).eval L1 L2 L3 L4 L5 := by
      simp [_root_.ReductionDsl.toLEBytes, BLen.const, BLen.eval]
    refine ⟨rfl, by decide, hval, trivial, hVF (B 16) (BLen.const 16) _ rfl (by decide) hval trivial, hio _ x ?_⟩
    simp [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval, _root_.ReductionDsl.toLEBytes]
  all_goals cases ho

private theorem evalOpLev_okB (o : AtomicPureOp) (sa : TyLev (pqAtomicOps.dom o))
    (so : TyLev (pqAtomicOps.cod o)) (ho : evalOpLev o sa = some so) :
    tyAllowedB (pqAtomicOps.cod o) = true ∧ tyLevOkB (pqAtomicOps.cod o) so = true := by
  cases o <;> dsimp only [evalOpLev] at ho
  all_goals
    try split_ifs at ho with h
    cases ho <;>
    first
      | exact ⟨rfl, h⟩
      | (refine ⟨rfl, ?_⟩; dsimp only [tyLevOkB, baseLevOkB, BLen.okB, BLen.const];
         rw [decide_eq_true_iff]; omega)
      | exact ⟨rfl, rfl⟩

theorem ctxLev_cons_okB {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (s : TyLev t) (ε : CtxLev Γ)
    (ht : tyAllowedB t = true) (hs : tyLevOkB t s = true) (hε : ε.okB = true) :
    (CtxLev.cons (t := t) s ε).okB = true := by
  simp only [CtxLev.okB, ht, hs, hε, Bool.and_self]

local macro "opt_some" h:ident r:ident x:ident e:term : tactic =>
  `(tactic| (
    obtain ⟨$x, $r⟩ : ∃ y, $e = some y := by
      cases h0 : $e
      · simp [h0] at $h:ident
      · exact ⟨_, rfl⟩
    rw [$r:term] at $h:ident
    try dsimp only at $h:ident))

private theorem evalExprLev_okB :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (ε : CtxLev Γ) (sh : TyLev t),
      ε.okB = true → evalExprLev ε e = some sh →
      tyAllowedB t = true ∧ tyLevOkB t sh = true := by
  intro Γ t e
  induction e with
  | var v => intro ε sh hε he; cases he; exact ctxLev_get_okB ε v hε
  | unit | bool _ | nat _ | add _ _ | sub _ _ | lt _ _ | eqN _ _ | and _ _
  | divK _ _ | modK _ _ | not _ | len _ | anyB _ _ _ => intro _ _ _ _; exact ⟨rfl, rfl⟩
  | mulK _ _ | appendL _ _ _ | foldrB _ _ _ _ => intro _ _ _ he; cases he
  | none | nil =>
      intro _ sh _ he; dsimp only [evalExprLev] at he; split_ifs at he with hall
      cases he; exact ⟨hall, tyLevZero_okB _⟩
  | pair a b iha ihb =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he ha sa (evalExprLev ε a); opt_some he hb sb (evalExprLev ε b); cases he
      have ra := iha ε sa hε ha; have rb := ihb ε sb hε hb
      exact ⟨by simp [tyAllowedB, ra.1, rb.1], by simp [tyLevOkB, ra.2, rb.2]⟩
  | fst a iha =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he ha sa (evalExprLev ε a); dsimp only [Functor.map] at he; cases he
      have ⟨h1, h2⟩ := iha ε sa hε ha; simp only [tyAllowedB, tyLevOkB, Bool.and_eq_true] at h1 h2
      exact ⟨h1.1, h2.1⟩
  | snd a iha =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he ha sa (evalExprLev ε a); dsimp only [Functor.map] at he; cases he
      have ⟨h1, h2⟩ := iha ε sa hε ha; simp only [tyAllowedB, tyLevOkB, Bool.and_eq_true] at h1 h2
      exact ⟨h1.2, h2.2⟩
  | @inl _ tl tr a iha =>
      intro ε sh hε he; dsimp only [evalExprLev] at he; split_ifs at he with htr
      opt_some he ha sa (evalExprLev ε a); dsimp only [Functor.map] at he; cases he
      have ra := iha ε sa hε ha
      exact ⟨by simp [tyAllowedB, ra.1, htr], by simp [tyLevOkB, ra.2, tyLevZero_okB tr]⟩
  | @inr _ tl tr b ihb =>
      intro ε sh hε he; dsimp only [evalExprLev] at he; split_ifs at he with htl
      opt_some he hb sb (evalExprLev ε b); dsimp only [Functor.map] at he; cases he
      have rb := ihb ε sb hε hb
      exact ⟨by simp [tyAllowedB, htl, rb.1], by simp [tyLevOkB, tyLevZero_okB tl, rb.2]⟩
  | some a iha | tconst a iha => intro ε sh hε he; exact iha ε sh hε he
  | ite c a b _ iha ihb =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he hc sc (evalExprLev ε c); opt_some he ha sa (evalExprLev ε a)
      opt_some he hb sb (evalExprLev ε b); cases he
      have ra := iha ε sa hε ha; have rb := ihb ε sb hε hb
      exact ⟨ra.1, tyLevJoin_okB _ sa sb ra.2 rb.2⟩
  | @caseOpt _ ta tu c a b ihc iha ihb =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he hc sc (evalExprLev ε c); opt_some he ha sa (evalExprLev ε a)
      opt_some he hb sb (evalExprLev (CtxLev.cons (t := ta) sc ε) b); cases he
      have rc := ihc ε sc hε hc; have hε' := ctxLev_cons_okB sc ε rc.1 rc.2 hε
      have ra := iha ε sa hε ha; have rb := ihb _ sb hε' hb
      exact ⟨ra.1, tyLevJoin_okB tu sa sb ra.2 rb.2⟩
  | @caseSum _ tl tr tu c a b ihc iha ihb =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he hc sc (evalExprLev ε c); rcases sc with ⟨sl, sr⟩
      opt_some he ha sa (evalExprLev (.cons sl ε) a); opt_some he hb sb (evalExprLev (.cons sr ε) b)
      cases he
      have ⟨h1, h2⟩ := ihc ε (sl, sr) hε hc
      simp only [tyAllowedB, tyLevOkB, Bool.and_eq_true] at h1 h2
      have ra := iha _ sa (ctxLev_cons_okB sl ε h1.1 h2.1 hε) ha
      have rb := ihb _ sb (ctxLev_cons_okB sr ε h1.2 h2.2 hε) hb
      exact ⟨ra.1, tyLevJoin_okB tu sa sb ra.2 rb.2⟩
  | @letE _ ta _ a b iha ihb =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he ha sa (evalExprLev ε a)
      have ra := iha ε sa hε ha; exact ihb (.cons sa ε) sh (ctxLev_cons_okB sa ε ra.1 ra.2 hε) he
  | op o a _ =>
      intro ε sh _ he; dsimp only [evalExprLev] at he
      opt_some he ha sa (evalExprLev ε a); exact evalOpLev_okB o sa sh he
  | cons x l ihx ihl =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he hx sx (evalExprLev ε x); opt_some he hl sl (evalExprLev ε l); cases he
      have rx := ihx ε sx hε hx; have rl := ihl ε sl hε hl
      exact ⟨rl.1, tyLevJoin_okB _ sx sl rx.2 rl.2⟩
  | take n l _ ihl | tget l n ihl _ =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he hn sn (evalExprLev ε n); opt_some he hl sl (evalExprLev ε l)
      have h_eq := Option.some.inj he; subst sh; exact ihl ε sl hε hl
  | @findB _ ta _ l p ihl _ =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he hl sl (evalExprLev ε l); opt_some he hp sp (evalExprLev (CtxLev.cons (t := ta) sl ε) p)
      have h_eq := Option.some.inj he; subst sh; exact ihl ε sl hε hl
  | @mapB _ ta _ _ l f ihl ihf =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he hl sl (evalExprLev ε l)
      have rl := ihl ε sl hε hl; exact ihf _ sh (ctxLev_cons_okB sl ε rl.1 rl.2 hε) he
  | tset m i a ihm _ iha =>
      intro ε sh hε he; dsimp only [evalExprLev] at he
      opt_some he hm sm (evalExprLev ε m); opt_some he hi si (evalExprLev ε i)
      opt_some he ha sa (evalExprLev ε a); cases he
      have rm := ihm ε sm hε hm; have ra := iha ε sa hε ha
      exact ⟨rm.1, tyLevJoin_okB _ sm sa rm.2 ra.2⟩

private theorem evalExprLev_caseOpt_aux {w L1 L2 L3 L4 L5 : Nat}
    {Γ : List (Ty pqAtomicSig)} {ta tu : Ty pqAtomicSig}
    (c : Expr pqAtomicOps Γ (.opt ta)) (a : Expr pqAtomicOps Γ tu)
    (b : Expr pqAtomicOps (ta :: Γ) tu)
    (sc : TyLev ta) (sa sb : TyLev tu) (dc da db Ncur : Nat) (ρ : Env Γ)
    (rc : ValLev L1 L2 L3 L4 L5 (.opt ta) sc (c.eval ρ) ∧
      NatLN (Ncur + dc) (.opt ta) (c.eval ρ) ∧ exprFitsW w sEnc c ρ)
    (hra : c.eval ρ = none →
      ValLev L1 L2 L3 L4 L5 tu sa (a.eval ρ) ∧
      NatLN (Ncur + da) tu (a.eval ρ) ∧ exprFitsW w sEnc a ρ)
    (hrb : ∀ x, c.eval ρ = some x →
      ValLev L1 L2 L3 L4 L5 tu sb (b.eval (.cons x ρ)) ∧
      NatLN (Ncur + dc + db) tu (b.eval (.cons x ρ)) ∧ exprFitsW w sEnc b (.cons x ρ)) :
    ValLev L1 L2 L3 L4 L5 tu (tyLevJoin tu sa sb) ((Expr.caseOpt c a b).eval ρ) ∧
    NatLN (Ncur + (dc + max da db)) tu ((Expr.caseOpt c a b).eval ρ) ∧
    exprFitsW w sEnc (.caseOpt c a b) ρ := by
  dsimp only [Expr.eval, exprFitsW]
  cases hcv : c.eval ρ with
  | none =>
      have ra := hra hcv
      exact ⟨valLev_join_left tu sa sb _ ra.1,
        natLN_mono (by omega) tu _ ra.2.1, rc.2.2, ra.2.2⟩
  | some x =>
      have rb := hrb x hcv
      exact ⟨valLev_join_right tu sa sb _ rb.1,
        natLN_mono (by omega) tu _ rb.2.1, rc.2.2, rb.2.2⟩

private theorem evalExprLev_caseSum_aux {w L1 L2 L3 L4 L5 : Nat}
    {Γ : List (Ty pqAtomicSig)} {tl tr tu : Ty pqAtomicSig}
    (c : Expr pqAtomicOps Γ (.sum tl tr)) (a : Expr pqAtomicOps (tl :: Γ) tu)
    (b : Expr pqAtomicOps (tr :: Γ) tu)
    (sl : TyLev tl) (sr : TyLev tr) (sa sb : TyLev tu) (dc da db Ncur : Nat) (ρ : Env Γ)
    (rc : ValLev L1 L2 L3 L4 L5 (.sum tl tr) (sl, sr) (c.eval ρ) ∧
      NatLN (Ncur + dc) (.sum tl tr) (c.eval ρ) ∧ exprFitsW w sEnc c ρ)
    (hra : ∀ x, c.eval ρ = .inl x →
      ValLev L1 L2 L3 L4 L5 tu sa (a.eval (.cons x ρ)) ∧
      NatLN (Ncur + dc + da) tu (a.eval (.cons x ρ)) ∧ exprFitsW w sEnc a (.cons x ρ))
    (hrb : ∀ y, c.eval ρ = .inr y →
      ValLev L1 L2 L3 L4 L5 tu sb (b.eval (.cons y ρ)) ∧
      NatLN (Ncur + dc + db) tu (b.eval (.cons y ρ)) ∧ exprFitsW w sEnc b (.cons y ρ)) :
    ValLev L1 L2 L3 L4 L5 tu (tyLevJoin tu sa sb) ((Expr.caseSum c a b).eval ρ) ∧
    NatLN (Ncur + (dc + max da db)) tu ((Expr.caseSum c a b).eval ρ) ∧
    exprFitsW w sEnc (.caseSum c a b) ρ := by
  dsimp only [Expr.eval, exprFitsW]
  cases hcv : c.eval ρ with
  | inl x =>
      have ra := hra x hcv
      exact ⟨valLev_join_left tu sa sb _ ra.1,
        natLN_mono (by omega) tu _ ra.2.1, rc.2.2, ra.2.2⟩
  | inr y =>
      have rb := hrb y hcv
      exact ⟨valLev_join_right tu sa sb _ rb.1,
        natLN_mono (by omega) tu _ rb.2.1, rc.2.2, rb.2.2⟩

private theorem evalExprLev_list_loops_aux {w L1 L2 L3 L4 L5 : Nat}
    {Γ : List (Ty pqAtomicSig)} {ta : Ty pqAtomicSig}
    (K : Nat) (l : Expr pqAtomicOps Γ (.list ta)) (sl : TyLev ta) (dl Ncur : Nat) (ρ : Env Γ)
    (hK : Fits w K)
    (rl : ValLev L1 L2 L3 L4 L5 (.list ta) sl (l.eval ρ) ∧
      NatLN (Ncur + dl) (.list ta) (l.eval ρ) ∧ exprFitsW w sEnc l ρ) :
    (∀ (p : Expr pqAtomicOps (ta :: Γ) .bool) (dp : Nat),
      (∀ x ∈ (l.eval ρ).take K, exprFitsW w sEnc p (.cons x ρ)) →
      ValLev L1 L2 L3 L4 L5 (.opt ta) sl ((Expr.findB K l p).eval ρ) ∧
      NatLN (Ncur + (dl + dp)) (.opt ta) ((Expr.findB K l p).eval ρ) ∧
      exprFitsW w sEnc (.findB K l p) ρ) ∧
    (∀ (p : Expr pqAtomicOps (ta :: Γ) .bool) (dp : Nat),
      (∀ x ∈ (l.eval ρ).take K, exprFitsW w sEnc p (.cons x ρ)) →
      ValLev L1 L2 L3 L4 L5 .bool () ((Expr.anyB K l p).eval ρ) ∧
      NatLN (Ncur + (dl + dp)) .bool ((Expr.anyB K l p).eval ρ) ∧
      exprFitsW w sEnc (.anyB K l p) ρ) := by
  refine ⟨fun p dp hp => ?_, fun p dp hp => ⟨trivial, trivial, hK, rl.2.2, hp⟩⟩
  refine ⟨?_, ?_, hK, rl.2.2, hp⟩
  · dsimp only [Expr.eval]
    cases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with
    | none => trivial
    | some x => exact rl.1 x (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  · dsimp only [Expr.eval]
    cases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with
    | none => trivial
    | some x =>
        exact natLN_mono (by omega) ta x
          (rl.2.1.2 x (List.mem_of_mem_take (List.mem_of_find?_eq_some hf)))

/-- Joint soundness of `evalExprLev` + `exprGrow` + `maxConstE`: proves `ValLev`, `NatLN (Ncur + d)`,
and `exprFitsW w sEnc e ρ` in one pass with default heartbeats. -/
theorem evalExprLev_sound {w L1 L2 L3 L4 L5 L M N : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h123 : L1 + L2 + L3 ≤ L4) (h4 : L4 ≤ L) (h5 : L5 ≤ L)
    (hBMaxN : 3000000 + 32 * L ≤ N) (h2pow32N : 2 ^ 32 ≤ N) (hMN : M ≤ N)
    (hByteFit : Fits w (9 * (3000000 + 32 * L) + 1))
    (hOpFit : Fits w (opFitsK * w * (3000000 + 32 * L + 30))) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (ε : CtxLev Γ) (sh : TyLev t) (d Ncur : Nat) (ρ : Env Γ),
      N ≤ Ncur → Fits w (Ncur + d) →
      ε.okB = true →
      evalExprLev ε e = some sh →
      exprGrow e = some d →
      omaxOk M (maxConstE e) →
      EnvLev L1 L2 L3 L4 L5 ε ρ →
      EnvLN Ncur ρ →
      ValLev L1 L2 L3 L4 L5 t sh (e.eval ρ) ∧
      NatLN (Ncur + d) t (e.eval ρ) ∧
      exprFitsW w sEnc e ρ := by
  intro Γ t e
  induction e with
  | var v =>
      intro ε sh d Ncur ρ _ _ _ he hd _ hlev hln; cases he; cases hd
      exact ⟨envLev_get ε ρ v hlev, by dsimp only [Expr.eval]; simpa using envLN_get ρ v hln, trivial⟩
  | unit | bool _ => intro _ sh d _ _ _ _ _ he hd _ _ _; cases he; cases hd; exact ⟨trivial, trivial, trivial⟩
  | nat n =>
      intro _ sh d Ncur _ hNN hf _ he hd hm _ _; cases he; cases hd
      have hn : n ≤ Ncur := le_trans hm (le_trans hMN hNN)
      exact ⟨trivial, hn, fits_mono (by omega) hf⟩
  | none =>
      intro _ sh d _ _ _ _ _ he hd _ _ _; dsimp only [evalExprLev] at he; split_ifs at he
      cases he; cases hd; exact ⟨trivial, trivial, trivial⟩
  | nil =>
      intro _ sh d _ _ _ _ _ he hd _ _ _; dsimp only [evalExprLev] at he; split_ifs at he
      cases he; cases hd
      exact ⟨fun _ h => False.elim (List.not_mem_nil h),
        ⟨Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩, trivial⟩
  | add a b iha _ =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      opt_some he ha sa (evalExprLev ε a); opt_some he hb sb (evalExprLev ε b); cases he
      split_ifs at hd with h1; obtain rfl := isLitOne_eq_true h1
      obtain ⟨da, _, hda, h1eq, rfl⟩ := oMap2_eq_some hd; cases h1eq
      rw [maxConstE, omaxOk_omax] at hm
      have ra := iha ε sa da Ncur ρ hNN (fits_mono (by omega) hf) hε ha hda hm.1 hlev hln
      have hfit1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      have hsum : (a.eval ρ : Nat) + 1 ≤ Ncur + (da + 1) := Nat.add_assoc Ncur da 1 ▸ Nat.add_le_add_right ra.2.1 1
      exact ⟨trivial, hsum, ⟨ra.2.2, hfit1, fits_mono hsum hf⟩⟩
  | sub a b iha ihb =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax] at hm
      opt_some he ha sa (evalExprLev ε a); opt_some he hb sb (evalExprLev ε b); cases he
      obtain ⟨da, db, hda, hdb, rfl⟩ := oMap2_eq_some hd
      have ra := iha ε sa da Ncur ρ hNN (fits_mono (by omega) hf) hε ha hda hm.1 hlev hln
      have rb := ihb ε sb db Ncur ρ hNN (fits_mono (by omega) hf) hε hb hdb hm.2 hlev hln
      exact ⟨trivial, le_trans (Nat.sub_le _ _) (le_trans ra.2.1 (Nat.add_le_add_left (Nat.le_max_left da db) Ncur)),
        ⟨ra.2.2, rb.2.2⟩⟩
  | mulK _ _ _ | appendL _ _ _ _ _ | foldrB _ _ _ _ _ _ _ => intro _ _ _ _ _ _ _ _ _ hd _ _ _; cases hd
  | divK k a iha | modK k a iha =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax] at hm; opt_some he ha sa (evalExprLev ε a); cases he
      have ra := iha ε sa d Ncur ρ hNN hf hε ha hd hm.2 hlev hln
      have hk : k ≤ Ncur + d := le_trans hm.1 (le_trans hMN (by omega))
      exact ⟨trivial, le_trans (by first | exact Nat.div_le_self _ _ | exact Nat.mod_le _ _) ra.2.1,
        ⟨fits_mono hk hf, ra.2.2⟩⟩
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax] at hm
      opt_some he ha sa (evalExprLev ε a); opt_some he hb sb (evalExprLev ε b); cases he
      obtain ⟨da, db, hda, hdb, rfl⟩ := oMap2_eq_some hd
      have ra := iha ε sa da Ncur ρ hNN (fits_mono (by omega) hf) hε ha hda hm.1 hlev hln
      have rb := ihb ε sb db Ncur ρ hNN (fits_mono (by omega) hf) hε hb hdb hm.2 hlev hln
      exact ⟨trivial, trivial, ⟨ra.2.2, rb.2.2⟩⟩
  | not a iha =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      opt_some he ha sa (evalExprLev ε a); cases he
      exact ⟨trivial, trivial, (iha ε sa d Ncur ρ hNN hf hε ha hd hm hlev hln).2.2⟩
  | pair a b iha ihb =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax] at hm
      opt_some he ha sa (evalExprLev ε a); opt_some he hb sb (evalExprLev ε b); cases he
      obtain ⟨da, db, hda, hdb, rfl⟩ := oMap2_eq_some hd
      have ra := iha ε sa da Ncur ρ hNN (fits_mono (by omega) hf) hε ha hda hm.1 hlev hln
      have rb := ihb ε sb db Ncur ρ hNN (fits_mono (by omega) hf) hε hb hdb hm.2 hlev hln
      exact ⟨⟨ra.1, rb.1⟩, ⟨natLN_mono (by omega) _ _ ra.2.1, natLN_mono (by omega) _ _ rb.2.1⟩,
        ⟨ra.2.2, rb.2.2⟩⟩
  | fst a iha =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      opt_some he ha sa (evalExprLev ε a); dsimp only [Functor.map] at he; cases he
      have ra := iha ε sa d Ncur ρ hNN hf hε ha hd hm hlev hln
      exact ⟨ra.1.1, ra.2.1.1, ra.2.2⟩
  | snd a iha =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      opt_some he ha sa (evalExprLev ε a); dsimp only [Functor.map] at he; cases he
      have ra := iha ε sa d Ncur ρ hNN hf hε ha hd hm hlev hln
      exact ⟨ra.1.2, ra.2.1.2, ra.2.2⟩
  | inl a iha | inr a iha =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln
      dsimp only [evalExprLev, exprGrow] at he hd; split_ifs at he
      opt_some he ha sa (evalExprLev ε a); dsimp only [Functor.map] at he; cases he
      exact iha ε sa d Ncur ρ hNN hf hε ha hd hm hlev hln
  | some a iha => intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; exact iha ε sh d Ncur ρ hNN hf hε he hd hm hlev hln
  | tconst a iha =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln
      have ra := iha ε sh d Ncur ρ hNN hf hε he hd hm hlev hln
      exact ⟨fun _ => ra.1, fun _ => ra.2.1, ra.2.2⟩
  | @ite _ tu c a b ihc iha ihb =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax, omaxOk_omax] at hm
      opt_some he hc sc (evalExprLev ε c); opt_some he ha sa (evalExprLev ε a)
      opt_some he hb sb (evalExprLev ε b); cases he
      obtain ⟨dc, da, db, hdc, hda, hdb, rfl⟩ := oMap3_eq_some hd
      have rc := ihc ε sc dc Ncur ρ hNN (fits_mono (by omega) hf) hε hc hdc hm.1 hlev hln
      have ra := iha ε sa da Ncur ρ hNN (fits_mono (by omega) hf) hε ha hda hm.2.1 hlev hln
      have rb := ihb ε sb db Ncur ρ hNN (fits_mono (by omega) hf) hε hb hdb hm.2.2 hlev hln
      dsimp only [Expr.eval, exprFitsW]; split
      · exact ⟨valLev_join_left tu sa sb _ ra.1, natLN_mono (by omega) tu _ ra.2.1, rc.2.2, ra.2.2⟩
      · exact ⟨valLev_join_right tu sa sb _ rb.1, natLN_mono (by omega) tu _ rb.2.1, rc.2.2, rb.2.2⟩
  | @caseOpt _ ta tu c a b ihc iha ihb =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax, omaxOk_omax] at hm
      opt_some he hc sc (evalExprLev ε c); opt_some he ha sa (evalExprLev ε a)
      opt_some he hb sb (evalExprLev (CtxLev.cons (t := ta) sc ε) b); cases he
      obtain ⟨dc, da, db, hdc, hda, hdb, rfl⟩ := oMap3_eq_some hd
      have rc := ihc ε sc dc Ncur ρ hNN (fits_mono (by omega) hf) hε hc hdc hm.1 hlev hln
      have hrc_ok := evalExprLev_okB c ε sc hε hc
      have hε' := ctxLev_cons_okB sc ε hrc_ok.1 hrc_ok.2 hε
      exact evalExprLev_caseOpt_aux c a b sc sa sb dc da db Ncur ρ rc
        (fun _ => iha ε sa da Ncur ρ hNN (fits_mono (by omega) hf) hε ha hda hm.2.1 hlev hln)
        (fun x hx => by
          have rc1 := rc.1; have rc2 := rc.2.1; rw [hx] at rc1 rc2
          exact ihb _ sb db (Ncur + dc) (.cons x ρ) (by omega) (fits_mono (by omega) hf)
            hε' hb hdb hm.2.2 ⟨rc1, hlev⟩ ⟨rc2, envLN_mono (by omega) ρ hln⟩)
  | @caseSum _ tl tr tu c a b ihc iha ihb =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax, omaxOk_omax] at hm
      opt_some he hc sc (evalExprLev ε c); rcases sc with ⟨sl, sr⟩
      opt_some he ha sa (evalExprLev (.cons sl ε) a); opt_some he hb sb (evalExprLev (.cons sr ε) b)
      cases he; obtain ⟨dc, da, db, hdc, hda, hdb, rfl⟩ := oMap3_eq_some hd
      have rc := ihc ε (sl, sr) dc Ncur ρ hNN (fits_mono (by omega) hf) hε hc hdc hm.1 hlev hln
      have ⟨h1, h2⟩ := evalExprLev_okB c ε (sl, sr) hε hc
      simp only [tyAllowedB, tyLevOkB, Bool.and_eq_true] at h1 h2
      exact evalExprLev_caseSum_aux c a b sl sr sa sb dc da db Ncur ρ rc
        (fun x hx => by
          have rc1 := rc.1; have rc2 := rc.2.1; rw [hx] at rc1 rc2
          exact iha _ sa da (Ncur + dc) (.cons x ρ) (by omega) (fits_mono (by omega) hf)
            (ctxLev_cons_okB sl ε h1.1 h2.1 hε) ha hda hm.2.1 ⟨rc1, hlev⟩ ⟨rc2, envLN_mono (by omega) ρ hln⟩)
        (fun y hy => by
          have rc1 := rc.1; have rc2 := rc.2.1; rw [hy] at rc1 rc2
          exact ihb _ sb db (Ncur + dc) (.cons y ρ) (by omega) (fits_mono (by omega) hf)
            (ctxLev_cons_okB sr ε h1.2 h2.2 hε) hb hdb hm.2.2 ⟨rc1, hlev⟩ ⟨rc2, envLN_mono (by omega) ρ hln⟩)
  | @letE _ ta _ a b iha ihb =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax] at hm; opt_some he ha sa (evalExprLev ε a)
      obtain ⟨da, db, hda, hdb, rfl⟩ := oMap2_eq_some hd
      have ra := iha ε sa da Ncur ρ hNN (fits_mono (by omega) hf) hε ha hda hm.1 hlev hln
      have hra_ok := evalExprLev_okB a ε sa hε ha
      have rb := ihb (.cons sa ε) sh db (Ncur + da) (.cons (a.eval ρ) ρ)
        (by omega) (by simpa [Nat.add_assoc] using hf) (ctxLev_cons_okB sa ε hra_ok.1 hra_ok.2 hε)
        he hdb hm.2 ⟨ra.1, hlev⟩ ⟨ra.2.1, envLN_mono (by omega) ρ hln⟩
      exact ⟨rb.1, natLN_mono (by omega) _ _ rb.2.1, ⟨ra.2.2, rb.2.2⟩⟩
  | op o a iha =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      opt_some he ha sa (evalExprLev ε a)
      have ra := iha ε sa d Ncur ρ hNN hf hε ha hd hm hlev hln
      have hra_ok := evalExprLev_okB a ε sa hε ha
      have ro := evalOpLev_sound hw64 hw192 h123 h4 h5 (le_trans hBMaxN (by omega))
        (le_trans h2pow32N (by omega)) hByteFit hOpFit hf o sa sh he (a.eval ρ) hra_ok.2 ra.1 ra.2.1
      exact ⟨ro.2.2.1, ro.2.2.2.1, ⟨ra.2.2, ro.2.2.2.2.1, ro.2.2.2.2.2⟩⟩
  | @cons _ tu x l ihx ihl =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax] at hm
      opt_some he hx sx (evalExprLev ε x); opt_some he hl sl (evalExprLev ε l); cases he
      obtain ⟨dx, dl, hdx, hdl, rfl⟩ := oMap2_eq_some hd
      have rx := ihx ε sx dx Ncur ρ hNN (fits_mono (by omega) hf) hε hx hdx hm.1 hlev hln
      have rl := ihl ε sl dl Ncur ρ hNN (fits_mono (by omega) hf) hε hl hdl hm.2 hlev hln
      have hlen_l : (l.eval ρ).length ≤ Ncur + dl := rl.2.1.1
      refine ⟨fun z hz => ?_, ⟨by simp only [Expr.eval, List.length_cons]; omega, fun z hz => ?_⟩,
        ⟨rx.2.2, rl.2.2, fits_mono (by omega) hf⟩⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact valLev_join_left tu sx sl _ rx.1
        · exact valLev_join_right tu sx sl _ (rl.1 z hz')
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact natLN_mono (by omega) tu _ rx.2.1
        · exact natLN_mono (by omega) tu _ (rl.2.1.2 z hz')
  | len l ihl =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      opt_some he hl sl (evalExprLev ε l); cases he
      have rl := ihl ε sl d Ncur ρ hNN hf hε hl hd hm hlev hln
      exact ⟨trivial, rl.2.1.1, rl.2.2⟩
  | take n l ihn ihl =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax] at hm
      opt_some he hn sn (evalExprLev ε n); opt_some he hl sl (evalExprLev ε l)
      have h_eq := Option.some.inj he; subst sh; obtain ⟨dn, dl, hdn, hdl, rfl⟩ := oMap2_eq_some hd
      have rn := ihn ε sn dn Ncur ρ hNN (fits_mono (by omega) hf) hε hn hdn hm.1 hlev hln
      have rl := ihl ε sl dl Ncur ρ hNN (fits_mono (by omega) hf) hε hl hdl hm.2 hlev hln
      have hlen_l : (l.eval ρ).length ≤ Ncur + dl := rl.2.1.1
      exact ⟨fun z hz => rl.1 z (List.mem_of_mem_take hz),
        ⟨le_trans (List.length_take_le' _ _) (by omega),
         fun z hz => natLN_mono (by omega) _ z (rl.2.1.2 z (List.mem_of_mem_take hz))⟩,
        ⟨rn.2.2, rl.2.2⟩⟩
  | @findB _ ta K l p ihl ihp =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax, omaxOk_omax] at hm
      opt_some he hl sl (evalExprLev ε l); opt_some he hp sp (evalExprLev (CtxLev.cons (t := ta) sl ε) p)
      have h_eq := Option.some.inj he; subst sh; obtain ⟨dl, dp, hdl, hdp, rfl⟩ := oMap2_eq_some hd
      have rl := ihl ε sl dl Ncur ρ hNN (fits_mono (by omega) hf) hε hl hdl hm.2.1 hlev hln
      have hrl_ok := evalExprLev_okB l ε sl hε hl
      exact (evalExprLev_list_loops_aux K l sl dl Ncur ρ
        (fits_mono (le_trans hm.1 (le_trans hMN (by omega))) hf) rl).1 p dp fun x hx =>
        (ihp _ sp dp (Ncur + dl) (.cons x ρ) (by omega) (by simpa [Nat.add_assoc] using hf)
          (ctxLev_cons_okB sl ε hrl_ok.1 hrl_ok.2 hε) hp hdp hm.2.2
          ⟨rl.1 x (List.mem_of_mem_take hx), hlev⟩
          ⟨rl.2.1.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) ρ hln⟩).2.2
  | @anyB _ ta K l p ihl ihp =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax, omaxOk_omax] at hm
      opt_some he hl sl (evalExprLev ε l); opt_some he hp sp (evalExprLev (CtxLev.cons (t := ta) sl ε) p)
      cases he; obtain ⟨dl, dp, hdl, hdp, rfl⟩ := oMap2_eq_some hd
      have rl := ihl ε sl dl Ncur ρ hNN (fits_mono (by omega) hf) hε hl hdl hm.2.1 hlev hln
      have hrl_ok := evalExprLev_okB l ε sl hε hl
      exact (evalExprLev_list_loops_aux K l sl dl Ncur ρ
        (fits_mono (le_trans hm.1 (le_trans hMN (by omega))) hf) rl).2 p dp fun x hx =>
        (ihp _ sp dp (Ncur + dl) (.cons x ρ) (by omega) (by simpa [Nat.add_assoc] using hf)
          (ctxLev_cons_okB sl ε hrl_ok.1 hrl_ok.2 hε) hp hdp hm.2.2
          ⟨rl.1 x (List.mem_of_mem_take hx), hlev⟩
          ⟨rl.2.1.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) ρ hln⟩).2.2
  | @mapB _ ta tu K l f ihl ihf =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax, omaxOk_omax] at hm; opt_some he hl sl (evalExprLev ε l)
      obtain ⟨dl, df, hdl, hdf, rfl⟩ := oMap2_eq_some hd
      have rl := ihl ε sl dl Ncur ρ hNN (fits_mono (by omega) hf) hε hl hdl hm.2.1 hlev hln
      have hrl_ok := evalExprLev_okB l ε sl hε hl
      have hbody : ∀ x ∈ (l.eval ρ).take K,
          ValLev L1 L2 L3 L4 L5 tu sh (f.eval (.cons x ρ)) ∧
          NatLN (Ncur + (dl + df)) tu (f.eval (.cons x ρ)) ∧ exprFitsW w sEnc f (.cons x ρ) := fun x hx => by
        have rf := ihf _ sh df (Ncur + dl) (.cons x ρ) (by omega) (by simpa [Nat.add_assoc] using hf)
          (ctxLev_cons_okB sl ε hrl_ok.1 hrl_ok.2 hε) he hdf hm.2.2
          ⟨rl.1 x (List.mem_of_mem_take hx), hlev⟩
          ⟨rl.2.1.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) ρ hln⟩
        exact ⟨rf.1, natLN_mono (by omega) _ _ rf.2.1, rf.2.2⟩
      have hlen_l : (l.eval ρ).length ≤ Ncur + dl := rl.2.1.1
      refine ⟨fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact (hbody x hx).1,
        ⟨by simp only [Expr.eval, List.length_map]; exact le_trans (List.length_take_le' _ _) (by omega),
         fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact (hbody x hx).2.1⟩,
        fits_mono (le_trans hm.1 (le_trans hMN (by omega))) hf, rl.2.2, fun x hx => (hbody x hx).2.2⟩
  | tget m i ihm ihi =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax] at hm
      opt_some he hm_e sm (evalExprLev ε m); opt_some he hi_e si (evalExprLev ε i)
      have h_eq := Option.some.inj he; subst sh; obtain ⟨dm, di, hdm, hdi, rfl⟩ := oMap2_eq_some hd
      have rm := ihm ε sm dm Ncur ρ hNN (fits_mono (by omega) hf) hε hm_e hdm hm.1 hlev hln
      have ri := ihi ε si di Ncur ρ hNN (fits_mono (by omega) hf) hε hi_e hdi hm.2 hlev hln
      exact ⟨rm.1 (i.eval ρ), natLN_mono (by omega) _ _ (rm.2.1 (i.eval ρ)), ⟨rm.2.2, ri.2.2⟩⟩
  | @tset _ tu m i a ihm ihi iha =>
      intro ε sh d Ncur ρ hNN hf hε he hd hm hlev hln; dsimp only [evalExprLev, exprGrow] at he hd
      rw [maxConstE, omaxOk_omax, omaxOk_omax] at hm
      opt_some he hm_e sm (evalExprLev ε m); opt_some he hi_e si (evalExprLev ε i)
      opt_some he ha_e sa (evalExprLev ε a); cases he
      obtain ⟨dm, di, da, hdm, hdi, hda, rfl⟩ := oMap3_eq_some hd
      have rm := ihm ε sm dm Ncur ρ hNN (fits_mono (by omega) hf) hε hm_e hdm hm.1 hlev hln
      have ri := ihi ε si di Ncur ρ hNN (fits_mono (by omega) hf) hε hi_e hdi hm.2.1 hlev hln
      have ra := iha ε sa da Ncur ρ hNN (fits_mono (by omega) hf) hε ha_e hda hm.2.2 hlev hln
      refine ⟨fun j => by dsimp only [Expr.eval]; split <;> [exact valLev_join_right tu sm sa _ ra.1; exact valLev_join_left tu sm sa _ (rm.1 j)],
        fun j => by dsimp only [Expr.eval]; split <;> [exact natLN_mono (by omega) tu _ ra.2.1; exact natLN_mono (by omega) tu _ (rm.2.1 j)],
        ⟨rm.2.2, ri.2.2, ra.2.2⟩⟩

private theorem sampleIndex_mem_le {M x : Nat}
    (hx : x ∈ support (_root_.ReductionDsl.sampleIndex M)) : x ≤ M := by
  unfold _root_.ReductionDsl.sampleIndex at hx
  split_ifs at hx with hpos
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨i, _, rfl⟩ := hx; exact Nat.le_of_lt i.isLt
  · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.zero_le _

private theorem tyLevConst_okB {c : Nat} (hc : c ≤ 3000000) :
    ∀ t : Ty pqAtomicSig, tyLevOkB t (tyLevConst (BLen.const c) t) = true
  | .base b => by
      cases b <;> first
        | (dsimp only [tyLevOkB, baseLevOkB, tyLevConst, baseLevConst, BLen.okB, BLen.const];
           rw [decide_eq_true_iff]; omega)
        | rfl
  | .unit | .bool | .nat => rfl
  | .opt t | .list t | .tbl t => tyLevConst_okB hc t
  | .prod a b | .sum a b => by
      dsimp only [tyLevOkB, tyLevConst]
      rw [tyLevConst_okB hc a, tyLevConst_okB hc b]; rfl

private theorem queryOutLev_okB {spqrSendCap : Nat} (hcap : spqrSendCap ≤ 1000000)
    (g : AuthPTag) :
    tyAllowedB (pqAuthPrimIface.cod g) = true ∧
    tyLevOkB (pqAuthPrimIface.cod g) (queryOutLev spqrSendCap g) = true := by
  refine ⟨by rcases g with t0 | t0 <;> cases t0 <;> rfl, ?_⟩
  unfold queryOutLev
  apply tyLevConst_okB
  rcases g with t0 | t0 <;> cases t0 <;> dsimp only <;> omega

private theorem queryOutLev_sound {L1 L2 L3 L4 L5 N spqrSendCap : Nat}
    {capG : AuthPTag → Nat}
    (hMode : (spqrSendCap = 932068 ∧ capG = auAuthPrimCapG authAnsCap) ∨
             (spqrSendCap = 33334 ∧ capG = auCpaTightCapG))
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (y : (pqAuthPrimIface.cod g).denote)
    (hy : nativeAnsAG pqAuthPrimAnsBridge capG g x y) :
    ValLev L1 L2 L3 L4 L5 (pqAuthPrimIface.cod g) (queryOutLev spqrSendCap g) y ∧
    NatLN N (pqAuthPrimIface.cod g) y := by
  have hcap_non_spqr : ∀ t, (∀ p c, t ≠ Sum.inr (.spqrInitSend p c)) →
      capG t = auAuthPrimCapG authAnsCap t := by
    intro t hne
    rcases hMode with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · rcases t with t0 | t0
      · rfl
      · cases t0 with | spqrInitSend p c => exact False.elim (hne p c rfl) | _ => rfl
  have hspqr_cap : ∀ p c, capG (.inr (.spqrInitSend p c)) ≤ 9 * spqrSendCap := by
    intro p c; rcases hMode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, auCpaTightCapG, authAnsCap]; omega)
  have hlen_close : ∀ {w : ℕ+} {c} {bs : List UInt8}, bs.length ≤ c →
      ValLev L1 L2 L3 L4 L5 (PB w) (BLen.const c) bs := fun h => by
    show _ ≤ _; simp only [BLen.const, BLen.eval]; omega
  unfold queryOutLev
  rcases g with t0 | t0
  · have hcap := hcap_non_spqr (.inl t0) (fun _ _ h => by cases h)
    cases t0 with
    | isCanonical | sigVerify _ => exact ⟨trivial, trivial⟩
    | x25519 =>
        have hb := hcap ▸ PqCanonPrimGsuppG.nativeAnsAG_x25519_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨hlen_close (by dsimp only; omega), trivial⟩
    | x25519Base =>
        have hb := hcap ▸ PqCanonPrimGsuppG.nativeAnsAG_x25519Base_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨hlen_close (by dsimp only; omega), trivial⟩
    | pow8 =>
        have hb := hcap ▸ PqCanonPrimGsuppG.nativeAnsAG_pow8_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨hlen_close (by dsimp only; omega), trivial⟩
    | sigPkGen =>
        have hb := hcap ▸ PqCanonPrimGsuppG.nativeAnsAG_sigPkGen_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨hlen_close (by dsimp only; omega), trivial⟩
    | sigSign _ =>
        have hb := hcap ▸ PqCanonPrimGsuppG.nativeAnsAG_sigSign_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨hlen_close (by dsimp only; omega), trivial⟩
    | kemKeyGen =>
        rcases y with ⟨pk, sk⟩
        have hb := hcap ▸ PqCanonPrimGsuppG.nativeAnsAG_kemKeyGen_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨⟨hlen_close (by dsimp only; omega), hlen_close (by dsimp only; omega)⟩, trivial, trivial⟩
    | kemEncaps =>
        rcases y with _ | ⟨ss, ct⟩
        · exact ⟨trivial, trivial⟩
        · have hb := hcap ▸ PqCanonPrimGsuppG.nativeAnsAG_kemEncaps_le hy
          dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
          exact ⟨⟨hlen_close (by dsimp only; omega), hlen_close (by dsimp only; omega)⟩, trivial, trivial⟩
    | kemDecaps =>
        rcases y with _ | ss
        · exact ⟨trivial, trivial⟩
        · have hb := hcap ▸ PqCanonPrimGsuppG.nativeAnsAG_kemDecaps_le hy
          dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
          exact ⟨hlen_close (w := 32) (by dsimp only; omega), trivial⟩
    | hkdfDerive96 _ =>
        rcases y with ⟨k1, k2, k3⟩
        have hb := hcap ▸ PqCanonPrimGsuppG.nativeAnsAG_hkdfDerive96_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨⟨hlen_close (by dsimp only; omega), hlen_close (by dsimp only; omega), hlen_close (by dsimp only; omega)⟩, trivial, trivial, trivial⟩
  · cases t0 with
    | rootCreateChain =>
        rcases y with ⟨rk, ck⟩
        have hb := hcap_non_spqr (.inr .rootCreateChain) (fun _ _ h => by cases h) ▸ PqCanonPrimGsuppG.nativeAnsAG_rootCreateChain_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨⟨hlen_close (by dsimp only; omega), hlen_close (by dsimp only; omega)⟩, trivial, trivial⟩
    | chainKdfSeed =>
        have hb := hcap_non_spqr (.inr .chainKdfSeed) (fun _ _ h => by cases h) ▸ PqCanonPrimGsuppG.nativeAnsAG_chainKdfSeed_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨hlen_close (by dsimp only; omega), trivial⟩
    | chainKdfNext =>
        have hb := hcap_non_spqr (.inr .chainKdfNext) (fun _ _ h => by cases h) ▸ PqCanonPrimGsuppG.nativeAnsAG_chainKdfNext_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨hlen_close (by dsimp only; omega), trivial⟩
    | deriveMsgKeys _ =>
        rcases y with ⟨ck, mk, iv⟩
        have hb := hcap_non_spqr (.inr (.deriveMsgKeys _)) (fun _ _ h => by cases h) ▸ PqCanonPrimGsuppG.nativeAnsAG_deriveMsgKeys_le hy
        dsimp only [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap] at hb
        exact ⟨⟨hlen_close (by dsimp only; omega), hlen_close (by dsimp only; omega), hlen_close (by dsimp only; omega)⟩, trivial, trivial, trivial⟩
    | spqrInitSend p c =>
        rcases y with _ | ⟨st, s?, msg⟩
        · exact ⟨trivial, trivial⟩
        · have hb := PqCanonPrimGsuppG.nativeAnsAG_spqrInitSend_le hy
          have hcap := hspqr_cap p c
          refine ⟨⟨hlen_close (w := p) (by dsimp only; omega), ?_, hlen_close (w := c) (by dsimp only; omega)⟩, trivial, (by cases s? <;> trivial), trivial⟩
          cases s? with | none => trivial | some ss => exact hlen_close (w := 32) (by dsimp only; have := hb.2 ss rfl; omega)
    | spqrInitRecv p c =>
        rcases y with _ | ⟨st, s?⟩
        · exact ⟨trivial, trivial⟩
        · have hb := hcap_non_spqr (.inr (.spqrInitRecv p c)) (fun _ _ h => by cases h) ▸ PqCanonPrimGsuppG.nativeAnsAG_spqrInitRecv_le hy
          have h23 : auAuthPrimCapG authAnsCap (.inr (.spqrInitRecv p c)) = 8388608 := rfl
          refine ⟨⟨hlen_close (w := p) (by dsimp only; have := hb.1; rw [h23] at this; omega), ?_⟩, trivial, (by cases s? <;> trivial)⟩
          cases s? with | none => trivial | some ss => exact hlen_close (w := 32) (by dsimp only; have := hb.2 ss rfl; rw [h23] at this; omega)
    | aeadEnc a m c =>
        have hb := hcap_non_spqr (.inr (.aeadEnc a m c)) (fun _ _ h => by cases h) ▸ PqCanonPrimGsuppG.nativeAnsAG_aeadEnc_le hy
        have h23 : auAuthPrimCapG authAnsCap (.inr (.aeadEnc a m c)) = 8388608 := rfl
        exact ⟨hlen_close (w := c) (by dsimp only; rw [h23] at hb; omega), trivial⟩
    | aeadDec a c m =>
        rcases y with _ | pt
        · exact ⟨trivial, trivial⟩
        · have hb := hcap_non_spqr (.inr (.aeadDec a c m)) (fun _ _ h => by cases h) ▸ PqCanonPrimGsuppG.nativeAnsAG_aeadDec_le hy
          have h23 : auAuthPrimCapG authAnsCap (.inr (.aeadDec a c m)) = 8388608 := rfl
          exact ⟨hlen_close (w := m) (by dsimp only; rw [h23] at hb; omega), trivial⟩

private theorem normL4_argLen_le {L1 L2 L3 L4 L5 : Nat} (h123 : L1 + L2 + L3 ≤ L4)
    {b : BLen} (hb : b.normL4.c ≤ 2000000 ∧ b.normL4.k4 ≤ 2 ∧ b.normL4.k5 = 0)
    {bs : List UInt8} (hl : bs.length ≤ b.eval L1 L2 L3 L4 L5) :
    bs.length ≤ 2000000 + 2 * L4 := by
  have hle := le_trans hl (BLen.eval_normL4 (L5 := L5) h123 b)
  dsimp only [BLen.normL4, BLen.eval] at hle hb
  have hm4 : (max b.k1 (max b.k2 b.k3) + b.k4) * L4 ≤ 2 * L4 := Nat.mul_le_mul_right L4 hb.2.1
  have hm5 : b.k5 * L5 = 0 := by rw [hb.2.2, Nat.zero_mul]
  omega

private theorem checkQueryLev_sound {L1 L2 L3 L4 L5 : Nat} (h123 : L1 + L2 + L3 ≤ L4)
    (tight : Bool) (g : AuthPTag) (sh : TyLev (pqAuthPrimIface.dom g))
    (x : (pqAuthPrimIface.dom g).denote)
    (hx : ValLev L1 L2 L3 L4 L5 (pqAuthPrimIface.dom g) sh x)
    (hchk : checkQueryLev tight g sh = true) :
    AuthPTagArgLen (2000000 + 2 * L4) g x ∧
    (tight = true → L4 ≤ 131072 → AuCpaAeadDom g x) := by
  rcases g with t0 | t0
  · cases t0 with
    | sigSign _ | sigVerify _ =>
        simp only [checkQueryLev, decide_eq_true_eq] at hchk
        exact ⟨normL4_argLen_le h123 hchk hx.2.1, fun _ _ => trivial⟩
    | hkdfDerive96 _ =>
        simp only [checkQueryLev, decide_eq_true_eq] at hchk
        exact ⟨normL4_argLen_le h123 hchk hx, fun _ _ => trivial⟩
    | _ => exact ⟨trivial, fun _ _ => trivial⟩
  · cases t0 with
    | spqrInitRecv _ _ =>
        simp only [checkQueryLev, decide_eq_true_eq] at hchk
        exact ⟨normL4_argLen_le h123 hchk hx.2, fun _ _ => trivial⟩
    | deriveMsgKeys _ =>
        simp only [checkQueryLev, decide_eq_true_eq] at hchk
        refine ⟨?_, fun _ _ => trivial⟩
        rcases x with ⟨_, _ | bs⟩
        · intro _ h; cases h
        · intro _ h; cases h; exact normL4_argLen_le h123 hchk hx.2
    | aeadEnc _ _ _ | aeadDec _ _ _ =>
        simp only [checkQueryLev, Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨ha1, ha2, ha3, hp1, hp2, hp3⟩, ht⟩ := hchk
        refine ⟨⟨normL4_argLen_le h123 ⟨ha1, ha2, ha3⟩ hx.2.1,
                 normL4_argLen_le h123 ⟨hp1, hp2, hp3⟩ hx.2.2⟩, fun htight hL4 => ?_⟩
        subst htight
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at ht
        obtain ⟨⟨⟨⟨hk1, hk2⟩, hk3⟩, had⟩, hpt⟩ := ht
        rcases x with ⟨⟨k1, k2, iv⟩, ad, pt⟩
        have xk1 := le_trans (show k1.length ≤ _ from hx.1.1) (BLen.eval_le_of_leNormB (L5 := L5) h123 hk1)
        have xk2 := le_trans (show k2.length ≤ _ from hx.1.2.1) (BLen.eval_le_of_leNormB (L5 := L5) h123 hk2)
        have xiv := le_trans (show iv.length ≤ _ from hx.1.2.2) (BLen.eval_le_of_leNormB (L5 := L5) h123 hk3)
        have xad := le_trans (show ad.length ≤ _ from hx.2.1) (BLen.eval_le_of_leNormB (L5 := L5) h123 had)
        have xpt := le_trans (show pt.length ≤ _ from hx.2.2) (BLen.eval_le_of_leNormB (L5 := L5) h123 hpt)
        simp only [BLen.const, BLen.eval, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add] at xk1 xk2 xiv xad xpt
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    | _ => exact ⟨trivial, fun _ _ => trivial⟩

private theorem evalCompLev_okB (spqrSendCap : Nat) (tight : Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ε : CtxLev Γ) (sh : TyLev t),
      ε.okB = true → evalCompLev spqrSendCap tight ε c = some sh →
      tyAllowedB t = true ∧ tyLevOkB t sh = true := by
  intro Γ t c
  induction c with
  | ret e => intro ε sh hε hc; exact evalExprLev_okB e ε sh hε hc
  | @bind _ ta _ c k ihc ihk =>
      intro ε sh hε hc; dsimp only [evalCompLev] at hc
      opt_some hc hc1 sc (evalCompLev spqrSendCap tight ε c)
      have rc := ihc ε sc hε hc1; exact ihk (.cons sc ε) sh (ctxLev_cons_okB sc ε rc.1 rc.2 hε) hc
  | ite b c d ihc ihd =>
      intro ε sh hε hc; dsimp only [evalCompLev] at hc
      opt_some hc hb sb (evalExprLev ε b); opt_some hc hc1 sc (evalCompLev spqrSendCap tight ε c)
      opt_some hc hd1 sd (evalCompLev spqrSendCap tight ε d); cases hc
      have rc := ihc ε sc hε hc1; have rd := ihd ε sd hε hd1
      exact ⟨rc.1, tyLevJoin_okB _ sc sd rc.2 rd.2⟩
  | @caseOpt _ ta tu e n s ihn ihs =>
      intro ε sh hε hc; dsimp only [evalCompLev] at hc
      opt_some hc he se (evalExprLev ε e); opt_some hc hn sn (evalCompLev spqrSendCap tight ε n)
      opt_some hc hs ss (evalCompLev spqrSendCap tight (CtxLev.cons (t := ta) se ε) s); cases hc
      have re := evalExprLev_okB e ε se hε he
      have rn := ihn ε sn hε hn; have rs := ihs _ ss (ctxLev_cons_okB se ε re.1 re.2 hε) hs
      exact ⟨rn.1, tyLevJoin_okB tu sn ss rn.2 rs.2⟩
  | @caseSum _ tl tr tu e l r ihl ihr =>
      intro ε sh hε hc; dsimp only [evalCompLev] at hc
      opt_some hc he se (evalExprLev ε e); rcases se with ⟨sl, sr⟩
      opt_some hc hl sa (evalCompLev spqrSendCap tight (.cons sl ε) l)
      opt_some hc hr sb (evalCompLev spqrSendCap tight (.cons sr ε) r); cases hc
      have ⟨h1, h2⟩ := evalExprLev_okB e ε (sl, sr) hε he
      simp only [tyAllowedB, tyLevOkB, Bool.and_eq_true] at h1 h2
      have rl := ihl _ sa (ctxLev_cons_okB sl ε h1.1 h2.1 hε) hl
      have rr := ihr _ sb (ctxLev_cons_okB sr ε h1.2 h2.2 hε) hr
      exact ⟨rl.1, tyLevJoin_okB tu sa sb rl.2 rr.2⟩
  | sample tag e =>
      intro ε sh _ hc; dsimp only [evalCompLev] at hc; opt_some hc he se (evalExprLev ε e)
      cases tag with | bool | index _ => exact ⟨rfl, rfl⟩ | base b => cases b <;> first | exact ⟨rfl, rfl⟩ | cases hc
  | query g e =>
      intro ε sh _ hc; dsimp only [evalCompLev] at hc; opt_some hc he se (evalExprLev ε e)
      split_ifs at hc with hq; cases hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; exact queryOutLev_okB hq.2 g
  | @iter _ tu _ e body ihb =>
      intro ε sh hε hc; dsimp only [evalCompLev] at hc
      opt_some hc he s0 (evalExprLev ε e); opt_some hc hb0 b0 (evalCompLev spqrSendCap tight (.cons s0 ε) body)
      opt_some hc hb1 b1 (evalCompLev spqrSendCap tight (.cons (tyLevJoin tu s0 b0) ε) body)
      split_ifs at hc; cases hc
      have re := evalExprLev_okB e ε s0 hε he
      have rb0 := ihb _ b0 (ctxLev_cons_okB s0 ε re.1 re.2 hε) hb0
      exact ⟨re.1, tyLevJoin_okB tu s0 b0 re.2 rb0.2⟩
  | @findM _ ta _ l p _ =>
      intro ε sh hε hc; dsimp only [evalCompLev] at hc
      opt_some hc hl sl (evalExprLev ε l); opt_some hc hp sp (evalCompLev spqrSendCap tight (CtxLev.cons (t := ta) sl ε) p)
      have h_eq := Option.some.inj hc; subst sh; exact evalExprLev_okB l ε sl hε hl
  | anyM _ _ _ _ => intro _ _ _ _; exact ⟨rfl, rfl⟩
  | mapM _ _ _ _ | consumeFirstM _ _ _ _ _ => intro _ _ _ hc; cases hc
  | @foldM _ ta tu _ l z f ihf =>
      intro ε sh hε hc; dsimp only [evalCompLev] at hc
      opt_some hc hl sl (evalExprLev ε l); opt_some hc hz s0 (evalExprLev ε z)
      opt_some hc hb0 b0 (evalCompLev spqrSendCap tight (CtxLev.cons (t := ta) sl (.cons s0 ε)) f)
      opt_some hc hb1 b1 (evalCompLev spqrSendCap tight (CtxLev.cons (t := ta) sl (.cons (tyLevJoin tu s0 b0) ε)) f)
      split_ifs at hc; cases hc
      have rl := evalExprLev_okB l ε sl hε hl; have rz := evalExprLev_okB z ε s0 hε hz
      have rb0 := ihf _ b0 (ctxLev_cons_okB sl (CtxLev.cons s0 ε) rl.1 rl.2 (ctxLev_cons_okB s0 ε rz.1 rz.2 hε)) hb0
      exact ⟨rz.1, tyLevJoin_okB tu s0 b0 rz.2 rb0.2⟩

/-- Bundled outcome of `evalCompLev_sound` at a specific environment `ρ`. -/
@[expose] def CompSoundOut (w L1 L2 L3 L4 L5 Nout : Nat) (tight : Bool)
    (capG : AuthPTag → Nat) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (sh : TyLev t) (ρ : Env Γ) : Prop :=
  let A := nativeAnsAG pqAuthPrimAnsBridge capG
  compFitsW w sEnc A c ρ ∧
  compQFit A (AuthPTagArgLen (2000000 + 2 * L4)) c ρ ∧
  (tight = true → L4 ≤ 131072 → compQFit A AuCpaAeadDom c ρ) ∧
  (∀ v ∈ gsupp pqAuthPrimIface A (wireEval c ρ),
    ValLev L1 L2 L3 L4 L5 t sh v ∧ NatLN Nout t v)

private theorem evalCompLev_iter_aux {w L1 L2 L3 L4 L5 L hCap Ncur K de db : Nat}
    (hw64 : 64 ≤ w) (h123 : L1 + L2 + L3 ≤ L4) (h4 : L4 ≤ L) (h5 : L5 ≤ L)
    (hByteFit : Fits w (9 * (3000000 + 32 * L) + 1))
    {tight : Bool} {capG : AuthPTag → Nat}
    {Γ : List (Ty pqAtomicSig)} {tu : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ tu) (body : Comp pqAtomicOps pqAuthPrimIface (tu :: Γ) tu)
    (s1 b1 : TyLev tu) (ρ : Env Γ)
    (hK_cap : K ≤ hCap) (hK_fit : Fits w K)
    (hFitAll : Fits w (Ncur + (de + hCap * db)))
    (hall : tyAllowedB tu = true) (hok1 : tyLevOkB tu s1 = true)
    (hle : tyLevLeNormB tu b1 s1 = true)
    (he_fits : exprFitsW w sEnc e ρ)
    (he_s1 : ValLev L1 L2 L3 L4 L5 tu s1 (e.eval ρ) ∧ NatLN (Ncur + de) tu (e.eval ρ))
    (hstep : ∀ (Nstep : Nat) (a : tu.denote),
      Ncur + de ≤ Nstep →
      Nstep + db ≤ Ncur + (de + hCap * db) →
      ValLev L1 L2 L3 L4 L5 tu s1 a → NatLN Nstep tu a →
      CompSoundOut w L1 L2 L3 L4 L5 (Nstep + db) tight capG body b1 (.cons a ρ)) :
    CompSoundOut w L1 L2 L3 L4 L5 (Ncur + (de + hCap * db)) tight capG (.iter K e body) s1 ρ := by
  let A := nativeAnsAG pqAuthPrimAnsBridge capG
  have hreachGen : ∀ (j : Nat) (B : Nat) (x0 : tu.denote),
      Ncur + de ≤ B →
      B + j * db ≤ Ncur + (de + hCap * db) →
      ValLev L1 L2 L3 L4 L5 tu s1 x0 ∧ NatLN B tu x0 →
      ∀ a ∈ gsupp pqAuthPrimIface A
        (iterM (fun a => wireEval body (.cons a ρ)) j x0),
      ValLev L1 L2 L3 L4 L5 tu s1 a ∧ NatLN (B + j * db) tu a := by
    intro j
    induction j with
    | zero =>
        intro B x0 _ _ hx0 a ha
        simp only [iterM] at ha
        cases mem_gsupp_pure ha
        exact ⟨hx0.1, natLN_mono (by omega) tu _ hx0.2⟩
    | succ j ih =>
        intro B x0 hB0 hBend hx0 a ha
        simp only [iterM] at ha
        obtain ⟨z, hz, ha'⟩ := mem_gsupp_bind ha
        have hstep_B : B + db ≤ Ncur + (de + hCap * db) := by
          have : (j + 1) * db = db + j * db := by ring
          omega
        have hs := (hstep B x0 hB0 hstep_B hx0.1 hx0.2).2.2.2 z hz
        have hz_ok : ValLev L1 L2 L3 L4 L5 tu s1 z ∧ NatLN (B + db) tu z :=
          ⟨valLev_leNorm h123 tu b1 s1 z hle hs.1, hs.2⟩
        have hBend' : (B + db) + j * db ≤ Ncur + (de + hCap * db) := by
          have : (j + 1) * db = db + j * db := by ring
          omega
        have res := ih (B + db) z (by omega) hBend' hz_ok a ha'
        have heq : (B + db) + j * db ≤ B + (j + 1) * db := by
          have : (j + 1) * db = db + j * db := by ring
          omega
        exact ⟨res.1, natLN_mono heq tu a res.2⟩
  have hreach : ∀ j ≤ K, ∀ a ∈ gsupp pqAuthPrimIface A
      (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      ValLev L1 L2 L3 L4 L5 tu s1 a ∧ NatLN (Ncur + de + j * db) tu a := by
    intro j hj a ha
    have hmul : j * db ≤ hCap * db := Nat.mul_le_mul_right db (le_trans hj hK_cap)
    exact hreachGen j (Ncur + de) (e.eval ρ) le_rfl (by omega) he_s1 a ha
  refine ⟨⟨hK_fit, he_fits, fun j hj a ha => ?_⟩, fun j hj a ha => ?_,
    fun ht hL4 j hj a ha => ?_, fun v hv => ?_⟩
  · have hr := hreach j (Nat.le_of_lt hj) a ha
    have hle_j : (Ncur + de + j * db) + db ≤ Ncur + (de + hCap * db) := by
      have : (j + 1) * db ≤ hCap * db := Nat.mul_le_mul_right db (le_trans hj hK_cap)
      have : j * db + db = (j + 1) * db := by ring
      omega
    exact ⟨valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit (fits_mono (by omega) hFitAll)
      tu s1 a hall hok1 hr.1 hr.2,
      (hstep _ a (by omega) hle_j hr.1 hr.2).1⟩
  · have hr := hreach j (Nat.le_of_lt hj) a ha
    have hle_j : (Ncur + de + j * db) + db ≤ Ncur + (de + hCap * db) := by
      have : (j + 1) * db ≤ hCap * db := Nat.mul_le_mul_right db (le_trans hj hK_cap)
      have : j * db + db = (j + 1) * db := by ring
      omega
    exact (hstep _ a (by omega) hle_j hr.1 hr.2).2.1
  · have hr := hreach j (Nat.le_of_lt hj) a ha
    have hle_j : (Ncur + de + j * db) + db ≤ Ncur + (de + hCap * db) := by
      have : (j + 1) * db ≤ hCap * db := Nat.mul_le_mul_right db (le_trans hj hK_cap)
      have : j * db + db = (j + 1) * db := by ring
      omega
    exact (hstep _ a (by omega) hle_j hr.1 hr.2).2.2.1 ht hL4
  · have hr := hreach K le_rfl v hv
    have hmul : K * db ≤ hCap * db := Nat.mul_le_mul_right db hK_cap
    exact ⟨hr.1, natLN_mono (by omega) tu v hr.2⟩

private theorem evalCompLev_foldM_aux {w L1 L2 L3 L4 L5 L hCap Ncur K dl dz df : Nat}
    (hw64 : 64 ≤ w) (h123 : L1 + L2 + L3 ≤ L4) (h4 : L4 ≤ L) (h5 : L5 ≤ L)
    (hByteFit : Fits w (9 * (3000000 + 32 * L) + 1))
    {tight : Bool} {capG : AuthPTag → Nat}
    {Γ : List (Ty pqAtomicSig)} {ta tu : Ty pqAtomicSig}
    (l : Expr pqAtomicOps Γ (.list ta)) (z : Expr pqAtomicOps Γ tu)
    (f : Comp pqAtomicOps pqAuthPrimIface (ta :: tu :: Γ) tu)
    (sl : TyLev ta) (s1 b1 : TyLev tu) (ρ : Env Γ)
    (hK_cap : K ≤ hCap) (hK_fit : Fits w K)
    (hFitAll : Fits w (Ncur + (max dl dz + hCap * df)))
    (hall : tyAllowedB tu = true) (hok1 : tyLevOkB tu s1 = true)
    (hle : tyLevLeNormB tu b1 s1 = true)
    (hl_fits : exprFitsW w sEnc l ρ) (hz_fits : exprFitsW w sEnc z ρ)
    (hl_el : ∀ x ∈ l.eval ρ, ValLev L1 L2 L3 L4 L5 ta sl x ∧ NatLN (Ncur + max dl dz) ta x)
    (hz_s1 : ValLev L1 L2 L3 L4 L5 tu s1 (z.eval ρ) ∧ NatLN (Ncur + max dl dz) tu (z.eval ρ))
    (hstep : ∀ (Nstep : Nat) (x : ta.denote) (acc : tu.denote),
      Ncur + max dl dz ≤ Nstep →
      Nstep + df ≤ Ncur + (max dl dz + hCap * df) →
      ValLev L1 L2 L3 L4 L5 ta sl x → NatLN Nstep ta x →
      ValLev L1 L2 L3 L4 L5 tu s1 acc → NatLN Nstep tu acc →
      CompSoundOut w L1 L2 L3 L4 L5 (Nstep + df) tight capG f b1 (.cons x (.cons acc ρ))) :
    CompSoundOut w L1 L2 L3 L4 L5 (Ncur + (max dl dz + hCap * df)) tight capG (.foldM K l z f) s1 ρ := by
  let A := nativeAnsAG pqAuthPrimAnsBridge capG
  have hreach : ∀ (xs : List ta.denote) (B : Nat) (acc0 : tu.denote),
      Ncur + max dl dz ≤ B →
      B + xs.length * df ≤ Ncur + (max dl dz + hCap * df) →
      (∀ x ∈ xs, ValLev L1 L2 L3 L4 L5 ta sl x ∧ NatLN (Ncur + max dl dz) ta x) →
      ValLev L1 L2 L3 L4 L5 tu s1 acc0 ∧ NatLN B tu acc0 →
      ∀ v ∈ gsupp pqAuthPrimIface A
        (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) acc0 xs),
      ValLev L1 L2 L3 L4 L5 tu s1 v ∧ NatLN (B + xs.length * df) tu v := by
    intro xs
    induction xs with
    | nil =>
        intro B acc0 _ _ _ hacc v hv
        simp only [foldML] at hv
        cases mem_gsupp_pure hv
        simpa using hacc
    | cons x xs ih =>
        intro B acc0 hB0 hBend hxs hacc v hv
        simp only [foldML] at hv
        obtain ⟨acc1, hacc1, hv'⟩ := mem_gsupp_bind hv
        have hx := hxs x List.mem_cons_self
        have hstep_B : B + df ≤ Ncur + (max dl dz + hCap * df) := by
          simp only [List.length_cons] at hBend
          have : (xs.length + 1) * df = df + xs.length * df := by ring
          omega
        have hs1 := (hstep B x acc0 hB0 hstep_B hx.1 (natLN_mono hB0 ta x hx.2) hacc.1 hacc.2).2.2.2
          acc1 hacc1
        have hacc1_ok : ValLev L1 L2 L3 L4 L5 tu s1 acc1 ∧ NatLN (B + df) tu acc1 :=
          ⟨valLev_leNorm h123 tu b1 s1 acc1 hle hs1.1, hs1.2⟩
        have hBend' : (B + df) + xs.length * df ≤ Ncur + (max dl dz + hCap * df) := by
          simp only [List.length_cons] at hBend
          have : (xs.length + 1) * df = df + xs.length * df := by ring
          omega
        have res := ih (B + df) acc1 (by omega) hBend'
          (fun y hy => hxs y (List.mem_cons_of_mem x hy)) hacc1_ok v hv'
        have heq : (B + df) + xs.length * df ≤ B + (x :: xs).length * df := by
          simp only [List.length_cons]
          have : (xs.length + 1) * df = df + xs.length * df := by ring
          omega
        exact ⟨res.1, natLN_mono heq tu v res.2⟩
  have hAtJ : ∀ j < K, ∀ (x : ta.denote), (l.eval ρ)[j]? = some x →
      ∀ acc ∈ gsupp pqAuthPrimIface A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take j)),
      ValFitsW w sEnc tu acc ∧
      CompSoundOut w L1 L2 L3 L4 L5 ((Ncur + max dl dz + ((l.eval ρ).take j).length * df) + df)
        tight capG f b1 (.cons x (.cons acc ρ)) := by
    intro j hj x hxj acc hacc
    have hlen_j : ((l.eval ρ).take j).length ≤ j := List.length_take_le j (l.eval ρ)
    have hBend_j : (Ncur + max dl dz + ((l.eval ρ).take j).length * df) + df ≤
        Ncur + (max dl dz + hCap * df) := by
      have h1 : (((l.eval ρ).take j).length + 1) * df ≤ hCap * df :=
        Nat.mul_le_mul_right df (by omega)
      have h2 : ((l.eval ρ).take j).length * df + df = (((l.eval ρ).take j).length + 1) * df := by ring
      omega
    have hr := hreach ((l.eval ρ).take j) (Ncur + max dl dz) (z.eval ρ) le_rfl (by omega)
      (fun y hy => hl_el y (List.mem_of_mem_take hy)) hz_s1 acc hacc
    have hx_mem : x ∈ l.eval ρ := List.mem_of_getElem? hxj
    have hx := hl_el x hx_mem
    let Bstep := Ncur + max dl dz + ((l.eval ρ).take j).length * df
    exact ⟨valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit (fits_mono (by omega) hFitAll)
      tu s1 acc hall hok1 hr.1 hr.2,
      hstep Bstep x acc (by omega) hBend_j hx.1 (natLN_mono (by omega) ta x hx.2) hr.1 hr.2⟩
  refine ⟨⟨hK_fit, hl_fits, hz_fits, fun j hj x hxj acc hacc => ?_⟩,
    fun j hj x hxj acc hacc => (hAtJ j hj x hxj acc hacc).2.2.1,
    fun ht hL4 j hj x hxj acc hacc => (hAtJ j hj x hxj acc hacc).2.2.2.1 ht hL4,
    fun v hv => ?_⟩
  · have h := hAtJ j hj x hxj acc hacc
    exact ⟨h.1, h.2.1⟩
  · have hlen_K : ((l.eval ρ).take K).length ≤ hCap :=
      le_trans (List.length_take_le K (l.eval ρ)) hK_cap
    have hmul_K : ((l.eval ρ).take K).length * df ≤ hCap * df := Nat.mul_le_mul_right df hlen_K
    have hr := hreach ((l.eval ρ).take K) (Ncur + max dl dz) (z.eval ρ) le_rfl (by omega)
      (fun y hy => hl_el y (List.mem_of_mem_take hy)) hz_s1 v hv
    exact ⟨hr.1, natLN_mono (by omega) tu v hr.2⟩

/-- Joint soundness of `evalCompLev` + `compGrow` + `maxConstC` + `maxIterC` with default
heartbeats (`< 200,000`). -/
theorem evalCompLev_sound {w L1 L2 L3 L4 L5 L M N hCap spqrSendCap : Nat}
    {tight : Bool} {capG : AuthPTag → Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h123 : L1 + L2 + L3 ≤ L4) (h4 : L4 ≤ L) (h5 : L5 ≤ L)
    (hBMaxN : 3000000 + 32 * L ≤ N) (h2pow32N : 2 ^ 32 ≤ N)
    (hMN : M ≤ N) (hhCapN : hCap ≤ N)
    (hByteFit : Fits w (9 * (3000000 + 32 * L) + 1))
    (hOpFit : Fits w (opFitsK * w * (3000000 + 32 * L + 30)))
    (hMode : (spqrSendCap = 932068 ∧ capG = auAuthPrimCapG authAnsCap) ∨
             (spqrSendCap = 33334 ∧ capG = auCpaTightCapG)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
      (ε : CtxLev Γ) (sh : TyLev t) (d Ncur : Nat) (ρ : Env Γ),
      N ≤ Ncur → Fits w (Ncur + d) →
      ε.okB = true →
      evalCompLev spqrSendCap tight ε c = some sh →
      compGrow hCap c = some d →
      omaxOk M (maxConstC c) →
      omaxOk hCap (maxIterC c) →
      EnvLev L1 L2 L3 L4 L5 ε ρ →
      EnvLN Ncur ρ →
      CompSoundOut w L1 L2 L3 L4 L5 (Ncur + d) tight capG c sh ρ := by
  have hE := @evalExprLev_sound w L1 L2 L3 L4 L5 L M N hw64 hw192 h123 h4 h5 hBMaxN h2pow32N hMN hByteFit hOpFit
  intro Γ t c
  induction c with
  | ret e =>
      intro ε sh d Ncur ρ hNN hf hε hc hd hm _ hlev hln
      have re := hE e ε sh d Ncur ρ hNN hf hε hc hd hm hlev hln
      exact ⟨re.2.2, trivial, fun _ _ => trivial, fun v hv => by cases mem_gsupp_pure hv; exact ⟨re.1, re.2.1⟩⟩
  | @bind _ ta tu c k ihc ihk =>
      intro ε sh d Ncur ρ hNN hf hε hc hd hm hi hlev hln
      dsimp only [evalCompLev, compGrow] at hc hd
      rw [maxConstC, omaxOk_omax] at hm; rw [maxIterC, omaxOk_omax] at hi
      opt_some hc hc1 sc (evalCompLev spqrSendCap tight ε c)
      obtain ⟨dc, dk, hdc, hdk, rfl⟩ := oMap2_eq_some hd
      have rc := ihc ε sc dc Ncur ρ hNN (fits_mono (by omega) hf) hε hc1 hdc hm.1 hi.1 hlev hln
      have hrc_ok := evalCompLev_okB spqrSendCap tight c ε sc hε hc1
      have hε' := ctxLev_cons_okB sc ε hrc_ok.1 hrc_ok.2 hε
      have hk_at : ∀ x ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c ρ),
          ValFitsW w sEnc ta x ∧
          CompSoundOut w L1 L2 L3 L4 L5 ((Ncur + dc) + dk) tight capG k sh (.cons x ρ) := fun x hx =>
        let rx := rc.2.2.2 x hx
        ⟨valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit (fits_mono (by omega) hf) ta sc x hrc_ok.1 hrc_ok.2 rx.1 rx.2,
         ihk (.cons sc ε) sh dk (Ncur + dc) (.cons x ρ) (by omega) (by simpa [Nat.add_assoc] using hf)
           hε' hc hdk hm.2 hi.2 ⟨rx.1, hlev⟩ ⟨rx.2, envLN_mono (by omega) ρ hln⟩⟩
      exact ⟨⟨rc.1, fun x hx => ⟨(hk_at x hx).1, (hk_at x hx).2.1⟩⟩,
        ⟨rc.2.1, fun x hx => (hk_at x hx).2.2.1⟩,
        fun ht hL4 => ⟨rc.2.2.1 ht hL4, fun x hx => (hk_at x hx).2.2.2.1 ht hL4⟩,
        fun v hv => by
          obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
          have rv := (hk_at x hx).2.2.2.2 v hv'; exact ⟨rv.1, by simpa [Nat.add_assoc] using rv.2⟩⟩
  | @ite _ tu b c d ihc ihd =>
      intro ε sh dg Ncur ρ hNN hf hε hc hd hm hi hlev hln; dsimp only [evalCompLev, compGrow] at hc hd
      rw [maxConstC, omaxOk_omax, omaxOk_omax] at hm; rw [maxIterC, omaxOk_omax] at hi
      opt_some hc hb sb (evalExprLev ε b); opt_some hc hc1 sc (evalCompLev spqrSendCap tight ε c)
      opt_some hc hd1 sd (evalCompLev spqrSendCap tight ε d); cases hc
      obtain ⟨db, dc, dd, hdb, hdc, hdd, rfl⟩ := oMap3_eq_some hd
      have rb := hE b ε sb db Ncur ρ hNN (fits_mono (by omega) hf) hε hb hdb hm.1 hlev hln
      dsimp only [CompSoundOut, compFitsW, compQFit, wireEval]; split
      · have rc := ihc ε sc dc Ncur ρ hNN (fits_mono (by omega) hf) hε hc1 hdc hm.2.1 hi.1 hlev hln
        exact ⟨⟨rb.2.2, rc.1⟩, rc.2.1, rc.2.2.1, fun v hv =>
          ⟨valLev_join_left tu sc sd v (rc.2.2.2 v hv).1, natLN_mono (by omega) tu v (rc.2.2.2 v hv).2⟩⟩
      · have rd := ihd ε sd dd Ncur ρ hNN (fits_mono (by omega) hf) hε hd1 hdd hm.2.2 hi.2 hlev hln
        exact ⟨⟨rb.2.2, rd.1⟩, rd.2.1, rd.2.2.1, fun v hv =>
          ⟨valLev_join_right tu sc sd v (rd.2.2.2 v hv).1, natLN_mono (by omega) tu v (rd.2.2.2 v hv).2⟩⟩
  | @caseOpt _ ta tu e n s ihn ihs =>
      intro ε sh dg Ncur ρ hNN hf hε hc hd hm hi hlev hln; dsimp only [evalCompLev, compGrow] at hc hd
      rw [maxConstC, omaxOk_omax, omaxOk_omax] at hm; rw [maxIterC, omaxOk_omax] at hi
      opt_some hc he se (evalExprLev ε e); opt_some hc hn sn (evalCompLev spqrSendCap tight ε n)
      opt_some hc hs ss (evalCompLev spqrSendCap tight (CtxLev.cons (t := ta) se ε) s); cases hc
      obtain ⟨de, dn, ds, hde, hdn, hds, rfl⟩ := oMap3_eq_some hd
      have re := hE e ε se de Ncur ρ hNN (fits_mono (by omega) hf) hε he hde hm.1 hlev hln
      have hre_ok := evalExprLev_okB e ε se hε he
      dsimp only [CompSoundOut, compFitsW, compQFit, wireEval]
      cases hev : e.eval ρ with
      | none =>
          have rn := ihn ε sn dn Ncur ρ hNN (fits_mono (by omega) hf) hε hn hdn hm.2.1 hi.1 hlev hln
          exact ⟨⟨re.2.2, rn.1⟩, rn.2.1, rn.2.2.1, fun v hv =>
            ⟨valLev_join_left tu sn ss v (rn.2.2.2 v hv).1, natLN_mono (by omega) tu v (rn.2.2.2 v hv).2⟩⟩
      | some x =>
          have re1 := re.1; have re2 := re.2.1; rw [hev] at re1 re2
          have rs := ihs _ ss ds (Ncur + de) (.cons x ρ) (by omega) (fits_mono (by omega) hf)
            (ctxLev_cons_okB se ε hre_ok.1 hre_ok.2 hε) hs hds hm.2.2 hi.2 ⟨re1, hlev⟩ ⟨re2, envLN_mono (by omega) ρ hln⟩
          exact ⟨⟨re.2.2, rs.1⟩, rs.2.1, rs.2.2.1, fun v hv =>
            ⟨valLev_join_right tu sn ss v (rs.2.2.2 v hv).1, natLN_mono (by omega) tu v (rs.2.2.2 v hv).2⟩⟩
  | @caseSum _ tl tr tu e l r ihl ihr =>
      intro ε sh dg Ncur ρ hNN hf hε hc hd hm hi hlev hln; dsimp only [evalCompLev, compGrow] at hc hd
      rw [maxConstC, omaxOk_omax, omaxOk_omax] at hm; rw [maxIterC, omaxOk_omax] at hi
      opt_some hc he se (evalExprLev ε e); rcases se with ⟨sl, sr⟩
      opt_some hc hl sa (evalCompLev spqrSendCap tight (.cons sl ε) l)
      opt_some hc hr sb (evalCompLev spqrSendCap tight (.cons sr ε) r); cases hc
      obtain ⟨de, dl, dr, hde, hdl, hdr, rfl⟩ := oMap3_eq_some hd
      have re := hE e ε (sl, sr) de Ncur ρ hNN (fits_mono (by omega) hf) hε he hde hm.1 hlev hln
      have ⟨h1, h2⟩ := evalExprLev_okB e ε (sl, sr) hε he
      simp only [tyAllowedB, tyLevOkB, Bool.and_eq_true] at h1 h2
      dsimp only [CompSoundOut, compFitsW, compQFit, wireEval]
      cases hev : e.eval ρ with
      | inl x =>
          have re1 := re.1; have re2 := re.2.1; rw [hev] at re1 re2
          have rl := ihl _ sa dl (Ncur + de) (.cons x ρ) (by omega) (fits_mono (by omega) hf)
            (by simp [CtxLev.okB, h1.1, h2.1, hε]) hl hdl hm.2.1 hi.1 ⟨re1, hlev⟩ ⟨re2, envLN_mono (by omega) ρ hln⟩
          exact ⟨⟨re.2.2, rl.1⟩, rl.2.1, rl.2.2.1, fun v hv =>
            ⟨valLev_join_left tu sa sb v (rl.2.2.2 v hv).1, natLN_mono (by omega) tu v (rl.2.2.2 v hv).2⟩⟩
      | inr y =>
          have re1 := re.1; have re2 := re.2.1; rw [hev] at re1 re2
          have rr := ihr _ sb dr (Ncur + de) (.cons y ρ) (by omega) (fits_mono (by omega) hf)
            (by simp [CtxLev.okB, h1.2, h2.2, hε]) hr hdr hm.2.2 hi.2 ⟨re1, hlev⟩ ⟨re2, envLN_mono (by omega) ρ hln⟩
          exact ⟨⟨re.2.2, rr.1⟩, rr.2.1, rr.2.2.1, fun v hv =>
            ⟨valLev_join_right tu sa sb v (rr.2.2.2 v hv).1, natLN_mono (by omega) tu v (rr.2.2.2 v hv).2⟩⟩
  | sample tag e =>
      intro ε sh d Ncur ρ hNN hf hε hc hd hm _ hlev hln; dsimp only [evalCompLev, compGrow] at hc hd
      opt_some hc he se (evalExprLev ε e)
      cases tag with
      | bool =>
          cases hc; have re := hE e ε se d Ncur ρ hNN hf hε he hd hm hlev hln
          exact ⟨⟨re.2.2, fun _ _ => trivial⟩, trivial, fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
      | index K =>
          cases hc; rw [maxConstC, omaxOk_omax] at hm
          have re := hE e ε se d Ncur ρ hNN hf hε he hd hm.2 hlev hln
          have hKN : K ≤ Ncur + d := le_trans hm.1 (le_trans hMN (by omega))
          exact ⟨⟨re.2.2, fun x hx => fits_mono (le_trans (sampleIndex_mem_le hx) hKN) hf⟩,
            trivial, fun _ _ => trivial,
            fun v hv => ⟨trivial, le_trans (sampleIndex_mem_le (gsupp_coins_subset _ _ hv)) hKN⟩⟩
      | base b =>
          cases b <;> try cases hc
          all_goals
            have re := hE e ε se d Ncur ρ hNN hf hε he hd hm hlev hln
            exact ⟨⟨re.2.2, fun x _ =>
              valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit hf _ () x rfl rfl trivial trivial⟩,
              trivial, fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  | query g e =>
      intro ε sh d Ncur ρ hNN hf hε hc hd hm _ hlev hln; dsimp only [evalCompLev, compGrow] at hc hd
      opt_some hc he se (evalExprLev ε e); split_ifs at hc with hq; cases hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      have re := hE e ε se d Ncur ρ hNN hf hε he hd hm hlev hln
      have hchk := checkQueryLev_sound h123 tight g se (e.eval ρ) re.1 hq.1
      have hcod_ok := queryOutLev_okB hq.2 g
      exact ⟨⟨re.2.2, fun y hy =>
          let hs := queryOutLev_sound (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) (L5 := L5) (N := Ncur + d) hMode g (e.eval ρ) y hy
          valFitsW_of_lev_ln hw64 h123 h4 h5 hByteFit hf _ _ y hcod_ok.1 hcod_ok.2 hs.1 hs.2⟩,
        hchk.1, hchk.2, fun y hy =>
          queryOutLev_sound (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) (L5 := L5) (N := Ncur + d) hMode g (e.eval ρ) y
            (gsupp_query_inr_subset _ g _ hy)⟩
  | @iter _ tu K e body ihb =>
      intro ε sh d Ncur ρ hNN hf hε hc hd hm hi hlev hln; dsimp only [evalCompLev, compGrow] at hc hd
      rw [maxConstC, omaxOk_omax, omaxOk_omax] at hm; rw [maxIterC, omaxOk_omax] at hi
      opt_some hc he s0 (evalExprLev ε e); opt_some hc hb0 b0 (evalCompLev spqrSendCap tight (.cons s0 ε) body)
      opt_some hc hb1 b1 (evalCompLev spqrSendCap tight (.cons (tyLevJoin tu s0 b0) ε) body)
      split_ifs at hc with hle; cases hc; obtain ⟨de, db, hde, hdb, rfl⟩ := oMap2_eq_some hd
      have re := hE e ε s0 de Ncur ρ hNN (fits_mono (by omega) hf) hε he hde hm.2.1 hlev hln
      have hre_ok := evalExprLev_okB e ε s0 hε he
      have hrb0_ok := evalCompLev_okB spqrSendCap tight body _ b0 (ctxLev_cons_okB s0 ε hre_ok.1 hre_ok.2 hε) hb0
      have hs1_ok := tyLevJoin_okB tu s0 b0 hre_ok.2 hrb0_ok.2
      exact evalCompLev_iter_aux hw64 h123 h4 h5 hByteFit e body _ b1 ρ hi.1
        (fits_mono (le_trans hi.1 (le_trans hhCapN (by omega))) hf) hf hre_ok.1 hs1_ok hle re.2.2
        ⟨valLev_join_left tu s0 b0 _ re.1, re.2.1⟩ fun Nstep a hNstep hStepFit ha_lev ha_ln =>
          ihb _ b1 db Nstep (.cons a ρ) (by omega) (fits_mono hStepFit hf)
            (ctxLev_cons_okB (tyLevJoin tu s0 b0) ε hre_ok.1 hs1_ok hε) hb1 hdb hm.2.2 hi.2
            ⟨ha_lev, hlev⟩ ⟨ha_ln, envLN_mono (by omega) ρ hln⟩
  | @findM _ ta K l p ihp =>
      intro ε sh d Ncur ρ hNN hf hε hc hd hm hi hlev hln; dsimp only [evalCompLev, compGrow] at hc hd
      rw [maxConstC, omaxOk_omax, omaxOk_omax] at hm
      opt_some hc hl sl (evalExprLev ε l); opt_some hc hp sp (evalCompLev spqrSendCap tight (CtxLev.cons (t := ta) sl ε) p)
      have h_eq := Option.some.inj hc; subst sh; obtain ⟨dl, dp, hdl, hdp, rfl⟩ := oMap2_eq_some hd
      have rl := hE l ε sl dl Ncur ρ hNN (fits_mono (by omega) hf) hε hl hdl hm.2.1 hlev hln
      have hrl_ok := evalExprLev_okB l ε sl hε hl
      have hp_at : ∀ x ∈ (l.eval ρ).take K,
          CompSoundOut w L1 L2 L3 L4 L5 ((Ncur + dl) + dp) tight capG p sp (.cons x ρ) := fun x hx =>
        ihp _ sp dp (Ncur + dl) (.cons x ρ) (by omega) (by simpa [Nat.add_assoc] using hf)
          (ctxLev_cons_okB sl ε hrl_ok.1 hrl_ok.2 hε) hp hdp hm.2.2 hi
          ⟨rl.1 x (List.mem_of_mem_take hx), hlev⟩ ⟨rl.2.1.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) ρ hln⟩
      exact ⟨⟨fits_mono (le_trans hm.1 (le_trans hMN (by omega))) hf, rl.2.2, fun x hx => (hp_at x hx).1⟩,
        fun x hx => (hp_at x hx).2.1, fun ht hL4 x hx => (hp_at x hx).2.2.1 ht hL4, fun v hv => by
          rcases v with _ | x
          · exact ⟨trivial, trivial⟩
          · have hx := List.mem_of_mem_take (gsupp_findML_mem _ _ _ x hv)
            exact ⟨rl.1 x hx, natLN_mono (by omega) ta x (rl.2.1.2 x hx)⟩⟩
  | @anyM _ ta K l p ihp =>
      intro ε sh d Ncur ρ hNN hf hε hc hd hm hi hlev hln; dsimp only [evalCompLev, compGrow] at hc hd
      rw [maxConstC, omaxOk_omax, omaxOk_omax] at hm
      opt_some hc hl sl (evalExprLev ε l); opt_some hc hp sp (evalCompLev spqrSendCap tight (CtxLev.cons (t := ta) sl ε) p)
      cases hc; obtain ⟨dl, dp, hdl, hdp, rfl⟩ := oMap2_eq_some hd
      have rl := hE l ε sl dl Ncur ρ hNN (fits_mono (by omega) hf) hε hl hdl hm.2.1 hlev hln
      have hrl_ok := evalExprLev_okB l ε sl hε hl
      have hp_at : ∀ x ∈ (l.eval ρ).take K,
          CompSoundOut w L1 L2 L3 L4 L5 ((Ncur + dl) + dp) tight capG p sp (.cons x ρ) := fun x hx =>
        ihp _ sp dp (Ncur + dl) (.cons x ρ) (by omega) (by simpa [Nat.add_assoc] using hf)
          (ctxLev_cons_okB sl ε hrl_ok.1 hrl_ok.2 hε) hp hdp hm.2.2 hi
          ⟨rl.1 x (List.mem_of_mem_take hx), hlev⟩ ⟨rl.2.1.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) ρ hln⟩
      exact ⟨⟨fits_mono (le_trans hm.1 (le_trans hMN (by omega))) hf, rl.2.2, fun x hx => (hp_at x hx).1⟩,
        fun x hx => (hp_at x hx).2.1, fun ht hL4 x hx => (hp_at x hx).2.2.1 ht hL4, fun _ _ => ⟨trivial, trivial⟩⟩
  | mapM _ _ _ _ | consumeFirstM _ _ _ _ _ => intro _ _ _ _ _ _ _ _ hc _ _ _ _ _; cases hc
  | @foldM _ ta tu K l z f ihf =>
      intro ε sh d Ncur ρ hNN hf hε hc hd hm hi hlev hln; dsimp only [evalCompLev, compGrow] at hc hd
      rw [maxConstC, omaxOk_omax, omaxOk_omax, omaxOk_omax] at hm; rw [maxIterC, omaxOk_omax] at hi
      opt_some hc hl sl (evalExprLev ε l); opt_some hc hz s0 (evalExprLev ε z)
      opt_some hc hb0 b0 (evalCompLev spqrSendCap tight (CtxLev.cons (t := ta) sl (.cons s0 ε)) f)
      opt_some hc hb1 b1 (evalCompLev spqrSendCap tight (CtxLev.cons (t := ta) sl (.cons (tyLevJoin tu s0 b0) ε)) f)
      split_ifs at hc with hle; cases hc; obtain ⟨dl, dz, df, hdl, hdz, hdf, rfl⟩ := oMap3_eq_some hd
      have rl := hE l ε sl dl Ncur ρ hNN (fits_mono (by omega) hf) hε hl hdl hm.2.1 hlev hln
      have rz := hE z ε s0 dz Ncur ρ hNN (fits_mono (by omega) hf) hε hz hdz hm.2.2.1 hlev hln
      have hrl_ok := evalExprLev_okB l ε sl hε hl; have hrz_ok := evalExprLev_okB z ε s0 hε hz
      have hrb0_ok := evalCompLev_okB spqrSendCap tight f _ b0
        (ctxLev_cons_okB sl (CtxLev.cons s0 ε) hrl_ok.1 hrl_ok.2 (ctxLev_cons_okB s0 ε hrz_ok.1 hrz_ok.2 hε)) hb0
      have hs1_ok := tyLevJoin_okB tu s0 b0 hrz_ok.2 hrb0_ok.2
      exact evalCompLev_foldM_aux hw64 h123 h4 h5 hByteFit l z f sl _ b1 ρ hi.1
        (fits_mono (le_trans hi.1 (le_trans hhCapN (by omega))) hf) hf hrz_ok.1 hs1_ok hle rl.2.2 rz.2.2
        (fun x hx => ⟨rl.1 x hx, natLN_mono (by omega) ta x (rl.2.1.2 x hx)⟩)
        ⟨valLev_join_left tu s0 b0 _ rz.1, natLN_mono (by omega) tu _ rz.2.1⟩
        fun Nstep x acc hNstep hStepFit hx_lev hx_ln hacc_lev hacc_ln =>
          ihf _ b1 df Nstep (.cons x (.cons acc ρ)) (by omega) (fits_mono hStepFit hf)
            (ctxLev_cons_okB sl (CtxLev.cons (tyLevJoin tu s0 b0) ε) hrl_ok.1 hrl_ok.2
              (ctxLev_cons_okB (tyLevJoin tu s0 b0) ε hrz_ok.1 hs1_ok hε))
            hb1 hdf hm.2.2.2 hi.2 ⟨hx_lev, hacc_lev, hlev⟩ ⟨hx_ln, hacc_ln, envLN_mono (by omega) ρ hln⟩

end Soundness

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaLev
