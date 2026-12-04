/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# Clamped Init, Static Certs, & Unified State/Response Invariants (`ActiveStateBounds`)

Untrusted, proof-side only (`std3` axioms only). Establishes the structural state and response
invariants for the two native `pqAtomicOps` HNDL reductions:

1. **O(1)-clamped `KemIndCca` init (`hndlKemCcaClampedInitC`, `hndlKemCcaClampedRed`) & static
   query-tag / literal-width certificates (§1):**
   - Clamps arbitrary wire-length challenge inputs `(pkStar, ctStar, ssStar)` (`|encode x| ≤ nIO`)
     to `([], [], [])` unless `(1568, 1568, 32)` bytes, acting as exact identity on `KemCcaInHonest`
     (`eval_hndlKemCcaClampedRed_eq_of_honest`).
   - Certifies `RedQueriesIn (HndlKemCcaQueryTag tightWidths)` and
     `RedQueriesIn (HndlHkdfPrfQueryTag tightWidths)` (ruling out unused `FirstMsgPTag`s).
   - Certifies `compLitW` totals `≤ 5031000` (`KemCca`) and `≤ 5409300` (`HkdfPrf`) for `b.q_total ≤ 2 ^ 192`.
2. **Word-width arithmetic, `KeyIndQuery` byte lengths, & oracle-answer byte bounds (§2):**
   - Derives `activeMOn`, `activeMSend * activeMSpk + activeMSend + 1`, `hndlMaxConst + 1`, and
     `opFitsK * w * (nIO + 2 ^ 20)` fits directly from `RAMWidthOK w (2 * pqxdhRAMTimeMin ...) nIO`.
   - Extracts `≤ n / 9` byte bounds on all `KeyIndQuery` wire fields and `≤ 14563` (native) /
     exact (`32 / 64 / 1568 / 3168` honest) bounds on oracle answers.
3. **Unified `HndlStateInv`, `HndlRespInv`, & `HndlRespHonest` invariants (§3):**
   - Proves `init` establishes and `handle` preserves `HndlStateInv` along `gsupp` under both
     `hndl*NativeAns keyIndAnsCap` (`byteCap = 14563`) and honest answers (`byteCap = 3168`,
     yielding `HndlRespHonest`).
   - Proves exact wire bit-length bounds: `≤ nIO + 10000000` for `hndlKeyIndRSer_time_le_tsMax`
     (worst-case) and `≤ hndlKeyIndAnsBound S b n` for `HndlRAMHandleChainHonestResp` (honest).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ramWireMax)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp Comp CostedReduction Env Expr FinT Iface PB
  PU32 Ty UniformSamplerTag Var bundleT drKeyT hdrT keyIndQT keyIndRT pqAtomicOps pqAtomicSig
  pqKeyIndCodec sidT bits)
open _root_.SignalPqxdh (Bytes KeyIndQuery KeyIndResponse PreKeyBundleInput QueryBudget Setup
  SetupFits32 keyIndSpec kyberCtLen kyberPkLen primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Hndl (hkdfPrfSpec hndlHkdfPrfQueryBudget hndlKemDecQueryBudget
  hndlKeyIndAnsBound hndlKeyIndAnsBudget hndlKeyIndIOBound kemCcaSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_prod_length
  encode_uint8_length)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_drKey_len_of_32
  encode_option_none_len encode_option_some_len encode_uint32_pqxdh_len encode_uint32_session_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (KStats compKSB compKS_bounds_of_ksb)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (stepCostBudgetRAM_decomp
  stepCostBudgetSplitRAM_decomp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK
  q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  keyIndGame_registerKey_len_le keyIndGame_roQuery_len_le preKeyBundle_bytes_encode_len_ge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (HkdfPrfAnsHonest KemCcaAnsHonest KemCcaInHonest
  hkdfPrfOracle kemCcaOracle pqHkdfPrfAnsBridge pqHkdfPrfIface pqKemCcaAnsBridge pqKemCcaIface)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (hndlKeyIndRSer hndlKeyIndRSer_bits)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (HndlHkdfPrfQueryTag HndlKemCcaQueryTag
  hndlHkdfPrfNativeAns hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (acceptCoreC activeMDh activeMId activeMOn
  activeMOpk activeMRecv activeMSend activeMSess activeMSpk bindV canonAuthPTagTightB canonChalTagB
  compConstsLe compLitW_le_of_constsLe compQueriesInB corruptIKArm eEmptyPb eFinVal ePbLen
  exprConstsLe genChalSlotsC genNormalSlotsC genOPKArm genSpkArm hkdfPrfDecPlug hkdfPrfInitPlug
  hndlFinishC hndlHkdfPrfActiveRed hndlHkdfPrfActiveRed_constsLe hndlHkdfPrfActiveRed_finish_ksb
  hndlHkdfPrfActiveRed_handle_ksb hndlHkdfPrfActiveRed_init_ksb hndlHkdfPrfActiveRed_opsB
  hndlHkdfPrfHandleC hndlHkdfPrfInitC hndlKemCcaActiveRed hndlKemCcaActiveRed_constsLe
  hndlKemCcaActiveRed_finish_ksb hndlKemCcaActiveRed_handle_ksb hndlKemCcaActiveRed_init_ksb
  hndlKemCcaActiveRed_opsB hndlKemCcaHandleC hndlKemCcaInitC hndlMaxConst hndlStateT hv initPrinArm
  initSessT initiateCoreC kemCcaDecPlug kemCcaInitPlug kemChalInT kemSlotT letV mkState opkEntryT
  partnerKeysT pqOp prfCacheEntryT prinEntryT registerKeyArm respSessT revealDhSecretsArm
  revealSessionKeyArm revealSpkSkArm roQueryArm sampBool sampIndex seenTripleT spkEntryT
  testSessionArm)

/-! ## §1. O(1)-Clamped `KemIndCca` Init & Static Certificates -/

section ClampedAndStatic

/-- O(1)-clamped `init` phase for `hndlKemCcaClampedRed`: checks `(1568, 1568, 32)` byte lengths
via `ePbLen` (13 RAM steps independent of `nIO`); replaces any out-of-range wire input with
`([], [], [])`, while remaining observationally identical on every `KemCcaInHonest` input. -/
@[expose] def hndlKemCcaClampedInitC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqKemCcaIface [kemChalInT] (.prod .unit (hndlStateT S)) :=
  let chal : Var [kemChalInT] kemChalInT := .zero
  letV (.ite (.and (.eqN (ePbLen 1568 (.fst (hv chal))) (.nat kyberPkLen))
             (.and (.eqN (ePbLen 1568 (.fst (.snd (hv chal)))) (.nat kyberCtLen))
                   (.eqN (ePbLen 32 (.snd (.snd (hv chal)))) (.nat 32))))
         (hv chal)
         (.pair (eEmptyPb 1568) (.pair (eEmptyPb 1568) (eEmptyPb 32)))) fun safeChal =>
  bindV sampBool fun secb =>
  bindV (sampIndex (max (activeMSpk S b) 1)) fun bStar =>
  bindV (sampIndex (max (activeMSend S b) 1)) fun sStar =>
  let st0 := mkState (S := S) .nil .nil .nil .nil .nil .nil .nil .nil .nil
    (hv secb) (hv bStar) (hv sStar) (hv safeChal)
    (.nat 0) (.nat 0) (.nat 0) (.nat 0) (.nat (hndlKemDecQueryBudget S b)) .nil
  .ret (.pair .unit st0)

/-- O(1)-clamped `KemIndCca` active reduction (identical `σ`, `handle`, `finish` to
`hndlKemCcaActiveRed`). -/
@[expose] def hndlKemCcaClampedRed (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    CostedReduction pqAtomicOps pqKemCcaIface (keyIndSpec S) (pqKeyIndCodec S)
      kemChalInT .unit .bool .bool where
  σ := hndlStateT S
  init := hndlKemCcaClampedInitC S b
  handle := hndlKemCcaHandleC S b roMode allowRevealDh
  finish := hndlFinishC S b hybridCheck

/-- Exact `Comp.eval` identity between `hndlKemCcaClampedInitC` and `hndlKemCcaInitC` on any
honest challenge input `KemCcaInHonest x`. -/
theorem eval_hndlKemCcaClampedInitC_eq_of_honest (S : Setup) (b : QueryBudget)
    {x : Bytes × Bytes × Bytes} (hx : KemCcaInHonest x) :
    (hndlKemCcaClampedInitC S b).eval (.cons x .nil) =
      (hndlKemCcaInitC S b).eval (.cons x .nil) := by
  obtain ⟨hPk, hCt, hSs⟩ := hx
  have hCond :
      (Expr.ite (.and (.eqN (ePbLen 1568 (.fst (hv (.zero : Var [kemChalInT] kemChalInT)))) (.nat kyberPkLen))
                 (.and (.eqN (ePbLen 1568 (.fst (.snd (hv (.zero : Var [kemChalInT] kemChalInT))))) (.nat kyberCtLen))
                       (.eqN (ePbLen 32 (.snd (.snd (hv (.zero : Var [kemChalInT] kemChalInT))))) (.nat 32))))
        (hv (.zero : Var [kemChalInT] kemChalInT))
        (.pair (eEmptyPb 1568) (.pair (eEmptyPb 1568) (eEmptyPb 32)))).eval (.cons (t := kemChalInT) x .nil) = x := by
    simp only [Expr.eval, ePbLen, pqOp, hv, ActiveProgs.HExt.wk, Env.get, pqAtomicOps,
      AtomicPureOp.eval, hPk, hCt, hSs, decide_true, Bool.and_self, ↓reduceIte]
  unfold hndlKemCcaClampedInitC hndlKemCcaInitC letV
  simp only [Comp.eval, pure_bind, hCond]
  rfl

/-- Exact `CostedReduction.eval` identity on every `KemCcaInHonest x`. -/
theorem eval_hndlKemCcaClampedRed_eq_of_honest (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (Adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    {x : Bytes × Bytes × Bytes} (hx : KemCcaInHonest x) :
    (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).eval Adv x =
      (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).eval Adv x := by
  unfold CostedReduction.eval CostedReduction.impl
  change ((hndlKemCcaClampedInitC S b).eval (.cons x .nil) >>= _) =
    ((hndlKemCcaInitC S b).eval (.cons x .nil) >>= _)
  rw [eval_hndlKemCcaClampedInitC_eq_of_honest S b hx]
  rfl

private theorem clampedInit_opsB (S : Setup) (b : QueryBudget) :
    compOpsB pqMFOpB (hndlKemCcaClampedInitC S b) = true := by
  as_aux_lemma => kernel_rfl

private theorem clampedInit_ksb (S : Setup) (b : QueryBudget) :
    compKSB ⟨110, 1800, 4, 0, 12000⟩ (hndlKemCcaClampedInitC S b) = true := by
  as_aux_lemma => kernel_rfl

private theorem clampedInit_queriesInB (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB kemCcaOracle) (hndlKemCcaClampedInitC S b) = true := by
  as_aux_lemma => kernel_rfl

theorem hndlKemCcaClampedRed_opsB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    redOpsB pqMFOpB (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck) = true := by
  have h := hndlKemCcaActiveRed_opsB S b roMode allowRevealDh hybridCheck
  simp only [redOpsB, hndlKemCcaActiveRed, hndlKemCcaClampedRed, Bool.and_eq_true] at h ⊢
  exact ⟨clampedInit_opsB S b, h.2.1, h.2.2⟩

theorem hndlKemCcaClampedRed_init_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨110, 1800, 4, 0, 12000⟩
      (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).init = true :=
  clampedInit_ksb S b

theorem hndlKemCcaClampedRed_handle_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨11500, 200000, 32, 75, 860000⟩
      (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).handle = true :=
  hndlKemCcaActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck

theorem hndlKemCcaClampedRed_finish_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨1300, 15000, 1, 0, 96000⟩
      (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).finish = true :=
  hndlKemCcaActiveRed_finish_ksb S b roMode allowRevealDh hybridCheck

theorem hndlKemCcaClampedRed_constsLe (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    let R := hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck
    compConstsLe (hndlMaxConst S b) R.init ∧
    compConstsLe (hndlMaxConst S b) R.handle ∧
    compConstsLe (hndlMaxConst S b) R.finish := by
  have h := hndlKemCcaActiveRed_constsLe S b roMode allowRevealDh hybridCheck
  refine ⟨?_, h.2.1, h.2.2⟩
  have hle : 0 ≤ hndlMaxConst S b ∧ 32 ≤ hndlMaxConst S b ∧ kyberPkLen ≤ hndlMaxConst S b ∧
      kyberCtLen ≤ hndlMaxConst S b ∧ hndlKemDecQueryBudget S b ≤ hndlMaxConst S b := by
    simp only [hndlMaxConst, activeMOn, hndlKemDecQueryBudget, kyberPkLen, kyberCtLen]; omega
  simp only [hndlKemCcaClampedRed, hndlKemCcaClampedInitC, letV, bindV, sampBool, sampIndex,
    hv, ePbLen, eEmptyPb, pqOp, mkState, compConstsLe, exprConstsLe, hle, and_self]

/-! ### 1.1. `HndlKemCcaQueryTag tightWidths` & `HndlHkdfPrfQueryTag tightWidths` Certificates -/

private theorem hndlKemCcaQueryTag_of_B (g : pqKemCcaIface.Tag)
    (h : canonChalTagB kemCcaOracle g = true) :
    HndlKemCcaQueryTag tightWidths g := by
  rcases g with (t | fm) | ⟨⟩
  · cases t <;> simp [canonChalTagB, canonAuthPTagTightB, HndlKemCcaQueryTag, CanonAuthPTag] at h ⊢ <;>
      exact h
  · simp [canonChalTagB, canonAuthPTagTightB] at h
  · trivial

private theorem hndlHkdfPrfQueryTag_of_B (g : pqHkdfPrfIface.Tag)
    (h : canonChalTagB hkdfPrfOracle g = true) :
    HndlHkdfPrfQueryTag tightWidths g := by
  rcases g with (t | fm) | c
  · cases t <;> simp [canonChalTagB, canonAuthPTagTightB, HndlHkdfPrfQueryTag, CanonAuthPTag] at h ⊢ <;>
      exact h
  · simp [canonChalTagB, canonAuthPTagTightB] at h
  · trivial

private theorem queriesIn_of_compQueriesInB_loc {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (U : I.Tag → Prop) (u : I.Tag → Bool)
    (hu : ∀ g, u g = true → U g) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) (h : compQueriesInB u cm = true) : QueriesIn U cm := by
  induction cm with
  | ret _ | sample _ _ => trivial
  | query g _ => exact hu g h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQueriesInB, Bool.and_eq_true] at h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih h

private theorem compQueriesInB_rename_loc {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (u : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compQueriesInB u (compRename ξ c) = compQueriesInB u c := by
  induction c <;> intro Δ ξ <;> simp only [compRename, compQueriesInB, *]

private theorem compQueriesInB_dispatchKeyIndQ_loc {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (u : I.Tag → Bool) (S : Setup) {Γ : List (Ty pqAtomicSig)}
    {R : Ty pqAtomicSig} {qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (h1 : compQueriesInB u a1 = true) (h2 : compQueriesInB u a2 = true)
    (h3 : compQueriesInB u a3 = true) (h4 : compQueriesInB u a4 = true)
    (h5 : compQueriesInB u a5 = true) (h6 : compQueriesInB u a6 = true)
    (h7 : compQueriesInB u a7 = true) (h8 : compQueriesInB u a8 = true)
    (h9 : compQueriesInB u a9 = true) (h10 : compQueriesInB u a10 = true)
    (h11 : compQueriesInB u a11 = true) (h12 : compQueriesInB u a12 = true)
    (h13 : compQueriesInB u a13 = true) (h14 : compQueriesInB u a14 = true) :
    compQueriesInB u (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = true := by
  simp only [dispatchKeyIndQ, compQueriesInB, compQueriesInB_rename_loc,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, Bool.and_self]

private theorem qb_shared_0 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB C) (initPrinArm (C := C) S b) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_shared_1 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB C) (corruptIKArm (C := C) S b) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_shared_3 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB C) (genOPKArm (C := C) S b) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_shared_8 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB C) (testSessionArm (C := C) S b) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_shared_9 {C : ChallengerOracle} (S : Setup) (roMode : Bool) :
    compQueriesInB (canonChalTagB C) (roQueryArm (C := C) S roMode) = true := by
  cases roMode <;> as_aux_lemma => kernel_rfl

private theorem qb_shared_10 {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (allowRevealDh : Bool) :
    compQueriesInB (canonChalTagB C) (revealDhSecretsArm (C := C) S b allowRevealDh) = true := by
  cases allowRevealDh <;> as_aux_lemma => kernel_rfl

private theorem qb_shared_11 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB C) (revealSessionKeyArm (C := C) S b) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_shared_12 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB C) (registerKeyArm (C := C) S b) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_shared_13 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB C) (revealSpkSkArm (C := C) S b) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_finish {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compQueriesInB (canonChalTagB C) (hndlFinishC (C := C) S b hybridCheck) = true := by
  cases hybridCheck <;> as_aux_lemma => kernel_rfl

private theorem qb_cca_2 (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB kemCcaOracle) (genSpkArm S b true) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_cca_4 (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB kemCcaOracle)
      (initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (kemCcaInitPlug S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_cca_5 (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB kemCcaOracle)
      (initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (kemCcaInitPlug S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_cca_6 (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB kemCcaOracle)
      (acceptCoreC S b true
        (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (kemCcaDecPlug S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_cca_7 (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB kemCcaOracle)
      (acceptCoreC S b false
        (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (kemCcaDecPlug S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_prf_init (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB hkdfPrfOracle) (hndlHkdfPrfInitC S b) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_prf_2 (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB hkdfPrfOracle) (genSpkArm S b false) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_prf_4 (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB hkdfPrfOracle)
      (initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (hkdfPrfInitPlug S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_prf_5 (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB hkdfPrfOracle)
      (initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (hkdfPrfInitPlug S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_prf_6 (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB hkdfPrfOracle)
      (acceptCoreC S b true
        (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (hkdfPrfDecPlug S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem qb_prf_7 (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB hkdfPrfOracle)
      (acceptCoreC S b false
        (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (hkdfPrfDecPlug S b)) = true := by
  as_aux_lemma => kernel_rfl

theorem hndlKemCcaClampedRed_hndlQueryTag (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    RedQueriesIn (HndlKemCcaQueryTag tightWidths)
      (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck) where
  init := queriesIn_of_compQueriesInB_loc _ _ hndlKemCcaQueryTag_of_B _ (clampedInit_queriesInB S b)
  handle := queriesIn_of_compQueriesInB_loc _ _ hndlKemCcaQueryTag_of_B _ <|
    compQueriesInB_dispatchKeyIndQ_loc _ S
      (qb_shared_0 S b) (qb_shared_1 S b) (qb_cca_2 S b) (qb_shared_3 S b)
      (qb_cca_4 S b) (qb_cca_5 S b) (qb_cca_6 S b) (qb_cca_7 S b)
      (qb_shared_8 S b) (qb_shared_9 S roMode) (qb_shared_10 S b allowRevealDh)
      (qb_shared_11 S b) (qb_shared_12 S b) (qb_shared_13 S b)
  finish := queriesIn_of_compQueriesInB_loc _ _ hndlKemCcaQueryTag_of_B _ (qb_finish S b hybridCheck)

theorem hndlHkdfPrfActiveRed_hndlQueryTag (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    RedQueriesIn (HndlHkdfPrfQueryTag tightWidths)
      (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck) where
  init := queriesIn_of_compQueriesInB_loc _ _ hndlHkdfPrfQueryTag_of_B _ (qb_prf_init S b)
  handle := queriesIn_of_compQueriesInB_loc _ _ hndlHkdfPrfQueryTag_of_B _ <|
    compQueriesInB_dispatchKeyIndQ_loc _ S
      (qb_shared_0 S b) (qb_shared_1 S b) (qb_prf_2 S b) (qb_shared_3 S b)
      (qb_prf_4 S b) (qb_prf_5 S b) (qb_prf_6 S b) (qb_prf_7 S b)
      (qb_shared_8 S b) (qb_shared_9 S roMode) (qb_shared_10 S b allowRevealDh)
      (qb_shared_11 S b) (qb_shared_12 S b) (qb_shared_13 S b)
  finish := queriesIn_of_compQueriesInB_loc _ _ hndlHkdfPrfQueryTag_of_B _ (qb_finish S b hybridCheck)

/-! ### 1.2. Literal Wide-Bit Bounds (`compLitW`) -/

theorem bits_hndlMaxConst_le_194 (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192) :
    bits (hndlMaxConst S b) ≤ 194 := by
  have hle : hndlMaxConst S b ≤ 2 ^ 193 := by
    simp only [hndlMaxConst, activeMOn]
    omega
  exact (Computational.Proofs.WordRAM.Compile.DescBits.bits_mono hle).trans (by decide)

theorem hndlKemCcaClampedRed_litW_le (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (roMode allowRevealDh hybridCheck : Bool) :
    let R := hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 5034900 := by
  have hb := bits_hndlMaxConst_le_194 S hq
  obtain ⟨hc1, hc2, hc3⟩ := hndlKemCcaClampedRed_constsLe S b roMode allowRevealDh hybridCheck
  have hn1 := (compKS_bounds_of_ksb (hndlKemCcaClampedRed_init_ksb S b roMode allowRevealDh hybridCheck)).1
  have hn2 := (compKS_bounds_of_ksb (hndlKemCcaClampedRed_handle_ksb S b roMode allowRevealDh hybridCheck)).1
  have hn3 := (compKS_bounds_of_ksb (hndlKemCcaClampedRed_finish_ksb S b roMode allowRevealDh hybridCheck)).1
  dsimp only at hn1 hn2 hn3
  have hl1 := (compLitW_le_of_constsLe _ hc1).trans (Nat.mul_le_mul hn1 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  have hl2 := (compLitW_le_of_constsLe _ hc2).trans (Nat.mul_le_mul hn2 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  have hl3 := (compLitW_le_of_constsLe _ hc3).trans (Nat.mul_le_mul hn3 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  omega

theorem hndlHkdfPrfActiveRed_litW_le (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (roMode allowRevealDh hybridCheck : Bool) :
    let R := hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 5409300 := by
  have hb := bits_hndlMaxConst_le_194 S hq
  obtain ⟨hc1, hc2, hc3⟩ := hndlHkdfPrfActiveRed_constsLe S b roMode allowRevealDh hybridCheck
  have hn1 := (compKS_bounds_of_ksb (hndlHkdfPrfActiveRed_init_ksb S b roMode allowRevealDh hybridCheck)).1
  have hn2 := (compKS_bounds_of_ksb (hndlHkdfPrfActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck)).1
  have hn3 := (compKS_bounds_of_ksb (hndlHkdfPrfActiveRed_finish_ksb S b roMode allowRevealDh hybridCheck)).1
  dsimp only at hn1 hn2 hn3
  have hl1 := (compLitW_le_of_constsLe _ hc1).trans (Nat.mul_le_mul hn1 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  have hl2 := (compLitW_le_of_constsLe _ hc2).trans (Nat.mul_le_mul hn2 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  have hl3 := (compLitW_le_of_constsLe _ hc3).trans (Nat.mul_le_mul hn3 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  omega

end ClampedAndStatic

/-! ## §2. Word-Width Arithmetic, Wire-Query Lengths, & Oracle-Answer Byte Bounds -/

section WidthAndWireLengths

private theorem ramWidthOK_io_fits {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    Fits w (16 * w * (nIO + 2 ^ 20)) := by
  have hIO_le : 16 * nIO ≤ 500 * ((b.q_total + 1) * (nIO + 1)) := by
    have h1 : nIO ≤ (b.q_total + 1) * (nIO + 1) :=
      le_trans (Nat.le_succ nIO) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact Nat.mul_le_mul (by decide : 16 ≤ 500) h1
  have hT1 : 16 * (nIO + 2 ^ 20) ≤ pqCanonTUnif S b nIO := by
    have hfl := stepCostBudgetRAM_decomp S b
    have hC : 16 * 2 ^ 20 ≤ 32000 * _root_.SignalPqxdh.Security.stepCostBudgetRAM S b :=
      le_trans (by decide : 16 * 2 ^ 20 ≤ 32000 * 587776)
        (Nat.mul_le_mul_left 32000 (le_trans (Nat.le_add_left _ _) hfl))
    unfold pqCanonTUnif
    rw [Nat.mul_add, Nat.add_comm (16 * nIO)]
    exact Nat.add_le_add hC hIO_le
  have hT2 : 16 * (nIO + 2 ^ 20) ≤ pqCanonTSplit S b q_off nIO := by
    have hfl := stepCostBudgetSplitRAM_decomp S b q_off
    dsimp only at hfl
    have hC : 16 * 2 ^ 20 ≤ 32000 * _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off :=
      le_trans (by decide : 16 * 2 ^ 20 ≤ 32000 * 587776)
        (Nat.mul_le_mul_left 32000
          (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hfl))
    unfold pqCanonTSplit
    rw [Nat.mul_add, Nat.add_comm (16 * nIO)]
    exact Nat.add_le_add hC hIO_le
  have hU' : pqCanonTUnif S b nIO ≤ 2 * _root_.SignalPqxdh.Security.RAM.pqxdhRAMTime S b nIO := by
    have h1 : pqCanonTUnif S b nIO ≤ _root_.SignalPqxdh.Security.RAM.pqxdhRAMTime S b nIO := by
      unfold pqCanonTUnif _root_.SignalPqxdh.Security.RAM.pqxdhRAMTime
        _root_.MainSecurity.RAMBound.ramTime _root_.MainSecurity.RAMBound.ramTime0
        _root_.MainSecurity.RAMBound.ramTimeK _root_.MainSecurity.RAMBound.ramQueryIOK
      exact le_trans
        (Nat.add_le_add
          (Nat.mul_le_mul_right _ (by decide : 32000 ≤ 65536))
          (Nat.mul_le_mul_right _ (by decide : 500 ≤ 1024)))
        (Nat.le_add_right _ _)
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by decide))
  have hS' : pqCanonTSplit S b q_off nIO ≤
      2 * _root_.SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO := by
    have h1 : pqCanonTSplit S b q_off nIO ≤
        _root_.SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO := by
      unfold pqCanonTSplit _root_.SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit
        _root_.MainSecurity.RAMBound.ramTime _root_.MainSecurity.RAMBound.ramTime0
        _root_.MainSecurity.RAMBound.ramTimeK _root_.MainSecurity.RAMBound.ramQueryIOK
      exact le_trans
        (Nat.add_le_add
          (Nat.mul_le_mul_right _ (by decide : 32000 ≤ 65536))
          (Nat.mul_le_mul_right _ (by decide : 500 ≤ 1024)))
        (Nat.le_add_right _ _)
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by decide))
  have hTimeGe : 16 * (nIO + 2 ^ 20) ≤ 2 * pqxdhRAMTimeMin S b q_off nIO := by
    set T1 := _root_.SignalPqxdh.Security.RAM.pqxdhRAMTime S b nIO
    set T2 := _root_.SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO
    have hmin1 : 16 * (nIO + 2 ^ 20) ≤ 2 * T1 := le_trans hT1 hU'
    have hmin2 : 16 * (nIO + 2 ^ 20) ≤ 2 * T2 := le_trans hT2 hS'
    change 16 * (nIO + 2 ^ 20) ≤ 2 * min T1 T2
    rcases Nat.le_total T1 T2 with hle | hle
    · rw [min_eq_left hle]; exact hmin1
    · rw [min_eq_right hle]; exact hmin2
  have hmul' : 16 * (nIO + 2 ^ 20) * w ≤ (2 * pqxdhRAMTimeMin S b q_off nIO + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul
      (le_trans hTimeGe (le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 1)))
      (Nat.le_succ w)
  have hcomm : 16 * w * (nIO + 2 ^ 20) = 16 * (nIO + 2 ^ 20) * w := by
    rw [Nat.mul_assoc, Nat.mul_comm w (nIO + 2 ^ 20), ← Nat.mul_assoc]
  unfold Fits
  rw [hcomm]
  unfold RAMWidthOK at hOK
  exact lt_of_le_of_lt hmul'
    (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_le_pow_right (by decide) hOK))

/-- Key word-width fit consequences of `RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO`. -/
theorem ramWidthOK_hndl_fits {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    b.q_total ≤ 2 ^ 192 ∧
    Fits w (activeMSend S b * activeMSpk S b + activeMSend S b + 1) ∧
    Fits w (hndlMaxConst S b + 1) ∧
    Fits w (16 * w * (nIO + 2 ^ 20)) := by
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hOK
  have hIO_lt := ramWidthOK_io_fits hOK
  have hU : 587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776 ≤
      _root_.SignalPqxdh.Security.stepCostBudgetRAM S b := by
    have hd := stepCostBudgetRAM_decomp S b
    have hm : activeMOn S b ≤ b.q_total := Nat.min_le_right _ _
    have hmul : activeMOn S b * (activeMOn S b + 1) ≤ b.q_total * (b.q_total + 1) :=
      Nat.mul_le_mul hm (Nat.add_le_add_right hm 1)
    omega
  have hS : 587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776 ≤
      _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off := by
    have hd := stepCostBudgetSplitRAM_decomp S b q_off
    dsimp only at hd
    change 587776 * (min b.q_on b.q_total * (min b.q_on b.q_total + 1)) + 587776 ≤ _
    omega
  have hMinQuad : 32000 * (587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776) ≤
      canonSpace S b q_off nIO := by
    have h1 : 32000 * (587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776) ≤
        pqCanonTUnif S b nIO := by
      unfold pqCanonTUnif
      exact le_trans (Nat.mul_le_mul_left 32000 hU) (Nat.le_add_right _ _)
    have h2 : 32000 * (587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776) ≤
        pqCanonTSplit S b q_off nIO := by
      unfold pqCanonTSplit
      exact le_trans (Nat.mul_le_mul_left 32000 hS) (Nat.le_add_right _ _)
    unfold canonSpace
    exact le_trans (le_min h1 h2) (le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 2))
  have hSendLe : activeMSend S b ≤ activeMOn S b := Nat.min_le_left _ _
  have hSpkLe : activeMSpk S b ≤ activeMOn S b := Nat.min_le_left _ _
  have hProd : activeMSend S b * activeMSpk S b + activeMSend S b + 1 ≤
      activeMOn S b * (activeMOn S b + 1) + 1 := by
    have hp := Nat.mul_le_mul hSendLe hSpkLe
    have e : activeMOn S b * (activeMOn S b + 1) = activeMOn S b * activeMOn S b + activeMOn S b := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨hq192, ?_, ?_, hIO_lt⟩
  · unfold Fits; omega
  · unfold Fits hndlMaxConst
    have hOnLe : activeMOn S b ≤ activeMOn S b * (activeMOn S b + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega

/-- All `Bytes` fields inside a wire-bounded `KeyIndQuery` have length `≤ n / 9`. -/
@[expose] def KeyIndQBytesLe {S : Setup} (B : ℕ) : KeyIndQuery S → Prop
  | .initiateOPK _ _ bu | .initiateNoOPK _ _ bu =>
      bu.ikB.length ≤ B ∧ bu.spkB.length ≤ B ∧ bu.spkSig.length ≤ B ∧
      bu.pqspkB.length ≤ B ∧ bu.pqspkSig.length ≤ B ∧
      (∀ p, bu.opkB? = some p → p.2.length ≤ B)
  | .acceptOPK _ _ _ hdr | .acceptNoOPK _ _ _ hdr =>
      hdr.ikAPk.length ≤ B ∧ hdr.ekAPk.length ≤ B ∧ hdr.kemCt.length ≤ B
  | .roQuery sec => sec.length ≤ B
  | .registerKey sk => sk.length ≤ B
  | _ => True

private theorem preKeyBundle_opk_len_le (bu : PreKeyBundleInput) {p : UInt32 × Bytes}
    (hp : bu.opkB? = some p) :
    9 * p.2.length + 1 ≤ (BitCodec.encode bu).length := by
  change _ ≤
    (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
      BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
      BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length
  rw [hp]
  have hOp : (BitCodec.encode (some p : Option (UInt32 × Bytes))).length =
      1 + (BitCodec.encode p.1).length + (BitCodec.encode p.2).length := by
    rw [encode_option_some_len, encode_prod_length]; omega
  simp only [List.length_append, hOp, bytes_encode_length]
  omega

private theorem handshakeHdr_bytes_len_ge (hdr : _root_.SignalPqxdh.HandshakeHdr) :
    9 * (hdr.ikAPk.length + hdr.ekAPk.length + hdr.kemCt.length) + 3 ≤
      (BitCodec.encode hdr).length := by
  change _ ≤
    (BitCodec.encode hdr.ikAPk ++ BitCodec.encode hdr.ekAPk ++ BitCodec.encode hdr.spkId ++
      BitCodec.encode hdr.opkId? ++ BitCodec.encode hdr.pqspkId ++ BitCodec.encode hdr.kemCt).length
  simp only [List.length_append, bytes_encode_length]
  omega

theorem keyIndQ_bytes_le_of_encQ_le {S : Setup} {n : ℕ} {q : KeyIndQuery S}
    (hq : ((keyIndGame S).encQ q).length ≤ n) :
    KeyIndQBytesLe (n / 9) q := by
  cases q with
  | initiateOPK u i bu =>
      have hb : (BitCodec.encode bu).length ≤ n := by
        have h1 : (BitCodec.encode bu).length ≤ ((keyIndGame S).encQ (.initiateOPK u i bu)).length := by
          change _ ≤ (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++ BitCodec.encode bu).length
          simp only [List.length_append]; omega
        omega
      have hg := preKeyBundle_bytes_encode_len_ge bu
      exact ⟨by omega, by omega, by omega, by omega, by omega,
        fun p hp => by have := preKeyBundle_opk_len_le bu hp; omega⟩
  | initiateNoOPK u i bu =>
      have hb : (BitCodec.encode bu).length ≤ n := by
        have h1 : (BitCodec.encode bu).length ≤ ((keyIndGame S).encQ (.initiateNoOPK u i bu)).length := by
          change _ ≤ (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++ BitCodec.encode bu).length
          simp only [List.length_append]; omega
        omega
      have hg := preKeyBundle_bytes_encode_len_ge bu
      exact ⟨by omega, by omega, by omega, by omega, by omega,
        fun p hp => by have := preKeyBundle_opk_len_le bu hp; omega⟩
  | acceptOPK k j o hdr =>
      have hh : (BitCodec.encode hdr).length ≤ n := by
        have h1 : (BitCodec.encode hdr).length ≤ ((keyIndGame S).encQ (.acceptOPK k j o hdr)).length := by
          change _ ≤ (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
            BitCodec.encode o ++ BitCodec.encode hdr).length
          simp only [List.length_append]; omega
        omega
      have hg := handshakeHdr_bytes_len_ge hdr
      exact ⟨by omega, by omega, by omega⟩
  | acceptNoOPK k j l hdr =>
      have hh : (BitCodec.encode hdr).length ≤ n := by
        have h1 : (BitCodec.encode hdr).length ≤ ((keyIndGame S).encQ (.acceptNoOPK k j l hdr)).length := by
          change _ ≤ (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
            BitCodec.encode l ++ BitCodec.encode hdr).length
          simp only [List.length_append]; omega
        omega
      have hg := handshakeHdr_bytes_len_ge hdr
      exact ⟨by omega, by omega, by omega⟩
  | roQuery sec => exact keyIndGame_roQuery_len_le hq
  | registerKey sk => exact keyIndGame_registerKey_len_le hq
  | _ => trivial

/-- Every `Bytes` payload in a `PB m` value whose `sEnc` encoding is `≤ 2 ^ 17` has length `≤ 14563`. -/
theorem bytes_len_le_14563_of_sEnc {m : ℕ+} {bs : Bytes}
    (h : (sEnc (S := pqAtomicSig) (.pbytes m) bs).length ≤ keyIndAnsCap) :
    bs.length ≤ 14563 := by
  rw [sEnc_pbytes_length m bs] at h
  change 9 * bs.length + 1 ≤ 2 ^ 17 at h
  omega

/-- Extracted byte-length upper bounds from `hndlKemCcaNativeAns keyIndAnsCap`. -/
@[expose] def KemCcaAnsByteBound (B : ℕ) :
    (g : pqKemCcaIface.Tag) → (pqKemCcaIface.cod g).denote → Prop
  | .inl (.inl .x25519), y | .inl (.inl .x25519Base), y | .inl (.inl .pow8), y
  | .inl (.inl .sigPkGen), y | .inl (.inl (.sigSign _)), y => y.length ≤ B
  | .inl (.inl .kemKeyGen), (pk, sk) => pk.length ≤ B ∧ sk.length ≤ B
  | .inl (.inl .kemEncaps), none => True
  | .inl (.inl .kemEncaps), some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B
  | .inl (.inl .kemDecaps), none => True
  | .inl (.inl .kemDecaps), some ss => ss.length ≤ B
  | .inl (.inl (.hkdfDerive96 _)), (r, c, p) => r.length ≤ B ∧ c.length ≤ B ∧ p.length ≤ B
  | .inr (), none => True
  | .inr (), some ss => ss.length ≤ B
  | _, _ => True

/-- Extracted byte-length upper bounds from `hndlHkdfPrfNativeAns keyIndAnsCap`. -/
@[expose] def HkdfPrfAnsByteBound (B : ℕ) :
    (g : pqHkdfPrfIface.Tag) → (pqHkdfPrfIface.cod g).denote → Prop
  | .inl (.inl .x25519), y | .inl (.inl .x25519Base), y | .inl (.inl .pow8), y
  | .inl (.inl .sigPkGen), y | .inl (.inl (.sigSign _)), y => y.length ≤ B
  | .inl (.inl .kemKeyGen), (pk, sk) => pk.length ≤ B ∧ sk.length ≤ B
  | .inl (.inl .kemEncaps), none => True
  | .inl (.inl .kemEncaps), some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B
  | .inl (.inl .kemDecaps), none => True
  | .inl (.inl .kemDecaps), some ss => ss.length ≤ B
  | .inl (.inl (.hkdfDerive96 _)), (r, c, p) => r.length ≤ B ∧ c.length ≤ B ∧ p.length ≤ B
  | .inr _, (r, c, p) => r.length ≤ B ∧ c.length ≤ B ∧ p.length ≤ B
  | _, _ => True

private theorem layEnc_pb (m : ℕ+) (bs : Bytes) :
    layEnc (S := pqAtomicSig) sEnc (Computational.Proofs.WordRAM.Native.PqLay.pbLay m) bs =
      sEnc (S := pqAtomicSig) (.pbytes m) bs := by
  unfold Computational.Proofs.WordRAM.Native.PqLay.pbLay
  rw [layEnc]

private theorem layEnc_opt_some {t : Ty pqAtomicSig} (L : Computational.Proofs.WordRAM.Native.Layout.Lay t)
    (x : t.denote) :
    layEnc (S := pqAtomicSig) sEnc (.opt L) (some x) = true :: layEnc sEnc L x := by
  rw [layEnc]

private theorem layEnc_prod {t₁ t₂ : Ty pqAtomicSig}
    (L₁ : Computational.Proofs.WordRAM.Native.Layout.Lay t₁)
    (L₂ : Computational.Proofs.WordRAM.Native.Layout.Lay t₂)
    (x : t₁.denote) (y : t₂.denote) :
    layEnc (S := pqAtomicSig) sEnc (.prod L₁ L₂) (x, y) =
      layEnc sEnc L₁ x ++ layEnc sEnc L₂ y := by
  rw [layEnc]

private theorem opt_pb32_len_of_lay {ss : Bytes}
    (h : (layEnc (S := pqAtomicSig) sEnc
      (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32).opt (some ss)).length ≤ 2 ^ 17) :
    ss.length ≤ 14563 := by
  rw [layEnc_opt_some, layEnc_pb, List.length_cons, sEnc_pbytes_length] at h
  omega

private theorem drKey_len_of_lay {r c p : Bytes}
    (h : (layEnc (S := pqAtomicSig) sEnc
      ((Computational.Proofs.WordRAM.Native.PqLay.pbLay 32).prod
        ((Computational.Proofs.WordRAM.Native.PqLay.pbLay 32).prod
          (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32))) (r, c, p)).length ≤ 2 ^ 17) :
    r.length ≤ 14563 ∧ c.length ≤ 14563 ∧ p.length ≤ 14563 := by
  rw [layEnc_prod, layEnc_prod, layEnc_pb, layEnc_pb, layEnc_pb,
    List.length_append, List.length_append,
    sEnc_pbytes_length, sEnc_pbytes_length, sEnc_pbytes_length] at h
  exact ⟨by omega, by omega, by omega⟩

theorem kemCcaAnsByteBound_of_native {g : pqKemCcaIface.Tag} {x : (pqKemCcaIface.dom g).denote}
    {y : (pqKemCcaIface.cod g).denote}
    (h : hndlKemCcaNativeAns keyIndAnsCap g x y) :
    KemCcaAnsByteBound 14563 g y := by
  cases g with
  | inl g1 =>
    cases g1 with
    | inl t =>
      cases t with
      | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ =>
          simp only [hndlKemCcaNativeAns,
            Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge.nativeAnsA,
            pqKemCcaAnsBridge, Wire.pqKemCcaCodLay,
            Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
            Computational.Proofs.WordRAM.Native.PqLay.ptagLay,
            layEnc_pb] at h
          exact bytes_len_le_14563_of_sEnc h
      | isCanonical | sigVerify _ => trivial
      | kemKeyGen =>
          rcases y with ⟨pk, sk⟩
          dsimp only [hndlKemCcaNativeAns,
            Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge.nativeAnsA,
            pqKemCcaAnsBridge, Wire.pqKemCcaCodLay,
            Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
            Computational.Proofs.WordRAM.Native.PqLay.ptagLay, keyIndAnsCap] at h
          rw [layEnc_prod, layEnc_pb, layEnc_pb, List.length_append,
            sEnc_pbytes_length, sEnc_pbytes_length] at h
          exact ⟨by omega, by omega⟩
      | kemEncaps =>
          rcases y with _ | ⟨ss, ct⟩
          · trivial
          · dsimp only [hndlKemCcaNativeAns,
              Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge.nativeAnsA,
              pqKemCcaAnsBridge, Wire.pqKemCcaCodLay,
              Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
              Computational.Proofs.WordRAM.Native.PqLay.ptagLay, keyIndAnsCap] at h
            rw [layEnc_opt_some, layEnc_prod, layEnc_pb, layEnc_pb,
              List.length_cons, List.length_append, sEnc_pbytes_length, sEnc_pbytes_length] at h
            exact ⟨by omega, by omega⟩
      | kemDecaps =>
          rcases y with _ | ss
          · trivial
          · exact opt_pb32_len_of_lay h
      | hkdfDerive96 _ =>
          rcases y with ⟨r, c, p⟩
          exact drKey_len_of_lay h
    | inr fm => trivial
  | inr g2 =>
    cases g2
    rcases y with _ | ss
    · trivial
    · exact opt_pb32_len_of_lay h

theorem hkdfPrfAnsByteBound_of_native {g : pqHkdfPrfIface.Tag} {x : (pqHkdfPrfIface.dom g).denote}
    {y : (pqHkdfPrfIface.cod g).denote}
    (h : hndlHkdfPrfNativeAns keyIndAnsCap g x y) :
    HkdfPrfAnsByteBound 14563 g y := by
  cases g with
  | inl g1 =>
    cases g1 with
    | inl t =>
      cases t with
      | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ =>
          simp only [hndlHkdfPrfNativeAns,
            Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge.nativeAnsA,
            pqHkdfPrfAnsBridge, Wire.pqHkdfPrfCodLay,
            Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
            Computational.Proofs.WordRAM.Native.PqLay.ptagLay,
            layEnc_pb] at h
          exact bytes_len_le_14563_of_sEnc h
      | isCanonical | sigVerify _ => trivial
      | kemKeyGen =>
          rcases y with ⟨pk, sk⟩
          dsimp only [hndlHkdfPrfNativeAns,
            Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge.nativeAnsA,
            pqHkdfPrfAnsBridge, Wire.pqHkdfPrfCodLay,
            Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
            Computational.Proofs.WordRAM.Native.PqLay.ptagLay, keyIndAnsCap] at h
          rw [layEnc_prod, layEnc_pb, layEnc_pb, List.length_append,
            sEnc_pbytes_length, sEnc_pbytes_length] at h
          exact ⟨by omega, by omega⟩
      | kemEncaps =>
          rcases y with _ | ⟨ss, ct⟩
          · trivial
          · dsimp only [hndlHkdfPrfNativeAns,
              Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge.nativeAnsA,
              pqHkdfPrfAnsBridge, Wire.pqHkdfPrfCodLay,
              Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
              Computational.Proofs.WordRAM.Native.PqLay.ptagLay, keyIndAnsCap] at h
            rw [layEnc_opt_some, layEnc_prod, layEnc_pb, layEnc_pb,
              List.length_cons, List.length_append, sEnc_pbytes_length, sEnc_pbytes_length] at h
            exact ⟨by omega, by omega⟩
      | kemDecaps =>
          rcases y with _ | ss
          · trivial
          · exact opt_pb32_len_of_lay h
      | hkdfDerive96 _ =>
          rcases y with ⟨r, c, p⟩
          exact drKey_len_of_lay h
    | inr fm => trivial
  | inr tagC =>
    rcases y with ⟨r, c, p⟩
    cases tagC <;> exact drKey_len_of_lay h

/-- Honest wire-answer predicate lifted onto `pqKemCcaIface` (`AnsPred`). -/
@[expose] def hndlKemCcaHonestAns : AnsPred pqKemCcaIface
  | .inl (.inl .x25519), _, y | .inl (.inl .x25519Base), _, y
  | .inl (.inl .pow8), _, y | .inl (.inl .sigPkGen), _, y => y.length = 32
  | .inl (.inl (.sigSign _)), _, y => y.length = 64
  | .inl (.inl .kemKeyGen), _, (pk, sk) => pk.length = kyberPkLen ∧ sk.length = 3168
  | .inl (.inl .kemEncaps), _, none => True
  | .inl (.inl .kemEncaps), _, some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen
  | .inl (.inl .kemDecaps), _, none => True
  | .inl (.inl .kemDecaps), _, some ss => ss.length = 32
  | .inl (.inl (.hkdfDerive96 _)), _, (r, c, p) => r.length = 32 ∧ c.length = 32 ∧ p.length = 32
  | .inr (), _, none => True
  | .inr (), _, some ss => ss.length = 32
  | _, _, _ => True

/-- Honest wire-answer predicate lifted onto `pqHkdfPrfIface` (`AnsPred`). -/
@[expose] def hndlHkdfPrfHonestAns : AnsPred pqHkdfPrfIface
  | .inl (.inl .x25519), _, y | .inl (.inl .x25519Base), _, y
  | .inl (.inl .pow8), _, y | .inl (.inl .sigPkGen), _, y => y.length = 32
  | .inl (.inl (.sigSign _)), _, y => y.length = 64
  | .inl (.inl .kemKeyGen), _, (pk, sk) => pk.length = kyberPkLen ∧ sk.length = 3168
  | .inl (.inl .kemEncaps), _, none => True
  | .inl (.inl .kemEncaps), _, some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen
  | .inl (.inl .kemDecaps), _, none => True
  | .inl (.inl .kemDecaps), _, some ss => ss.length = 32
  | .inl (.inl (.hkdfDerive96 _)), _, (r, c, p) => r.length = 32 ∧ c.length = 32 ∧ p.length = 32
  | .inr _, _, (r, c, p) => r.length = 32 ∧ c.length = 32 ∧ p.length = 32
  | _, _, _ => True

theorem kemCcaAnsHonest_to_hndlKemCcaHonestAns {W : Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.CanonWidths}
    {w : ℕ} (hw0 : 0 < w) :
    let ws := (Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase.pqKemCcaWireSecW W).reSamp
      (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw0)
    letI := ws.domCodec
    letI := ws.pairCodec
    ∀ g x (a' : (primSpec + kemCcaSpec).Range (ws.wireIso.toQ ⟨g, x⟩)),
      KemCcaAnsHonest (ws.wireIso.toQ ⟨g, x⟩) a' →
      hndlKemCcaHonestAns g x (ws.wireIso.ansBack ⟨g, x⟩ a') := by
  intro ws
  let _ := ws.domCodec
  let _ := ws.pairCodec
  intro g x a' hH
  rcases g with (t | fm) | ⟨⟩
  · rcases hH with ⟨P, hP, _, ha⟩
    cases t with
    | x25519 =>
        rcases x with ⟨sk, pk⟩
        change a' ∈ support (pure (P.x25519 sk pk) : ProbComp Bytes) at ha
        rw [support_pure] at ha; change a' = P.x25519 sk pk at ha
        subst ha; exact hP.x25519_len sk pk
    | x25519Base =>
        change a' ∈ support (pure (P.x25519Base x) : ProbComp Bytes) at ha
        rw [support_pure] at ha; change a' = P.x25519Base x at ha
        subst ha; exact hP.x25519Base_len x
    | pow8 =>
        change a' ∈ support (pure (P.pow8 x) : ProbComp Bytes) at ha
        rw [support_pure] at ha; change a' = P.pow8 x at ha
        subst ha; exact hP.pow8_len x
    | sigPkGen =>
        change a' ∈ support (pure (P.sigPkGen x) : ProbComp Bytes) at ha
        rw [support_pure] at ha; change a' = P.sigPkGen x at ha
        subst ha; rw [hP.sigPkGen_eq_x25519Base]; exact hP.x25519Base_len x
    | sigSign _ =>
        rcases x with ⟨sk, msg, rnd⟩
        change a' ∈ support (pure (P.sigSign sk msg rnd) : ProbComp Bytes) at ha
        rw [support_pure] at ha; change a' = P.sigSign sk msg rnd at ha
        subst ha; exact Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.sigSign_byte_len hP sk msg rnd
    | kemKeyGen =>
        change a' ∈ support (pure (P.kemKeyGen x) : ProbComp (Bytes × Bytes)) at ha
        rw [support_pure] at ha; change a' = P.kemKeyGen x at ha
        subst ha; exact hP.kemKeyGen_valid x
    | kemEncaps =>
        rcases x with ⟨pk, r⟩
        change a' ∈ support (pure (P.kemEncaps pk r) : ProbComp (Option (Bytes × Bytes))) at ha
        rw [support_pure] at ha; change a' = P.kemEncaps pk r at ha
        subst ha
        cases hE : P.kemEncaps pk r with
        | none => trivial
        | some p => exact hP.kemEncaps_len pk r p.1 p.2 hE
    | kemDecaps =>
        rcases x with ⟨sk, ct⟩
        change a' ∈ support (pure (P.kemDecaps sk ct) : ProbComp (Option Bytes)) at ha
        rw [support_pure] at ha; change a' = P.kemDecaps sk ct at ha
        subst ha
        cases hD : P.kemDecaps sk ct with
        | none => trivial
        | some ss => exact hP.kemDecaps_len sk ct ss hD
    | hkdfDerive96 _ =>
        change a' ∈ support (pure (P.hkdfDerive96 x) : ProbComp _root_.SignalPqxdh.DRKey) at ha
        rw [support_pure] at ha; change a' = P.hkdfDerive96 x at ha
        subst ha
        exact Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.hkdfDerive96_byte_lens hP x
    | isCanonical | sigVerify _ => trivial
  · trivial
  · cases a' with
    | none => trivial
    | some ss => exact hH

theorem hkdfPrfAnsHonest_to_hndlHkdfPrfHonestAns {W : Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.CanonWidths}
    {w : ℕ} (hw0 : 0 < w) :
    let ws := (Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase.pqHkdfPrfWireSecW W).reSamp
      (Computational.Proofs.WordRAM.Form1.Pqxdh.Link.pqBaseSampFn w hw0)
    letI := ws.domCodec
    letI := ws.pairCodec
    ∀ g x (a' : (primSpec + hkdfPrfSpec).Range (ws.wireIso.toQ ⟨g, x⟩)),
      HkdfPrfAnsHonest (ws.wireIso.toQ ⟨g, x⟩) a' →
      hndlHkdfPrfHonestAns g x (ws.wireIso.ansBack ⟨g, x⟩ a') := by
  intro ws
  let _ := ws.domCodec
  let _ := ws.pairCodec
  intro g x a' hH
  rcases g with (t | fm) | c
  · rcases hH with ⟨P, hP, _, ha⟩
    cases t with
    | x25519 =>
        rcases x with ⟨sk, pk⟩
        change a' ∈ support (pure (P.x25519 sk pk) : ProbComp Bytes) at ha
        rw [support_pure] at ha; change a' = P.x25519 sk pk at ha
        subst ha; exact hP.x25519_len sk pk
    | x25519Base =>
        change a' ∈ support (pure (P.x25519Base x) : ProbComp Bytes) at ha
        rw [support_pure] at ha; change a' = P.x25519Base x at ha
        subst ha; exact hP.x25519Base_len x
    | pow8 =>
        change a' ∈ support (pure (P.pow8 x) : ProbComp Bytes) at ha
        rw [support_pure] at ha; change a' = P.pow8 x at ha
        subst ha; exact hP.pow8_len x
    | sigPkGen =>
        change a' ∈ support (pure (P.sigPkGen x) : ProbComp Bytes) at ha
        rw [support_pure] at ha; change a' = P.sigPkGen x at ha
        subst ha; rw [hP.sigPkGen_eq_x25519Base]; exact hP.x25519Base_len x
    | sigSign _ =>
        rcases x with ⟨sk, msg, rnd⟩
        change a' ∈ support (pure (P.sigSign sk msg rnd) : ProbComp Bytes) at ha
        rw [support_pure] at ha; change a' = P.sigSign sk msg rnd at ha
        subst ha; exact Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.sigSign_byte_len hP sk msg rnd
    | kemKeyGen =>
        change a' ∈ support (pure (P.kemKeyGen x) : ProbComp (Bytes × Bytes)) at ha
        rw [support_pure] at ha; change a' = P.kemKeyGen x at ha
        subst ha; exact hP.kemKeyGen_valid x
    | kemEncaps =>
        rcases x with ⟨pk, r⟩
        change a' ∈ support (pure (P.kemEncaps pk r) : ProbComp (Option (Bytes × Bytes))) at ha
        rw [support_pure] at ha; change a' = P.kemEncaps pk r at ha
        subst ha
        cases hE : P.kemEncaps pk r with
        | none => trivial
        | some p => exact hP.kemEncaps_len pk r p.1 p.2 hE
    | kemDecaps =>
        rcases x with ⟨sk, ct⟩
        change a' ∈ support (pure (P.kemDecaps sk ct) : ProbComp (Option Bytes)) at ha
        rw [support_pure] at ha; change a' = P.kemDecaps sk ct at ha
        subst ha
        cases hD : P.kemDecaps sk ct with
        | none => trivial
        | some ss => exact hP.kemDecaps_len sk ct ss hD
    | hkdfDerive96 _ =>
        change a' ∈ support (pure (P.hkdfDerive96 x) : ProbComp _root_.SignalPqxdh.DRKey) at ha
        rw [support_pure] at ha; change a' = P.hkdfDerive96 x at ha
        subst ha
        exact Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.hkdfDerive96_byte_lens hP x
    | isCanonical | sigVerify _ => trivial
  · trivial
  · cases c <;> exact hH

end WidthAndWireLengths

/-! ## §3. Unified State & Response Invariants (`HndlStateInv`, `HndlRespInv`, `HndlRespHonest`) -/

section StateAndRespInv

/-- Projection helpers on decoded `(hndlStateT S).denote`. -/
@[expose] def vPrins {S : Setup} (st : (hndlStateT S).denote) := st.1.1.1
@[expose] def vSpks {S : Setup} (st : (hndlStateT S).denote) := st.1.1.2.1
@[expose] def vOpks {S : Setup} (st : (hndlStateT S).denote) := st.1.1.2.2.1
@[expose] def vAdv {S : Setup} (st : (hndlStateT S).denote) := st.1.1.2.2.2
@[expose] def vInitSess {S : Setup} (st : (hndlStateT S).denote) := st.1.2.1
@[expose] def vRespSess {S : Setup} (st : (hndlStateT S).denote) := st.1.2.2
@[expose] def vUsedOpk {S : Setup} (st : (hndlStateT S).denote) := st.2.1.1
@[expose] def vUsedNoOpk {S : Setup} (st : (hndlStateT S).denote) := st.2.1.2.1
@[expose] def vSeenTriples {S : Setup} (st : (hndlStateT S).denote) := st.2.1.2.2
@[expose] def vSecb {S : Setup} (st : (hndlStateT S).denote) := st.2.2.1
@[expose] def vBStar {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.1
@[expose] def vSStar {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.1
@[expose] def vChalIn {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.1
@[expose] def vOnCnt {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.1.1
@[expose] def vSpkCnt {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.1.2.1
@[expose] def vSendCnt {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.1.2.2.1
@[expose] def vRecvCnt {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.1.2.2.2.1
@[expose] def vRemChal {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.1.2.2.2.2
@[expose] def vPrfCache {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.2

/-- Byte-length bound on every `Bytes` inside a `drKeyT.denote`. -/
@[expose] def DrKeyLenLe (B : ℕ) (dk : (drKeyT : Ty pqAtomicSig).denote) : Prop :=
  dk.1.length ≤ B ∧ dk.2.1.length ≤ B ∧ dk.2.2.length ≤ B

/-- Byte-length bound on every `Bytes` inside a `partnerKeysT.denote`. -/
@[expose] def PartnerKeysLenLe (B : ℕ) (pk : (partnerKeysT : Ty pqAtomicSig).denote) : Prop :=
  pk.1.length ≤ B ∧ pk.2.1.length ≤ B ∧ pk.2.2.1.length ≤ B ∧
  (∀ x, pk.2.2.2.1 = some x → x.length ≤ B) ∧
  pk.2.2.2.2.1.length ≤ B ∧ pk.2.2.2.2.2.1.length ≤ B ∧ pk.2.2.2.2.2.2.length ≤ B

/-- Unified structural invariant on `(hndlStateT S).denote`, parameterized by `maxChal`
(`hndlKemDecQueryBudget S b` or `hndlHkdfPrfQueryBudget S b`) and byte cap `B` (`14563` for
arbitrary `hndl*NativeAns keyIndAnsCap` runs, `3168` for honest runs, with extra exact 32/1568
tracking for DH secrets and honest responses). -/
structure HndlStateInv (S : Setup) (b : QueryBudget) (maxChal B : ℕ)
    (st : (hndlStateT S).denote) : Prop where
  onLe : vOnCnt st ≤ activeMOn S b
  spkLe : vSpkCnt st ≤ activeMSpk S b
  sendLe : vSendCnt st ≤ activeMSend S b
  recvLe : vRecvCnt st ≤ activeMRecv S b
  remLe : vRemChal st ≤ maxChal
  bStarLe : vBStar st ≤ activeMSpk S b
  sStarLe : vSStar st ≤ activeMSend S b
  prinsLen : (vPrins st).length ≤ activeMId S b
  spksLen : (vSpks st).length ≤ vSpkCnt st
  opksLen : (vOpks st).length ≤ activeMOpk S b
  advLen : (vAdv st).length ≤ vOnCnt st
  initLen : (vInitSess st).length ≤ vSendCnt st
  respLen : (vRespSess st).length ≤ vRecvCnt st
  uOpkLen : (vUsedOpk st).length ≤ vRecvCnt st
  uNoOpkLen : (vUsedNoOpk st).length ≤ vRecvCnt st
  seenLen : (vSeenTriples st).length ≤ vRecvCnt st
  prfLen : (vPrfCache st).length ≤ vSendCnt st + vRecvCnt st
  dhSum : (vPrins st).length + (vSpks st).length + (vOpks st).length + (vInitSess st).length ≤
    vOnCnt st
  sessSum : vSendCnt st + vRecvCnt st ≤ vOnCnt st
  chalLen : (vChalIn st).1.length ≤ kyberPkLen ∧ (vChalIn st).2.1.length ≤ kyberCtLen ∧
    (vChalIn st).2.2.length ≤ 32
  prinsWf : ∀ e ∈ vPrins st,
    e.1 ≤ S.N_id ∧ e.2.1.length = 32 ∧ e.2.2.1.length ≤ B ∧ e.2.2.2.1.length ≤ B
  spksWf : ∀ e ∈ vSpks st,
    e.1.1 ≤ S.N_id ∧ e.1.2 ≤ S.N_recv ∧ e.2.1.1 ≤ activeMSpk S b ∧
    e.2.1.2.1.length = 32 ∧ e.2.1.2.2.1.length ≤ B ∧ e.2.1.2.2.2.length ≤ B ∧
    e.2.2.1.length ≤ B ∧ e.2.2.2.1.length ≤ B ∧
    e.2.2.2.2.2.length ≤ activeMSend S b ∧
    (∀ sl ∈ e.2.2.2.2.2,
      sl.1 ≤ activeMSend S b ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B)
  opksWf : ∀ e ∈ vOpks st,
    e.1.1 ≤ S.N_id ∧ e.1.2.1 ≤ S.N_recv ∧ e.1.2.2 ≤ S.N_opk ∧
    e.2.1.length = 32 ∧ e.2.2.1.length ≤ B ∧ e.2.2.2.1.length ≤ B
  advWf : ∀ p ∈ vAdv st, p.length ≤ B
  initWf : ∀ s ∈ vInitSess st,
    PartnerKeysLenLe B s.2.1 ∧ s.2.2.1.length = 32 ∧
    DrKeyLenLe B s.2.2.2.1 ∧ DrKeyLenLe B s.2.2.2.2
  respWf : ∀ r ∈ vRespSess st,
    PartnerKeysLenLe B r.2.1 ∧ DrKeyLenLe B r.2.2.1 ∧ DrKeyLenLe B r.2.2.2
  uOpkWf : ∀ k ∈ vUsedOpk st, k.1 ≤ S.N_id ∧ k.2.1 ≤ S.N_recv ∧ k.2.2 ≤ S.N_opk
  uNoOpkWf : ∀ k ∈ vUsedNoOpk st, k.1 ≤ S.N_id ∧ k.2.1 ≤ S.N_recv ∧ k.2.2 ≤ S.N_no_opk
  seenWf : ∀ t ∈ vSeenTriples st, t.1 ≤ S.N_id ∧ t.2.2.2.length ≤ 32
  prfWf : ∀ e ∈ vPrfCache st,
    e.1.1 ≤ activeMSpk S b ∧ e.1.2 ≤ activeMSend S b ∧
    e.2.1.1.length ≤ B ∧ e.2.1.2.1.length ≤ B ∧ e.2.1.2.2.1.length ≤ B ∧
    (∀ x, e.2.1.2.2.2 = some x → x.length ≤ B) ∧ DrKeyLenLe B e.2.2

theorem drKeyLenLe_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) {dk : _root_.ReductionDsl.drKeyT.denote}
    (h : DrKeyLenLe B₁ dk) : DrKeyLenLe B₂ dk :=
  ⟨h.1.trans hB, h.2.1.trans hB, h.2.2.trans hB⟩

theorem partnerKeysLenLe_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    {pk : ActiveProgs.partnerKeysT.denote}
    (h : PartnerKeysLenLe B₁ pk) :
    PartnerKeysLenLe B₂ pk :=
  ⟨h.1.trans hB, h.2.1.trans hB, h.2.2.1.trans hB,
    fun x hx => (h.2.2.2.1 x hx).trans hB,
    h.2.2.2.2.1.trans hB, h.2.2.2.2.2.1.trans hB, h.2.2.2.2.2.2.trans hB⟩

theorem hndlStateInv_mono {S : Setup} {b : QueryBudget} {maxChal B₁ B₂ : ℕ}
    (hB : B₁ ≤ B₂) {st : (hndlStateT S).denote}
    (h : HndlStateInv S b maxChal B₁ st) : HndlStateInv S b maxChal B₂ st :=
  { onLe := h.onLe, spkLe := h.spkLe, sendLe := h.sendLe, recvLe := h.recvLe,
    remLe := h.remLe, bStarLe := h.bStarLe, sStarLe := h.sStarLe,
    prinsLen := h.prinsLen, spksLen := h.spksLen, opksLen := h.opksLen,
    advLen := h.advLen, initLen := h.initLen, respLen := h.respLen,
    uOpkLen := h.uOpkLen, uNoOpkLen := h.uNoOpkLen, seenLen := h.seenLen,
    prfLen := h.prfLen, dhSum := h.dhSum, sessSum := h.sessSum, chalLen := h.chalLen,
    prinsWf := fun e he =>
      let ⟨h1, h2, h3, h4⟩ := h.prinsWf e he
      ⟨h1, h2, h3.trans hB, h4.trans hB⟩,
    spksWf := fun e he =>
      let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.spksWf e he
      ⟨h1, h2, h3, h4, h5.trans hB, h6.trans hB, h7.trans hB, h8.trans hB, h9,
        fun sl hsl =>
          let ⟨s1, s2, s3, s4⟩ := h10 sl hsl
          ⟨s1, s2.trans hB, s3.trans hB, s4.trans hB⟩⟩,
    opksWf := fun e he =>
      let ⟨h1, h2, h3, h4, h5, h6⟩ := h.opksWf e he
      ⟨h1, h2, h3, h4, h5.trans hB, h6.trans hB⟩,
    advWf := fun p hp => (h.advWf p hp).trans hB,
    initWf := fun s hs =>
      let ⟨h1, h2, h3, h4⟩ := h.initWf s hs
      ⟨partnerKeysLenLe_mono hB h1, h2, drKeyLenLe_mono hB h3, drKeyLenLe_mono hB h4⟩,
    respWf := fun r hr =>
      let ⟨h1, h2, h3⟩ := h.respWf r hr
      ⟨partnerKeysLenLe_mono hB h1, drKeyLenLe_mono hB h2, drKeyLenLe_mono hB h3⟩,
    uOpkWf := h.uOpkWf, uNoOpkWf := h.uNoOpkWf, seenWf := h.seenWf,
    prfWf := fun e he =>
      let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.prfWf e he
      ⟨h1, h2, h3.trans hB, h4.trans hB, h5.trans hB,
        fun x hx => (h6 x hx).trans hB, drKeyLenLe_mono hB h7⟩ }

/-- Additional tight honest-byte-length tracking (for `HndlRAMHandleChainHonestResp` at
`hndlKeyIndAnsBound S b n`). -/
structure HndlStateHonest (S : Setup) (useChal : Bool) (st : (hndlStateT S).denote) : Prop where
  chalCt : useChal = true → (vChalIn st).2.1.length = kyberCtLen
  prinsIk32 : ∀ e ∈ vPrins st, e.2.2.1.length = 32
  spksCt : ∀ e ∈ vSpks st, ∀ sl ∈ e.2.2.2.2.2, sl.2.1.length = kyberCtLen
  initDk32 : ∀ s ∈ vInitSess st, DrKeyLenLe 32 s.2.2.2.1 ∧ DrKeyLenLe 32 s.2.2.2.2
  respDk32 : ∀ r ∈ vRespSess st, DrKeyLenLe 32 r.2.2.1 ∧ DrKeyLenLe 32 r.2.2.2
  prfDk32 : ∀ e ∈ vPrfCache st, DrKeyLenLe 32 e.2.2

theorem HndlStateInv.dhSum_le_activeMDh {S : Setup} {b : QueryBudget} {maxChal B : ℕ}
    {st : (hndlStateT S).denote} (h : HndlStateInv S b maxChal B st) :
    (vPrins st).length + (vSpks st).length + (vOpks st).length + (vInitSess st).length ≤
      activeMDh S b := by
  have h1 : (vPrins st).length + (vSpks st).length + (vOpks st).length + (vInitSess st).length ≤
      activeMOn S b := le_trans h.dhSum h.onLe
  have h2 : (vPrins st).length + (vSpks st).length + (vOpks st).length + (vInitSess st).length ≤
      S.N_dh := by
    have hp : (vPrins st).length ≤ S.N_id := le_trans h.prinsLen (Nat.min_le_right _ _)
    have hs : (vSpks st).length ≤ S.N_spk_tot :=
      le_trans h.spksLen (le_trans h.spkLe (Nat.min_le_right _ _))
    have ho : (vOpks st).length ≤ S.N_opk_tot := le_trans h.opksLen (Nat.min_le_right _ _)
    have hi : (vInitSess st).length ≤ S.N_send_tot :=
      le_trans h.initLen (le_trans h.sendLe (Nat.min_le_right _ _))
    unfold _root_.SignalPqxdh.Setup.N_dh
    omega
  exact le_min h1 h2

/-- Response invariant for worst-case `hndl*NativeAns keyIndAnsCap` runs (`B = 14563`). -/
@[expose] def HndlRespInv (S : Setup) (b : QueryBudget) (B : ℕ) :
    (keyIndRT : Ty pqAtomicSig).denote → Prop
  | .inl () => True
  | .inr (.inl (a, c)) => a.length ≤ B ∧ c.length ≤ B
  | .inr (.inr (.inl a)) => a.length ≤ B
  | .inr (.inr (.inr (.inl (a, c)))) => a.length ≤ B ∧ c.length ≤ B
  | .inr (.inr (.inr (.inr (.inl bu)))) =>
      bu.1.length ≤ B ∧ bu.2.2.1.length ≤ B ∧ bu.2.2.2.1.length ≤ B ∧
      bu.2.2.2.2.1 = none ∧ bu.2.2.2.2.2.2.1.length ≤ B ∧ bu.2.2.2.2.2.2.2.length ≤ B
  | .inr (.inr (.inr (.inr (.inr (.inl hdr))))) =>
      hdr.1.length ≤ B ∧ hdr.2.1.length ≤ B ∧ hdr.2.2.2.2.2.length ≤ B
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, hdr))))))) =>
      DrKeyLenLe B dk ∧ hdr.1.length ≤ B ∧ hdr.2.1.length ≤ B ∧ hdr.2.2.2.2.2.length ≤ B
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) => DrKeyLenLe B dk
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (l1, l2, l3, l4)))))))))) =>
      l1.length + l2.length + l3.length + l4.length ≤ activeMDh S b ∧
      (∀ x ∈ l1, x.length = 32) ∧ (∀ x ∈ l2, x.length = 32) ∧
      (∀ x ∈ l3, x.length = 32) ∧ (∀ x ∈ l4, x.length = 32)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) => sk.length ≤ B

/-- Tight honest response invariant (exact 32/64/1568 lengths, discharging `hndlKeyIndAnsBound`). -/
@[expose] def HndlRespHonest (S : Setup) (b : QueryBudget) :
    (keyIndRT : Ty pqAtomicSig).denote → Prop
  | .inl () => True
  | .inr (.inl (a, c)) => a.length ≤ 32 ∧ c.length ≤ 32
  | .inr (.inr (.inl a)) => a.length ≤ 32
  | .inr (.inr (.inr (.inl (a, c)))) => a.length ≤ 32 ∧ c.length ≤ 32
  | .inr (.inr (.inr (.inr (.inl bu)))) =>
      bu.1.length ≤ 32 ∧ bu.2.2.1.length ≤ 32 ∧ bu.2.2.2.1.length ≤ 64 ∧
      bu.2.2.2.2.1 = none ∧ bu.2.2.2.2.2.2.1.length ≤ kyberPkLen ∧ bu.2.2.2.2.2.2.2.length ≤ 64
  | .inr (.inr (.inr (.inr (.inr (.inl hdr))))) =>
      hdr.1.length ≤ 32 ∧ hdr.2.1.length ≤ 32 ∧ hdr.2.2.2.2.2.length ≤ kyberCtLen
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, hdr))))))) =>
      DrKeyLenLe 32 dk ∧ hdr.1.length ≤ 32 ∧ hdr.2.1.length ≤ 32 ∧
      hdr.2.2.2.2.2.length ≤ kyberCtLen
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) => DrKeyLenLe 32 dk
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (l1, l2, l3, l4)))))))))) =>
      l1.length + l2.length + l3.length + l4.length ≤ activeMDh S b ∧
      (∀ x ∈ l1, x.length = 32) ∧ (∀ x ∈ l2, x.length = 32) ∧
      (∀ x ∈ l3, x.length = 32) ∧ (∀ x ∈ l4, x.length = 32)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) => sk.length ≤ 32

private theorem encode_list_bytes32_len (l : List Bytes) (h : ∀ x ∈ l, x.length = 32) :
    (BitCodec.encode l).length = 290 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : a.length = 32 := h a List.mem_cons_self
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      change (true :: (BitCodec.encode a ++ BitCodec.encode t)).length = _
      simp only [List.length_cons, List.length_append, encode_bytes_len, ha, ht]
      omega

private theorem encode_nat_tag_le_12 {k : ℕ} (hk : k ≤ 10) : (BitCodec.encode k).length ≤ 12 := by
  refine (encode_nat_length_le k).trans ?_
  interval_cases k <;> decide

private theorem encode_opt_u32_len_le (o : Option UInt32) : (BitCodec.encode o).length ≤ 34 := by
  cases o with
  | none => rw [encode_option_none_len]; decide
  | some u => rw [encode_option_some_len, encode_uint32_session_len]; decide

/-- Exact bit-length bound for `HndlRespHonest`: ALWAYS `≤ hndlKeyIndAnsBound S b n`! -/
theorem hndlRespHonest_encode_len_le {S : Setup} {b : QueryBudget} {n : ℕ}
    (q : KeyIndQuery S) {r : (keyIndRT : Ty pqAtomicSig).denote} (hr : HndlRespHonest S b r) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec q r)).length ≤ hndlKeyIndAnsBound S b n := by
  have hBase : 2 ^ 16 ≤ hndlKeyIndAnsBound S b n := by
    unfold hndlKeyIndAnsBound; omega
  have hDh : 16 + 290 * activeMDh S b ≤ hndlKeyIndAnsBound S b n := by
    unfold hndlKeyIndAnsBound activeMDh activeMOn; omega
  rcases r with ⟨⟩ | ⟨a, c⟩ | a | ⟨a, c⟩ | bu | hdr | ⟨dk, hdr⟩ | ⟨⟩ | dk | ⟨l1, l2, l3, l4⟩ | sk
  · have ht := encode_nat_tag_le_12 (k := 0) (by decide)
    change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
  · have ht := encode_nat_tag_le_12 (k := 1) (by decide)
    have h1 := encode_bytes_len a; have h2 := encode_bytes_len c
    rcases hr with ⟨ha, hc⟩
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode c).length ≤ _
    simp only [List.length_append]; omega
  · have ht := encode_nat_tag_le_12 (k := 2) (by decide)
    have h1 := encode_bytes_len a
    have ha : a.length ≤ 32 := hr
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode a).length ≤ _
    simp only [List.length_append]; omega
  · have ht := encode_nat_tag_le_12 (k := 3) (by decide)
    have h1 := encode_bytes_len a; have h2 := encode_bytes_len c
    rcases hr with ⟨ha, hc⟩
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode c).length ≤ _
    simp only [List.length_append]; omega
  · rcases bu with ⟨ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig⟩
    rcases hr with ⟨h1, h2, h3, hOpk, h4, h5⟩
    dsimp only at h1 h2 h3 hOpk h4 h5
    subst hOpk
    have ht := encode_nat_tag_le_12 (k := 4) (by decide)
    have hik := encode_bytes_len ik; have hspk := encode_bytes_len spk
    have hssig := encode_bytes_len ssig; have hpqpk := encode_bytes_len pqpk
    have hpqsig := encode_bytes_len pqsig
    have hsid := encode_uint32_session_len sid; have hpqid := encode_uint32_session_len pqid
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode sid ++
      BitCodec.encode spk ++ BitCodec.encode ssig ++ BitCodec.encode (none : Option (UInt32 × Bytes)) ++
      BitCodec.encode pqid ++ BitCodec.encode pqpk ++ BitCodec.encode pqsig)).length ≤ _
    simp only [List.length_append, encode_option_none_len]
    simp only [kyberPkLen] at h4; omega
  · rcases hdr with ⟨ik, ek, sid, opk?, pqid, ct⟩
    rcases hr with ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have ht := encode_nat_tag_le_12 (k := 5) (by decide)
    have ho := encode_opt_u32_len_le opk?
    have hik := encode_bytes_len ik; have hek := encode_bytes_len ek; have hct := encode_bytes_len ct
    have hsid := encode_uint32_session_len sid; have hpqid := encode_uint32_session_len pqid
    change (BitCodec.encode (5 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode ek ++
      BitCodec.encode sid ++ BitCodec.encode opk? ++ BitCodec.encode pqid ++ BitCodec.encode ct)).length ≤ _
    simp only [List.length_append]
    simp only [kyberCtLen] at h3; omega
  · rcases dk with ⟨rk, ck, pq⟩
    rcases hdr with ⟨ik, ek, sid, opk?, pqid, ct⟩
    rcases hr with ⟨⟨hdk1, hdk2, hdk3⟩, h1, h2, h3⟩
    dsimp only at hdk1 hdk2 hdk3 h1 h2 h3
    have ht := encode_nat_tag_le_12 (k := 6) (by decide)
    have ho := encode_opt_u32_len_le opk?
    have hrk := encode_bytes_len rk; have hck := encode_bytes_len ck; have hpq := encode_bytes_len pq
    have hik := encode_bytes_len ik; have hek := encode_bytes_len ek; have hct := encode_bytes_len ct
    have hsid := encode_uint32_session_len sid; have hpqid := encode_uint32_session_len pqid
    change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pq) ++
      (BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode sid ++ BitCodec.encode opk? ++
        BitCodec.encode pqid ++ BitCodec.encode ct)).length ≤ _
    simp only [List.length_append]
    simp only [kyberCtLen] at h3; omega
  · have ht := encode_nat_tag_le_12 (k := 7) (by decide)
    change (BitCodec.encode (7 : ℕ)).length ≤ _; omega
  · rcases dk with ⟨rk, ck, pq⟩
    rcases hr with ⟨hdk1, hdk2, hdk3⟩
    dsimp only at hdk1 hdk2 hdk3
    have ht := encode_nat_tag_le_12 (k := 8) (by decide)
    have hrk := encode_bytes_len rk; have hck := encode_bytes_len ck; have hpq := encode_bytes_len pq
    change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pq)).length ≤ _
    simp only [List.length_append]; omega
  · rcases hr with ⟨hSum, h1, h2, h3, h4⟩
    have ht := encode_nat_tag_le_12 (k := 9) (by decide)
    change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode l1 ++ BitCodec.encode l2 ++
      BitCodec.encode l3 ++ BitCodec.encode l4).length ≤ _
    simp only [List.length_append, encode_list_bytes32_len l1 h1, encode_list_bytes32_len l2 h2,
      encode_list_bytes32_len l3 h3, encode_list_bytes32_len l4 h4]
    omega
  · have ht := encode_nat_tag_le_12 (k := 10) (by decide)
    have hsk := encode_bytes_len sk
    have hskL : sk.length ≤ 32 := hr
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ _
    simp only [List.length_append]; omega

/-- Tag-category predicate for `keyIndRT`: `allowBig` permits tags 4/5/6 (`bundleResp`, `hdrResp`,
`initUnfreshResp` ≤ `2 ^ 15`); `allowDh` permits tag 9 (`dhSecretsResp` ≤ `hndlKeyIndAnsBound`). -/
@[expose] def HndlRespTagOK (allowBig allowDh : Bool) :
    (keyIndRT : Ty pqAtomicSig).denote → Prop
  | .inr (.inr (.inr (.inr (.inl _)))) => allowBig = true
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => allowBig = true
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => allowBig = true
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => allowDh = true
  | _ => True

/-- Query-matched response-tag predicate matching `hndlKeyIndAnsBudget S b n q`. -/
@[expose] def HndlRespTagMatchesQuery {S : Setup} (q : KeyIndQuery S)
    (r : (keyIndRT : Ty pqAtomicSig).denote) : Prop :=
  match q with
  | .genSPK _ _ | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => HndlRespTagOK true false r
  | .revealDhSecrets => HndlRespTagOK true true r
  | _ => HndlRespTagOK false false r

/-- Per-query exact bit-length bound for `HndlRespHonest`: ALWAYS `≤ hndlKeyIndAnsBudget S b n q`
whenever `HndlRespTagMatchesQuery q r`! -/
theorem hndlRespHonest_encode_len_le_budget {S : Setup} {b : QueryBudget} {n : ℕ}
    (q : KeyIndQuery S) {r : (keyIndRT : Ty pqAtomicSig).denote}
    (hr : HndlRespHonest S b r) (htag : HndlRespTagMatchesQuery q r) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec q r)).length ≤ hndlKeyIndAnsBudget S b n q := by
  have hGe10 : 2 ^ 10 ≤ hndlKeyIndAnsBudget S b n q := by
    cases q <;> dsimp [hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;> omega
  have hSmall : HndlRespTagOK false false r →
      (BitCodec.encode ((pqKeyIndCodec S).rdec q r)).length ≤ 2 ^ 10 := by
    intro hs
    rcases r with ⟨⟩ | ⟨a, c⟩ | a | ⟨a, c⟩ | bu | hdr | ⟨dk, hdr⟩ | ⟨⟩ | dk | ⟨l1, l2, l3, l4⟩ | sk
    · have ht := encode_nat_tag_le_12 (k := 0) (by decide)
      change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
    · have ht := encode_nat_tag_le_12 (k := 1) (by decide)
      have h1 := encode_bytes_len a; have h2 := encode_bytes_len c
      rcases hr with ⟨ha, hc⟩
      change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode c).length ≤ _
      simp only [List.length_append]; omega
    · have ht := encode_nat_tag_le_12 (k := 2) (by decide)
      have h1 := encode_bytes_len a; have ha : a.length ≤ 32 := hr
      change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode a).length ≤ _
      simp only [List.length_append]; omega
    · have ht := encode_nat_tag_le_12 (k := 3) (by decide)
      have h1 := encode_bytes_len a; have h2 := encode_bytes_len c
      rcases hr with ⟨ha, hc⟩
      change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode c).length ≤ _
      simp only [List.length_append]; omega
    · simp [HndlRespTagOK] at hs
    · simp [HndlRespTagOK] at hs
    · simp [HndlRespTagOK] at hs
    · have ht := encode_nat_tag_le_12 (k := 7) (by decide)
      change (BitCodec.encode (7 : ℕ)).length ≤ _; omega
    · rcases dk with ⟨rk, ck, pq⟩; rcases hr with ⟨hdk1, hdk2, hdk3⟩
      dsimp only at hdk1 hdk2 hdk3
      have ht := encode_nat_tag_le_12 (k := 8) (by decide)
      have hrk := encode_bytes_len rk; have hck := encode_bytes_len ck; have hpq := encode_bytes_len pq
      change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pq)).length ≤ _
      simp only [List.length_append]; omega
    · simp [HndlRespTagOK] at hs
    · have ht := encode_nat_tag_le_12 (k := 10) (by decide)
      have hsk := encode_bytes_len sk; have hskL : sk.length ≤ 32 := hr
      change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ _
      simp only [List.length_append]; omega
  have hBig : HndlRespTagOK true false r →
      (BitCodec.encode ((pqKeyIndCodec S).rdec q r)).length ≤ 2 ^ 15 := by
    intro hb
    rcases r with ⟨⟩ | ⟨a, c⟩ | a | ⟨a, c⟩ | bu | hdr | ⟨dk, hdr⟩ | ⟨⟩ | dk | ⟨l1, l2, l3, l4⟩ | sk
    · exact (hSmall trivial).trans (by decide)
    · exact (hSmall trivial).trans (by decide)
    · exact (hSmall trivial).trans (by decide)
    · exact (hSmall trivial).trans (by decide)
    · rcases bu with ⟨ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig⟩
      rcases hr with ⟨h1, h2, h3, hOpk, h4, h5⟩
      dsimp only at h1 h2 h3 hOpk h4 h5; subst hOpk
      have ht := encode_nat_tag_le_12 (k := 4) (by decide)
      have hik := encode_bytes_len ik; have hspk := encode_bytes_len spk
      have hssig := encode_bytes_len ssig; have hpqpk := encode_bytes_len pqpk
      have hpqsig := encode_bytes_len pqsig
      have hsid := encode_uint32_session_len sid; have hpqid := encode_uint32_session_len pqid
      change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode sid ++
        BitCodec.encode spk ++ BitCodec.encode ssig ++ BitCodec.encode (none : Option (UInt32 × Bytes)) ++
        BitCodec.encode pqid ++ BitCodec.encode pqpk ++ BitCodec.encode pqsig)).length ≤ _
      simp only [List.length_append, encode_option_none_len]
      simp only [kyberPkLen] at h4; omega
    · rcases hdr with ⟨ik, ek, sid, opk?, pqid, ct⟩
      rcases hr with ⟨h1, h2, h3⟩; dsimp only at h1 h2 h3
      have ht := encode_nat_tag_le_12 (k := 5) (by decide)
      have ho := encode_opt_u32_len_le opk?
      have hik := encode_bytes_len ik; have hek := encode_bytes_len ek; have hct := encode_bytes_len ct
      have hsid := encode_uint32_session_len sid; have hpqid := encode_uint32_session_len pqid
      change (BitCodec.encode (5 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode ek ++
        BitCodec.encode sid ++ BitCodec.encode opk? ++ BitCodec.encode pqid ++ BitCodec.encode ct)).length ≤ _
      simp only [List.length_append]; simp only [kyberCtLen] at h3; omega
    · rcases dk with ⟨rk, ck, pq⟩; rcases hdr with ⟨ik, ek, sid, opk?, pqid, ct⟩
      rcases hr with ⟨⟨hdk1, hdk2, hdk3⟩, h1, h2, h3⟩
      dsimp only at hdk1 hdk2 hdk3 h1 h2 h3
      have ht := encode_nat_tag_le_12 (k := 6) (by decide)
      have ho := encode_opt_u32_len_le opk?
      have hrk := encode_bytes_len rk; have hck := encode_bytes_len ck; have hpq := encode_bytes_len pq
      have hik := encode_bytes_len ik; have hek := encode_bytes_len ek; have hct := encode_bytes_len ct
      have hsid := encode_uint32_session_len sid; have hpqid := encode_uint32_session_len pqid
      change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pq) ++
        (BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode sid ++ BitCodec.encode opk? ++
          BitCodec.encode pqid ++ BitCodec.encode ct)).length ≤ _
      simp only [List.length_append]; simp only [kyberCtLen] at h3; omega
    · exact (hSmall trivial).trans (by decide)
    · exact (hSmall trivial).trans (by decide)
    · simp [HndlRespTagOK] at hb
    · exact (hSmall trivial).trans (by decide)
  cases q with
  | genSPK _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _ => exact hBig htag
  | revealDhSecrets => exact hndlRespHonest_encode_len_le .revealDhSecrets hr
  | _ => exact (hSmall htag).trans hGe10

/-- Worst-case bit-length bound for `HndlRespInv S b 14563`: ALWAYS `≤ hndlKeyIndIOBound S b n + 10000000`
(directly discharging `CompileShared.hndlKeyIndRSer_time_le_tsMax`)! -/
theorem hndlRespInv_bits_len_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    {r : (keyIndRT : Ty pqAtomicSig).denote} (hr : HndlRespInv S b 14563 r) :
    ((hndlKeyIndRSer w []).bits r).length ≤ hndlKeyIndIOBound S b n + 10000000 := by
  rw [hndlKeyIndRSer_bits w [] (KeyIndQuery.roQuery (S := S) []) r]
  have hDh : 16 + 290 * activeMDh S b ≤ hndlKeyIndIOBound S b n := by
    unfold hndlKeyIndIOBound hndlKeyIndAnsBound activeMDh activeMOn; omega
  rcases r with ⟨⟩ | ⟨a, c⟩ | a | ⟨a, c⟩ | bu | hdr | ⟨dk, hdr⟩ | ⟨⟩ | dk | ⟨l1, l2, l3, l4⟩ | sk
  · have ht := encode_nat_tag_le_12 (k := 0) (by decide)
    change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
  · have ht := encode_nat_tag_le_12 (k := 1) (by decide)
    have h1 := encode_bytes_len a; have h2 := encode_bytes_len c
    rcases hr with ⟨ha, hc⟩
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode c).length ≤ _
    simp only [List.length_append]; omega
  · have ht := encode_nat_tag_le_12 (k := 2) (by decide)
    have h1 := encode_bytes_len a
    have ha : a.length ≤ 14563 := hr
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode a).length ≤ _
    simp only [List.length_append]; omega
  · have ht := encode_nat_tag_le_12 (k := 3) (by decide)
    have h1 := encode_bytes_len a; have h2 := encode_bytes_len c
    rcases hr with ⟨ha, hc⟩
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode c).length ≤ _
    simp only [List.length_append]; omega
  · rcases bu with ⟨ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig⟩
    rcases hr with ⟨h1, h2, h3, hOpk, h4, h5⟩
    dsimp only at h1 h2 h3 hOpk h4 h5
    subst hOpk
    have ht := encode_nat_tag_le_12 (k := 4) (by decide)
    have hik := encode_bytes_len ik; have hspk := encode_bytes_len spk
    have hssig := encode_bytes_len ssig; have hpqpk := encode_bytes_len pqpk
    have hpqsig := encode_bytes_len pqsig
    have hsid := encode_uint32_session_len sid; have hpqid := encode_uint32_session_len pqid
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode sid ++
      BitCodec.encode spk ++ BitCodec.encode ssig ++ BitCodec.encode (none : Option (UInt32 × Bytes)) ++
      BitCodec.encode pqid ++ BitCodec.encode pqpk ++ BitCodec.encode pqsig)).length ≤ _
    simp only [List.length_append, encode_option_none_len]
    omega
  · rcases hdr with ⟨ik, ek, sid, opk?, pqid, ct⟩
    rcases hr with ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have ht := encode_nat_tag_le_12 (k := 5) (by decide)
    have ho := encode_opt_u32_len_le opk?
    have hik := encode_bytes_len ik; have hek := encode_bytes_len ek; have hct := encode_bytes_len ct
    have hsid := encode_uint32_session_len sid; have hpqid := encode_uint32_session_len pqid
    change (BitCodec.encode (5 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode ek ++
      BitCodec.encode sid ++ BitCodec.encode opk? ++ BitCodec.encode pqid ++ BitCodec.encode ct)).length ≤ _
    simp only [List.length_append]
    omega
  · rcases dk with ⟨rk, ck, pq⟩
    rcases hdr with ⟨ik, ek, sid, opk?, pqid, ct⟩
    rcases hr with ⟨⟨hdk1, hdk2, hdk3⟩, h1, h2, h3⟩
    dsimp only at hdk1 hdk2 hdk3 h1 h2 h3
    have ht := encode_nat_tag_le_12 (k := 6) (by decide)
    have ho := encode_opt_u32_len_le opk?
    have hrk := encode_bytes_len rk; have hck := encode_bytes_len ck; have hpq := encode_bytes_len pq
    have hik := encode_bytes_len ik; have hek := encode_bytes_len ek; have hct := encode_bytes_len ct
    have hsid := encode_uint32_session_len sid; have hpqid := encode_uint32_session_len pqid
    change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pq) ++
      (BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode sid ++ BitCodec.encode opk? ++
        BitCodec.encode pqid ++ BitCodec.encode ct)).length ≤ _
    simp only [List.length_append]
    omega
  · have ht := encode_nat_tag_le_12 (k := 7) (by decide)
    change (BitCodec.encode (7 : ℕ)).length ≤ _; omega
  · rcases dk with ⟨rk, ck, pq⟩
    rcases hr with ⟨hdk1, hdk2, hdk3⟩
    dsimp only at hdk1 hdk2 hdk3
    have ht := encode_nat_tag_le_12 (k := 8) (by decide)
    have hrk := encode_bytes_len rk; have hck := encode_bytes_len ck; have hpq := encode_bytes_len pq
    change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pq)).length ≤ _
    simp only [List.length_append]; omega
  · rcases hr with ⟨hSum, h1, h2, h3, h4⟩
    have ht := encode_nat_tag_le_12 (k := 9) (by decide)
    change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode l1 ++ BitCodec.encode l2 ++
      BitCodec.encode l3 ++ BitCodec.encode l4).length ≤ _
    simp only [List.length_append, encode_list_bytes32_len l1 h1, encode_list_bytes32_len l2 h2,
      encode_list_bytes32_len l3 h3, encode_list_bytes32_len l4 h4]
    omega
  · have ht := encode_nat_tag_le_12 (k := 10) (by decide)
    have hsk := encode_bytes_len sk
    have hskL : sk.length ≤ 14563 := hr
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ _
    simp only [List.length_append]; omega

/-! ### 3.1. Support Helpers for `sampBytes32`, `sampRandom64`, `sampDRKey96`, `sampIndex`, `genNormalSlotsC`, `genChalSlotsC` -/

theorem mem_gsupp_sampBytes32 {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ} {bs : Bytes}
    (h : bs ∈ gsupp (pqAuthChalIface C) A (wireEval (ActiveProgs.sampBytes32 (C := C)) ρ)) :
    bs.length = 32 := by
  simp only [ActiveProgs.sampBytes32, bindV, wireEval] at h
  obtain ⟨bv, -, hret⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
  have hEq := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hret
  subst hEq
  change (_root_.SignalPqxdh.word256ToBytes bv).length = 32
  unfold _root_.SignalPqxdh.word256ToBytes
  exact List.length_ofFn

theorem mem_gsupp_sampRandom64 {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ} {bs : Bytes}
    (h : bs ∈ gsupp (pqAuthChalIface C) A (wireEval (ActiveProgs.sampRandom64 (C := C)) ρ)) :
    bs.length = 64 := by
  simp only [ActiveProgs.sampRandom64, bindV, wireEval] at h
  obtain ⟨b1, h1, h⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
  obtain ⟨b2, h2, hret⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
  have hEq := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hret
  subst hEq
  change (b1 ++ b2).length = 64
  rw [List.length_append, mem_gsupp_sampBytes32 h1, mem_gsupp_sampBytes32 h2]

theorem mem_gsupp_sampDRKey96 {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ} {dk : (drKeyT : Ty pqAtomicSig).denote}
    (h : dk ∈ gsupp (pqAuthChalIface C) A (wireEval (ActiveProgs.sampDRKey96 (C := C)) ρ)) :
    DrKeyLenLe 32 dk := by
  simp only [ActiveProgs.sampDRKey96, bindV, wireEval] at h
  obtain ⟨k1, h1, h⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
  obtain ⟨k2, h2, h⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
  obtain ⟨k3, h3, hret⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
  have hEq := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hret
  subst hEq
  simp only [DrKeyLenLe, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
  exact ⟨by rw [mem_gsupp_sampBytes32 h1], by rw [mem_gsupp_sampBytes32 h2],
    by rw [mem_gsupp_sampBytes32 h3]⟩

theorem mem_gsupp_sampIndex_lt {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ} {N k : ℕ} (hN : 0 < N)
    (h : k ∈ gsupp (pqAuthChalIface C) A (wireEval (sampIndex (C := C) N) ρ)) :
    k < N := by
  have h1 := Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_coins_subset A _ h
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  change k ∈ support (if h' : 0 < N then
      letI : NeZero N := ⟨Nat.ne_of_gt h'⟩
      (do let x ← ($ᵗ (Fin N) : ProbComp (Fin N)); pure x.val)
    else pure 0) at h1
  simp only [hN, ↓reduceDIte, mem_support_bind_iff] at h1
  rcases h1 with ⟨f, -, h2⟩
  rw [mem_support_pure_iff] at h2
  subst h2
  exact f.isLt

theorem mem_gsupp_sampIndex {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ} {N k : ℕ}
    (h : k ∈ gsupp (pqAuthChalIface C) A (wireEval (sampIndex (C := C) N) ρ)) :
    k ≤ N := by
  by_cases hN : 0 < N
  · exact Nat.le_of_lt (mem_gsupp_sampIndex_lt hN h)
  · have h1 := Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_coins_subset A _ h
    change k ∈ support (if h' : 0 < N then
        letI : NeZero N := ⟨Nat.ne_of_gt h'⟩
        (do let x ← ($ᵗ (Fin N) : ProbComp (Fin N)); pure x.val)
      else pure 0) at h1
    simp only [hN, ↓reduceDIte, mem_support_pure_iff] at h1
    omega

theorem mem_gsupp_query {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {g : I.Tag} {e : Expr pqAtomicOps Γ (I.dom g)}
    {ρ : Env Γ} {y : (I.cod g).denote}
    (h : y ∈ gsupp I A (wireEval (Comp.query g e) ρ)) :
    A g (e.eval ρ) y :=
  Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A g (e.eval ρ) h

private theorem iterM_gsupp_inv {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {α : Type} {f : α → OracleComp (unifSpec + wireSpec I) α}
    {P : ℕ → α → Prop} {init : α} (h0 : P 0 init)
    (hStep : ∀ k a b, P k a → b ∈ gsupp I A (f a) → P (k + 1) b) :
    ∀ k res, res ∈ gsupp I A (_root_.ReductionDsl.iterM f k init) → P k res := by
  intro k
  induction k with
  | zero =>
      intro res h
      have he := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure h
      subst he; exact h0
  | succ k ih =>
      intro res h
      rw [Computational.Proofs.WordRAM.Compile.CompFitsVal.iterM_succ_right] at h
      obtain ⟨a, ha, hb⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
      exact hStep k a res (ih a ha) hb

theorem mem_gsupp_genNormalSlotsC {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} (hB32 : 32 ≤ B)
    (hEnc : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
      | none => True | some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B)
    (M_send : ℕ) {Γ₀ Γ : List (Ty pqAtomicSig)} [ActiveProgs.HExt Γ₀ Γ]
    (pqPk : Var Γ₀ (PB 1568)) (ρ : Env Γ) {slots : List kemSlotT.denote}
    (h : slots ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genNormalSlotsC (C := C) M_send pqPk) ρ)) :
    slots.length ≤ M_send ∧
    (∀ sl ∈ slots, sl.1 ≤ M_send ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B) := by
  simp only [genNormalSlotsC, bindV, wireEval] at h
  obtain ⟨res, hIter, hret⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
  have hEq := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hret
  subst hEq
  have hRes := iterM_gsupp_inv
    (P := fun k (acc : ℕ × List kemSlotT.denote) =>
      acc.1 = k ∧ acc.2.length ≤ k ∧
      ∀ sl ∈ acc.2, sl.1 < k ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B)
    ⟨rfl, le_rfl, fun _ hM => by simp [Expr.eval] at hM⟩
    (fun k a acc ⟨ha1, haLen, haWf⟩ hStep => by
      obtain ⟨coins, -, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
      obtain ⟨randSs, hRand, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
      obtain ⟨enc?, hEncG, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
      have hRandL := mem_gsupp_sampBytes32 hRand
      have hEncB := hEnc _ _ (mem_gsupp_query hEncG)
      cases enc? with
      | none =>
          have hE := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hStep
          subst hE
          simp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
          refine ⟨by omega, by omega, fun sl hsl => ?_⟩
          obtain ⟨h1, h2, h3, h4⟩ := haWf sl hsl
          exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩
      | some p =>
          have hE := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hStep
          subst hE
          simp only [ActiveProgs.wkE, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
            Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get, List.length_cons]
          refine ⟨by omega, by omega, fun sl hsl => ?_⟩
          rcases List.mem_cons.mp hsl with rfl | hslOld
          · exact ⟨by dsimp only; rw [ha1]; exact Nat.lt_succ_self k, hEncB.2, hEncB.1,
              by dsimp only; omega⟩
          · obtain ⟨h1, h2, h3, h4⟩ := haWf sl hslOld
            exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩)
    M_send res hIter
  exact ⟨hRes.2.1, fun sl hsl => let ⟨h1, h2, h3, h4⟩ := hRes.2.2 sl hsl; ⟨Nat.le_of_lt h1, h2, h3, h4⟩⟩

theorem mem_gsupp_genNormalSlotsC_honest {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    (hEnc : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
      | none => True | some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen)
    (M_send : ℕ) {Γ₀ Γ : List (Ty pqAtomicSig)} [ActiveProgs.HExt Γ₀ Γ]
    (pqPk : Var Γ₀ (PB 1568)) (ρ : Env Γ) {slots : List kemSlotT.denote}
    (h : slots ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genNormalSlotsC (C := C) M_send pqPk) ρ)) :
    ∀ sl ∈ slots, sl.2.1.length = kyberCtLen := by
  simp only [genNormalSlotsC, bindV, wireEval] at h
  obtain ⟨res, hIter, hret⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
  have hEq := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hret
  subst hEq
  exact iterM_gsupp_inv
    (P := fun _ (acc : ℕ × List kemSlotT.denote) => ∀ sl ∈ acc.2, sl.2.1.length = kyberCtLen)
    (fun _ hM => by simp [Expr.eval] at hM)
    (fun _ a acc ha hStep => by
      obtain ⟨_, -, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
      obtain ⟨_, -, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
      obtain ⟨enc?, hEncG, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
      have hEncB := hEnc _ _ (mem_gsupp_query hEncG)
      cases enc? with
      | none =>
          have hE := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hStep
          subst hE; exact ha
      | some p =>
          have hE := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hStep
          subst hE
          simp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
          intro sl hsl
          rcases List.mem_cons.mp hsl with rfl | hslOld
          · exact hEncB.2
          · exact ha sl hslOld)
    M_send res hIter

theorem mem_gsupp_genChalSlotsC {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} (hB1568 : kyberCtLen ≤ B)
    (hEnc : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
      | none => True | some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B)
    (M_send : ℕ) {Γ₀ Γ : List (Ty pqAtomicSig)} [ActiveProgs.HExt Γ₀ Γ]
    (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32)) (sStar : Var Γ₀ .nat)
    (ρ : Env Γ)
    (hCt : (ρ.get (ActiveProgs.wkV ctStar)).length ≤ kyberCtLen)
    (hSs : (ρ.get (ActiveProgs.wkV ssStar)).length ≤ 32)
    {slots : List kemSlotT.denote}
    (h : slots ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genChalSlotsC (C := C) M_send pkStar ctStar ssStar sStar) ρ)) :
    slots.length ≤ M_send ∧
    (∀ sl ∈ slots, sl.1 ≤ M_send ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B) := by
  simp only [genChalSlotsC, bindV, wireEval] at h
  obtain ⟨res, hIter, hret⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
  have hEq := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hret
  subst hEq
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ kyberCtLen) hB1568
  have hRes := iterM_gsupp_inv
    (P := fun k (acc : ℕ × List kemSlotT.denote) =>
      acc.1 = k ∧ acc.2.length ≤ k ∧
      ∀ sl ∈ acc.2, sl.1 < k ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B)
    ⟨rfl, le_rfl, fun _ hM => by simp [Expr.eval] at hM⟩
    (fun k a acc ⟨ha1, haLen, haWf⟩ hStep => by
      split_ifs at hStep
      · have hE := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hStep
        subst hE
        simp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get, List.length_cons]
        refine ⟨by omega, by omega, fun sl hsl => ?_⟩
        rcases List.mem_cons.mp hsl with rfl | hslOld
        · exact ⟨by dsimp only; rw [ha1]; exact Nat.lt_succ_self k, le_trans hCt hB1568,
            le_trans hSs hB32, le_trans hSs hB32⟩
        · obtain ⟨h1, h2, h3, h4⟩ := haWf sl hslOld
          exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩
      · obtain ⟨_, -, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
        obtain ⟨randSs, hRand, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
        obtain ⟨enc?, hEncG, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
        have hRandL := mem_gsupp_sampBytes32 hRand
        have hEncB := hEnc _ _ (mem_gsupp_query hEncG)
        cases enc? with
        | none =>
            have hE := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hStep
            subst hE
            simp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
            refine ⟨by omega, by omega, fun sl hsl => ?_⟩
            obtain ⟨h1, h2, h3, h4⟩ := haWf sl hsl
            exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩
        | some p =>
            have hE := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hStep
            subst hE
            simp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get, List.length_cons]
            refine ⟨by omega, by omega, fun sl hsl => ?_⟩
            rcases List.mem_cons.mp hsl with rfl | hslOld
            · exact ⟨by dsimp only; rw [ha1]; exact Nat.lt_succ_self k, hEncB.2, hEncB.1,
                by dsimp only; omega⟩
            · obtain ⟨h1, h2, h3, h4⟩ := haWf sl hslOld
              exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩)
    M_send res hIter
  exact ⟨hRes.2.1, fun sl hsl => let ⟨h1, h2, h3, h4⟩ := hRes.2.2 sl hsl; ⟨Nat.le_of_lt h1, h2, h3, h4⟩⟩

theorem mem_gsupp_genChalSlotsC_honest {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    (hEnc : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
      | none => True | some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen)
    (M_send : ℕ) {Γ₀ Γ : List (Ty pqAtomicSig)} [ActiveProgs.HExt Γ₀ Γ]
    (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32)) (sStar : Var Γ₀ .nat)
    (ρ : Env Γ) (hCt : (ρ.get (ActiveProgs.wkV ctStar)).length = kyberCtLen)
    {slots : List kemSlotT.denote}
    (h : slots ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genChalSlotsC (C := C) M_send pkStar ctStar ssStar sStar) ρ)) :
    ∀ sl ∈ slots, sl.2.1.length = kyberCtLen := by
  simp only [genChalSlotsC, bindV, wireEval] at h
  obtain ⟨res, hIter, hret⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind h
  have hEq := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hret
  subst hEq
  exact iterM_gsupp_inv
    (P := fun _ (acc : ℕ × List kemSlotT.denote) => ∀ sl ∈ acc.2, sl.2.1.length = kyberCtLen)
    (fun _ hM => by simp [Expr.eval] at hM)
    (fun _ a acc ha hStep => by
      split_ifs at hStep
      · have hE := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hStep
        subst hE
        simp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
        intro sl hsl
        rcases List.mem_cons.mp hsl with rfl | hslOld
        · exact hCt
        · exact ha sl hslOld
      · obtain ⟨_, -, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
        obtain ⟨_, -, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
        obtain ⟨enc?, hEncG, hStep⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hStep
        have hEncB := hEnc _ _ (mem_gsupp_query hEncG)
        cases enc? with
        | none =>
            have hE := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hStep
            subst hE; exact ha
        | some p =>
            have hE := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hStep
            subst hE
            simp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
            intro sl hsl
            rcases List.mem_cons.mp hsl with rfl | hslOld
            · exact hEncB.2
            · exact ha sl hslOld)
    M_send res hIter

/-! ### 3.2. `init` Establishes `HndlStateInv` & `HndlStateHonest` -/

theorem hndlKemCcaClampedInitC_inv (S : Setup) (b : QueryBudget) (A : AnsPred pqKemCcaIface)
    (B : ℕ) (x : Bytes × Bytes × Bytes) {v : Unit × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface A (wireEval (hndlKemCcaClampedInitC S b) (.cons x .nil))) :
    HndlStateInv S b (hndlKemDecQueryBudget S b) B v.2 ∧
    (KemCcaInHonest x → HndlStateHonest S true v.2) := by
  simp only [hndlKemCcaClampedInitC, letV, bindV, wireEval] at hv
  obtain ⟨safeChal, hSC, hv⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hv
  have hSCeq := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hSC
  obtain ⟨secb, -, hv⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hv
  obtain ⟨bStar, hbStar, hv⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hv
  obtain ⟨sStar, hsStar, hret⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hv
  have hEq := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hret
  subst hEq
  have hbL : (bStar : ℕ) ≤ activeMSpk S b := by
    have hlt := mem_gsupp_sampIndex_lt (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)) hbStar
    dsimp only [Ty.denote] at hlt ⊢; omega
  have hsL : (sStar : ℕ) ≤ activeMSend S b := by
    have hlt := mem_gsupp_sampIndex_lt (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)) hsStar
    dsimp only [Ty.denote] at hlt ⊢; omega
  have hSafeLen : safeChal.1.length ≤ kyberPkLen ∧ safeChal.2.1.length ≤ kyberCtLen ∧
      safeChal.2.2.length ≤ 32 := by
    subst hSCeq
    simp only [Expr.eval, ePbLen, eEmptyPb, pqOp, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get,
      pqAtomicOps, AtomicPureOp.eval]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨le_of_eq hc.1, le_of_eq hc.2.1, le_of_eq hc.2.2⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  refine ⟨{
    onLe := Nat.zero_le _, spkLe := Nat.zero_le _, sendLe := Nat.zero_le _, recvLe := Nat.zero_le _,
    remLe := le_rfl, bStarLe := hbL, sStarLe := hsL,
    prinsLen := Nat.zero_le _, spksLen := Nat.zero_le _, opksLen := Nat.zero_le _,
    advLen := Nat.zero_le _, initLen := Nat.zero_le _, respLen := Nat.zero_le _,
    uOpkLen := Nat.zero_le _, uNoOpkLen := Nat.zero_le _, seenLen := Nat.zero_le _,
    prfLen := Nat.zero_le _, dhSum := Nat.zero_le _, sessSum := Nat.zero_le _,
    chalLen := hSafeLen,
    prinsWf := (fun _ hM => nomatch hM), spksWf := (fun _ hM => nomatch hM),
    opksWf := (fun _ hM => nomatch hM), advWf := (fun _ hM => nomatch hM),
    initWf := (fun _ hM => nomatch hM), respWf := (fun _ hM => nomatch hM),
    uOpkWf := (fun _ hM => nomatch hM), uNoOpkWf := (fun _ hM => nomatch hM),
    seenWf := (fun _ hM => nomatch hM), prfWf := (fun _ hM => nomatch hM) },
    fun hx => {
      chalCt := fun _ => by
        obtain ⟨hPk, hCt, hSs⟩ := hx
        subst hSCeq
        simp only [vChalIn, mkState, Expr.eval, ePbLen, pqOp, ActiveProgs.hv,
          ActiveProgs.HExt.wk, Env.get, pqAtomicOps, AtomicPureOp.eval, hPk, hCt, hSs,
          decide_true, Bool.and_self, ↓reduceIte],
      prinsIk32 := (fun _ hM => nomatch hM), spksCt := (fun _ hM => nomatch hM),
      initDk32 := (fun _ hM => nomatch hM), respDk32 := (fun _ hM => nomatch hM),
      prfDk32 := (fun _ hM => nomatch hM) }⟩

theorem hndlHkdfPrfInitC_inv (S : Setup) (b : QueryBudget) (A : AnsPred pqHkdfPrfIface)
    (B : ℕ) {v : Unit × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface A (wireEval (hndlHkdfPrfInitC S b) (.cons () .nil))) :
    HndlStateInv S b (hndlHkdfPrfQueryBudget S b) B v.2 ∧ HndlStateHonest S false v.2 := by
  simp only [hndlHkdfPrfInitC, bindV, wireEval] at hv
  obtain ⟨secb, -, hv⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hv
  obtain ⟨bStar, hbStar, hv⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hv
  obtain ⟨sStar, hsStar, hret⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hv
  have hEq := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hret
  subst hEq
  have hbL : (bStar : ℕ) ≤ activeMSpk S b := by
    have hlt := mem_gsupp_sampIndex_lt (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)) hbStar
    dsimp only [Ty.denote] at hlt ⊢; omega
  have hsL : (sStar : ℕ) ≤ activeMSend S b := by
    have hlt := mem_gsupp_sampIndex_lt (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)) hsStar
    dsimp only [Ty.denote] at hlt ⊢; omega
  refine ⟨{
    onLe := Nat.zero_le _, spkLe := Nat.zero_le _, sendLe := Nat.zero_le _, recvLe := Nat.zero_le _,
    remLe := le_rfl, bStarLe := hbL, sStarLe := hsL,
    prinsLen := Nat.zero_le _, spksLen := Nat.zero_le _, opksLen := Nat.zero_le _,
    advLen := Nat.zero_le _, initLen := Nat.zero_le _, respLen := Nat.zero_le _,
    uOpkLen := Nat.zero_le _, uNoOpkLen := Nat.zero_le _, seenLen := Nat.zero_le _,
    prfLen := Nat.zero_le _, dhSum := Nat.zero_le _, sessSum := Nat.zero_le _,
    chalLen := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
    prinsWf := (fun _ hM => nomatch hM), spksWf := (fun _ hM => nomatch hM),
    opksWf := (fun _ hM => nomatch hM), advWf := (fun _ hM => nomatch hM),
    initWf := (fun _ hM => nomatch hM), respWf := (fun _ hM => nomatch hM),
    uOpkWf := (fun _ hM => nomatch hM), uNoOpkWf := (fun _ hM => nomatch hM),
    seenWf := (fun _ hM => nomatch hM), prfWf := (fun _ hM => nomatch hM) },
    { chalCt := (fun hF => nomatch hF),
      prinsIk32 := (fun _ hM => nomatch hM), spksCt := (fun _ hM => nomatch hM),
      initDk32 := (fun _ hM => nomatch hM), respDk32 := (fun _ hM => nomatch hM),
      prfDk32 := (fun _ hM => nomatch hM) }⟩

end StateAndRespInv

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds
