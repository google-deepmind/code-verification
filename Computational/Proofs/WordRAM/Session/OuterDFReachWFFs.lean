/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFReachWFSem  -- proof-setup: allow-public-import re-exports DslRedWFit and dfQueryFit for B_fs / B_fs_u / OuterDFDslFitHoles
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import OuterDFDslFitHoles appears in exported theorem
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sharedWF_fs and sessionClassesAbs appear in exported theorems
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import fsaeadMultiAtomicIface and substQueryRed appear in exported combinator
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs  -- proof-setup: allow-public-import coinBranchRed and Stage-2 multi-FS programs appear in exported theorems
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.FsAtomicMacros

/-!
# Stage-2 Multi-Session FS-AEAD Combinators & `OuterDFDslFitHoles` Assembly (`OuterDFReachWFFs`)

**Not trusted.** Provides the Stage-2 multi-session FS-AEAD `DslRedWFit` combinators (`coinBranchRed`,
`ckaCoinBranchDFRed`, `dummyFsStage2AtomicProg`, `fsMultiPureAuxBundle` lifting, `compileFsMultiDFAtomic`
decomposition, and outer epoch-clamping for `B_fs` / `B_fs_u`) and assembles
`v1SessionRedsHaltedClamped_outerDFDslFitHoles` closing all 10 `OuterDFDslFitHoles` obligations on
`v1SessionRedsHaltedClamped` (with 7/10 arms unconditionally closed from `OuterDFReachWFCodec` and
`OuterDFReachWFSem`, and `B_fs` / `B_fs_u` reduced across all clamping, dummy, coin-branching, and
`PureAux` adapter layers to `OuterDFMultiFsCoreFit`).
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction handlerImpl
  FSAEADTag atomicSig atomicFig8Ops fsaeadHeaderIface fig8SmCodecDF)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun CKASamp)
open CryptoGames.PRFPRNG (prngSig prngSMCodecDF fsaeadHeaderAdIface)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface
  redFSAuthDFPaperMultiProg redFSAuthDFPaperMultiBucketModeProg)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsPaper v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq)
open CryptoVerification.E2E.RAM (FsG Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.OuterDFReachWFFs

open Computational.Proofs.ReductionDsl.MacroLift (toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxRed)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (lpubOfV_lpubV lctOfV_lctV)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMultiProg redFSAuthDFShiftedDir2PaperMultiProg)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA toDenCKA
  ckaDFToFig8Adapters fig8SplitIn_eval fig8AdaptQDF_eval_cka fig8AdaptRDF_eval_cka)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow ckaOpMacro_eval)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (substQueryRed initRouterStExpr
  routerQueryMacro toFsTag fsaeadMultiAtomicIface fsMultiSampMacro fsMultiPureAuxBundle
  compileFsMultiDFAtomic)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (renWk1 renSkip1 coinBranchRed
  ckaCoinBranchDFRed redFSAuthDFPaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg
  redFSAuthDFShiftedDir2PaperMultiAtomicProg redFSAuthDFCasePaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductions
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductionFamily_of_gt)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeader_fwdU)
open Computational.Proofs.WordRAM.Session.LinkSlices (sharedWF_fs sharedWF_df sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (WFits)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit OuterDFDslFitHoles)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (dfQueryFit
  allGameQueries_dfQueryFit_of_sessionClassesAbs
  sharedWF_df_default dslRedWFit_const_default dslRedWFit_dummyFig8SmDFRed
  dslRedWFit_compilePureAuxRed dslRedWFit_compileFsDFAtomic dslRedWFit_clampDFFsRed
  v1SessionRedsHaltedClamped_challSimDF_dslRedWFit support_simulateQ_liftP_inv)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFSem (
  v1SessionRedsHaltedClamped_B_cka_dslRedWFit
  v1SessionRedsHaltedClamped_B_prng_dslRedWFit
  v1SessionRedsHaltedClamped_B_cka_u_dslRedWFit
  v1SessionRedsHaltedClamped_B_prng_u_dslRedWFit)

/-! ## 1. `coinBranchRed`, `ckaCoinBranchDFRed`, and `dummyFsStage2AtomicProg` `DslRedWFit` -/

section Stage2Combinators

private theorem coinBranchRed_impl_inr_inl {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (cCoin : Comp O I [rIn] .bool) (R₁ R₂ : CostedReduction O I G Cd rIn aIn aOut out)
    (t : G.Domain) (s₁ : R₁.σ.denote) : ((coinBranchRed cCoin R₁ R₂).impl (.inr t)).run
        (Sum.inl s₁ : (coinBranchRed cCoin R₁ R₂).σ.denote) =
      (fun p : (unifSpec + G).Range (.inr t) × R₁.σ.denote =>
        (p.1, (Sum.inl p.2 : (coinBranchRed cCoin R₁ R₂).σ.denote))) <$>
        (R₁.impl (.inr t)).run s₁ := by
  have hren : (R₁.handle.renameM renSkip1).eval
      (Env.cons s₁ (Env.cons (t := .sum R₁.σ R₂.σ) (Sum.inl s₁) (Env.cons (Cd.qenc t) Env.nil))) =
      R₁.handle.eval (Env.cons s₁ (Env.cons (Cd.qenc t) Env.nil)) :=
    R₁.handle.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)
  dsimp only [CostedReduction.impl, coinBranchRed, handlerImpl]
  simp only [StateT.run_mk, Comp.eval, Expr.eval, Env.get, hren,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

private theorem coinBranchRed_impl_inr_inr {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (cCoin : Comp O I [rIn] .bool) (R₁ R₂ : CostedReduction O I G Cd rIn aIn aOut out)
    (t : G.Domain) (s₂ : R₂.σ.denote) : ((coinBranchRed cCoin R₁ R₂).impl (.inr t)).run
        (Sum.inr s₂ : (coinBranchRed cCoin R₁ R₂).σ.denote) =
      (fun p : (unifSpec + G).Range (.inr t) × R₂.σ.denote =>
        (p.1, (Sum.inr p.2 : (coinBranchRed cCoin R₁ R₂).σ.denote))) <$>
        (R₂.impl (.inr t)).run s₂ := by
  have hren : (R₂.handle.renameM renSkip1).eval
      (Env.cons s₂ (Env.cons (t := .sum R₁.σ R₂.σ) (Sum.inr s₂) (Env.cons (Cd.qenc t) Env.nil))) =
      R₂.handle.eval (Env.cons s₂ (Env.cons (Cd.qenc t) Env.nil)) :=
    R₂.handle.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)
  dsimp only [CostedReduction.impl, coinBranchRed, handlerImpl]
  simp only [StateT.run_mk, Comp.eval, Expr.eval, Env.get, hren,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

/-- `coinBranchRed` preserves `DslRedWFit` whenever `cCoin` only queries uniform coins. -/
theorem dslRedWFit_coinBranchRed {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I : Iface S (unifSpec + W)} {Cd : GameCodec S G} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop} {qF : ℕ} (cCoin : Comp O I [.unit] .bool)
    (hCoin : ∃ p : ProbComp Bool, cCoin.eval (.cons () .nil) = I.liftP p) (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (R₁ R₂ : CostedReduction O I G Cd .unit .unit .bool .bool) (h₁ : DslRedWFit WF_W WF_G Q_in qF R₁)
    (h₂ : DslRedWFit WF_W WF_G Q_in qF R₂) : DslRedWFit WF_W WF_G Q_in qF (coinBranchRed cCoin R₁ R₂) where
  default_fit := h₁.default_fit
  step_fit hFit := by
    obtain ⟨pCoin, hpCoin⟩ := hCoin
    obtain ⟨Inv₁, hC₁, hI₁, hS₁⟩ := h₁.step_fit hFit
    obtain ⟨Inv₂, hC₂, hI₂, hS₂⟩ := h₂.step_fit hFit
    have hWk1₁ : ∀ (b : Bool),
        (R₁.init.renameM renWk1).eval (Env.cons (t := .bool) b (Env.cons (t := .unit) () .nil)) =
          R₁.init.eval (.cons () .nil) :=
      fun _ => R₁.init.renameM_eval (fun _ v => match v with | .zero => rfl)
    have hWk1₂ : ∀ (b : Bool),
        (R₂.init.renameM renWk1).eval (Env.cons (t := .bool) b (Env.cons (t := .unit) () .nil)) =
          R₂.init.eval (.cons () .nil) :=
      fun _ => R₂.init.renameM_eval (fun _ v => match v with | .zero => rfl)
    refine ⟨fun k st s => match st with
      | .inl s₁ => Inv₁ k s₁ s
      | .inr s₂ => Inv₂ k s₂ s, ?_, ?_, ?_⟩
    · intro k u st s q hst hs hq
      cases st with
      | inl s₁ => exact hC₁ k u s₁ s q hst hs hq
      | inr s₂ => exact hC₂ k u s₂ s q hst hs hq
    · intro s₀ hs₀ ⟨⟨⟨⟩, st0⟩, s0⟩ hq
      have hInitEq : (coinBranchRed cCoin R₁ R₂).init.eval (.cons () .nil) =
          (I.liftP pCoin >>= fun b =>
            if b = true then
              (R₁.init.renameM renWk1).eval (Env.cons (t := .bool) true (Env.cons (t := .unit) () .nil)) >>=
                fun p => pure (p.1, (Sum.inl p.2 : (coinBranchRed cCoin R₁ R₂).σ.denote))
            else
              (R₂.init.renameM renWk1).eval (Env.cons (t := .bool) false (Env.cons (t := .unit) () .nil)) >>=
                fun p => pure (p.1, (Sum.inr p.2 : (coinBranchRed cCoin R₁ R₂).σ.denote))) := by
        dsimp only [coinBranchRed, Comp.eval, Expr.eval, Env.get]
        rw [hpCoin]
        exact bind_congr fun b => by cases b <;> rfl
      erw [hInitEq, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq
      obtain ⟨⟨b, s₁⟩, hb, hq⟩ := hq
      have hs₁ := (support_simulateQ_liftP_inv hFit I.fwdU hIU pCoin s₀ hs₀ (b, s₁) hb).2
      cases b with
      | false =>
        have hbr : (if false = true then
            (R₁.init.renameM renWk1).eval (Env.cons (t := .bool) true (Env.cons (t := .unit) () .nil)) >>=
              fun p => pure (p.1, (Sum.inl p.2 : (coinBranchRed cCoin R₁ R₂).σ.denote))
          else
            (R₂.init.renameM renWk1).eval (Env.cons (t := .bool) false (Env.cons (t := .unit) () .nil)) >>=
              fun p => pure (p.1, (Sum.inr p.2 : (coinBranchRed cCoin R₁ R₂).σ.denote))) =
          (R₂.init.eval (.cons () .nil) >>=
            fun p => pure (p.1, (Sum.inr p.2 : (coinBranchRed cCoin R₁ R₂).σ.denote))) := by
          rw [hWk1₂ false]; rfl
        erw [hbr, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq
        obtain ⟨⟨⟨⟨⟩, st₂⟩, s'⟩, hinit₂, hqEq⟩ := hq
        erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hqEq
        cases hqEq
        exact hI₂ s₁ hs₁ (((), st₂), s') hinit₂
      | true =>
        have hbr : (if true = true then
            (R₁.init.renameM renWk1).eval (Env.cons (t := .bool) true (Env.cons (t := .unit) () .nil)) >>=
              fun p => pure (p.1, (Sum.inl p.2 : (coinBranchRed cCoin R₁ R₂).σ.denote))
          else
            (R₂.init.renameM renWk1).eval (Env.cons (t := .bool) false (Env.cons (t := .unit) () .nil)) >>=
              fun p => pure (p.1, (Sum.inr p.2 : (coinBranchRed cCoin R₁ R₂).σ.denote))) =
          (R₁.init.eval (.cons () .nil) >>=
            fun p => pure (p.1, (Sum.inl p.2 : (coinBranchRed cCoin R₁ R₂).σ.denote))) := by
          rw [hWk1₁ true]; rfl
        erw [hbr, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq
        obtain ⟨⟨⟨⟨⟩, st₁⟩, s'⟩, hinit₁, hqEq⟩ := hq
        erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hqEq
        cases hqEq
        exact hI₁ s₁ hs₁ (((), st₁), s') hinit₁
    · intro k hk t ht st s hst hs ⟨⟨ans0, st0⟩, s0⟩ hq
      cases st with
      | inl s₁ =>
        erw [coinBranchRed_impl_inr_inl, simulateQ_map, StateT.run_map, support_map] at hq
        obtain ⟨⟨⟨ans, s₁'⟩, s'⟩, hh, hqEq⟩ := hq
        cases hqEq
        exact hS₁ k hk t ht s₁ s hst hs ((ans, s₁'), s') hh
      | inr s₂ =>
        erw [coinBranchRed_impl_inr_inr, simulateQ_map, StateT.run_map, support_map] at hq
        obtain ⟨⟨⟨ans, s₂'⟩, s'⟩, hh, hqEq⟩ := hq
        cases hqEq
        exact hS₂ k hk t ht s₂ s hst hs ((ans, s₂'), s') hh

/-- `ckaCoinBranchDFRed` preserves `DslRedWFit` on shallow multi-session FS-AEAD `SM.specDF`
reductions. -/
theorem dslRedWFit_ckaCoinBranchDFRed {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    {WF_W : ∀ t : (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Domain,
      (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Range t → Prop}
    {WF_G : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop}
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} {qF : ℕ}
    (Rtrue Rfalse : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (htrue : DslRedWFit WF_W WF_G Q_in qF Rtrue) (hfalse : DslRedWFit WF_W WF_G Q_in qF Rfalse) :
    DslRedWFit WF_W WF_G Q_in qF (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse) :=
  dslRedWFit_coinBranchRed _ ⟨$ᵗ Bool, rfl⟩ (fun _ => rfl) Rtrue Rfalse htrue hfalse

/-- `dummyFsStage2AtomicProg` satisfies `DslRedWFit` unconditionally. -/
theorem dslRedWFit_dummyFsStage2AtomicProg {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) Q_in q
      (dummyFsStage2AtomicProg Dh encPt C ℓ encT idOf lam) := by
  dsimp only [dummyFsStage2AtomicProg]
  refine dslRedWFit_compileFsDFAtomic C Dh encPt encT idOf lam 0 (sharedWF_df_default ℓ w n q) _ fun _ => ?_
  refine dslRedWFit_const_default Q_in q _ (sharedWF_df_default ℓ w n q) ⟨(), rfl⟩ fun t sR => ?_
  rcases sR with ⟨⟩
  rcases t with (((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩) <;> rfl

/-! ## 2. `fsMultiPureAuxBundle` Lifting & `compileFsMultiDFAtomic` Decomposition -/

private theorem fsMultiPureAuxBundle_samp_eval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qep qR B0 : ℕ) (s : CKASamp)
    (z : ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
      ($ᵗ (BitVec 256))).smp.sDom s).denote) :
    (((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil))) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$>
        ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
          ($ᵗ (BitVec 256))).liftP
          ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
            (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
            ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
            ($ᵗ (BitVec 256))).smp.samp s z)) := by
  cases s <;> cases z <;> symm <;> exact id_map _

private theorem comp_query_var_zero_eval_local {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {Γ : List (Ty S)} (g : I.Tag) (x : (I.dom g).denote) (ρ : Env Γ) :
    (Comp.query (O := O) (I := I) g (.var .zero)).eval (.cons x ρ) =
      I.dec g x <$> liftM (OracleSpec.query (I.enc g x)) := rfl

private theorem fsMultiPureAuxBundle_query_eval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qep qR B0 : ℕ)
    (g : (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
      ($ᵗ (BitVec 256))).Tag)
    (z : ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
      ($ᵗ (BitVec 256))).dom g).denote) :
    (((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil))) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$>
        ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
          ($ᵗ (BitVec 256))).dec g z <$>
          (liftM ((unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).query
            ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
              (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
              (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
              (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
              ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
              ($ᵗ (BitVec 256))).enc g z)))) := by
  cases g with
  | tr =>
    rcases z with ⟨sIdx, ⟨ep, _ | T⟩, pub, m⟩ <;>
      (dsimp only [fsMultiPureAuxBundle]; erw [comp_query_var_zero_eval_local]
       dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface,
         fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
       rw [lpubOfV_lpubV]
       erw [Functor.map_map])
  | ch =>
    rcases z with ⟨sIdx, ⟨ep, _ | T⟩, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩ <;>
      (dsimp only [fsMultiPureAuxBundle]; erw [comp_query_var_zero_eval_local]
       dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface,
         fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
       rw [lpubOfV_lpubV pub0, lpubOfV_lpubV pub1]
       erw [Functor.map_map])
  | cs | cr =>
    rcases z with ⟨sIdx, ⟨⟩⟩
    dsimp only [fsMultiPureAuxBundle]
    erw [comp_query_var_zero_eval_local]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, fsaeadMultiHeaderAdIface,
      fsaeadHeaderAdIface, toVal, toDenCKA]
    erw [Functor.map_map]
  | dl | ij =>
    rcases z with ⟨sIdx, ⟨ep, _ | T⟩, c⟩ <;>
      (dsimp only [fsMultiPureAuxBundle]; erw [comp_query_var_zero_eval_local]
       dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface,
         fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
       rw [lctOfV_lctV, Functor.map_map]
       congr 1; funext r; rcases r with _ | (_ | ⟨idx, _ | ⟨pub, m⟩⟩) <;> rfl)

/-- `compilePureAuxRed (fsMultiPureAuxBundle ...) (ckaDFToFig8Adapters ...) R` preserves
`DslRedWFit` unconditionally (no `Function.Injective encT` needed!). -/
theorem dslRedWFit_compilePureAuxRed_fsMulti {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qep qR B0 : ℕ)
    {WF_W : ∀ t : (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Domain,
      (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Range t → Prop}
    {WF_G : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop}
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} {qF : ℕ}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hR : DslRedWFit WF_W WF_G Q_in qF R) : DslRedWFit WF_W WF_G Q_in qF (compilePureAuxRed
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R) :=
  dslRedWFit_compilePureAuxRed
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
    (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam) (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (fsMultiPureAuxBundle_samp_eval C Dh encPt encT idOf lam qep qR B0)
    (fsMultiPureAuxBundle_query_eval C Dh encPt encT idOf lam qep qR B0)
    (fig8AdaptQDF_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptRDF_eval_cka ℓ Pt C Dh encPt encT lam) hR

/-- Reduces `DslRedWFit` on `compileFsMultiDFAtomic stage la j qep qR B0 R` across the guard and
`fsMultiPureAuxBundle` adapter layers to `substQueryRed ... R_mid` on the `ℓ < 10 ^ 6` branch. -/
theorem dslRedWFit_compileFsMultiDFAtomic_of_subst {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (stage la : Bool) (j qep qR B0 : ℕ)
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hSubst : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0 →
      DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) Q_in q
        (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
          (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
            (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R))) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) Q_in q
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) := by
  dsimp only [compileFsMultiDFAtomic]
  split_ifs with hGuard
  · exact hSubst hGuard
  · refine dslRedWFit_const_default Q_in q _ (sharedWF_df_default ℓ w n q) ⟨(), rfl⟩ fun t sR => ?_
    rcases sR with ⟨⟩
    rcases t with (((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩) <;> rfl

end Stage2Combinators

/-! ## 3. Stage-2 Multi-Session FS-AEAD Core Obligation & Clamped `OuterDFDslFitHoles` Assembly -/

section ClampedOuterDFAssembly

/-- Core semantic `DslRedWFit` obligation for the Stage-2 multi-session FS-AEAD router + shallow
programs (`redFSAuthDFShiftedDir2PaperMultiProg`, `redFSAuthDFShiftedPaperMultiProg`,
`redFSAuthDFPaperMultiProg`, and `redFSAuthDFPaperMultiBucketModeProg`) on the active
`ℓ < 10 ^ 6` branch of `compileFsMultiDFAtomic`. -/
structure OuterDFMultiFsCoreFit (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n q : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) : Prop where
  b1_fit : ∀ (stage la : Bool) (j qR qep0 t : ℕ),
    t ≤ qep0 + 3 → qR ≤ 2 * q + 2 →
      DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
        (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep0 qR ((q + 1) * (maxForwardJumps + 1))
          (redFSAuthDFShiftedDir2PaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1))
            qep0 maxForwardJumps (t - 1) t la))
  b2_fit : ∀ (stage la : Bool) (j qR qep0 t : ℕ),
    t ≤ qep0 + 3 → qR ≤ 2 * q + 2 →
      DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
        (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep0 qR ((q + 1) * (maxForwardJumps + 1))
          (redFSAuthDFShiftedPaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1))
            1 qep0 maxForwardJumps (t - 2) t la))
  unshifted_fit : ∀ (stage la : Bool) (j qR qep0 : ℕ) (tL : Option ℕ) (t : ℕ),
    t ≤ qep0 + 3 → (∀ x, tL = some x → x ≤ qep0 + 3) → qR ≤ 2 * q + 2 →
      DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
        (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep0 qR ((q + 1) * (maxForwardJumps + 1))
          (redFSAuthDFPaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep0 maxForwardJumps la tL t))
  bucket_fit : ∀ (stage la : Bool) (j qR qep0 : ℕ) (tL : Option ℕ) (par : Bool),
    (∀ x, tL = some x → x ≤ qep0 + 3) → qR ≤ 2 * q + 2 →
      DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
        (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep0 qR ((q + 1) * (maxForwardJumps + 1))
          (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1))
            (redFSAuthDFPaperMultiBucketModeProg (q + 1) ((q + 1) * (maxForwardJumps + 1))
              1 4 qep0 maxForwardJumps true la tL par)
            (redFSAuthDFPaperMultiBucketModeProg (q + 1) ((q + 1) * (maxForwardJumps + 1))
              1 4 qep0 maxForwardJumps false la tL par)))

/-- **`DslRedWFit` for `R.B_fs` on `v1SessionRedsHaltedClamped`** (all `stage, la, j, tL, t`,
covering both `B_fs2` and `B_fs3`) from `OuterDFMultiFsCoreFit`. -/
theorem v1SessionRedsHaltedClamped_B_fs_dslRedWFit_of_core {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (hCore : OuterDFMultiFsCoreFit Pt ℓ w n q C Dh encPt encT (idsOf idA idB) lam)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j tL t) := by
  have hDummy := dslRedWFit_dummyFsStage2AtomicProg (w := w) (n := n) (q := q)
    C Dh encPt encT (idsOf idA idB) lam (dfQueryFit Pt ℓ n)
  have hRaw : ∀ qep0, DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).B_fs stage la j tL t) := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [v1SessionRedsPaper, redFSAuthDFCasePaperMultiAtomicProg]
    split_ifs
    · dsimp only [redFSAuthDFShiftedDir2PaperMultiAtomicProg]
      split_ifs with hg
      · exact hCore.b1_fit stage la j _ _ t hg.1 hg.2
      · exact hDummy
    · dsimp only [redFSAuthDFShiftedPaperMultiAtomicProg]
      split_ifs with hg
      · exact hCore.b2_fit stage la j _ _ t hg.1 hg.2
      · exact hDummy
    · dsimp only [redFSAuthDFPaperMultiAtomicProg]
      split_ifs with hg
      · exact hCore.unshifted_fit stage la j _ _ tL t hg.1 hg.2.1 hg.2.2
      · exact hDummy
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle]
    exact hRaw qep
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hle)]
    exact dslRedWFit_clampDFFsRed _ _ _ stage la j tL t (fun _ => hRaw (q + 4))
      (dslRedWFit_dummyFig8SmDFRed C Dh encPt encT lam _ (sharedWF_df_default ℓ w n q) _ q)

/-- **`DslRedWFit` for `R.B_fs_u` on `v1SessionRedsHaltedClamped`** (all `stage, la, j, tL, par, t`)
from `OuterDFMultiFsCoreFit`. -/
theorem v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit_of_core {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (hCore : OuterDFMultiFsCoreFit Pt ℓ w n q C Dh encPt encT (idsOf idA idB) lam)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_fs_u stage la j tL par t) := by
  have hDummy := dslRedWFit_dummyFsStage2AtomicProg (w := w) (n := n) (q := q)
    C Dh encPt encT (idsOf idA idB) lam (dfQueryFit Pt ℓ n)
  have hRaw : ∀ qep0, DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).B_fs_u stage la j tL par t) := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [v1SessionRedsPaper]
    split_ifs
    · dsimp only [redFSAuthDFPaperMultiBucketAtomicProg]
      split_ifs with hg
      · exact hCore.bucket_fit stage la _ _ _ tL par hg.1 hg.2
      · exact hDummy
    · exact hDummy
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle]
    exact hRaw qep
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hle)]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact hRaw (q + 4)
    · exact dslRedWFit_dummyFig8SmDFRed C Dh encPt encT lam _ (sharedWF_df_default ℓ w n q) _ q

/-- **Full 10-field `OuterDFDslFitHoles` bundle on `v1SessionRedsHaltedClamped`** for any `WF`
with `WF.df = sharedWF_df Pt ℓ w n q` and `WF.fs = sharedWF_fs Pt ℓ w n q`. -/
theorem v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (WF : WFits Pt ℓ)
    (hWFdf : WF.df = sharedWF_df Pt ℓ w n q) (hWFfs : WF.fs = sharedWF_fs Pt ℓ w n q)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (hCore : OuterDFMultiFsCoreFit Pt ℓ w n q C Dh encPt encT (idsOf idA idB) lam) :
    OuterDFDslFitHoles WF qep q ((sessionClassesAbs Pt ℓ w n q).df)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) := by
  refine OuterDFDslFitHoles.of_q0 (dfQueryFit Pt ℓ n)
    (fun _ hZ => allGameQueries_dfQueryFit_of_sessionClassesAbs hZ)
    (hWFdf ▸ v1SessionRedsHaltedClamped_challSimDF_dslRedWFit
      C K idA idB Dh encPt encT decT lam (dfQueryFit Pt ℓ n))
    (fun t _ => hWFdf ▸ v1SessionRedsHaltedClamped_B_cka_dslRedWFit hWin hq32 hW hPt
      C K idA idB Dh encPt encT decT lam (some (t - 2)) t)
    (fun t _ => hWFdf ▸ v1SessionRedsHaltedClamped_B_prng_dslRedWFit hWin hq32 hW hPt
      C K idA idB Dh encPt encT decT lam (some (t - 2)) t)
    (fun t _ j _ stage la => hWFfs ▸ hWFdf ▸ v1SessionRedsHaltedClamped_B_fs_dslRedWFit_of_core
        C K idA idB Dh encPt encT decT lam hCore stage la j (some (t - 2)) t)
    (fun t _ => hWFdf ▸ v1SessionRedsHaltedClamped_B_cka_dslRedWFit hWin hq32 hW hPt
      C K idA idB Dh encPt encT decT lam (some (t - 3)) t)
    (fun t _ => hWFdf ▸ v1SessionRedsHaltedClamped_B_prng_dslRedWFit hWin hq32 hW hPt
      C K idA idB Dh encPt encT decT lam (some (t - 3)) t)
    (fun t _ j _ stage la => hWFfs ▸ hWFdf ▸ v1SessionRedsHaltedClamped_B_fs_dslRedWFit_of_core
        C K idA idB Dh encPt encT decT lam hCore stage la j (some (t - 3)) t)
    (fun tL _ par => hWFdf ▸ v1SessionRedsHaltedClamped_B_cka_u_dslRedWFit hWin hq32 hW hPt
      C K idA idB Dh encPt encT decT lam tL par)
    (fun tL _ par t _ => hWFdf ▸ v1SessionRedsHaltedClamped_B_prng_u_dslRedWFit hWin hq32 hW hPt
      C K idA idB Dh encPt encT decT lam tL par t)
    (fun tL _ par t _ j _ stage la => hWFfs ▸ hWFdf ▸ v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit_of_core
        C K idA idB Dh encPt encT decT lam hCore stage la j tL par t)

end ClampedOuterDFAssembly

end Computational.Proofs.WordRAM.Session.OuterDFReachWFFs
