/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import fsCostedRedsInst appears in public theorem signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import AllGameQueries appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import natFieldsFit/dslMaps/v1SessionRedsHaltedClamped appear in public theorem signatures
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs

/-!
# `.nat`-leaf width preservation (`natFieldsFit`) for FS `multiRed` and `multiRedAuth`

**Not trusted.** Discharges the `multiRed` and `multiRedAuth` obligations of
`LinkInst.SessPresNatFitRest` under `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`:

* Every target query emitted by `multiRedProg` or `multiRedAuthProg` goes through `otSpecialEncC`
  or `otSpecialDecC` inside an explicit `i < mSlot + 1` branch of `encIdxBody` / `decIdxBody`, where
  `mSlot = if la then fsQ q + (maxForwardJumps + 1) else fsQ q`, so
  `i < mSlot + 1 ≤ fsQ q + maxForwardJumps + 2 < 2 ^ w` by
  `SessPresNatFitProofs.fsSlotBound_lt_two_pow_of_ramWidthOK`, while the associated-data header
  epoch `a.1.1 < 2 ^ w` is forwarded verbatim from incoming `FsPubG` queries.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5.Costed (challengeBody corruptReceiverDBody corruptReceiverResumeBody
  corruptSenderBody decIdxBody deliverBody encIdxBody genStepKcBody genUpToBody genUpToC
  hybChDoneC hybFinishAuthC hybFinishC hybHandlePostC hybHandlePreC hybResumeC injectBody
  multiRedAuthProg multiRedProg otSpecialDecC otSpecialEncC prependNewSkippedBody receiveBody
  revealBody senderKeyBody stTy transmitBody chainFromBody chainFromC callC)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (FsPubAdv SlotAdv idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_fs)
open CryptoVerification.E2E.RAM (FsPubG SlotG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt evalTwoStage1)
open CryptoVerification.LibsignalSpqrV1 (Bytes MlKem)
open MainSecurity (RAMWidthOK)
open ReductionDsl (Comp Env Expr Iface OTCCATag Ops Sig Ty UniformSamplerTag Var
  fig8PubAdOfV fig8PubAdT fig8PubAdV fsaeadRatchetCodec lctV slotAdOfV slotOtccaCodec
  slotOtccaTargetIface wireSaltCtOfV wireSaltCtV)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsCostedRedsInst
  fsMultiRedAtomic fsMultiRedAuthAtomic hybBaseTy multiMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compWkTop1_eval
  compilePureComp compilePureExpr fig8PubAdOfV_fig8PubAdV mapPureCtx mapPureVar
  wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec sampleIdealComp
  sampleU64Comp)
open Computational.Proofs.ReductionDsl.MacroLift (guardTwoStageRed mapTy)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (allGameQueries_bind
  allGameQueries_comp_of_queries_zero allGameQueries_evalTwoStage1_of_handlePre
  allGameQueries_map_query_inr allGameQueries_mono fsSlotBound_lt_two_pow_of_ramWidthOK
  natFieldsFit_fsaeadRatchet_ch natFieldsFit_fsaeadRatchet_dl natFieldsFit_fsaeadRatchet_ij
  natFieldsFit_fsaeadRatchet_tr natFieldsFit_slotOtcca_dec natFieldsFit_slotOtcca_enc
  queries_compilePureComp_eq_zero sampleIdealComp_queries_zero)

namespace Computational.Proofs.WordRAM.Session.SessPresNatFitRestFs

section Helpers

private def noQueryB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noQueryB c && noQueryB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noQueryB b

private theorem queries_zero_of_noQueryB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hc : noQueryB c = true) :
    c.queries (fun _ => 1) (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => cases hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc; simp [Comp.queries, ih1 h1, ih2 h2]
  | iter m _ _ ih | findM m _ _ ih | anyM m _ _ ih | mapM m _ _ ih
  | consumeFirstM m _ _ _ ih | foldM m _ _ _ ih => cases m <;> simp [Comp.queries, ih hc]

private theorem allGameQueries_of_noQueryB {S : Sig} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I : Iface S (unifSpec + G)}
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G) (.inl n))
    {P : G.Domain → Prop} {Γ : List (Ty S)} {t : Ty S}
    {c : Comp O I Γ t} (ρ : Env Γ) (hq : noQueryB c = true := by rfl) :
    AllGameQueries P (c.eval ρ) :=
  allGameQueries_comp_of_queries_zero hfwd P c (queries_zero_of_noQueryB c hq) ρ

private def cpcEnv {S₀ S : Sig} (baseTy : S₀.Base → Ty S) (Γ : List (Ty S₀)) : Type :=
  Env (mapPureCtx baseTy Γ)

private def envNil {S₀ S : Sig} (baseTy : S₀.Base → Ty S) : cpcEnv baseTy [] := .nil

private def envCons {S₀ S : Sig} (baseTy : S₀.Base → Ty S) {u : Ty S₀} {Γ : List (Ty S₀)}
    (x : (mapTy baseTy u).denote) (ρ : cpcEnv baseTy Γ) : cpcEnv baseTy (u :: Γ) := .cons x ρ

private def cpcEval {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O₀ I₀ Γ t) (ρ : cpcEnv M.baseTy Γ) :
    OracleComp (unifSpec + G) (mapTy M.baseTy t).denote :=
  (compilePureComp M c).eval ρ

private def cpeEval {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {ι : Type}
    {T : OracleSpec.{0, 0} ι} {I₀ : Iface S₀ T} {I : Iface S T}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O₀ Γ t) (ρ : cpcEnv M.baseTy Γ) : (mapTy M.baseTy t).denote :=
  (compilePureExpr M e).eval ρ

private theorem allGameQueries_cpcEval_env2 {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {u v t : Ty S₀} {P : G.Domain → Prop}
    {c : Comp O₀ I₀ [u, v] t} {x : (mapTy M.baseTy u).denote} {y : (mapTy M.baseTy v).denote}
    (h : AllGameQueries P (cpcEval M c (envCons M.baseTy x (envCons M.baseTy y (envNil M.baseTy))))) :
    AllGameQueries P ((compilePureComp M c).eval (.cons x (.cons y .nil))) := h

attribute [local irreducible] cpcEnv envNil envCons cpcEval cpeEval

private theorem allGameQueries_cpc_ret {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : G.Domain → Prop} {e : Expr O₀ Γ t} {ρ : cpcEnv M.baseTy Γ} :
    AllGameQueries P (cpcEval M (.ret e) ρ) := by unfold cpcEval cpcEnv at *; trivial

private theorem allGameQueries_cpc_bind {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u t : Ty S₀}
    {P : G.Domain → Prop} {c : Comp O₀ I₀ Γ u} {k : Comp O₀ I₀ (u :: Γ) t}
    {ρ : cpcEnv M.baseTy Γ}
    (hc : AllGameQueries P (cpcEval M c ρ))
    (hk : ∀ x, AllGameQueries P (cpcEval M k (envCons M.baseTy x ρ))) :
    AllGameQueries P (cpcEval M (.bind c k) ρ) := by
  unfold cpcEval envCons cpcEnv at *; exact allGameQueries_bind hc hk

private theorem allGameQueries_cpc_callC {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u t : Ty S₀}
    {P : G.Domain → Prop} {e : Expr O₀ Γ u} {k : Comp O₀ I₀ (u :: Γ) t}
    {ρ : cpcEnv M.baseTy Γ}
    (hk : ∀ x, x = cpeEval M e ρ → AllGameQueries P (cpcEval M k (envCons M.baseTy x ρ))) :
    AllGameQueries P (cpcEval M (.bind (.ret e) k) ρ) := by
  have hk' := hk (cpeEval M e ρ) rfl
  unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [pure_bind]; exact hk'

private theorem allGameQueries_cpc_ite {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : G.Domain → Prop} {b : Expr O₀ Γ .bool} {c d : Comp O₀ I₀ Γ t}
    {ρ : cpcEnv M.baseTy Γ}
    (hc : cpeEval M b ρ = true → AllGameQueries P (cpcEval M c ρ))
    (hd : cpeEval M b ρ = false → AllGameQueries P (cpcEval M d ρ)) :
    AllGameQueries P (cpcEval M (.ite b c d) ρ) := by
  cases h : cpeEval M b ρ
  · have h' := hd h; unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'
  · have h' := hc h; unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'

private theorem allGameQueries_cpc_caseOpt {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u t : Ty S₀}
    {P : G.Domain → Prop} {e : Expr O₀ Γ (.opt u)}
    {n : Comp O₀ I₀ Γ t} {s : Comp O₀ I₀ (u :: Γ) t} {ρ : cpcEnv M.baseTy Γ}
    (hn : cpeEval M e ρ = none → AllGameQueries P (cpcEval M n ρ))
    (hs : ∀ x, cpeEval M e ρ = some x → AllGameQueries P (cpcEval M s (envCons M.baseTy x ρ))) :
    AllGameQueries P (cpcEval M (.caseOpt e n s) ρ) := by
  cases h : cpeEval M e ρ with
  | none => have h' := hn h; unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'
  | some x => have h' := hs x h; unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'

private theorem allGameQueries_cpc_caseSum_inl {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u v t : Ty S₀}
    {P : G.Domain → Prop} {e : Expr O₀ Γ (.sum u v)}
    {l : Comp O₀ I₀ (u :: Γ) t} {r : Comp O₀ I₀ (v :: Γ) t} {ρ : cpcEnv M.baseTy Γ}
    {x : (mapTy M.baseTy u).denote} (he : cpeEval M e ρ = Sum.inl x)
    (hl : AllGameQueries P (cpcEval M l (envCons M.baseTy x ρ))) :
    AllGameQueries P (cpcEval M (.caseSum e l r) ρ) := by
  unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [he]; exact hl

private theorem allGameQueries_cpc_caseSum_inr {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u v t : Ty S₀}
    {P : G.Domain → Prop} {e : Expr O₀ Γ (.sum u v)}
    {l : Comp O₀ I₀ (u :: Γ) t} {r : Comp O₀ I₀ (v :: Γ) t} {ρ : cpcEnv M.baseTy Γ}
    {y : (mapTy M.baseTy v).denote} (he : cpeEval M e ρ = Sum.inr y)
    (hr : AllGameQueries P (cpcEval M r (envCons M.baseTy y ρ))) :
    AllGameQueries P (cpcEval M (.caseSum e l r) ρ) := by
  unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [he]; exact hr

private theorem allGameQueries_cpc_query {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)}
    {P : G.Domain → Prop} {g : I₀.Tag} {e : Expr O₀ Γ (I₀.dom g)} {ρ : cpcEnv M.baseTy Γ}
    (hq : ∀ qv, qv = cpeEval M e ρ → AllGameQueries P ((M.queryMacro g).eval (.cons qv .nil))) :
    AllGameQueries P (cpcEval M (.query g e) ρ) := by
  have hq' := hq (cpeEval M e ρ) rfl
  unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [pure_bind, compWkTop1_eval]; exact hq'

end Helpers

section MultiRed

attribute [local irreducible] cpcEnv envNil envCons cpcEval cpeEval

variable {Pt : Type} [DecidableEq Pt] {ℓ w : ℕ}

private theorem multiMacroBundle_samp_queries_zero (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (s) :
    (((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).queries
      (fun _ => 1) (fun _ => 0)) = 0 := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · exact sampleIdealComp_queries_zero C encT
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit) (fun _ => rfl)
  all_goals rfl

private abbrev HybSig (Pt : Type) (ℓ : ℕ) : Sig :=
  CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt

private abbrev HybOps (Pt : Type) [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) : Ops (HybSig Pt ℓ) :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps (S := HybSig Pt ℓ)
      (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
      (fun pw => (lChainPRG C.F pw.1).gen pw.2) 1)
    (CryptoGames.OTCCA.Costed.otccaOps (S := HybSig Pt ℓ)
      (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg) (.base .ct)
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) 1 .unit (fun _ => ()))

private abbrev HybMultiIface (Pt : Type) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) :=
  Iface.withSamp
    (CryptoGames.OTCCA.Costed.otccaIface (S := HybSig Pt ℓ)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))

private abbrev sampleIdealMulti (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Δ : List (Ty (HybSig Pt ℓ))}
    (ia : Expr (HybOps Pt C ℓ encT idOf) Δ (.prod .nat (.base .ad))) :=
  Comp.sample (O := HybOps Pt C ℓ encT idOf) (I := HybMultiIface Pt C ℓ encT)
    (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia

private theorem allGameQueries_cpc_qzero {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I)
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G) (.inl n))
    (hsmp : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) = 0)
    {P : G.Domain → Prop} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c : Comp O₀ I₀ Γ t} {ρ : cpcEnv M.baseTy Γ}
    (hq : noQueryB c = true := by rfl) :
    AllGameQueries P (cpcEval M c ρ) := by
  unfold cpcEval cpcEnv at *
  exact allGameQueries_comp_of_queries_zero hfwd P _ (queries_compilePureComp_eq_zero M hsmp c (queries_zero_of_noQueryB c hq)) ρ

/-- Exact structural characterization of every `SlotG Pt ℓ` query emitted by `multiRed` or
`multiRedAuth` at `(qR, la)` when all input `FsPubG Pt ℓ` queries satisfy `P_in` (shared across
`SessPresNatFitRest` and `SessPresQueryFit` so `multiRed` / `multiRedAuth` are traversed once):
* every `.enc` query `Sum.inl ((i, a), msg)` has
  `i < (if la then qR + (maxForwardJumps + 1) else qR) + 1` and `(a, msg)` forwarded from an input
  `.tr (a, msg)` or `.ch (a, m0, m1)` query (`msg = m0 ∨ msg = m1`) satisfying `P_in`;
* every `.dec` query `Sum.inr ((i, a), ct)` has
  `i < (if la then qR + (maxForwardJumps + 1) else qR) + 1` and `(a, (i, ct))` forwarded verbatim
  from an input `.dl` or `.ij` query satisfying `P_in`. -/
@[expose] def SlotFromPub {Pt : Type} {ℓ : ℕ} (P_in : (FsPubG Pt ℓ).Domain → Prop)
    (qR : ℕ) (la : Bool) : (SlotG Pt ℓ).Domain → Prop
  | .inl ((i, a), msg) =>
      i < (if la then qR + (maxForwardJumps + 1) else qR) + 1 ∧
      (P_in (.inl (.inl (.inl (.inl (.inl (a, msg)))))) ∨
       ∃ m0 m1, (msg = m0 ∨ msg = m1) ∧
         P_in (.inl (.inl (.inl (.inl (.inr (a, m0, m1)))))))
  | .inr ((i, a), ct) =>
      i < (if la then qR + (maxForwardJumps + 1) else qR) + 1 ∧
      (P_in (.inl (.inr (a, (i, ct)))) ∨ P_in (.inr (a, (i, ct))))

private theorem allGameQueries_encIdxBody (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool)
    (P_in : (FsPubG Pt ℓ).Domain → Prop)
    {Γ : List (Ty (HybSig Pt ℓ))}
    (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.prod .nat (.prod (Ty.base (S := HybSig Pt ℓ) .ad)
        (Ty.base (S := HybSig Pt ℓ) .msg)))
        (CryptoGames.FSAEAD.Thm5.Costed.hsTy (CK := BitVec 256) (MK := BitVec 256)
          (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)))).denote)
    (hsrc : P_in (.inl (.inl (.inl (.inl (.inl (fig8PubAdOfV arg.1.2.1, arg.1.2.2)))))) ∨
      ∃ m0 m1, (arg.1.2.2 = m0 ∨ arg.1.2.2 = m1) ∧
        P_in (.inl (.inl (.inl (.inl (.inr (fig8PubAdOfV arg.1.2.1, m0, m1)))))))
    (ρ : cpcEnv (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ) :
    let mSlot := if la then qR + (maxForwardJumps + 1) else qR
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      (cpcEval (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
        (encIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot
          (fun ia => sampleIdealMulti C encT idOf ia)
          (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
        (envCons (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy arg ρ)) := by
  intro mSlot
  rcases arg with ⟨⟨i, a, msg⟩, st⟩
  have hsmp := multiMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
  dsimp only [encIdxBody]
  refine allGameQueries_cpc_ite _ (fun _ => ?_) (fun _ => ?_)
  · exact allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp
  · refine allGameQueries_cpc_ite _ (fun hlt => ?_) (fun _ => ?_)
    · unfold cpeEval envCons at hlt
      dsimp only [compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get] at hlt
      have hlt1 : i < mSlot + 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hlt).1
      dsimp only [otSpecialEncC, callC]
      refine allGameQueries_cpc_callC _ (fun x hx => ?_)
      refine allGameQueries_cpc_bind _ (allGameQueries_cpc_query _ (fun qv hqv => ?_)) (fun _ => ?_)
      · unfold cpeEval envCons at hx hqv
        dsimp only [compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get] at hx hqv
        subst hx; subst hqv
        dsimp only [multiMacroBundle, Comp.eval, Env.get, slotOtccaTargetIface]
        exact allGameQueries_map_query_inr _ _ ⟨hlt1, hsrc⟩
      · exact allGameQueries_cpc_caseOpt _
          (fun _ => allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp)
          (fun _ _ => allGameQueries_cpc_ret _)
    · exact allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp

private theorem allGameQueries_decIdxBody (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool)
    (P_in : (FsPubG Pt ℓ).Domain → Prop)
    {Γ : List (Ty (HybSig Pt ℓ))}
    (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.prod (.opt (Ty.base (S := HybSig Pt ℓ) .msg))
        (.prod .nat (.prod (Ty.base (S := HybSig Pt ℓ) .ad)
          (Ty.base (S := HybSig Pt ℓ) .ct))))
        (CryptoGames.FSAEAD.Thm5.Costed.hsTy (CK := BitVec 256) (MK := BitVec 256)
          (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)))).denote)
    (hsrc : P_in (.inl (.inr (fig8PubAdOfV arg.1.2.2.1, (arg.1.2.1, wireSaltCtOfV arg.1.2.2.2)))) ∨
      P_in (.inr (fig8PubAdOfV arg.1.2.2.1, (arg.1.2.1, wireSaltCtOfV arg.1.2.2.2))))
    (ρ : cpcEnv (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ) :
    let mSlot := if la then qR + (maxForwardJumps + 1) else qR
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      (cpcEval (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
        (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot
          (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
        (envCons (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy arg ρ)) := by
  intro mSlot
  rcases arg with ⟨⟨hint, i, a, e⟩, st⟩
  dsimp only [decIdxBody]
  refine allGameQueries_cpc_caseOpt _ (fun _ => ?_) (fun _ _ => allGameQueries_cpc_ret _)
  refine allGameQueries_cpc_ite _ (fun _ => allGameQueries_cpc_ret _) (fun _ => ?_)
  refine allGameQueries_cpc_ite _ (fun hlt => ?_) (fun _ => allGameQueries_cpc_ret _)
  unfold cpeEval envCons at hlt
  dsimp only [compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get] at hlt
  have hlt1 : i < mSlot + 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hlt).1
  dsimp only [otSpecialDecC]
  refine allGameQueries_cpc_query _ (fun qv hqv => ?_)
  unfold cpeEval envCons at hqv
  dsimp only [compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get] at hqv
  subst hqv
  dsimp only [multiMacroBundle, Comp.eval, Env.get, slotOtccaTargetIface]
  exact allGameQueries_map_query_inr _ _ ⟨hlt1, hsrc⟩

private theorem allGameQueries_receiveBody (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (jPos qR : ℕ) (la : Bool)
    (P_in : (FsPubG Pt ℓ).Domain → Prop)
    {Γ : List (Ty (HybSig Pt ℓ))}
    (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.prod (.opt (Ty.base (S := HybSig Pt ℓ) .msg))
        (.prod (Ty.base (S := HybSig Pt ℓ) .ad)
          (.prod .nat (Ty.base (S := HybSig Pt ℓ) .ct))))
        (stTy (CK := BitVec 256) (MK := BitVec 256)
          (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)))).denote)
    (hsrc : P_in (.inl (.inr (fig8PubAdOfV arg.1.2.1, (arg.1.2.2.1, wireSaltCtOfV arg.1.2.2.2)))) ∨
      P_in (.inr (fig8PubAdOfV arg.1.2.1, (arg.1.2.2.1, wireSaltCtOfV arg.1.2.2.2))))
    (ρ : cpcEnv (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ) :
    let mSlot := if la then qR + (maxForwardJumps + 1) else qR
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      (cpcEval (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
        (receiveBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          maxForwardJumps jPos mSlot la
          (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
        (envCons (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy arg ρ)) := by
  intro mSlot
  rcases arg with ⟨⟨hint, a, i, e⟩, s⟩
  have hsmp := multiMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
  dsimp only [receiveBody, callC]
  refine allGameQueries_cpc_ite _ (fun _ => ?_) (fun _ => ?_)
  · refine allGameQueries_cpc_bind _ (allGameQueries_cpc_callC _ (fun dArg hdArg => ?_)) (fun _ => ?_)
    · have hsrc' :
          P_in (.inl (.inr (fig8PubAdOfV dArg.1.2.2.1, (dArg.1.2.1, wireSaltCtOfV dArg.1.2.2.2)))) ∨
            P_in (.inr (fig8PubAdOfV dArg.1.2.2.1, (dArg.1.2.1, wireSaltCtOfV dArg.1.2.2.2))) := by
        unfold cpeEval envCons at hdArg
        dsimp only [compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get] at hdArg
        subst hdArg; exact hsrc
      exact allGameQueries_decIdxBody C encT idOf qR la P_in dArg hsrc' _
    · exact allGameQueries_cpc_caseOpt _
        (fun _ => allGameQueries_cpc_ret _)
        (fun _ _ => allGameQueries_cpc_ret _)
  · refine allGameQueries_cpc_ite _ (fun _ => allGameQueries_cpc_ret _) (fun _ => ?_)
    refine allGameQueries_cpc_ite _ (fun _ => allGameQueries_cpc_ret _) (fun _ => ?_)
    refine allGameQueries_cpc_bind _ ?_ (fun s' => ?_)
    · exact allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp
    · refine allGameQueries_cpc_bind _ (allGameQueries_cpc_callC _ (fun dArg hdArg => ?_)) (fun _ => ?_)
      · have hsrc' :
            P_in (.inl (.inr (fig8PubAdOfV dArg.1.2.2.1, (dArg.1.2.1, wireSaltCtOfV dArg.1.2.2.2)))) ∨
              P_in (.inr (fig8PubAdOfV dArg.1.2.2.1, (dArg.1.2.1, wireSaltCtOfV dArg.1.2.2.2))) := by
          unfold cpeEval envCons at hdArg
          dsimp only [compilePureExpr, Expr.eval, Expr.v0, Expr.v1, mapPureVar, Env.get] at hdArg
          subst hdArg; exact hsrc
        exact allGameQueries_decIdxBody C encT idOf qR la P_in dArg hsrc' _
      · refine allGameQueries_cpc_caseOpt _ (fun _ => allGameQueries_cpc_ret _) (fun _ _ => ?_)
        refine allGameQueries_cpc_bind _ ?_ (fun _ => allGameQueries_cpc_ret _)
        refine allGameQueries_cpc_callC _ (fun _ _ => ?_)
        exact allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp

private theorem allGameQueries_hybHandlePre (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool)
    (P_in : (FsPubG Pt ℓ).Domain → Prop)
    (s : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      (stTy (CK := BitVec 256) (MK := BitVec 256)
        (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))).denote)
    (t : (FsPubG Pt ℓ).Domain) (ht : P_in t) :
    let mSlot := if la then qR + (maxForwardJumps + 1) else qR
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
        (hybHandlePreC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          maxForwardJumps qR mSlot mSlot la
          (fun ia => sampleIdealMulti C encT idOf ia)
          (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
          (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))).eval
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) := by
  intro mSlot
  have hsmp := multiMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
  rcases t with (((((⟨a, m⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩) <;>
    refine allGameQueries_cpcEval_env2 (multiMacroBundle (Pt := Pt) C ℓ encT idOf) ?_ <;>
    dsimp only [hybHandlePreC, callC]
  · refine allGameQueries_cpc_caseSum_inl _ (by unfold cpeEval envCons envNil; rfl) ?_
    refine allGameQueries_cpc_bind _ (allGameQueries_cpc_callC _ fun tArg htArg => ?_) (fun _ => allGameQueries_cpc_ret _)
    dsimp only [transmitBody, callC]
    refine allGameQueries_cpc_ite _ (fun _ => allGameQueries_cpc_ret _) (fun _ =>
      allGameQueries_cpc_bind _ (allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp) fun _ =>
        allGameQueries_cpc_bind _ (allGameQueries_cpc_callC _ fun eArg heArg => ?_) (fun _ => allGameQueries_cpc_ret _))
    have hsrc : P_in (.inl (.inl (.inl (.inl (.inl (fig8PubAdOfV eArg.1.2.1, eArg.1.2.2)))))) ∨
        ∃ m0 m1, (eArg.1.2.2 = m0 ∨ eArg.1.2.2 = m1) ∧ P_in (.inl (.inl (.inl (.inl (.inr (fig8PubAdOfV eArg.1.2.1, m0, m1)))))) := by
      have he1 : eArg.1.2.1 = fig8PubAdV a := by subst htArg; subst heArg; unfold cpeEval envCons envNil; rfl
      have he2 : eArg.1.2.2 = m := by subst htArg; subst heArg; unfold cpeEval envCons envNil; rfl
      rw [he1, he2, fig8PubAdOfV_fig8PubAdV]; exact Or.inl ht
    exact allGameQueries_encIdxBody C encT idOf qR la P_in eArg hsrc _
  · refine allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
      (allGameQueries_cpc_caseSum_inl _ (by unfold cpeEval envCons envNil; rfl) ?_)
    refine allGameQueries_cpc_bind _ (allGameQueries_cpc_callC _ fun cArg hcArg => ?_) (fun _ => allGameQueries_cpc_ret _)
    dsimp only [challengeBody, callC]
    refine allGameQueries_cpc_ite _ (fun _ => allGameQueries_cpc_ret _) (fun _ =>
      allGameQueries_cpc_bind _ (allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp) fun _ =>
        allGameQueries_cpc_bind _ (allGameQueries_cpc_callC _ fun eArg heArg => ?_) (fun _ => allGameQueries_cpc_ret _))
    have hsrc : P_in (.inl (.inl (.inl (.inl (.inl (fig8PubAdOfV eArg.1.2.1, eArg.1.2.2)))))) ∨
        ∃ m0' m1', (eArg.1.2.2 = m0' ∨ eArg.1.2.2 = m1') ∧ P_in (.inl (.inl (.inl (.inl (.inr (fig8PubAdOfV eArg.1.2.1, m0', m1')))))) := by
      have he1 : eArg.1.2.1 = fig8PubAdV a := by subst hcArg; subst heArg; unfold cpeEval envCons envNil; rfl
      obtain ⟨b, he2⟩ : ∃ b : Bool, eArg.1.2.2 = if b then m1 else m0 := ⟨_, by subst hcArg; subst heArg; unfold cpeEval envCons envNil; rfl⟩
      rw [he1, he2, fig8PubAdOfV_fig8PubAdV]; exact Or.inr ⟨m0, m1, by cases b <;> [exact Or.inl rfl; exact Or.inr rfl], ht⟩
    exact allGameQueries_encIdxBody C encT idOf qR la P_in eArg hsrc _
  · exact allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
      (allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
        (allGameQueries_cpc_caseSum_inl _ (by unfold cpeEval envCons envNil; rfl) (allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp)))
  · exact allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
      (allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
        (allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
          (allGameQueries_cpc_caseSum_inl _ (by unfold cpeEval envCons envNil; rfl) (allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp))))
  · refine allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
      (allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
        (allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
          (allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
            (allGameQueries_cpc_caseSum_inl _ (by unfold cpeEval envCons envNil; rfl) ?_))))
    refine allGameQueries_cpc_bind _ (allGameQueries_cpc_callC _ fun dArg hdArg => ?_) (fun _ => allGameQueries_cpc_ret _)
    dsimp only [deliverBody, callC]
    refine allGameQueries_cpc_ite _ (fun _ => allGameQueries_cpc_ret _) (fun _ =>
      allGameQueries_cpc_caseOpt _ (fun _ => allGameQueries_cpc_ret _) fun _ _ =>
        allGameQueries_cpc_bind _ (allGameQueries_cpc_callC _ fun rArg hrArg => ?_)
          (fun _ => allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp))
    have hsrc : P_in (.inl (.inr (fig8PubAdOfV rArg.1.2.1, (rArg.1.2.2.1, wireSaltCtOfV rArg.1.2.2.2)))) ∨
        P_in (.inr (fig8PubAdOfV rArg.1.2.1, (rArg.1.2.2.1, wireSaltCtOfV rArg.1.2.2.2))) := by
      have hr1 : rArg.1.2.1 = fig8PubAdV a := by subst hdArg; subst hrArg; unfold cpeEval envCons envNil; rfl
      have hr2 : rArg.1.2.2.1 = c.1 := by subst hdArg; subst hrArg; unfold cpeEval envCons envNil; rfl
      have hr3 : rArg.1.2.2.2 = wireSaltCtV c.2 := by subst hdArg; subst hrArg; unfold cpeEval envCons envNil; rfl
      rw [hr1, hr2, hr3, fig8PubAdOfV_fig8PubAdV, wireSaltCtOfV_wireSaltCtV]; exact Or.inl ht
    exact allGameQueries_receiveBody C encT idOf mSlot qR la P_in rArg hsrc _
  · refine allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
      (allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
        (allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
          (allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl)
            (allGameQueries_cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl) ?_))))
    refine allGameQueries_cpc_bind _ (allGameQueries_cpc_callC _ fun jArg hjArg => ?_) (fun _ => allGameQueries_cpc_ret _)
    dsimp only [injectBody, callC]
    refine allGameQueries_cpc_ite _ (fun _ => allGameQueries_cpc_ret _) (fun _ =>
      allGameQueries_cpc_bind _ (allGameQueries_cpc_callC _ fun rArg hrArg => ?_)
        (fun _ => allGameQueries_cpc_qzero _ (fun _ => rfl) hsmp))
    have hsrc : P_in (.inl (.inr (fig8PubAdOfV rArg.1.2.1, (rArg.1.2.2.1, wireSaltCtOfV rArg.1.2.2.2)))) ∨
        P_in (.inr (fig8PubAdOfV rArg.1.2.1, (rArg.1.2.2.1, wireSaltCtOfV rArg.1.2.2.2))) := by
      have hr1 : rArg.1.2.1 = fig8PubAdV a := by subst hjArg; subst hrArg; unfold cpeEval envCons envNil; rfl
      have hr2 : rArg.1.2.2.1 = c.1 := by subst hjArg; subst hrArg; unfold cpeEval envCons envNil; rfl
      have hr3 : rArg.1.2.2.2 = wireSaltCtV c.2 := by subst hjArg; subst hrArg; unfold cpeEval envCons envNil; rfl
      rw [hr1, hr2, hr3, fig8PubAdOfV_fig8PubAdV, wireSaltCtOfV_wireSaltCtV]; exact Or.inr ht
    exact allGameQueries_receiveBody C encT idOf mSlot qR la P_in rArg hsrc _

private theorem allGameQueries_evalTwoStage1_zero {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂} {I : Iface S (unifSpec + G₂)}
    {Cd : ReductionDsl.GameCodec S G₁} {rIn aOut out : Ty S}
    {R : ReductionDsl.TwoStageCostedReduction O I G₁ Cd rIn .unit aOut .unit .unit out}
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop} {fuel : ℕ} {dflt : aOut.denote}
    {A : Unit → OracleComp (unifSpec + G₁) aOut.denote} {x : rIn.denote}
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    (h1 : R.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (h2 : R.handlePre.queries (fun _ => 1) (fun _ => 0) = 0)
    (h3 : R.chDone.queries (fun _ => 1) (fun _ => 0) = 0)
    (h4 : R.resume.queries (fun _ => 1) (fun _ => 0) = 0)
    (h5 : R.handlePost.queries (fun _ => 1) (fun _ => 0) = 0)
    (h6 : R.finish.queries (fun _ => 1) (fun _ => 0) = 0)
    (hA : ∀ a, AllGameQueries P₁ (A a)) :
    AllGameQueries P₂ (evalTwoStage1 R fuel dflt A x) :=
  allGameQueries_evalTwoStage1_of_handlePre R hfwd
    (allGameQueries_comp_of_queries_zero hfwd _ _ h1)
    (fun _ _ _ => allGameQueries_comp_of_queries_zero hfwd _ _ h2 _)
    (allGameQueries_comp_of_queries_zero hfwd _ _ h3)
    (allGameQueries_comp_of_queries_zero hfwd _ _ h4)
    (fun _ _ _ => allGameQueries_comp_of_queries_zero hfwd _ _ h5 _)
    (allGameQueries_comp_of_queries_zero hfwd _ _ h6) fuel dflt A x hA

/-- **Shared query characterization for `fsCostedRedsInst.multiRed`**: every `SlotG` query emitted
by `multiRed` satisfies `SlotFromPub P_in qR la` whenever all input `FsPubG` queries satisfy `P_in`.
Simultaneously discharges `.nat`-leaf width preservation (`SessPresNatFitRest.multiRed`) and
serialized query-length preservation (`SessPresQueryFit.multiRed`). -/
theorem fsMultiRed_slotFromPub (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR : ℕ) (la : Bool) (P_in : (FsPubG Pt ℓ).Domain → Prop) (X : FsPubAdv Pt ℓ)
    (hX : AllGameQueries (G := FsPubG Pt ℓ) P_in X) :
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      (evalTwoStage1 ((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).multiRed la)
        qR false (fun _ => X) ()) := by
  dsimp only [fsCostedRedsInst, guardTwoStageRed]; split_ifs
  · exact allGameQueries_evalTwoStage1_of_handlePre (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf qR la) (fun _ => rfl)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (fun s t ht => allGameQueries_hybHandlePre C encT idOf qR la P_in s t ht)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (fun s qA _ => allGameQueries_of_noQueryB (fun _ => rfl) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc qA) .nil)))
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ) qR false (fun _ => X) () (fun _ => hX)
  · exact allGameQueries_evalTwoStage1_zero (fun _ => rfl) rfl rfl rfl rfl rfl rfl (fun _ => hX)

/-- **Shared query characterization for `fsCostedRedsInst.multiRedAuth`**: every `SlotG` query
emitted by `multiRedAuth` satisfies `SlotFromPub P_in qR la` whenever all input `FsPubG` queries
satisfy `P_in`. Simultaneously discharges `.nat`-leaf width preservation
(`SessPresNatFitRest.multiRedAuth`) and serialized query-length preservation
(`SessPresQueryFit.multiRedAuth`). -/
theorem fsMultiRedAuth_slotFromPub (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool)
    (P_in : (FsPubG Pt ℓ).Domain → Prop) (X : FsPubAdv Pt ℓ)
    (hX : AllGameQueries (G := FsPubG Pt ℓ) P_in X) :
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      (evalTwoStage1 ((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).multiRedAuth la)
        qR false (fun _ => X) ()) := by
  dsimp only [fsCostedRedsInst, guardTwoStageRed]; split_ifs
  · exact allGameQueries_evalTwoStage1_of_handlePre (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la) (fun _ => rfl)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (fun s t ht => allGameQueries_hybHandlePre C encT idOf qR la P_in s t ht)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (fun s qA _ => allGameQueries_of_noQueryB (fun _ => rfl) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc qA) .nil)))
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ) qR false (fun _ => X) () (fun _ => hX)
  · exact allGameQueries_evalTwoStage1_zero (fun _ => rfl) rfl rfl rfl rfl rfl rfl (fun _ => hX)

omit [DecidableEq Pt] in
private theorem slotFromPub_imp_natFit (qR : ℕ) (hqR : qR + maxForwardJumps + 2 ≤ 2 ^ w)
    (la : Bool) (q : (SlotG Pt ℓ).Domain)
    (hq : SlotFromPub (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc)
      qR la q) :
    natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc q := by
  have hm : (if la then qR + (maxForwardJumps + 1) else qR) + 1 ≤ 2 ^ w := by cases la <;> simp <;> omega
  rcases q with ⟨⟨i, a⟩, msg⟩ | ⟨⟨i, a⟩, ct⟩
  · rcases hq with ⟨hi, htr | ⟨m0, m1, _, hch⟩⟩
    · exact (natFieldsFit_slotOtcca_enc (i, a) msg).mpr ⟨lt_of_lt_of_le hi hm, (natFieldsFit_fsaeadRatchet_tr a msg).mp htr⟩
    · exact (natFieldsFit_slotOtcca_enc (i, a) msg).mpr ⟨lt_of_lt_of_le hi hm, (natFieldsFit_fsaeadRatchet_ch a m0 m1).mp hch⟩
  · rcases hq with ⟨hi, hdl | hij⟩
    · exact (natFieldsFit_slotOtcca_dec (i, a) ct).mpr ⟨lt_of_lt_of_le hi hm, ((natFieldsFit_fsaeadRatchet_dl a (i, ct)).mp hdl).1⟩
    · exact (natFieldsFit_slotOtcca_dec (i, a) ct).mpr ⟨lt_of_lt_of_le hi hm, ((natFieldsFit_fsaeadRatchet_ij a (i, ct)).mp hij).1⟩

/-- `multiRed` on `fsCostedRedsInst` preserves `natFieldsFit w` whenever
`qR + maxForwardJumps + 2 ≤ 2 ^ w`. -/
theorem fsMultiRed_pres_natFit (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR : ℕ) (hqR : qR + maxForwardJumps + 2 ≤ 2 ^ w) (la : Bool) (X : FsPubAdv Pt ℓ)
    (hX : AllGameQueries (G := FsPubG Pt ℓ)
      (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      (evalTwoStage1 ((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).multiRed la)
        qR false (fun _ => X) ()) :=
  allGameQueries_mono (slotFromPub_imp_natFit qR hqR la)
    (fsMultiRed_slotFromPub C encT idOf qR la _ X hX)

/-- `multiRedAuth` on `fsCostedRedsInst` preserves `natFieldsFit w` whenever
`qR + maxForwardJumps + 2 ≤ 2 ^ w`. -/
theorem fsMultiRedAuth_pres_natFit (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) (hqR : qR + maxForwardJumps + 2 ≤ 2 ^ w)
    (la : Bool) (X : FsPubAdv Pt ℓ)
    (hX : AllGameQueries (G := FsPubG Pt ℓ)
      (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      (evalTwoStage1 ((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).multiRedAuth la)
        qR false (fun _ => X) ()) :=
  allGameQueries_mono (slotFromPub_imp_natFit qR hqR la)
    (fsMultiRedAuth_slotFromPub C encT idOf qR la _ X hX)

/-- Session-level `dslMaps` corollary for `fs.multiRed` under `RAMWidthOK`. -/
theorem sessionMultiRed_pres_natFit [Zero Pt] [SampleableType Pt]
    (ℓ w n : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (la : Bool) (X : FsPubAdv Pt ℓ)
    (hX : AllGameQueries (G := FsPubG Pt ℓ)
      (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q)).fs.multiRed la X) := by
  dsimp only [dslMaps, fsDslMaps]
  rw [v1SessionRedsHaltedClamped_fs (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q]
  exact fsMultiRed_pres_natFit C encT (idsOf idA idB) (fsQ q)
    (le_of_lt (fsSlotBound_lt_two_pow_of_ramWidthOK hW)) la X hX

/-- Session-level `dslMaps` corollary for `fs.multiRedAuth` under `RAMWidthOK`. -/
theorem sessionMultiRedAuth_pres_natFit [Zero Pt] [SampleableType Pt]
    (ℓ w n : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (la : Bool) (X : FsPubAdv Pt ℓ)
    (hX : AllGameQueries (G := FsPubG Pt ℓ)
      (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q)).fs.multiRedAuth la X) := by
  dsimp only [dslMaps, fsDslMaps]
  rw [v1SessionRedsHaltedClamped_fs (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q]
  exact fsMultiRedAuth_pres_natFit C encT (idsOf idA idB) (fsQ q)
    (le_of_lt (fsSlotBound_lt_two_pow_of_ramWidthOK hW)) la X hX

end MultiRed

end Computational.Proofs.WordRAM.Session.SessPresNatFitRestFs
