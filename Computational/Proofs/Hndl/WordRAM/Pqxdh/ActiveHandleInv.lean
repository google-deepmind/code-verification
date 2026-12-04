/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut

/-!
# Handle-Phase State & Response Invariant Preservation (`ActiveHandleInv`)

Untrusted, proof-side only (`std3` axioms only). Proves that ALL 14 arms of `hndlKemCcaHandleC`
and `hndlHkdfPrfHandleC` preserve `HndlStateInv S b maxChal B` (and `HndlStateHonest S useChal`)
and produce `HndlRespInv S b B` (and `HndlRespHonest S b`) along `gsupp` under both worst-case
`hndl*NativeAns keyIndAnsCap` (`B = 14563`, `isHon = false`) and honest `hndl*HonestAns`
(`B = 3168`, `isHon = true`), plus self-contained `reSampC (pqBaseSampFn w hw0)` transfer for
`gsupp` and `compFitsW`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr FinT Iface Ops PB PU32 Sig Ty Var anyML bundleT bundleV
  consumeFirstML drKeyT findML foldML hdrT hdrV iterM keyIndQT keyIndRT mapML pqAtomicOps
  pqAtomicSig pqKeyIndCodec sidT sidV)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup kyberCtLen kyberPkLen)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Hndl (hndlHkdfPrfQueryBudget hndlKemDecQueryBudget)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireCoins
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ
  wkRen1)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (KemCcaInHonest pqHkdfPrfIface pqKemCcaIface)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (hndlHkdfPrfNativeAns
  hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (acceptCoreC activeMDh activeMId activeMOn
  activeMOpk activeMRecv activeMSend activeMSess activeMSpk bindV caseOptV corruptIKArm
  deriveRealHkdfC eEmptyPb eFinVal eFindPrfCache eFirstSlot eFirstSlotBelow ePbLen evalSlotKdfPrfC
  genOPKArm genSpkArm guardOnline hkdfPrfDecPlug hkdfPrfInitPlug hndlHkdfPrfActiveRed
  hndlHkdfPrfHandleC hndlHkdfPrfInitC hndlKemCcaHandleC hndlStateT incOnState initPrinArm
  initSessT initiateCoreC kemCcaDecPlug kemCcaInitPlug kemSlotT letV mkState opkEntryT partnerKeysT
  pqOp prfCacheEntryT prinEntryT qPrim registerKeyArm respSessT revealDhSecretsArm
  revealSessionKeyArm revealSpkSkArm roQueryArm spkEntryT testSessionArm)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlRespHonest
  HndlRespInv HndlRespTagMatchesQuery HndlRespTagOK HndlStateHonest HndlStateInv PartnerKeysLenLe
  hkdfPrfAnsByteBound_of_native hndlHkdfPrfHonestAns hndlHkdfPrfInitC_inv hndlKemCcaClampedInitC_inv
  hndlKemCcaClampedRed hndlKemCcaHonestAns kemCcaAnsByteBound_of_native mem_gsupp_genChalSlotsC
  mem_gsupp_genChalSlotsC_honest mem_gsupp_genNormalSlotsC mem_gsupp_genNormalSlotsC_honest
  mem_gsupp_query mem_gsupp_sampBytes32 mem_gsupp_sampDRKey96 mem_gsupp_sampRandom64 vAdv vBStar
  vChalIn vInitSess vOnCnt vOpks vPrfCache vPrins vRecvCnt vRemChal vRespSess vSStar vSecb
  vSeenTriples vSendCnt vSpkCnt vSpks vUsedNoOpk vUsedOpk)

/-! ## §1. Unified Primitive-Oracle Answer Bounds & State/Response Bundles -/

/-- Parameterized primitive-oracle byte-length bounds shared across all 4 `(KemCca/HkdfPrf) ×
(native/honest)` instantiations. -/
structure PrimAnsBounds {C : ChallengerOracle} (A : AnsPred (pqAuthChalIface C))
    (B : ℕ) (isHon : Bool) : Prop where
  b3168 : 3168 ≤ B
  x25519 : ∀ x y, A (.inl (.inl .x25519)) x y → y.length ≤ B ∧ (isHon = true → y.length = 32)
  x25519Base : ∀ x y, A (.inl (.inl .x25519Base)) x y →
    y.length ≤ B ∧ (isHon = true → y.length = 32)
  pow8 : ∀ x y, A (.inl (.inl .pow8)) x y → y.length ≤ B ∧ (isHon = true → y.length = 32)
  sigPkGen : ∀ x y, A (.inl (.inl .sigPkGen)) x y → y.length ≤ B ∧ (isHon = true → y.length = 32)
  sigSign : ∀ m x y, A (.inl (.inl (.sigSign m))) x y →
    y.length ≤ B ∧ (isHon = true → y.length = 64)
  kemKeyGen : ∀ x y, A (.inl (.inl .kemKeyGen)) x y →
    y.1.length ≤ B ∧ y.2.length ≤ B ∧
    (isHon = true → y.1.length = kyberPkLen ∧ y.2.length = 3168)
  kemEncaps : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
    | none => True
    | some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B ∧
        (isHon = true → ss.length = 32 ∧ ct.length = kyberCtLen)
  kemDecaps : ∀ x y, A (.inl (.inl .kemDecaps)) x y → match y with
    | none => True
    | some ss => ss.length ≤ B ∧ (isHon = true → ss.length = 32)
  hkdfDerive96 : ∀ m x y, A (.inl (.inl (.hkdfDerive96 m))) x y →
    DrKeyLenLe B y ∧ (isHon = true → DrKeyLenLe 32 y)

/-- Combined state invariant (`HndlStateInv` + conditional `HndlStateHonest`). -/
@[expose] def StateOK (S : Setup) (b : QueryBudget) (maxChal B : ℕ) (useChal isHon : Bool)
    (st : (hndlStateT S).denote) : Prop :=
  HndlStateInv S b maxChal B st ∧ (isHon = true → HndlStateHonest S useChal st)

/-- Combined response invariant (`HndlRespInv` + conditional `HndlRespHonest`). -/
@[expose] def RespOK (S : Setup) (b : QueryBudget) (B : ℕ) (isHon : Bool)
    (r : (keyIndRT : Ty pqAtomicSig).denote) : Prop :=
  HndlRespInv S b B r ∧ (isHon = true → HndlRespHonest S b r)

theorem kemCcaNative_primAnsBounds :
    PrimAnsBounds (hndlKemCcaNativeAns keyIndAnsCap) 14563 false where
  b3168 := by decide
  x25519 := fun _ _ h => ⟨kemCcaAnsByteBound_of_native h, fun hf => nomatch hf⟩
  x25519Base := fun _ _ h => ⟨kemCcaAnsByteBound_of_native h, fun hf => nomatch hf⟩
  pow8 := fun _ _ h => ⟨kemCcaAnsByteBound_of_native h, fun hf => nomatch hf⟩
  sigPkGen := fun _ _ h => ⟨kemCcaAnsByteBound_of_native h, fun hf => nomatch hf⟩
  sigSign := fun _ _ _ h => ⟨kemCcaAnsByteBound_of_native h, fun hf => nomatch hf⟩
  kemKeyGen := fun _ _ h =>
    let hb := kemCcaAnsByteBound_of_native h
    ⟨hb.1, hb.2, fun hf => nomatch hf⟩
  kemEncaps := fun _ y h => by
    have hb := kemCcaAnsByteBound_of_native h
    cases y with
    | none => trivial
    | some p => exact ⟨hb.1, hb.2, fun hf => nomatch hf⟩
  kemDecaps := fun _ y h => by
    have hb := kemCcaAnsByteBound_of_native h
    cases y with
    | none => trivial
    | some ss => exact ⟨hb, fun hf => nomatch hf⟩
  hkdfDerive96 := fun _ _ _ h => ⟨kemCcaAnsByteBound_of_native h, fun hf => nomatch hf⟩

theorem kemCcaHonest_primAnsBounds :
    PrimAnsBounds hndlKemCcaHonestAns 3168 true where
  b3168 := le_rfl
  x25519 := fun _ _ h => by dsimp only [hndlKemCcaHonestAns] at h; exact ⟨by omega, fun _ => h⟩
  x25519Base := fun _ _ h => by dsimp only [hndlKemCcaHonestAns] at h; exact ⟨by omega, fun _ => h⟩
  pow8 := fun _ _ h => by dsimp only [hndlKemCcaHonestAns] at h; exact ⟨by omega, fun _ => h⟩
  sigPkGen := fun _ _ h => by dsimp only [hndlKemCcaHonestAns] at h; exact ⟨by omega, fun _ => h⟩
  sigSign := fun _ _ _ h => by dsimp only [hndlKemCcaHonestAns] at h; exact ⟨by omega, fun _ => h⟩
  kemKeyGen := fun _ _ h => by
    dsimp only [hndlKemCcaHonestAns] at h
    exact ⟨by unfold kyberPkLen at h; omega, by omega, fun _ => h⟩
  kemEncaps := fun _ y h => by
    cases y with
    | none => trivial
    | some p =>
        dsimp only [hndlKemCcaHonestAns] at h
        exact ⟨by omega, by unfold kyberCtLen at h; omega, fun _ => h⟩
  kemDecaps := fun _ y h => by
    cases y with
    | none => trivial
    | some ss =>
        dsimp only [hndlKemCcaHonestAns] at h
        exact ⟨by omega, fun _ => h⟩
  hkdfDerive96 := fun _ _ ⟨r, c, p⟩ h => by
    dsimp only [hndlKemCcaHonestAns, DrKeyLenLe] at h ⊢
    exact ⟨⟨by omega, by omega, by omega⟩, fun _ => ⟨by omega, by omega, by omega⟩⟩

theorem hkdfPrfNative_primAnsBounds :
    PrimAnsBounds (hndlHkdfPrfNativeAns keyIndAnsCap) 14563 false where
  b3168 := by decide
  x25519 := fun _ _ h => ⟨hkdfPrfAnsByteBound_of_native h, fun hf => nomatch hf⟩
  x25519Base := fun _ _ h => ⟨hkdfPrfAnsByteBound_of_native h, fun hf => nomatch hf⟩
  pow8 := fun _ _ h => ⟨hkdfPrfAnsByteBound_of_native h, fun hf => nomatch hf⟩
  sigPkGen := fun _ _ h => ⟨hkdfPrfAnsByteBound_of_native h, fun hf => nomatch hf⟩
  sigSign := fun _ _ _ h => ⟨hkdfPrfAnsByteBound_of_native h, fun hf => nomatch hf⟩
  kemKeyGen := fun _ _ h =>
    let hb := hkdfPrfAnsByteBound_of_native h
    ⟨hb.1, hb.2, fun hf => nomatch hf⟩
  kemEncaps := fun _ y h => by
    have hb := hkdfPrfAnsByteBound_of_native h
    cases y with
    | none => trivial
    | some p => exact ⟨hb.1, hb.2, fun hf => nomatch hf⟩
  kemDecaps := fun _ y h => by
    have hb := hkdfPrfAnsByteBound_of_native h
    cases y with
    | none => trivial
    | some ss => exact ⟨hb, fun hf => nomatch hf⟩
  hkdfDerive96 := fun _ _ _ h => ⟨hkdfPrfAnsByteBound_of_native h, fun hf => nomatch hf⟩

theorem hkdfPrfHonest_primAnsBounds :
    PrimAnsBounds hndlHkdfPrfHonestAns 3168 true where
  b3168 := le_rfl
  x25519 := fun _ _ h => by dsimp only [hndlHkdfPrfHonestAns] at h; exact ⟨by omega, fun _ => h⟩
  x25519Base := fun _ _ h => by dsimp only [hndlHkdfPrfHonestAns] at h; exact ⟨by omega, fun _ => h⟩
  pow8 := fun _ _ h => by dsimp only [hndlHkdfPrfHonestAns] at h; exact ⟨by omega, fun _ => h⟩
  sigPkGen := fun _ _ h => by dsimp only [hndlHkdfPrfHonestAns] at h; exact ⟨by omega, fun _ => h⟩
  sigSign := fun _ _ _ h => by dsimp only [hndlHkdfPrfHonestAns] at h; exact ⟨by omega, fun _ => h⟩
  kemKeyGen := fun _ _ h => by
    dsimp only [hndlHkdfPrfHonestAns] at h
    exact ⟨by unfold kyberPkLen at h; omega, by omega, fun _ => h⟩
  kemEncaps := fun _ y h => by
    cases y with
    | none => trivial
    | some p =>
        dsimp only [hndlHkdfPrfHonestAns] at h
        exact ⟨by omega, by unfold kyberCtLen at h; omega, fun _ => h⟩
  kemDecaps := fun _ y h => by
    cases y with
    | none => trivial
    | some ss =>
        dsimp only [hndlHkdfPrfHonestAns] at h
        exact ⟨by omega, fun _ => h⟩
  hkdfDerive96 := fun _ _ ⟨r, c, p⟩ h => by
    dsimp only [hndlHkdfPrfHonestAns, DrKeyLenLe] at h ⊢
    exact ⟨⟨by omega, by omega, by omega⟩, fun _ => ⟨by omega, by omega, by omega⟩⟩

/-! ## §2. Pure Expression & `guardOnline` Helpers -/

section Helpers

private theorem envGet_zero {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem mem_gsupp_ite {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α : Type} {c : Bool} {t e : OracleComp (unifSpec + wireSpec I) α} {v : α}
    (h : v ∈ gsupp I A (if c = true then t else e)) :
    (c = true ∧ v ∈ gsupp I A t) ∨ (c = false ∧ v ∈ gsupp I A e) := by
  cases c with
  | false => exact Or.inr ⟨rfl, by simpa using h⟩
  | true => exact Or.inl ⟨rfl, by simpa using h⟩

private theorem of_ite_eq {α : Type} {c : Bool} {a b x : α}
    (h : (if c = true then a else b) = x) : a = x ∨ b = x := by
  cases c with
  | false => exact Or.inr (by simpa using h)
  | true => exact Or.inl (by simpa using h)

private theorem ite_bool_intro {α : Type} {P : α → Prop} {c : Bool} {a b : α}
    (ha : P a) (hb : P b) : P (if c = true then a else b) := by
  cases c with
  | false => exact hb
  | true => exact ha

private theorem mem_gsupp_query_val {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {g : I.Tag} {x : (I.dom g).denote} {y : (I.cod g).denote}
    (h : y ∈ gsupp I A (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩))) :
    A g x y :=
  Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A g x h

private theorem expr_eval_and {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ .bool) (ρ : Env Γ) :
    (Expr.and a b).eval ρ = (a.eval ρ && b.eval ρ) := rfl

private theorem envGet_succ {a b : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem respOK_none {S : Setup} {b : QueryBudget} {B : ℕ} {isHon : Bool} :
    RespOK S b B isHon (.inl ()) :=
  ⟨trivial, fun _ => trivial⟩

private theorem length_take_le_self {α : Type} (n : ℕ) (l : List α) :
    (l.take n).length ≤ l.length := by
  rw [List.length_take]; exact Nat.min_le_right _ _

private theorem not_eOr_not_lt {a : Bool} {m k : ℕ}
    (h : (if a = true then true else !decide (m < k)) = false) : m < k := by
  cases a with
  | true => simp at h
  | false => simpa using h

private theorem stateOK_incOn {S : Setup} {b : QueryBudget} {maxChal B : ℕ}
    {useChal isHon : Bool} {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (hndlStateT S)}
    {ρ : Env Γ} (hSt : StateOK S b maxChal B useChal isHon (e.eval ρ))
    (hLt : vOnCnt (e.eval ρ) < activeMOn S b) :
    StateOK S b maxChal B useChal isHon ((incOnState e).eval ρ) := by
  have hInc : (incOnState e).eval ρ =
      ((e.eval ρ).1, ((e.eval ρ).2.1,
        ((e.eval ρ).2.2.1, ((e.eval ρ).2.2.2.1, ((e.eval ρ).2.2.2.2.1, ((e.eval ρ).2.2.2.2.2.1,
          ((((e.eval ρ).2.2.2.2.2.2.1.1 + 1, (e.eval ρ).2.2.2.2.2.2.1.2),
            (e.eval ρ).2.2.2.2.2.2.2)))))))) := by
    dsimp only [incOnState, ActiveProgs.incOnCtrl, ActiveProgs.stReplay, ActiveProgs.stCtrl,
      Expr.eval, envGet_zero, envGet_succ]
  rw [hInc]
  generalize e.eval ρ = st at hSt hLt ⊢
  rcases st with ⟨⟨k, se⟩, ⟨rp, ⟨sb, bs, ss, ci, ⟨onC, spC, seC, reC, rmC⟩, pc⟩⟩⟩
  obtain ⟨hI, hH⟩ := hSt
  refine ⟨{
    onLe := Nat.succ_le_of_lt hLt,
    spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
    bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
    prinsLen := hI.prinsLen, spksLen := hI.spksLen, opksLen := hI.opksLen,
    advLen := le_trans hI.advLen (Nat.le_succ _),
    initLen := hI.initLen, respLen := hI.respLen, uOpkLen := hI.uOpkLen,
    uNoOpkLen := hI.uNoOpkLen, seenLen := hI.seenLen, prfLen := hI.prfLen,
    dhSum := le_trans hI.dhSum (Nat.le_succ _),
    sessSum := le_trans hI.sessSum (Nat.le_succ _),
    chalLen := hI.chalLen,
    prinsWf := hI.prinsWf, spksWf := hI.spksWf, opksWf := hI.opksWf,
    advWf := hI.advWf, initWf := hI.initWf, respWf := hI.respWf,
    uOpkWf := hI.uOpkWf, uNoOpkWf := hI.uNoOpkWf, seenWf := hI.seenWf, prfWf := hI.prfWf },
    fun hh =>
      let hH0 := hH hh
      { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32, spksCt := hH0.spksCt,
        initDk32 := hH0.initDk32, respDk32 := hH0.respDk32, prfDk32 := hH0.prfDk32 }⟩

private theorem mem_of_findB_some {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig} {K : ℕ}
    {l : Expr pqAtomicOps Γ (.list a)} {p : Expr pqAtomicOps (a :: Γ) .bool} {ρ : Env Γ}
    {x : a.denote} (h : (Expr.findB K l p).eval ρ = some x) :
    x ∈ l.eval ρ :=
  List.mem_of_mem_take (List.mem_of_find?_eq_some h)

private theorem mem_of_foldr_opt {α : Type} (f : α → Option α → Option α)
    (hf : ∀ a acc x, f a acc = some x → x = a ∨ acc = some x) :
    ∀ (l : List α) (x : α), l.foldr f none = some x → x ∈ l
  | [], _, h => nomatch h
  | a :: t, x, h => by
      dsimp only [List.foldr] at h
      rcases hf a (t.foldr f none) x h with rfl | hRec
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_foldr_opt f hf t x hRec)

private theorem mem_of_eFirstSlotBelow_some {Γ : List (Ty pqAtomicSig)} {M_send : ℕ}
    {revSlots : Expr pqAtomicOps Γ (.list kemSlotT)} {bIdx kCutoff : Expr pqAtomicOps Γ .nat}
    {ct : Expr pqAtomicOps Γ (PB 1568)} {ρ : Env Γ} {sl : kemSlotT.denote}
    (h : (eFirstSlotBelow M_send revSlots bIdx kCutoff ct).eval ρ = some sl) :
    sl ∈ revSlots.eval ρ := by
  unfold eFirstSlotBelow at h
  dsimp only [Expr.eval, envGet_zero, envGet_succ] at h
  have hm := mem_of_foldr_opt _ (fun a acc x hx => by
    cases acc with
    | none =>
        dsimp only at hx
        rcases of_ite_eq hx with hEq | hEq
        · injection hEq with h'; exact Or.inl h'.symm
        · cases hEq
    | some s =>
        dsimp only at hx
        exact Or.inr hx) ((revSlots.eval ρ).take M_send) sl h
  exact List.mem_of_mem_take hm

private theorem mem_of_eFirstSlot_some {Γ : List (Ty pqAtomicSig)} {M_send : ℕ}
    {revSlots : Expr pqAtomicOps Γ (.list kemSlotT)} {ct : Expr pqAtomicOps Γ (PB 1568)}
    {ρ : Env Γ} {sl : kemSlotT.denote}
    (h : (eFirstSlot M_send revSlots ct).eval ρ = some sl) :
    sl ∈ revSlots.eval ρ := by
  unfold eFirstSlot at h
  dsimp only [Expr.eval, envGet_zero, envGet_succ] at h
  have hm := mem_of_foldr_opt _ (fun a acc x hx => by
    cases acc with
    | none =>
        dsimp only at hx
        rcases of_ite_eq hx with hEq | hEq
        · injection hEq with h'; exact Or.inl h'.symm
        · cases hEq
    | some s =>
        dsimp only at hx
        exact Or.inr hx) ((revSlots.eval ρ).take M_send) sl h
  exact List.mem_of_mem_take hm

private theorem mem_of_eFindPrfCache_some {Γ : List (Ty pqAtomicSig)} {M_sess : ℕ}
    {cache : Expr pqAtomicOps Γ (.list prfCacheEntryT)} {bIdx sIdx : Expr pqAtomicOps Γ .nat}
    {dh1 dh2 dh3 : Expr pqAtomicOps Γ (PB 32)} {dh4? : Expr pqAtomicOps Γ (.opt (PB 32))}
    {ρ : Env Γ} {dk : (drKeyT : Ty pqAtomicSig).denote}
    (h : (eFindPrfCache M_sess cache bIdx sIdx dh1 dh2 dh3 dh4?).eval ρ = some dk) :
    ∃ e ∈ cache.eval ρ, e.2.2 = dk := by
  unfold eFindPrfCache at h
  dsimp only [Expr.eval] at h
  cases hF : ((cache.eval ρ).take M_sess).find? _ with
  | none => rw [hF] at h; cases h
  | some e =>
      rw [hF] at h
      injection h with hEq
      exact ⟨e, List.mem_of_mem_take (List.mem_of_find?_eq_some hF), hEq⟩

private theorem guardOnline_inv {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {S : Setup} {b : QueryBudget} {maxChal B : ℕ} {useChal isHon : Bool}
    {qT : Ty pqAtomicSig}
    {body : Var [qT, hndlStateT S, keyIndQT S] qT →
            Var [qT, hndlStateT S, keyIndQT S] (hndlStateT S) →
            Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, keyIndQT S]
              (.prod keyIndRT (hndlStateT S))}
    {qv : qT.denote} {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    (hBody : vOnCnt st < activeMOn S b →
      ∀ v ∈ gsupp (pqAuthChalIface C) A
          (wireEval (body .zero (.succ .zero)) (.cons qv (.cons st (.cons qRaw .nil)))),
        RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (guardOnline S b body) (.cons qv (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  unfold guardOnline at hv
  rw [wireEval] at hv
  rcases mem_gsupp_ite hv with ⟨hlt, hv⟩ | ⟨_, hv⟩
  · exact hBody (of_decide_eq_true hlt) v hv
  · rw [wireEval] at hv
    dsimp only [Expr.eval, ActiveProgs.rNone, ActiveProgs.hv, ActiveProgs.HExt.wk,
      envGet_zero, envGet_succ] at hv
    have hEq := mem_gsupp_pure hv
    subst hEq
    exact ⟨respOK_none, hSt⟩

private theorem mem_gsupp_deriveRealHkdfC {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} {isHon : Bool} (hA : PrimAnsBounds A B isHon)
    {Γ₀ Γ : List (Ty pqAtomicSig)} [ActiveProgs.HExt Γ₀ Γ]
    (dh1 dh2 dh3 ss : Var Γ₀ (PB 32)) (dh4? : Var Γ₀ (.opt (PB 32))) (ρ : Env Γ)
    {dk : (drKeyT : Ty pqAtomicSig).denote}
    (h : dk ∈ gsupp (pqAuthChalIface C) A
      (wireEval (deriveRealHkdfC (C := C) dh1 dh2 dh3 ss dh4?) ρ)) :
    DrKeyLenLe B dk ∧ (isHon = true → DrKeyLenLe 32 dk) := by
  simp only [deriveRealHkdfC, caseOptV, wireEval] at h
  cases h4 : (ActiveProgs.hv dh4?).eval ρ with
  | none =>
      rw [h4] at h
      exact hA.hkdfDerive96 192 _ dk (mem_gsupp_query h)
  | some d4 =>
      rw [h4] at h
      exact hA.hkdfDerive96 192 _ dk (mem_gsupp_query h)

private theorem drKeyLenLe_mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) {dk : (drKeyT : Ty pqAtomicSig).denote}
    (hdk : DrKeyLenLe B₁ dk) : DrKeyLenLe B₂ dk :=
  ⟨le_trans hdk.1 h, le_trans hdk.2.1 h, le_trans hdk.2.2 h⟩

end Helpers

/-! ## §3. Individual Arm Preservation Lemmas (Generic over `PrimAnsBounds A B isHon`) -/

section ArmLemmas

variable {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
  {S : Setup} {b : QueryBudget} {maxChal B : ℕ} {useChal isHon : Bool}

private theorem initPrinArm_inv (hA : PrimAnsBounds A B isHon)
    {u : (FinT S.N_id).denote} {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    (hu : u.1 ≤ S.N_id)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (initPrinArm S b) (.cons u (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  simp only [wireEval] at hv
  rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨hRej, hv⟩
  · have hEq := mem_gsupp_pure hv; subst hEq
    exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
  · have hLenLt : (vPrins st).length < activeMId S b := by
      dsimp only [Expr.eval, ActiveProgs.eOr, ActiveProgs.stPrins, ActiveProgs.stKeys,
        ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hRej
      exact not_eOr_not_lt hRej
    obtain ⟨sk, hSk, hv⟩ := mem_gsupp_bind hv
    obtain ⟨ik, hIk, hv⟩ := mem_gsupp_bind hv
    obtain ⟨p8, hP8, hret⟩ := mem_gsupp_bind hv
    have hEq := mem_gsupp_pure hret; subst hEq
    dsimp only [Expr.eval, mkState, ActiveProgs.rInitPrin, ActiveProgs.stKeys, ActiveProgs.stSess,
      ActiveProgs.stReplay, ActiveProgs.stCtrl, ActiveProgs.stCtrs, ActiveProgs.stPrins,
      ActiveProgs.stSpks, ActiveProgs.stOpks, ActiveProgs.stAdv, ActiveProgs.stInitSess,
      ActiveProgs.stRespSess, ActiveProgs.stUsedOpk, ActiveProgs.stUsedNoOpk,
      ActiveProgs.stSeenTriples, ActiveProgs.stSecb, ActiveProgs.stBStar, ActiveProgs.stSStar,
      ActiveProgs.stChalIn, ActiveProgs.stOnCnt, ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt,
      ActiveProgs.stRecvCnt, ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.hv,
      ActiveProgs.HExt.wk, envGet_zero, envGet_succ, eFinVal, pqOp, pqAtomicOps,
      _root_.ReductionDsl.AtomicPureOp.eval]
    have hSkL := mem_gsupp_sampBytes32 hSk
    have hIkB := hA.x25519Base _ ik (mem_gsupp_query hIk)
    have hP8B := hA.pow8 _ p8 (mem_gsupp_query hP8)
    obtain ⟨hI, hH⟩ := hSt
    refine ⟨⟨⟨hIkB.1, hIkB.1⟩, fun hh => by dsimp only [HndlRespHonest]; exact ⟨by rw [hIkB.2 hh], by rw [hIkB.2 hh]⟩⟩,
      { onLe := Nat.succ_le_of_lt hOn,
        spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
        bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
        prinsLen := Nat.succ_le_of_lt hLenLt, spksLen := hI.spksLen, opksLen := hI.opksLen,
        advLen := le_trans hI.advLen (Nat.le_succ _), initLen := hI.initLen,
        respLen := hI.respLen, uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
        seenLen := hI.seenLen, prfLen := hI.prfLen,
        dhSum := by
          have := hI.dhSum
          dsimp only [vPrins, vSpks, vOpks, vInitSess, vOnCnt] at this ⊢
          simp only [List.length_cons]; omega,
        sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
        prinsWf := fun e he => by
          rcases List.mem_cons.mp he with rfl | hOld
          · exact ⟨hu, hSkL, hIkB.1, hP8B.1⟩
          · exact hI.prinsWf e hOld,
        spksWf := hI.spksWf, opksWf := hI.opksWf, advWf := hI.advWf,
        initWf := hI.initWf, respWf := hI.respWf, uOpkWf := hI.uOpkWf,
        uNoOpkWf := hI.uNoOpkWf, seenWf := hI.seenWf, prfWf := hI.prfWf },
      fun hh =>
        let hH0 := hH hh
        { chalCt := hH0.chalCt,
          prinsIk32 := fun e he => by
            rcases List.mem_cons.mp he with rfl | hOld
            · exact hIkB.2 hh
            · exact hH0.prinsIk32 e hOld,
          spksCt := hH0.spksCt, initDk32 := hH0.initDk32, respDk32 := hH0.respDk32,
          prfDk32 := hH0.prfDk32 }⟩

private theorem corruptIKArm_inv
    {u : (FinT S.N_id).denote} {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) (hB32 : 32 ≤ B)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (corruptIKArm S b) (.cons u (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  simp only [caseOptV, wireEval] at hv
  cases hF : (Expr.findB (activeMId S b) (ActiveProgs.stPrins (ActiveProgs.hv (.succ .zero : Var [FinT S.N_id, hndlStateT S, keyIndQT S] (hndlStateT S))))
      (.eqN (.fst (.var .zero)) (ActiveProgs.wkE (eFinVal (ActiveProgs.hv (.zero : Var [FinT S.N_id, hndlStateT S, keyIndQT S] (FinT S.N_id))))))).eval
      (.cons u (.cons st (.cons qRaw .nil))) with
  | none =>
      rw [hF] at hv
      have hEq := mem_gsupp_pure hv; subst hEq
      exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
  | some hit =>
      rw [hF] at hv
      have hHitMem : hit ∈ vPrins st := mem_of_findB_some hF
      have hEq := mem_gsupp_pure hv; subst hEq
      dsimp only [Expr.eval, mkState, ActiveProgs.rCorr, ActiveProgs.peSec, ActiveProgs.peIk,
        ActiveProgs.peIkP8, ActiveProgs.stKeys, ActiveProgs.stSess, ActiveProgs.stReplay,
        ActiveProgs.stCtrl, ActiveProgs.stCtrs, ActiveProgs.stPrins, ActiveProgs.stSpks,
        ActiveProgs.stOpks, ActiveProgs.stAdv, ActiveProgs.stInitSess, ActiveProgs.stRespSess,
        ActiveProgs.stUsedOpk, ActiveProgs.stUsedNoOpk, ActiveProgs.stSeenTriples,
        ActiveProgs.stSecb, ActiveProgs.stBStar, ActiveProgs.stSStar, ActiveProgs.stChalIn,
        ActiveProgs.stOnCnt, ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt, ActiveProgs.stRecvCnt,
        ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.hv, ActiveProgs.HExt.wk,
        envGet_zero, envGet_succ]
      obtain ⟨hI, hH⟩ := hSt
      have hHitWf := hI.prinsWf hit hHitMem
      refine ⟨⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩,
        { onLe := Nat.succ_le_of_lt hOn,
          spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
          bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
          prinsLen := le_trans (by dsimp only [vPrins]; rw [List.length_map]; exact length_take_le_self _ _) hI.prinsLen,
          spksLen := hI.spksLen, opksLen := hI.opksLen,
          advLen := le_trans hI.advLen (Nat.le_succ _), initLen := hI.initLen,
          respLen := hI.respLen, uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
          seenLen := hI.seenLen, prfLen := hI.prfLen,
          dhSum := by
            have := hI.dhSum
            have hT := length_take_le_self (activeMId S b) (vPrins st)
            dsimp only [vPrins, vSpks, vOpks, vInitSess, vOnCnt] at hT this ⊢
            rw [List.length_map]; omega,
          sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
          prinsWf := fun e he => by
            dsimp only [vPrins] at he
            rcases List.mem_map.mp he with ⟨e0, he0, hEq⟩
            have h0 := hI.prinsWf e0 (List.mem_of_mem_take he0)
            rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
          spksWf := hI.spksWf, opksWf := hI.opksWf, advWf := hI.advWf,
          initWf := hI.initWf, respWf := hI.respWf, uOpkWf := hI.uOpkWf,
          uNoOpkWf := hI.uNoOpkWf, seenWf := hI.seenWf, prfWf := hI.prfWf },
        fun hh =>
          let hH0 := hH hh
          { chalCt := hH0.chalCt,
            prinsIk32 := fun e he => by
              dsimp only [vPrins] at he
              rcases List.mem_map.mp he with ⟨e0, he0, hEq⟩
              have h0 := hH0.prinsIk32 e0 (List.mem_of_mem_take he0)
              rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
            spksCt := hH0.spksCt, initDk32 := hH0.initDk32, respDk32 := hH0.respDk32,
            prfDk32 := hH0.prfDk32 }⟩

private theorem genOPKArm_inv (hA : PrimAnsBounds A B isHon)
    {q : (Ty.prod (FinT S.N_id) (Ty.prod (FinT S.N_recv) (FinT S.N_opk))).denote}
    {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    (hq : q.1.1 ≤ S.N_id ∧ q.2.1.1 ≤ S.N_recv ∧ q.2.2.1 ≤ S.N_opk)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genOPKArm S b) (.cons q (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  simp only [wireEval] at hv
  rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨hRej, hv⟩
  · have hEq := mem_gsupp_pure hv; subst hEq
    exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
  · have hLenLt : (vOpks st).length < activeMOpk S b := by
      dsimp only [Expr.eval, ActiveProgs.eOr, ActiveProgs.stOpks, ActiveProgs.stKeys,
        ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hRej
      exact not_eOr_not_lt hRej
    obtain ⟨sk, hSk, hv⟩ := mem_gsupp_bind hv
    obtain ⟨pk, hPk, hv⟩ := mem_gsupp_bind hv
    obtain ⟨p8, hP8, hret⟩ := mem_gsupp_bind hv
    have hEq := mem_gsupp_pure hret; subst hEq
    dsimp only [Expr.eval, mkState, ActiveProgs.rPk, ActiveProgs.stKeys, ActiveProgs.stSess,
      ActiveProgs.stReplay, ActiveProgs.stCtrl, ActiveProgs.stCtrs, ActiveProgs.stPrins,
      ActiveProgs.stSpks, ActiveProgs.stOpks, ActiveProgs.stAdv, ActiveProgs.stInitSess,
      ActiveProgs.stRespSess, ActiveProgs.stUsedOpk, ActiveProgs.stUsedNoOpk,
      ActiveProgs.stSeenTriples, ActiveProgs.stSecb, ActiveProgs.stBStar, ActiveProgs.stSStar,
      ActiveProgs.stChalIn, ActiveProgs.stOnCnt, ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt,
      ActiveProgs.stRecvCnt, ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.hv,
      ActiveProgs.HExt.wk, envGet_zero, envGet_succ, eFinVal, pqOp, pqAtomicOps,
      _root_.ReductionDsl.AtomicPureOp.eval]
    have hSkL := mem_gsupp_sampBytes32 hSk
    have hPkB := hA.x25519Base _ pk (mem_gsupp_query hPk)
    have hP8B := hA.pow8 _ p8 (mem_gsupp_query hP8)
    obtain ⟨hI, hH⟩ := hSt
    refine ⟨⟨hPkB.1, fun hh => by dsimp only [HndlRespHonest]; rw [hPkB.2 hh]⟩,
      { onLe := Nat.succ_le_of_lt hOn,
        spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
        bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
        prinsLen := hI.prinsLen, spksLen := hI.spksLen,
        opksLen := Nat.succ_le_of_lt hLenLt,
        advLen := le_trans hI.advLen (Nat.le_succ _), initLen := hI.initLen,
        respLen := hI.respLen, uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
        seenLen := hI.seenLen, prfLen := hI.prfLen,
        dhSum := by
          have := hI.dhSum
          dsimp only [vPrins, vSpks, vOpks, vInitSess, vOnCnt] at this ⊢
          simp only [List.length_cons]; omega,
        sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
        prinsWf := hI.prinsWf, spksWf := hI.spksWf,
        opksWf := fun e he => by
          rcases List.mem_cons.mp he with rfl | hOld
          · exact ⟨hq.1, hq.2.1, hq.2.2, hSkL, hPkB.1, hP8B.1⟩
          · exact hI.opksWf e hOld,
        advWf := hI.advWf, initWf := hI.initWf, respWf := hI.respWf,
        uOpkWf := hI.uOpkWf, uNoOpkWf := hI.uNoOpkWf, seenWf := hI.seenWf, prfWf := hI.prfWf },
      fun hh =>
        let hH0 := hH hh
        { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32, spksCt := hH0.spksCt,
          initDk32 := hH0.initDk32, respDk32 := hH0.respDk32, prfDk32 := hH0.prfDk32 }⟩

private theorem genSpkArm_inv (hA : PrimAnsBounds A B isHon)
    {q : (Ty.prod (FinT S.N_id) (FinT S.N_recv)).denote}
    {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    (hq : q.1.1 ≤ S.N_id ∧ q.2.1 ≤ S.N_recv)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genSpkArm S b useChal) (.cons q (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  have hB1568 : kyberCtLen ≤ B := le_trans (by decide : kyberCtLen ≤ 3168) hA.b3168
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  simp only [wireEval] at hv
  rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨hRej, hv⟩
  · have hEq := mem_gsupp_pure hv; subst hEq
    exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
  · have hSpkLt : vSpkCnt st < activeMSpk S b := by
      dsimp only [Expr.eval, ActiveProgs.eOr, ActiveProgs.stSpkCnt, ActiveProgs.stCtrs,
        ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hRej
      exact not_eOr_not_lt hRej
    simp only [caseOptV, wireEval] at hv
    cases hFU : (Expr.findB (activeMId S b) (ActiveProgs.stPrins (ActiveProgs.hv (.succ .zero : Var [Ty.prod (FinT S.N_id) (FinT S.N_recv), hndlStateT S, keyIndQT S] (hndlStateT S))))
        (.eqN (.fst (.var .zero)) (ActiveProgs.wkE (eFinVal (.fst (ActiveProgs.hv (.zero : Var [Ty.prod (FinT S.N_id) (FinT S.N_recv), hndlStateT S, keyIndQT S] (Ty.prod (FinT S.N_id) (FinT S.N_recv))))))))).eval
        (.cons q (.cons st (.cons qRaw .nil))) with
    | none =>
        rw [hFU] at hv
        have hEq := mem_gsupp_pure hv; subst hEq
        exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
    | some uPair =>
        rw [hFU] at hv
        have hUMem : uPair ∈ vPrins st := mem_of_findB_some hFU
        obtain ⟨spkSk, hSpkSk, hv⟩ := mem_gsupp_bind hv
        obtain ⟨spkPk, hSpkPk, hv⟩ := mem_gsupp_bind hv
        obtain ⟨spkP8, hSpkP8, hv⟩ := mem_gsupp_bind hv
        obtain ⟨rSpk, -, hv⟩ := mem_gsupp_bind hv
        obtain ⟨spkSig, hSpkSig, hv⟩ := mem_gsupp_bind hv
        obtain ⟨kemTriple, hKem, hv⟩ := mem_gsupp_bind hv
        obtain ⟨rPq, -, hv⟩ := mem_gsupp_bind hv
        obtain ⟨pqSig, hPqSig, hret⟩ := mem_gsupp_bind hv
        have hSpkSkL := mem_gsupp_sampBytes32 hSpkSk
        have hSpkPkB := hA.x25519Base _ spkPk (mem_gsupp_query hSpkPk)
        have hSpkP8B := hA.pow8 _ spkP8 (mem_gsupp_query hSpkP8)
        have hSpkSigB := hA.sigSign 1569 _ spkSig (mem_gsupp_query hSpkSig)
        have hPqSigB := hA.sigSign 1569 _ pqSig (mem_gsupp_query hPqSig)
        obtain ⟨hI, hH⟩ := hSt
        have hUWf := hI.prinsWf uPair hUMem
        have hEncB : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
            | none => True | some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B := fun x y h => by
          have hb := hA.kemEncaps x y h
          cases y with
          | none => trivial
          | some p => exact ⟨hb.1, hb.2.1⟩
        have hEncHon : isHon = true → ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
            | none => True | some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen := fun hh x y h => by
          have hb := hA.kemEncaps x y h
          cases y with
          | none => trivial
          | some p => exact hb.2.2 hh
        have hNormal : ∀ {Γ0 : List (Ty pqAtomicSig)} {ρ0 : Env Γ0},
            kemTriple ∈ gsupp (pqAuthChalIface C) A
              (wireEval
                (bindV ActiveProgs.sampRandom64 fun seed =>
                 bindV (qPrim .kemKeyGen (ActiveProgs.hv seed)) fun kp =>
                 letV (.fst (ActiveProgs.hv kp)) fun pqPk =>
                 bindV (ActiveProgs.genNormalSlotsC (activeMSend S b) pqPk) fun slots =>
                 .ret (.pair (ActiveProgs.hv pqPk) (.pair (.snd (ActiveProgs.hv kp)) (ActiveProgs.hv slots)))) ρ0) →
            kemTriple.1.length ≤ B ∧ kemTriple.2.1.length ≤ B ∧
            kemTriple.2.2.length ≤ activeMSend S b ∧
            (∀ sl ∈ kemTriple.2.2,
              sl.1 ≤ activeMSend S b ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B) ∧
            (isHon = true → kemTriple.1.length ≤ kyberPkLen ∧
              ∀ sl ∈ kemTriple.2.2, sl.2.1.length = kyberCtLen) := by
          intro _ _ hK
          simp only [bindV, letV, wireEval] at hK
          obtain ⟨seed, -, hK⟩ := mem_gsupp_bind hK
          obtain ⟨kp, hKp, hK⟩ := mem_gsupp_bind hK
          obtain ⟨pqPk, hPqPk, hK⟩ := mem_gsupp_bind hK
          obtain ⟨slots, hSlots, hKRet⟩ := mem_gsupp_bind hK
          have hKemEq := mem_gsupp_pure hKRet
          dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero,
            envGet_succ] at hKemEq
          subst hKemEq
          have hPqEq' := mem_gsupp_pure hPqPk
          dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero,
            envGet_succ] at hPqEq'
          subst hPqEq'
          have hKpB := hA.kemKeyGen _ kp (mem_gsupp_query hKp)
          have hSlB := mem_gsupp_genNormalSlotsC hB32 hEncB (activeMSend S b) _ _ hSlots
          exact ⟨hKpB.1, hKpB.2.1, hSlB.1, hSlB.2, fun hh => ⟨by rw [(hKpB.2.2 hh).1],
            mem_gsupp_genNormalSlotsC_honest (hEncHon hh) (activeMSend S b) _ _ hSlots⟩⟩
        have hKemOK : kemTriple.1.length ≤ B ∧ kemTriple.2.1.length ≤ B ∧
            kemTriple.2.2.length ≤ activeMSend S b ∧
            (∀ sl ∈ kemTriple.2.2,
              sl.1 ≤ activeMSend S b ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B) ∧
            (isHon = true → kemTriple.1.length ≤ kyberPkLen ∧
              ∀ sl ∈ kemTriple.2.2, sl.2.1.length = kyberCtLen) := by
          cases useChal with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hKem
              exact hNormal hKem
          | true =>
              simp only [↓reduceIte] at hKem
              rw [wireEval] at hKem
              rcases mem_gsupp_ite hKem with ⟨_, hKem⟩ | ⟨_, hKem⟩
              · dsimp only [letV, bindV] at hKem
                rw [wireEval] at hKem; obtain ⟨pkS, hPkS, hKem⟩ := mem_gsupp_bind hKem
                rw [wireEval] at hKem; obtain ⟨ctS, hCtS, hKem⟩ := mem_gsupp_bind hKem
                rw [wireEval] at hKem; obtain ⟨ssS, hSsS, hKem⟩ := mem_gsupp_bind hKem
                rw [wireEval] at hKem; obtain ⟨sS, -, hKem⟩ := mem_gsupp_bind hKem
                rw [wireEval] at hKem; obtain ⟨slots, hSlots, hKemRet⟩ := mem_gsupp_bind hKem
                rw [wireEval] at hKemRet
                have hKemEq := mem_gsupp_pure hKemRet
                dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero,
                  envGet_succ, eEmptyPb, pqOp, pqAtomicOps,
                  _root_.ReductionDsl.AtomicPureOp.eval] at hKemEq
                subst hKemEq
                rw [wireEval] at hPkS; have hPkEq := mem_gsupp_pure hPkS
                dsimp only [Expr.eval, ActiveProgs.stChalIn, ActiveProgs.stCtrl, ActiveProgs.hv,
                  ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hPkEq; subst hPkEq
                rw [wireEval] at hCtS; have hCtEq := mem_gsupp_pure hCtS
                dsimp only [Expr.eval, ActiveProgs.stChalIn, ActiveProgs.stCtrl, ActiveProgs.hv,
                  ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hCtEq; subst hCtEq
                rw [wireEval] at hSsS; have hSsEq := mem_gsupp_pure hSsS
                dsimp only [Expr.eval, ActiveProgs.stChalIn, ActiveProgs.stCtrl, ActiveProgs.hv,
                  ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hSsEq; subst hSsEq
                have hSlB : slots.length ≤ activeMSend S b ∧
                    ∀ sl ∈ slots, sl.1 ≤ activeMSend S b ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B := by
                  refine mem_gsupp_genChalSlotsC hB1568 hEncB (activeMSend S b) _ _ _ _ _ ?_ ?_ hSlots
                  · exact hI.chalLen.2.1
                  · exact hI.chalLen.2.2
                exact ⟨le_trans hI.chalLen.1 hB1568, Nat.zero_le _, hSlB.1, hSlB.2, fun hh =>
                  ⟨hI.chalLen.1, by
                    refine mem_gsupp_genChalSlotsC_honest (hEncHon hh) (activeMSend S b) _ _ _ _ _ ?_ hSlots
                    exact (hH hh).chalCt rfl⟩⟩
              · exact hNormal hKem
        have hEq := mem_gsupp_pure hret; subst hEq
        dsimp only [Expr.eval, mkState, ActiveProgs.rBundle, ActiveProgs.peIk, ActiveProgs.stKeys,
          ActiveProgs.stSess, ActiveProgs.stReplay, ActiveProgs.stCtrl, ActiveProgs.stCtrs,
          ActiveProgs.stPrins, ActiveProgs.stSpks, ActiveProgs.stOpks, ActiveProgs.stAdv,
          ActiveProgs.stInitSess, ActiveProgs.stRespSess, ActiveProgs.stUsedOpk,
          ActiveProgs.stUsedNoOpk, ActiveProgs.stSeenTriples, ActiveProgs.stSecb,
          ActiveProgs.stBStar, ActiveProgs.stSStar, ActiveProgs.stChalIn, ActiveProgs.stOnCnt,
          ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt, ActiveProgs.stRecvCnt,
          ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.hv, ActiveProgs.HExt.wk,
          envGet_zero, envGet_succ, eFinVal, ActiveProgs.eU32OfNat, pqOp, pqAtomicOps,
          _root_.ReductionDsl.AtomicPureOp.eval]
        obtain ⟨hPqPkB, hPqSkB, hSlLen, hSlWf, hKemHon⟩ := hKemOK
        refine ⟨⟨⟨hUWf.2.2.1, hSpkPkB.1, hSpkSigB.1, rfl, hPqPkB, hPqSigB.1⟩,
          fun hh => by
            dsimp only [HndlRespHonest]
            exact ⟨by rw [(hH hh).prinsIk32 uPair hUMem], by rw [hSpkPkB.2 hh],
              by rw [hSpkSigB.2 hh], rfl, (hKemHon hh).1, by rw [hPqSigB.2 hh]⟩⟩,
          { onLe := Nat.succ_le_of_lt hOn,
            spkLe := Nat.succ_le_of_lt hSpkLt,
            sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
            bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
            prinsLen := hI.prinsLen,
            spksLen := Nat.succ_le_succ hI.spksLen,
            opksLen := hI.opksLen,
            advLen := le_trans hI.advLen (Nat.le_succ _), initLen := hI.initLen,
            respLen := hI.respLen, uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
            seenLen := hI.seenLen, prfLen := hI.prfLen,
            dhSum := by
              have := hI.dhSum
              dsimp only [vPrins, vSpks, vOpks, vInitSess, vOnCnt] at this ⊢
              simp only [List.length_cons]; omega,
            sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
            prinsWf := hI.prinsWf,
            spksWf := fun e he => by
              rcases List.mem_cons.mp he with rfl | hOld
              · exact ⟨hq.1, hq.2, le_of_lt hSpkLt, hSpkSkL, hSpkPkB.1, hSpkP8B.1,
                  hPqSkB, hPqPkB, hSlLen, hSlWf⟩
              · exact hI.spksWf e hOld,
            opksWf := hI.opksWf, advWf := hI.advWf, initWf := hI.initWf, respWf := hI.respWf,
            uOpkWf := hI.uOpkWf, uNoOpkWf := hI.uNoOpkWf, seenWf := hI.seenWf, prfWf := hI.prfWf },
          fun hh =>
            let hH0 := hH hh
            { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32,
              spksCt := fun e he sl hsl => by
                rcases List.mem_cons.mp he with rfl | hOld
                · exact (hKemHon hh).2 sl hsl
                · exact hH0.spksCt e hOld sl hsl,
              initDk32 := hH0.initDk32, respDk32 := hH0.respDk32, prfDk32 := hH0.prfDk32 }⟩

private theorem testSessionArm_inv
    {sid : (sidT S).denote} {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (testSessionArm S b) (.cons sid (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  simp only [caseOptV, wireEval] at hv
  obtain ⟨hI, hH⟩ := hSt
  cases hFI : (Expr.findB (activeMSend S b) (ActiveProgs.stInitSess (ActiveProgs.hv (.succ .zero : Var [sidT S, hndlStateT S, keyIndQT S] (hndlStateT S))))
      (ActiveProgs.eSidEq S (ActiveProgs.isSid (.var .zero)) (ActiveProgs.wkE (ActiveProgs.hv (.zero : Var [sidT S, hndlStateT S, keyIndQT S] (sidT S)))))).eval
      (.cons sid (.cons st (.cons qRaw .nil))) with
  | none =>
      rw [hFI] at hv
      cases hFR : (Expr.findB (activeMRecv S b) (ActiveProgs.stRespSess (ActiveProgs.hv (.succ .zero : Var [sidT S, hndlStateT S, keyIndQT S] (hndlStateT S))))
          (ActiveProgs.eSidEq S (ActiveProgs.rsSid (.var .zero)) (ActiveProgs.wkE (ActiveProgs.hv (.zero : Var [sidT S, hndlStateT S, keyIndQT S] (sidT S)))))).eval
          (.cons sid (.cons st (.cons qRaw .nil))) with
      | none =>
          rw [hFR] at hv
          have hEq := mem_gsupp_pure hv; subst hEq
          exact ⟨respOK_none, stateOK_incOn ⟨hI, hH⟩ hOn⟩
      | some r =>
          rw [hFR] at hv
          have hrMem : r ∈ vRespSess st := mem_of_findB_some hFR
          have hrWf := hI.respWf r hrMem
          dsimp only [wireEval] at hv
          rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
          · have hEq := mem_gsupp_pure hv; subst hEq
            dsimp only [Expr.eval, mkState, ActiveProgs.rDrKey, ActiveProgs.rsDkReal,
              ActiveProgs.rsDkRand, ActiveProgs.stKeys, ActiveProgs.stSess, ActiveProgs.stReplay,
              ActiveProgs.stCtrl, ActiveProgs.stCtrs, ActiveProgs.stPrins, ActiveProgs.stSpks,
              ActiveProgs.stOpks, ActiveProgs.stAdv, ActiveProgs.stInitSess, ActiveProgs.stRespSess,
              ActiveProgs.stUsedOpk, ActiveProgs.stUsedNoOpk, ActiveProgs.stSeenTriples,
              ActiveProgs.stSecb, ActiveProgs.stBStar, ActiveProgs.stSStar, ActiveProgs.stChalIn,
              ActiveProgs.stOnCnt, ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt,
              ActiveProgs.stRecvCnt, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
              ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
            refine ⟨⟨by dsimp only [HndlRespInv]; exact ite_bool_intro hrWf.2.1 hrWf.2.2,
              fun hh => by
                have hHr := (hH hh).respDk32 r hrMem
                dsimp only [HndlRespHonest]; exact ite_bool_intro hHr.1 hHr.2⟩,
              { onLe := Nat.succ_le_of_lt hOn,
                spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
                bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
                prinsLen := hI.prinsLen, spksLen := hI.spksLen, opksLen := hI.opksLen,
                advLen := le_trans hI.advLen (Nat.le_succ _), initLen := hI.initLen,
                respLen := le_trans (by dsimp only [vRespSess]; rw [List.length_map]; exact length_take_le_self _ _) hI.respLen,
                uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
                seenLen := hI.seenLen, prfLen := hI.prfLen,
                dhSum := le_trans hI.dhSum (Nat.le_succ _),
                sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
                prinsWf := hI.prinsWf, spksWf := hI.spksWf, opksWf := hI.opksWf,
                advWf := hI.advWf, initWf := hI.initWf,
                respWf := fun e he => by
                  dsimp only [vRespSess] at he
                  rcases List.mem_map.mp he with ⟨e0, he0, hEq⟩
                  have h0 := hI.respWf e0 (List.mem_of_mem_take he0)
                  rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
                uOpkWf := hI.uOpkWf, uNoOpkWf := hI.uNoOpkWf, seenWf := hI.seenWf, prfWf := hI.prfWf },
              fun hh =>
                let hH0 := hH hh
                { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32, spksCt := hH0.spksCt,
                  initDk32 := hH0.initDk32,
                  respDk32 := fun e he => by
                    dsimp only [vRespSess] at he
                    rcases List.mem_map.mp he with ⟨e0, he0, hEq⟩
                    have h0 := hH0.respDk32 e0 (List.mem_of_mem_take he0)
                    rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
                  prfDk32 := hH0.prfDk32 }⟩
          · have hEq := mem_gsupp_pure hv; subst hEq
            exact ⟨respOK_none, stateOK_incOn ⟨hI, hH⟩ hOn⟩
  | some e =>
      rw [hFI] at hv
      have heMem : e ∈ vInitSess st := mem_of_findB_some hFI
      have heWf := hI.initWf e heMem
      dsimp only [wireEval] at hv
      rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
      · have hEq := mem_gsupp_pure hv; subst hEq
        dsimp only [Expr.eval, mkState, ActiveProgs.rDrKey, ActiveProgs.isDkReal,
          ActiveProgs.isDkRand, ActiveProgs.stKeys, ActiveProgs.stSess, ActiveProgs.stReplay,
          ActiveProgs.stCtrl, ActiveProgs.stCtrs, ActiveProgs.stPrins, ActiveProgs.stSpks,
          ActiveProgs.stOpks, ActiveProgs.stAdv, ActiveProgs.stInitSess, ActiveProgs.stRespSess,
          ActiveProgs.stUsedOpk, ActiveProgs.stUsedNoOpk, ActiveProgs.stSeenTriples,
          ActiveProgs.stSecb, ActiveProgs.stBStar, ActiveProgs.stSStar, ActiveProgs.stChalIn,
          ActiveProgs.stOnCnt, ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt, ActiveProgs.stRecvCnt,
          ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.hv, ActiveProgs.HExt.wk,
          envGet_zero, envGet_succ]
        refine ⟨⟨by dsimp only [HndlRespInv]; exact ite_bool_intro heWf.2.2.1 heWf.2.2.2,
          fun hh => by
            have hHe := (hH hh).initDk32 e heMem
            dsimp only [HndlRespHonest]; exact ite_bool_intro hHe.1 hHe.2⟩,
          { onLe := Nat.succ_le_of_lt hOn,
            spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
            bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
            prinsLen := hI.prinsLen, spksLen := hI.spksLen, opksLen := hI.opksLen,
            advLen := le_trans hI.advLen (Nat.le_succ _),
            initLen := le_trans (by dsimp only [vInitSess]; rw [List.length_map]; exact length_take_le_self _ _) hI.initLen,
            respLen := hI.respLen, uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
            seenLen := hI.seenLen, prfLen := hI.prfLen,
            dhSum := by
              have := hI.dhSum
              have hT := length_take_le_self (activeMSend S b) (vInitSess st)
              dsimp only [vPrins, vSpks, vOpks, vInitSess, vOnCnt] at hT this ⊢
              rw [List.length_map]; omega,
            sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
            prinsWf := hI.prinsWf, spksWf := hI.spksWf, opksWf := hI.opksWf,
            advWf := hI.advWf,
            initWf := fun s hs => by
              dsimp only [vInitSess] at hs
              rcases List.mem_map.mp hs with ⟨s0, hs0, hEq⟩
              have h0 := hI.initWf s0 (List.mem_of_mem_take hs0)
              rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
            respWf := hI.respWf, uOpkWf := hI.uOpkWf, uNoOpkWf := hI.uNoOpkWf,
            seenWf := hI.seenWf, prfWf := hI.prfWf },
          fun hh =>
            let hH0 := hH hh
            { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32, spksCt := hH0.spksCt,
              initDk32 := fun s hs => by
                dsimp only [vInitSess] at hs
                rcases List.mem_map.mp hs with ⟨s0, hs0, hEq⟩
                have h0 := hH0.initDk32 s0 (List.mem_of_mem_take hs0)
                rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
              respDk32 := hH0.respDk32, prfDk32 := hH0.prfDk32 }⟩
      · have hEq := mem_gsupp_pure hv; subst hEq
        exact ⟨respOK_none, stateOK_incOn ⟨hI, hH⟩ hOn⟩

private theorem roQueryArm_inv (hA : PrimAnsBounds A B isHon) (roMode : Bool)
    {sec : Bytes} {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (roQueryArm S roMode) (.cons sec (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  cases roMode with
  | false =>
      simp only [roQueryArm, Bool.false_eq_true, ↓reduceIte, wireEval] at hv
      have hEq := mem_gsupp_pure hv; subst hEq
      dsimp only [Expr.eval, ActiveProgs.rNone, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
      exact ⟨respOK_none, hSt⟩
  | true =>
      simp only [roQueryArm, ↓reduceIte, bindV, wireEval] at hv
      obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hv
      have hEq := mem_gsupp_pure hret; subst hEq
      dsimp only [Expr.eval, ActiveProgs.rDrKey, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
      have hDkB := hA.hkdfDerive96 192 _ dk (mem_gsupp_query hDk)
      exact ⟨⟨hDkB.1, hDkB.2⟩, hSt⟩

private theorem revealDhSecretsArm_inv (allowRevealDh : Bool)
    {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (revealDhSecretsArm S b allowRevealDh) (.cons () (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  cases allowRevealDh with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
      have hEq := mem_gsupp_pure hv; subst hEq
      exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
  | true =>
      simp only [↓reduceIte, wireEval] at hv
      have hEq := mem_gsupp_pure hv; subst hEq
      obtain ⟨hI, hH⟩ := hSt
      have hSum := hI.dhSum_le_activeMDh
      have hDhResp :
          ((((vPrins st).take (activeMId S b)).map fun e => e.2.1).length +
           (((vSpks st).take (activeMSpk S b)).map fun e => e.2.1.2.1).length +
           (((vOpks st).take (activeMOpk S b)).map fun e => e.2.1).length +
           (((vInitSess st).take (activeMSend S b)).map fun s => s.2.2.1).length ≤ activeMDh S b) ∧
          (∀ x ∈ ((vPrins st).take (activeMId S b)).map fun e => e.2.1, x.length = 32) ∧
          (∀ x ∈ ((vSpks st).take (activeMSpk S b)).map fun e => e.2.1.2.1, x.length = 32) ∧
          (∀ x ∈ ((vOpks st).take (activeMOpk S b)).map fun e => e.2.1, x.length = 32) ∧
          (∀ x ∈ ((vInitSess st).take (activeMSend S b)).map fun s => s.2.2.1, x.length = 32) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_map]
          have h1 := length_take_le_self (activeMId S b) (vPrins st)
          have h2 := length_take_le_self (activeMSpk S b) (vSpks st)
          have h3 := length_take_le_self (activeMOpk S b) (vOpks st)
          have h4 := length_take_le_self (activeMSend S b) (vInitSess st)
          omega
        · intro x hx; rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
          exact (hI.prinsWf e (List.mem_of_mem_take he)).2.1
        · intro x hx; rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
          exact (hI.spksWf e (List.mem_of_mem_take he)).2.2.2.1
        · intro x hx; rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
          exact (hI.opksWf e (List.mem_of_mem_take he)).2.2.2.1
        · intro x hx; rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
          exact (hI.initWf s (List.mem_of_mem_take hs)).2.1
      exact ⟨⟨hDhResp, fun _ => hDhResp⟩, stateOK_incOn ⟨hI, hH⟩ hOn⟩

private theorem revealSessionKeyArm_inv
    {sid : (sidT S).denote} {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (revealSessionKeyArm S b) (.cons sid (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  simp only [caseOptV, wireEval] at hv
  obtain ⟨hI, hH⟩ := hSt
  cases hFI : (Expr.findB (activeMSend S b) (ActiveProgs.stInitSess (ActiveProgs.hv (.succ .zero : Var [sidT S, hndlStateT S, keyIndQT S] (hndlStateT S))))
      (ActiveProgs.eSidEq S (ActiveProgs.isSid (.var .zero)) (ActiveProgs.wkE (ActiveProgs.hv (.zero : Var [sidT S, hndlStateT S, keyIndQT S] (sidT S)))))).eval
      (.cons sid (.cons st (.cons qRaw .nil))) with
  | none =>
      rw [hFI] at hv
      cases hFR : (Expr.findB (activeMRecv S b) (ActiveProgs.stRespSess (ActiveProgs.hv (.succ .zero : Var [sidT S, hndlStateT S, keyIndQT S] (hndlStateT S))))
          (ActiveProgs.eSidEq S (ActiveProgs.rsSid (.var .zero)) (ActiveProgs.wkE (ActiveProgs.hv (.zero : Var [sidT S, hndlStateT S, keyIndQT S] (sidT S)))))).eval
          (.cons sid (.cons st (.cons qRaw .nil))) with
      | none =>
          rw [hFR] at hv
          have hEq := mem_gsupp_pure hv; subst hEq
          exact ⟨respOK_none, stateOK_incOn ⟨hI, hH⟩ hOn⟩
      | some r =>
          rw [hFR] at hv
          have hrMem : r ∈ vRespSess st := mem_of_findB_some hFR
          have hrWf := hI.respWf r hrMem
          dsimp only [wireEval] at hv
          rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
          · have hEq := mem_gsupp_pure hv; subst hEq
            exact ⟨respOK_none, stateOK_incOn ⟨hI, hH⟩ hOn⟩
          · have hEq := mem_gsupp_pure hv; subst hEq
            dsimp only [Expr.eval, mkState, ActiveProgs.rDrKey, ActiveProgs.rsDkReal,
              ActiveProgs.stKeys, ActiveProgs.stSess, ActiveProgs.stReplay, ActiveProgs.stCtrl,
              ActiveProgs.stCtrs, ActiveProgs.stPrins, ActiveProgs.stSpks, ActiveProgs.stOpks,
              ActiveProgs.stAdv, ActiveProgs.stInitSess, ActiveProgs.stRespSess,
              ActiveProgs.stUsedOpk, ActiveProgs.stUsedNoOpk, ActiveProgs.stSeenTriples,
              ActiveProgs.stSecb, ActiveProgs.stBStar, ActiveProgs.stSStar, ActiveProgs.stChalIn,
              ActiveProgs.stOnCnt, ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt,
              ActiveProgs.stRecvCnt, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
              ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
            refine ⟨⟨hrWf.2.1, fun hh => ((hH hh).respDk32 r hrMem).1⟩,
              { onLe := Nat.succ_le_of_lt hOn,
                spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
                bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
                prinsLen := hI.prinsLen, spksLen := hI.spksLen, opksLen := hI.opksLen,
                advLen := le_trans hI.advLen (Nat.le_succ _), initLen := hI.initLen,
                respLen := le_trans (by dsimp only [vRespSess]; rw [List.length_map]; exact length_take_le_self _ _) hI.respLen,
                uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
                seenLen := hI.seenLen, prfLen := hI.prfLen,
                dhSum := le_trans hI.dhSum (Nat.le_succ _),
                sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
                prinsWf := hI.prinsWf, spksWf := hI.spksWf, opksWf := hI.opksWf,
                advWf := hI.advWf, initWf := hI.initWf,
                respWf := fun e he => by
                  dsimp only [vRespSess] at he
                  rcases List.mem_map.mp he with ⟨e0, he0, hEq⟩
                  have h0 := hI.respWf e0 (List.mem_of_mem_take he0)
                  rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
                uOpkWf := hI.uOpkWf, uNoOpkWf := hI.uNoOpkWf, seenWf := hI.seenWf, prfWf := hI.prfWf },
              fun hh =>
                let hH0 := hH hh
                { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32, spksCt := hH0.spksCt,
                  initDk32 := hH0.initDk32,
                  respDk32 := fun e he => by
                    dsimp only [vRespSess] at he
                    rcases List.mem_map.mp he with ⟨e0, he0, hEq⟩
                    have h0 := hH0.respDk32 e0 (List.mem_of_mem_take he0)
                    rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
                  prfDk32 := hH0.prfDk32 }⟩
  | some e =>
      rw [hFI] at hv
      have heMem : e ∈ vInitSess st := mem_of_findB_some hFI
      have heWf := hI.initWf e heMem
      dsimp only [wireEval] at hv
      rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
      · have hEq := mem_gsupp_pure hv; subst hEq
        exact ⟨respOK_none, stateOK_incOn ⟨hI, hH⟩ hOn⟩
      · have hEq := mem_gsupp_pure hv; subst hEq
        dsimp only [Expr.eval, mkState, ActiveProgs.rDrKey, ActiveProgs.isDkReal,
          ActiveProgs.stKeys, ActiveProgs.stSess, ActiveProgs.stReplay, ActiveProgs.stCtrl,
          ActiveProgs.stCtrs, ActiveProgs.stPrins, ActiveProgs.stSpks, ActiveProgs.stOpks,
          ActiveProgs.stAdv, ActiveProgs.stInitSess, ActiveProgs.stRespSess,
          ActiveProgs.stUsedOpk, ActiveProgs.stUsedNoOpk, ActiveProgs.stSeenTriples,
          ActiveProgs.stSecb, ActiveProgs.stBStar, ActiveProgs.stSStar, ActiveProgs.stChalIn,
          ActiveProgs.stOnCnt, ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt, ActiveProgs.stRecvCnt,
          ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.hv, ActiveProgs.HExt.wk,
          envGet_zero, envGet_succ]
        refine ⟨⟨heWf.2.2.1, fun hh => ((hH hh).initDk32 e heMem).1⟩,
          { onLe := Nat.succ_le_of_lt hOn,
            spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
            bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
            prinsLen := hI.prinsLen, spksLen := hI.spksLen, opksLen := hI.opksLen,
            advLen := le_trans hI.advLen (Nat.le_succ _),
            initLen := le_trans (by dsimp only [vInitSess]; rw [List.length_map]; exact length_take_le_self _ _) hI.initLen,
            respLen := hI.respLen, uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
            seenLen := hI.seenLen, prfLen := hI.prfLen,
            dhSum := by
              have := hI.dhSum
              have hT := length_take_le_self (activeMSend S b) (vInitSess st)
              dsimp only [vPrins, vSpks, vOpks, vInitSess, vOnCnt] at hT this ⊢
              rw [List.length_map]; omega,
            sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
            prinsWf := hI.prinsWf, spksWf := hI.spksWf, opksWf := hI.opksWf,
            advWf := hI.advWf,
            initWf := fun s hs => by
              dsimp only [vInitSess] at hs
              rcases List.mem_map.mp hs with ⟨s0, hs0, hEq⟩
              have h0 := hI.initWf s0 (List.mem_of_mem_take hs0)
              rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
            respWf := hI.respWf, uOpkWf := hI.uOpkWf, uNoOpkWf := hI.uNoOpkWf,
            seenWf := hI.seenWf, prfWf := hI.prfWf },
          fun hh =>
            let hH0 := hH hh
            { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32, spksCt := hH0.spksCt,
              initDk32 := fun s hs => by
                dsimp only [vInitSess] at hs
                rcases List.mem_map.mp hs with ⟨s0, hs0, hEq⟩
                have h0 := hH0.initDk32 s0 (List.mem_of_mem_take hs0)
                rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
              respDk32 := hH0.respDk32, prfDk32 := hH0.prfDk32 }⟩

private theorem registerKeyArm_inv (hA : PrimAnsBounds A B isHon)
    {sk : Bytes} {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (registerKeyArm S b) (.cons sk (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  simp only [wireEval] at hv
  rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
  · obtain ⟨pk, hPk, hv⟩ := mem_gsupp_bind hv
    obtain ⟨p8, hP8, hret⟩ := mem_gsupp_bind hv
    have hEq := mem_gsupp_pure hret; subst hEq
    dsimp only [Expr.eval, mkState, ActiveProgs.rPk, ActiveProgs.stKeys, ActiveProgs.stSess,
      ActiveProgs.stReplay, ActiveProgs.stCtrl, ActiveProgs.stCtrs, ActiveProgs.stPrins,
      ActiveProgs.stSpks, ActiveProgs.stOpks, ActiveProgs.stAdv, ActiveProgs.stInitSess,
      ActiveProgs.stRespSess, ActiveProgs.stUsedOpk, ActiveProgs.stUsedNoOpk,
      ActiveProgs.stSeenTriples, ActiveProgs.stSecb, ActiveProgs.stBStar, ActiveProgs.stSStar,
      ActiveProgs.stChalIn, ActiveProgs.stOnCnt, ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt,
      ActiveProgs.stRecvCnt, ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.hv,
      ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
    have hPkB := hA.x25519Base _ pk (mem_gsupp_query hPk)
    have hP8B := hA.pow8 _ p8 (mem_gsupp_query hP8)
    obtain ⟨hI, hH⟩ := hSt
    refine ⟨⟨hPkB.1, fun hh => by dsimp only [HndlRespHonest]; rw [hPkB.2 hh]⟩,
      { onLe := Nat.succ_le_of_lt hOn,
        spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
        bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
        prinsLen := hI.prinsLen, spksLen := hI.spksLen, opksLen := hI.opksLen,
        advLen := Nat.succ_le_succ hI.advLen, initLen := hI.initLen,
        respLen := hI.respLen, uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
        seenLen := hI.seenLen, prfLen := hI.prfLen,
        dhSum := le_trans hI.dhSum (Nat.le_succ _),
        sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
        prinsWf := hI.prinsWf, spksWf := hI.spksWf, opksWf := hI.opksWf,
        advWf := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hOld
          · exact hP8B.1
          · exact hI.advWf p hOld,
        initWf := hI.initWf, respWf := hI.respWf, uOpkWf := hI.uOpkWf,
        uNoOpkWf := hI.uNoOpkWf, seenWf := hI.seenWf, prfWf := hI.prfWf },
      fun hh =>
        let hH0 := hH hh
        { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32, spksCt := hH0.spksCt,
          initDk32 := hH0.initDk32, respDk32 := hH0.respDk32, prfDk32 := hH0.prfDk32 }⟩
  · have hEq := mem_gsupp_pure hv; subst hEq
    exact ⟨respOK_none, stateOK_incOn hSt hOn⟩

private theorem revealSpkSkArm_inv
    {q : (Ty.prod (FinT S.N_id) (FinT S.N_recv)).denote}
    {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st) (hB32 : 32 ≤ B)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (revealSpkSkArm S b) (.cons q (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  simp only [caseOptV, wireEval] at hv
  cases hF : (Expr.findB (activeMSpk S b) (ActiveProgs.stSpks (ActiveProgs.hv (.succ .zero : Var [Ty.prod (FinT S.N_id) (FinT S.N_recv), hndlStateT S, keyIndQT S] (hndlStateT S))))
      (ActiveProgs.eNat2Eq (.fst (.var .zero))
        (ActiveProgs.wkE (.pair (eFinVal (.fst (ActiveProgs.hv (.zero : Var [Ty.prod (FinT S.N_id) (FinT S.N_recv), hndlStateT S, keyIndQT S] (Ty.prod (FinT S.N_id) (FinT S.N_recv))))))
          (eFinVal (.snd (ActiveProgs.hv (.zero : Var [Ty.prod (FinT S.N_id) (FinT S.N_recv), hndlStateT S, keyIndQT S] (Ty.prod (FinT S.N_id) (FinT S.N_recv)))))))))).eval
      (.cons q (.cons st (.cons qRaw .nil))) with
  | none =>
      rw [hF] at hv
      have hEq := mem_gsupp_pure hv; subst hEq
      exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
  | some hit =>
      rw [hF] at hv
      have hHitMem : hit ∈ vSpks st := mem_of_findB_some hF
      have hEq := mem_gsupp_pure hv; subst hEq
      dsimp only [Expr.eval, mkState, ActiveProgs.rSpkSk, ActiveProgs.seSpkSk, ActiveProgs.stKeys,
        ActiveProgs.stSess, ActiveProgs.stReplay, ActiveProgs.stCtrl, ActiveProgs.stCtrs,
        ActiveProgs.stPrins, ActiveProgs.stSpks, ActiveProgs.stOpks, ActiveProgs.stAdv,
        ActiveProgs.stInitSess, ActiveProgs.stRespSess, ActiveProgs.stUsedOpk,
        ActiveProgs.stUsedNoOpk, ActiveProgs.stSeenTriples, ActiveProgs.stSecb,
        ActiveProgs.stBStar, ActiveProgs.stSStar, ActiveProgs.stChalIn, ActiveProgs.stOnCnt,
        ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt, ActiveProgs.stRecvCnt,
        ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.hv, ActiveProgs.HExt.wk,
        envGet_zero, envGet_succ]
      obtain ⟨hI, hH⟩ := hSt
      have hHitWf := hI.spksWf hit hHitMem
      refine ⟨⟨by dsimp only [HndlRespInv]; omega, fun _ => by dsimp only [HndlRespHonest]; omega⟩,
        { onLe := Nat.succ_le_of_lt hOn,
          spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe, remLe := hI.remLe,
          bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
          prinsLen := hI.prinsLen,
          spksLen := le_trans (by dsimp only [vSpks]; rw [List.length_map]; exact length_take_le_self _ _) hI.spksLen,
          opksLen := hI.opksLen,
          advLen := le_trans hI.advLen (Nat.le_succ _), initLen := hI.initLen,
          respLen := hI.respLen, uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
          seenLen := hI.seenLen, prfLen := hI.prfLen,
          dhSum := by
            have := hI.dhSum
            have hT := length_take_le_self (activeMSpk S b) (vSpks st)
            dsimp only [vPrins, vSpks, vOpks, vInitSess, vOnCnt] at hT this ⊢
            rw [List.length_map]; omega,
          sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
          prinsWf := hI.prinsWf,
          spksWf := fun e he => by
            dsimp only [vSpks] at he
            rcases List.mem_map.mp he with ⟨e0, he0, hEq⟩
            have h0 := hI.spksWf e0 (List.mem_of_mem_take he0)
            rcases of_ite_eq hEq with rfl | rfl <;> exact h0,
          opksWf := hI.opksWf, advWf := hI.advWf, initWf := hI.initWf, respWf := hI.respWf,
          uOpkWf := hI.uOpkWf, uNoOpkWf := hI.uNoOpkWf, seenWf := hI.seenWf, prfWf := hI.prfWf },
        fun hh =>
          let hH0 := hH hh
          { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32,
            spksCt := fun e he sl hsl => by
              dsimp only [vSpks] at he
              rcases List.mem_map.mp he with ⟨e0, he0, hEq⟩
              have h0 := hH0.spksCt e0 (List.mem_of_mem_take he0)
              rcases of_ite_eq hEq with rfl | rfl <;> exact h0 sl hsl,
            initDk32 := hH0.initDk32, respDk32 := hH0.respDk32, prfDk32 := hH0.prfDk32 }⟩

/-- Generic postcondition contract for an `initiateCoreC` KDF plug (`kemCcaInitPlug` / `hkdfPrfInitPlug`). -/
private def InitPlugPost (S : Setup) (b : QueryBudget) (maxChal B : ℕ) (isHon : Bool)
    (st : (hndlStateT S).denote)
    (res? : Option (Bytes × (drKeyT : Ty pqAtomicSig).denote × ℕ × List prfCacheEntryT.denote)) : Prop :=
  match res? with
  | none => True
  | some (ct, dk, rem', cache') =>
      ct.length ≤ B ∧ DrKeyLenLe B dk ∧ rem' ≤ maxChal ∧
      cache'.length ≤ (vSendCnt st + 1) + vRecvCnt st ∧
      (∀ e ∈ cache',
        e.1.1 ≤ activeMSpk S b ∧ e.1.2 ≤ activeMSend S b ∧
        e.2.1.1.length ≤ B ∧ e.2.1.2.1.length ≤ B ∧ e.2.1.2.2.1.length ≤ B ∧
        (∀ x, e.2.1.2.2.2 = some x → x.length ≤ B) ∧ DrKeyLenLe B e.2.2) ∧
      (isHon = true → ct.length ≤ kyberCtLen ∧ DrKeyLenLe 32 dk ∧
        ∀ e ∈ cache', DrKeyLenLe 32 e.2.2)

set_option maxHeartbeats 800000 in
private theorem initiateCoreC_inv (hA : PrimAnsBounds A B isHon) (isOpk : Bool) {qT : Ty pqAtomicSig}
    {mkSid : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S)}
    {getU : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id)}
    {getBu : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ bundleT}
    {kdfPlug :
      ∀ {Δ : List (Ty pqAtomicSig)},
        (st : Var Δ (hndlStateT S)) → (bu : Var Δ bundleT) →
        (dh1 dh2 dh3 : Var Δ (PB 32)) → (dh4? : Var Δ (.opt (PB 32))) →
        Comp pqAtomicOps (pqAuthChalIface C) Δ
          (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT)))))}
    {q : qT.denote} {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    (hPlug : ∀ {Δ : List (Ty pqAtomicSig)} (stv : Var Δ (hndlStateT S)) (buv : Var Δ bundleT)
      (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ)
      (res? : Option (Bytes × (drKeyT : Ty pqAtomicSig).denote × ℕ × List prfCacheEntryT.denote)),
      res? ∈ gsupp (pqAuthChalIface C) A (wireEval (kdfPlug stv buv d1 d2 d3 d4?) ρ) →
      ρ.get stv = st → (ρ.get d1).length ≤ B → (ρ.get d2).length ≤ B → (ρ.get d3).length ≤ B →
      (∀ x, ρ.get d4? = some x → x.length ≤ B) →
      InitPlugPost S b maxChal B isHon st res?)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (initiateCoreC S b isOpk mkSid getU getBu kdfPlug)
        (.cons q (.cons st (.cons qRaw .nil))))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  have hB1568 : kyberPkLen ≤ B := le_trans (by decide : kyberPkLen ≤ 3168) hA.b3168
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  simp only [letV, wireEval] at hv
  obtain ⟨sid, hSid, hv⟩ := mem_gsupp_bind hv
  have hSidEq := mem_gsupp_pure hSid; subst hSidEq
  obtain ⟨bu, hBu, hv⟩ := mem_gsupp_bind hv
  have hBuEq := mem_gsupp_pure hBu
  rcases mem_gsupp_ite hv with ⟨hPre, hv⟩ | ⟨_, hv⟩
  · have hPre' : bu.2.2.2.2.2.2.1.length = kyberPkLen ∧ vSendCnt st < activeMSend S b := by
      rw [expr_eval_and, Bool.and_eq_true] at hPre
      have hRest := hPre.2
      rw [expr_eval_and, Bool.and_eq_true] at hRest
      have hLen := hRest.1
      have hCnt := hRest.2
      rw [expr_eval_and, Bool.and_eq_true] at hCnt
      have hSend := hCnt.1
      simp only [Expr.eval, ActiveProgs.buIkB, ActiveProgs.buSpkB, ActiveProgs.buPqspkB,
        ActiveProgs.buOpkB?, ePbLen, pqOp, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero,
        pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.eval, Bool.and_eq_true,
        decide_eq_true_eq] at hLen
      simp only [Expr.eval, ActiveProgs.stSendCnt, ActiveProgs.stCtrs, ActiveProgs.stCtrl,
        ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ, decide_eq_true_eq] at hSend
      exact ⟨hLen.2.2.1, hSend⟩
    simp only [caseOptV, wireEval] at hv
    cases hFU : (Expr.findB (activeMId S b) _ _).eval _ with
    | none =>
        rw [hFU] at hv
        have hEq := mem_gsupp_pure hv; subst hEq
        exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
    | some uPair =>
        rw [hFU] at hv; dsimp only at hv
        have hUMem : uPair ∈ vPrins st := mem_of_findB_some hFU
        obtain ⟨ikBP8, hIkP8, hv⟩ := mem_gsupp_bind hv
        obtain ⟨spkBP8, hSpkP8, hv⟩ := mem_gsupp_bind hv
        obtain ⟨opkBP8?, hOpkP8, hv⟩ := mem_gsupp_bind hv
        have hIkP8B := hA.pow8 _ ikBP8 (mem_gsupp_query hIkP8)
        have hSpkP8B := hA.pow8 _ spkBP8 (mem_gsupp_query hSpkP8)
        have hOpkP8B : ∀ x, opkBP8? = some x → x.length ≤ B := by
          dsimp only [caseOptV, wireEval, Expr.eval, ActiveProgs.buOpkB?, ActiveProgs.hv,
            ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hOpkP8
          cases hO : bu.2.2.2.2.1 with
          | none =>
              rw [hO] at hOpkP8
              have he := mem_gsupp_pure hOpkP8; subst he; intro _ hM; cases hM
          | some op =>
              rw [hO] at hOpkP8
              obtain ⟨p8, hp8, hret⟩ := mem_gsupp_bind hOpkP8
              have he := mem_gsupp_pure hret; subst he
              intro x hx; injection hx with hx'; subst hx'
              exact (hA.pow8 _ p8 (mem_gsupp_query hp8)).1
        dsimp only [wireEval] at hv
        rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
        · obtain ⟨sigPkB, -, hv⟩ := mem_gsupp_bind hv
          obtain ⟨v1, -, hv⟩ := mem_gsupp_bind hv
          obtain ⟨v2, -, hv⟩ := mem_gsupp_bind hv
          dsimp only [wireEval] at hv
          rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
          · obtain ⟨ekASk, hEkSk, hv⟩ := mem_gsupp_bind hv
            obtain ⟨ekAPk, hEkPk, hv⟩ := mem_gsupp_bind hv
            obtain ⟨dh1, hDh1, hv⟩ := mem_gsupp_bind hv
            obtain ⟨dh2, hDh2, hv⟩ := mem_gsupp_bind hv
            obtain ⟨dh3, hDh3, hv⟩ := mem_gsupp_bind hv
            obtain ⟨dh4?, hDh4, hv⟩ := mem_gsupp_bind hv
            have hEkSkL := mem_gsupp_sampBytes32 hEkSk
            have hEkPkB := hA.x25519Base _ ekAPk (mem_gsupp_query hEkPk)
            have hDh1B := hA.x25519 _ dh1 (mem_gsupp_query hDh1)
            have hDh2B := hA.x25519 _ dh2 (mem_gsupp_query hDh2)
            have hDh3B := hA.x25519 _ dh3 (mem_gsupp_query hDh3)
            have hDh4B : ∀ x, dh4? = some x → x.length ≤ B := by
              dsimp only [caseOptV, wireEval, Expr.eval, ActiveProgs.buOpkB?, ActiveProgs.hv,
                ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hDh4
              cases hO : bu.2.2.2.2.1 with
              | none =>
                  rw [hO] at hDh4
                  have he := mem_gsupp_pure hDh4; subst he; intro _ hM; cases hM
              | some op =>
                  rw [hO] at hDh4
                  obtain ⟨d4, hd4, hret⟩ := mem_gsupp_bind hDh4
                  have he := mem_gsupp_pure hret; subst he
                  intro x hx; injection hx with hx'; subst hx'
                  exact (hA.x25519 _ d4 (mem_gsupp_query hd4)).1
            obtain ⟨res?, hRes, hv⟩ := mem_gsupp_bind hv
            have hPost := hPlug _ _ _ _ _ _ _ res? hRes rfl hDh1B.1 hDh2B.1 hDh3B.1 hDh4B
            dsimp only [caseOptV, wireEval, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk,
              envGet_zero, envGet_succ] at hv
            cases res? with
            | none =>
                have hEq := mem_gsupp_pure hv; subst hEq
                exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
            | some res =>
                rcases res with ⟨kemCt, drKeyReal, remChal', prfCache'⟩
                obtain ⟨hCtB, hDkB, hRemB, hCacheLen, hCacheWf, hPlugHon⟩ := hPost
                obtain ⟨ct0, hct0, hv⟩ := mem_gsupp_bind hv
                have hctEq := mem_gsupp_pure hct0
                dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero,
                  envGet_succ] at hctEq; subst ct0
                obtain ⟨dk0, hdk0, hv⟩ := mem_gsupp_bind hv
                have hdkEq := mem_gsupp_pure hdk0
                dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero,
                  envGet_succ] at hdkEq; subst dk0
                obtain ⟨rc0, hrc0, hv⟩ := mem_gsupp_bind hv
                have hrcEq := mem_gsupp_pure hrc0
                dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero,
                  envGet_succ] at hrcEq; subst rc0
                obtain ⟨pc0, hpc0, hv⟩ := mem_gsupp_bind hv
                have hpcEq := mem_gsupp_pure hpc0
                dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero,
                  envGet_succ] at hpcEq; subst pc0
                obtain ⟨pKeys, hpKeys, hv⟩ := mem_gsupp_bind hv
                have hpKeysEq := mem_gsupp_pure hpKeys
                dsimp only [Expr.eval, ActiveProgs.peIkP8, ActiveProgs.buPqspkB, ActiveProgs.hv,
                  ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hpKeysEq
                obtain ⟨drKeyRand, hDkRand, hv⟩ := mem_gsupp_bind hv
                obtain ⟨fresh, -, hv⟩ := mem_gsupp_bind hv
                obtain ⟨prov, -, hret⟩ := mem_gsupp_bind hv
                have hEq := mem_gsupp_pure hret
                rw [hEq]
                obtain ⟨hI, hH⟩ := hSt
                have hUWf := hI.prinsWf uPair hUMem
                have hDkRandB : DrKeyLenLe B drKeyRand ∧ (isHon = true → DrKeyLenLe 32 drKeyRand) := by
                  dsimp only [caseOptV, wireEval] at hDkRand
                  cases hFR : (Expr.findB (activeMRecv S b) _ _).eval _ with
                  | none =>
                      rw [hFR] at hDkRand; dsimp only at hDkRand
                      have h32 := mem_gsupp_sampDRKey96 hDkRand
                      exact ⟨drKeyLenLe_mono hB32 h32, fun _ => h32⟩
                  | some rHit =>
                      rw [hFR] at hDkRand; dsimp only at hDkRand
                      have hrMem : rHit ∈ vRespSess st := mem_of_findB_some hFR
                      have he := mem_gsupp_pure hDkRand
                      dsimp only [Expr.eval, ActiveProgs.rsDkRand, ActiveProgs.hv,
                        ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at he; subst he
                      exact ⟨(hI.respWf rHit hrMem).2.2, fun hh => ((hH hh).respDk32 rHit hrMem).2⟩
                have hPkLen : PartnerKeysLenLe B pKeys := by
                  rw [hpKeysEq]
                  exact ⟨hUWf.2.2.2, hIkP8B.1, hSpkP8B.1, hOpkP8B, hEkPkB.1, by dsimp only; omega, hCtB⟩
                refine ⟨?_, ?_⟩
                · rw [Expr.eval]; dsimp only
                  rw [Expr.eval]
                  cases (ActiveProgs.eFindHonestPrin (activeMId S b) _ _).eval _ with
                  | none =>
                      dsimp only [Expr.eval, ActiveProgs.rInitUnfresh, ActiveProgs.peIk,
                        ActiveProgs.buSpkId, ActiveProgs.buOpkB?, ActiveProgs.buPqspkId,
                        ActiveProgs.hv, ActiveProgs.HExt.wk]
                      simp only [envGet_zero, envGet_succ]
                      exact ⟨⟨hDkB, hUWf.2.2.1, hEkPkB.1, hCtB⟩, fun hh =>
                        ⟨(hPlugHon hh).2.1, by rw [(hH hh).prinsIk32 uPair hUMem],
                          by rw [hEkPkB.2 hh], (hPlugHon hh).1⟩⟩
                  | some x =>
                      dsimp only [Expr.eval, ActiveProgs.rHdr, ActiveProgs.wkE,
                        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, ActiveProgs.peIk,
                        ActiveProgs.buSpkId, ActiveProgs.buOpkB?, ActiveProgs.buPqspkId,
                        ActiveProgs.hv, ActiveProgs.HExt.wk]
                      simp only [envGet_zero, envGet_succ]
                      exact ⟨⟨hUWf.2.2.1, hEkPkB.1, hCtB⟩, fun hh =>
                        ⟨by rw [(hH hh).prinsIk32 uPair hUMem], by rw [hEkPkB.2 hh],
                          (hPlugHon hh).1⟩⟩
                · rw [Expr.eval]; dsimp only
                  dsimp only [Expr.eval, mkState, ActiveProgs.stKeys, ActiveProgs.stSess,
                    ActiveProgs.stReplay, ActiveProgs.stCtrl, ActiveProgs.stCtrs,
                    ActiveProgs.stPrins, ActiveProgs.stSpks, ActiveProgs.stOpks, ActiveProgs.stAdv,
                    ActiveProgs.stInitSess, ActiveProgs.stRespSess, ActiveProgs.stUsedOpk,
                    ActiveProgs.stUsedNoOpk, ActiveProgs.stSeenTriples, ActiveProgs.stSecb,
                    ActiveProgs.stBStar, ActiveProgs.stSStar, ActiveProgs.stChalIn,
                    ActiveProgs.stOnCnt, ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt,
                    ActiveProgs.stRecvCnt, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
                    ActiveProgs.hv, ActiveProgs.HExt.wk]
                  simp only [envGet_zero, envGet_succ]
                  refine ⟨{
                    onLe := Nat.succ_le_of_lt hOn,
                    spkLe := hI.spkLe,
                    sendLe := Nat.succ_le_of_lt hPre'.2,
                    recvLe := hI.recvLe, remLe := hRemB,
                    bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
                    prinsLen := hI.prinsLen, spksLen := hI.spksLen, opksLen := hI.opksLen,
                    advLen := le_trans hI.advLen (Nat.le_succ _),
                    initLen := Nat.succ_le_succ hI.initLen,
                    respLen := hI.respLen, uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
                    seenLen := hI.seenLen, prfLen := hCacheLen,
                    dhSum := by
                      have := hI.dhSum
                      dsimp only [vPrins, vSpks, vOpks, vInitSess, vOnCnt] at this ⊢
                      simp only [List.length_cons]; omega,
                    sessSum := Nat.add_right_comm (vSendCnt st) 1 (vRecvCnt st) ▸
                      Nat.succ_le_succ hI.sessSum,
                    chalLen := hI.chalLen,
                    prinsWf := hI.prinsWf, spksWf := hI.spksWf, opksWf := hI.opksWf,
                    advWf := hI.advWf,
                    initWf := fun s hs => by
                      rcases List.mem_cons.mp hs with rfl | hOld
                      · exact ⟨hPkLen, hEkSkL, hDkB, hDkRandB.1⟩
                      · exact hI.initWf s hOld,
                    respWf := hI.respWf, uOpkWf := hI.uOpkWf, uNoOpkWf := hI.uNoOpkWf,
                    seenWf := hI.seenWf, prfWf := hCacheWf },
                  fun hh =>
                    let hH0 := hH hh
                    let hPH := hPlugHon hh
                    { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32, spksCt := hH0.spksCt,
                      initDk32 := fun s hs => by
                        rcases List.mem_cons.mp hs with rfl | hOld
                        · exact ⟨hPH.2.1, hDkRandB.2 hh⟩
                        · exact hH0.initDk32 s hOld,
                      respDk32 := hH0.respDk32, prfDk32 := hPH.2.2 }⟩
          · have hEq := mem_gsupp_pure hv; subst hEq
            exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
        · have hEq := mem_gsupp_pure hv; subst hEq
          exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
  · have hEq := mem_gsupp_pure hv; subst hEq
    exact ⟨respOK_none, stateOK_incOn hSt hOn⟩

/-- Generic postcondition contract for an `acceptCoreC` decapsulation+KDF plug
(`kemCcaDecPlug` / `hkdfPrfDecPlug`). -/
private def DecPlugPost (S : Setup) (b : QueryBudget) (maxChal B : ℕ) (isHon : Bool)
    (st : (hndlStateT S).denote)
    (res : Option (drKeyT : Ty pqAtomicSig).denote × ℕ × List prfCacheEntryT.denote) : Prop :=
  res.2.1 ≤ maxChal ∧
  (res.1 = none → res.2.2 = vPrfCache st) ∧
  res.2.2.length ≤ vSendCnt st + (vRecvCnt st + 1) ∧
  (∀ e ∈ res.2.2,
    e.1.1 ≤ activeMSpk S b ∧ e.1.2 ≤ activeMSend S b ∧
    e.2.1.1.length ≤ B ∧ e.2.1.2.1.length ≤ B ∧ e.2.1.2.2.1.length ≤ B ∧
    (∀ x, e.2.1.2.2.2 = some x → x.length ≤ B) ∧ DrKeyLenLe B e.2.2) ∧
  (∀ dk, res.1 = some dk → DrKeyLenLe B dk) ∧
  (isHon = true → (∀ dk, res.1 = some dk → DrKeyLenLe 32 dk) ∧
    ∀ e ∈ res.2.2, DrKeyLenLe 32 e.2.2)

private theorem acceptSuccessStateOK {S : Setup} {b : QueryBudget} {maxChal B : ℕ}
    {useChal isHon : Bool} {st : (hndlStateT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    (hOn : vOnCnt st < activeMOn S b) (hRecv : vRecvCnt st < activeMRecv S b)
    {opks' : List ((Ty.prod (Ty.prod .nat (.prod .nat .nat)) opkEntryT).denote)}
    {respEntry : (respSessT S).denote}
    {uOpk' uNoOpk' : List ((Ty.prod .nat (.prod .nat .nat)).denote)}
    {triple' : ActiveProgs.seenTripleT.denote}
    {remChal' : ℕ} {prfCache' : List prfCacheEntryT.denote}
    (hRemB : remChal' ≤ maxChal)
    (hCacheLen : prfCache'.length ≤ vSendCnt st + vRecvCnt st + 1)
    (hCacheWf : ∀ e ∈ prfCache',
      e.1.1 ≤ activeMSpk S b ∧ e.1.2 ≤ activeMSend S b ∧
      e.2.1.1.length ≤ B ∧ e.2.1.2.1.length ≤ B ∧ e.2.1.2.2.1.length ≤ B ∧
      (∀ x, e.2.1.2.2.2 = some x → x.length ≤ B) ∧ DrKeyLenLe B e.2.2)
    (hCacheHon : isHon = true → ∀ e ∈ prfCache', DrKeyLenLe 32 e.2.2)
    (hOpksLen : opks'.length ≤ (vOpks st).length)
    (hOpksWf : ∀ e ∈ opks',
      e.1.1 ≤ S.N_id ∧ e.1.2.1 ≤ S.N_recv ∧ e.1.2.2 ≤ S.N_opk ∧
      e.2.1.length = 32 ∧ e.2.2.1.length ≤ B ∧ e.2.2.2.1.length ≤ B)
    (hRespWf : PartnerKeysLenLe B respEntry.2.1 ∧ DrKeyLenLe B respEntry.2.2.1 ∧
      DrKeyLenLe B respEntry.2.2.2)
    (hRespHon : isHon = true → DrKeyLenLe 32 respEntry.2.2.1 ∧ DrKeyLenLe 32 respEntry.2.2.2)
    (hUOpkLen : uOpk'.length ≤ vRecvCnt st + 1)
    (hUOpkWf : ∀ k ∈ uOpk', k.1 ≤ S.N_id ∧ k.2.1 ≤ S.N_recv ∧ k.2.2 ≤ S.N_opk)
    (hUNoOpkLen : uNoOpk'.length ≤ vRecvCnt st + 1)
    (hUNoOpkWf : ∀ k ∈ uNoOpk', k.1 ≤ S.N_id ∧ k.2.1 ≤ S.N_recv ∧ k.2.2 ≤ S.N_no_opk)
    (hTripleWf : triple'.1 ≤ S.N_id ∧ triple'.2.2.2.length ≤ 32) :
    StateOK S b maxChal B useChal isHon
      (((vPrins st, vSpks st, opks', vAdv st), (vInitSess st, respEntry :: vRespSess st)),
       ((uOpk', uNoOpk', triple' :: vSeenTriples st),
        (vSecb st, vBStar st, vSStar st, vChalIn st,
         (vOnCnt st + 1, vSpkCnt st, vSendCnt st, vRecvCnt st + 1, remChal'), prfCache'))) := by
  obtain ⟨hI, hH⟩ := hSt
  exact ⟨
    { onLe := Nat.succ_le_of_lt hOn,
      spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := Nat.succ_le_of_lt hRecv,
      remLe := hRemB, bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
      prinsLen := hI.prinsLen, spksLen := hI.spksLen,
      opksLen := le_trans hOpksLen hI.opksLen,
      advLen := le_trans hI.advLen (Nat.le_succ _), initLen := hI.initLen,
      respLen := Nat.succ_le_succ hI.respLen,
      uOpkLen := hUOpkLen, uNoOpkLen := hUNoOpkLen,
      seenLen := Nat.succ_le_succ hI.seenLen, prfLen := hCacheLen,
      dhSum := by
        have := hI.dhSum
        dsimp only [vPrins, vSpks, vOpks, vInitSess, vOnCnt] at this hOpksLen ⊢; omega,
      sessSum := Nat.add_assoc (vSendCnt st) (vRecvCnt st) 1 ▸ Nat.succ_le_succ hI.sessSum,
      chalLen := hI.chalLen,
      prinsWf := hI.prinsWf, spksWf := hI.spksWf, opksWf := hOpksWf,
      advWf := hI.advWf, initWf := hI.initWf,
      respWf := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hOld
        · exact hRespWf
        · exact hI.respWf r hOld,
      uOpkWf := hUOpkWf, uNoOpkWf := hUNoOpkWf,
      seenWf := fun t ht => by
        rcases List.mem_cons.mp ht with rfl | hOld
        · exact hTripleWf
        · exact hI.seenWf t hOld,
      prfWf := hCacheWf },
    fun hh =>
      let hH0 := hH hh
      { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32, spksCt := hH0.spksCt,
        initDk32 := hH0.initDk32,
        respDk32 := fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hOld
          · exact hRespHon hh
          · exact hH0.respDk32 r hOld,
        prfDk32 := hCacheHon hh }⟩

set_option maxHeartbeats 1200000 in
private theorem acceptCoreC_inv (hA : PrimAnsBounds A B isHon) (isOpk : Bool) {qT : Ty pqAtomicSig}
    {mkSid : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S)}
    {getK : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id)}
    {getJ : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_recv)}
    {getOL : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat}
    {getHdr : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ hdrT}
    {decKdfPlug :
      ∀ {Δ : List (Ty pqAtomicSig)},
        (st : Var Δ (hndlStateT S)) → (bEntry : Var Δ spkEntryT) → (hdr : Var Δ hdrT) →
        (dh1 dh2 dh3 : Var Δ (PB 32)) → (dh4? : Var Δ (.opt (PB 32))) →
        Comp pqAtomicOps (pqAuthChalIface C) Δ
          (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT)))}
    {q : qT.denote} {st : (hndlStateT S).denote} {qRaw : (keyIndQT S).denote}
    (hSt : StateOK S b maxChal B useChal isHon st)
    (hPlug : ∀ {Δ : List (Ty pqAtomicSig)} (stv : Var Δ (hndlStateT S)) (bv : Var Δ spkEntryT)
      (hv0 : Var Δ hdrT) (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ)
      (res : Option (drKeyT : Ty pqAtomicSig).denote × ℕ × List prfCacheEntryT.denote),
      res ∈ gsupp (pqAuthChalIface C) A (wireEval (decKdfPlug stv bv hv0 d1 d2 d3 d4?) ρ) →
      ρ.get stv = st → (∃ k, (k, ρ.get bv) ∈ vSpks st) →
      (ρ.get d1).length ≤ B → (ρ.get d2).length ≤ B → (ρ.get d3).length ≤ B →
      (∀ x, ρ.get d4? = some x → x.length ≤ B) →
      DecPlugPost S b maxChal B isHon st res)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (acceptCoreC S b isOpk mkSid getK getJ getOL getHdr decKdfPlug)
        (.cons q (.cons st (.cons qRaw .nil)))))
    (hOLL : ∀ {Δ : List (Ty pqAtomicSig)} (vq : Var Δ qT) (ρ : Env Δ), ρ.get vq = q →
      (getOL (.var vq)).eval ρ ≤ if isOpk then S.N_opk else S.N_no_opk) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B useChal isHon v.2 := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  have hB1568 : kyberCtLen ≤ B := le_trans (by decide : kyberCtLen ≤ 3168) hA.b3168
  refine guardOnline_inv hSt (fun hOn v hv => ?_) hv
  simp only [letV, wireEval] at hv
  obtain ⟨sid, -, hv⟩ := mem_gsupp_bind hv
  obtain ⟨kVal, hKV, hv⟩ := mem_gsupp_bind hv
  have hKVEq := mem_gsupp_pure hKV
  dsimp only [Expr.eval, eFinVal, pqOp, pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.eval,
    ActiveProgs.hv, ActiveProgs.HExt.wk] at hKVEq
  have hKL' : kVal ≤ S.N_id := by rw [hKVEq]; exact Nat.le_of_lt ((getK _).eval _).isLt
  obtain ⟨jVal, hJV, hv⟩ := mem_gsupp_bind hv
  have hJVEq := mem_gsupp_pure hJV
  dsimp only [Expr.eval, eFinVal, pqOp, pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.eval,
    ActiveProgs.hv, ActiveProgs.HExt.wk] at hJVEq
  have hJL' : jVal ≤ S.N_recv := by rw [hJVEq]; exact Nat.le_of_lt ((getJ _).eval _).isLt
  obtain ⟨olVal, hOLV, hv⟩ := mem_gsupp_bind hv
  have hOLVEq := mem_gsupp_pure hOLV
  dsimp only [ActiveProgs.hv, ActiveProgs.HExt.wk] at hOLVEq
  have hOLL' : olVal ≤ if isOpk then S.N_opk else S.N_no_opk := by
    rw [hOLVEq]; exact hOLL _ _ rfl
  obtain ⟨hdr, -, hv⟩ := mem_gsupp_bind hv
  rcases mem_gsupp_ite hv with ⟨hPre, hv⟩ | ⟨_, hv⟩
  · have hPre' : hdr.2.1.length = 32 ∧ hdr.2.2.2.2.2.length = kyberCtLen ∧
        vRecvCnt st < activeMRecv S b := by
      rw [expr_eval_and, Bool.and_eq_true] at hPre
      have hH0 := hPre.1
      rw [expr_eval_and, Bool.and_eq_true] at hH0
      have hH1 := hH0.2; rw [expr_eval_and, Bool.and_eq_true] at hH1
      have hH2 := hH1.2; rw [expr_eval_and, Bool.and_eq_true] at hH2
      have hH3 := hH2.2; rw [expr_eval_and, Bool.and_eq_true] at hH3
      have hH4 := hH3.2; rw [expr_eval_and, Bool.and_eq_true] at hH4
      have hH5 := hH4.2; rw [expr_eval_and, Bool.and_eq_true] at hH5
      have h1 := hH4.1; have h2 := hH5.1; have h3 := hH5.2
      simp only [Expr.eval, ActiveProgs.hdEkAPk, ActiveProgs.hdKemCt, ActiveProgs.stRecvCnt,
        ActiveProgs.stCtrs, ActiveProgs.stCtrl, ePbLen, pqOp, ActiveProgs.hv,
        ActiveProgs.HExt.wk, envGet_zero, envGet_succ, pqAtomicOps,
        _root_.ReductionDsl.AtomicPureOp.eval, decide_eq_true_eq] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨ikAP8, hIkP8, hv⟩ := mem_gsupp_bind hv
    have hIkP8B := hA.pow8 _ ikAP8 (mem_gsupp_query hIkP8)
    dsimp only [wireEval] at hv
    rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
    · simp only [caseOptV, wireEval] at hv
      cases hFK : (Expr.findB (activeMId S b) _ _).eval _ with
      | none =>
          rw [hFK] at hv; dsimp only at hv
          have hEq := mem_gsupp_pure hv; subst hEq
          exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
      | some kPair =>
          rw [hFK] at hv; dsimp only at hv
          have hKMem : kPair ∈ vPrins st := mem_of_findB_some hFK
          cases hFB : (Expr.findB (activeMSpk S b) _ _).eval _ with
          | none =>
              rw [hFB] at hv; dsimp only at hv
              have hEq := mem_gsupp_pure hv; subst hEq
              exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
          | some bPair =>
              rw [hFB] at hv; dsimp only at hv
              have hBMem : bPair ∈ vSpks st := mem_of_findB_some hFB
              obtain ⟨bEntry, hBE, hv⟩ := mem_gsupp_bind hv
              have hBEEq := mem_gsupp_pure hBE
              dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero,
                envGet_succ] at hBEEq
              subst hBEEq
              cases hFO : (if isOpk then _ else _ : Expr pqAtomicOps _ (.opt opkEntryT)).eval _ with
              | none =>
                  rw [hFO] at hv; dsimp only at hv
                  have hEq := mem_gsupp_pure hv; subst hEq
                  exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
              | some oEntry =>
                  rw [hFO] at hv; dsimp only at hv
                  obtain ⟨hI, hH⟩ := hSt
                  have hOWf : isOpk = true → oEntry.2.2.1.length ≤ B := fun ho => by
                    subst ho
                    simp only [↓reduceIte, Expr.eval] at hFO
                    split at hFO
                    · cases hFO
                    · rename_i opPair hF0
                      have hOMem : opPair ∈ vOpks st :=
                        List.mem_of_mem_take (List.mem_of_find?_eq_some hF0)
                      rcases of_ite_eq hFO with hO | hO
                      · cases hO
                      · have hOEq : opPair.2 = oEntry := Option.some.inj hO
                        rw [← hOEq]
                        exact (hI.opksWf opPair hOMem).2.2.2.2.2
                  rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
                  · obtain ⟨isCan, -, hv⟩ := mem_gsupp_bind hv
                    dsimp only [wireEval] at hv
                    rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
                    · obtain ⟨dh1, hDh1, hv⟩ := mem_gsupp_bind hv
                      obtain ⟨dh2, hDh2, hv⟩ := mem_gsupp_bind hv
                      obtain ⟨dh3, hDh3, hv⟩ := mem_gsupp_bind hv
                      obtain ⟨dh4?, hDh4, hv⟩ := mem_gsupp_bind hv
                      have hDh1B := hA.x25519 _ dh1 (mem_gsupp_query hDh1)
                      have hDh2B := hA.x25519 _ dh2 (mem_gsupp_query hDh2)
                      have hDh3B := hA.x25519 _ dh3 (mem_gsupp_query hDh3)
                      have hDh4B : ∀ x, dh4? = some x → x.length ≤ B := by
                        cases isOpk with
                        | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hDh4
                            have he := mem_gsupp_pure hDh4; subst he; intro _ hM; cases hM
                        | true =>
                            simp only [↓reduceIte, bindV, wireEval] at hDh4
                            obtain ⟨d4, hd4, hret⟩ := mem_gsupp_bind hDh4
                            have he := mem_gsupp_pure hret; subst he
                            intro x hx; injection hx with hx'; subst hx'
                            exact (hA.x25519 _ d4 (mem_gsupp_query hd4)).1
                      dsimp only [wireEval] at hv
                      rcases mem_gsupp_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
                      · obtain ⟨decRes, hDec, hv⟩ := mem_gsupp_bind hv
                        have hPost := hPlug _ _ _ _ _ _ _ _ decRes hDec rfl ⟨bPair.1, hBMem⟩
                          hDh1B.1 hDh2B.1 hDh3B.1 hDh4B
                        obtain ⟨hRemB, hNoneCache, hCacheLen, hCacheWf, hDkSome, hDecHon⟩ := hPost
                        obtain ⟨remChal', hRC, hv⟩ := mem_gsupp_bind hv
                        have hRCEq := mem_gsupp_pure hRC
                        dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk] at hRCEq
                        simp only [envGet_zero] at hRCEq
                        subst remChal'
                        obtain ⟨prfCache', hPC, hv⟩ := mem_gsupp_bind hv
                        have hPCEq := mem_gsupp_pure hPC
                        dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk] at hPCEq
                        simp only [envGet_zero, envGet_succ] at hPCEq
                        subst prfCache'
                        dsimp only [caseOptV, wireEval, Expr.eval, ActiveProgs.hv,
                          ActiveProgs.HExt.wk] at hv
                        simp only [envGet_zero, envGet_succ] at hv
                        cases hDR1 : decRes.1 with
                        | none =>
                            rw [hDR1] at hv; dsimp only at hv
                            have hEq := mem_gsupp_pure hv
                            rw [hEq]
                            dsimp only [Expr.eval, mkState, ActiveProgs.rNone, ActiveProgs.stKeys,
                              ActiveProgs.stSess, ActiveProgs.stReplay, ActiveProgs.stCtrl,
                              ActiveProgs.stCtrs, ActiveProgs.stPrins, ActiveProgs.stSpks,
                              ActiveProgs.stOpks, ActiveProgs.stAdv, ActiveProgs.stInitSess,
                              ActiveProgs.stRespSess, ActiveProgs.stUsedOpk,
                              ActiveProgs.stUsedNoOpk, ActiveProgs.stSeenTriples,
                              ActiveProgs.stSecb, ActiveProgs.stBStar, ActiveProgs.stSStar,
                              ActiveProgs.stChalIn, ActiveProgs.stOnCnt, ActiveProgs.stSpkCnt,
                              ActiveProgs.stSendCnt, ActiveProgs.stRecvCnt, ActiveProgs.stRemChal,
                              ActiveProgs.stPrfCache, ActiveProgs.hv, ActiveProgs.HExt.wk]
                            simp only [envGet_zero, envGet_succ]
                            have hCEq := hNoneCache hDR1
                            refine ⟨respOK_none,
                              { onLe := Nat.succ_le_of_lt hOn,
                                spkLe := hI.spkLe, sendLe := hI.sendLe, recvLe := hI.recvLe,
                                remLe := hRemB, bStarLe := hI.bStarLe, sStarLe := hI.sStarLe,
                                prinsLen := hI.prinsLen, spksLen := hI.spksLen, opksLen := hI.opksLen,
                                advLen := le_trans hI.advLen (Nat.le_succ _), initLen := hI.initLen,
                                respLen := hI.respLen, uOpkLen := hI.uOpkLen, uNoOpkLen := hI.uNoOpkLen,
                                seenLen := hI.seenLen, prfLen := by dsimp only [vPrfCache]; rw [hCEq]; exact hI.prfLen,
                                dhSum := le_trans hI.dhSum (Nat.le_succ _),
                                sessSum := le_trans hI.sessSum (Nat.le_succ _), chalLen := hI.chalLen,
                                prinsWf := hI.prinsWf, spksWf := hI.spksWf, opksWf := hI.opksWf,
                                advWf := hI.advWf, initWf := hI.initWf, respWf := hI.respWf,
                                uOpkWf := hI.uOpkWf, uNoOpkWf := hI.uNoOpkWf, seenWf := hI.seenWf,
                                prfWf := by dsimp only [vPrfCache]; rw [hCEq]; exact hI.prfWf },
                              fun hh =>
                                let hH0 := hH hh
                                { chalCt := hH0.chalCt, prinsIk32 := hH0.prinsIk32, spksCt := hH0.spksCt,
                                  initDk32 := hH0.initDk32, respDk32 := hH0.respDk32,
                                  prfDk32 := by dsimp only [vPrfCache]; rw [hCEq]; exact hH0.prfDk32 }⟩
                        | some dk =>
                            rw [hDR1] at hv; dsimp only at hv
                            obtain ⟨pKeys, hpKeys, hv⟩ := mem_gsupp_bind hv
                            have hpKeysEq := mem_gsupp_pure hpKeys
                            dsimp only [Expr.eval, ActiveProgs.peIkP8, ActiveProgs.seSpkPkP8,
                              ActiveProgs.sePqPk, ActiveProgs.oeOpkPkP8, ActiveProgs.hdEkAPk,
                              ActiveProgs.hdKemCt, ActiveProgs.hv, ActiveProgs.HExt.wk] at hpKeysEq
                            simp only [envGet_zero, envGet_succ] at hpKeysEq
                            obtain ⟨drKeyRand, hDkRand, hv⟩ := mem_gsupp_bind hv
                            obtain ⟨senderHon, -, hret⟩ := mem_gsupp_bind hv
                            have hEq := mem_gsupp_pure hret
                            rw [hEq]
                            have hKWf := hI.prinsWf kPair hKMem
                            have hBWf := hI.spksWf bPair hBMem
                            have hDkB := hDkSome dk hDR1
                            have hDkRandB : DrKeyLenLe B drKeyRand ∧ (isHon = true → DrKeyLenLe 32 drKeyRand) := by
                              dsimp only [caseOptV, wireEval] at hDkRand
                              cases hFS : (Expr.findB (activeMSend S b) _ _).eval _ with
                              | none =>
                                  rw [hFS] at hDkRand; dsimp only at hDkRand
                                  have h32 := mem_gsupp_sampDRKey96 hDkRand
                                  exact ⟨drKeyLenLe_mono hB32 h32, fun _ => h32⟩
                              | some sHit =>
                                  rw [hFS] at hDkRand; dsimp only at hDkRand
                                  have hsMem : sHit ∈ vInitSess st := mem_of_findB_some hFS
                                  have he := mem_gsupp_pure hDkRand
                                  dsimp only [Expr.eval, ActiveProgs.isDkRand, ActiveProgs.hv,
                                    ActiveProgs.HExt.wk] at he
                                  simp only [envGet_zero] at he; subst he
                                  exact ⟨(hI.initWf sHit hsMem).2.2.2, fun hh => ((hH hh).initDk32 sHit hsMem).2⟩
                            have hPkLen : PartnerKeysLenLe B pKeys := by
                              rw [hpKeysEq]
                              dsimp only [PartnerKeysLenLe]
                              refine ⟨hIkP8B.1, hKWf.2.2.2, hBWf.2.2.2.2.2.1, ?_,
                                by omega, hBWf.2.2.2.2.2.2.2.1, by omega⟩
                              intro x hx
                              cases isOpk with
                              | false => simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval] at hx; cases hx
                              | true =>
                                  simp only [↓reduceIte, Expr.eval, envGet_zero, envGet_succ] at hx
                                  injection hx with hx'; subst hx'; exact hOWf rfl
                            refine ⟨?_, ?_⟩
                            · rw [Expr.eval]; dsimp only
                              dsimp only [Expr.eval, ActiveProgs.rAcceptFresh, ActiveProgs.rDrKey,
                                ActiveProgs.hv, ActiveProgs.HExt.wk]
                              simp only [envGet_zero, envGet_succ]
                              exact ⟨by
                                  cases senderHon with
                                  | false => exact hDkB
                                  | true => trivial,
                                fun hh => by
                                  cases senderHon with
                                  | false => exact (hDecHon hh).1 dk hDR1
                                  | true => trivial⟩
                            · rw [Expr.eval]; dsimp only
                              dsimp only [mkState]
                              simp only [Expr.eval, ActiveProgs.stKeys, ActiveProgs.stSess,
                                ActiveProgs.stReplay, ActiveProgs.stCtrl, ActiveProgs.stCtrs,
                                ActiveProgs.stPrins, ActiveProgs.stSpks, ActiveProgs.stAdv,
                                ActiveProgs.stInitSess, ActiveProgs.stRespSess,
                                ActiveProgs.stSeenTriples, ActiveProgs.stSecb, ActiveProgs.stBStar,
                                ActiveProgs.stSStar, ActiveProgs.stChalIn, ActiveProgs.stOnCnt,
                                ActiveProgs.stSpkCnt, ActiveProgs.stSendCnt, ActiveProgs.stRecvCnt,
                                ActiveProgs.hdPqspkId, ActiveProgs.hdSpkId, ActiveProgs.hdEkAPk,
                                envGet_zero, envGet_succ]
                              refine acceptSuccessStateOK ⟨hI, hH⟩ hOn hPre'.2.2 hRemB hCacheLen
                                hCacheWf (fun hh => (hDecHon hh).2) ?_ ?_
                                ⟨hPkLen, hDkB, hDkRandB.1⟩
                                (fun hh => ⟨(hDecHon hh).1 dk hDR1, hDkRandB.2 hh⟩)
                                ?_ ?_ ?_ ?_ ⟨hKL', le_of_eq hPre'.1⟩
                              · cases isOpk with
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval,
                                      ActiveProgs.stOpks, ActiveProgs.stKeys, envGet_zero,
                                      envGet_succ]
                                    exact le_rfl
                                | true =>
                                    simp only [↓reduceIte, Expr.eval, ActiveProgs.stOpks,
                                      ActiveProgs.stKeys, envGet_zero, envGet_succ,
                                      List.length_map]
                                    exact length_take_le_self _ _
                              · intro e he
                                cases isOpk with
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval,
                                      ActiveProgs.stOpks, ActiveProgs.stKeys, envGet_zero,
                                      envGet_succ] at he
                                    exact hI.opksWf e he
                                | true =>
                                    simp only [↓reduceIte, Expr.eval, ActiveProgs.stOpks,
                                      ActiveProgs.stKeys, envGet_zero, envGet_succ] at he
                                    rcases List.mem_map.mp he with ⟨e0, he0, hEq0⟩
                                    have h0 := hI.opksWf e0 (List.mem_of_mem_take he0)
                                    rcases of_ite_eq hEq0 with h1 | h1
                                    · rw [← h1]
                                      dsimp only [Expr.eval, ActiveProgs.oeOpkSk,
                                        ActiveProgs.oeOpkPk, ActiveProgs.oeOpkPkP8]
                                      exact h0
                                    · subst h1; exact h0
                              · cases isOpk with
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval,
                                      ActiveProgs.stUsedOpk, ActiveProgs.stReplay, envGet_zero,
                                      envGet_succ]
                                    exact le_trans hI.uOpkLen (Nat.le_succ _)
                                | true =>
                                    simp only [↓reduceIte, Expr.eval, ActiveProgs.stUsedOpk,
                                      ActiveProgs.stReplay, envGet_zero, envGet_succ,
                                      List.length_cons]
                                    exact Nat.succ_le_succ hI.uOpkLen
                              · intro k hk
                                cases isOpk with
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval,
                                      ActiveProgs.stUsedOpk, ActiveProgs.stReplay, envGet_zero,
                                      envGet_succ] at hk
                                    exact hI.uOpkWf k hk
                                | true =>
                                    simp only [↓reduceIte, Expr.eval, ActiveProgs.stUsedOpk,
                                      ActiveProgs.stReplay, envGet_zero, envGet_succ] at hk
                                    rcases List.mem_cons.mp hk with rfl | hOld
                                    · exact ⟨hKL', hJL', by simpa using hOLL'⟩
                                    · exact hI.uOpkWf k hOld
                              · cases isOpk with
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval,
                                      ActiveProgs.stUsedNoOpk, ActiveProgs.stReplay, envGet_zero,
                                      envGet_succ, List.length_cons]
                                    exact Nat.succ_le_succ hI.uNoOpkLen
                                | true =>
                                    simp only [↓reduceIte, Expr.eval, ActiveProgs.stUsedNoOpk,
                                      ActiveProgs.stReplay, envGet_zero, envGet_succ]
                                    exact le_trans hI.uNoOpkLen (Nat.le_succ _)
                              · intro k hk
                                cases isOpk with
                                | true =>
                                    simp only [↓reduceIte, Expr.eval, ActiveProgs.stUsedNoOpk,
                                      ActiveProgs.stReplay, envGet_zero, envGet_succ] at hk
                                    exact hI.uNoOpkWf k hk
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval,
                                      ActiveProgs.stUsedNoOpk, ActiveProgs.stReplay, envGet_zero,
                                      envGet_succ] at hk
                                    rcases List.mem_cons.mp hk with rfl | hOld
                                    · exact ⟨hKL', hJL', by simpa using hOLL'⟩
                                    · exact hI.uNoOpkWf k hOld
                      · have hEq := mem_gsupp_pure hv; subst hEq
                        exact ⟨respOK_none, stateOK_incOn ⟨hI, hH⟩ hOn⟩
                    · have hEq := mem_gsupp_pure hv; subst hEq
                      exact ⟨respOK_none, stateOK_incOn ⟨hI, hH⟩ hOn⟩
                  · have hEq := mem_gsupp_pure hv; subst hEq
                    exact ⟨respOK_none, stateOK_incOn ⟨hI, hH⟩ hOn⟩
    · have hEq := mem_gsupp_pure hv; subst hEq
      exact ⟨respOK_none, stateOK_incOn hSt hOn⟩
  · have hEq := mem_gsupp_pure hv; subst hEq
    exact ⟨respOK_none, stateOK_incOn hSt hOn⟩

end ArmLemmas

/-! ## §4. Plug Invariants & Full `hndlKemCcaHandleC` / `hndlHkdfPrfHandleC` Theorems -/

section PlugsAndDispatch

private theorem kemCcaInitPlug_post {A : AnsPred pqKemCcaIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon) {S : Setup} {b : QueryBudget} {maxChal : ℕ}
    {st : (hndlStateT S).denote} (hSt : StateOK S b maxChal B true isHon st)
    {Δ : List (Ty pqAtomicSig)} (stv : Var Δ (hndlStateT S)) (buv : Var Δ bundleT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ)
    (hEqSt : ρ.get stv = st)
    {res? : Option (Bytes × (drKeyT : Ty pqAtomicSig).denote × ℕ × List prfCacheEntryT.denote)}
    (hRes : res? ∈ gsupp pqKemCcaIface A
      (wireEval (kemCcaInitPlug S b stv buv d1 d2 d3 d4?) ρ)) :
    InitPlugPost S b maxChal B isHon st res? := by
  obtain ⟨hI, hH⟩ := hSt
  simp only [kemCcaInitPlug, caseOptV, wireEval] at hRes
  cases hFB : (Expr.findB (activeMSpk S b) _ _).eval ρ with
  | none =>
      rw [hFB] at hRes
      obtain ⟨coins, -, hRes⟩ := mem_gsupp_bind hRes
      obtain ⟨enc?, hEnc, hRes⟩ := mem_gsupp_bind hRes
      have hEncB := hA.kemEncaps _ enc? (mem_gsupp_query hEnc)
      cases enc? with
      | none =>
          have he := mem_gsupp_pure hRes; subst he; trivial
      | some p =>
          obtain ⟨ss, hss, hRes⟩ := mem_gsupp_bind hRes
          have hssEq := mem_gsupp_pure hss; subst hssEq
          obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
          have he := mem_gsupp_pure hret; subst he
          dsimp only [InitPlugPost, Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
            ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
          rw [hEqSt]
          have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
          refine ⟨hEncB.2.1, hDkB.1, hI.remLe,
            by have := hI.prfLen; dsimp only [vPrfCache, vSendCnt, vRecvCnt] at this ⊢; omega,
            hI.prfWf,
            fun hh => ⟨by rw [(hEncB.2.2 hh).2], hDkB.2 hh, (hH hh).prfDk32⟩⟩
  | some bHit =>
      rw [hFB] at hRes; dsimp only at hRes
      have hBMem : bHit ∈ vSpks st := by
        have hm := mem_of_findB_some hFB
        dsimp only [vSpks]
        simpa [ActiveProgs.stSpks, ActiveProgs.stKeys, Expr.eval, ActiveProgs.hv,
          ActiveProgs.HExt.wk, hEqSt] using hm
      obtain ⟨bE, hBE, hRes⟩ := mem_gsupp_bind hRes
      have hBEEq := mem_gsupp_pure hBE
      dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hBEEq
      subst hBEEq
      dsimp only [caseOptV, wireEval] at hRes
      cases hFS : (Expr.findB (activeMSend S b) _ _).eval _ with
      | none =>
          rw [hFS] at hRes; dsimp only at hRes
          have he := mem_gsupp_pure hRes; subst he; trivial
      | some slot =>
          rw [hFS] at hRes; dsimp only at hRes
          have hSlMem : slot ∈ bHit.2.2.2.2.2 := mem_of_findB_some hFS
          obtain ⟨ct, hct, hRes⟩ := mem_gsupp_bind hRes
          have hctEq := mem_gsupp_pure hct
          dsimp only [Expr.eval, ActiveProgs.ksCt, ActiveProgs.hv, ActiveProgs.HExt.wk,
            envGet_zero, envGet_succ] at hctEq; subst hctEq
          obtain ⟨ss, hss, hRes⟩ := mem_gsupp_bind hRes
          have hssEq := mem_gsupp_pure hss
          dsimp only [Expr.eval, ActiveProgs.ksSs0, ActiveProgs.hv, ActiveProgs.HExt.wk,
            envGet_zero, envGet_succ] at hssEq; subst hssEq
          obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
          have he := mem_gsupp_pure hret; subst he
          dsimp only [InitPlugPost, Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
            ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
          rw [hEqSt]
          have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
          have hSlWf := (hI.spksWf bHit hBMem).2.2.2.2.2.2.2.2.2 slot hSlMem
          refine ⟨hSlWf.2.1, hDkB.1, hI.remLe,
            by have := hI.prfLen; dsimp only [vPrfCache, vSendCnt, vRecvCnt] at this ⊢; omega,
            hI.prfWf,
            fun hh => ⟨by rw [(hH hh).spksCt bHit hBMem slot hSlMem], hDkB.2 hh,
              (hH hh).prfDk32⟩⟩

private theorem kemCcaDecPlug_post {A : AnsPred pqKemCcaIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon) {S : Setup} {b : QueryBudget} {maxChal : ℕ}
    {st : (hndlStateT S).denote} (hSt : StateOK S b maxChal B true isHon st)
    {Δ : List (Ty pqAtomicSig)} (stv : Var Δ (hndlStateT S)) (bv : Var Δ spkEntryT)
    (hv0 : Var Δ hdrT) (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ)
    (hEqSt : ρ.get stv = st)
    {res : Option (drKeyT : Ty pqAtomicSig).denote × ℕ × List prfCacheEntryT.denote}
    (hRes : res ∈ gsupp pqKemCcaIface A
      (wireEval (kemCcaDecPlug S b stv bv hv0 d1 d2 d3 d4?) ρ)) :
    DecPlugPost S b maxChal B isHon st res := by
  obtain ⟨hI, hH⟩ := hSt
  have hCacheStay : (vPrfCache st).length ≤ vSendCnt st + (vRecvCnt st + 1) := by
    have := hI.prfLen; omega
  simp only [kemCcaDecPlug, caseOptV, wireEval] at hRes
  cases hFB : (eFirstSlotBelow (activeMSend S b) _ _ _ _).eval ρ with
  | none =>
      rw [hFB] at hRes; dsimp only at hRes
      rcases mem_gsupp_ite hRes with ⟨_, hRes⟩ | ⟨_, hRes⟩
      · rcases mem_gsupp_ite hRes with ⟨_, hRes⟩ | ⟨_, hRes⟩
        · simp only [letV, bindV, wireEval] at hRes
          obtain ⟨rem', hR', hRes⟩ := mem_gsupp_bind hRes
          have hR'Eq := mem_gsupp_pure hR'; subst hR'Eq
          obtain ⟨ss?, -, hRes⟩ := mem_gsupp_bind hRes
          dsimp only [caseOptV, wireEval, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk,
            envGet_zero, envGet_succ] at hRes
          cases ss? with
          | none =>
              have he := mem_gsupp_pure hRes; subst he
              change DecPlugPost S b maxChal B isHon st (none, vRemChal (ρ.get stv) - 1, vPrfCache (ρ.get stv))
              rw [hEqSt]
              exact ⟨Nat.le_trans (Nat.sub_le _ 1) hI.remLe, fun _ => rfl,
                hCacheStay, hI.prfWf, (fun _ hM => nomatch hM),
                fun hh => ⟨(fun _ hM => nomatch hM), (hH hh).prfDk32⟩⟩
          | some ss =>
              obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
              have he := mem_gsupp_pure hret; subst he
              change DecPlugPost S b maxChal B isHon st (some dk, vRemChal (ρ.get stv) - 1, vPrfCache (ρ.get stv))
              rw [hEqSt]
              have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
              exact ⟨Nat.le_trans (Nat.sub_le _ 1) hI.remLe, (fun hM => nomatch hM),
                hCacheStay, hI.prfWf,
                fun _ hEq => Option.some.inj hEq ▸ hDkB.1,
                fun hh => ⟨fun _ hEq => Option.some.inj hEq ▸ hDkB.2 hh, (hH hh).prfDk32⟩⟩
        · have he := mem_gsupp_pure hRes; subst he
          dsimp only [DecPlugPost, Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
            ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
          rw [hEqSt]
          refine ⟨hI.remLe, fun _ => rfl, hCacheStay, hI.prfWf, (fun _ hM => nomatch hM),
            fun hh => ⟨(fun _ hM => nomatch hM), (hH hh).prfDk32⟩⟩
      · simp only [bindV, wireEval] at hRes
        obtain ⟨ss?, -, hRes⟩ := mem_gsupp_bind hRes
        dsimp only [caseOptV, wireEval, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk,
          envGet_zero, envGet_succ] at hRes
        cases ss? with
        | none =>
            have he := mem_gsupp_pure hRes; subst he
            dsimp only [DecPlugPost, Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
              ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
            rw [hEqSt]
            refine ⟨hI.remLe, fun _ => rfl, hCacheStay, hI.prfWf, (fun _ hM => nomatch hM),
              fun hh => ⟨(fun _ hM => nomatch hM), (hH hh).prfDk32⟩⟩
        | some ss =>
            obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
            have he := mem_gsupp_pure hret; subst he
            dsimp only [DecPlugPost, Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
              ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
            rw [hEqSt]
            have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
            refine ⟨hI.remLe, (fun hM => nomatch hM), hCacheStay, hI.prfWf,
              fun _ hEq => by injection hEq with hEq'; subst hEq'; exact hDkB.1,
              fun hh => ⟨fun _ hEq => by injection hEq with hEq'; subst hEq'; exact hDkB.2 hh,
                (hH hh).prfDk32⟩⟩
  | some slotHit =>
      rw [hFB] at hRes; dsimp only at hRes
      obtain ⟨ss, hss, hRes⟩ := mem_gsupp_bind hRes
      have hssEq := mem_gsupp_pure hss; subst hssEq
      obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
      have he := mem_gsupp_pure hret; subst he
      dsimp only [DecPlugPost, Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
        ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
      rw [hEqSt]
      have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
      refine ⟨hI.remLe, (fun hM => nomatch hM), hCacheStay, hI.prfWf,
        fun _ hEq => by injection hEq with hEq'; subst hEq'; exact hDkB.1,
        fun hh => ⟨fun _ hEq => by injection hEq with hEq'; subst hEq'; exact hDkB.2 hh,
          (hH hh).prfDk32⟩⟩

private theorem evalSlotKdfPrfC_post {A : AnsPred pqHkdfPrfIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon)
    (hChal : ∀ c x y, A (.inr c) x y → DrKeyLenLe B y ∧ (isHon = true → DrKeyLenLe 32 y))
    {S : Setup} {b : QueryBudget} {maxChal : ℕ}
    {st : (hndlStateT S).denote} (hSt : StateOK S b maxChal B false isHon st)
    {Δ : List (Ty pqAtomicSig)} (stv : Var Δ (hndlStateT S))
    (bIdx sMin : Var Δ .nat) (randSs d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32)))
    (ρ : Env Δ) (hEqSt : ρ.get stv = st)
    (hBIdx : ρ.get bIdx ≤ activeMSpk S b) (hSMin : ρ.get sMin ≤ activeMSend S b)
    (hD1 : (ρ.get d1).length ≤ B) (hD2 : (ρ.get d2).length ≤ B) (hD3 : (ρ.get d3).length ≤ B)
    (hD4 : ∀ x, ρ.get d4? = some x → x.length ≤ B)
    {res : (drKeyT : Ty pqAtomicSig).denote × ℕ × List prfCacheEntryT.denote}
    (hRes : res ∈ gsupp pqHkdfPrfIface A
      (wireEval (evalSlotKdfPrfC S b stv bIdx sMin randSs d1 d2 d3 d4?) ρ)) :
    DrKeyLenLe B res.1 ∧ res.2.1 ≤ maxChal ∧
    res.2.2.length ≤ vSendCnt st + vRecvCnt st + 1 ∧
    (∀ e ∈ res.2.2,
      e.1.1 ≤ activeMSpk S b ∧ e.1.2 ≤ activeMSend S b ∧
      e.2.1.1.length ≤ B ∧ e.2.1.2.1.length ≤ B ∧ e.2.1.2.2.1.length ≤ B ∧
      (∀ x, e.2.1.2.2.2 = some x → x.length ≤ B) ∧ DrKeyLenLe B e.2.2) ∧
    (isHon = true → DrKeyLenLe 32 res.1 ∧ ∀ e ∈ res.2.2, DrKeyLenLe 32 e.2.2) := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  obtain ⟨hI, hH⟩ := hSt
  simp only [evalSlotKdfPrfC, wireEval] at hRes
  rcases mem_gsupp_ite hRes with ⟨_, hRes⟩ | ⟨_, hRes⟩
  · simp only [caseOptV, wireEval] at hRes
    cases hFC : (eFindPrfCache (activeMSess S b) _ _ _ _ _ _ _).eval ρ with
    | none =>
        rw [hFC] at hRes
        obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
        have he := mem_gsupp_pure hret; subst he
        dsimp only [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.stCtrs,
          ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk]
        simp only [envGet_zero, envGet_succ, hEqSt]
        have hDk32 := mem_gsupp_sampDRKey96 hDk
        have hDkB := drKeyLenLe_mono hB32 hDk32
        refine ⟨hDkB, hI.remLe,
          by simp only [List.length_cons]; have := hI.prfLen; dsimp only [vPrfCache, vSendCnt, vRecvCnt] at this ⊢; omega,
          fun e he => by
            rcases List.mem_cons.mp he with rfl | hOld
            · exact ⟨hBIdx, hSMin, hD1, hD2, hD3, hD4, hDkB⟩
            · exact hI.prfWf e hOld,
          fun hh => ⟨hDk32, fun e he => by
            rcases List.mem_cons.mp he with rfl | hOld
            · exact hDk32
            · exact (hH hh).prfDk32 e hOld⟩⟩
    | some hit =>
        rw [hFC] at hRes; dsimp only at hRes
        have he := mem_gsupp_pure hRes; subst he
        dsimp only [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.stCtrs,
          ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk]
        simp only [envGet_zero, envGet_succ, hEqSt]
        obtain ⟨eHit, hEMem, hEEq⟩ := mem_of_eFindPrfCache_some hFC
        have hEMem' : eHit ∈ vPrfCache st := by
          dsimp only [vPrfCache]
          simpa [ActiveProgs.stPrfCache, ActiveProgs.stCtrl, Expr.eval, ActiveProgs.hv,
            ActiveProgs.HExt.wk, hEqSt] using hEMem
        subst hEEq
        refine ⟨(hI.prfWf eHit hEMem').2.2.2.2.2.2, hI.remLe,
          by have := hI.prfLen; dsimp only [vPrfCache, vSendCnt, vRecvCnt] at this ⊢; omega, hI.prfWf,
          fun hh => ⟨(hH hh).prfDk32 eHit hEMem', (hH hh).prfDk32⟩⟩
  · rcases mem_gsupp_ite hRes with ⟨_, hRes⟩ | ⟨_, hRes⟩
    · rcases mem_gsupp_ite hRes with ⟨_, hRes⟩ | ⟨_, hRes⟩
      · simp only [letV, bindV, wireEval] at hRes
        obtain ⟨rem', hR', hRes⟩ := mem_gsupp_bind hRes
        have hR'Eq := mem_gsupp_pure hR'; subst hR'Eq
        obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
        have he := mem_gsupp_pure hret; subst he
        dsimp only [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.stCtrs,
          ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk]
        simp only [envGet_zero, envGet_succ, hEqSt]
        have hDkB : DrKeyLenLe B dk ∧ (isHon = true → DrKeyLenLe 32 dk) := by
          dsimp only [caseOptV, wireEval, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk] at hDk
          simp only [envGet_succ] at hDk
          cases h4 : ρ.get d4? with
          | none =>
              rw [h4] at hDk; dsimp only at hDk
              exact hChal false _ dk (mem_gsupp_query_val hDk)
          | some d4 =>
              rw [h4] at hDk; dsimp only at hDk
              exact hChal true _ dk (mem_gsupp_query_val hDk)
        refine ⟨hDkB.1, Nat.le_trans (Nat.sub_le _ 1) hI.remLe,
          by have := hI.prfLen; dsimp only [vPrfCache, vSendCnt, vRecvCnt] at this ⊢; omega, hI.prfWf,
          fun hh => ⟨hDkB.2 hh, (hH hh).prfDk32⟩⟩
      · simp only [bindV, wireEval] at hRes
        obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
        have he := mem_gsupp_pure hret; subst he
        dsimp only [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.stCtrs,
          ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk]
        simp only [envGet_zero, envGet_succ, hEqSt]
        have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
        refine ⟨hDkB.1, hI.remLe,
          by have := hI.prfLen; dsimp only [vPrfCache, vSendCnt, vRecvCnt] at this ⊢; omega, hI.prfWf,
          fun hh => ⟨hDkB.2 hh, (hH hh).prfDk32⟩⟩
    · simp only [bindV, wireEval] at hRes
      obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
      have he := mem_gsupp_pure hret; subst he
      dsimp only [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache, ActiveProgs.stCtrs,
        ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
      rw [hEqSt]
      have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
      refine ⟨hDkB.1, hI.remLe,
        by have := hI.prfLen; dsimp only [vPrfCache, vSendCnt, vRecvCnt] at this ⊢; omega, hI.prfWf,
        fun hh => ⟨hDkB.2 hh, (hH hh).prfDk32⟩⟩

private theorem hkdfPrfInitPlug_post {A : AnsPred pqHkdfPrfIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon)
    (hChal : ∀ c x y, A (.inr c) x y → DrKeyLenLe B y ∧ (isHon = true → DrKeyLenLe 32 y))
    {S : Setup} {b : QueryBudget} {maxChal : ℕ}
    {st : (hndlStateT S).denote} (hSt : StateOK S b maxChal B false isHon st)
    {Δ : List (Ty pqAtomicSig)} (stv : Var Δ (hndlStateT S)) (buv : Var Δ bundleT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ)
    (hEqSt : ρ.get stv = st)
    (hD1 : (ρ.get d1).length ≤ B) (hD2 : (ρ.get d2).length ≤ B) (hD3 : (ρ.get d3).length ≤ B)
    (hD4 : ∀ x, ρ.get d4? = some x → x.length ≤ B)
    {res? : Option (Bytes × (drKeyT : Ty pqAtomicSig).denote × ℕ × List prfCacheEntryT.denote)}
    (hRes : res? ∈ gsupp pqHkdfPrfIface A
      (wireEval (hkdfPrfInitPlug S b stv buv d1 d2 d3 d4?) ρ)) :
    InitPlugPost S b maxChal B isHon st res? := by
  obtain ⟨hI, hH⟩ := hSt
  simp only [hkdfPrfInitPlug, caseOptV, wireEval] at hRes
  cases hFB : (Expr.findB (activeMSpk S b) _ _).eval ρ with
  | none =>
      rw [hFB] at hRes
      obtain ⟨coins, -, hRes⟩ := mem_gsupp_bind hRes
      obtain ⟨enc?, hEnc, hRes⟩ := mem_gsupp_bind hRes
      have hEncB := hA.kemEncaps _ enc? (mem_gsupp_query hEnc)
      dsimp only [caseOptV, wireEval, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk,
        envGet_zero, envGet_succ] at hRes
      cases enc? with
      | none =>
          have he := mem_gsupp_pure hRes; subst he; trivial
      | some p =>
          obtain ⟨ss, hss, hRes⟩ := mem_gsupp_bind hRes
          have hssEq := mem_gsupp_pure hss; subst hssEq
          obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
          have he := mem_gsupp_pure hret; subst he
          dsimp only [InitPlugPost, Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
            ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
          rw [hEqSt]
          have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
          refine ⟨hEncB.2.1, hDkB.1, hI.remLe,
            by have := hI.prfLen; dsimp only [vPrfCache, vSendCnt, vRecvCnt] at this ⊢; omega,
            hI.prfWf,
            fun hh => ⟨by rw [(hEncB.2.2 hh).2], hDkB.2 hh, (hH hh).prfDk32⟩⟩
  | some bHit =>
      rw [hFB] at hRes; dsimp only at hRes
      have hBMem : bHit ∈ vSpks st := by
        have hm := mem_of_findB_some hFB
        dsimp only [vSpks]
        simpa [ActiveProgs.stSpks, ActiveProgs.stKeys, Expr.eval, ActiveProgs.hv,
          ActiveProgs.HExt.wk, hEqSt] using hm
      obtain ⟨bE, hBE, hRes⟩ := mem_gsupp_bind hRes
      have hBEEq := mem_gsupp_pure hBE
      dsimp only [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] at hBEEq
      subst hBEEq
      dsimp only [caseOptV, wireEval] at hRes
      cases hFS : (Expr.findB (activeMSend S b) _ _).eval _ with
      | none =>
          rw [hFS] at hRes; dsimp only at hRes
          have he := mem_gsupp_pure hRes; subst he; trivial
      | some slot =>
          rw [hFS] at hRes; dsimp only at hRes
          have hSlMem : slot ∈ bHit.2.2.2.2.2 := mem_of_findB_some hFS
          obtain ⟨ct, hct, hRes⟩ := mem_gsupp_bind hRes
          have hctEq := mem_gsupp_pure hct
          dsimp only [Expr.eval, ActiveProgs.ksCt, ActiveProgs.hv, ActiveProgs.HExt.wk,
            envGet_zero, envGet_succ] at hctEq
          subst hctEq
          dsimp only [caseOptV, wireEval] at hRes
          cases hFM : (eFirstSlot (activeMSend S b) _ _).eval _ with
          | none =>
              rw [hFM] at hRes; dsimp only at hRes
              have he := mem_gsupp_pure hRes; subst he; trivial
          | some slotMin =>
              rw [hFM] at hRes; dsimp only at hRes
              have hMinMem : slotMin ∈ bHit.2.2.2.2.2 := mem_of_eFirstSlot_some hFM
              obtain ⟨bIdx, hbIdx, hRes⟩ := mem_gsupp_bind hRes
              have hbIdxEq := mem_gsupp_pure hbIdx
              dsimp only [Expr.eval, ActiveProgs.seBIdx, ActiveProgs.hv, ActiveProgs.HExt.wk,
                envGet_zero, envGet_succ] at hbIdxEq
              subst hbIdxEq
              obtain ⟨sMin, hsMin, hRes⟩ := mem_gsupp_bind hRes
              have hsMinEq := mem_gsupp_pure hsMin
              dsimp only [Expr.eval, ActiveProgs.ksSIdx, ActiveProgs.hv, ActiveProgs.HExt.wk,
                envGet_zero, envGet_succ] at hsMinEq
              subst hsMinEq
              obtain ⟨randSs, hRandSs, hRes⟩ := mem_gsupp_bind hRes
              have hRandEq := mem_gsupp_pure hRandSs
              dsimp only [Expr.eval, ActiveProgs.ksRandSs, ActiveProgs.hv, ActiveProgs.HExt.wk,
                envGet_zero, envGet_succ] at hRandEq
              subst hRandEq
              obtain ⟨evRes, hEv, hret⟩ := mem_gsupp_bind hRes
              have he := mem_gsupp_pure hret; subst he
              dsimp only [InitPlugPost, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk,
                envGet_zero, envGet_succ]
              have hBWf := hI.spksWf bHit hBMem
              have hSlWf := hBWf.2.2.2.2.2.2.2.2.2 slot hSlMem
              have hMinWf := hBWf.2.2.2.2.2.2.2.2.2 slotMin hMinMem
              have hEvP := evalSlotKdfPrfC_post hA hChal ⟨hI, hH⟩ _ _ _ _ _ _ _ _ _
                (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hEqSt)
                (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hBWf.2.2.1)
                (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hMinWf.1)
                (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hD1)
                (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hD2)
                (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hD3)
                (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hD4) hEv
              refine ⟨hSlWf.2.1, hEvP.1, hEvP.2.1,
                le_trans hEvP.2.2.1 (by omega), hEvP.2.2.2.1,
                fun hh => ⟨by rw [(hH hh).spksCt bHit hBMem slot hSlMem], (hEvP.2.2.2.2 hh).1,
                  (hEvP.2.2.2.2 hh).2⟩⟩

private theorem hkdfPrfDecPlug_post {A : AnsPred pqHkdfPrfIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon)
    (hChal : ∀ c x y, A (.inr c) x y → DrKeyLenLe B y ∧ (isHon = true → DrKeyLenLe 32 y))
    {S : Setup} {b : QueryBudget} {maxChal : ℕ}
    {st : (hndlStateT S).denote} (hSt : StateOK S b maxChal B false isHon st)
    {Δ : List (Ty pqAtomicSig)} (stv : Var Δ (hndlStateT S)) (bv : Var Δ spkEntryT)
    (hv0 : Var Δ hdrT) (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ)
    (hEqSt : ρ.get stv = st) (hBMem : ∃ k, (k, ρ.get bv) ∈ vSpks st)
    (hD1 : (ρ.get d1).length ≤ B) (hD2 : (ρ.get d2).length ≤ B) (hD3 : (ρ.get d3).length ≤ B)
    (hD4 : ∀ x, ρ.get d4? = some x → x.length ≤ B)
    {res : Option (drKeyT : Ty pqAtomicSig).denote × ℕ × List prfCacheEntryT.denote}
    (hRes : res ∈ gsupp pqHkdfPrfIface A
      (wireEval (hkdfPrfDecPlug S b stv bv hv0 d1 d2 d3 d4?) ρ)) :
    DecPlugPost S b maxChal B isHon st res := by
  obtain ⟨hI, hH⟩ := hSt
  have hCacheStay : (vPrfCache st).length ≤ vSendCnt st + (vRecvCnt st + 1) := by
    have := hI.prfLen; omega
  simp only [hkdfPrfDecPlug, caseOptV, wireEval] at hRes
  cases hFM : (eFirstSlot (activeMSend S b) _ _).eval ρ with
  | none =>
      rw [hFM] at hRes; dsimp only at hRes
      obtain ⟨ss?, -, hRes⟩ := mem_gsupp_bind hRes
      dsimp only [caseOptV, wireEval, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk,
        envGet_zero, envGet_succ] at hRes
      cases ss? with
      | none =>
          have he := mem_gsupp_pure hRes; subst he
          dsimp only [DecPlugPost, Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
            ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
          rw [hEqSt]
          refine ⟨hI.remLe, fun _ => rfl, hCacheStay, hI.prfWf, (fun _ hM => nomatch hM),
            fun hh => ⟨(fun _ hM => nomatch hM), (hH hh).prfDk32⟩⟩
      | some ss =>
          obtain ⟨dk, hDk, hret⟩ := mem_gsupp_bind hRes
          have he := mem_gsupp_pure hret; subst he
          dsimp only [DecPlugPost, Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stPrfCache,
            ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, envGet_zero, envGet_succ]
          rw [hEqSt]
          have hDkB := mem_gsupp_deriveRealHkdfC hA _ _ _ _ _ _ hDk
          refine ⟨hI.remLe, (fun hM => nomatch hM), hCacheStay, hI.prfWf,
            fun _ hEq => by injection hEq with hEq'; subst hEq'; exact hDkB.1,
            fun hh => ⟨fun _ hEq => by injection hEq with hEq'; subst hEq'; exact hDkB.2 hh,
              (hH hh).prfDk32⟩⟩
  | some slotMin =>
      rw [hFM] at hRes; dsimp only at hRes
      obtain ⟨kB, hBIn⟩ := hBMem
      have hMinMem : slotMin ∈ (ρ.get bv).2.2.2.2 := mem_of_eFirstSlot_some hFM
      obtain ⟨bIdx, hbIdx, hRes⟩ := mem_gsupp_bind hRes
      have hbIdxEq := mem_gsupp_pure hbIdx
      dsimp only [Expr.eval, ActiveProgs.seBIdx, ActiveProgs.hv, ActiveProgs.HExt.wk,
        envGet_zero, envGet_succ] at hbIdxEq
      subst hbIdxEq
      obtain ⟨sMin, hsMin, hRes⟩ := mem_gsupp_bind hRes
      have hsMinEq := mem_gsupp_pure hsMin
      dsimp only [Expr.eval, ActiveProgs.ksSIdx, ActiveProgs.hv, ActiveProgs.HExt.wk,
        envGet_zero, envGet_succ] at hsMinEq
      subst hsMinEq
      obtain ⟨randSs, hRandSs, hRes⟩ := mem_gsupp_bind hRes
      have hRandEq := mem_gsupp_pure hRandSs
      dsimp only [Expr.eval, ActiveProgs.ksRandSs, ActiveProgs.hv, ActiveProgs.HExt.wk,
        envGet_zero, envGet_succ] at hRandEq
      subst hRandEq
      obtain ⟨⟨evDk, evRem, evCache⟩, hEv, hret⟩ := mem_gsupp_bind hRes
      have he := mem_gsupp_pure hret; subst he
      dsimp only [DecPlugPost, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk,
        envGet_zero, envGet_succ]
      have hBWf := hI.spksWf (kB, ρ.get bv) hBIn
      have hMinWf := hBWf.2.2.2.2.2.2.2.2.2 slotMin hMinMem
      have hEvP := evalSlotKdfPrfC_post hA hChal ⟨hI, hH⟩ _ _ _ _ _ _ _ _ _
        (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hEqSt)
        (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hBWf.2.2.1)
        (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hMinWf.1)
        (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hD1)
        (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hD2)
        (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hD3)
        (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk, envGet_zero, envGet_succ] using hD4) hEv
      refine ⟨hEvP.2.1, (fun hM => nomatch hM), le_trans hEvP.2.2.1 (by omega), hEvP.2.2.2.1,
        fun _ hEq => Option.some.inj hEq ▸ hEvP.1,
        fun hh => ⟨fun _ hEq => Option.some.inj hEq ▸ (hEvP.2.2.2.2 hh).1,
          (hEvP.2.2.2.2 hh).2⟩⟩

private theorem wireEval_wk1 {C : ChallengerOracle} {A B : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (pqAuthChalIface C) (A :: Γ) R) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    wireEval (compRename wkRen1 c) (.cons a (.cons b ρ)) = wireEval c (.cons a ρ) :=
  wireEval_rename c wkRen1 (.cons a ρ) (.cons a (.cons b ρ)) (fun v => by cases v <;> rfl)

/-- Generic `dispatchKeyIndQ` projection onto the 14 arms under `wireEval`. -/
private theorem mem_gsupp_dispatchKeyIndQ {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    (S : Setup) {R : Ty pqAtomicSig}
    {a1 : Comp pqAtomicOps (pqAuthChalIface C) [FinT S.N_id, hndlStateT S, keyIndQT S] R}
    {a2 : Comp pqAtomicOps (pqAuthChalIface C) [FinT S.N_id, hndlStateT S, keyIndQT S] R}
    {a3 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (FinT S.N_id) (FinT S.N_recv), hndlStateT S, keyIndQT S] R}
    {a4 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk)), hndlStateT S, keyIndQT S] R}
    {a5 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (FinT S.N_id) (.prod (FinT S.N_send_opk) bundleT), hndlStateT S, keyIndQT S] R}
    {a6 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (FinT S.N_id) (.prod (FinT S.N_send_no_opk) bundleT), hndlStateT S, keyIndQT S] R}
    {a7 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_opk) hdrT)), hndlStateT S, keyIndQT S] R}
    {a8 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_no_opk) hdrT)), hndlStateT S, keyIndQT S] R}
    {a9 : Comp pqAtomicOps (pqAuthChalIface C) [sidT S, hndlStateT S, keyIndQT S] R}
    {a10 : Comp pqAtomicOps (pqAuthChalIface C) [PB 192, hndlStateT S, keyIndQT S] R}
    {a11 : Comp pqAtomicOps (pqAuthChalIface C) [.unit, hndlStateT S, keyIndQT S] R}
    {a12 : Comp pqAtomicOps (pqAuthChalIface C) [sidT S, hndlStateT S, keyIndQT S] R}
    {a13 : Comp pqAtomicOps (pqAuthChalIface C) [PB 32, hndlStateT S, keyIndQT S] R}
    {a14 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (FinT S.N_id) (FinT S.N_recv), hndlStateT S, keyIndQT S] R}
    {st : (hndlStateT S).denote} (q : KeyIndQuery S) {v : R.denote}
    (hv : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (dispatchKeyIndQ S (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    match q with
    | .initPrin u => v ∈ gsupp (pqAuthChalIface C) A (wireEval a1 (.cons u (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .corruptIK u => v ∈ gsupp (pqAuthChalIface C) A (wireEval a2 (.cons u (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .genSPK u j => v ∈ gsupp (pqAuthChalIface C) A (wireEval a3 (.cons (u, j) (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .genOPK u j o => v ∈ gsupp (pqAuthChalIface C) A (wireEval a4 (.cons (u, j, o) (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .initiateOPK u i bu => v ∈ gsupp (pqAuthChalIface C) A (wireEval a5 (.cons (u, i, bundleV bu) (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .initiateNoOPK u i bu => v ∈ gsupp (pqAuthChalIface C) A (wireEval a6 (.cons (u, i, bundleV bu) (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .acceptOPK k j o hdr => v ∈ gsupp (pqAuthChalIface C) A (wireEval a7 (.cons (k, j, o, hdrV hdr) (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .acceptNoOPK k j l hdr => v ∈ gsupp (pqAuthChalIface C) A (wireEval a8 (.cons (k, j, l, hdrV hdr) (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .testSession sid => v ∈ gsupp (pqAuthChalIface C) A (wireEval a9 (.cons (sidV sid) (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .roQuery sec => v ∈ gsupp (pqAuthChalIface C) A (wireEval a10 (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .revealDhSecrets => v ∈ gsupp (pqAuthChalIface C) A (wireEval a11 (.cons () (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .revealSessionKey sid => v ∈ gsupp (pqAuthChalIface C) A (wireEval a12 (.cons (sidV sid) (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .registerKey sk => v ∈ gsupp (pqAuthChalIface C) A (wireEval a13 (.cons sk (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))))
    | .revealSpkSk u j => v ∈ gsupp (pqAuthChalIface C) A (wireEval a14 (.cons (u, j) (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) := by
  cases q <;> (
    dsimp only [dispatchKeyIndQ, wireEval, pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec,
      _root_.ReductionDsl.keyIndQenc, Expr.eval, envGet_zero, envGet_succ] at hv
    try simp only [wireEval_wk1] at hv
    exact hv)

/-- Full `handle` invariant preservation for `hndlKemCcaHandleC` (both native `B = 14563` and
honest `B = 3168`). -/
theorem hndlKemCcaHandleC_inv_of {A : AnsPred pqKemCcaIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon) (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {maxChal : ℕ} {st : (hndlStateT S).denote}
    (hSt : StateOK S b maxChal B true isHon st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface A
      (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B true isHon v.2 := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  have hD := mem_gsupp_dispatchKeyIndQ S q hv
  cases q with
  | initPrin u => exact initPrinArm_inv hA hSt (le_of_lt u.isLt) hD
  | corruptIK u => exact corruptIKArm_inv hSt hB32 hD
  | genSPK u j => exact genSpkArm_inv hA hSt ⟨le_of_lt u.isLt, le_of_lt j.isLt⟩ hD
  | genOPK u j o => exact genOPKArm_inv hA hSt ⟨le_of_lt u.isLt, le_of_lt j.isLt, le_of_lt o.isLt⟩ hD
  | initiateOPK u i bu =>
      exact initiateCoreC_inv hA true hSt
        (fun stv buv d1 d2 d3 d4? ρ res? hR hEq _ _ _ _ =>
          kemCcaInitPlug_post hA hSt stv buv d1 d2 d3 d4? ρ hEq hR) hD
  | initiateNoOPK u i bu =>
      exact initiateCoreC_inv hA false hSt
        (fun stv buv d1 d2 d3 d4? ρ res? hR hEq _ _ _ _ =>
          kemCcaInitPlug_post hA hSt stv buv d1 d2 d3 d4? ρ hEq hR) hD
  | acceptOPK k j o hdr =>
      exact acceptCoreC_inv hA true hSt
        (fun stv bv hv0 d1 d2 d3 d4? ρ res hR hEq _ _ _ _ _ =>
          kemCcaDecPlug_post hA hSt stv bv hv0 d1 d2 d3 d4? ρ hEq hR) hD
        (fun vq ρ hq => by
          dsimp only [Expr.eval, eFinVal, pqOp, pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.eval]
          rw [hq]; exact le_of_lt o.isLt)
  | acceptNoOPK k j l hdr =>
      exact acceptCoreC_inv hA false hSt
        (fun stv bv hv0 d1 d2 d3 d4? ρ res hR hEq _ _ _ _ _ =>
          kemCcaDecPlug_post hA hSt stv bv hv0 d1 d2 d3 d4? ρ hEq hR) hD
        (fun vq ρ hq => by
          dsimp only [Expr.eval, eFinVal, pqOp, pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.eval]
          rw [hq]; exact le_of_lt l.isLt)
  | testSession sid => exact testSessionArm_inv hSt hD
  | roQuery sec => exact roQueryArm_inv hA roMode hSt hD
  | revealDhSecrets => exact revealDhSecretsArm_inv allowRevealDh hSt hD
  | revealSessionKey sid => exact revealSessionKeyArm_inv hSt hD
  | registerKey sk => exact registerKeyArm_inv hA hSt hD
  | revealSpkSk u j => exact revealSpkSkArm_inv hSt hB32 hD

/-- Full `handle` invariant preservation for `hndlHkdfPrfHandleC` (both native `B = 14563` and
honest `B = 3168`). -/
theorem hndlHkdfPrfHandleC_inv_of {A : AnsPred pqHkdfPrfIface} {B : ℕ} {isHon : Bool}
    (hA : PrimAnsBounds A B isHon)
    (hChal : ∀ c x y, A (.inr c) x y → DrKeyLenLe B y ∧ (isHon = true → DrKeyLenLe 32 y))
    (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {maxChal : ℕ} {st : (hndlStateT S).denote}
    (hSt : StateOK S b maxChal B false isHon st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface A
      (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    RespOK S b B isHon v.1 ∧ StateOK S b maxChal B false isHon v.2 := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ 3168) hA.b3168
  have hD := mem_gsupp_dispatchKeyIndQ S q hv
  cases q with
  | initPrin u => exact initPrinArm_inv hA hSt (le_of_lt u.isLt) hD
  | corruptIK u => exact corruptIKArm_inv hSt hB32 hD
  | genSPK u j => exact genSpkArm_inv hA hSt ⟨le_of_lt u.isLt, le_of_lt j.isLt⟩ hD
  | genOPK u j o => exact genOPKArm_inv hA hSt ⟨le_of_lt u.isLt, le_of_lt j.isLt, le_of_lt o.isLt⟩ hD
  | initiateOPK u i bu =>
      exact initiateCoreC_inv hA true hSt
        (fun stv buv d1 d2 d3 d4? ρ res? hR hEq h1 h2 h3 h4 =>
          hkdfPrfInitPlug_post hA hChal hSt stv buv d1 d2 d3 d4? ρ hEq h1 h2 h3 h4 hR) hD
  | initiateNoOPK u i bu =>
      exact initiateCoreC_inv hA false hSt
        (fun stv buv d1 d2 d3 d4? ρ res? hR hEq h1 h2 h3 h4 =>
          hkdfPrfInitPlug_post hA hChal hSt stv buv d1 d2 d3 d4? ρ hEq h1 h2 h3 h4 hR) hD
  | acceptOPK k j o hdr =>
      exact acceptCoreC_inv hA true hSt
        (fun stv bv hv0 d1 d2 d3 d4? ρ res hR hEq hBM h1 h2 h3 h4 =>
          hkdfPrfDecPlug_post hA hChal hSt stv bv hv0 d1 d2 d3 d4? ρ hEq hBM h1 h2 h3 h4 hR) hD
        (fun vq ρ hq => by
          dsimp only [Expr.eval, eFinVal, pqOp, pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.eval]
          rw [hq]; exact le_of_lt o.isLt)
  | acceptNoOPK k j l hdr =>
      exact acceptCoreC_inv hA false hSt
        (fun stv bv hv0 d1 d2 d3 d4? ρ res hR hEq hBM h1 h2 h3 h4 =>
          hkdfPrfDecPlug_post hA hChal hSt stv bv hv0 d1 d2 d3 d4? ρ hEq hBM h1 h2 h3 h4 hR) hD
        (fun vq ρ hq => by
          dsimp only [Expr.eval, eFinVal, pqOp, pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.eval]
          rw [hq]; exact le_of_lt l.isLt)
  | testSession sid => exact testSessionArm_inv hSt hD
  | roQuery sec => exact roQueryArm_inv hA roMode hSt hD
  | revealDhSecrets => exact revealDhSecretsArm_inv allowRevealDh hSt hD
  | revealSessionKey sid => exact revealSessionKeyArm_inv hSt hD
  | registerKey sk => exact registerKeyArm_inv hA hSt hD
  | revealSpkSk u j => exact revealSpkSkArm_inv hSt hB32 hD

/-! ### 4.1. Concrete Native (`14563`) & Honest (`3168`) Specializations + `reSampC` Transfer -/

private theorem mem_gsupp_bind_iff_loc {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α β : Type} {m : OracleComp (unifSpec + wireSpec I) α}
    {k : α → OracleComp (unifSpec + wireSpec I) β} {v : β} :
    v ∈ gsupp I A (m >>= k) ↔ ∃ x ∈ gsupp I A m, v ∈ gsupp I A (k x) := by
  refine ⟨mem_gsupp_bind, fun ⟨x, hx, hv⟩ => ?_⟩
  change some v ∈ support (simulateQ (ansGuard I A) (m >>= k)).run
  simp only [simulateQ_bind, OptionT.run_bind, Option.elimM, mem_support_bind_iff]
  exact ⟨some x, hx, hv⟩

private theorem gsupp_wireCoins_eq_loc {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (A : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A (simulateQ (wireCoins I) p) = support p := by
  apply Set.Subset.antisymm (gsupp_coins_subset A p)
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro y hy
    cases Set.mem_singleton_iff.mp (by simpa [support_pure] using hy)
    simp [gsupp]
  | query_bind u mx ih =>
    intro y hy
    rw [mem_support_bind_iff] at hy
    obtain ⟨v, _, hy'⟩ := hy
    change some y ∈ support (simulateQ (ansGuard I A)
      (liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
        fun z => simulateQ (wireCoins I) (mx z))).run
    rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
    exact ⟨v, by simp [support_liftM], ih v hy'⟩

/-- Exact `gsupp` transfer across `reSampC` whenever `f` preserves sampler `support`. -/
theorem gsupp_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      gsupp (reSampI I f) (fun g x y => A g x y) (wireEval (reSampC f c) ρ) =
        gsupp I A (wireEval c ρ) := by
  intro Γ t c
  induction c with
  | ret e => intro ρ; ext v; simp [reSampC, wireEval, gsupp]
  | bind c k ihc ihk =>
    intro ρ; ext v; dsimp only [reSampC, wireEval]
    simp only [mem_gsupp_bind_iff_loc, ihc ρ, ihk]
  | ite b _ _ ihc ihd =>
    intro ρ; dsimp only [reSampC, wireEval]; cases b.eval ρ <;> [exact ihd ρ; exact ihc ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ; dsimp only [reSampC, wireEval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr =>
    intro ρ; dsimp only [reSampC, wireEval]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | sample s e =>
    intro ρ
    exact (gsupp_wireCoins_eq_loc (reSampI I f) (fun g x y => A g x y) (f s (e.eval ρ))).trans
      ((hsupp s (e.eval ρ)).trans (gsupp_wireCoins_eq_loc I A (I.smp.samp s (e.eval ρ))).symm)
  | query g e => intro _; rfl
  | iter n e body ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    have hloop : ∀ k,
        gsupp (reSampI I f) (fun g x y => A g x y)
          (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ)) =
        gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) := by
      intro k
      induction k with
      | zero => ext v; simp [iterM, gsupp]
      | succ k' ihk =>
        ext v
        rw [Computational.Proofs.WordRAM.Compile.CompIter.iterM_succ',
          Computational.Proofs.WordRAM.Compile.CompIter.iterM_succ']
        simp only [mem_gsupp_bind_iff_loc, ihk, ih]
    exact hloop n
  | findM K l _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => ext v; simp [findML, gsupp]
    | cons x xs ihxs =>
      ext v; dsimp only [findML]
      simp only [mem_gsupp_bind_iff_loc, ih (.cons x ρ)]
      refine exists_congr fun b => and_congr_right fun _ => ?_
      cases b <;> [simp only [Bool.false_eq_true, ↓reduceIte, ihxs];
        simp only [↓reduceIte, gsupp, simulateQ_pure, OptionT.run_pure, support_pure]]
  | anyM K l _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => ext v; simp [anyML, gsupp]
    | cons x xs ihxs =>
      ext v; dsimp only [anyML]
      simp only [mem_gsupp_bind_iff_loc, ih (.cons x ρ)]
      refine exists_congr fun b => and_congr_right fun _ => ?_
      cases b <;> [simp only [Bool.false_eq_true, ↓reduceIte, ihxs];
        simp only [↓reduceIte, gsupp, simulateQ_pure, OptionT.run_pure, support_pure]]
  | mapM K l _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => ext v; simp [mapML, gsupp]
    | cons x xs ihxs =>
      ext v; dsimp only [mapML]
      simp only [mem_gsupp_bind_iff_loc, ih (.cons x ρ), ihxs]
      exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
        and_congr_right fun _ => by simp [gsupp]
  | consumeFirstM K l _ _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => ext v; simp [consumeFirstML, gsupp]
    | cons x xs ihxs =>
      ext v; dsimp only [consumeFirstML]
      simp only [mem_gsupp_bind_iff_loc, ih (.cons x ρ)]
      refine exists_congr fun b => and_congr_right fun _ => ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_gsupp_bind_iff_loc, ihxs]
        exact exists_congr fun _ => and_congr_right fun _ => by simp [gsupp]
      · simp [gsupp]
  | foldM K l z body ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    have hloop : ∀ xs acc,
        gsupp (reSampI I f) (fun g x y => A g x y)
          (foldML (fun x acc => wireEval (reSampC f body) (.cons x (.cons acc ρ))) acc xs) =
        gsupp I A
          (foldML (fun x acc => wireEval body (.cons x (.cons acc ρ))) acc xs) := by
      intro xs
      induction xs with
      | nil => intro acc; ext v; simp [foldML, gsupp]
      | cons x xs' ihxs =>
        intro acc; ext v; dsimp only [foldML]
        simp only [mem_gsupp_bind_iff_loc, ih (.cons x (.cons acc ρ)), ihxs]
    exact hloop ((l.eval ρ).take K) (z.eval ρ)

/-- Exact `compFitsW` transfer across `reSampC` whenever `f` preserves sampler `support`. -/
theorem compFitsW_reSampC_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compFitsW (I := reSampI I f) w enc (fun g x y => A g x y) (reSampC f c) ρ ↔
        compFitsW w enc A c ρ := by
  intro Γ t c
  induction c with
  | ret _ | query _ _ => intro _; exact Iff.rfl
  | sample s e =>
    intro ρ
    dsimp only [reSampC, compFitsW, reSampI]
    rw [hsupp s (e.eval ρ)]
  | bind c k ihc ihk =>
    intro ρ
    dsimp only [reSampC, compFitsW]
    rw [ihc ρ, gsupp_reSampC_eq f hsupp A c ρ]
    exact and_congr_right fun _ => forall₂_congr fun x _ => and_congr_right fun _ => ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    intro ρ; dsimp only [reSampC, compFitsW]; cases b.eval ρ <;> simp [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ; dsimp only [reSampC, compFitsW]
    cases e.eval ρ <;> [exact and_congr_right fun _ => ihn ρ; exact and_congr_right fun _ => ihs _]
  | caseSum e _ _ ihl ihr =>
    intro ρ; dsimp only [reSampC, compFitsW]
    cases e.eval ρ <;> [exact and_congr_right fun _ => ihl _; exact and_congr_right fun _ => ihr _]
  | iter n e body ih =>
    intro ρ; dsimp only [reSampC, compFitsW]
    have hloop : ∀ j,
        gsupp (reSampI I f) (fun g x y => A g x y)
          (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) j (e.eval ρ)) =
        gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) := by
      intro j
      simpa [reSampC, wireEval] using gsupp_reSampC_eq f hsupp A (.iter j e body) ρ
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j _ => ?_
    rw [hloop j]
    exact forall₂_congr fun a _ => and_congr_right fun _ => ih (.cons a ρ)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    intro ρ; dsimp only [reSampC, compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ => ih (.cons x ρ)
  | consumeFirstM _ _ _ _ ih =>
    intro ρ; dsimp only [reSampC, compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun x _ => and_congr_left fun _ => ih (.cons x ρ)
  | foldM K l z body ih =>
    intro ρ; dsimp only [reSampC, compFitsW]
    have hloop : ∀ j,
        gsupp (reSampI I f) (fun g x y => A g x y)
          (foldML (fun x acc => wireEval (reSampC f body) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) =
        gsupp I A
          (foldML (fun x acc => wireEval body (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) := by
      intro j
      simpa [reSampC, wireEval] using gsupp_reSampC_eq f hsupp A (.foldM j l z body) ρ
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun j _ => forall₂_congr fun x _ => ?_
    rw [hloop j]
    exact forall₂_congr fun acc _ => and_congr_right fun _ => ih (.cons x (.cons acc ρ))

theorem pqBaseSampFn_supp_kemCca {w : ℕ} (hw0 : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw0 s x) = support (pqKemCcaIface.smp.samp s x) := fun s x =>
  OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)

theorem pqBaseSampFn_supp_hkdfPrf {w : ℕ} (hw0 : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw0 s x) = support (pqHkdfPrfIface.smp.samp s x) := fun s x =>
  OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)

theorem hndlKemCcaHandleC_native_inv (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface (hndlKemCcaNativeAns keyIndAnsCap)
      (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespInv S b 14563 v.1 ∧ HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 v.2 :=
  let h := hndlKemCcaHandleC_inv_of kemCcaNative_primAnsBounds S b roMode allowRevealDh
    ⟨hSt, fun hf => nomatch hf⟩ q hv
  ⟨h.1.1, h.2.1⟩

theorem hndlKemCcaHandleC_honest_inv (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {st : (hndlStateT S).denote}
    (hSt : StateOK S b (hndlKemDecQueryBudget S b) 3168 true true st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface hndlKemCcaHonestAns
      (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespHonest S b v.1 ∧ StateOK S b (hndlKemDecQueryBudget S b) 3168 true true v.2 :=
  let h := hndlKemCcaHandleC_inv_of kemCcaHonest_primAnsBounds S b roMode allowRevealDh hSt q hv
  ⟨h.1.2 rfl, h.2⟩

theorem hndlHkdfPrfHandleC_native_inv (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface (hndlHkdfPrfNativeAns keyIndAnsCap)
      (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespInv S b 14563 v.1 ∧ HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 v.2 :=
  let h := hndlHkdfPrfHandleC_inv_of hkdfPrfNative_primAnsBounds
    (fun _ _ _ h => ⟨hkdfPrfAnsByteBound_of_native h, fun hf => nomatch hf⟩)
    S b roMode allowRevealDh ⟨hSt, fun hf => nomatch hf⟩ q hv
  ⟨h.1.1, h.2.1⟩

theorem hndlHkdfPrfHandleC_honest_inv (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    {st : (hndlStateT S).denote}
    (hSt : StateOK S b (hndlHkdfPrfQueryBudget S b) 3168 false true st) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface hndlHkdfPrfHonestAns
      (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespHonest S b v.1 ∧ StateOK S b (hndlHkdfPrfQueryBudget S b) 3168 false true v.2 :=
  let h := hndlHkdfPrfHandleC_inv_of hkdfPrfHonest_primAnsBounds
    (fun c _ ⟨r, c', p⟩ h => by
      cases c <;> (
        dsimp only [hndlHkdfPrfHonestAns, DrKeyLenLe] at h ⊢
        exact ⟨⟨by omega, by omega, by omega⟩, fun _ => ⟨by omega, by omega, by omega⟩⟩))
    S b roMode allowRevealDh hSt q hv
  ⟨h.1.2 rfl, h.2⟩

theorem gsupp_reSampC_kemCca_eq {w : ℕ} (hw0 : 0 < w) (A : AnsPred pqKemCcaIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqKemCcaIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqKemCcaIface (pqBaseSampFn w hw0)) A
        (wireEval (reSampC (pqBaseSampFn w hw0) c) ρ) =
      gsupp pqKemCcaIface A (wireEval c ρ) :=
  gsupp_reSampC_eq (pqBaseSampFn w hw0) (pqBaseSampFn_supp_kemCca hw0) A c ρ

theorem gsupp_reSampC_hkdfPrf_eq {w : ℕ} (hw0 : 0 < w) (A : AnsPred pqHkdfPrfIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqHkdfPrfIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)) A
        (wireEval (reSampC (pqBaseSampFn w hw0) c) ρ) =
      gsupp pqHkdfPrfIface A (wireEval c ρ) :=
  gsupp_reSampC_eq (pqBaseSampFn w hw0) (pqBaseSampFn_supp_hkdfPrf hw0) A c ρ

theorem compFitsW_reSampC_kemCca_iff {w : ℕ} (hw0 : 0 < w)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqKemCcaIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqKemCcaIface Γ t) (ρ : Env Γ) :
    compFitsW (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0)) w enc A
        (reSampC (pqBaseSampFn w hw0) c) ρ ↔
      compFitsW w enc A c ρ :=
  compFitsW_reSampC_iff (pqBaseSampFn w hw0) (pqBaseSampFn_supp_kemCca hw0) A c ρ

theorem compFitsW_reSampC_hkdfPrf_iff {w : ℕ} (hw0 : 0 < w)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqHkdfPrfIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqHkdfPrfIface Γ t) (ρ : Env Γ) :
    compFitsW (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)) w enc A
        (reSampC (pqBaseSampFn w hw0) c) ρ ↔
      compFitsW w enc A c ρ :=
  compFitsW_reSampC_iff (pqBaseSampFn w hw0) (pqBaseSampFn_supp_hkdfPrf hw0) A c ρ

/-! ### 4.2. Generic Syntactic Sum-Tag Soundness & Query-Matched Tag Theorems -/

/-- Semantic tag predicate along a right-nested sum type `t`. -/
@[expose] def valSumTagOK (allow : ℕ → Bool) :
    ℕ → (t : Ty pqAtomicSig) → t.denote → Prop
  | d, .sum _ _, .inl _ => allow d = true
  | d, .sum _ b, .inr y => valSumTagOK allow (d + 1) b y
  | d, .unit, _ | d, .bool, _ | d, .nat, _ | d, .base _, _
  | d, .prod _ _, _ | d, .opt _, _ | d, .list _, _ | d, .tbl _, _ => allow d = true

@[expose] def nonSumAllow (allow : ℕ → Bool) (d : ℕ) : Ty pqAtomicSig → Bool
  | .sum _ _ => false
  | _ => allow d

private theorem valSumTagOK_of_nonSum {allow : ℕ → Bool} {d : ℕ} {t : Ty pqAtomicSig}
    (x : t.denote) (h : nonSumAllow allow d t = true) :
    valSumTagOK allow d t x := by
  cases t with
  | sum _ _ => simp [nonSumAllow] at h
  | unit | bool | nat | base _ | prod _ _ | opt _ | list _ | tbl _ => exact h

/-- Semantic output-pair tag predicate for unrestricted type `t`. -/
@[expose] def ValOutTagOK (allow : ℕ → Bool) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .prod (.sum a b) _, (r, _) => valSumTagOK allow 0 (.sum a b) r
  | _, _ => True

private theorem valOutTagOK_pair {allow : ℕ → Bool} {a b : Ty pqAtomicSig}
    (x : a.denote) (y : b.denote) (h : valSumTagOK allow 0 a x) :
    ValOutTagOK allow (.prod a b) (x, y) := by
  cases a with
  | sum _ _ => exact h
  | unit | bool | nat | base _ | prod _ _ | opt _ | list _ | tbl _ => trivial

/-- Syntactic expression checker ensuring `e` only builds sum-chain tags satisfying `allow`. -/
@[expose] def exprSumTagOK (allow : ℕ → Bool) :
    ℕ → {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Bool
  | d, _, _, .ite _ a b => exprSumTagOK allow d a && exprSumTagOK allow d b
  | d, _, _, .caseOpt _ a b => exprSumTagOK allow d a && exprSumTagOK allow d b
  | d, _, _, .caseSum _ a b => exprSumTagOK allow d a && exprSumTagOK allow d b
  | d, _, _, .letE _ b => exprSumTagOK allow d b
  | d, _, _, .inl _ => allow d
  | d, _, _, .inr x => exprSumTagOK allow (d + 1) x
  | d, _, t, _ => nonSumAllow allow d t

theorem exprSumTagOK_sound (allow : ℕ → Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (e : Expr pqAtomicOps Γ t) (d : ℕ) (ρ : Env Γ),
      exprSumTagOK allow d e = true → valSumTagOK allow d t (e.eval ρ) := by
  intro Γ t e
  induction e with
  | ite c a b _ iha ihb =>
      intro d ρ h
      simp only [exprSumTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]
      cases c.eval ρ
      · exact ihb d ρ h.2
      · exact iha d ρ h.1
  | caseOpt o a b _ iha ihb =>
      intro d ρ h
      simp only [exprSumTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]
      cases o.eval ρ
      · exact iha d ρ h.1
      · exact ihb d _ h.2
  | caseSum s a b _ iha ihb =>
      intro d ρ h
      simp only [exprSumTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]
      cases s.eval ρ
      · exact iha d _ h.1
      · exact ihb d _ h.2
  | letE _ b _ ihb =>
      intro d ρ h
      exact ihb d _ h
  | inl _ =>
      intro d ρ h
      exact h
  | inr x ihx =>
      intro d ρ h
      exact ihx (d + 1) ρ h
  | _ =>
      intro d ρ h
      exact valSumTagOK_of_nonSum _ h

/-- Syntactic pair-expression checker ensuring `.fst` builds a sum tag satisfying `allow`. -/
@[expose] def exprOutTagOK (allow : ℕ → Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Bool
  | _, _, .pair r _ => exprSumTagOK allow 0 r
  | _, _, .ite _ a b => exprOutTagOK allow a && exprOutTagOK allow b
  | _, _, .caseOpt _ a b => exprOutTagOK allow a && exprOutTagOK allow b
  | _, _, .caseSum _ a b => exprOutTagOK allow a && exprOutTagOK allow b
  | _, _, .letE _ b => exprOutTagOK allow b
  | _, _, _ => false

theorem exprOutTagOK_sound (allow : ℕ → Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      exprOutTagOK allow e = true → ValOutTagOK allow t (e.eval ρ) := by
  intro Γ t e
  induction e with
  | pair r _ _ _ =>
      intro ρ h
      exact valOutTagOK_pair _ _ (exprSumTagOK_sound allow r 0 ρ h)
  | ite c a b _ iha ihb =>
      intro ρ h
      simp only [exprOutTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]
      cases c.eval ρ
      · exact ihb ρ h.2
      · exact iha ρ h.1
  | caseOpt o a b _ iha ihb =>
      intro ρ h
      simp only [exprOutTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]
      cases o.eval ρ
      · exact iha ρ h.1
      · exact ihb _ h.2
  | caseSum s a b _ iha ihb =>
      intro ρ h
      simp only [exprOutTagOK, Bool.and_eq_true] at h
      dsimp only [Expr.eval]
      cases s.eval ρ
      · exact iha _ h.1
      · exact ihb _ h.2
  | letE _ b _ ihb =>
      intro ρ h
      exact ihb _ h
  | _ =>
      intro ρ h
      simp [exprOutTagOK] at h

/-- Syntactic computation checker ensuring every returned `(r, st)` has sum tag in `allow`. -/
@[expose] def compOutTagOK {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (allow : ℕ → Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Bool
  | _, _, .ret e => exprOutTagOK allow e
  | _, _, .bind _ k => compOutTagOK allow k
  | _, _, .ite _ a b => compOutTagOK allow a && compOutTagOK allow b
  | _, _, .caseOpt _ a b => compOutTagOK allow a && compOutTagOK allow b
  | _, _, .caseSum _ a b => compOutTagOK allow a && compOutTagOK allow b
  | _, _, _ => false

theorem compOutTagOK_sound {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (allow : ℕ → Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      compOutTagOK allow c = true →
      ∀ v ∈ gsupp I A (wireEval c ρ), ValOutTagOK allow t v := by
  intro Γ t c
  induction c with
  | ret e =>
      intro ρ h v hv
      rw [mem_gsupp_pure hv]
      exact exprOutTagOK_sound allow e ρ h
  | bind _ k _ ihk =>
      intro ρ h v hv
      obtain ⟨x, _, hv'⟩ := mem_gsupp_bind hv
      exact ihk (.cons x ρ) h v hv'
  | ite b c d ihc ihd =>
      intro ρ h v hv
      simp only [compOutTagOK, Bool.and_eq_true] at h
      dsimp only [wireEval] at hv
      cases hb : b.eval ρ <;> rw [hb] at hv
      · exact ihd ρ h.2 v (by simpa using hv)
      · exact ihc ρ h.1 v (by simpa using hv)
  | caseOpt o a b iha ihb =>
      intro ρ h v hv
      simp only [compOutTagOK, Bool.and_eq_true] at h
      dsimp only [wireEval] at hv
      cases ho : o.eval ρ <;> rw [ho] at hv
      · dsimp only at hv; exact iha ρ h.1 v hv
      · dsimp only at hv; exact ihb _ h.2 v hv
  | caseSum s a b iha ihb =>
      intro ρ h v hv
      simp only [compOutTagOK, Bool.and_eq_true] at h
      dsimp only [wireEval] at hv
      cases hs : s.eval ρ <;> rw [hs] at hv
      · dsimp only at hv; exact iha _ h.1 v hv
      · dsimp only at hv; exact ihb _ h.2 v hv
  | _ =>
      intro ρ h
      simp [compOutTagOK] at h

@[expose] def keyIndAllowFn (allowBig allowDh : Bool) (d : ℕ) : Bool :=
  if d == 4 || d == 5 || d == 6 then allowBig
  else if d == 9 then allowDh
  else true

theorem valSumTagOK_to_hndlRespTagOK {allowBig allowDh : Bool}
    {r : (keyIndRT : Ty pqAtomicSig).denote}
    (h : valSumTagOK (keyIndAllowFn allowBig allowDh) 0 keyIndRT r) :
    HndlRespTagOK allowBig allowDh r := by
  rcases r with ⟨⟩ | _ | _ | _ | _ | _ | _ | ⟨⟩ | _ | _ | _ <;>
    (simp only [valSumTagOK, keyIndAllowFn, HndlRespTagOK] at h ⊢; try exact h)

private theorem compOutTagOK_hndlHandleArms {C : ChallengerOracle}
    (S : Setup) (b : QueryBudget) (useChal roMode allowRevealDh : Bool)
    (initPlug : ∀ {Δ : List (Ty pqAtomicSig)},
      Var Δ (hndlStateT S) → Var Δ bundleT → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) →
      Var Δ (.opt (PB 32)) → Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT))))))
    (decPlug : ∀ {Δ : List (Ty pqAtomicSig)},
      Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ hdrT → Var Δ (PB 32) → Var Δ (PB 32) →
      Var Δ (PB 32) → Var Δ (.opt (PB 32)) → Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT)))) :
    compOutTagOK (keyIndAllowFn false false) (initPrinArm (C := C) S b) = true ∧
    compOutTagOK (keyIndAllowFn false false) (corruptIKArm (C := C) S b) = true ∧
    compOutTagOK (keyIndAllowFn true false) (genSpkArm (C := C) S b useChal) = true ∧
    compOutTagOK (keyIndAllowFn false false) (genOPKArm (C := C) S b) = true ∧
    (∀ (isOpk : Bool) {qT : Ty pqAtomicSig}
        (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
        (getU : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
        (getB : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ bundleT),
      compOutTagOK (keyIndAllowFn true false)
        (initiateCoreC (C := C) S b isOpk mkSid getU getB initPlug) = true) ∧
    (∀ (isOpk : Bool) {qT : Ty pqAtomicSig}
        (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
        (getK : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
        (getJ : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_recv))
        (getOL : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat)
        (getHdr : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ hdrT),
      compOutTagOK (keyIndAllowFn false false)
        (acceptCoreC (C := C) S b isOpk mkSid getK getJ getOL getHdr decPlug) = true) ∧
    compOutTagOK (keyIndAllowFn false false) (testSessionArm (C := C) S b) = true ∧
    compOutTagOK (keyIndAllowFn false false) (roQueryArm (C := C) S roMode) = true ∧
    compOutTagOK (keyIndAllowFn true true) (revealDhSecretsArm (C := C) S b allowRevealDh) = true ∧
    compOutTagOK (keyIndAllowFn false false) (revealSessionKeyArm (C := C) S b) = true ∧
    compOutTagOK (keyIndAllowFn false false) (registerKeyArm (C := C) S b) = true ∧
    compOutTagOK (keyIndAllowFn false false) (revealSpkSkArm (C := C) S b) = true := by
  refine ⟨rfl, rfl, by cases useChal <;> rfl, rfl, fun isOpk _ _ _ _ => by cases isOpk <;> rfl,
    fun isOpk _ _ _ _ _ _ => by cases isOpk <;> rfl, rfl, by cases roMode <;> rfl,
    by cases allowRevealDh <;> rfl, rfl, rfl, rfl⟩

/-- Per-query response-tag match for `hndlKemCcaHandleC` (all 14 arms, arbitrary `AnsPred`). -/
theorem hndlKemCcaHandleC_respTag {A : AnsPred pqKemCcaIface} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) (st : (hndlStateT S).denote) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface A
      (wireEval (hndlKemCcaHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespTagMatchesQuery q v.1 := by
  have hD := mem_gsupp_dispatchKeyIndQ S q hv
  obtain ⟨h0, h1, h2, h3, h45, h67, h8, h9, h10, h11, h12, h13⟩ :=
    compOutTagOK_hndlHandleArms S b true roMode allowRevealDh (kemCcaInitPlug S b) (kemCcaDecPlug S b)
  cases q with
  | initPrin _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h0 v hD)
  | corruptIK _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h1 v hD)
  | genSPK _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h2 v hD)
  | genOPK _ _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h3 v hD)
  | initiateOPK _ _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ (h45 true _ _ _) v hD)
  | initiateNoOPK _ _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ (h45 false _ _ _) v hD)
  | acceptOPK _ _ _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ (h67 true _ _ _ _ _) v hD)
  | acceptNoOPK _ _ _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ (h67 false _ _ _ _ _) v hD)
  | testSession _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h8 v hD)
  | roQuery _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h9 v hD)
  | revealDhSecrets => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h10 v hD)
  | revealSessionKey _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h11 v hD)
  | registerKey _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h12 v hD)
  | revealSpkSk _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h13 v hD)

/-- Per-query response-tag match for `hndlHkdfPrfHandleC` (all 14 arms, arbitrary `AnsPred`). -/
theorem hndlHkdfPrfHandleC_respTag {A : AnsPred pqHkdfPrfIface} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) (st : (hndlStateT S).denote) (q : KeyIndQuery S)
    {v : (keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface A
      (wireEval (hndlHkdfPrfHandleC S b roMode allowRevealDh)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)))) :
    HndlRespTagMatchesQuery q v.1 := by
  have hD := mem_gsupp_dispatchKeyIndQ S q hv
  obtain ⟨h0, h1, h2, h3, h45, h67, h8, h9, h10, h11, h12, h13⟩ :=
    compOutTagOK_hndlHandleArms S b false roMode allowRevealDh (hkdfPrfInitPlug S b) (hkdfPrfDecPlug S b)
  cases q with
  | initPrin _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h0 v hD)
  | corruptIK _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h1 v hD)
  | genSPK _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h2 v hD)
  | genOPK _ _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h3 v hD)
  | initiateOPK _ _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ (h45 true _ _ _) v hD)
  | initiateNoOPK _ _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ (h45 false _ _ _) v hD)
  | acceptOPK _ _ _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ (h67 true _ _ _ _ _) v hD)
  | acceptNoOPK _ _ _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ (h67 false _ _ _ _ _) v hD)
  | testSession _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h8 v hD)
  | roQuery _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h9 v hD)
  | revealDhSecrets => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h10 v hD)
  | revealSessionKey _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h11 v hD)
  | registerKey _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h12 v hD)
  | revealSpkSk _ _ => exact valSumTagOK_to_hndlRespTagOK (compOutTagOK_sound A _ _ _ h13 v hD)

end PlugsAndDispatch

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv
