/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.DeliverForgeShifted -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeFS -- proof-setup: allow-public-import
/-!
# Shifted-Paper Definitions and Hop 3

Defines `trivB1`, the shifted-paper base games, engines, and reductions, and proves
`lemma11_df_shifted_paper`.
-/

public section
set_option autoImplicit false
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory OracleComp OracleSpec
namespace CryptoGames.SM.Construction.DeliverForge
open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction
open CryptoGames.LibsignalSM.Proofs.Refinement
/-- `Dir2` (`B1(tStar)`) triviality predicate. -/
@[expose] def trivB1 {St Msg C : Type} (tStar : ℕ) (s : SM.GameState St Msg C) (pos : SM.Pos) : Bool :=
  s.trivial 2 pos ||
    (pos.epoch != tStar && decide (pos.epoch < min (s.epoch .A) (s.epoch .B)))
@[simp] theorem trivB1_self_epoch {St Msg C : Type} (tStar : ℕ)
    (s : SM.GameState St Msg C) (pos : SM.Pos) (h : pos.epoch = tStar) :
    trivB1 tStar s pos = s.trivial 2 pos := by simp [trivB1, h]
theorem trivB1_of_not_lt_min {St Msg C : Type} (tStar : ℕ)
    (s : SM.GameState St Msg C) (pos : SM.Pos) (h : ¬ pos.epoch < min (s.epoch .A) (s.epoch .B)) :
    trivB1 tStar s pos = s.trivial 2 pos := by simp [trivB1, h]
theorem trivB1_eq_trivial_of_new_epoch {St Msg C : Type} (tStar : ℕ)
    (s : SM.GameState St Msg C) (P : Party) (pos : SM.Pos) (h : pos.epoch = s.epoch P + 1) :
    trivB1 tStar s pos = s.trivial 2 pos := by
  apply trivB1_of_not_lt_min
  have : min (s.epoch .A) (s.epoch .B) ≤ s.epoch P := by cases P <;> simp
  omega
theorem trivB1_of_trivial {St Msg C : Type} {tStar : ℕ}
    {s : SM.GameState St Msg C} {pos : SM.Pos} (h : s.trivial 2 pos = true) :
    trivB1 tStar s pos = true := by simp [trivB1, h]
@[expose] def injectImplB1 {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (qep tStar : ℕ) (cfg : SM.Config Msg) :
    QueryImpl ((Party × C) →ₒ Option (SM.RecvResult Msg))
      (StateT (SM.GameState St Msg C) ProbComp) := fun ⟨P, c⟩ => do
  let s ← get
  if s.win || (s.inTransit P.other c).isSome || !(s.safeInj 2) then return none
  match sm.receive (s.st P) c with
  | none => return some .rejected
  | some (st', t', i', m') =>
    if qep + 1 < t' then return some .rejected
    let pos : SM.Pos := ⟨P.other, t', i'⟩
    if trivB1 tStar s pos then
      set (s.accept P st' pos); return some (.accepted t' i' (some m'))
    else
      if cfg.injectFull t' then set { s with win := true }
      return some .rejected
@[expose] def deliverForgeBaseImplB1 {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (qep tStar : ℕ) (sameHdr : C → C → Bool)
    (cfg : SM.Config Msg) :
    QueryImpl ((Party × C × C) →ₒ Option (SM.RecvResult Msg))
      (StateT (SM.GameState St Msg C) ProbComp) := fun ⟨P, c, c'⟩ => do
  let s ← get
  if s.win then return none
  match s.inTransit P.other c with
  | none => return none
  | some r =>
    if (s.inTransit P.other c').isSome || s.comp.contains r.pos || !(sameHdr c c') then return none
    match sm.receive (s.st P) c' with
    | none => return some .rejected
    | some (st', t', i', m') =>
      if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
      let pos : SM.Pos := ⟨P.other, t', i'⟩
      if trivB1 tStar s pos then
        set (s.accept P st' pos); return some (.accepted t' i' (some m'))
      else
        if cfg.injectFull t' then set { s with win := true }
        return some .rejected
@[expose] def corrImplShiftedPaper {St Msg C : Type} (l : ℕ) :
    QueryImpl (Party →ₒ Option St) (StateT (SM.GameState St Msg C) ProbComp) := fun P => do
  let s ← get
  if s.win || !(s.corrAllowedPaper P) then return none
  set (DeliverForge.afterCorrShifted l s P)
  return some (s.st P)
@[expose] def oracleImplShiftedPaper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (Δ l qep : ℕ) (cfg : SM.Config Msg) :
    QueryImpl (SM.spec St Msg Coins C) (StateT (SM.GameState St Msg C) ProbComp) :=
  SM.transmitImpl sm Δ qep + SM.challImpl sm Δ qep cfg + SM.deliverImpl sm cfg +
    SM.injectImpl sm Δ qep cfg + corrImplShiftedPaper (St := St) (Msg := Msg) (C := C) l
@[expose] def oracleImplShiftedDir2Paper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (l qep tStar : ℕ)
    (cfg : SM.Config Msg) :
    QueryImpl (SM.spec St Msg Coins C) (StateT (SM.GameState St Msg C) ProbComp) :=
  SM.transmitImpl sm 2 qep + SM.challImpl sm 2 qep cfg + SM.deliverImpl sm cfg +
    injectImplB1 sm qep tStar cfg + corrImplShiftedPaper (St := St) (Msg := Msg) (C := C) l
@[expose] def oracleImplBaseDFShiftedPaper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (Δ l qep : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) :
    QueryImpl (DeliverForge.specDF St Msg Coins C) (StateT (SM.GameState St Msg C) ProbComp) :=
  oracleImplShiftedPaper sm Δ l qep cfg + DeliverForge.deliverForgeBaseImpl sm Δ qep sameHdr cfg
@[expose] def oracleImplBaseDFShiftedDir2Paper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (l qep tStar : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) :
    QueryImpl (DeliverForge.specDF St Msg Coins C) (StateT (SM.GameState St Msg C) ProbComp) :=
  oracleImplShiftedDir2Paper sm l qep tStar cfg + deliverForgeBaseImplB1 sm qep tStar sameHdr cfg
abbrev fullImplBaseDFShiftedPaper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (Δ l qep : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) :
    QueryImpl (unifSpec + DeliverForge.specDF St Msg Coins C)
      (StateT (SM.GameState St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (SM.GameState St Msg C) ProbComp) +
    oracleImplBaseDFShiftedPaper sm Δ l qep sameHdr cfg
abbrev fullImplBaseDFShiftedDir2Paper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (l qep tStar : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) :
    QueryImpl (unifSpec + DeliverForge.specDF St Msg Coins C)
      (StateT (SM.GameState St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (SM.GameState St Msg C) ProbComp) +
    oracleImplBaseDFShiftedDir2Paper sm l qep tStar sameHdr cfg
@[expose] def runBaseDFShiftedPaper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ l qep : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) (b : Bool)
    (B : DeliverForge.AdversaryDF St Msg Coins C) : ProbComp (Bool × SM.GameState St Msg C) := do
  let k ← $ᵗ Key
  (simulateQ (fullImplBaseDFShiftedPaper sm Δ l qep sameHdr cfg) B).run (SM.initState sm k b)
@[expose] def runBaseDFShiftedDir2Paper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (l qep tStar : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) (b : Bool)
    (B : DeliverForge.AdversaryDF St Msg Coins C) : ProbComp (Bool × SM.GameState St Msg C) := do
  let k ← $ᵗ Key
  (simulateQ (fullImplBaseDFShiftedDir2Paper sm l qep tStar sameHdr cfg) B).run
    (SM.initState sm k b)
/-- `Δ = 2` shifted paper game at `l = tStar - 1`. -/
@[expose] def forgeGameGuessedShiftedDir2Paper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (qep : ℕ) (sameHdr : C → C → Bool)
    (l tStar : ℕ) (B : DeliverForge.AdversaryDF St Msg Coins C) : ProbComp Bool := do
  let (_, s') ← runBaseDFShiftedDir2Paper sm l qep tStar sameHdr (SM.Config.auth tStar) false B
  return s'.win && authOKDir2 (some (l - 1)) tStar s'
@[expose] noncomputable def forgeGuessedAdvantageShiftedDir2Paper {Key St Msg Coins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (qep : ℕ) (sameHdr : C → C → Bool)
    (l tStar : ℕ) (B : DeliverForge.AdversaryDF St Msg Coins C) : ℝ≥0∞ :=
  𝒟[forgeGameGuessedShiftedDir2Paper sm qep sameHdr l tStar B] {true}
/-- `Δ`-parametric shifted paper game at `l = tStar - 2`. -/
@[expose] def forgeGameGuessedShiftedPaper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (sameHdr : C → C → Bool)
    (l tStar : ℕ) (B : DeliverForge.AdversaryDF St Msg Coins C) : ProbComp Bool := do
  let (_, s') ← runBaseDFShiftedPaper sm Δ l qep sameHdr (SM.Config.auth tStar) false B
  return s'.win && SM.authLosingConditionsAvoided Δ (some (l - 1)) tStar s'
@[expose] noncomputable def forgeGuessedAdvantageShiftedPaper {Key St Msg Coins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (sameHdr : C → C → Bool)
    (l tStar : ℕ) (B : DeliverForge.AdversaryDF St Msg Coins C) : ℝ≥0∞ :=
  𝒟[forgeGameGuessedShiftedPaper sm Δ qep sameHdr l tStar B] {true}
variable {ι : Type} {tspec : OracleSpec.{0, 0} ι}
  {HS KC Γ CCoins T I KR Sig K SS RS M E Γv Sv SSv RSv : Type}
@[expose] def injectEB1 [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep tStar : ℕ) (cfg : SM.Config M) :
    QueryImpl ((Party × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun ⟨P, c⟩ => do
  let es ← get; let s := es.g
  if es.abort || s.win || (s.inTransit P.other c).isSome || !(s.safeInj 2) then return none
  match ← liftH (vRecv hk s P (s.st P) c none) with
  | none => abortE; return none
  | some none => return some .rejected
  | some (some (st', t', i', m')) =>
    if qep + 1 < t' then return some .rejected
    let pos : SM.Pos := ⟨P.other, t', i'⟩
    if trivB1 tStar s pos then
      match ← commitE hk s P (s.st P) st' pos with
      | none => return none
      | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
    else
      if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
      return some .rejected
@[expose] def deliverForgeEB1 [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep tStar : ℕ) (cfg : SM.Config M) :
    QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun ⟨P, c, c'⟩ => do
  let es ← get; let s := es.g
  if es.abort || s.win then return none
  match s.inTransit P.other c with
  | none => return none
  | some r =>
    if (s.inTransit P.other c').isSome || s.comp.contains r.pos || c.1 != c'.1 then return none
    match ← liftH (vRecv hk s P (s.st P) c' none) with
    | none => abortE; return none
    | some none => return some .rejected
    | some (some (st', t', i', m')) =>
      if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
      let pos : SM.Pos := ⟨P.other, t', i'⟩
      if trivB1 tStar s pos then
        match ← commitE hk s P (s.st P) st' pos with
        | none => return none
        | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
      else
        if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
        return some .rejected
@[expose] def corrEShiftedPaper (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (π : Policy) :
    QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun P => do
  let es ← get
  if es.abort || es.g.win || !(es.g.corrAllowedPaper P) then return none
  let s₁ := DeliverForge.afterCorrShifted l es.g P
  if π.leakDoom es.g s₁ || π.corrDoom es.g P then abortE; return none
  else
    let stOpt ← liftH (hk.reveal es.g P (es.g.st P))
    match stOpt with
    | none => abortE; return none
    | some st => modify fun es => { es with g := s₁ }; return some st
@[expose] def implEDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : SM.Config M) (π : Policy) :
    QueryImpl (unifSpec + DeliverForge.specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl (SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk Δ qep π) (challE hk Δ qep cfg π))
      (deliverE hk maxSkip cfg)) (injectE hk Δ qep cfg)) (corrEShiftedPaper l hk π)
  let i₂ : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := DeliverForge.deliverForgeE hk Δ qep cfg
  HAdd.hAdd i₀ (HAdd.hAdd i₁ i₂)
@[expose] def implEDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip tStar : ℕ) (cfg : SM.Config M) (π : Policy) :
    QueryImpl (unifSpec + DeliverForge.specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl (SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk 2 qep π) (challE hk 2 qep cfg π))
      (deliverE hk maxSkip cfg)) (injectEB1 hk qep tStar cfg)) (corrEShiftedPaper l hk π)
  let i₂ : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := deliverForgeEB1 hk qep tStar cfg
  HAdd.hAdd i₀ (HAdd.hAdd i₁ i₂)
@[expose] def engRunDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : SM.Config M) (π : Policy)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS) (b : Bool)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec (Option (Bool × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)) := do
  let (vpOpt, h₁) ← init.run h₀
  match vpOpt with
  | none => return none
  | some (vpA, vpB) =>
    let g₀ : SM.GameState (VP Γv T Sv SSv RSv) M (Header T × E) :=
      { st := fun | .A => vpA | .B => vpB, b := b }
    let es₀ : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS :=
      { g := g₀, h := h₁, abort := false }
    let res ← (simulateQ (implEDFShiftedPaper l hk Δ qep maxSkip cfg π) A).run es₀
    return some res
@[expose] def engRunDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip tStar : ℕ) (cfg : SM.Config M) (π : Policy)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS) (b : Bool)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec (Option (Bool × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)) := do
  let (vpOpt, h₁) ← init.run h₀
  match vpOpt with
  | none => return none
  | some (vpA, vpB) =>
    let g₀ : SM.GameState (VP Γv T Sv SSv RSv) M (Header T × E) :=
      { st := fun | .A => vpA | .B => vpB, b := b }
    let es₀ : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS :=
      { g := g₀, h := h₁, abort := false }
    let res ← (simulateQ (implEDFShiftedDir2Paper l hk qep maxSkip tStar cfg π) A).run es₀
    return some res
@[expose] def authSimDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (tL : Option ℕ) (tStar : ℕ) (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec Bool := do
  let π : Policy := ⟨true, tL, tStar⟩
  let r ← engRunDFShiftedPaper l hk (2 + Δcka) qep fs.maxSkip (SM.Config.auth tStar) π
    init h₀ false A
  match r with
  | none => return false
  | some (_, es) => return authOut (2 + Δcka) π es
@[expose] def authSimDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (tL : Option ℕ) (tStar : ℕ) (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec Bool := do
  let π : Policy := ⟨true, tL, tStar⟩
  let r ← engRunDFShiftedDir2Paper l hk qep fs.maxSkip tStar (SM.Config.auth tStar) π
    init h₀ false A
  match r with
  | none => return false
  | some (_, es) => return authOut 2 π es
@[expose] def redCKAAuthDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    CKA.Adversary Γ CCoins T I :=
  show CKA.AdversaryComp Γ CCoins T I Bool from
  authSimDFShiftedPaper l fs Δcka qep
    (DeliverForge.hooksCKAShifted cka prng fs l tStar)
    (DeliverForge.initCKAShifted cka prng fs lam l) {} (some (l - 1)) tStar A
@[expose] def redCKAAuthDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    CKA.Adversary Γ CCoins T I :=
  show CKA.AdversaryComp Γ CCoins T I Bool from
  authSimDFShiftedDir2Paper l fs qep
    (DeliverForge.hooksCKAShifted cka prng fs l 0)
    (DeliverForge.initCKAShifted cka prng fs lam l) {} (some (l - 1)) tStar A
@[expose] def redPRNGAuthDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.Adversary Sig I K :=
  show PRFPRNG.AdversaryComp Sig I K Bool from
  authSimDFShiftedPaper l fs Δcka qep
    (hooksPRNG cka prng fs ⟨true, some (l - 1), tStar⟩)
    (initPRNG cka prng fs lam ⟨true, some (l - 1), tStar⟩) {} (some (l - 1)) tStar A
@[expose] def redPRNGAuthDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.Adversary Sig I K :=
  show PRFPRNG.AdversaryComp Sig I K Bool from
  authSimDFShiftedDir2Paper l fs qep
    (hooksPRNG cka prng fs ⟨false, some (l - 1), tStar⟩)
    (initPRNG cka prng fs lam ⟨false, some (l - 1), tStar⟩) {} (some (l - 1)) tStar A
@[expose] def redFSAuthDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep j l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    FSAEAD.Adversary SS RS (Header T) M E :=
  show FSAEAD.AdversaryComp SS RS (Header T) M E Bool from do
  let _ ← engRunDFShiftedPaper l (hooksFS cka prng fs Δcka ⟨true, some (l - 1), tStar⟩ j)
    (2 + Δcka) qep fs.maxSkip (SM.Config.auth tStar) ⟨true, some (l - 1), tStar⟩
    (initFS cka prng fs lam ⟨true, some (l - 1), tStar⟩ j) {} false A
  sampleT Bool
@[expose] def redFSAuthDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep j l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    FSAEAD.Adversary SS RS (Header T) M E :=
  show FSAEAD.AdversaryComp SS RS (Header T) M E Bool from do
  let _ ← engRunDFShiftedDir2Paper l (hooksFS cka prng fs 0 ⟨false, some (l - 1), tStar⟩ j)
    qep fs.maxSkip tStar (SM.Config.auth tStar) ⟨true, some (l - 1), tStar⟩
    (initFS cka prng fs lam ⟨false, some (l - 1), tStar⟩ j) {} false A
  sampleT Bool
/-! ## Shifted-paper Lemma 11 -/
section AuthL11ShiftedPaper
open AuthL11
variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]
omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K] in
theorem implEDFShiftedPaper_eq_implEDF_of_ne_corr {tspec : OracleSpec.{0, 0} ι}
    {Γv Sv SSv RSv HS : Type}
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (hq : ∀ P, q ≠ .inr (.inl (.inr P))) :
    implEDFShiftedPaper l hk Δ qep maxSkip cfg π q = implEDF hk Δ qep maxSkip cfg π q := by
  rcases q with n | (((((q1 | q2) | q3) | q4) | P) | df)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact False.elim (hq P rfl)
  · rfl
@[expose] def stepPDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    ProbComp (((SMSpecDF Γ T Sig SS RS M CCoins E).Range q × EStateP Γ T Sig SS RS M E K) ×
      PRFPRNG.GameState Sig I K) :=
  (simulateQ (pImpl prng)
    ((implEDFShiftedPaper l (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy q).run esP)).run sp
@[expose] def stepLDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    ProbComp ((SMSpecDF Γ T Sig SS RS M CCoins E).Range q × EStateL Γ T Sig SS RS M E K I) :=
  simulateQ lImpl
    ((implEDFShiftedPaper l (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy q).run esL)
def runPDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) : ProbComp Bool := do
  let r ← (simulateQ (pImpl prng)
    ((simulateQ (implEDFShiftedPaper l (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy) oa).run esP)).run sp
  pure (authOut (2 + Δcka) mo.policy r.1.2)
@[expose] def runLocDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) : ProbComp Bool := do
  let r ← simulateQ lImpl
    ((simulateQ (implEDFShiftedPaper l (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy) oa).run esL)
  pure (authOut (2 + Δcka) mo.policy r.2)
def runLocAtDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (j : ℕ)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) : ProbComp Bool := do
  let r ← simulateQ lImpl
    ((simulateQ (implEDFShiftedPaper l (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy) oa).run esL)
  pure (authOut (2 + Δcka) mo.policy r.2 && (r.2.h.lastIdx == some j))
@[expose] def localAuthDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocDFShiftedPaper cka prng fs Δcka qep l mo A { g, h }
def localAuthAtDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep j l : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocAtDFShiftedPaper cka prng fs Δcka qep l mo j A { g, h }
@[expose] def stepLFixedDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (k_fs : K)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    ProbComp ((SMSpecDF Γ T Sig SS RS M CCoins E).Range q × EStateL Γ T Sig SS RS M E K I) :=
  simulateQ lImpl
    ((implEDFShiftedPaper l (hooksLocalFixed cka prng fs mo j k_fs)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run esL)
def runLocAtFixedDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (k_fs : K)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) : ProbComp Bool := do
  let r ← simulateQ lImpl
    ((simulateQ (implEDFShiftedPaper l (hooksLocalFixed cka prng fs mo j k_fs)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL)
  pure (authOut (2 + Δcka) mo.policy r.2 && (r.2.h.lastIdx == some j))
def localAuthAtFixedDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep j l : ℕ) (k_fs : K)
    (tL : Option ℕ) (t : ℕ) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocalFixed cka prng fs lam mo j k_fs).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocAtFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs A { g, h }
@[expose] def stepFDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (j : ℕ)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esF : EStateF Γ T Sig SS RS M E K I) (st : FSGameState SS RS T M E) :
    ProbComp (((SMSpecDF Γ T Sig SS RS M CCoins E).Range q ×
      EStateF Γ T Sig SS RS M E K I) × FSGameState SS RS T M E) :=
  (simulateQ (implFS fs)
    ((implEDFShiftedPaper l (hooksFS cka prng fs Δcka mo j)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run esF)).run st
def runFDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (j : ℕ)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esF : EStateF Γ T Sig SS RS M E K I) (st : FSGameState SS RS T M E) : ProbComp Bool := do
  let r ← (simulateQ (implFS fs)
    ((simulateQ (implEDFShiftedPaper l (hooksFS cka prng fs Δcka mo j)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esF)).run st
  pure r.2.win
omit [SampleableType KR] [SampleableType KC] in
theorem runPDFShiftedPaper_pure (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (b' : Bool)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    runPDFShiftedPaper cka prng fs Δcka qep l mo (pure b') esP sp =
      pure (authOut (2 + Δcka) mo.policy esP) := by simp [runPDFShiftedPaper, map_eq_bind_pure_comp]
omit [SampleableType KR] [SampleableType KC] in
theorem runLocDFShiftedPaper_pure (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (b' : Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocDFShiftedPaper cka prng fs Δcka qep l mo (pure b') esL =
      pure (authOut (2 + Δcka) mo.policy esL) := by
  simp [runLocDFShiftedPaper, map_eq_bind_pure_comp]
omit [SampleableType KR] [SampleableType KC] in
theorem runLocAtDFShiftedPaper_pure (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (b' : Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocAtDFShiftedPaper cka prng fs Δcka qep l mo j (pure b') esL =
      pure (authOut (2 + Δcka) mo.policy esL && (esL.h.lastIdx == some j)) := by
  simp [runLocAtDFShiftedPaper, map_eq_bind_pure_comp]
omit [SampleableType KR] [SampleableType KC] in
theorem runLocAtFixedDFShiftedPaper_pure (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (k_fs : K)
    (b' : Bool) (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocAtFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs (pure b') esL =
      pure (authOut (2 + Δcka) mo.policy esL && (esL.h.lastIdx == some j)) := by
  simp [runLocAtFixedDFShiftedPaper, map_eq_bind_pure_comp]
omit [SampleableType KR] [SampleableType KC] in
theorem runPDFShiftedPaper_query_bind (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    runPDFShiftedPaper cka prng fs Δcka qep l mo (liftM (OracleSpec.query q) >>= k) esP sp =
      stepPDFShiftedPaper cka prng fs Δcka qep l mo q esP sp >>= fun r =>
        runPDFShiftedPaper cka prng fs Δcka qep l mo (k r.1.1) r.1.2 r.2 := by
  simp [runPDFShiftedPaper, stepPDFShiftedPaper, simulateQ_bind, StateT.run_bind,
    map_eq_bind_pure_comp, bind_assoc]
omit [SampleableType KR] [SampleableType KC] in
theorem runLocDFShiftedPaper_query_bind (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocDFShiftedPaper cka prng fs Δcka qep l mo (liftM (OracleSpec.query q) >>= k) esL =
      stepLDFShiftedPaper cka prng fs Δcka qep l mo q esL >>= fun r =>
        runLocDFShiftedPaper cka prng fs Δcka qep l mo (k r.1) r.2 := by
  simp [runLocDFShiftedPaper, stepLDFShiftedPaper, simulateQ_bind, StateT.run_bind,
    map_eq_bind_pure_comp, bind_assoc]
omit [SampleableType KR] [SampleableType KC] in
theorem runLocAtDFShiftedPaper_query_bind (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (j : ℕ) (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocAtDFShiftedPaper cka prng fs Δcka qep l mo j (liftM (OracleSpec.query q) >>= k) esL =
      stepLDFShiftedPaper cka prng fs Δcka qep l mo q esL >>= fun r =>
        runLocAtDFShiftedPaper cka prng fs Δcka qep l mo j (k r.1) r.2 := by
  simp [runLocAtDFShiftedPaper, stepLDFShiftedPaper, simulateQ_bind, StateT.run_bind,
    map_eq_bind_pure_comp, bind_assoc]
omit [SampleableType KR] [SampleableType KC] in
theorem runLocAtFixedDFShiftedPaper_query_bind (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (j : ℕ) (k_fs : K) (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocAtFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs
        (liftM (OracleSpec.query q) >>= k) esL =
      stepLFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs q esL >>= fun r =>
        runLocAtFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs (k r.1) r.2 := by
  simp [runLocAtFixedDFShiftedPaper, stepLFixedDFShiftedPaper, simulateQ_bind, StateT.run_bind,
    map_eq_bind_pure_comp, bind_assoc]
omit [SampleableType KR] [SampleableType KC] in
theorem runFDFShiftedPaper_query_bind (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (j : ℕ)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esF : EStateF Γ T Sig SS RS M E K I) (st : FSGameState SS RS T M E) :
    runFDFShiftedPaper cka prng fs Δcka qep l mo j (liftM (OracleSpec.query q) >>= k) esF st =
      stepFDFShiftedPaper cka prng fs Δcka qep l mo j q esF st >>= fun r =>
        runFDFShiftedPaper cka prng fs Δcka qep l mo j (k r.1.1) r.1.2 r.2 := by
  simp [runFDFShiftedPaper, stepFDFShiftedPaper, simulateQ_bind, StateT.run_bind,
    map_eq_bind_pure_comp, bind_assoc]
theorem stepPDFShiftedPaper_abort (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) (hab : esP.abort = true) :
    ∀ r ∈ support (stepPDFShiftedPaper cka prng fs Δcka qep l mo q esP sp), r.1.2.abort = true := by
  intro r hr
  by_cases hcorr : ∃ P, q = .inr (.inl (.inr P))
  · rcases hcorr with ⟨P, rfl⟩
    simp only [stepPDFShiftedPaper, implEDFShiftedPaper, QueryImpl.add_apply, corrEShiftedPaper,
      StateT.run_bind, StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte, StateT.run_pure,
      simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hab
  · have hne : ∀ P, q ≠ .inr (.inl (.inr P)) := fun P h => hcorr ⟨P, h⟩
    rw [stepPDFShiftedPaper, implEDFShiftedPaper_eq_implEDF_of_ne_corr _ _ _ _ _ _ _ _ hne] at hr
    exact stepPDF_abort cka prng fs Δcka qep mo q esP sp hab r hr
theorem runPDFShiftedPaper_abort (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K} (hab : esP.abort = true) :
    𝒟[runPDFShiftedPaper cka prng fs Δcka qep l mo oa esP sp] {true} = 0 :=
  runPDFG_abort prng Δcka
    (implEDFShiftedPaper l (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    mo.policy (stepPDFShiftedPaper_abort cka prng fs Δcka qep l mo) oa hab
theorem runPDFShiftedPaper_abort_le (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K} (hab : esP.abort = true)
    (rhs : ℝ≥0∞) :
    𝒟[runPDFShiftedPaper cka prng fs Δcka qep l mo oa esP sp] {true} ≤ rhs := by
  rw [runPDFShiftedPaper_abort cka prng fs Δcka qep l mo oa hab]; exact zero_le
omit [Inhabited E] [SampleableType KR] [SampleableType KC] in
theorem leComp_corrEShiftedPaper_PRNG_local (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka l : ℕ) (mo : Mode)
    (P : Party)
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    {esL : EStateL Γ T Sig SS RS M E K I}
    (hsync : SyncPL Δcka mo esP sp esL) :
    LeComp (StepRel Δcka mo)
      ((simulateQ (pImpl prng)
        ((corrEShiftedPaper l (hooksPRNG cka prng fs mo) mo.policy P).run esP)).run sp)
      (simulateQ lImpl
        ((corrEShiftedPaper l (hooksLocal cka prng fs mo) mo.policy P).run esL)) :=
  leComp_corrEG_PRNG_local cka prng fs Δcka mo
    (fun s Q => s.corrAllowedPaper Q) (fun s Q => DeliverForge.afterCorrShifted l s Q) P hsync
    (eraseSt_corrAllowedPaper hsync.g_eq P) (eraseSt_afterCorrShifted hsync.g_eq l P)
    rfl rfl rfl rfl
    (comp_inv_afterCorrShifted esL.g l (2 + Δcka) (by omega) P
      (fun r hr => (hsync.trans_epoch r hr).1) hsync.comp_inv)
theorem leComp_stepPDFShiftedPaper_stepLDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (hauth : mo.auth = true)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    {esL : EStateL Γ T Sig SS RS M E K I} (hsync : SyncPL Δcka mo esP sp esL) :
    LeComp (StepRel Δcka mo)
      (stepPDFShiftedPaper cka prng fs Δcka qep l mo q esP sp)
      (stepLDFShiftedPaper cka prng fs Δcka qep l mo q esL) := by
  by_cases hcorr : ∃ P, q = .inr (.inl (.inr P))
  · rcases hcorr with ⟨P, rfl⟩
    exact leComp_corrEShiftedPaper_PRNG_local cka prng fs Δcka l mo P hsync
  · have hne : ∀ P, q ≠ .inr (.inl (.inr P)) := fun P h => hcorr ⟨P, h⟩
    rw [stepPDFShiftedPaper, stepLDFShiftedPaper,
      implEDFShiftedPaper_eq_implEDF_of_ne_corr _ _ _ _ _ _ _ _ hne,
      implEDFShiftedPaper_eq_implEDF_of_ne_corr _ _ _ _ _ _ _ _ hne]
    exact leComp_stepPDF_stepLDF cka prng fs Δcka qep mo hauth q hsync
theorem runPDFShiftedPaper_le_runLocDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (hauth : mo.auth = true) (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    {esL : EStateL Γ T Sig SS RS M E K I} (hsync : SyncPL Δcka mo esP sp esL) :
    𝒟[runPDFShiftedPaper cka prng fs Δcka qep l mo oa esP sp] {true} ≤
      𝒟[runLocDFShiftedPaper cka prng fs Δcka qep l mo oa esL] {true} :=
  runPDFG_le_runLocDFG prng Δcka mo
    (implEDFShiftedPaper l (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    (implEDFShiftedPaper l (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    mo.policy (stepPDFShiftedPaper_abort cka prng fs Δcka qep l mo)
    (fun q _ _ _ hs => leComp_stepPDFShiftedPaper_stepLDFShiftedPaper cka prng fs Δcka qep l mo
      hauth q hs)
    oa hsync
omit [SampleableType KR] [SampleableType KC] in
theorem evalDist_runPDFShiftedPaper_eq (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (tL : Option ℕ) (t : ℕ)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    𝒟[do
      let x ← (simulateQ (pImpl prng)
        ((simulateQ (implEDFShiftedPaper l (hooksPRNG cka prng fs ⟨true, tL, t⟩)
          (2 + Δcka) qep fs.maxSkip (Config.auth t) ⟨true, tL, t⟩) oa).run esP)).run sp
      pure (authOut (2 + Δcka) ⟨true, tL, t⟩ x.1.2)] =
    𝒟[runPDFShiftedPaper cka prng fs Δcka qep l ⟨true, tL, t⟩ oa esP sp] := by
  simp [runPDFShiftedPaper, Mode.cfg, Mode.policy, map_eq_bind_pure_comp]
theorem branch_redPRNGAuthDFShiftedPaper_le_localAuthDFShiftedPaper
    (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δcka qep l t : ℕ) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFShiftedPaper cka prng fs lam Δcka qep l t A)] {true} ≤
      𝒟[localAuthDFShiftedPaper cka prng fs lam Δcka qep l (some (l - 1)) t A] {true} := by
  let mo : Mode := ⟨true, some (l - 1), t⟩
  have hred : redPRNGAuthDFShiftedPaper cka prng fs lam Δcka qep l t A =
      (show PRFPRNG.AdversaryComp Sig I K Bool from do
        let (vpOpt, h₁) ← (initPRNG cka prng fs lam mo).run {}
        match vpOpt with
        | none => pure false
        | some (vpA, vpB) => do
          let g₀ : Ctx Γ T (Option Sig) SS RS M E :=
            { st := fun | .A => vpA | .B => vpB, b := false }
          let res ← (simulateQ (implEDFShiftedPaper l (hooksPRNG cka prng fs mo) (2 + Δcka) qep
            fs.maxSkip mo.cfg mo.policy) A).run { g := g₀, h := h₁, abort := false }
          pure (authOut (2 + Δcka) mo.policy res.2)) := by
    simp only [redPRNGAuthDFShiftedPaper, authSimDFShiftedPaper, engRunDFShiftedPaper, bind_assoc,
      Mode.cfg, Mode.policy, mo]
    congr 1; funext ⟨vp, h⟩; cases vp with
    | none => simp
    | some vAB => rcases vAB with ⟨vA, vB⟩; simp only [pure_bind, bind_assoc]; congr 1
  rw [hred]
  exact branch_initPRNG_le_localAuthDFG cka prng fs lam Δcka mo
    (implEDFShiftedPaper l (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    (implEDFShiftedPaper l (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    mo.policy A
    (fun _ _ _ hs => runPDFShiftedPaper_le_runLocDFShiftedPaper cka prng fs Δcka qep l mo rfl A hs)
theorem stepLDFShiftedPaper_sessInv (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode)
    (hauth : mo.auth = true) {q rem : ℕ}
    (q_sm : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I) (hS : SessInv mo q rem esL) :
    (∀ t, q_sm = .inl t →
      ∀ r ∈ support (stepLDFShiftedPaper cka prng fs Δcka qep l mo (.inl t) esL),
        SessInv mo q rem r.2) ∧
    (∀ q_inr, q_sm = .inr q_inr → 0 < rem →
      ∀ r ∈ support (stepLDFShiftedPaper cka prng fs Δcka qep l mo (.inr q_inr) esL),
        SessInv mo q (rem - 1) r.2) := by
  refine ⟨fun t _ r hr =>
    (stepLDF_sessInv cka prng fs Δcka qep mo hauth (.inl t) esL hS).1 t rfl r hr, ?_⟩
  intro q_inr _ hrem r hr
  rcases q_inr with (q14 | P) | df
  · exact (stepLDF_sessInv cka prng fs Δcka qep mo hauth
      (.inr (.inl (.inl q14))) esL hS).2 _ rfl hrem r hr
  · exact corrEG_sessInv cka prng fs mo (fun s Q => s.corrAllowedPaper Q)
      (fun s Q => DeliverForge.afterCorrShifted l s Q) P esL hS hrem rfl rfl hr
  · exact (stepLDF_sessInv cka prng fs Δcka qep mo hauth (.inr (.inr df)) esL hS).2 _ rfl hrem r hr
theorem runLocDFShiftedPaper_le_sum_runLocAtDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (hauth : mo.auth = true) {q rem : ℕ}
    {p : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain → Prop} [DecidablePred p]
    (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool) (hq : oa.IsQueryBoundP p rem)
    (esL : EStateL Γ T Sig SS RS M E K I) (hS : SessInv mo q rem esL) :
    𝒟[runLocDFShiftedPaper cka prng fs Δcka qep l mo oa esL] {true} ≤
      ∑ j ∈ Finset.range q,
        𝒟[runLocAtDFShiftedPaper cka prng fs Δcka qep l mo j oa esL] {true} :=
  runLocDFG_le_sum_runLocAtDFG Δcka mo
    (implEDFShiftedPaper l (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    mo.policy (stepLDFShiftedPaper_sessInv cka prng fs Δcka qep l mo hauth) hp_inl hp_inr oa hq esL hS
theorem localAuthDFShiftedPaper_le_sum_localAuthAtDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δcka qep l : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    𝒟[localAuthDFShiftedPaper cka prng fs lam Δcka qep l tL t A] {true} ≤
      ∑ j ∈ Finset.range q,
        𝒟[localAuthAtDFShiftedPaper cka prng fs lam Δcka qep j l tL t A] {true} :=
  localAuthDFG_le_sum_localAuthAtDFG cka prng fs lam Δcka ⟨true, tL, t⟩
    (implEDFShiftedPaper l (hooksLocal cka prng fs ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
      (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩))
    (Mode.policy ⟨true, tL, t⟩)
    (stepLDFShiftedPaper_sessInv cka prng fs Δcka qep l ⟨true, tL, t⟩ rfl) A hq
theorem stepLFixedDFShiftedPaper_eq_of_lt (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep l : ℕ) (mo : Mode) {j : ℕ} (k_fs : K)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    {esL : EStateL Γ T Sig SS RS M E K I} (hlt : j < esL.h.sessions.length) :
    stepLFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs q esL =
      stepLDFShiftedPaper cka prng fs Δcka qep l mo q esL := by
  by_cases hcorr : ∃ P, q = .inr (.inl (.inr P))
  · rcases hcorr with ⟨P, rfl⟩
    simp [stepLFixedDFShiftedPaper, stepLDFShiftedPaper, implEDFShiftedPaper, QueryImpl.add_apply,
      corrEShiftedPaper, hooksLocalFixed, hooksLocal, StateT.run_bind, StateT.run_get, pure_bind]
  · have hne : ∀ P, q ≠ .inr (.inl (.inr P)) := fun P h => hcorr ⟨P, h⟩
    rw [stepLFixedDFShiftedPaper, stepLDFShiftedPaper,
      implEDFShiftedPaper_eq_implEDF_of_ne_corr _ _ _ _ _ _ _ _ hne,
      implEDFShiftedPaper_eq_implEDF_of_ne_corr _ _ _ _ _ _ _ _ hne]
    exact stepLFixedDF_eq_of_lt cka prng fs Δcka qep mo k_fs q hlt
theorem mem_support_stepLDFShiftedPaper_sessions_le (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I)
    {r : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q × EStateL Γ T Sig SS RS M E K I}
    (hr : r ∈ support (stepLDFShiftedPaper cka prng fs Δcka qep l mo q esL)) :
    esL.h.sessions.length ≤ r.2.h.sessions.length := by
  rcases q with n | ((q14 | P) | df)
  · exact mem_support_stepLDF_sessions_le cka prng fs Δcka qep mo (.inl n) esL hr
  · exact mem_support_stepLDF_sessions_le cka prng fs Δcka qep mo (.inr (.inl (.inl q14))) esL hr
  · exact corrEG_sessions_le cka prng fs mo (fun s Q => s.corrAllowedPaper Q)
      (fun s Q => DeliverForge.afterCorrShifted l s Q) P esL hr
  · exact mem_support_stepLDF_sessions_le cka prng fs Δcka qep mo (.inr (.inr df)) esL hr
theorem evalDist_runLocAtDFShiftedPaper_eq_fixed_of_lt (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) {j : ℕ} (k_fs : K) (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esL : EStateL Γ T Sig SS RS M E K I} (hlt : j < esL.h.sessions.length) :
    𝒟[runLocAtDFShiftedPaper cka prng fs Δcka qep l mo j oa esL] {true} =
      𝒟[runLocAtFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs oa esL] {true} :=
  evalDist_runLocAtDFG_eq_fixed_of_lt Δcka
    (implEDFShiftedPaper l (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    (fun k => implEDFShiftedPaper l (hooksLocalFixed cka prng fs mo j k) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy)
    mo.policy k_fs
    (fun q _ hlt' => stepLFixedDFShiftedPaper_eq_of_lt cka prng fs Δcka qep l mo k_fs q hlt')
    (fun q esL' _ hr => mem_support_stepLDFShiftedPaper_sessions_le cka prng fs Δcka qep l mo q esL' hr)
    oa hlt
theorem shiftLe_stepLDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) {j : ℕ}
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain) {esL : EStateL Γ T Sig SS RS M E K I}
    (hle : esL.h.sessions.length ≤ j) (hinv : TabSessInv mo esL.h) :
    ShiftLe mo j (fun r => r.2.h)
      (stepLDFShiftedPaper cka prng fs Δcka qep l mo q esL)
      (fun k_fs => stepLFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs q esL) := by
  rcases q with n | ((q14 | P) | df)
  · exact shiftLe_stepLDF cka prng fs Δcka qep mo (.inl n) hle hinv
  · exact shiftLe_stepLDF cka prng fs Δcka qep mo (.inr (.inl (.inl q14))) hle hinv
  · exact corrEG_shiftLe cka prng fs mo (fun s Q => s.corrAllowedPaper Q)
      (fun s Q => DeliverForge.afterCorrShifted l s Q) P hle hinv
  · exact shiftLe_stepLDF cka prng fs Δcka qep mo (.inr (.inr df)) hle hinv
theorem evalDist_runLocAtDFShiftedPaper_le_fixed (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) {j : ℕ} (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esL : EStateL Γ T Sig SS RS M E K I}
    (hle : esL.h.sessions.length ≤ j) (hinv : TabSessInv mo esL.h) :
    𝒟[runLocAtDFShiftedPaper cka prng fs Δcka qep l mo j oa esL] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun k_fs =>
        runLocAtFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs oa esL] {true} :=
  evalDist_runLocAtDFG_le_fixed Δcka mo
    (implEDFShiftedPaper l (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    (fun k => implEDFShiftedPaper l (hooksLocalFixed cka prng fs mo j k) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy)
    mo.policy
    (fun k q _ hlt => stepLFixedDFShiftedPaper_eq_of_lt cka prng fs Δcka qep l mo k q hlt)
    (fun q esL' _ hr => mem_support_stepLDFShiftedPaper_sessions_le cka prng fs Δcka qep l mo q esL' hr)
    (fun q _ hle' hinv' => shiftLe_stepLDFShiftedPaper cka prng fs Δcka qep l mo q hle' hinv')
    oa hle hinv
theorem localAuthAtDFShiftedPaper_le_localAuthAtFixedDFShiftedPaper
    (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δcka qep j l : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthAtDFShiftedPaper cka prng fs lam Δcka qep j l tL t A] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun k_fs =>
        localAuthAtFixedDFShiftedPaper cka prng fs lam Δcka qep j l k_fs tL t A] {true} :=
  localAuthAtDFG_le_localAuthAtFixedDFG cka prng fs lam Δcka ⟨true, tL, t⟩
    (implEDFShiftedPaper l (hooksLocal cka prng fs ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
      (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩))
    (fun k => implEDFShiftedPaper l (hooksLocalFixed cka prng fs ⟨true, tL, t⟩ j k) (2 + Δcka) qep
      fs.maxSkip (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩))
    (Mode.policy ⟨true, tL, t⟩) j
    (fun k q _ hlt => stepLFixedDFShiftedPaper_eq_of_lt cka prng fs Δcka qep l ⟨true, tL, t⟩ k q hlt)
    (fun q esL' _ hr => mem_support_stepLDFShiftedPaper_sessions_le cka prng fs Δcka qep l
      ⟨true, tL, t⟩ q esL' hr)
    (fun q _ hle' hinv' => shiftLe_stepLDFShiftedPaper cka prng fs Δcka qep l ⟨true, tL, t⟩ q
      hle' hinv') A
omit [SampleableType KR] [SampleableType KC] in
theorem evalDist_runFDFShiftedPaper_eq_one_of_win (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (j : ℕ) (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esF : EStateF Γ T Sig SS RS M E K I) (st : FSGameState SS RS T M E) (hwin : st.win = true) :
    𝒟[runFDFShiftedPaper cka prng fs Δcka qep l mo j oa esF st] {true} = 1 :=
  evalDist_runFDFG_eq_one_of_win fs
    (implEDFShiftedPaper l (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    oa esF st hwin
theorem stepLFixedDFShiftedPaper_preserves_LHSDead (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (hmo : mo.auth = true) (j : ℕ) (k_fs : K)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I) (hdead : LHSDead Δcka mo j esL) :
    ∀ r ∈ support (stepLFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs q esL),
      LHSDead Δcka mo j r.2 := by
  intro r hr
  rcases q with n | ((q14 | P) | df)
  · exact stepLFixedDF_preserves_LHSDead cka prng fs Δcka qep mo hmo j k_fs (.inl n) esL hdead r hr
  · exact stepLFixedDF_preserves_LHSDead cka prng fs Δcka qep mo hmo j k_fs
      (.inr (.inl (.inl q14))) esL hdead r hr
  · exact corrEG_preserves_LHSDead cka prng fs Δcka mo j k_fs
      (fun s Q => s.corrAllowedPaper Q) (fun s Q => DeliverForge.afterCorrShifted l s Q)
      P esL hdead rfl rfl hr
  · exact stepLFixedDF_preserves_LHSDead cka prng fs Δcka qep mo hmo j k_fs
      (.inr (.inr df)) esL hdead r hr
theorem evalDist_runLocAtFixedDFShiftedPaper_eq_zero_of_dead (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (hmo : mo.auth = true) (j : ℕ) (k_fs : K)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) (hdead : LHSDead Δcka mo j esL) :
    𝒟[runLocAtFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs oa esL] {true} = 0 :=
  evalDist_runLocAtFixedDFG_eq_zero_of_dead Δcka mo
    (implEDFShiftedPaper l (hooksLocalFixed cka prng fs mo j k_fs) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy)
    j (stepLFixedDFShiftedPaper_preserves_LHSDead cka prng fs Δcka qep l mo hmo j k_fs) oa esL hdead
omit [SampleableType KR] [SampleableType KC] in
theorem evalDist_runLocAtFixedDFShiftedPaper_eq_zero_of_not_validGuess
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (k_fs : K)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = false)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool) (esL : EStateL Γ T Sig SS RS M E K I) :
    𝒟[runLocAtFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs oa esL] {true} = 0 :=
  evalDist_runLocAtFixedDFG_eq_zero_of_not_validGuess Δcka
    (implEDFShiftedPaper l (hooksLocalFixed cka prng fs mo j k_fs) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy)
    mo.policy j hvg oa esL
omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K] in
theorem syncLFS_corrDoom_true_of_vR_eq_some_none (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (mo : Mode) (j : ℕ) (k_fs : K)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true) (P : Party)
    {esL : EStateL Γ T Sig SS RS M E K I} {esF : EStateF Γ T Sig SS RS M E K I}
    {st : FSGameState SS RS T M E} (hs : SyncLFS fs Δcka qep mo j k_fs esL esF st)
    (hvR : (esF.g.st P).vR mo.tStar = some none) :
    P = Party.receiverOf mo.tStar ∧ mo.tStar ≤ esF.g.epoch P ∧
      ({ auth := true, tL := mo.tL, tStar := mo.tStar } : Policy).corrDoom esF.g P = true := by
  have hP : P = Party.receiverOf mo.tStar := by
    by_contra hP
    have hne : (P, mo.tStar) ≠ (Party.receiverOf mo.tStar, mo.tStar) :=
      fun h => hP (Prod.ext_iff.mp h).1
    rcases hs.hvR_other P mo.tStar hne with ⟨_, hF⟩ | ⟨rs, idx?, _, hF, _⟩ <;>
      (rw [hF] at hvR; cases hvR)
  subst hP
  have hge : mo.tStar ≤ esF.g.epoch (Party.receiverOf mo.tStar) := by
    rw [← hs.hepoch, ← hs.htcur_epoch]; by_contra hlt
    rw [(hs.hvR_target_lt (Nat.lt_of_not_le hlt)).2.1] at hvR; cases hvR
  exact ⟨rfl, hge, corrDoom_true_of_ge Δcka ⟨true, mo.tL, mo.tStar⟩ rfl hvg esF.g hge⟩
omit [SampleableType KR] [SampleableType KC] in
theorem leComp_corrEShiftedPaper_LFS (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (k_fs : K)
    (hauth : mo.auth = true) (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true) (P : Party)
    {esL : EStateL Γ T Sig SS RS M E K I} {esF : EStateF Γ T Sig SS RS M E K I}
    {st : FSGameState SS RS T M E} (hs : SyncLFS fs Δcka qep mo j k_fs esL esF st) :
    LeComp (StepRelFS fs Δcka qep mo j k_fs)
      (simulateQ lImpl
        ((corrEShiftedPaper l (hooksLocalFixed cka prng fs mo j k_fs) mo.policy P).run esL))
      ((simulateQ (implFS fs)
        ((corrEShiftedPaper l (hooksFS cka prng fs Δcka mo j) mo.policy P).run esF)).run st) :=
  leComp_corrEG_LFS cka prng fs Δcka qep mo j k_fs
    (fun s Q => s.corrAllowedPaper Q) (fun s Q => DeliverForge.afterCorrShifted l s Q)
    hauth hvg P hs
    (by simp only [GameState.corrAllowedPaper, ← hs.hchallF, hs.hchall])
    (by simp only [Policy.leakDoom, Policy.corrDoom, afterCorrShifted, GameState.leak,
          ← hs.hepoch, ← hs.htL, ← hs.hleaks])
    { hs with
      htL := by simp [afterCorrShifted, GameState.leak, hs.htL, hs.hepoch]
      hcomp := by simp [afterCorrShifted, GameState.leak, hs.htrans, hs.hcomp]
      hcomp_inv := comp_inv_afterCorrShifted esL.g l (2 + Δcka) (by omega) P
        (fun r hr => by rw [← hs.htcur_epoch r.pos.sender]; exact (hs.htrans_wf r hr).2.2.1)
        hs.hcomp_inv
      hleaks := by simp [afterCorrShifted, GameState.leak, hs.htL, hs.hepoch, hs.hleaks]
      hcorrs := by simp [afterCorrShifted, GameState.leak, hs.hepoch, hs.hcorrs]
      hcorr_sync := fun corrAt hcorr => by
        obtain ⟨hsJ, hqep, hheal, hcomp_mem⟩ := hs.hcorr_sync corrAt hcorr
        exact ⟨hsJ, hqep, healedBy_leak_false_of_false hheal, fun r hr hepoch_r hlt_r =>
          List.mem_append_right _ (hcomp_mem r hr hepoch_r hlt_r)⟩ }
    (fun hep => by
      dsimp only [afterCorrShifted, GameState.leak]
      exact healedBy_leak_false_of_le (by omega) (by split_ifs <;> cases P <;> omega))
    rfl
theorem leComp_stepLFixedDFShiftedPaper_stepFDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (j : ℕ) (k_fs : K) (hauth : mo.auth = true)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    {esL : EStateL Γ T Sig SS RS M E K I} {esF : EStateF Γ T Sig SS RS M E K I}
    {st : FSGameState SS RS T M E} (hs : SyncLFS fs Δcka qep mo j k_fs esL esF st) :
    LeComp (StepRelFS fs Δcka qep mo j k_fs)
      (stepLFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs q esL)
      (stepFDFShiftedPaper cka prng fs Δcka qep l mo j q esF st) := by
  by_cases hcorr : ∃ P, q = .inr (.inl (.inr P))
  · rcases hcorr with ⟨P, rfl⟩
    exact leComp_corrEShiftedPaper_LFS cka prng fs Δcka qep l mo j k_fs hauth hvg P hs
  · have hne : ∀ P, q ≠ .inr (.inl (.inr P)) := fun P h => hcorr ⟨P, h⟩
    rw [stepLFixedDFShiftedPaper, stepFDFShiftedPaper,
      implEDFShiftedPaper_eq_implEDF_of_ne_corr _ _ _ _ _ _ _ _ hne,
      implEDFShiftedPaper_eq_implEDF_of_ne_corr _ _ _ _ _ _ _ _ hne]
    exact leComp_stepLFixedDF_stepFDF cka prng fs Δcka qep mo j k_fs hauth hvg q hs
theorem runLocAtFixedDFShiftedPaper_le_runFDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ)
    (mo : Mode) (j : ℕ) (k_fs : K) (hauth : mo.auth = true)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esL : EStateL Γ T Sig SS RS M E K I} {esF : EStateF Γ T Sig SS RS M E K I}
    {st : FSGameState SS RS T M E} (hs : SyncLFS fs Δcka qep mo j k_fs esL esF st) :
    𝒟[runLocAtFixedDFShiftedPaper cka prng fs Δcka qep l mo j k_fs oa esL] {true} ≤
      𝒟[runFDFShiftedPaper cka prng fs Δcka qep l mo j oa esF st] {true} :=
  runLocAtFixedDFG_le_runFDFG fs Δcka qep mo
    (implEDFShiftedPaper l (hooksLocalFixed cka prng fs mo j k_fs) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy)
    (implEDFShiftedPaper l (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy)
    j k_fs (stepLFixedDFShiftedPaper_preserves_LHSDead cka prng fs Δcka qep l mo hauth j k_fs)
    (fun q _ _ _ hs' => leComp_stepLFixedDFShiftedPaper_stepFDFShiftedPaper cka prng fs Δcka qep l mo
      j k_fs hauth hvg q hs')
    oa hs
def runFSDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l : ℕ) (mo : Mode)
    (j : ℕ) (b : Bool) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    FSAEAD.AdversaryComp SS RS (Header T) M E
      (Option (Bool × EState (PartyState Γ T Sig (Option SS) (Option RS)) M (Header T × E)
        (FSState T Sig K I SS RS E))) :=
  engRunDFShiftedPaper l (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy
    (initFS cka prng fs lam mo j) {} b A
theorem localAuthAtFixedDFShiftedPaper_le_runFSDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δcka qep j l : ℕ) (k_fs : K) (b_fs : Bool) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthAtFixedDFShiftedPaper cka prng fs lam Δcka qep j l k_fs tL t A] {true} ≤
      𝒟[(simulateQ (implFS fs)
        (runFSDFShiftedPaper cka prng fs lam Δcka qep l ⟨true, tL, t⟩ j false A)).run
          (FSAEAD.initState fs k_fs b_fs) >>= fun z => pure z.2.win] {true} := by
  have hfs : runFSDFShiftedPaper cka prng fs lam Δcka qep l ⟨true, tL, t⟩ j false A = (do
      let (vpOpt, h₁) ← (initFS cka prng fs lam ⟨true, tL, t⟩ j).run {}
      match vpOpt with
      | none => pure none
      | some (vpA, vpB) => do
        let g₀ : Ctx Γ T Sig (Option SS) (Option RS) M E :=
          { st := fun | .A => vpA | .B => vpB, b := false }
        let res ← (simulateQ (implEDFShiftedPaper l (hooksFS cka prng fs Δcka ⟨true, tL, t⟩ j)
          (2 + Δcka) qep fs.maxSkip (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩)) A).run
          { g := g₀, h := h₁, abort := false }
        pure (some res)) := by
    simp only [runFSDFShiftedPaper, engRunDFShiftedPaper]
    congr 1; funext ⟨vp, h⟩; cases vp with
    | none => rfl
    | some vAB => rcases vAB with ⟨vA, vB⟩; rfl
  rw [hfs]
  exact localAuthAtFixedDFG_le_runFSDFG cka prng fs lam Δcka qep ⟨true, tL, t⟩ ⟨true, tL, t⟩ j k_fs b_fs
    (implEDFShiftedPaper l (hooksLocalFixed cka prng fs ⟨true, tL, t⟩ j k_fs) (2 + Δcka) qep
      fs.maxSkip (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩))
    (implEDFShiftedPaper l (hooksFS cka prng fs Δcka ⟨true, tL, t⟩ j) (2 + Δcka) qep fs.maxSkip
      (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩))
    rfl rfl (stepLFixedDFShiftedPaper_preserves_LHSDead cka prng fs Δcka qep l ⟨true, tL, t⟩ rfl j k_fs)
    (fun hvg q _ _ _ hs => leComp_stepLFixedDFShiftedPaper_stepFDFShiftedPaper cka prng fs Δcka qep l
      ⟨true, tL, t⟩ j k_fs rfl hvg q hs) A
theorem localAuthAtDFShiftedPaper_le_fsWinDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δcka qep j l t : ℕ) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthAtDFShiftedPaper cka prng fs lam Δcka qep j l (some (l - 1)) t A] {true} ≤
      FSAEAD.advantage fs (redFSAuthDFShiftedPaper cka prng fs lam Δcka qep j l t A) :=
  localAuthAtDFG_le_fsWinDFG fs _ _ _
    (localAuthAtDFShiftedPaper_le_localAuthAtFixedDFShiftedPaper cka prng fs lam Δcka qep j l
      (some (l - 1)) t A)
    (fun k_fs b_fs => localAuthAtFixedDFShiftedPaper_le_runFSDFShiftedPaper cka prng fs lam Δcka
      qep j l k_fs b_fs (some (l - 1)) t A)
end AuthL11ShiftedPaper
/-- Shifted-paper Lemma 11 for `DeliverForge`: the PRF-PRNG branch of `redPRNGAuthDFShiftedPaper`
is bounded by the sum over `j < q` of the FS-AEAD advantages of `redFSAuthDFShiftedPaper j`. -/
theorem lemma11_df_shifted_paper [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l t q : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFShiftedPaper cka prng fs lam Δcka qep l t A)] {true} ≤
      ∑ j ∈ Finset.range q,
        FSAEAD.advantage fs (redFSAuthDFShiftedPaper cka prng fs lam Δcka qep j l t A) := by
  refine le_trans (branch_redPRNGAuthDFShiftedPaper_le_localAuthDFShiftedPaper cka prng fs lam Δcka
    qep l t A) ?_
  refine le_trans (localAuthDFShiftedPaper_le_sum_localAuthAtDFShiftedPaper cka prng fs lam Δcka qep
    l (some (l - 1)) t q A hq) ?_
  exact Finset.sum_le_sum fun j _ =>
    localAuthAtDFShiftedPaper_le_fsWinDFShiftedPaper cka prng fs lam Δcka qep j l t A
end CryptoGames.SM.Construction.DeliverForge
