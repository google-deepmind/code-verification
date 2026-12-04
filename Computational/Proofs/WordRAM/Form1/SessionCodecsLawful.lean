/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Specifications.Session.PrimOracle
public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import transitive signature types
public meta import Lean.Elab.Tactic.Basic

/-!
# Form-1 bridge: codec laws for the native Session codecs

Untrusted. Proves the prefix round-trip law `LawfulBitCodec` (and, where the native codec is
only canonical, the weaker `CanonBitCodec` law) for the native Session codecs of
`Specifications/MainSecurity/SessionCodecs.lean` and `Specifications/Session/NativeCodecs.lean`,
and for the query domains and query/answer sigmas of every Session challenger spec `W` of
`Session/HeadlineRAM.lean`:

* `PtPrfG`, `CkaG`, `PrngG`, `FsG`, `FsPubG`, `SlotG`: Domain and sigma lawful, given
  `hPt : LawfulBitCodec Pt`;
* `SaltPrfG`, `WireG ℓ`, `SessG ℓ`: Domain and sigma lawful (no `Pt`);
* `Fig8G`, `Fig8DFG`: Domain lawful; sigma only `CanonBitCodec` (the `PartyState` codec
  serialises the receive table `vR` on `0 … tcur` only, so a corrupt answer round-trips to a
  state that agrees with the original on its encoding but possibly not on `vR t` for `t > tcur`).

Every sigma result also comes in a `CanonBitCodec` form (`canon_*_sigma`), which is the shape of
the Range conjunct of `RAMTransducerBounded` / `RAMTwoStageBounded`.
-/

public section

set_option autoImplicit false

open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_addOracleSigma lawfulBitCodec_bitVec lawfulBitCodec_bool lawfulBitCodec_fin lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_singleOracleSigma lawfulBitCodec_sum lawfulBitCodec_uint8 lawfulBitCodec_unit lawfulBitCodec_vector)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (IdentityKey PublicKey SignalHeader)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG FsPubG PrngG PtPrfG SaltPrfG SessG SlotG WireG)
open MainSecurity (BitCodec CanonBitCodec LawfulBitCodec bitCodecPt instBitCodecPartyState)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicSpqrKemOp AtomicSymOp)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod listIdxCodec sessPrimSpec symOpList)

namespace Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

open OracleComp OracleSpec

/-- Round-trip up to encoding: the trusted `CanonBitCodec` (D-8). -/
abbrev Canon (α : Type) [BitCodec α] : Prop := CanonBitCodec α

theorem canon_of_lawful {α : Type} [BitCodec α] (h : LawfulBitCodec α) : Canon α :=
  h.canon

/-! ## Unfolding named codec instances

Named codec instances (`instBitCodecParty := BitCodec.via …`, `instBitCodecSMSpecDomain :=
inferInstance`, per-op instances built by `cases o <;> infer_instance`, …) are constants that
`apply` does not unfold. `unfold_codec_inst` rewrites the instance argument of a
`LawfulBitCodec α inst` / `CanonBitCodec α inst` goal (definitionally) by delta / iota steps
until its head is a structural codec that one of the combinator lemmas matches. -/

open Lean Elab Tactic Meta in
/-- Unfold the codec instance of a `LawfulBitCodec` / `CanonBitCodec` goal to a structural head. -/
elab "unfold_codec_inst" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let fn := t.getAppFn
  let args := t.getAppArgs
  let lastStr : Name → String := fun n => match n with
    | .str _ s => s
    | _ => ""
  let okGoal := match fn with
    | .const n _ => (lastStr n == "LawfulBitCodec" || lastStr n == "CanonBitCodec") && args.size == 2
    | _ => false
  unless okGoal do throwError "unfold_codec_inst: goal is not LawfulBitCodec/CanonBitCodec"
  let stops : List String := ["instBitCodecUnit", "instBitCodecBool", "instBitCodecNat",
    "instBitCodecFin", "instBitCodecBitVec", "instBitCodecUInt8", "instBitCodecOption",
    "instBitCodecProd", "instBitCodecSum", "instBitCodecList", "instBitCodecVector",
    "instBitCodecUnifSigma", "instBitCodecSingleOracleSigma", "instBitCodecAddOracleSigma",
    "via", "bitCodecPt", "listIdxCodec", "instBitCodecPartyState", "mk",
    "instBitCodecSessPrimQuery", "instBitCodecSessPrimSigma", "instBitCodecAtomicSymOp",
    "instBitCodecSessOp", "instBitCodecEmpty", "instBitCodecPEmpty"]
  let isStop : Expr → Bool := fun e => match e.getAppFn with
    | .const n _ => stops.contains (lastStr n)
    | _ => true
  let mut inst := args[1]!
  let mut changed := false
  for _ in [0:256] do
    if isStop inst then break
    let inst' ← whnfCore inst
    if inst' != inst then
      inst := inst'
      changed := true
      continue
    match ← withTransparency .all (unfoldDefinition? inst) with
    | some i =>
      inst := i
      changed := true
    | none => break
  unless changed do throwError "unfold_codec_inst: no progress"
  let g' ← g.replaceTargetDefEq (mkAppN fn #[args[0]!, inst])
  replaceMainGoal [g']

/-! ## Transport along `BitCodec.via` and `bitCodecPt` -/

theorem lawful_via {α β : Type} {inst : BitCodec α} {f : β → α} {g : α → β}
    (hα : @LawfulBitCodec α inst) (hgf : ∀ x, g (f x) = x) :
    @LawfulBitCodec β (MainSecurity.BitCodec.via f g) := by
  intro x rest
  change (MainSecurity.BitCodec.decode (α := α) (MainSecurity.BitCodec.encode (f x) ++ rest)).map
    (fun (a, r) => (g a, r)) = some (x, rest)
  rw [hα (f x) rest]
  simp [hgf]

theorem canon_via {α β : Type} {inst : BitCodec α} {f : β → α} {g : α → β}
    (hα : @LawfulBitCodec α inst) (hfgf : ∀ x, f (g (f x)) = f x) :
    @CanonBitCodec β (MainSecurity.BitCodec.via f g) := by
  intro x rest
  refine ⟨g (f x), ?_, ?_⟩
  · change (MainSecurity.BitCodec.decode (α := α) (MainSecurity.BitCodec.encode (f x) ++ rest)).map
      (fun (a, r) => (g a, r)) = some (g (f x), rest)
    rw [hα (f x) rest]
    rfl
  · change MainSecurity.BitCodec.encode (f (g (f x))) = MainSecurity.BitCodec.encode (f x)
    rw [hfgf]

theorem lawful_bitCodecPt {Pt : Type} (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hPK : LawfulBitCodec PublicKey) (h : ∀ p, decT (encT p) = some p) :
    @LawfulBitCodec Pt (bitCodecPt encT decT) := by
  intro p rest
  change (do
    let (pk, r) ← MainSecurity.BitCodec.decode (α := PublicKey) (MainSecurity.BitCodec.encode (encT p) ++ rest)
    let p' ← decT pk
    pure (p', r)) = some (p, rest)
  rw [hPK (encT p) rest]
  simp [h]

/-! ## Canonical combinators (only what the Fig. 8 sigmas need) -/

theorem canon_option {α : Type} [BitCodec α] (h : CanonBitCodec α) :
    CanonBitCodec (Option α) := by
  intro o rest
  cases o with
  | none => exact ⟨none, rfl, rfl⟩
  | some x =>
    obtain ⟨y, hy, he⟩ := h x rest
    refine ⟨some y, ?_, ?_⟩
    · change (MainSecurity.BitCodec.decode (MainSecurity.BitCodec.encode x ++ rest)).map
        (fun (y, tail) => (some y, tail)) = some (some y, rest)
      rw [hy]
      rfl
    · change true :: MainSecurity.BitCodec.encode y = true :: MainSecurity.BitCodec.encode x
      rw [he]

theorem canon_singleOracleSigma {Q R : Type} [BitCodec Q] [BitCodec R]
    (hQ : LawfulBitCodec Q) (hR : CanonBitCodec R) :
    CanonBitCodec (Σ q : (Q →ₒ R).Domain, (Q →ₒ R).Range q) := by
  rintro ⟨q, r⟩ rest
  obtain ⟨y, hy, he⟩ := hR r rest
  refine ⟨⟨q, y⟩, ?_, ?_⟩
  · change (do
      let (a', r1) ← MainSecurity.BitCodec.decode (α := Q) (MainSecurity.BitCodec.encode q ++ MainSecurity.BitCodec.encode r ++ rest)
      let (b', r2) ← MainSecurity.BitCodec.decode (α := R) r1
      some ((a', b'), r2)).map
        (fun ((q', r'), tail) => (Sigma.mk (β := (Q →ₒ R).Range) q' r', tail)) =
      some (Sigma.mk (β := (Q →ₒ R).Range) q y, rest)
    rw [List.append_assoc, hQ q _]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hy]
    rfl
  · change MainSecurity.BitCodec.encode q ++ MainSecurity.BitCodec.encode (α := R) y =
      MainSecurity.BitCodec.encode q ++ MainSecurity.BitCodec.encode (α := R) r
    rw [he]

theorem canon_addOracleSigma {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    [BitCodec (Σ q : spec₂.Domain, spec₂.Range q)]
    (h₁ : CanonBitCodec (Σ q : spec₁.Domain, spec₁.Range q))
    (h₂ : CanonBitCodec (Σ q : spec₂.Domain, spec₂.Range q)) :
    CanonBitCodec (Σ q : (spec₁ + spec₂).Domain, (spec₁ + spec₂).Range q) := by
  intro qr rest
  rcases qr with ⟨q₁ | q₂, r⟩
  · obtain ⟨⟨q', r'⟩, hy, he⟩ := h₁ ⟨q₁, r⟩ rest
    refine ⟨Sigma.mk (β := (spec₁ + spec₂).Range) (.inl q') r', ?_, ?_⟩
    · change (do
        let (s, tail) ← (MainSecurity.BitCodec.decode (α := Σ q : spec₁.Domain, spec₁.Range q)
            (MainSecurity.BitCodec.encode (⟨q₁, r⟩ : Σ q, spec₁.Range q) ++ rest)).map
              (fun (a, tail) => (Sum.inl (β := Σ q : spec₂.Domain, spec₂.Range q) a, tail))
        match s with
        | .inl ⟨q₁', r₁'⟩ => some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inl q₁') r₁', tail)
        | .inr ⟨q₂', r₂'⟩ => some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inr q₂') r₂', tail)) =
        some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inl q') r', rest)
      rw [hy]
      rfl
    · change false :: MainSecurity.BitCodec.encode (⟨q', r'⟩ : Σ q, spec₁.Range q) =
        false :: MainSecurity.BitCodec.encode (⟨q₁, r⟩ : Σ q, spec₁.Range q)
      rw [he]
  · obtain ⟨⟨q', r'⟩, hy, he⟩ := h₂ ⟨q₂, r⟩ rest
    refine ⟨Sigma.mk (β := (spec₁ + spec₂).Range) (.inr q') r', ?_, ?_⟩
    · change (do
        let (s, tail) ← (MainSecurity.BitCodec.decode (α := Σ q : spec₂.Domain, spec₂.Range q)
            (MainSecurity.BitCodec.encode (⟨q₂, r⟩ : Σ q, spec₂.Range q) ++ rest)).map
              (fun (b, tail) => (Sum.inr (α := Σ q : spec₁.Domain, spec₁.Range q) b, tail))
        match s with
        | .inl ⟨q₁', r₁'⟩ => some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inl q₁') r₁', tail)
        | .inr ⟨q₂', r₂'⟩ => some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inr q₂') r₂', tail)) =
        some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inr q') r', rest)
      rw [hy]
      rfl
    · change true :: MainSecurity.BitCodec.encode (⟨q', r'⟩ : Σ q, spec₂.Range q) =
        true :: MainSecurity.BitCodec.encode (⟨q₂, r⟩ : Σ q, spec₂.Range q)
      rw [he]

/-! ## Structural closers -/

/-- Structural lawfulness closer: products, sums, options, lists, vectors, oracle sigmas,
`BitCodec.via` transports with a retraction, named instances (unfolded), and lawful leaves in
context. -/
macro "lawful_codec" : tactic => `(tactic|
      repeat' (first
        | assumption
        | exact lawfulBitCodec_unit
        | exact lawfulBitCodec_bool
        | exact lawfulBitCodec_nat
        | exact lawfulBitCodec_fin _
        | exact lawfulBitCodec_bitVec _
        | exact lawfulBitCodec_uint8
        | apply lawfulBitCodec_addOracleSigma
        | apply lawfulBitCodec_singleOracleSigma
        | apply lawfulBitCodec_prod
        | apply lawfulBitCodec_sum
        | apply lawfulBitCodec_option
        | apply lawfulBitCodec_list
        | apply lawfulBitCodec_vector
        | apply lawful_via
        | (apply lawful_listIdx; intro a; cases a <;> decide)
        | unfold_codec_inst
        | (intro x; rfl)
        | (intro x; cases x <;> rfl)))

/-! ## The `PartyState` codec is canonical -/

theorem canon_partyState {Γ T Sig SS RS : Type} [BitCodec Γ] [BitCodec T] [BitCodec Sig]
    [BitCodec SS] [BitCodec RS] (hΓ : LawfulBitCodec Γ) (hT : LawfulBitCodec T)
    (hSig : LawfulBitCodec Sig) (hSS : LawfulBitCodec SS) (hRS : LawfulBitCodec RS) :
    CanonBitCodec (CryptoGames.SM.Construction.PartyState Γ T Sig SS RS) := by
  delta instBitCodecPartyState
  apply canon_via
  · lawful_codec
  intro s
  cases s
  simp only [Prod.mk.injEq, true_and, and_true]
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  simp [List.getD_eq_getElem?_getD, ht]

/-- Structural canonicity closer for oracle sigmas whose answers may contain a `PartyState`. -/
macro "canon_codec" : tactic => `(tactic|
      repeat' (first
        | (refine canon_of_lawful ?_; lawful_codec; done)
        | apply canon_addOracleSigma
        | (refine canon_singleOracleSigma ?_ ?_; · lawful_codec; done)
        | apply canon_option
        | (apply canon_partyState <;> (lawful_codec; done))
        | unfold_codec_inst))

/-! ## Base Session codecs -/

theorem lawful_party : LawfulBitCodec Party := by lawful_codec
theorem lawful_publicKey : LawfulBitCodec PublicKey := by lawful_codec
theorem lawful_identityKey : LawfulBitCodec IdentityKey := by lawful_codec
theorem lawful_uint32 : LawfulBitCodec UInt32 := by lawful_codec
theorem lawful_libsignalMsgPublicPart : LawfulBitCodec LibsignalMsgPublicPart := by lawful_codec
theorem lawful_signalHeader : LawfulBitCodec SignalHeader := by lawful_codec

/-! ## Primitive-oracle codecs (`SessionPrim`) -/

section Prim


theorem dec_enc {α : Type} [BitCodec α] (h : LawfulBitCodec α) (x : α) (rest : List Bool) :
    MainSecurity.BitCodec.decode (MainSecurity.BitCodec.encode x ++ rest) = some (x, rest) := h x rest

theorem lawful_listIdx {α : Type} [DecidableEq α] (l : List α) (hl : ∀ a, a ∈ l) :
    @LawfulBitCodec α (listIdxCodec l) := by
  intro a rest
  change (MainSecurity.BitCodec.decode (α := Nat) (MainSecurity.BitCodec.encode (l.idxOf a) ++ rest)).bind
    (fun (n, r) => l[n]?.map (·, r)) = some (a, rest)
  rw [dec_enc lawfulBitCodec_nat]
  simp [List.getElem?_idxOf (hl a)]

theorem lawful_atomicSymOp : LawfulBitCodec AtomicSymOp := by
  intro o rest
  cases o
  case hmacSha256Op w =>
    change (do
      let (t, r) ← MainSecurity.BitCodec.decode (α := Nat)
        (MainSecurity.BitCodec.encode (0 : Nat) ++ MainSecurity.BitCodec.encode (w : Nat) ++ rest)
      match t with
      | 0 => do
          let (w, r) ← MainSecurity.BitCodec.decode (α := Nat) r
          if h : 0 < w then some (ReductionDsl.AtomicSymOp.hmacSha256Op ⟨w, h⟩, r) else none
      | t + 1 => symOpList[t]?.map (·, r)) = some (.hmacSha256Op w, rest)
    rw [List.append_assoc, dec_enc lawfulBitCodec_nat]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [dec_enc lawfulBitCodec_nat]
    simp [w.pos]
    rfl
  all_goals
    change (do
      let (t, r) ← MainSecurity.BitCodec.decode (α := Nat) (MainSecurity.BitCodec.encode (symOpList.idxOf _ + 1) ++ rest)
      match t with
      | 0 => do
          let (w, r) ← MainSecurity.BitCodec.decode (α := Nat) r
          if h : 0 < w then some (ReductionDsl.AtomicSymOp.hmacSha256Op ⟨w, h⟩, r) else none
      | t + 1 => symOpList[t]?.map (·, r)) = some (_, rest)
    rw [dec_enc lawfulBitCodec_nat]
    rfl

/-- Lawfulness of an "index, then dependent payload" codec. -/
theorem lawful_depSigma {O : Type} {D : O → Type} [BitCodec O] [∀ o, BitCodec (D o)]
    (hO : LawfulBitCodec O) (hD : ∀ o, LawfulBitCodec (D o)) :
    @LawfulBitCodec (Σ o, D o)
      { encode := fun q => MainSecurity.BitCodec.encode q.1 ++ MainSecurity.BitCodec.encode (α := D q.1) q.2
        decode := fun bs => do
          let (o, r) ← MainSecurity.BitCodec.decode (α := O) bs
          let (x, r) ← MainSecurity.BitCodec.decode (α := D o) r
          some (⟨o, x⟩, r) } := by
  rintro ⟨o, x⟩ rest
  change (do
      let (o', r) ← MainSecurity.BitCodec.decode (α := O) (MainSecurity.BitCodec.encode o ++ MainSecurity.BitCodec.encode x ++ rest)
      let (x', r) ← MainSecurity.BitCodec.decode (α := D o') r
      some ((⟨o', x'⟩ : Σ o, D o), r)) = some (⟨o, x⟩, rest)
  rw [List.append_assoc, dec_enc hO]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [dec_enc (hD o)]
  rfl

theorem lawful_sessOp : LawfulBitCodec SessOp := by
  have hG : LawfulBitCodec AtomicGroupOp := by
    unfold_codec_inst
    exact lawful_listIdx _ (by intro a; cases a <;> decide)
  have hS : LawfulBitCodec AtomicSpqrKemOp := by
    unfold_codec_inst
    exact lawful_listIdx _ (by intro a; cases a <;> decide)
  have hC : LawfulBitCodec AtomicCurveCheckOp := by
    unfold_codec_inst
    exact lawful_listIdx _ (by intro a; cases a <;> decide)
  intro o rest
  cases o with
  | ptEnc | ptDec | samplePt =>
    change (do
      let (t, r) ← MainSecurity.BitCodec.decode (α := Nat) (MainSecurity.BitCodec.encode (α := Nat) _ ++ rest)
      match t with
      | 0 => (MainSecurity.BitCodec.decode (α := AtomicSymOp) r).map fun (o, r) => (SessionPrim.SessOp.sym o, r)
      | 1 => (MainSecurity.BitCodec.decode (α := AtomicGroupOp) r).map fun (o, r) => (SessionPrim.SessOp.grp o, r)
      | 2 => (MainSecurity.BitCodec.decode (α := AtomicSpqrKemOp) r).map fun (o, r) => (SessionPrim.SessOp.spqr o, r)
      | 3 => some (SessionPrim.SessOp.ptEnc, r)
      | 4 => some (SessionPrim.SessOp.ptDec, r)
      | 5 => (MainSecurity.BitCodec.decode (α := AtomicCurveCheckOp) r).map fun (o, r) => (SessionPrim.SessOp.curve o, r)
      | 6 => some (SessionPrim.SessOp.samplePt, r)
      | _ => none) = some (_, rest)
    rw [dec_enc lawfulBitCodec_nat]
    rfl
  | sym o | grp o | spqr o | curve o =>
    change (do
      let (t, r) ← MainSecurity.BitCodec.decode (α := Nat) (MainSecurity.BitCodec.encode _ ++ MainSecurity.BitCodec.encode o ++ rest)
      match t with
      | 0 => (MainSecurity.BitCodec.decode (α := AtomicSymOp) r).map fun (o, r) => (SessionPrim.SessOp.sym o, r)
      | 1 => (MainSecurity.BitCodec.decode (α := AtomicGroupOp) r).map fun (o, r) => (SessionPrim.SessOp.grp o, r)
      | 2 => (MainSecurity.BitCodec.decode (α := AtomicSpqrKemOp) r).map fun (o, r) => (SessionPrim.SessOp.spqr o, r)
      | 3 => some (SessionPrim.SessOp.ptEnc, r)
      | 4 => some (SessionPrim.SessOp.ptDec, r)
      | 5 => (MainSecurity.BitCodec.decode (α := AtomicCurveCheckOp) r).map fun (o, r) => (SessionPrim.SessOp.curve o, r)
      | 6 => some (SessionPrim.SessOp.samplePt, r)
      | _ => none) = some (_, rest)
    rw [List.append_assoc, dec_enc lawfulBitCodec_nat]
    simp only [Option.bind_eq_bind, Option.bind_some]
    first
      | rw [dec_enc lawful_atomicSymOp]; rfl
      | rw [dec_enc hG]; rfl
      | rw [dec_enc hS]; rfl
      | rw [dec_enc hC]; rfl

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]

theorem lawful_sessDom (hPt : LawfulBitCodec Pt) (o : SessOp) :
    LawfulBitCodec (SessionPrim.SessOp.Dom ℓ Pt o) := by
  have := lawful_publicKey
  have := lawful_identityKey
  cases o with
  | sym o => cases o <;> lawful_codec
  | grp o => cases o <;> lawful_codec
  | spqr o => cases o <;> lawful_codec
  | curve o => cases o <;> lawful_codec
  | ptEnc | ptDec | samplePt => lawful_codec

theorem lawful_sessCod (hPt : LawfulBitCodec Pt) (o : SessOp) :
    LawfulBitCodec (SessionPrim.SessOp.Cod ℓ Pt o) := by
  have := lawful_publicKey
  have := lawful_identityKey
  cases o with
  | sym o => cases o <;> lawful_codec
  | grp o => cases o <;> lawful_codec
  | spqr o => cases o <;> lawful_codec
  | curve o => lawful_codec
  | ptEnc | ptDec | samplePt => lawful_codec

theorem lawful_sessPrimQuery (hPt : LawfulBitCodec Pt) : LawfulBitCodec (SessPrimQuery ℓ Pt) :=
  lawful_depSigma lawful_sessOp (lawful_sessDom ℓ Pt hPt)

theorem lawful_sessPrimDomain (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (sessPrimSpec ℓ Pt).Domain :=
  lawful_sessPrimQuery ℓ Pt hPt

theorem lawful_sessPrimSigma (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q) :=
  @lawful_depSigma (SessPrimQuery ℓ Pt) (fun q => SessionPrim.SessOp.Cod ℓ Pt q.1) _
    (fun q => instBitCodecSessCod ℓ Pt q.1) (lawful_sessPrimQuery ℓ Pt hPt)
    (fun q => lawful_sessCod ℓ Pt hPt q.1)

theorem canon_sessPrimSigma (hPt : LawfulBitCodec Pt) :
    CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q) :=
  (lawful_sessPrimSigma ℓ Pt hPt).canon

/-- Domain law of the advWire challenger `sessPrimSpec ℓ Pt + W`. -/
theorem lawful_primAdd_domain {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain]
    (hPt : LawfulBitCodec Pt) (hW : LawfulBitCodec W.Domain) :
    LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain :=
  lawfulBitCodec_sum (lawful_sessPrimQuery ℓ Pt hPt) hW

/-- Range law of the advWire challenger `sessPrimSpec ℓ Pt + W`. -/
theorem canon_primAdd_sigma {ιW : Type} (W : OracleSpec ιW)
    [BitCodec (Σ q : W.Domain, W.Range q)]
    (hPt : LawfulBitCodec Pt) (hW : CanonBitCodec (Σ q : W.Domain, W.Range q)) :
    CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q) :=
  canon_addOracleSigma (canon_sessPrimSigma ℓ Pt hPt) hW

end Prim

/-! ## Session challenger specs -/

section Wires

open OracleComp OracleSpec

variable (Pt : Type) [BitCodec Pt] (ℓ : ℕ)

theorem lawful_sessG_domain : LawfulBitCodec (SessG ℓ).Domain := by
  have := lawful_party; have := lawful_publicKey; have := lawful_identityKey
  lawful_codec
theorem lawful_sessG_sigma : LawfulBitCodec (Σ q : (SessG ℓ).Domain, (SessG ℓ).Range q) := by
  have := lawful_party; have := lawful_publicKey; have := lawful_identityKey
  lawful_codec

theorem lawful_saltPrfG_domain : LawfulBitCodec SaltPrfG.Domain := by lawful_codec
theorem lawful_saltPrfG_sigma : LawfulBitCodec (Σ q : SaltPrfG.Domain, SaltPrfG.Range q) := by
  lawful_codec

theorem lawful_wireG_domain : LawfulBitCodec (WireG ℓ).Domain := by
  have := lawful_signalHeader; lawful_codec
theorem lawful_wireG_sigma : LawfulBitCodec (Σ q : (WireG ℓ).Domain, (WireG ℓ).Range q) := by
  have := lawful_signalHeader; lawful_codec

variable (hPt : LawfulBitCodec Pt)
include hPt
set_option linter.unusedSectionVars false

theorem lawful_ptPrfG_domain : LawfulBitCodec (PtPrfG Pt).Domain := by lawful_codec
theorem lawful_ptPrfG_sigma : LawfulBitCodec (Σ q : (PtPrfG Pt).Domain, (PtPrfG Pt).Range q) := by
  lawful_codec

theorem lawful_ckaG_domain : LawfulBitCodec (CkaG Pt).Domain := by lawful_codec
theorem lawful_ckaG_sigma : LawfulBitCodec (Σ q : (CkaG Pt).Domain, (CkaG Pt).Range q) := by
  lawful_codec

theorem lawful_prngG_domain : LawfulBitCodec (PrngG Pt).Domain := by lawful_codec
theorem lawful_prngG_sigma : LawfulBitCodec (Σ q : (PrngG Pt).Domain, (PrngG Pt).Range q) := by
  lawful_codec

theorem lawful_fsG_domain : LawfulBitCodec (FsG Pt ℓ).Domain := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; lawful_codec
theorem lawful_fsG_sigma : LawfulBitCodec (Σ q : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range q) := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; lawful_codec

theorem lawful_fsPubG_domain : LawfulBitCodec (FsPubG Pt ℓ).Domain := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; lawful_codec
theorem lawful_fsPubG_sigma :
    LawfulBitCodec (Σ q : (FsPubG Pt ℓ).Domain, (FsPubG Pt ℓ).Range q) := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; lawful_codec

theorem lawful_slotG_domain : LawfulBitCodec (SlotG Pt ℓ).Domain := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; lawful_codec
theorem lawful_slotG_sigma : LawfulBitCodec (Σ q : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range q) := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; lawful_codec

theorem lawful_fig8G_domain : LawfulBitCodec (Fig8G Pt ℓ).Domain := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; have := lawful_party
  lawful_codec
theorem canon_fig8G_sigma : CanonBitCodec (Σ q : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range q) := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; have := lawful_party
  canon_codec

theorem lawful_fig8DFG_domain : LawfulBitCodec (Fig8DFG Pt ℓ).Domain := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; have := lawful_party
  lawful_codec
theorem canon_fig8DFG_sigma :
    CanonBitCodec (Σ q : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range q) := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; have := lawful_party
  canon_codec

end Wires

end Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

-- AUTO-BRIDGE BEGIN
namespace CryptoVerification.E2E.RAM
export Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
  (lawful_sessG_domain lawful_sessG_sigma lawful_saltPrfG_domain lawful_saltPrfG_sigma
   lawful_wireG_domain lawful_wireG_sigma lawful_ptPrfG_domain lawful_ptPrfG_sigma
   lawful_ckaG_domain lawful_ckaG_sigma lawful_prngG_domain lawful_prngG_sigma
   lawful_fsG_domain lawful_fsG_sigma lawful_fsPubG_domain lawful_fsPubG_sigma
   lawful_slotG_domain lawful_slotG_sigma lawful_fig8G_domain canon_fig8G_sigma
   lawful_fig8DFG_domain canon_fig8DFG_sigma)
end CryptoVerification.E2E.RAM
-- AUTO-BRIDGE END
