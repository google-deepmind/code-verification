/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness -- proof-setup: allow-public-import
import Computational.Specifications.Pqxdh.Security.NativeCodecs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Concrete Single-Stage PQXDH Native Transducer Linkers (`PqxdhLink1Witness`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `std3` axioms only). Instantiates the generic
1-stage linked native word-RAM program `Link1Params.prog` (`Link1Params.transducerLink1_target` from
`TransducerLink1`) across all **7 single-stage arms** of Lemma 1:

* `KeyIndTransducerLinks.sig_link` (`keyInd_sig_link`) and `KeyIndTransducerLinks.gdh_link`
  (`keyInd_gdh_link`);
* `AuthTransducerLinks.sig_link` (`auth_sig_link`), `AuthTransducerLinks.gdh_link` (`auth_gdh_link`),
  `AuthTransducerLinks.ck_link` (`auth_ck_link`), `AuthTransducerLinks.mk_link` (`auth_mk_link`), and
  `AuthTransducerLinks.int_link` (`auth_int_link`);
* Combined Lemma-1 link assemblers `keyIndTransducerLinks_of_exec` and `authTransducerLinks_of_exec`
  wiring `PqxdhLink2Witness.keyIndTransducerLinks_of_oneStage` and
  `PqxdhLink2Witness.authTransducerLinks_of_oneStage` at `keyIndAdviceBudget` (`2 ^ 42`) and
  `authAdviceBudget` (`2 ^ 45`).

Key design choices:
1. **`w = 64`-safe tight bank sizing:** `bankSize := min T_unif T_split + nIO + 2` (matching
   `Res1ForAbstract`'s space bound `S_red` and staying `< pqxdhAddrBudget < 2 ^ (w - 4)` under
   `RAMWidthOK w (16 * pqxdhAddrBudget ...) nIO`), never setting `bankSize := 2 ^ (w - 4)`.
2. **Single `K = 2` invocation of `transducerLink1_target`:** selects `stepMax` by comparing
   `stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off`, discharging `hTL ≤ pqxdhTimeH` in
   both the uniform (`4 * T_unif ≤ 2 * ramTime`) and per-kind (`2 * T_split ≤ ramTime`) regimes
   without duplicating loop invariants.
3. **Two-step `capQ₀` stripping + `restrictHonest` simulation:** strips `capQ₀` first via
   `ShortAnsAt W ansW` (`simulateQ_capQ_eq_of_restrictAnsAt` / `simulateQ_stateful_capQ_eq_of_restrictAnsAt`,
   without requiring `Inhabited.default` to satisfy `MkAnsHonest` or `IntAnsHonest`), then equates
   uncapped `R.evalKernel` with `g x` via `restrictHonest (honestW ∩ ShortAnsAt W ansW)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.PqxdhLink1Witness

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithin
  GameWireCodec LawfulBitCodec OracleRAMTransducer RAMCfg RAMInstr RAMKindBudget RAMMacros
  RAMPhaseCanonQueriesAt RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt TargetRAMWithin TransducerWireSpec ansBudgetSum capDec capImpl capQ capQ₀
  decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase linkOverhead natFieldBits natToBits packBits
  ramComposeD ramInstrBits ramKindIO ramLinkFactor ramProgramBits ramQueryIOK ramTime ramTime0
  ramTimeK ramWireMax restrictAnsAt routeUnifAssoc runnerIOK specAnsAt stepFuel supportAnsAt
  unifAssocBridge unifBridge wordsFor)
open _root_.SignalPqxdh (AuthAdversary AuthResponse BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  DdhQuery GapDhWithSign GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KeyIndAdversary
  KeyIndResponse MessageKeys PrfChainKey PrfCkAdv PrfHmac PrfHmacAdv PrfHmacQuery PrfMsgKeys
  PrfMsgKeysAdv PrfMsgKeysQuery PrimBaseSpec PrimQuery Primitives QueryBudget Setup SigQuery
  authMaxWireLen authSpec chainKdfNextRef chainKdfSeedRef deriveMsgKeysRef fitBytesRef_length
  gapDhOracleSpec gapDhWithSignExp gapSigEufCmaExp gdhPrimQueryBudget gdhQueryBudget hmacSha256Ref
  isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery keyIndSpec prfCkExp prfHmacExp prfHmacSpec
  prfMsgKeysExp prfMsgKeysSpec primBaseImpl primImpl primQueryBudget primSpec sampleBytes32
  sampleMessageKeys80 sampleRandom64 sampleScalar32 sha256Ref sigAndDdhSpec sigOracleSpec
  word128ToBytes word256ToBytes)
open _root_.SignalPqxdh.NativeCodecs (enc instBitCodecAuthQuery instBitCodecAuthResponse
  instBitCodecDRKey instBitCodecKeyIndQuery instBitCodecKeyIndResponse instBitCodecMessageKeys
  instBitCodecPrfHmacQuery instBitCodecPrfMsgKeysQuery instBitCodecPrimQuery instBitCodecSigQuery
  sigmaCodec)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts authQueryKind
  keyIndKindCounts keyIndQueryKind stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame ckAdvOf ckWire gdhAdvOf gdhWire
  instInhabitedGapDhOracleSpecRange instInhabitedPrfHmacSpecRange instInhabitedPrfMsgKeysSpecRange
  instInhabitedPrimSpecRange instInhabitedSigOracleSpecRange intAdvOf intWire keyIndGame mkAdvOf
  mkWire pqxdhRAMTime pqxdhRAMTimeSplit sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (GapDhNativeRAMWithin
  GapSigNativeRAMWithin PrfCkNativeRAMWithin PrfHmacNativeRAMWithin
  PrfMsgKeysNativeRAMWithin SetupFits32 SpqrOutBounded authAdviceBudget authWireMin
  instBitCodecAuthSigma instBitCodecKeyIndSigma keyIndAdviceBudget pqxdhAddrBudget pqxdhDescH
  pqxdhTimeH prfHmacAnsBudget prfMsgKeysAnsBudget primAnsBudget ramWireMin sigAndDdhAnsBudget)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool lawfulBitCodec_prod)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (answersFitAt_sum chainKdf_byte_lens
  encode_bool_len encode_bytes_len encode_msgKeys_len_le encode_prod_len primImpl_shortAnsAt
  shortAnsAt_sigmaCodec_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff
  sigAndDdh_stateless_shortAnsAt sigSign_byte_len)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_authQuery lawful_bytes
  lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  CkInHonest GdhInHonest IntAnsHonest KeyIndAdvOK MkAnsHonest PrimAnsHonest
  RAMHandleLoopHaltsByKind RAMHandleLoopHonestResp RAMRedForAbstract SigDdhAnsHonest SigInHonest
  UnitInHonest authBoundedAdv_advGameBounded authNIO gdhChalPreds intChalPreds isGameKind
  isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded keyIndNIO liftChalPred mkChalPreds
  pqChalAnsBudget pqPrimAnsBudget primChalPreds sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (AuthTransducerLinks ExtGameAdvRAM
  KeyIndTransducerLinks)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec ShortAnsNonemptyAt
  clsPredOne clsPredThreeRightSum clsPredTwoSum linkRegs modeCapTotal modeNumClasses modeSpec_one
  modeSpec_threeRightSum modeSpec_twoSum)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (FallbackSpec Link1Params
  constWordFallbackCode constWordFallback_spec restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (Link2ExecSound
  auth_cpa_link_of_exec auth_shcr_link_of_exec keyInd_shcr_link_of_exec
  p_length_lt_pow_of_bits pqPrimAnsBudget_eq_primAnsBudget
  simulateQ_capQ_eq_of_restrictAnsAt)

/-! ## §1. `ShortAnsNonemptyAt`, Budget Equalities, and Honest-Answer / Length Witnesses -/

theorem pqChalAnsBudget_eq_sigAndDdh :
    pqChalAnsBudget (X := sigAndDdhSpec) = ansBudgetSum primAnsBudget sigAndDdhAnsBudget := by
  funext q; rcases q with q | q <;> simp [pqChalAnsBudget, ansBudgetSum, pqPrimAnsBudget_eq_primAnsBudget]; rfl

theorem pqChalAnsBudget_eq_prfMsgKeys :
    pqChalAnsBudget (X := prfMsgKeysSpec) = ansBudgetSum primAnsBudget prfMsgKeysAnsBudget := by
  funext q; rcases q with q | q <;> simp [pqChalAnsBudget, ansBudgetSum, pqPrimAnsBudget_eq_primAnsBudget]; rfl

theorem pqChalAnsBudget_eq_prfHmac :
    pqChalAnsBudget (X := prfHmacSpec) = ansBudgetSum primAnsBudget prfHmacAnsBudget := by
  funext q; rcases q with q | q <;> simp [pqChalAnsBudget, ansBudgetSum, pqPrimAnsBudget_eq_primAnsBudget]; rfl

theorem shortAnsNonemptyAt_sum {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    {b₁ : W₁.Domain → ℕ} {b₂ : W₂.Domain → ℕ}
    (h₁ : ShortAnsNonemptyAt W₁ b₁) (h₂ : ShortAnsNonemptyAt W₂ b₂) :
    ShortAnsNonemptyAt (W₁ + W₂) (ansBudgetSum b₁ b₂) := by
  rintro (q₁ | q₂)
  · obtain ⟨a₁, ha₁⟩ := h₁ q₁; exact ⟨a₁, (shortAnsAt_sum_inl_iff W₁ W₂ b₁ b₂ q₁ a₁).2 ha₁⟩
  · obtain ⟨a₂, ha₂⟩ := h₂ q₂; exact ⟨a₂, (shortAnsAt_sum_inr_iff W₁ W₂ b₁ b₂ q₂ a₂).2 ha₂⟩

theorem shortAnsNonemptyAt_primSpec : ShortAnsNonemptyAt primSpec primAnsBudget := fun q => by
  cases q <;> refine ⟨default, (shortAnsAt_sigmaCodec_iff primSpec primAnsBudget _ _).2 ?_⟩ <;>
    (dsimp only [primAnsBudget, default, SignalPqxdh.Security.RAM.instInhabitedPrimSpecRange, BitCodec.encode, SignalPqxdh.NativeCodecs.enc]
     first | decide | (simp only [MainSecurity.instBitCodecList.encodeList, List.length_cons, List.length_nil]; omega))

private theorem shortAnsAt_of_encode_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [∀ q : W.Domain, BitCodec (W.Range q)]
    [BitCodec (Σ q : W.Domain, W.Range q)] {B : W.Domain → ℕ} {q : W.Domain} {a : W.Range q}
    (hSig : BitCodec.encode (⟨q, a⟩ : Σ q', W.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hLe : (BitCodec.encode a).length ≤ B q) :
    ShortAnsAt W B q a := by
  unfold ShortAnsAt; rw [hSig, List.length_append]; exact Nat.add_le_add_left hLe _

theorem shortAnsNonemptyAt_sigAndDdh : ShortAnsNonemptyAt sigAndDdhSpec sigAndDdhAnsBudget := by
  have hEq : sigAndDdhAnsBudget = ansBudgetSum (W₁ := sigOracleSpec) (W₂ := gapDhOracleSpec)
      (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) := by funext q; rcases q with _ | _ <;> rfl
  rw [hEq]
  refine shortAnsNonemptyAt_sum (fun q => ⟨([] : Bytes), ?_⟩) (fun q => ⟨false, ?_⟩)
  · exact shortAnsAt_of_encode_le (W := sigOracleSpec) (B := fun _ => 2 ^ 17) rfl (by rw [encode_bytes_len]; decide)
  · exact shortAnsAt_of_encode_le (W := gapDhOracleSpec) (B := fun _ => 2 ^ 17) rfl (by change (BitCodec.encode false).length ≤ 2 ^ 17; decide)

theorem shortAnsNonemptyAt_prfMsgKeys : ShortAnsNonemptyAt prfMsgKeysSpec prfMsgKeysAnsBudget :=
  fun (.derive _) => ⟨⟨[], [], []⟩, shortAnsAt_of_encode_le rfl
    ((encode_msgKeys_len_le ⟨by decide, by decide, by decide⟩).trans (by dsimp [prfMsgKeysAnsBudget]; decide))⟩

theorem shortAnsNonemptyAt_prfHmac : ShortAnsNonemptyAt prfHmacSpec prfHmacAnsBudget :=
  fun (.eval _) => ⟨([] : Bytes), shortAnsAt_of_encode_le rfl (by rw [encode_bytes_len]; dsimp [prfHmacAnsBudget]; decide)⟩

theorem sampleBytes32_len {x : Bytes} (hx : x ∈ support sampleBytes32) : x.length = 32 := by
  simp only [sampleBytes32, support_map, Set.mem_image] at hx
  obtain ⟨v, -, rfl⟩ := hx; simp [word256ToBytes]

theorem sigPkGen_honest_and_fit {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (sk : Bytes) :
    SigInHonest (P.sigPkGen sk) ∧ (BitCodec.encode (P.sigPkGen sk)).length ≤ ramWireMin := by
  have hLen : (P.sigPkGen sk).length = 32 := by rw [hP.sigPkGen_eq_x25519Base, hP.x25519Base_len]
  exact ⟨by unfold SigInHonest; omega, by rw [encode_bytes_len, hLen]; unfold ramWireMin; decide⟩

theorem x25519Base_pair_honest_and_fit {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (u v : Bytes) :
    GdhInHonest (P.x25519Base u, P.x25519Base v) ∧
      (BitCodec.encode (P.x25519Base u, P.x25519Base v)).length ≤ ramWireMin := by
  have hU := hP.x25519Base_len u; have hV := hP.x25519Base_len v
  exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, by
    rw [encode_prod_len]; dsimp; rw [encode_bytes_len, encode_bytes_len, hU, hV]; unfold ramWireMin; decide⟩

theorem ckPair_honest_and_fit {a b : Bytes} (ha : a.length = 32) (hb : b.length = 32) :
    CkInHonest (a, b) ∧ (BitCodec.encode (a, b)).length ≤ ramWireMin :=
  ⟨⟨by dsimp; omega, by dsimp; omega⟩, by
    rw [encode_prod_len]; dsimp; rw [encode_bytes_len, encode_bytes_len, ha, hb]; unfold ramWireMin; decide⟩

theorem deriveMsgKeys_exact_lens {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (mkSeed : Bytes) (salt? : Option Bytes) :
    (P.deriveMsgKeys mkSeed salt?).cipherKey.length = 32 ∧
      (P.deriveMsgKeys mkSeed salt?).macKey.length = 32 ∧
      (P.deriveMsgKeys mkSeed salt?).iv.length = 16 := by
  rw [hP.deriveMsgKeys_eq_ref]; simp [deriveMsgKeysRef, hmacSha256Ref, sha256Ref, fitBytesRef_length]

private theorem cachedPrf_step_core {K V : Type}
    (b : Bool) (realV : V) (sampleV : ProbComp V) (InvV : V → Prop)
    (hReal : InvV realV) (hSamp : ∀ v ∈ support sampleV, InvV v)
    (key : K) (pred : K × V → Bool) (s : List (K × V)) (hs : ∀ e ∈ s, InvV e.2)
    (out : V × List (K × V))
    (hout : out ∈ support ((do
      if b then return realV
      else
        let cache ← get
        match cache.find? pred with
        | some (_, v) => return v
        | none => let v ← liftM sampleV; set ((key, v) :: cache); return v
      : StateT (List (K × V)) ProbComp V).run s)) :
    InvV out.1 ∧ ∀ e ∈ out.2, InvV e.2 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
    rcases hfind : s.find? pred with _ | ⟨k₀, v⟩ <;> rw [hfind] at hout
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
        support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨⟨v, s'⟩, hv, -, rfl, rfl⟩ := hout
      change (v, s') ∈ support (sampleV >>= fun a => pure (a, s)) at hv
      simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hv
      obtain ⟨v, hv, rfl, -⟩ := hv
      exact ⟨hSamp _ hv, fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hSamp _ hv) (hs e)⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout; exact ⟨hs (k₀, v) (List.mem_of_find?_eq_some hfind), hs⟩
  · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    subst hout; exact ⟨hReal, hs⟩

/-- Exact `(32, 32, 16)`-byte cache invariant for `prfMsgKeysExp`. -/
def MkCacheExact (cache : List (List.Vector UInt8 32 × MessageKeys)) : Prop :=
  ∀ e ∈ cache, e.2.cipherKey.length = 32 ∧ e.2.macKey.length = 32 ∧ e.2.iv.length = 16

theorem prfMsgKeys_honest_and_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (b : Bool) (mkSeed : Bytes) :
    let impl : QueryImpl prfMsgKeysSpec
        (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
      QueryImpl.mk fun (.derive saltVec) => do
        if b then return P.deriveMsgKeys mkSeed (some saltVec.toList)
        else
          let cache ← get
          match cache.find? (fun (s, _) => s == saltVec) with
          | some (_, mks) => return mks
          | none =>
            let mks ← liftM sampleMessageKeys80
            set ((saltVec, mks) :: cache)
            return mks
    ∀ s, MkCacheExact s → ∀ q out, out ∈ support ((impl q).run s) →
      (out.1.cipherKey.length = 32 ∧ out.1.macKey.length = 32 ∧ out.1.iv.length = 16) ∧
      ShortAnsAt prfMsgKeysSpec prfMsgKeysAnsBudget q out.1 ∧
      MkCacheExact out.2 := by
  intro impl s hs ⟨saltVec⟩ out hout
  dsimp only [impl] at hout
  have h12 := cachedPrf_step_core b (P.deriveMsgKeys mkSeed (some saltVec.toList)) sampleMessageKeys80
    (fun m => m.cipherKey.length = 32 ∧ m.macKey.length = 32 ∧ m.iv.length = 16)
    (deriveMsgKeys_exact_lens hP mkSeed (some saltVec.toList))
    (fun m hm => by
      simp only [sampleMessageKeys80, sampleBytes32, support_bind, Set.mem_iUnion, support_map,
        Set.mem_image, support_pure, Set.mem_singleton_iff] at hm
      obtain ⟨_, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, rfl⟩ := hm
      simp [word256ToBytes, word128ToBytes]) saltVec (fun x => x.1 == saltVec) s hs out (by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout ⊢
        rcases h : s.find? (fun x => x.1 == saltVec) with _ | ⟨_, _⟩ <;> rw [h] at hout ⊢ <;> exact hout
      · exact hout)
  exact ⟨h12.1, shortAnsAt_of_encode_le rfl
    ((encode_msgKeys_len_le ⟨h12.1.1.le, h12.1.2.1.le, h12.1.2.2.le⟩).trans
      (by dsimp [prfMsgKeysAnsBudget]; decide)), h12.2⟩

/-- Exact `32`-byte tag cache invariant for `prfHmacExp`. -/
def HmacCacheExact (cache : List (Bytes × Bytes)) : Prop :=
  ∀ e ∈ cache, e.2.length = 32

theorem prfHmac_honest_and_shortAnsAt (P : Primitives) (b : Bool) (k : Bytes) :
    let impl : QueryImpl prfHmacSpec (StateT (List (Bytes × Bytes)) ProbComp) :=
      QueryImpl.mk fun (.eval msg) => do
        if b then return hmacSha256Ref P k msg
        else
          let cache ← get
          match cache.find? (fun (m, _) => m == msg) with
          | some (_, t) => return t
          | none =>
            let t ← liftM sampleBytes32
            set ((msg, t) :: cache)
            return t
    ∀ s, HmacCacheExact s → ∀ q out, out ∈ support ((impl q).run s) →
      out.1.length = 32 ∧
      ShortAnsAt prfHmacSpec prfHmacAnsBudget q out.1 ∧
      HmacCacheExact out.2 := by
  intro impl s hs ⟨msg⟩ out hout
  dsimp only [impl] at hout
  have h12 := cachedPrf_step_core b (hmacSha256Ref P k msg) sampleBytes32 (fun t => t.length = 32)
    (by simp [hmacSha256Ref, sha256Ref, fitBytesRef_length]) (fun _ => sampleBytes32_len)
    msg (fun x => x.1 == msg) s hs out (by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout ⊢
        rcases h : s.find? (fun x => x.1 == msg) with _ | ⟨_, _⟩ <;> rw [h] at hout ⊢ <;> exact hout
      · exact hout)
  exact ⟨h12.1, shortAnsAt_of_encode_le rfl
    (by rw [encode_bytes_len, h12.1]; dsimp [prfHmacAnsBudget]; decide), h12.2⟩

/-! ## §2. Oracle Routing, Stateful `capQ` Stripping, and Stateful Honest Simulation -/

@[expose] def assocDom {ι₁ ι₂ : Type} : ℕ ⊕ (ι₁ ⊕ ι₂) → (ℕ ⊕ ι₁) ⊕ ι₂
  | .inl u => .inl (.inl u)
  | .inr (.inl q₁) => .inl (.inr q₁)
  | .inr (.inr q₂) => .inr q₂

theorem unifAssocBridge_toQueryImpl {ι₁ ι₂ : Type} (W₁ : OracleSpec ι₁) (W₂ : OracleSpec ι₂) :
    (unifAssocBridge W₁ W₂).toQueryImpl = routeUnifAssoc W₁ W₂ := by
  apply QueryImpl.ext; intro t; rcases t with _ | (_ | _) <;> rfl

theorem simulateQ_unifBridge_toQueryImpl {ι : Type} (W : OracleSpec ι) {α : Type}
    (Z : OracleComp (unifSpec + W) α) :
    simulateQ (unifBridge W).toQueryImpl Z = Z := by
  induction Z using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
      rcases t with u | q <;> (rw [simulateQ_bind, simulateQ_spec_query]; exact bind_congr fun v => ih v)

theorem isQueryBoundP_routeUnifAssoc {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {α : Type} (Y : OracleComp (unifSpec + (W₁ + W₂)) α)
    (p : ((ℕ ⊕ ι₁) ⊕ ι₂) → Bool) (m : ℕ) :
    IsQueryBoundP (simulateQ (routeUnifAssoc W₁ W₂) Y) (fun q => p q = true) m ↔
      IsQueryBoundP Y (fun t => p (assocDom t) = true) m := by
  induction Y using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      rcases t with u | (q₁ | q₂) <;>
        (change IsQueryBoundP (liftM (((unifSpec + W₁) + W₂).query _) >>= _) _ m ↔ _
         rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
         exact and_congr_right fun _ => forall_congr' fun v => ih v _)

private theorem capImpl_run_of_ex {ι : Type} {T : OracleSpec ι} {k : ℕ}
    (ps : Fin k → ι → Bool) (d : (i : ι) → T i) (i : ι) (b : Fin k → ℕ)
    (hEx : ∃ j, ps j i = true ∧ b j = 0) :
    (capImpl ps d i).run b = pure (d i, b) := by unfold capImpl StateT.run; simp [hEx]

private theorem capImpl_run_of_not_ex {ι : Type} {T : OracleSpec ι} {k : ℕ}
    (ps : Fin k → ι → Bool) (d : (i : ι) → T i) (i : ι) (b : Fin k → ℕ)
    (hEx : ¬ ∃ j, ps j i = true ∧ b j = 0) :
    (capImpl ps d i).run b = (fun u => (u, capDec ps i b)) <$> liftM (T.query i) := by
  unfold capImpl StateT.run; simp [hEx]

private theorem run_capImpl_routeUnifAssoc {ι₁ ι₂ : Type}
    {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂} {k : ℕ}
    (ps : Fin k → ((ℕ ⊕ ι₁) ⊕ ι₂) → Bool)
    (d : (i : (ℕ ⊕ ι₁) ⊕ ι₂) → ((unifSpec + W₁) + W₂).Range i) {α : Type} :
    ∀ (Z : OracleComp (unifSpec + (W₁ + W₂)) α) (b : Fin k → ℕ),
      (simulateQ (capImpl ps d) (simulateQ (routeUnifAssoc W₁ W₂) Z)).run b =
        simulateQ (routeUnifAssoc W₁ W₂)
          ((simulateQ (capImpl (fun j t => ps j (assocDom t))
              (fun t => by rcases t with u | (q₁ | q₂); exact d (.inl (.inl u)); exact d (.inl (.inr q₁)); exact d (.inr q₂))) Z).run b) := by
  intro Z
  induction Z using OracleComp.inductionOn with
  | pure a => intro b; simp
  | query_bind t mx ih =>
      intro b
      by_cases hEx : ∃ j, ps j (assocDom t) = true ∧ b j = 0
      · rcases t with u | (q₁ | q₂) <;>
          (dsimp only [assocDom] at hEx
           conv_lhs => rw [simulateQ_bind, simulateQ_spec_query]
           change (simulateQ (capImpl ps d) (liftM (((unifSpec + W₁) + W₂).query _) >>= _)).run b = _
           rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, capImpl_run_of_ex ps d _ b hEx]
           conv_rhs => rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
             capImpl_run_of_ex (T := unifSpec + (W₁ + W₂)) _ _ _ b hEx]
           rw [pure_bind, pure_bind]; exact ih _ b)
      · rcases t with u | (q₁ | q₂) <;>
          (dsimp only [assocDom] at hEx
           conv_lhs => rw [simulateQ_bind, simulateQ_spec_query]
           change (simulateQ (capImpl ps d) (liftM (((unifSpec + W₁) + W₂).query _) >>= _)).run b = _
           rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, capImpl_run_of_not_ex ps d _ b hEx]
           conv_rhs => rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
             capImpl_run_of_not_ex (T := unifSpec + (W₁ + W₂)) _ _ _ b hEx]
           rw [bind_map_left, simulateQ_bind, simulateQ_map, simulateQ_spec_query, bind_map_left]
           change (liftM (((unifSpec + W₁) + W₂).query _) >>= _) = (liftM (((unifSpec + W₁) + W₂).query _) >>= _)
           exact bind_congr fun v => ih v _)

theorem capQ_simulateQ_routeUnifAssoc {ι₁ ι₂ : Type}
    {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂} {k : ℕ}
    (ps : Fin k → ((ℕ ⊕ ι₁) ⊕ ι₂) → Bool) (b : Fin k → ℕ)
    (d : (i : (ℕ ⊕ ι₁) ⊕ ι₂) → ((unifSpec + W₁) + W₂).Range i)
    {α : Type} (Z : OracleComp (unifSpec + (W₁ + W₂)) α) :
    capQ ps b d (simulateQ (routeUnifAssoc W₁ W₂) Z) =
      simulateQ (routeUnifAssoc W₁ W₂)
        (capQ (fun j t => ps j (assocDom t)) b
          (fun t => by rcases t with u | (q₁ | q₂); exact d (.inl (.inl u)); exact d (.inl (.inr q₁)); exact d (.inr q₂)) Z) := by
  unfold capQ; rw [StateT.run'_eq, StateT.run'_eq, simulateQ_map, run_capImpl_routeUnifAssoc]

theorem simulateQ_routeUnifAssoc_split {ι₁ ι₂ : Type}
    {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {M : Type → Type} [Monad M] [LawfulMonad M]
    (impl_up : QueryImpl (unifSpec + W₁) M) (impl_c : QueryImpl W₂ M)
    {α : Type} (Z : OracleComp (unifSpec + (W₁ + W₂)) α) :
    simulateQ (impl_up + impl_c) (simulateQ (routeUnifAssoc W₁ W₂) Z) =
      simulateQ ((QueryImpl.mk (spec := unifSpec) fun u => impl_up (.inl u)) +
        ((QueryImpl.mk (spec := W₁) fun q₁ => impl_up (.inr q₁)) + impl_c)) Z := by
  induction Z using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
      rcases t with u | (q₁ | q₂) <;>
        (conv_lhs => rw [simulateQ_bind, simulateQ_spec_query]
         change simulateQ (impl_up + impl_c) (liftM (((unifSpec + W₁) + W₂).query _) >>= _) = _
         rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
         simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]; exact bind_congr fun v => ih v)

private theorem simulateQ_stateful_run_capImpl_eq_of_restrictAnsAt {ι σ : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {k : ℕ} (ps : Fin k → ℕ ⊕ ι → Bool) (d : (i : ℕ ⊕ ι) → (unifSpec + W).Range i)
    {ansW : W.Domain → ℕ} {uImpl : QueryImpl unifSpec (StateT σ ProbComp)}
    {chalImplS : QueryImpl W (StateT σ ProbComp)} {InvS : σ → Prop}
    (hu : ∀ u s, (uImpl u).run s = (fun v => (v, s)) <$> liftM (unifSpec.query u))
    (hFitS : ∀ s, InvS s → ∀ (q : W.Domain) out, out ∈ support ((chalImplS q).run s) →
      ShortAnsAt W ansW q out.1 ∧ InvS out.2) {α : Type} :
    ∀ (X : OracleComp (unifSpec + W) α) (b : Fin k → ℕ) (s : σ), InvS s →
      (∀ j, IsQueryBoundP (simulateQ (restrictAnsAt ansW) X) (fun i => ps j i = true) (b j)) →
      (simulateQ (uImpl + chalImplS) (Prod.fst <$> (simulateQ (capImpl ps d) X).run b)).run s =
        (simulateQ (uImpl + chalImplS) X).run s := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro b s _ _; simp
  | query_bind i mx ih =>
      intro b s hs hb
      have hStep : (simulateQ (capImpl ps d) (liftM ((unifSpec + W).query i) >>= mx)).run b =
          capImpl ps d i b >>= fun p => (simulateQ (capImpl ps d) (mx p.1)).run p.2 := by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]; rfl
      have mkCap : (∀ j, ¬ ps j i = true ∨ 0 < b j) →
          capImpl ps d i b = (fun r => (r, capDec ps i b)) <$>
            (liftM ((unifSpec + W).query i) : OracleComp (unifSpec + W) ((unifSpec + W).Range i)) := fun h => by
        have hNo : ¬ ∃ j, ps j i = true ∧ b j = 0 := by rintro ⟨j, hj, h0⟩; rcases h j with hnp | hpos; exact hnp hj; omega
        unfold capImpl; simp [hNo]
      rcases i with u | wq
      · have hb' : ∀ j, (¬ ps j (.inl u) = true ∨ 0 < b j) ∧
            ∀ r, IsQueryBoundP (simulateQ (restrictAnsAt ansW) (mx r))
              (fun i' => ps j i' = true) (capDec ps (.inl u) b j) := fun j => by
          have hj := hb j; rw [simulateQ_bind, simulateQ_spec_query] at hj
          change IsQueryBoundP (liftM ((unifSpec + specAnsAt W ansW).query (.inl u)) >>= _) _ _ at hj
          rw [isQueryBoundP_query_bind_iff] at hj; exact ⟨hj.1, fun r => by simpa [capDec] using hj.2 r⟩
        rw [hStep, mkCap (fun j => (hb' j).1), bind_map_left, map_bind, simulateQ_bind, simulateQ_bind,
            StateT.run_bind, StateT.run_bind, simulateQ_spec_query]
        simp only [QueryImpl.add_apply_inl, hu u s, bind_map_left]
        exact bind_congr fun r => ih r (capDec ps (.inl u) b) s hs fun j => (hb' j).2 r
      · have hb' : ∀ j, (¬ ps j (.inr wq) = true ∨ 0 < b j) ∧
            ∀ u : (specAnsAt W ansW).Range wq, IsQueryBoundP (simulateQ (restrictAnsAt ansW) (mx u.1))
              (fun i' => ps j i' = true) (capDec ps (.inr wq) b j) := fun j => by
          have hj := hb j; rw [simulateQ_bind, simulateQ_spec_query] at hj
          change IsQueryBoundP ((Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt W ansW) (.inr wq) :
            OracleComp (unifSpec + specAnsAt W ansW) ((specAnsAt W ansW).Range wq))) >>= _) _ _ at hj
          rw [map_eq_bind_pure_comp, bind_assoc] at hj; simp only [Function.comp, pure_bind] at hj
          rw [isQueryBoundP_query_bind_iff] at hj; exact ⟨hj.1, fun u => by simpa [capDec] using hj.2 u⟩
        rw [hStep, mkCap (fun j => (hb' j).1), bind_map_left, map_bind, simulateQ_bind, simulateQ_bind,
            StateT.run_bind, StateT.run_bind, simulateQ_spec_query]
        simp only [QueryImpl.add_apply_inr]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun p hp =>
          let ⟨hShort, hs'⟩ := hFitS s hs wq p hp
          ih p.1 (capDec ps (.inr wq) b) p.2 hs' fun j => (hb' j).2 ⟨p.1, hShort⟩

/-- **Stateful answer-restricted `capQ` stripping (`StateT σ ProbComp`):** strips `capQ ps b d`
from `X` against `uImpl + chalImplS` without ever evaluating `d`, provided reachable answers of
`chalImplS` satisfy `ShortAnsAt W ansW` (preserving `InvS`). -/
theorem simulateQ_stateful_capQ_eq_of_restrictAnsAt {ι σ : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {k : ℕ} (ps : Fin k → ℕ ⊕ ι → Bool) (b : Fin k → ℕ)
    (d : (i : ℕ ⊕ ι) → (unifSpec + W).Range i)
    {ansW : W.Domain → ℕ}
    {uImpl : QueryImpl unifSpec (StateT σ ProbComp)}
    {chalImplS : QueryImpl W (StateT σ ProbComp)}
    {InvS : σ → Prop}
    (hu : ∀ u s, (uImpl u).run s = (fun v => (v, s)) <$> liftM (unifSpec.query u))
    (hFitS : ∀ s, InvS s → ∀ (q : W.Domain) out, out ∈ support ((chalImplS q).run s) →
      ShortAnsAt W ansW q out.1 ∧ InvS out.2)
    {α : Type} (X : OracleComp (unifSpec + W) α)
    (hB : ∀ j, IsQueryBoundP (simulateQ (restrictAnsAt ansW) X) (fun i => ps j i = true) (b j))
    (s : σ) (hs : InvS s) :
    (simulateQ (uImpl + chalImplS) (capQ ps b d X)).run s =
      (simulateQ (uImpl + chalImplS) X).run s := by
  unfold capQ; rw [StateT.run'_eq]; exact simulateQ_stateful_run_capImpl_eq_of_restrictAnsAt ps d hu hFitS X b s hs hB

private theorem attachOnSupport_eq {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β γ : Type}
    (m : OracleComp spec α) (P : α → Prop) (f : (a : α) → P a → β) (hP : ∀ a ∈ support m, P a) :
    ∃ m' : OracleComp spec β, ∀ (g : β → γ) (g' : α → γ),
      (∀ a (ha : P a), g (f a ha) = g' a) → g <$> m' = g' <$> m := by
  let core : (y : OracleComp spec α) → (∀ a ∈ support y, a ∈ support m) →
      OracleComp spec { x : α // x ∈ support m } :=
    OracleComp.construct
      (C := fun y => (∀ a ∈ support y, a ∈ support m) → OracleComp spec { x : α // x ∈ support m })
      (fun a ha => pure ⟨a, ha a (by simp)⟩)
      (fun t _ rec hs => liftM (spec.query t) >>= fun u =>
        rec u fun a ha => hs a ((mem_support_bind_iff _ _ _).2 ⟨u, by simp, ha⟩))
  refine ⟨(fun s : { x : α // x ∈ support m } => f s.1 (hP s.1 s.2)) <$> core m fun _ h => h,
    fun g g' hfg => ?_⟩
  rw [Functor.map_map]
  suffices ∀ y (hs : ∀ a ∈ support y, a ∈ support m),
      (fun s : { x : α // x ∈ support m } => g (f s.1 (hP s.1 s.2))) <$> core y hs = g' <$> y from
    this m fun _ h => h
  intro y; induction y using OracleComp.inductionOn with
  | pure a => intro hs; change _ <$> pure (⟨a, hs a (by simp)⟩ : { x : α // x ∈ support m }) = g' <$> pure a; simp [hfg a _]
  | query_bind t mx ih =>
      intro hs
      change _ <$> (liftM (spec.query t) >>= fun u => core (mx u) _) = g' <$> (liftM (spec.query t) >>= mx)
      rw [map_bind, map_bind]; exact bind_congr fun u => ih u _

/-- **Stateful honest simulation transfer (`StateT σ ProbComp`).** -/
theorem simulateQ_stateful_eq_of_honest {ι σ : Type} {W : OracleSpec ι}
    {honestW' : (q : W.Domain) → W.Range q → Prop}
    {uImpl : QueryImpl unifSpec (StateT σ ProbComp)}
    {chalImplS : QueryImpl W (StateT σ ProbComp)} {InvS : σ → Prop}
    (hu : ∀ u s, (uImpl u).run s = (fun v => (v, s)) <$> liftM (unifSpec.query u))
    (hHonS : ∀ s, InvS s → ∀ (q : W.Domain) out, out ∈ support ((chalImplS q).run s) →
      honestW' q out.1 ∧ InvS out.2)
    {α : Type} {X Y : OracleComp (unifSpec + W) α}
    (hEq : simulateQ (restrictHonest honestW') X = simulateQ (restrictHonest honestW') Y)
    (s₀ : σ) (hs₀ : InvS s₀) :
    (simulateQ (uImpl + chalImplS) X).run s₀ = (simulateQ (uImpl + chalImplS) Y).run s₀ := by
  let SubS := { s : σ // InvS s }
  let step : (q : W.Domain) → (st : SubS) →
      OracleComp unifSpec ({ a : W.Range q // honestW' q a } × SubS) := fun q st =>
    (attachOnSupport_eq (β := { a : W.Range q // honestW' q a } × SubS) (γ := W.Range q × σ)
      ((chalImplS q).run st.1) (fun out => honestW' q out.1 ∧ InvS out.2)
      (fun out h => (⟨out.1, h.1⟩, ⟨out.2, h.2⟩)) (hHonS st.1 st.2 q)).choose
  have hStep : ∀ q st, (fun p => (p.1.1, p.2.1)) <$> step q st = (chalImplS q).run st.1 := fun q st =>
    ((attachOnSupport_eq (β := { a : W.Range q // honestW' q a } × SubS) (γ := W.Range q × σ)
      ((chalImplS q).run st.1) (fun out => honestW' q out.1 ∧ InvS out.2)
      (fun out h => (⟨out.1, h.1⟩, ⟨out.2, h.2⟩)) (hHonS st.1 st.2 q)).choose_spec
      (fun p => (p.1.1, p.2.1)) id (fun out _ => by cases out; rfl)).trans (id_map _)
  let evalHS : QueryImpl (unifSpec + specHonest W honestW') (StateT SubS ProbComp) := QueryImpl.mk fun t =>
    match t with
    | .inl u => fun st => (fun v => (v, st)) <$> liftM (unifSpec.query u)
    | .inr q => step q
  have hFactor : ∀ (Z : OracleComp (unifSpec + W) α) (st : SubS),
      (fun p : α × SubS => (p.1, p.2.1)) <$>
          (simulateQ evalHS (simulateQ (restrictHonest honestW') Z)).run st =
        (simulateQ (uImpl + chalImplS) Z).run st.1 := fun Z => by
    induction Z using OracleComp.inductionOn with
    | pure a => intro st; simp
    | query_bind t _ ih =>
        intro st; rcases t with u | q
        · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
              simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
          simp only [QueryImpl.add_apply_inl, hu u st.1, evalHS]; dsimp only [StateT.run]
          rw [bind_map_left, bind_map_left, map_bind]
          exact bind_congr fun v => ih v st
        · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]
          rw [bind_map_left, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind,
              simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
          simp only [QueryImpl.add_apply_inr, evalHS]
          rw [← hStep q st, bind_map_left]; exact bind_congr fun p => ih p.1.1 p.2
  rw [← hFactor X ⟨s₀, hs₀⟩, ← hFactor Y ⟨s₀, hs₀⟩, hEq]

theorem primBaseImpl_liftTarget_inl_run {σ : Type} (P : Primitives) (u : ℕ) (s : σ) :
    (((primBaseImpl P).liftTarget (StateT σ ProbComp)) (.inl u)).run s =
      (fun v => (v, s)) <$> liftM (unifSpec.query u) := by
  change (StateT.lift (primBaseImpl P (.inl u))).run s = _
  simp [primBaseImpl, StateT.run_lift, map_eq_bind_pure_comp]

theorem primBaseImpl_liftTarget_inr_mem {σ : Type} {P : Primitives}
    {q : PrimQuery} {s : σ} {out : primSpec.Range q × σ}
    (h : out ∈ support ((((primBaseImpl P).liftTarget (StateT σ ProbComp)) (.inr q)).run s)) :
    out.1 ∈ support (primImpl P q) ∧ out.2 = s := by
  change out ∈ support ((StateT.lift (primBaseImpl P (.inr q))).run s) at h
  simp only [primBaseImpl, QueryImpl.add_apply_inr, StateT.run_lift, support_bind, Set.mem_iUnion,
    support_pure, Set.mem_singleton_iff] at h
  obtain ⟨a, ha, rfl⟩ := h; exact ⟨ha, rfl⟩

/-! ## §3. Unified 1-Stage PQXDH Linker (`pqxdhLink1_core`) -/

private theorem unbounded_supportHonest_eq {ι : Type} {W : OracleSpec ι}
    (honestW : (q : W.Domain) → W.Range q → Prop) {α : Type} (oa : OracleComp (unifSpec + W) α) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest honestW oa =
      supportHonest honestW oa := by
  unfold Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest supportHonest; congr 2

private theorem wordsFor_le_self_local (w k : ℕ) (hw : 0 < w) : wordsFor w k ≤ k := by
  have hw0 : w ≠ 0 := by omega
  unfold wordsFor; simp only [hw0, ↓reduceIte]
  cases k with
  | zero => rw [show 0 + w - 1 = w - 1 by omega, Nat.div_eq_of_lt (by omega)]
  | succ k' => rw [show k' + 1 + w - 1 = k' + w by omega, Nat.add_div_right k' hw]; exact Nat.succ_le_succ (Nat.div_le_self k' w)

private theorem pqxdhLink1_time_le
    {qTot n nIO w wordsIn T_A T_unif T_split qInit qFin qk0 qk1 c0 c1 tInit tStep tFin sk0 sk1 rtU rtS : ℕ}
    (hw192 : w ≤ 192) (hWordsIn : wordsIn ≤ n) (hnIO_lo : n + 2 ^ 18 ≤ nIO)
    (hc0 : c0 ≤ qTot) (hc1 : c1 ≤ qTot) (hrtU_ge : 1024 ≤ rtU) (hrtS_ge : 1024 ≤ rtS)
    (hTu : 2 * T_unif + 16 * (qInit + qTot * max qk0 qk1 + qFin) + 64 ≤ rtU)
    (hTs : 2 * T_split + 16 * (qInit + c0 * qk0 + c1 * qk1 + qFin) + 64 ≤ rtS)
    (hTimeUnif : tInit + qTot * tStep + tFin ≤ T_unif)
    (hKindSum : tInit + (c0 * sk0 + c1 * sk1) + tFin ≤ T_split)
    (P_cmp : Prop) [Decidable P_cmp] :
    (10 * (1 + wordsIn) + 22) + (2 * tInit + 16 * qInit + 3) + 1 + T_A +
      qTot * (63 * n + 21 * n + 2 * w + 91) +
      2 * (if P_cmp then c0 * tStep + c1 * tStep else c0 * sk0 + c1 * sk1) +
      16 * (c0 * qk0 + c1 * qk1) +
      9 + (2 * tFin + 16 * qFin + 3) + (18 + (min T_unif T_split + nIO + 2)) ≤
      T_A + 4 * (if P_cmp then rtU else rtS) + 1024 * ((qTot + 1) * (nIO + 1)) := by
  have hPerQ : qTot * (63 * n + 21 * n + 2 * w + 91) ≤ 85 * ((qTot + 1) * (nIO + 1)) :=
    (Nat.mul_le_mul_left qTot (show 63 * n + 21 * n + 2 * w + 91 ≤ 85 * (nIO + 1) by omega)).trans <| by
      rw [show qTot * (85 * (nIO + 1)) = 85 * (qTot * (nIO + 1)) by ring]
      exact Nat.mul_le_mul_left 85 (Nat.mul_le_mul_right (nIO + 1) (Nat.le_succ qTot))
  have h1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hIOGe : 2 ^ 18 + 1 ≤ (qTot + 1) * (nIO + 1) := by omega
  split_ifs with hCmp
  · have := Nat.min_le_left T_unif T_split
    have := Nat.mul_le_mul_right tStep hc0; have := Nat.mul_le_mul_right tStep hc1
    have := Nat.mul_le_mul hc0 (Nat.le_max_left qk0 qk1)
    have := Nat.mul_le_mul hc1 (Nat.le_max_right qk0 qk1); omega
  · have := Nat.min_le_right T_unif T_split; omega

/-- **Unified 1-stage PQXDH native linker (`pqxdhLink1_core`):**
instantiates `Link1Params.transducerLink1_target` for any 1-stage `RAMRedForAbstract` transducer
`R` and external `ExtGameAdvRAM` adversary `oa` at `(S, b, w, n, nIO, q_off, T_A, D_A)`, producing
`g : In → OracleComp (unifSpec + W) Out` within `(pqxdhTimeH S b q_off T_A nIO, Q_L,
pqxdhDescH D_red D_A)`, unconditional per-class `IsQueryBoundP`, and exact `restrictHonest` +
stateless `ProbComp` game agreement against `R.evalKernel`. -/
theorem pqxdhLink1_core {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n n_in nIO q_off T_A D_A Q_L : ℕ}
    {counts : Fin 2 → ℕ}
    {ansW_raw ansW_halt : W.Domain → ℕ}
    {honestIn : In → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {chalPreds : Fin numClasses → W.Domain → Bool}
    {chalCaps : Fin numClasses → ℕ}
    {mode : CapMode} {clsPred : Fin 4 → W.Domain → Bool}
    {linkCaps : Fin 4 → ℕ}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    (dOut : Out) (dAnsBits : List Bool)
    (ws : TransducerWireSpec G W T In Unit Bool Out)
    (oa : OracleComp (unifSpec + G) Bool)
    (R : OracleRAMTransducer)
    (hD48 : D_red ≤ 2 ^ 48)
    (hw : RAMWordWindow w)
    (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hnIn : n_in ≤ ramWireMin)
    (hnIO_lo : n + 2 ^ 18 ≤ nIO)
    (hnIO_hi : nIO ≤ max (n + 2 ^ 18) (2 ^ 20))
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO)
    (hDA : Fits w D_A)
    (hCountsLe : counts 0 ≤ b.q_total ∧ counts 1 ≤ b.q_total)
    (hdOutLen : (BitCodec.encode dOut).length ≤ 8)
    (hdAnsLen : dAnsBits.length ≤ 8)
    (hLawOut : LawfulBitCodec Out)
    (hLawG : LawfulBitCodec G.Domain)
    (hSigG : ∀ (gq : G.Domain) (a : G.Range gq),
      BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ BitCodec.encode a)
    (hDefaultG : ∀ gq : G.Domain, ∃ dAns : G.Range gq,
      BitCodec.encode (⟨gq, dAns⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ dAnsBits)
    (hWireIn : ws.cIn.encode = BitCodec.encode)
    (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault dOut)
    (hWireOutDec : ws.cOut.decode = BitCodec.decode)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hGameKindLt : ∀ t : G.Domain, ws.game.kind t < 2)
    (hAnsEq : ansW_raw = ansW_halt)
    (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hNotU : mode ≠ .uncapped)
    (hMode : ModeSpec mode W w clsPred)
    (hCapMap : ∀ j : Fin 4, j.val < modeNumClasses mode →
      ∃ i : Fin numClasses, (∀ q, clsPred j q = chalPreds i q) ∧ linkCaps j = chalCaps i)
    (hQL : modeCapTotal mode linkCaps ≤ Q_L)
    (hAdv : ExtGameAdvRAM G w n T_A b.q_total D_A oa)
    (hAdvBnd : AdvGameBounded ws.game b.q_total counts n oa)
    (hAdvOK : advOK oa)
    (hRed : RAMRedForAbstract D_red S b w n nIO q_off counts ansW_raw honestIn honestW
      chalPreds chalCaps ws R advOK) :
    ∃ g : In → OracleComp (unifSpec + W) Out,
      TargetRAMWithin W w n_in ansW_halt (pqxdhTimeH S b q_off T_A nIO) Q_L
        (pqxdhDescH D_red D_A) g ∧
      (∀ (x : In) (j : Fin 4), j.val < modeNumClasses mode →
        IsQueryBoundP (g x) (fun t => liftPred (clsPred j) t = true) (linkCaps j)) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ n_in → honestIn x →
        simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW_halt q a)) (g x) =
          simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW_halt q a))
            (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total)) ∧
      (∀ (x : In) (impl : QueryImpl W ProbComp),
        (BitCodec.encode x).length ≤ n_in →
        honestIn x →
        (∀ q a, a ∈ support (impl q) → honestW q a ∧ ShortAnsAt W ansW_halt q a) →
        simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) (g x) =
          simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl)
            (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total)) := by
  subst hAnsEq
  obtain ⟨⟨Sp_A, r_A, p_A, dOut_A, hBitsA, hRunA0⟩, hFitA⟩ := hAdv
  obtain ⟨hRunA_H, hRunA_C, hRunA_Eq⟩ := hRunA0 () (by decide)
  obtain ⟨T_unif, T_split, qInit, qFin, qKind,
    hTu, hTs, hStepLeTu, hTimeUnif, ⟨htStepKLen, hKindSum⟩, hChainH⟩ := hRed.res.budgetAndChain
  obtain ⟨hw64, hw192⟩ := hw
  let bankSz := min T_unif T_split + nIO + 2
  let stageB := 2 ^ (w - 4) + bankSz
  let dfltB := stageB + max 1 (wordsFor w n)
  let abortB := dfltB + 1
  let P_lk : Link1Params R.r r_A :=
    ⟨w, n_in, n, n, 2 ^ w - 1, mode, linkCaps, 2 ^ (w - 4), 2 ^ (w - 4), bankSz, stageB, dfltB, 1,
     abortB, (BitCodec.encode dOut).length, (packBits w (BitCodec.encode dOut)).headD 0,
     R.initP, R.handleP, R.finishP, p_A, 4, 4, constWordFallbackCode w dfltB dAnsBits⟩
  let T_H := pqxdhTimeH S b q_off T_A nIO
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hPowSplit : 16 * 2 ^ (w - 4) = 2 ^ w := by
    conv_rhs => rw [show w = (w - 4) + 4 by omega, Nat.pow_add]
    ring
  have hPow60 : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW_lt : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hOK
    by_cases h0 : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) = 0
    · have := Nat.two_pow_pos w; omega
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by clear * - hOK; omega)
  have hAddr16Lt : 16 * pqxdhAddrBudget S b T_A nIO < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by clear * -; omega)) hW_lt)
  have hAddrLtBank : pqxdhAddrBudget S b T_A nIO < 2 ^ (w - 4) := by
    clear * - hAddr16Lt hPowSplit; omega
  have hnMinVal : ramWireMin = 2 ^ 16 := rfl
  have hnMaxVal : ramWireMax = 2 ^ 20 := rfl
  have hnIO_le_21 : nIO ≤ 2 ^ 21 := by
    clear * - hnMax hnMaxVal hnIO_hi; omega
  have hTuLeAddr : bankSz ≤ pqxdhAddrBudget S b T_A nIO := by
    have hRamMin : min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO) ≤
        pqxdhAddrBudget S b T_A nIO :=
      Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhRAMTimeMin_le_addrBudget
        S b hqOff T_A nIO
    have hMinT : 2 * min T_unif T_split + 64 ≤
        min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO) :=
      le_min
        ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)) 64).trans
          ((Nat.add_le_add_right (Nat.le_add_right _ _) 64).trans hTu))
        ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)) 64).trans
          ((Nat.add_le_add_right (Nat.le_add_right _ _) 64).trans hTs))
    have hIO_le_addr : 1024 * (nIO + 1) ≤ pqxdhAddrBudget S b T_A nIO := by
      unfold pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only
      have h1 : 1024 * (nIO + 1) ≤ 1024 * ((b.q_total + 1) * (nIO + 1)) :=
        Nat.mul_le_mul_left 1024 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      exact (h1.trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)
    dsimp only [bankSz]
    have h12 : 2 * min T_unif T_split + 64 ≤ pqxdhAddrBudget S b T_A nIO := hMinT.trans hRamMin
    generalize min T_unif T_split = mt at h12 ⊢
    generalize pqxdhAddrBudget S b T_A nIO = ab at h12 hIO_le_addr ⊢
    clear * - h12 hIO_le_addr; omega
  have hBankLt : bankSz < 2 ^ (w - 4) := lt_of_le_of_lt hTuLeAddr hAddrLtBank
  have hTH_le_Addr : T_H ≤ pqxdhAddrBudget S b T_A nIO :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhTimeH_le_addrBudget
      S b hqOff T_A nIO
  have hTH_fit : T_H ≤ 2 ^ w := by clear * - hTH_le_Addr hAddr16Lt; omega
  have hWF_nin : wordsFor w n_in ≤ n_in := wordsFor_le_self_local w n_in (by clear * - hw64; omega)
  have hWF_n : wordsFor w n ≤ n := wordsFor_le_self_local w n (by clear * - hw64; omega)
  have hPLen : p_A.length < 2 ^ w := p_length_lt_pow_of_bits p_A hDA (by clear * - hBitsA; omega)
  have hLay : P_lk.LayoutOK dOut := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hPLen, ?_, ?_, ?_, ?_, le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, rfl, rfl⟩
    · dsimp [P_lk]; clear * - hw64; omega
    · dsimp [P_lk]; clear * - hnIn hnMinVal hPow64; omega
    · dsimp [P_lk]; clear * - hnMax hnMaxVal hPow64; omega
    · dsimp [P_lk]; clear * - hnMax hnMaxVal hPow64; omega
    · dsimp [P_lk]; have := Nat.two_pow_pos w; clear * - this; omega
    · dsimp [P_lk, bankSz]; clear * -; omega
    · dsimp [P_lk, Link1Params.initWords]; clear * - hWF_nin hnIn hnMinVal hPow60; omega
    · dsimp [P_lk, Link1Params.initWords, bankSz]; clear * - hWF_nin hnIn hnMin hnIO_lo; omega
    · dsimp [P_lk, bankSz]; clear * - hWF_n hnIO_lo; omega
    · dsimp [P_lk, Link1Params.totalAddrBound, abortB, dfltB, stageB]
      have : max 1 (wordsFor w n) ≤ n + 1 := by clear * - hWF_n; omega
      clear * - hBankLt hPowSplit hPow60 hnMax hnMaxVal this; omega
    · dsimp [P_lk]; clear * - hdOutLen hw64; omega
  have hFbSpec : FallbackSpec G P_lk.w P_lk.nAns_A P_lk.stageBase P_lk.dfltBase P_lk.dfltWords
      P_lk.fallbackLen P_lk.fallbackSteps P_lk.fallbackCode :=
    constWordFallback_spec G w n stageB dfltB dAnsBits
      (by clear * - hw64; omega) (by clear * - hdAnsLen hw64; omega)
      (by clear * - hdAnsLen hnMin hnMinVal; omega) hDefaultG
  have hDL : ramProgramBits P_lk.prog + (BitCodec.encode dOut).length ≤ pqxdhDescH D_red D_A := by
    have hPowW192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    have hDesc := hRed.res.desc; have hrLe := hRed.res.r_le
    have hSumR : (R.initP.map ramInstrBits).sum + (R.handleP.map ramInstrBits).sum +
        (R.finishP.map ramInstrBits).sum ≤ R.descBits := by
      unfold OracleRAMTransducer.descBits ramProgramBits; clear * -; omega
    have hABits192 : ramProgramBits p_A < 2 ^ 192 := by
      unfold Fits at hDA; clear * - hBitsA hDA hPowW192; omega
    have hTot192 : P_lk.totalAddrBound < 2 ^ 192 := lt_of_lt_of_le hLay.total_lt_pow hPowW192
    have hAbWordLt : P_lk.abortWordVal < 2 ^ 192 := by
      dsimp only [P_lk]; rcases hpk : packBits w (BitCodec.encode dOut) with _ | ⟨v, tl⟩
      · simp
      · exact lt_of_lt_of_le (NativePhaseReloc.packBits_mem_lt _ (by rw [hpk]; simp)) hPowW192
    have hM0 : 2 ^ (w - 4) ≤ stageB := Nat.le_add_right _ _
    have hM0b : bankSz ≤ stageB := Nat.le_add_left _ _
    have hM1 : stageB ≤ dfltB := Nat.le_add_right _ _
    have hM2 : dfltB < abortB := Nat.lt_succ_self _
    have hM3 : abortB < P_lk.totalAddrBound := Nat.lt_succ_self _
    have hD192 : dfltB < 2 ^ 192 := hM2.trans (hM3.trans hTot192)
    have hProgBits := P_lk.ramProgramBits_le (G := G) hFbSpec hw192 (by clear * - hrLe; omega)
      (by dsimp [P_lk]; clear * - hSumR hDesc hD48; omega) (by dsimp [P_lk]; decide) hABits192
      ⟨lt_of_le_of_lt (hM0.trans hM1) hD192, lt_of_le_of_lt (hM0b.trans hM1) hD192,
       lt_of_le_of_lt hM1 hD192, hD192, hM3.trans hTot192,
       by dsimp [P_lk]; clear * - hdOutLen; omega, hAbWordLt,
       by dsimp [P_lk, Link1Params.initWords]; clear * - hWF_nin hnIn hnMinVal; omega⟩
    have hProgBits' : ramProgramBits P_lk.prog ≤
        250 * ((R.initP.map ramInstrBits).sum + (R.handleP.map ramInstrBits).sum +
          (R.finishP.map ramInstrBits).sum) + 516 * ramProgramBits p_A + 70000 := hProgBits
    unfold pqxdhDescH ramLinkFactor ramComposeD
    clear * - hProgBits' hSumR hDesc hBitsA hdOutLen; omega
  let kindOf : G.Domain → Fin 2 := fun gq => ⟨ws.game.kind gq, hGameKindLt gq⟩
  let stepMax : Fin 2 → ℕ :=
    if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then fun _ => R.tStep
    else fun k => R.tStepK.getD k.val 0 + ramKindIO w n
  have hKindBnd : ∀ k : Fin 2, IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k) :=
    fun k => isQueryBoundP_mono_pred oa (fun q hq => by
      rcases q with _ | t
      · simp [liftPred] at hq
      · simp only [liftPred, decide_eq_true_eq, Fin.ext_iff, kindOf] at hq; simp [isGameKind, hq]) (hAdvBnd.2.1 k)
  have hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P_lk.n →
      stepFuel P_lk.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq) := by
    intro gq hLen; dsimp only [P_lk, stepMax]; unfold stepFuel
    split_ifs with hCmp
    · rcases R.tStepK with _ | ⟨hd, tl⟩; exact le_rfl; exact Nat.min_le_left _ _
    · rcases hK : R.tStepK with _ | ⟨hd, tl⟩
      · rw [hK] at htStepKLen; simp at htStepKLen
      · refine le_trans (Nat.min_le_right _ _) ?_
        have hLtLen : ws.game.kind gq < (hd :: tl).length := by rw [← hK, htStepKLen]; exact hGameKindLt gq
        have hGetD : (hd :: tl).getD (ws.game.kind gq) R.tStep = (hd :: tl).getD (kindOf gq).val 0 := by
          dsimp only [kindOf]; simp [List.getD, List.getElem?_eq_getElem hLtLen]
        have hDivLe : (ws.game.encQ gq).length / w ≤ n / w := by rw [hGameEnc]; exact Nat.div_le_div_right hLen
        have hMulLe : runnerIOK * ((ws.game.encQ gq).length / w + 1) ≤ ramKindIO w n :=
          Nat.mul_le_mul_left runnerIOK (by omega)
        dsimp only; rw [hGetD]; omega
  have hTL : (10 * P_lk.initWords + 22) + (2 * R.tInit + 16 * qInit + 3) + 1 + T_A +
      b.q_total * P_lk.perQueryLinkSteps + 2 * (∑ k : Fin 2, counts k * stepMax k) +
      16 * (∑ k : Fin 2, counts k * qKind k) + 9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P_lk.bankSize) ≤ T_H := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; rw [Fin.sum_univ_two] at hKindSum
    have hStepSumEq : counts 0 * stepMax 0 + counts 1 * stepMax 1 =
        if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then counts 0 * R.tStep + counts 1 * R.tStep
        else counts 0 * (R.tStepK.getD 0 0 + ramKindIO w n) + counts 1 * (R.tStepK.getD 1 0 + ramKindIO w n) := by
      dsimp only [stepMax]; split_ifs <;> rfl
    have hTH_ge : T_A + 4 * (if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then
        pqxdhRAMTime S b nIO else pqxdhRAMTimeSplit S b q_off nIO) + 1024 * ((b.q_total + 1) * (nIO + 1)) ≤ T_H := by
      dsimp only [T_H]; unfold pqxdhTimeH pqxdhRAMTime pqxdhRAMTimeSplit linkOverhead; dsimp only
      split_ifs with hC
      · rw [Nat.min_eq_left hC]; exact Nat.le_add_right _ _
      · rw [Nat.min_eq_right (Nat.le_of_not_le hC)]; exact Nat.le_add_right _ _
    have hRTU_ge : 1024 ≤ pqxdhRAMTime S b nIO := by clear * -; unfold pqxdhRAMTime ramTime ramTime0; omega
    have hRTS_ge : 1024 ≤ pqxdhRAMTimeSplit S b q_off nIO := by clear * -; unfold pqxdhRAMTimeSplit ramTime ramTime0; omega
    dsimp only [P_lk, Link1Params.perQueryLinkSteps, Link1Params.initWords, bankSz]; rw [hStepSumEq]
    exact le_trans (pqxdhLink1_time_le hw192 (by omega) hnIO_lo hCountsLe.1 hCountsLe.2
      hRTU_ge hRTS_ge hTu hTs hTimeUnif hKindSum (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off)) hTH_ge
  let Inv_loop := RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n bankSz ansW_raw
  let Inv_honest := RAMHandleLoopHonestResp ws R w RAMMacros.none 2 n honestW
  have hInitH : ∀ x : In, (BitCodec.encode x).length ≤ P_lk.n_in →
      ∀ o ∈ supportAnsAt (spec := W) ansW_raw
          (MainSecurity.ramRunPhase (spec := W) P_lk.w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
          (∀ a ∈ c.touched, a < P_lk.bankSize) ∧ Inv_loop b.q_total counts ⟨c.data, c.touched⟩ := by
    intro x hx o ho
    obtain ⟨out, c, rfl, ht, hq, _, hTouch, _, hLoop⟩ := hChainH x (by rw [hWireIn]; dsimp [P_lk] at hx; omega) o ho
    exact ⟨out, c, rfl, ht, hq, hTouch, hLoop⟩
  have hStepH : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P_lk.n →
      ∀ o ∈ supportAnsAt (spec := W) ansW_raw
          (MainSecurity.ramRunPhase (spec := W) P_lk.w RAMMacros.none R.handleP
            (stepFuel P_lk.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel P_lk.w R.tStep R.tStepK ws.game gq ∧
          c.queries ≤ qKind (kindOf gq) ∧ (∀ a ∈ c.touched, a < P_lk.bankSize) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) ⟨c.data, c.touched⟩ := by
    intro qRem' rem snap gq hInv hRem hLen o ho
    obtain ⟨out, c, rfl, ht, hq, _, hTouch, hCanon, hLoop'⟩ := hInv.2 gq (kindOf gq) rfl hRem (by rwa [hGameEnc]) o ho
    exact ⟨out, c, rfl, ht, hq, hTouch, by rw [hSigG]; exact congrArg (BitCodec.encode gq ++ ·) hCanon, hLoop'⟩
  have hFinH : ∀ (qRem : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (bOut : Bool), Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := W) ansW_raw
          (MainSecurity.ramRunPhase (spec := W) P_lk.w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode bOut)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < P_lk.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail) := by
    intro qRem rem snap bOut hInv o ho
    have hbLen : (ws.cAOut.encode bOut).length ≤ n := by rw [hWireAOut, encode_bool_len]; omega
    have hFinPhase := by cases qRem; exact hInv bOut hbLen; exact hInv.1 bOut hbLen
    rw [hWireAOut] at hFinPhase
    obtain ⟨out, c, rfl, ht, hq, _, hTouch, y, tail, hDec⟩ := hFinPhase o ho
    exact ⟨out, c, rfl, ht, hq, hTouch, y, tail, by rwa [← hWireOutDec]⟩
  have hInitHonest : ∀ x : In, honestIn x →
      ∀ p₀ ∈ supportHonest honestW (evalRAMPhase (spec := W) P_lk.w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
        Inv_honest b.q_total counts p₀.2 := fun x hHx p₀ hp₀ =>
    hRed.res.honestResp x hHx p₀ (by rwa [unbounded_supportHonest_eq])
  have hStepHonest : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_honest (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P_lk.n →
      ∀ p ∈ supportHonest honestW (evalRAMPhase (spec := W) P_lk.w RAMMacros.none R.handleP
            (stepFuel P_lk.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        BitCodec.encode gq ++ p.1 = BitCodec.encode (⟨gq, ws.game.decR gq p.1⟩ : Σ q', G.Range q') ∧
        p.1.length ≤ P_lk.nAns_A ∧ Inv_honest qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2 := by
    intro qRem' rem snap gq hInv hRem hLen p hp
    obtain ⟨hCanon, hLenLe, hNext⟩ := hInv gq (kindOf gq) rfl hRem (by rwa [hGameEnc]) p (by rwa [unbounded_supportHonest_eq])
    exact ⟨by rw [hSigG]; exact congrArg (BitCodec.encode gq ++ ·) hCanon, hLenLe, hNext⟩
  have hQCaps : ∀ x : In, honestIn x → (BitCodec.encode x).length ≤ P_lk.n_in →
      ∀ j : Fin 4, j.val < modeNumClasses P_lk.mode →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW_raw) (R.evalKernel P_lk.w RAMMacros.none ws (fun _ => oa) x b.q_total))
          (fun t => liftPred (clsPred j) t = true) (P_lk.caps j) := by
    intro x hHx hx j hj; obtain ⟨i, hPredEq, hCapEq⟩ := hCapMap j hj
    dsimp only [P_lk]; rw [hCapEq]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
      (hRed.res.queryCaps x hHx (by rw [hWireIn]; dsimp [P_lk] at hx; omega) oa hAdvBnd hAdvOK i)
    rcases t with _ | q
    · simp [liftPred] at ht
    · simp [liftPred, liftChalPred, ← hPredEq q] at ht ⊢; exact ht
  have hQLenR : ∀ (p_R : RAMProgram R.r) {c_R' : RAMCfg R.r} {ptr len o ol : Fin R.r},
      (p_R = R.initP ∨ p_R = R.handleP ∨ p_R = R.finishP) → NativePhaseReloc.RAMDataFits P_lk.w c_R'.data →
      p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr) (c_R'.data.regs ptr + wordsFor P_lk.w (c_R'.data.regs len)), x < P_lk.bankSize) →
      (∃ q rem, BitCodec.decode (α := W.Domain) (MainSecurity.unpackWords P_lk.w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min P_lk.n_q (2 ^ P_lk.w - 1) := by
    intro _ _ _ len _ _ _ hFits _ _ _; have := hFits.1 len; dsimp [P_lk] at this ⊢; omega
  have hHalts := Link1Params.prog_halts R P_lk ws oa T_A b.q_total Sp_A T_H Q_L kindOf counts
    stepMax qInit qKind qFin Inv_loop ⟨rfl, rfl, rfl⟩ hLay hLawOut hLawG hNE_W hNotU hMode hFbSpec
    hWireIn hGameEnc hRunA_H hRunA_C hRunA_Eq hKindBnd hStepFuel hInitH hStepH hFinH (Or.inl hQL) hTL
  have hObs : ∀ x : In, (BitCodec.encode x).length ≤ n_in → honestIn x →
      simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW_raw q a))
        (evalOracleRAM (spec := W) w RAMMacros.none P_lk.prog dOut T_H x) =
      simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW_raw q a))
        (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total) := fun x hx hHx =>
    Link1Params.prog_obs_honest R P_lk ws oa T_A b.q_total Sp_A T_H kindOf counts stepMax
      qInit qKind qFin Inv_loop Inv_honest ⟨rfl, rfl, rfl⟩ hLay hLawG hNE_W hMode hTH_fit hFbSpec
      hWireIn hWireAOut hWireOut hGameEnc hQLenR hRunA_H hRunA_C hRunA_Eq hFitA hKindBnd
      hStepFuel x hx (hInitH x hx) hStepH hFinH (hInitHonest x hHx) hStepHonest (hQCaps x hHx hx) hTL
  refine ⟨fun x => evalOracleRAM (spec := W) w RAMMacros.none P_lk.prog dOut T_H x,
    ⟨P_lk.totalAddrBound, linkRegs R.r (r_A + 1), P_lk.prog, dOut, hDL, fun x hx =>
      let ⟨c₀, hLoad₀, hRun₀⟩ := hHalts x hx
      ⟨⟨c₀, hLoad₀, Computational.Proofs.WordRAM.Link.TransducerLink1.ramRunHaltsAt_weaken_memOK (fun _ _ => trivial) hRun₀⟩, rfl⟩⟩,
    fun x j hj => P_lk.isQueryBoundP_evalOracleRAM T_H hFbSpec hMode hj dOut x,
    hObs, fun x impl hx hHx hImpl =>
      Computational.Proofs.WordRAM.Link.TransducerLink1.simulateQ_eq_of_honest impl hImpl (hObs x hx hHx)⟩

/-! ## §4. All 7 Single-Stage Lemma-1 Arms & `KeyIndTransducerLinks` / `AuthTransducerLinks` -/

private theorem sigAndDdhAnsBudget_eq_sum :
    sigAndDdhAnsBudget = ansBudgetSum (W₁ := sigOracleSpec) (W₂ := gapDhOracleSpec) (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) := by
  funext x; rcases x with _ | _ <;> rfl

private theorem qb_routeUnifAssoc_three {α : Type} {c : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α}
    {q_prim q_sig q_ddh : ℕ}
    (hQB : ∀ j : Fin 4, j.val < modeNumClasses .threeRightSum →
      IsQueryBoundP c (fun t => liftPred (clsPredThreeRightSum j) t = true) ((![q_prim, q_sig, q_ddh, 0] : Fin 4 → ℕ) j)) :
    IsQueryBoundP (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) c) (fun q => isSigChalQuery q = true) q_sig ∧
    IsQueryBoundP (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) c) (fun q => isDdhChalQuery q = true) q_ddh ∧
    IsQueryBoundP (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) c) (fun q => isPrimQuery q = true) q_prim := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isQueryBoundP_routeUnifAssoc]
    exact isQueryBoundP_mono_pred c (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht) (hQB 1 (by decide))
  · rw [isQueryBoundP_routeUnifAssoc]
    exact isQueryBoundP_mono_pred c (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht) (hQB 2 (by decide))
  · rw [isQueryBoundP_routeUnifAssoc]
    exact isQueryBoundP_mono_pred c (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht) (hQB 0 (by decide))

section SigGdhLinks

variable {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec (Σ q : G.Domain, G.Range q)] {D_red : ℕ} {S : Setup} {P : Primitives}
  {b : QueryBudget} {w n nIO q_off T_A D_A q_sig q_ddh q_prim : ℕ} {counts : Fin 2 → ℕ}
  {g_game : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
  {advOK : OracleComp (unifSpec + G) Bool → Prop}

private theorem sig_link_gen
    (hD48 : D_red ≤ 2 ^ 48) (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (dAnsBits : List Bool) (hLawG : LawfulBitCodec G.Domain)
    (hSigG : ∀ (gq : G.Domain) (a : G.Range gq), BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ BitCodec.encode a)
    (hDefaultG : ∀ gq : G.Domain, ∃ dAns : G.Range gq, BitCodec.encode (⟨gq, dAns⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ dAnsBits)
    (hGameEnc : g_game.encQ = BitCodec.encode) (hGameKindLt : ∀ t : G.Domain, g_game.kind t < 2)
    (hdAnsLen : dAnsBits.length ≤ 8) (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hnIO_lo : n + 2 ^ 18 ≤ nIO) (hnIO_hi : nIO ≤ max (n + 2 ^ 18) (2 ^ 20))
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (hCountsLe : counts 0 ≤ b.q_total ∧ counts 1 ≤ b.q_total)
    (hAdv : ExtGameAdvRAM G w n T_A b.q_total D_A oa) (hAdvBnd : AdvGameBounded g_game b.q_total counts n oa)
    (hAdvOK : advOK oa) {R_sig : OracleRAMTransducer}
    (hRed : RAMRedForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds ![q_sig, q_ddh, q_prim] (sigWire g_game) R_sig advOK) :
    ∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ q_sig ∧ sigNat.q_ddh ≤ q_ddh ∧ sigNat.q_prim ≤ q_prim) ∧
      GapSigNativeRAMWithin w (pqxdhTimeH S b q_off T_A nIO) (pqxdhDescH D_red D_A) sigNat ∧
      GapSigEufCma P P.isValidDhTriple (sigAdvOf w R_sig g_game oa b.q_total q_sig q_ddh q_prim) ≤
        GapSigEufCma P P.isValidDhTriple sigNat := by
  let linkCaps : Fin 4 → ℕ := ![q_prim, q_sig, q_ddh, 0]
  have hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .threeRightSum →
      ∃ i : Fin 3, (∀ q, clsPredThreeRightSum j q = sigChalPreds i q) ∧ linkCaps j = (![q_sig, q_ddh, q_prim] : Fin 3 → ℕ) i := by
    intro j hj; rcases j with ⟨_ | _ | _ | _, hj4⟩
    · exact ⟨2, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨0, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨1, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · simp [modeNumClasses] at hj; omega
  obtain ⟨g, hTarget, hQB, hObsH, -⟩ :=
    pqxdhLink1_core (Q_L := q_sig + q_ddh + q_prim) (dOut := (([] : Bytes), ([] : Bytes)))
      dAnsBits (sigWire g_game) oa R_sig hD48 hw hnMin hnMax le_rfl hnIO_lo hnIO_hi hqOff hOK hDA hCountsLe
      (by decide) hdAnsLen (lawfulBitCodec_prod lawful_bytes lawful_bytes)
      hLawG hSigG hDefaultG rfl rfl rfl rfl hGameEnc hGameKindLt pqChalAnsBudget_eq_sigAndDdh
      (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh) (by decide)
      (modeSpec_threeRightSum primSpec sigOracleSpec gapDhOracleSpec (by have := hw.1; omega))
      hCapMap (by simp [modeCapTotal, linkCaps]; omega) hAdv hAdvBnd hAdvOK hRed
  let sigNat : GapSigEufCmaAdv := ⟨fun pk => simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g pk), q_sig, q_ddh, q_prim⟩
  refine ⟨sigNat, ⟨⟨fun pk => (qb_routeUnifAssoc_three (hQB pk)).1, fun pk => (qb_routeUnifAssoc_three (hQB pk)).2.1,
    fun pk => (qb_routeUnifAssoc_three (hQB pk)).2.2⟩, le_rfl, le_rfl, le_rfl⟩, ⟨g, hTarget, fun _ _ => rfl⟩, ?_⟩
  suffices gapSigEufCmaExp P P.isValidDhTriple (sigAdvOf w R_sig g_game oa b.q_total q_sig q_ddh q_prim) =
      gapSigEufCmaExp P P.isValidDhTriple sigNat by unfold GapSigEufCma; rw [this]
  unfold gapSigEufCmaExp
  refine OracleComp.bind_congr_of_forall_mem_support _ fun sk _ => ?_
  set pk := P.sigPkGen sk
  obtain ⟨hHonPk, hFitPk⟩ := sigPkGen_honest_and_fit hP sk
  set sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp) := QueryImpl.mk fun (.sign m) => do
    let r ← liftM sampleRandom64; let sig := P.sigSign sk m r; modify (m :: ·); return sig
  set ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp) := QueryImpl.mk fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  have hHonChal : ∀ s : List Bytes, True → ∀ (q : (primSpec + sigAndDdhSpec).Domain) out,
      out ∈ support ((((QueryImpl.mk (spec := primSpec) fun q₁ => ((primBaseImpl P).liftTarget (StateT (List Bytes) ProbComp)) (.inr q₁)) + (sigImpl + ddhImpl)) q).run s) →
      (SigDdhAnsHonest q out.1 ∧ ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q out.1) ∧ True := by
    intro s _ q out hout; refine ⟨?_, trivial⟩
    rcases q with q₁ | (sq | ⟨X, Y, Z⟩)
    · obtain ⟨ha, -⟩ := primBaseImpl_liftTarget_inr_mem hout
      exact ⟨⟨P, hP, hSpqr, ha⟩, (shortAnsAt_sum_inl_iff primSpec sigAndDdhSpec _ _ q₁ out.1).2 (primImpl_shortAnsAt hP hSpqr q₁ out.1 ha)⟩
    · cases sq with | sign m =>
      change out ∈ support ((sigImpl (.sign m)).run s) at hout
      simp only [sigImpl, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨⟨r, _⟩, -, rfl, -⟩ := hout
      have hSL : (P.sigSign sk m r).length = 64 := sigSign_byte_len hP sk m r
      refine ⟨hSL, (shortAnsAt_sum_inr_iff _ _ _ _ _ _).2 ?_⟩
      rw [sigAndDdhAnsBudget_eq_sum, shortAnsAt_sum_inl_iff]
      exact shortAnsAt_of_encode_le rfl (by rw [encode_bytes_len, hSL]; decide)
    · change out ∈ support ((ddhImpl (X, Y, Z)).run s) at hout
      simp only [ddhImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
      refine ⟨trivial, (shortAnsAt_sum_inr_iff _ _ _ _ _ _).2 ?_⟩
      rw [sigAndDdhAnsBudget_eq_sum, shortAnsAt_sum_inr_iff]
      exact shortAnsAt_of_encode_le rfl (by rw [encode_bool_len]; decide)
  refine congrArg (· >>= _) ?_
  dsimp only [sigAdvOf, sigNat, OracleRAMTransducer.eval, sigWire]; unfold capQ₀
  rw [unifAssocBridge_toQueryImpl, capQ_simulateQ_routeUnifAssoc,
    simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
  rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run P)
    (fun s hs q out hout => ⟨(hHonChal s hs q out hout).1.2, trivial⟩) _
    (fun j => by
      have hQ0 := hRed.res.queryCaps pk hHonPk (by dsimp [sigWire]; exact le_trans hFitPk (by omega)) oa hAdvBnd hAdvOK j
      rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
      refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;>
        simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, sigChalPreds] at ht ⊢)) [] trivial]
  exact simulateQ_stateful_eq_of_honest (primBaseImpl_liftTarget_inl_run P) hHonChal (hObsH pk hFitPk hHonPk).symm [] trivial

private theorem gdh_link_gen
    (hD48 : D_red ≤ 2 ^ 48) (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (dAnsBits : List Bool) (hLawG : LawfulBitCodec G.Domain)
    (hSigG : ∀ (gq : G.Domain) (a : G.Range gq), BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ BitCodec.encode a)
    (hDefaultG : ∀ gq : G.Domain, ∃ dAns : G.Range gq, BitCodec.encode (⟨gq, dAns⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ dAnsBits)
    (hGameEnc : g_game.encQ = BitCodec.encode) (hGameKindLt : ∀ t : G.Domain, g_game.kind t < 2)
    (hdAnsLen : dAnsBits.length ≤ 8) (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hnIO_lo : n + 2 ^ 18 ≤ nIO) (hnIO_hi : nIO ≤ max (n + 2 ^ 18) (2 ^ 20))
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (hCountsLe : counts 0 ≤ b.q_total ∧ counts 1 ≤ b.q_total)
    (hAdv : ExtGameAdvRAM G w n T_A b.q_total D_A oa) (hAdvBnd : AdvGameBounded g_game b.q_total counts n oa)
    (hAdvOK : advOK oa) {R_gdh : OracleRAMTransducer}
    (hRed : RAMRedForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds ![q_ddh, q_sig, q_prim] (gdhWire g_game) R_gdh advOK) :
    ∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ q_ddh ∧ gdhNat.q_sig ≤ q_sig ∧ gdhNat.q_prim ≤ q_prim) ∧
      GapDhNativeRAMWithin w (pqxdhTimeH S b q_off T_A nIO) (pqxdhDescH D_red D_A) gdhNat ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (gdhAdvOf w R_gdh g_game oa b.q_total q_ddh q_sig q_prim) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat := by
  let linkCaps : Fin 4 → ℕ := ![q_prim, q_sig, q_ddh, 0]
  have hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .threeRightSum →
      ∃ i : Fin 3, (∀ q, clsPredThreeRightSum j q = gdhChalPreds i q) ∧ linkCaps j = (![q_ddh, q_sig, q_prim] : Fin 3 → ℕ) i := by
    intro j hj; rcases j with ⟨_ | _ | _ | _, hj4⟩
    · exact ⟨2, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨1, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨0, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · simp [modeNumClasses] at hj; omega
  obtain ⟨g, hTarget, hQB, -, hObsP⟩ :=
    pqxdhLink1_core (Q_L := q_ddh + q_sig + q_prim) (dOut := ([] : Bytes)) dAnsBits
      (gdhWire g_game) oa R_gdh hD48 hw hnMin hnMax le_rfl hnIO_lo hnIO_hi hqOff hOK hDA hCountsLe
      (by decide) hdAnsLen lawful_bytes hLawG hSigG hDefaultG rfl rfl rfl rfl hGameEnc hGameKindLt
      pqChalAnsBudget_eq_sigAndDdh (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh)
      (by decide) (modeSpec_threeRightSum primSpec sigOracleSpec gapDhOracleSpec (by have := hw.1; omega))
      hCapMap (by simp [modeCapTotal, linkCaps]; omega) hAdv hAdvBnd hAdvOK hRed
  let gdhNat : GapDhWithSignAdv := ⟨fun U V => simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g (U, V)), q_ddh, q_sig, q_prim⟩
  refine ⟨gdhNat, ⟨⟨fun U V => (qb_routeUnifAssoc_three (hQB (U, V))).2.1, fun U V => (qb_routeUnifAssoc_three (hQB (U, V))).1,
    fun U V => (qb_routeUnifAssoc_three (hQB (U, V))).2.2⟩, le_rfl, le_rfl, le_rfl⟩, ⟨g, hTarget, fun _ _ _ => rfl⟩, ?_⟩
  suffices gapDhWithSignExp P P.isValidDhTriple P.pow8 (gdhAdvOf w R_gdh g_game oa b.q_total q_ddh q_sig q_prim) =
      gapDhWithSignExp P P.isValidDhTriple P.pow8 gdhNat by unfold GapDhWithSign; rw [this]
  unfold gapDhWithSignExp
  refine OracleComp.bind_congr_of_forall_mem_support _ fun u _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
  set U := P.x25519Base u; set V := P.x25519Base v
  obtain ⟨hHonUV, hFitUV⟩ := x25519Base_pair_honest_and_fit hP u v
  set sigImpl : QueryImpl sigOracleSpec ProbComp := QueryImpl.mk fun (.sign m) => do let r ← sampleRandom64; return P.sigSign u m r
  set ddhImpl : QueryImpl gapDhOracleSpec ProbComp := QueryImpl.mk fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  have hHonImpl : ∀ q a, a ∈ support ((primImpl P + (sigImpl + ddhImpl)) q) →
      SigDdhAnsHonest q a ∧ ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q a := by
    intro q a ha
    refine ⟨?_, answersFitAt_sum (primImpl_shortAnsAt hP hSpqr) (sigAndDdh_stateless_shortAnsAt hP u P.isValidDhTriple) q a ha⟩
    rcases q with q₁ | (sq | _)
    · exact ⟨P, hP, hSpqr, ha⟩
    · cases sq with | sign m =>
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, sigImpl, support_bind, Set.mem_iUnion,
        support_pure, Set.mem_singleton_iff] at ha
      obtain ⟨r, -, rfl⟩ := ha; exact sigSign_byte_len hP u m r
    · trivial
  refine congrArg (· >>= _) ?_
  dsimp only [gdhAdvOf, gdhNat, OracleRAMTransducer.eval, gdhWire]; unfold capQ₀
  rw [unifAssocBridge_toQueryImpl, capQ_simulateQ_routeUnifAssoc,
    simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
  change simulateQ (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + (sigImpl + ddhImpl))) _ = _
  rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (fun q a ha => (hHonImpl q a ha).2) _ fun j => by
    have hQ0 := hRed.res.queryCaps (U, V) hHonUV (by dsimp [gdhWire]; exact le_trans hFitUV (by omega)) oa hAdvBnd hAdvOK j
    rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
    fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;>
      simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, gdhChalPreds] at ht ⊢)]
  exact (hObsP (U, V) _ hFitUV hHonUV hHonImpl).symm

end SigGdhLinks

/-- **`KeyIndTransducerLinks.sig_link` (unconditional, `std3` axioms, for `D_red ≤ 2 ^ 48`).** -/
theorem keyInd_sig_link {S : Setup} {D_red : ℕ} (hD48 : D_red ≤ 2 ^ 48) :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (KeyIndAdversary S) b),
        ExtGameAdvRAM (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_sig : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b)
            pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
            ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
            (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b) →
          let sig := sigAdvOf w R_sig (keyIndGame S) A.1.run b.q_total
            (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b)
          sig.Bounded →
          ∃ sigNat : GapSigEufCmaAdv,
            (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              sigNat.q_ddh ≤ gdhQueryBudget S b ∧ sigNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapSigNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A nIO)
              (pqxdhDescH D_red D_A) sigNat ∧
            GapSigEufCma P P.isValidDhTriple sig ≤ GapSigEufCma P P.isValidDhTriple sigNat := by
  intro _hS _hD80 P hP hSpqr b w n T_A D_A nIO hw hn hnMax hOK hDA A hA R_sig hRed _sig _hB
  exact sig_link_gen hD48 hP hSpqr (BitCodec.encode KeyIndResponse.noneResp)
    (lawful_keyIndQuery S) (fun _ _ => rfl) (fun _ => ⟨KeyIndResponse.noneResp, rfl⟩)
    rfl (fun t => (keyIndQueryKind t).isLt)
    (by simp [BitCodec.encode, enc, natToBits])
    hw hn hnMax le_rfl (Nat.le_max_left _ _) (Nat.le_add_right b.q_ro b.q_roRoot) hOK hDA
    ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩
    hA (keyIndBoundedAdv_advGameBounded A hA.2) A.2 hRed

/-- **`KeyIndTransducerLinks.gdh_link` (unconditional, `std3` axioms, for `D_red ≤ 2 ^ 48`).** -/
theorem keyInd_gdh_link {S : Setup} {D_red : ℕ} (hD48 : D_red ≤ 2 ^ 48) :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (KeyIndAdversary S) b),
        ExtGameAdvRAM (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_gdh : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b)
            pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
            ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
            (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b) →
          let gdh := gdhAdvOf w R_gdh (keyIndGame S) A.1.run b.q_total
            (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
          gdh.Bounded →
          ∃ gdhNat : GapDhWithSignAdv,
            (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ gdhQueryBudget S b ∧
              gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              gdhNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapDhNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A nIO)
              (pqxdhDescH D_red D_A) gdhNat ∧
            GapDhWithSign P P.isValidDhTriple P.pow8 gdh ≤
              GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat := by
  intro _hS _hD80 P hP hSpqr b w n T_A D_A nIO hw hn hnMax hOK hDA A hA R_gdh hRed _gdh _hB
  exact gdh_link_gen hD48 hP hSpqr (BitCodec.encode KeyIndResponse.noneResp)
    (lawful_keyIndQuery S) (fun _ _ => rfl) (fun _ => ⟨KeyIndResponse.noneResp, rfl⟩)
    rfl (fun t => (keyIndQueryKind t).isLt)
    (by simp [BitCodec.encode, enc, natToBits])
    hw hn hnMax le_rfl (Nat.le_max_left _ _) (Nat.le_add_right b.q_ro b.q_roRoot) hOK hDA
    ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩
    hA (keyIndBoundedAdv_advGameBounded A hA.2) A.2 hRed

/-- **`AuthTransducerLinks.sig_link` (unconditional, `std3` axioms, for `D_red ≤ 2 ^ 48`).** -/
theorem auth_sig_link {S : Setup} {D_red : ℕ} (hD48 : D_red ≤ 2 ^ 48) :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_sig : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
            ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
            (sigWire (authGame S)) R_sig (AuthAdvOK S b) →
          let sig := sigAdvOf w R_sig (authGame S) A.1.run b.q_total
            (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b)
          sig.Bounded →
          ∃ sigNat : GapSigEufCmaAdv,
            (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              sigNat.q_ddh ≤ authGdhQueryBudget S b ∧ sigNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapSigNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
              (pqxdhDescH D_red D_A) sigNat ∧
            GapSigEufCma P P.isValidDhTriple sig ≤ GapSigEufCma P P.isValidDhTriple sigNat := by
  intro _hS _hD80 P hP hSpqr b w n T_A D_A nIO hw hn hnMax hOK hDA A hA R_sig hRed _sig _hB
  have hnMin : ramWireMin ≤ n := by unfold ramWireMin; unfold authWireMin at hn; omega
  exact sig_link_gen hD48 hP hSpqr (BitCodec.encode AuthResponse.noneResp)
    (lawful_authQuery S) (fun _ _ => rfl) (fun _ => ⟨AuthResponse.noneResp, rfl⟩)
    rfl (fun t => (authQueryKind t).isLt)
    (by simp [BitCodec.encode, enc, natToBits])
    hw hnMin hnMax (Nat.le_max_left _ _) le_rfl le_rfl hOK hDA
    ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩
    hA (authBoundedAdv_advGameBounded A hA.2) A.2 hRed

/-- **`AuthTransducerLinks.gdh_link` (unconditional, `std3` axioms, for `D_red ≤ 2 ^ 48`).** -/
theorem auth_gdh_link {S : Setup} {D_red : ℕ} (hD48 : D_red ≤ 2 ^ 48) :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_gdh : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
            ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
            (gdhWire (authGame S)) R_gdh (AuthAdvOK S b) →
          let gdh := gdhAdvOf w R_gdh (authGame S) A.1.run b.q_total
            (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
          gdh.Bounded →
          ∃ gdhNat : GapDhWithSignAdv,
            (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ authGdhQueryBudget S b ∧
              gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              gdhNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapDhNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
              (pqxdhDescH D_red D_A) gdhNat ∧
            GapDhWithSign P P.isValidDhTriple P.pow8 gdh ≤
              GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat := by
  intro _hS _hD80 P hP hSpqr b w n T_A D_A nIO hw hn hnMax hOK hDA A hA R_gdh hRed _gdh _hB
  have hnMin : ramWireMin ≤ n := by unfold ramWireMin; unfold authWireMin at hn; omega
  exact gdh_link_gen hD48 hP hSpqr (BitCodec.encode AuthResponse.noneResp)
    (lawful_authQuery S) (fun _ _ => rfl) (fun _ => ⟨AuthResponse.noneResp, rfl⟩)
    rfl (fun t => (authQueryKind t).isLt)
    (by simp [BitCodec.encode, enc, natToBits])
    hw hnMin hnMax (Nat.le_max_left _ _) le_rfl le_rfl hOK hDA
    ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩
    hA (authBoundedAdv_advGameBounded A hA.2) A.2 hRed

/-- **`AuthTransducerLinks.ck_link` (unconditional, `std3` axioms, for `D_red ≤ 2 ^ 48`).** -/
theorem auth_ck_link {S : Setup} {D_red : ℕ} (hD48 : D_red ≤ 2 ^ 48) :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_ck : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            pqPrimAnsBudget CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
            (ckWire (authGame S)) R_ck (AuthAdvOK S b) →
          let ck := ckAdvOf w R_ck (authGame S) A.1.run b.q_total (primQueryBudget S b)
          ck.Bounded →
          ∃ ckNat : PrfCkAdv,
            (ckNat.Bounded ∧ ckNat.q_prim ≤ primQueryBudget S b) ∧
            PrfCkNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
              (pqxdhDescH D_red D_A) ckNat ∧
            PrfChainKey P ck ≤ PrfChainKey P ckNat := by
  intro _hS _hD80 P hP hSpqr b w n T_A D_A nIO hw hn hnMax hOK hDA A hA R_ck hRed _ck _hB
  have hnMin : ramWireMin ≤ n := by unfold ramWireMin; unfold authWireMin at hn; omega
  let q_prim := primQueryBudget S b
  let linkCaps : Fin 4 → ℕ := ![q_prim, 0, 0, 0]
  have hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .one →
      ∃ i : Fin 1, (∀ q, clsPredOne j q = primChalPreds i q) ∧ linkCaps j = (![q_prim] : Fin 1 → ℕ) i := by
    intro j hj; rcases j with ⟨_ | _, hj4⟩; exact ⟨0, fun _ => rfl, rfl⟩; simp [modeNumClasses] at hj
  have hAdvBnd := authBoundedAdv_advGameBounded A hA.2
  obtain ⟨g, hTarget, hQB, -, hObsP⟩ :=
    pqxdhLink1_core (Q_L := q_prim) (dOut := false) (BitCodec.encode AuthResponse.noneResp)
      (ckWire (authGame S)) A.1.run R_ck hD48 hw hnMin hnMax le_rfl (Nat.le_max_left _ _) le_rfl le_rfl hOK hDA
      ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩ (by decide) (by simp [BitCodec.encode, enc, natToBits])
      lawfulBitCodec_bool (lawful_authQuery S) (fun _ _ => rfl) (fun _ => ⟨AuthResponse.noneResp, rfl⟩)
      rfl rfl rfl rfl rfl (fun t => (authQueryKind t).isLt) pqPrimAnsBudget_eq_primAnsBudget
      shortAnsNonemptyAt_primSpec (by decide) (modeSpec_one primSpec (by have := hw.1; omega)) hCapMap
      (by simp [modeCapTotal, linkCaps]) hA hAdvBnd A.2 hRed
  let ckNat : PrfCkAdv := ⟨fun mkSeed ck => g (mkSeed, ck), 1, q_prim⟩
  refine ⟨ckNat, ⟨fun mkSeed ck => isQueryBoundP_mono_pred (g (mkSeed, ck)) (fun q hq => by cases q <;> exact hq)
    (hQB (mkSeed, ck) 0 (by decide)), le_rfl⟩, ⟨g, hTarget, fun _ _ _ => rfl⟩, ?_⟩
  suffices prfCkExp P (ckAdvOf w R_ck (authGame S) A.1.run b.q_total q_prim) = prfCkExp P ckNat by unfold PrfChainKey; rw [this]
  unfold prfCkExp
  refine OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun ckKey _ => ?_
  have hnIO_ge : ramWireMin ≤ nIO := le_trans hnMin (le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
  have hPairEq : ∀ (mkSeed ckNext : Bytes), mkSeed.length = 32 → ckNext.length = 32 →
      simulateQ (primBaseImpl P) ((ckAdvOf w R_ck (authGame S) A.1.run b.q_total q_prim).dist mkSeed ckNext) =
        simulateQ (primBaseImpl P) (ckNat.dist mkSeed ckNext) := by
    intro mkSeed ckNext hM hC; obtain ⟨hHonIn, hFitIn⟩ := ckPair_honest_and_fit hM hC
    dsimp only [ckAdvOf, ckNat, OracleRAMTransducer.eval, primBaseImpl]; unfold capQ₀
    change simulateQ _ (capQ _ _ _ (simulateQ (unifBridge primSpec).toQueryImpl _)) = _
    rw [simulateQ_unifBridge_toQueryImpl, simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (primImpl_shortAnsAt hP hSpqr) _ fun j => by
      fin_cases j
      have hQ0 := hRed.res.queryCaps (mkSeed, ckNext) hHonIn
        (by dsimp [ckWire, MainSecurity.nativeWire]; exact le_trans hFitIn hnIO_ge) A.1.run hAdvBnd A.2 0
      rw [pqPrimAnsBudget_eq_primAnsBudget] at hQ0
      exact isQueryBoundP_mono_pred _ (fun t ht => by cases t <;> simp [isPrimQuery₀, liftChalPred, primChalPreds] at ht ⊢) hQ0]
    exact (hObsP (mkSeed, ckNext) (primImpl P) hFitIn hHonIn (fun q a ha => ⟨⟨P, hP, hSpqr, ha⟩, primImpl_shortAnsAt hP hSpqr q a ha⟩)).symm
  cases bBit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun r1 hr1 =>
      OracleComp.bind_congr_of_forall_mem_support _ fun r2 hr2 => by
        simp only [pure_bind]; rw [hPairEq r1 r2 (sampleBytes32_len hr1) (sampleBytes32_len hr2)]
  · simp only [↓reduceIte, pure_bind]
    obtain ⟨hS32, hN32⟩ := chainKdf_byte_lens hP ckKey; rw [hPairEq _ _ hS32 hN32]

private theorem auth_twoSum_prf_link_core {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {D_red : ℕ} (hD48 : D_red ≤ 2 ^ 48)
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hn : authWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (authNIO n)) (authNIO n)) (hDA : Fits w D_A)
    (A : BoundedAdv (AuthAdversary S) b)
    (hA : ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run)
    {ansC : C.Domain → ℕ} {ansH : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {preds : Fin 2 → (primSpec + C).Domain → Bool}
    {ws : TransducerWireSpec (authSpec S) (primSpec + C) ((unifSpec + primSpec) + C) Unit Unit Bool Bool}
    (hWsIn : ws.cIn.encode = BitCodec.encode) (hWsAOut : ws.cAOut.encode = BitCodec.encode)
    (hWsOut : ws.cOut.decodeOut = decodeOrDefault false) (hWsOutDec : ws.cOut.decode = BitCodec.decode)
    (hWsGame : ws.game = authGame S) (hWsBr : ws.bridge = unifAssocBridge primSpec C)
    (hAnsEq : pqChalAnsBudget (X := C) = ansBudgetSum primAnsBudget ansC)
    (hNEC : ShortAnsNonemptyAt C ansC)
    (hPredMap : (∀ q, clsPredTwoSum 0 q = preds 1 q) ∧ (∀ q, clsPredTwoSum 1 q = preds 0 q))
    {R : OracleRAMTransducer}
    (hRed : RAMRedForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest ansH preds ![S.N_recv_tot + 1, primQueryBudget S b] ws R (AuthAdvOK S b)) :
    ∃ g : Unit → OracleComp (unifSpec + (primSpec + C)) Bool,
      TargetRAMWithin (primSpec + C) w 0 (ansBudgetSum primAnsBudget ansC)
        (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A (authNIO n))
        ((S.N_recv_tot + 1) + primQueryBudget S b) (pqxdhDescH D_red D_A) g ∧
      IsQueryBoundP (simulateQ (routeUnifAssoc primSpec C) (g ())) (fun t => t.isRight = true) (S.N_recv_tot + 1) ∧
      IsQueryBoundP (simulateQ (routeUnifAssoc primSpec C) (g ())) (fun t => isPrimQuery t = true) (primQueryBudget S b) ∧
      ∀ {St : Type} (Inv : St → Prop) (s₀ : St), Inv s₀ →
        ∀ (implC : QueryImpl C (StateT St ProbComp)),
        (∀ s, Inv s → ∀ q out, out ∈ support ((implC q).run s) →
          ansH (.inr q) out.1 ∧ ShortAnsAt C ansC q out.1 ∧ Inv out.2) →
        (∀ q a, a ∈ support (primImpl P q) → ansH (.inl q) a) →
        ∀ (d : (i : (ℕ ⊕ primSpec.Domain) ⊕ C.Domain) → ((unifSpec + primSpec) + C).Range i),
        (simulateQ (((primBaseImpl P).liftTarget (StateT St ProbComp)) + implC)
          (capQ ![fun q => q.isRight, isPrimQuery] ![S.N_recv_tot + 1, primQueryBudget S b] d
            (R.eval w RAMMacros.none ws (fun _ => A.1.run) () b.q_total))).run s₀ =
        (simulateQ (((primBaseImpl P).liftTarget (StateT St ProbComp)) + implC)
          (simulateQ (routeUnifAssoc primSpec C) (g ()))).run s₀ := by
  have hnMin : ramWireMin ≤ n := by unfold ramWireMin; unfold authWireMin at hn; omega
  let q_prf := S.N_recv_tot + 1; let q_prim := primQueryBudget S b
  let linkCaps : Fin 4 → ℕ := ![q_prim, q_prf, 0, 0]
  have hMode : ModeSpec .twoSum (primSpec + C) w clsPredTwoSum := modeSpec_twoSum primSpec C (by have := hw.1; omega)
  have hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .twoSum →
      ∃ i : Fin 2, (∀ q, clsPredTwoSum j q = preds i q) ∧ linkCaps j = (![q_prf, q_prim] : Fin 2 → ℕ) i := by
    intro j hj; rcases j with ⟨_ | _ | _, hj4⟩
    · exact ⟨1, hPredMap.1, rfl⟩
    · exact ⟨0, hPredMap.2, rfl⟩
    · simp [modeNumClasses] at hj
  have hAdvBnd := authBoundedAdv_advGameBounded A hA.2
  obtain ⟨g, hTarget, hQB, hObsH, -⟩ :=
    pqxdhLink1_core (Q_L := q_prf + q_prim) (n_in := 0) (dOut := false)
      (BitCodec.encode AuthResponse.noneResp) ws A.1.run R
      hD48 hw hnMin hnMax (Nat.zero_le _) (Nat.le_max_left _ _) le_rfl le_rfl hOK hDA
      ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩
      (by decide) (by simp [BitCodec.encode, enc, natToBits]) lawfulBitCodec_bool
      (lawful_authQuery S) (fun _ _ => rfl) (fun _ => ⟨AuthResponse.noneResp, rfl⟩)
      hWsIn hWsAOut hWsOut hWsOutDec (by rw [hWsGame]; rfl) (fun t => by rw [hWsGame]; exact (authQueryKind t).isLt)
      hAnsEq (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec hNEC) (by decide) hMode hCapMap
      (by simp [modeCapTotal, linkCaps]; omega) hA (by rwa [hWsGame]) A.2 hRed
  refine ⟨g, hTarget,
    by rw [isQueryBoundP_routeUnifAssoc (p := Sum.isRight)]
       exact isQueryBoundP_mono_pred _ (fun t ht => by rcases t with _ | (_ | _) <;> simp [assocDom, liftPred, clsPredTwoSum] at ht ⊢; rfl) (hQB () 1 (by simp [modeNumClasses])),
    by rw [isQueryBoundP_routeUnifAssoc (p := isPrimQuery)]
       exact isQueryBoundP_mono_pred _ (fun t ht => by rcases t with _ | (_ | _) <;> simp [assocDom, liftPred, clsPredTwoSum, isPrimQuery] at ht ⊢; rfl) (hQB () 0 (by simp [modeNumClasses])),
    fun {St} Inv s₀ hs₀ implC hC hPrim d => ?_⟩
  have hHonChal : ∀ s, Inv s → ∀ (q : (primSpec + C).Domain) out,
      out ∈ support ((((QueryImpl.mk (spec := primSpec) fun q₁ => ((primBaseImpl P).liftTarget (StateT St ProbComp)) (.inr q₁)) + implC) q).run s) →
      (ansH q out.1 ∧ ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) q out.1) ∧ Inv out.2 := by
    intro s hs q out hout
    rcases q with q₁ | q₂
    · obtain ⟨ha, hsEq⟩ := primBaseImpl_liftTarget_inr_mem hout; rw [hsEq]
      exact ⟨⟨hPrim q₁ out.1 ha, (shortAnsAt_sum_inl_iff primSpec C _ _ q₁ out.1).2 (primImpl_shortAnsAt hP hSpqr q₁ out.1 ha)⟩, hs⟩
    · obtain ⟨hE, hSh, hs'⟩ := hC s hs q₂ out hout
      exact ⟨⟨hE, (shortAnsAt_sum_inr_iff primSpec C _ _ q₂ out.1).2 hSh⟩, hs'⟩
  dsimp only [OracleRAMTransducer.eval]
  rw [hWsBr, unifAssocBridge_toQueryImpl, capQ_simulateQ_routeUnifAssoc,
      simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
  rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run P)
    (fun s hs q out hout => ⟨(hHonChal s hs q out hout).1.2, (hHonChal s hs q out hout).2⟩) _
    (fun j => by
      have hQ0 := hRed.res.queryCaps () trivial (by rw [hWsIn]; exact Nat.zero_le _) A.1.run (by rwa [hWsGame]) A.2 j
      rw [hAnsEq] at hQ0
      refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      fin_cases j
      · rcases t with _ | (q₁ | q₂)
        · simp [assocDom] at ht
        · simp [assocDom] at ht
        · exact (hPredMap.2 (.inr q₂)).symm.trans rfl
      · rcases t with _ | (q₁ | q₂)
        · simp [assocDom, isPrimQuery] at ht
        · exact (hPredMap.1 (.inl q₁)).symm.trans rfl
        · simp [assocDom, isPrimQuery] at ht) s₀ hs₀]
  exact simulateQ_stateful_eq_of_honest (primBaseImpl_liftTarget_inl_run P) hHonChal
    (hObsH () (by rfl) trivial).symm s₀ hs₀

/-- **`AuthTransducerLinks.mk_link` (unconditional, `std3` axioms, for `D_red ≤ 2 ^ 48`).** -/
theorem auth_mk_link {S : Setup} {D_red : ℕ} (hD48 : D_red ≤ 2 ^ 48) :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_mk : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            pqChalAnsBudget UnitInHonest MkAnsHonest mkChalPreds
            ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S)) R_mk
            (AuthAdvOK S b) →
          let mk := mkAdvOf w R_mk (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
            (primQueryBudget S b)
          mk.Bounded →
          ∃ mkNat : PrfMsgKeysAdv,
            (mkNat.Bounded ∧ mkNat.q_prf ≤ S.N_recv_tot + 1 ∧
              mkNat.q_prim ≤ primQueryBudget S b) ∧
            PrfMsgKeysNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
              (pqxdhDescH D_red D_A) mkNat ∧
            PrfMsgKeys P mk ≤ PrfMsgKeys P mkNat := by
  intro _ _ P hP hSpqr b w n T_A D_A nIO hw hn hnMax hOK hDA A hA R_mk hRed _ _
  obtain ⟨g, hTarget, hQB1, hQB0, hSim⟩ :=
    auth_twoSum_prf_link_core hD48 hP hSpqr hw hn hnMax hOK hDA A hA rfl rfl rfl rfl rfl rfl
      pqChalAnsBudget_eq_prfMsgKeys shortAnsNonemptyAt_prfMsgKeys
      ⟨fun q => by rcases q with _ | _ <;> rfl, fun q => by rcases q with _ | _ <;> rfl⟩ hRed
  let mkNat : PrfMsgKeysAdv :=
    { run := simulateQ (routeUnifAssoc primSpec prfMsgKeysSpec) (g ()),
      q_prf := S.N_recv_tot + 1, q_prim := primQueryBudget S b }
  refine ⟨mkNat, ⟨⟨hQB1, hQB0⟩, le_rfl, le_rfl⟩, ⟨g, hTarget, rfl⟩, ?_⟩
  suffices hExp : prfMsgKeysExp P (mkAdvOf w R_mk (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)) = prfMsgKeysExp P mkNat by
    unfold PrfMsgKeys; rw [hExp]
  unfold prfMsgKeysExp
  refine OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun mkSeed _ => congrArg (· >>= _) ?_
  exact hSim MkCacheExact [] (fun _ h => by simp at h) _
    (prfMsgKeys_honest_and_shortAnsAt hP bBit mkSeed) (fun _ _ ha => ⟨P, hP, hSpqr, ha⟩) _

/-- **`AuthTransducerLinks.int_link` (unconditional, `std3` axioms, for `D_red ≤ 2 ^ 48`).** -/
theorem auth_int_link {S : Setup} {D_red : ℕ} (hD48 : D_red ≤ 2 ^ 48) :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_int : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            pqChalAnsBudget UnitInHonest IntAnsHonest intChalPreds
            ![S.N_recv_tot + 1, primQueryBudget S b] (intWire (authGame S)) R_int
            (AuthAdvOK S b) →
          let int := intAdvOf w R_int (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
            (primQueryBudget S b)
          int.Bounded →
          ∃ hmNat : PrfHmacAdv,
            (hmNat.Bounded ∧ hmNat.q_prf ≤ S.N_recv_tot + 1 ∧
              hmNat.q_prim ≤ primQueryBudget S b) ∧
            PrfHmacNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
              (pqxdhDescH D_red D_A) hmNat ∧
            PrfHmac P int ≤ PrfHmac P hmNat := by
  intro _ _ P hP hSpqr b w n T_A D_A nIO hw hn hnMax hOK hDA A hA R_int hRed _ _
  obtain ⟨g, hTarget, hQB1, hQB0, hSim⟩ :=
    auth_twoSum_prf_link_core hD48 hP hSpqr hw hn hnMax hOK hDA A hA rfl rfl rfl rfl rfl rfl
      pqChalAnsBudget_eq_prfHmac shortAnsNonemptyAt_prfHmac
      ⟨fun q => by rcases q with _ | _ <;> rfl, fun q => by rcases q with _ | _ <;> rfl⟩ hRed
  let hmNat : PrfHmacAdv :=
    { run := simulateQ (routeUnifAssoc primSpec prfHmacSpec) (g ()),
      q_prf := S.N_recv_tot + 1, q_prim := primQueryBudget S b }
  refine ⟨hmNat, ⟨⟨hQB1, hQB0⟩, le_rfl, le_rfl⟩, ⟨g, hTarget, rfl⟩, ?_⟩
  suffices hExp : prfHmacExp P (intAdvOf w R_int (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)) = prfHmacExp P hmNat by
    unfold PrfHmac; rw [hExp]
  unfold prfHmacExp
  refine OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun kKey _ => congrArg (· >>= _) ?_
  exact hSim HmacCacheExact [] (fun _ h => by simp at h) _
    (prfHmac_honest_and_shortAnsAt P bBit kKey) (fun _ _ ha => ⟨P, hP, hSpqr, ha⟩) _

/-- **Complete `KeyIndTransducerLinks S keyIndAdviceBudget` (`2 ^ 42`) from `Link2ExecSound S`.** -/
theorem keyIndTransducerLinks_of_exec {S : Setup} (hExec : Link2ExecSound S) :
    KeyIndTransducerLinks S keyIndAdviceBudget :=
  ⟨keyInd_sig_link (by decide), keyInd_gdh_link (by decide),
    keyInd_shcr_link_of_exec hExec (by decide)⟩

/-- **Complete `AuthTransducerLinks S authAdviceBudget` (`2 ^ 45`) from `Link2ExecSound S`.** -/
theorem authTransducerLinks_of_exec {S : Setup} (hExec : Link2ExecSound S) :
    AuthTransducerLinks S authAdviceBudget :=
  ⟨auth_sig_link (by decide), auth_shcr_link_of_exec hExec (by decide),
    auth_gdh_link (by decide), auth_ck_link (by decide), auth_mk_link (by decide),
    auth_cpa_link_of_exec hExec (by decide), auth_int_link (by decide)⟩

end Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
