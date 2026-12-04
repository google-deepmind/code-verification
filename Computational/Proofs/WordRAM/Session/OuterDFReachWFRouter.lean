/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import exports RouterStInv over routerStTy and routerQueryMacro_step_raw
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.Fig8Atomic

/-!
# `BitCodec`-Free Session-State & Wire-Ciphertext Step Bounds for `dslRouterImpl` (`OuterDFReachWFRouter`)

**Not trusted.** Isolates all `dslRouterImpl` / `routerQueryMacro` hybrid and slot session step
invariants (`WireCtBounded`, `HybStInv`, `RouterStInv`, `RouterRawAns`) without `WordRAM` or
`BitCodec` imports so typeclass resolution and `Comp.eval` reductions stay instantaneous.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface
  UniformSamplerTag AtomicBaseUnif OTCCATag FSAEADTag
  atomicSig atomicFsOps atomicFig8Ops atomicBaseSamplers
  coinOnlyBaseIface slotOtccaTargetIface fsaeadHeaderIface
  BV256 PlainT fig8PubAdT lpubT wireSaltCtT lctT slotAdT
  fsSendStT fsRecvStT fsRrT
  lpubV lpubOfV lctOfV wireSaltCtV wireSaltCtOfV fig8PubAdV fig8PubAdOfV slotAdOfV
  fsSendStOfV fsRrDec iterM)
open CryptoGames (Party AEADScheme)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.FSAEAD (ReceiveResult)
open CryptoGames.SM.Construction (Header)
open CryptoGames.LibsignalAead (libsignalWireAead wireEncode)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart
  dummyKey lHeader lWire lAeadK lPubOf lChainPRG lAeadR lIdeal)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessage
  serializeContent signalWireCodec maxForwardJumps)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.E2E (Bytes)

namespace Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec
  serializeContent_clampedProtoSignalCodec aesCbcEncrypt_eq_cbcPkcs7
  lHeaderExpr_eval lPubOfExpr lPubOfExpr_eval
  aeadKEncExpr aeadKEncExpr_eval aeadREncExpr
  signalEncodeSerOnlyExpr signalEncodeSerOnlyExpr_eval
  sampleIdealComp exprWkTop1_eval)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle mapPureCtx mapPureVar
  compilePureExpr compilePureComp lpubOfV_lpubV wireSaltCtV_wireSaltCtOfV
  aesCbcEncrypt_length_eq signalMsgNew_serialized_length_le
  compWkTop1 compWkTop1_eval)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (prgZeroMacroBundle
  multiMacroBundle slotSwMacroBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (
  renEmpty renId1 renId2 renSwap2 renUnit2 envSwapFst2
  exprWk1 exprWk1_eval evalEnvMap substQueryComp_eval stateT_run_lift
  liftFsExpr liftFsExpr_eval liftBaseSamp liftBaseSamp_eval liftFsCoinComp liftFsCoinComp_eval
  liftFsSlotComp liftNoQuerySlotComp
  hybSessStTy saltSlotStAtomTy initHybSessStExpr emptySaltSlotAtomExpr
  realTrStep realChStep realCsStep realCrStep realDlStep realIjStep
  slotOtccaImpl slotSessStTy liftSlotHybStep
  slotTrStep slotChStep slotCsStep slotCrStep slotDlStep slotIjStep
  routerStTy initRouterStExpr ensureSessInit initRealSessComp initSlotSessComp
  mapRrWithPubExpr runLazyPubSess toFsTag routerQueryMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval (FsPubSpec)

/-! ## 1. Wire-Ciphertext Length Bounds & Hybrid Session Invariant -/

/-- Serialized wire byte-length bound produced by `AtomicSymOp.signalMsgEncode`. -/
def WireCtBounded {ℓ : ℕ} {Pt : Type}
    (cV : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  cV.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24)

theorem wireSaltCtOfV_ser_len {ℓ : ℕ} {Pt : Type}
    {cV : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote} (h : WireCtBounded cV) :
    (wireSaltCtOfV (ℓ := ℓ) (Pt := Pt) cV).1.1.length ≤ 32 * (2 * (ℓ / 32) + 24) := by
  rcases cV with ⟨⟨ser, _⟩, _⟩
  exact h

@[simp] private theorem get_cons_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get Var.zero = x := rfl

@[simp] private theorem get_cons_succ {S : Sig} {Γ : List (Ty S)} {t u : Ty S}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (Var.succ v) = ρ.get v := rfl

local macro "simp_env" : tactic =>
  `(tactic| dsimp only [get_cons_zero, get_cons_succ])

local macro "simp_env_at " h:ident : tactic =>
  `(tactic| dsimp only [get_cons_zero, get_cons_succ] at $h:ident)

private theorem mem_support_eval_of_env_eq {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec.{0, 0} ι} {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}
    {c : Comp O I Γ t} {ρ₁ ρ₂ : Env Γ} {out : t.denote} (hρ : ρ₁ = ρ₂) (h : out ∈ support (c.eval ρ₁)) :
    out ∈ support (c.eval ρ₂) :=
  hρ ▸ h

private theorem eq_pair_fst {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β} (h : (a₁, b₁) = (a₂, b₂)) : a₁ = a₂ :=
  congrArg Prod.fst h

private theorem eq_pair_snd {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β} (h : (a₁, b₁) = (a₂, b₂)) : b₁ = b₂ :=
  congrArg Prod.snd h

private theorem mem_support_sim_eval_of_env_eq {S : Sig} {O : Ops S} {ι₁ ι₂ σ : Type}
    {T₁ : OracleSpec.{0, 0} ι₁} {T₂ : OracleSpec.{0, 0} ι₂} {I : Iface S T₁}
    (impl : QueryImpl T₁ (StateT σ (OracleComp T₂)))
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {ρ₁ ρ₂ : Env Γ} {tbl : σ} {out : t.denote × σ}
    (hρ : ρ₁ = ρ₂) (h : out ∈ support ((simulateQ impl (c.eval ρ₁)).run tbl)) :
    out ∈ support ((simulateQ impl (c.eval ρ₂)).run tbl) :=
  hρ ▸ h

private theorem mem_support_of_simulateQ_run {ι₁ ι₂ σ α : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂}
    (impl : QueryImpl spec₁ (StateT σ (OracleComp spec₂))) (oa : OracleComp spec₁ α) :
    ∀ (s : σ) {p : α × σ}, p ∈ support ((simulateQ impl oa).run s) → p.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp ⊢
    subst hp; rfl
  | query_bind q k ih =>
    intro s p hp
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, mem_support_bind_iff] at hp ⊢
    obtain ⟨z, _, hp'⟩ := hp
    exact ⟨z.1, mem_support_query q z.1, ih z.1 z.2 hp'⟩

private theorem serializeContent_clamped_len_le {ℓ : ℕ} (C : Crypto)
    (v : BitVec 8) (rk : PublicKey) (ctr pctr : BitVec 32) (ct pq : Bytes) (addrs : Option Bytes)
    (hct : ct.length ≤ 32 * (ℓ / 32 + 2)) :
    (serializeContent clampedProtoSignalCodec v rk ctr pctr ct pq addrs).length ≤ 32 * (2 * (ℓ / 32) + 24) := by
  rw [serializeContent_clampedProtoSignalCodec]
  have hpq : (pq.take 96).length ≤ 96 := List.length_take_le 96 pq
  have haddr : ∀ a ∈ addrs.map (·.take 128), a.length ≤ 128 := by
    cases addrs with
    | none => intro a ha; cases ha
    | some b =>
      intro a ha
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at ha
      subst ha; exact List.length_take_le 128 b
  have hnew := signalMsgNew_serialized_length_le C.F v 0#256 (addrs.map (·.take 128))
    rk ctr pctr ct ⟨dummyKey⟩ ⟨dummyKey⟩ (pq.take 96) hct hpq haddr
  dsimp only [SignalMessage.new] at hnew
  rw [List.length_append] at hnew
  omega

private theorem aeadKEncExpr_wireCtBounded (ℓ : ℕ) (Pt : Type) (C : Crypto)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (arg : (Ty.prod ReductionDsl.derivedMsgKeysT
      (Ty.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) :
    WireCtBounded ((aeadKEncExpr ℓ Pt C encT idOf).eval (.cons arg .nil)) := by
  rcases arg with ⟨⟨⟨ck, iv⟩, macKey⟩, adV, m⟩
  rw [aeadKEncExpr_eval]
  dsimp only [WireCtBounded, ReductionDsl.wireSaltCtV, lAeadK, lWire, libsignalWireAead,
    wireEncode, signalWireCodec, lHeader]
  have hct : (((CryptoGames.CBC.cbcPkcs7EncryptOnly C.E ℓ).enc (ck, iv) m).toList.flatMap
      CryptoGames.CBC.blockToBytesLE).length ≤ 32 * (ℓ / 32 + 2) := by
    rw [← aesCbcEncrypt_eq_cbcPkcs7, aesCbcEncrypt_length_eq]
    omega
  exact serializeContent_clamped_len_le C _ _ _ _ _ _ _ hct

private theorem aeadREncExpr_wireCtBounded (ℓ : ℕ) (Pt : Type) (C : Crypto)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (arg : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt))
      (Ty.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) :
    WireCtBounded ((aeadREncExpr ℓ Pt C encT idOf).eval (.cons arg .nil)) := by
  dsimp only [aeadREncExpr, Expr.eval]
  rw [exprWkTop1_eval]
  exact aeadKEncExpr_wireCtBounded ℓ Pt C encT idOf _

private theorem iterM_append16_len_le {ι : Type} {T : OracleSpec.{0, 0} ι} {f : Bytes → OracleComp T Bytes}
    (hf : ∀ acc z, z ∈ support (f acc) → z.length ≤ acc.length + 16) : ∀ (k : ℕ) (acc : Bytes) {z : Bytes},
      z ∈ support (iterM f k acc) → z.length ≤ acc.length + 16 * k
  | 0, acc, z, hz => by
    simp only [iterM, support_pure, Set.mem_singleton_iff] at hz
    subst hz; omega
  | k + 1, acc, z, hz => by
    simp only [iterM, mem_support_bind_iff] at hz
    obtain ⟨acc1, h1, h2⟩ := hz
    have hlen1 := hf acc acc1 h1
    have hlen2 := iterM_append16_len_le hf k acc1 h2
    omega

private theorem sampleIdealComp_wireCtBounded {ι : Type} {T : OracleSpec.{0, 0} ι}
    {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (adV : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote)
    {cV : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hcV : cV ∈ support ((sampleIdealComp ℓ Pt C encT sampU).eval (.cons adV .nil))) : WireCtBounded cV := by
  dsimp only [sampleIdealComp, Comp.eval] at hcV
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hcV
  obtain ⟨ctBody, hiter, tag, _, rfl⟩ := hcV
  have hInit : (Computational.Proofs.ReductionDsl.FsAtomicOps.opPure ℓ Pt C encT
      (.bytesLit 32 []) .unit).eval (Env.cons adV Env.nil) = ([] : Bytes) := rfl
  rw [hInit] at hiter
  have hStep : ∀ (acc z : Bytes), z ∈ support (((sampU .bv128).bind
        (.ret (Computational.Proofs.ReductionDsl.FsAtomicOps.opPure ℓ Pt C encT .bytesAppend16
          (.pair (.var (.succ .zero)) (Computational.Proofs.ReductionDsl.FsAtomicOps.opPure ℓ Pt C encT
              .bv128ToBytes16 (.var .zero)))))).eval (.cons acc (.cons adV .nil))) →
      z.length ≤ acc.length + 16 := by
    intro acc z hz
    dsimp only [Comp.eval] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨bv, _, rfl⟩ := hz
    change (acc ++ (ReductionDsl.toLEBytes 16 bv).take 16).length ≤ acc.length + 16
    rw [List.length_append]
    have h3 := List.length_take_le 16 (ReductionDsl.toLEBytes 16 bv)
    omega
  have hct0 := iterM_append16_len_le hStep (nBlocks ℓ) [] hiter
  have hct : ctBody.length ≤ 32 * (ℓ / 32 + 2) := by
    simp only [List.length_nil, zero_add] at hct0
    unfold nBlocks at hct0
    omega
  dsimp only [WireCtBounded, Expr.eval, Env.get]
  rw [exprWkTop1_eval, lHeaderExpr_eval]
  change ((signalEncodeSerOnlyExpr ℓ Pt C encT).eval (.cons (ReductionDsl.wireSignalHdrV
      (lHeader encT (slotAdOfV adV).1 (slotAdOfV adV).2.1 (slotAdOfV adV).2.2), ctBody) .nil)).length ≤
    32 * (2 * (ℓ / 32) + 24)
  rw [signalEncodeSerOnlyExpr_eval ℓ Pt C encT _ ctBody hct]
  rcases lHeader encT (slotAdOfV adV).1 (slotAdOfV adV).2.1 (slotAdOfV adV).2.2 with
    ⟨v, rk, ctr, pctr, pq, addrs⟩
  exact serializeContent_clamped_len_le C v rk ctr pctr ctBody pq addrs hct

/-- 3-field hybrid session state invariant after `u` queries: bounds `lastSentIdx`, `receiverIdx`,
and every true index in `skipped`. -/
def HybStInv {ℓ : ℕ} {Pt : Type} (u : ℕ) (hst : (hybSessStTy ℓ Pt).denote) : Prop :=
  hst.1.1.1.1.2 ≤ u ∧
  hst.1.1.1.2.2 ≤ u * (maxForwardJumps + 1) ∧
  (∀ idx, hst.1.2.2.2.2 idx = true → idx ≤ u * (maxForwardJumps + 1))

theorem HybStInv.mono {ℓ : ℕ} {Pt : Type} {u₁ u₂ : ℕ} {hst : (hybSessStTy ℓ Pt).denote}
    (hu : u₁ ≤ u₂) (h : HybStInv u₁ hst) : HybStInv u₂ hst :=
  ⟨le_trans h.1 hu, le_trans h.2.1 (Nat.mul_le_mul_right _ hu),
   fun idx hsk => le_trans (h.2.2 idx hsk) (Nat.mul_le_mul_right _ hu)⟩

private theorem renEmpty_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I [] t) (ρ : Env Γ) : (c.renameM renEmpty).eval ρ = c.eval .nil :=
  c.renameM_eval (fun _ v => nomatch v)

private theorem renId1_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {a : Ty S} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I [a] t) (x : a.denote) (ρ : Env Γ) :
    (c.renameM renId1).eval (.cons x ρ) = c.eval (.cons x .nil) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl)

private theorem renId2_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {a b : Ty S} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I [a, b] t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    (c.renameM renId2).eval (.cons x (.cons y ρ)) = c.eval (.cons x (.cons y .nil)) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)

private theorem renSwap2_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {a b : Ty S} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I [a, b] t) (x : b.denote) (y : a.denote) (ρ : Env Γ) :
    (c.renameM renSwap2).eval (.cons x (.cons y ρ)) = c.eval (.cons y (.cons x .nil)) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)

private theorem renUnit2_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {a b : Ty S} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I [.unit, a] t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    (c.renameM renUnit2).eval (.cons x (.cons y (.cons () ρ))) = c.eval (.cons () (.cons x .nil)) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)

private theorem support_fsaeadHeader_liftP {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (p : ProbComp α) : support ((fsaeadHeaderIface ℓ Pt).liftP p) = support p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind n k ih =>
    change support (((fsaeadHeaderIface ℓ Pt).fwdU n) >>= fun u => (fsaeadHeaderIface ℓ Pt).liftP (k u)) =
      support (query n >>= k)
    dsimp only [fsaeadHeaderIface]
    ext x
    simp only [mem_support_bind_iff]
    exact exists_congr fun u => and_congr_right fun _ => by rw [ih u]

private theorem support_liftFsCoinComp_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t) (ρ : Env Γ) :
    support ((liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c).eval ρ) =
      support (c.eval ρ) := by
  rw [liftFsCoinComp_eval (Dh := Dh) (encPt := encPt) (lam := lam) c ρ, support_fsaeadHeader_liftP]

private def hasNoQuery {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ => true
  | _, _, .bind c k => hasNoQuery c && hasNoQuery k
  | _, _, .ite _ c d => hasNoQuery c && hasNoQuery d
  | _, _, .caseOpt _ n s => hasNoQuery n && hasNoQuery s
  | _, _, .caseSum _ l r => hasNoQuery l && hasNoQuery r
  | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .iter _ _ body => hasNoQuery body
  | _, _, .findM _ _ p => hasNoQuery p
  | _, _, .anyM _ _ p => hasNoQuery p
  | _, _, .mapM _ _ f => hasNoQuery f
  | _, _, .consumeFirstM _ _ p _ => hasNoQuery p
  | _, _, .foldM _ _ _ f => hasNoQuery f

private def noQuerySlot {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t → Bool
  | _, _, .ret _ => true
  | _, _, .bind c k => noQuerySlot c && noQuerySlot k
  | _, _, .ite _ c d => noQuerySlot c && noQuerySlot d
  | _, _, .caseOpt _ n s => noQuerySlot n && noQuerySlot s
  | _, _, .caseSum _ l r => noQuerySlot l && noQuerySlot r
  | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .iter _ _ body => noQuerySlot body
  | _, _, .findM _ _ p => noQuerySlot p
  | _, _, .anyM _ _ p => noQuerySlot p
  | _, _, .mapM _ _ f => noQuerySlot f
  | _, _, .consumeFirstM _ _ p _ => noQuerySlot p
  | _, _, .foldM _ _ _ f => noQuerySlot f

private def retagSlotToHeader (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :
    QueryImpl (unifSpec + AEADScheme.otccaSpec (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt)
      (OracleComp (unifSpec + FsPubSpec ℓ Pt))
  | .inl n => (fsaeadHeaderIface ℓ Pt).fwdU n
  | .inr (.inl _) => pure none
  | .inr (.inr _) => pure none


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem simulateQ_retagSlotToHeader_liftP
 {α : Type} (p : ProbComp α) :
    simulateQ (retagSlotToHeader ℓ Pt) ((slotOtccaTargetIface ℓ Pt).liftP p) =
      (fsaeadHeaderIface ℓ Pt).liftP p := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n k ih =>
    simp only [Iface.liftP, simulateQ_bind, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact bind_congr ih

private theorem support_retagSlotToHeader_subset
 {α : Type}
 (oa : OracleComp (unifSpec + AEADScheme.otccaSpec (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt) α)
 (hq : oa.IsQueryBoundP (fun q => q.isRight = true) 0) :
    support (simulateQ (retagSlotToHeader ℓ Pt) oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro x hx; simpa using hx
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    rcases q with n | t
    · intro x hx
      simp only [simulateQ_bind, simulateQ_query, retagSlotToHeader,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hxu⟩ := hx
      exact ⟨u, mem_support_query (Sum.inl n) u, ih u (by simpa using hq.2 u) hxu⟩
    · exfalso
      rcases hq.1 with h1 | h2
      · simp at h1
      · omega

private theorem liftNoQuerySlotComp_eval_retag
 (dflt : Expr (aFig8Ops) [] (.opt wireSaltCtT))
 (dfltM : Expr (aFig8Ops) [] (.opt PlainT))
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
 (hno : noQuerySlot c = true) (ρ : Env Γ) :
    (liftNoQuerySlotComp dflt dfltM c).eval ρ = simulateQ (retagSlotToHeader ℓ Pt) (c.eval ρ) := by
  have hIter : ∀ {α} (f : α → OracleComp _ α) n a, simulateQ (retagSlotToHeader ℓ Pt) (iterM f n a) =
        iterM (fun x => simulateQ (retagSlotToHeader ℓ Pt) (f x)) n a := by
    intro α f n; induction n with
    | zero => intro _; simp [iterM]
    | succ n ih => intro a; simp only [iterM, simulateQ_bind]; exact bind_congr ih
  have hFind : ∀ {α} (p : α → OracleComp _ Bool) xs,
      simulateQ (retagSlotToHeader ℓ Pt) (ReductionDsl.findML p xs) =
        ReductionDsl.findML (fun x => simulateQ (retagSlotToHeader ℓ Pt) (p x)) xs := by
    intro α p xs; induction xs with
    | nil => simp [ReductionDsl.findML]
    | cons x xs ih =>
      simp only [ReductionDsl.findML, simulateQ_bind]
      exact bind_congr fun b => by cases b <;> simp [ih]
  have hAny : ∀ {α} (p : α → OracleComp _ Bool) xs, simulateQ (retagSlotToHeader ℓ Pt) (ReductionDsl.anyML p xs) =
        ReductionDsl.anyML (fun x => simulateQ (retagSlotToHeader ℓ Pt) (p x)) xs := by
    intro α p xs; induction xs with
    | nil => simp [ReductionDsl.anyML]
    | cons x xs ih =>
      simp only [ReductionDsl.anyML, simulateQ_bind]
      exact bind_congr fun b => by cases b <;> simp [ih]
  have hMap : ∀ {α β} (f : α → OracleComp _ β) xs, simulateQ (retagSlotToHeader ℓ Pt) (ReductionDsl.mapML f xs) =
        ReductionDsl.mapML (fun x => simulateQ (retagSlotToHeader ℓ Pt) (f x)) xs := by
    intro α β f xs; induction xs with
    | nil => simp [ReductionDsl.mapML]
    | cons x xs ih =>
      simp only [ReductionDsl.mapML, simulateQ_bind]
      exact bind_congr fun y => by simp [ih]
  have hConsume : ∀ {α} (p : α → OracleComp _ Bool) mk xs,
      simulateQ (retagSlotToHeader ℓ Pt) (ReductionDsl.consumeFirstML p mk xs) =
        ReductionDsl.consumeFirstML (fun x => simulateQ (retagSlotToHeader ℓ Pt) (p x)) mk xs := by
    intro α p mk xs; induction xs with
    | nil => simp [ReductionDsl.consumeFirstML]
    | cons x xs ih =>
      simp only [ReductionDsl.consumeFirstML, simulateQ_bind]
      exact bind_congr fun b => by cases b <;> simp [ih]
  have hFold : ∀ {α β} (f : α → β → OracleComp _ β) xs b,
      simulateQ (retagSlotToHeader ℓ Pt) (ReductionDsl.foldML f b xs) =
        ReductionDsl.foldML (fun x acc => simulateQ (retagSlotToHeader ℓ Pt) (f x acc)) b xs := by
    intro α β f xs; induction xs with
    | nil => intro _; simp [ReductionDsl.foldML]
    | cons x xs ih => intro b; simp only [ReductionDsl.foldML, simulateQ_bind]; exact bind_congr ih
  induction c with
  | ret e =>
    simp only [liftNoQuerySlotComp, Comp.eval, simulateQ_pure]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
  | bind c k ihc ihk =>
    simp only [noQuerySlot, Bool.and_eq_true] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, simulateQ_bind, ihc hno.1 ρ]
    exact bind_congr fun x => ihk hno.2 _
  | ite b c d ihc ihd =>
    simp only [noQuerySlot, Bool.and_eq_true] at hno
    simp only [liftNoQuerySlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    cases b.eval ρ <;> simp [ihc hno.1, ihd hno.2]
  | caseOpt e n s ihn ihs =>
    simp only [noQuerySlot, Bool.and_eq_true] at hno
    simp only [liftNoQuerySlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    cases e.eval ρ <;> simp [ihn hno.1, ihs hno.2]
  | caseSum e l r ihl ihr =>
    simp only [noQuerySlot, Bool.and_eq_true] at hno
    simp only [liftNoQuerySlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    cases e.eval ρ <;> simp [ihl hno.1, ihr hno.2]
  | sample s e =>
    simp only [liftNoQuerySlotComp, liftBaseSamp_eval, Comp.eval, simulateQ_retagSlotToHeader_liftP]
  | query _ _ => simp [noQuerySlot] at hno
  | iter n e body ih =>
    simp only [noQuerySlot] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, hIter]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1; funext acc; exact ih hno _
  | findM K l p ih =>
    simp only [noQuerySlot] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, hFind]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1; funext x; exact ih hno _
  | anyM K l p ih =>
    simp only [noQuerySlot] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, hAny]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1; funext x; exact ih hno _
  | mapM K l f ih =>
    simp only [noQuerySlot] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, hMap]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1; funext x; exact ih hno _
  | consumeFirstM K l p mk ih =>
    simp only [noQuerySlot] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, hConsume]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1
    · funext x; exact ih hno _
    · funext x; exact liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam) mk _
  | foldM K l z f ih =>
    simp only [noQuerySlot] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, hFold]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam),
      liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1; funext x acc; exact ih hno _

private theorem liftFsSlotComp_eval_local
 {Γ : List (Ty (sSig))}
 {t : Ty (sSig)}
 (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) (ρ : Env Γ) :
    (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c).eval ρ = c.eval ρ := by
  induction c with
  | ret e =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
  | bind c k ihc ihk =>
    simp only [liftFsSlotComp, Comp.eval, ihc]
    exact bind_congr fun x => ihk _
  | ite b c d ihc ihd =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    cases b.eval ρ <;> simp [ihc, ihd]
  | caseOpt e n s ihn ihs =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    cases e.eval ρ <;> simp [ihn, ihs]
  | caseSum e l r ihl ihr =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    cases e.eval ρ <;> simp [ihl, ihr]
  | sample _ _ =>
    simp only [liftFsSlotComp, Comp.eval]
  | query _ _ =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
  | iter n e body ih =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1; funext acc; exact ih _
  | findM K l p ih =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1; funext x; exact ih _
  | anyM K l p ih =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1; funext x; exact ih _
  | mapM K l f ih =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1; funext x; exact ih _
  | consumeFirstM K l p mk ih =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1
    · funext x; exact ih _
    · funext x; exact liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam) mk _
  | foldM K l z f ih =>
    simp only [liftFsSlotComp, Comp.eval]
    rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam),
      liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
    congr 1; funext x acc; exact ih _

end AutoVars

private def qSlotRawLocal (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim : ℕ) : QueryImpl
      (unifSpec + AEADScheme.otccaSpec (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt)
      (StateT ((Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) (OracleComp (unifSpec + FsPubSpec ℓ Pt)))
  | .inl n => StateT.lift ((fsaeadHeaderIface ℓ Pt).fwdU n)
  | .inr (.inl (h, m)) => StateT.mk fun tbl =>
      Prod.map (Option.map (wireSaltCtOfV (ℓ := ℓ) (Pt := Pt))) id <$>
        (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim .enc).eval
          (.cons ((h.1, fig8PubAdV (ℓ := ℓ) (Pt := Pt) h.2), m) (.cons tbl .nil))
  | .inr (.inr (h, e)) => StateT.mk fun tbl =>
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim .dec).eval
        (.cons ((h.1, fig8PubAdV (ℓ := ℓ) (Pt := Pt) h.2), wireSaltCtV (ℓ := ℓ) (Pt := Pt) e) (.cons tbl .nil))


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
  {idOf : Party → IdentityKey}

local notation "sSig" => atomicSig ℓ Pt

private theorem liftSlotHybStep_eval_local
 {qTy rTy : Ty (sSig)} (nf : Bool) (qSim : ℕ)
 (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
 [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt)))
 (qVal : qTy.denote) (hst : (hybSessStTy ℓ Pt).denote)
 (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) :
    (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c).eval
      (.cons qVal (.cons (hst, tbl) .nil)) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
          (c.eval (.cons qVal (.cons hst .nil)))).run tbl := by
  dsimp only [liftSlotHybStep, Comp.eval, Expr.eval, Env.get]
  have hSamp : ∀ (s : UniformSamplerTag AtomicBaseUnif) {Δ : List (Ty (sSig))}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((atomicBaseSamplers ℓ Pt).sDom s))
      (ρ : Env Δ) (r : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote),
      ((liftBaseSamp s e).eval ρ >>= fun x => pure (x, r)) =
        (simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
          ((slotOtccaTargetIface ℓ Pt).liftP ((atomicBaseSamplers ℓ Pt).samp s (e.eval ρ)))).run r := by
    intro s Δ e ρ r
    rw [liftBaseSamp_eval]
    generalize (atomicBaseSamplers ℓ Pt).samp s (e.eval ρ) = p
    induction p using OracleComp.inductionOn with
    | pure a =>
      simp only [Iface.liftP, simulateQ_pure, StateT.run_pure, pure_bind]
    | query_bind n k ih =>
      dsimp only [Iface.liftP]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      have h0 : (simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
          ((slotOtccaTargetIface ℓ Pt).fwdU n)).run r =
          ((fsaeadHeaderIface ℓ Pt).fwdU n >>= fun u => pure (u, r)) := by
        dsimp only [slotOtccaTargetIface, qSlotRawLocal]
        erw [simulateQ_query]
        exact stateT_run_lift ((fsaeadHeaderIface ℓ Pt).fwdU n) r
      rw [h0]
      simp only [bind_assoc, pure_bind]
      exact bind_congr ih
  have hQuery : ∀ (g : OTCCATag) (x : ((slotOtccaTargetIface ℓ Pt).dom g).denote)
      (r : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote),
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim g).eval (.cons x (.cons r .nil)) =
        ((slotOtccaTargetIface ℓ Pt).dec g x <$> qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim
            ((slotOtccaTargetIface ℓ Pt).enc g x)).run r := by
    intro g x r
    cases g with
    | enc =>
      rcases x with ⟨⟨i, adV⟩, m⟩
      dsimp only [slotOtccaTargetIface, qSlotRawLocal, slotAdOfV]
      rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.fig8PubAdV_fig8PubAdOfV,
        StateT.run_map, StateT.run_mk, Functor.map_map]
      symm
      calc _ = id <$> _ := by
            congr 1; funext ⟨optC, r'⟩
            cases optC <;> simp [Prod.map, wireSaltCtV_wireSaltCtOfV]
        _ = _ := id_map _
    | dec =>
      rcases x with ⟨⟨i, adV⟩, cV⟩
      dsimp only [slotOtccaTargetIface, qSlotRawLocal, slotAdOfV]
      rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.fig8PubAdV_fig8PubAdOfV,
        wireSaltCtV_wireSaltCtOfV, StateT.run_map, StateT.run_mk]
      symm
      calc _ = id <$> _ := by congr 1
        _ = _ := id_map _
  rw [substQueryComp_eval (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => liftBaseSamp s e) (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
    (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
    hSamp hQuery envSwapFst2 (.snd (.var (.succ .zero))) (liftFsSlotComp c)
    (.cons qVal (.cons (hst, tbl) .nil))]
  simp only [evalEnvMap, envSwapFst2, Expr.eval, Env.get, liftFsSlotComp_eval_local,
    map_eq_bind_pure_comp, Function.comp_def]

private theorem mem_support_liftSlotHybStep_local
 {qTy rTy : Ty (sSig)} (nf : Bool) (qSim : ℕ)
 (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
 [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt)))
 (qVal : qTy.denote) (hst : (hybSessStTy ℓ Pt).denote)
 (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
 {out : rTy.denote × (slotSessStTy ℓ Pt).denote}
 (hout : out ∈ support ((liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c).eval
 (.cons qVal (.cons (hst, tbl) .nil)))) :
    ∃ z ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
        (c.eval (.cons qVal (.cons hst .nil)))).run tbl),
      out = (z.1.1, (z.1.2, z.2)) := by
  rw [liftSlotHybStep_eval_local (Dh := Dh) (encPt := encPt) (idOf := idOf) (lam := lam)
    nf qSim c qVal hst tbl, support_map, Set.mem_image] at hout
  obtain ⟨z, hz, rfl⟩ := hout
  exact ⟨z, hz, rfl⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem noQuerySlot_renameM
 {Γ Δ : List (Ty (sSig))} {t : Ty (sSig)}
 (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
 (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    noQuerySlot (Comp.renameM ξ c) = noQuerySlot c := by
  induction c generalizing Δ with
  | ret _ => rfl
  | bind c k ihc ihk => simp [Comp.renameM, noQuerySlot, ihc, ihk]
  | ite _ c d ihc ihd => simp [Comp.renameM, noQuerySlot, ihc, ihd]
  | caseOpt _ n s ihn ihs => simp [Comp.renameM, noQuerySlot, ihn, ihs]
  | caseSum _ l r ihl ihr => simp [Comp.renameM, noQuerySlot, ihl, ihr]
  | sample _ _ => rfl
  | query _ _ => rfl
  | iter _ _ body ih => simp [Comp.renameM, noQuerySlot, ih]
  | findM _ _ p ih => simp [Comp.renameM, noQuerySlot, ih]
  | anyM _ _ p ih => simp [Comp.renameM, noQuerySlot, ih]
  | mapM _ _ f ih => simp [Comp.renameM, noQuerySlot, ih]
  | consumeFirstM _ _ p _ ih => simp [Comp.renameM, noQuerySlot, ih]
  | foldM _ _ _ f ih => simp [Comp.renameM, noQuerySlot, ih]

end AutoVars

private theorem noQuerySlot_compilePureComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Γ t} (c : Comp _ _ Γ t) (hc : hasNoQuery c = true) :
    noQuerySlot (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) c) = true := by
  have hsamp : ∀ s, noQuerySlot ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) = true := by
    intro s; rcases s with ⟨⟩ | (_ | _ | (_ | _)) <;> rfl
  induction c with
  | ret _ => rfl
  | bind c k ihc ihk =>
    simp only [hasNoQuery, Bool.and_eq_true] at hc
    simp [compilePureComp, noQuerySlot, ihc hc.1, ihk hc.2]
  | ite _ c d ihc ihd | caseOpt _ c d ihc ihd | caseSum _ c d ihc ihd =>
    simp only [hasNoQuery, Bool.and_eq_true] at hc
    simp [compilePureComp, noQuerySlot, ihc hc.1, ihd hc.2]
  | sample s _ =>
    dsimp only [compilePureComp, compWkTop1, noQuerySlot]
    rw [Bool.true_and, noQuerySlot_renameM]
    exact hsamp s
  | query _ _ => simp [hasNoQuery] at hc
  | iter _ _ body ih =>
    simp only [hasNoQuery] at hc
    simp [compilePureComp, noQuerySlot, ih hc]
  | findM _ _ p ih | anyM _ _ p ih | mapM _ _ p ih | consumeFirstM _ _ p _ ih | foldM _ _ _ p ih =>
    simp only [hasNoQuery] at hc
    simp [compilePureComp, noQuerySlot, ih hc]

private theorem slotOtccaImpl_enc_wireCtBounded {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim : ℕ)
    (x : ((slotOtccaTargetIface ℓ Pt).dom .enc).denote) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
    {out : ((slotOtccaTargetIface ℓ Pt).cod .enc).denote × (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
      nf qSim .enc).eval (.cons x (.cons tbl .nil)))) :
    ∀ cV, out.1 = some cV → WireCtBounded cV := by
  dsimp only [slotOtccaImpl, Comp.eval, Expr.eval, Env.get] at hout
  have hren : ((liftNoQuerySlotComp (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) .none .none
        (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
            C clampedProtoSignalCodec ℓ encT idOf 1 1 false qSim))).renameM renId2).eval
        (Env.cons (t := saltSlotStAtomTy ℓ Pt) (tbl x.1.1) (Env.cons (t := (slotOtccaTargetIface ℓ Pt).dom .enc) x
            (Env.cons (t := .tbl (saltSlotStAtomTy ℓ Pt)) tbl .nil))) =
      (liftNoQuerySlotComp (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) .none .none
        (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
            C clampedProtoSignalCodec ℓ encT idOf 1 1 false qSim))).eval
        (.cons (tbl x.1.1) (.cons x .nil)) :=
    ReductionDsl.Comp.renameM_eval _ fun ⦃_⦄ v => by
      rcases v with _ | (_ | v)
      · rfl
      · rfl
      · exact nomatch v
  erw [pure_bind, hren] at hout
  let rawEnc := compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
    (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
      C clampedProtoSignalCodec ℓ encT idOf 1 1 false qSim)
  have hnoSlot : noQuerySlot rawEnc = true := noQuerySlot_compilePureComp C encT idOf _ rfl
  have hqb0 : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      noQuerySlot c = true → ∀ (ρ : Env Γ),
        (c.eval ρ).IsQueryBoundP (fun q => q.isRight = true) 0 := by
    intro Γ t c hc
    induction c with
    | ret _ => intro _; simp [Comp.eval]
    | bind c k ihc ihk =>
      simp only [noQuerySlot, Bool.and_eq_true] at hc
      intro ρ; dsimp only [Comp.eval]
      exact Nat.add_zero 0 ▸ isQueryBoundP_bind (ihc hc.1 ρ) (fun x _ => ihk hc.2 (.cons x ρ))
    | ite b _ _ ihc ihd =>
      simp only [noQuerySlot, Bool.and_eq_true] at hc
      intro ρ; dsimp only [Comp.eval]
      cases b.eval ρ <;> [exact ihd hc.2 ρ; exact ihc hc.1 ρ]
    | caseOpt e _ _ ihn ihs =>
      simp only [noQuerySlot, Bool.and_eq_true] at hc
      intro ρ; dsimp only [Comp.eval]
      cases e.eval ρ with | none => exact ihn hc.1 ρ | some v => exact ihs hc.2 (.cons v ρ)
    | caseSum e _ _ ihl ihr =>
      simp only [noQuerySlot, Bool.and_eq_true] at hc
      intro ρ; dsimp only [Comp.eval]
      cases e.eval ρ with | inl v => exact ihl hc.1 (.cons v ρ) | inr v => exact ihr hc.2 (.cons v ρ)
    | sample s e =>
      intro ρ
      have hp : ∀ {α : Type} (p : ProbComp α), ((slotOtccaTargetIface ℓ Pt).liftP p).IsQueryBoundP
            (fun q => q.isRight = true) 0 := by
        intro α p
        induction p using OracleComp.inductionOn with
        | pure _ => exact isQueryBoundP_pure _ _ _
        | query_bind n k ihp =>
          dsimp only [Iface.liftP, slotOtccaTargetIface] at ihp ⊢
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
          erw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp), ihp⟩
      exact hp ((atomicBaseSamplers ℓ Pt).samp s (e.eval ρ))
    | query _ _ => simp [noQuerySlot] at hc
    | iter n e body ih =>
      simp only [noQuerySlot] at hc
      intro ρ; dsimp only [Comp.eval]
      generalize e.eval ρ = acc
      induction n generalizing acc with
      | zero => simp [iterM]
      | succ m ihm =>
        dsimp only [iterM]
        exact Nat.add_zero 0 ▸ isQueryBoundP_bind (ih hc (.cons acc ρ)) (fun a _ => ihm a)
    | findM K l p ih =>
      simp only [noQuerySlot] at hc
      intro ρ; dsimp only [Comp.eval]
      generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [ReductionDsl.findML]
      | cons x xs ihxs =>
        dsimp only [ReductionDsl.findML]
        exact Nat.add_zero 0 ▸ isQueryBoundP_bind (ih hc (.cons x ρ))
          (fun b _ => by cases b <;> [exact ihxs; simp])
    | anyM K l p ih =>
      simp only [noQuerySlot] at hc
      intro ρ; dsimp only [Comp.eval]
      generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [ReductionDsl.anyML]
      | cons x xs ihxs =>
        dsimp only [ReductionDsl.anyML]
        exact Nat.add_zero 0 ▸ isQueryBoundP_bind (ih hc (.cons x ρ))
          (fun b _ => by cases b <;> [exact ihxs; simp])
    | mapM K l f ih =>
      simp only [noQuerySlot] at hc
      intro ρ; dsimp only [Comp.eval]
      generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [ReductionDsl.mapML]
      | cons x xs ihxs =>
        dsimp only [ReductionDsl.mapML]
        refine Nat.add_zero 0 ▸ isQueryBoundP_bind (ih hc (.cons x ρ)) (fun _ _ => ?_)
        exact Nat.add_zero 0 ▸ isQueryBoundP_bind ihxs (fun _ _ => by simp)
    | consumeFirstM K l p mk ih =>
      simp only [noQuerySlot] at hc
      intro ρ; dsimp only [Comp.eval]
      generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [ReductionDsl.consumeFirstML]
      | cons x xs ihxs =>
        dsimp only [ReductionDsl.consumeFirstML]
        refine Nat.add_zero 0 ▸ isQueryBoundP_bind (ih hc (.cons x ρ)) (fun b _ => ?_)
        cases b
        · exact Nat.add_zero 0 ▸ isQueryBoundP_bind ihxs (fun _ _ => by simp)
        · simp
    | foldM K l z f ih =>
      simp only [noQuerySlot] at hc
      intro ρ; dsimp only [Comp.eval]
      generalize (l.eval ρ).take K = xs, z.eval ρ = acc
      induction xs generalizing acc with
      | nil => simp [ReductionDsl.foldML]
      | cons x xs ihxs =>
        dsimp only [ReductionDsl.foldML]
        exact Nat.add_zero 0 ▸ isQueryBoundP_bind (ih hc (.cons x (.cons acc ρ))) (fun b _ => ihxs b)
  erw [liftNoQuerySlotComp_eval_retag _ _ rawEnc hnoSlot] at hout
  rw [mem_support_bind_iff] at hout
  obtain ⟨⟨optCt, st'⟩, hstep, hEqOut⟩ := hout
  erw [support_pure, Set.mem_singleton_iff] at hEqOut
  have hOut1 : out.1 = optCt := congrArg Prod.fst hEqOut
  rw [hOut1]; clear hEqOut hOut1
  have hstep' := support_retagSlotToHeader_subset _ (hqb0 rawEnc hnoSlot _) hstep
  dsimp only [rawEnc, CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC, compilePureComp, Comp.eval] at hstep'
  split_ifs at hstep'
  · erw [support_pure, Set.mem_singleton_iff] at hstep'
    injection hstep' with hNone _
    rw [hNone]
    intro _ h; cases h
  · erw [pure_bind, mem_support_bind_iff] at hstep'
    obtain ⟨_, _, hstep'⟩ := hstep'
    dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2] at hstep'
    simp_env_at hstep'
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep'
    erw [support_pure, Set.mem_singleton_iff] at hstep'
    injection hstep' with hSome _
    rw [hSome]
    intro cV hcV
    injection hcV with hcV; subst hcV
    dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.encKE, slotSwMacroBundle,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
      compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    erw [Expr.wkTop1_eval]
    exact aeadKEncExpr_wireCtBounded ℓ Pt C encT idOf _

/-- Any `qSlotRawLocal` step produces `WireCtBounded` ciphertexts on `.enc`. -/
private theorem qSlotRawLocal_enc_wireCtBounded {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim : ℕ)
    (iam : (ℕ × (Header Pt × LibsignalMsgPublicPart)) × Plain ℓ) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
    {out : Option LCt × (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote} (hout : out ∈ support
      ((qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim (.inr (.inl iam))).run tbl)) :
    ∀ ct, out.1 = some ct → WireCtBounded (ℓ := ℓ) (Pt := Pt) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) ct) := by
  rcases iam with ⟨h, m⟩
  dsimp only [qSlotRawLocal, StateT.run_mk] at hout
  rw [support_map, Set.mem_image] at hout
  obtain ⟨⟨optCv, tbl'⟩, hstep, rfl⟩ := hout
  have hB := slotOtccaImpl_enc_wireCtBounded C Dh encPt encT idOf lam nf qSim ((h.1, fig8PubAdV h.2), m) tbl hstep
  intro ct hct
  cases optCv with
  | none => cases hct
  | some cV =>
    simp only [Prod.map, Option.map_some, Option.some.injEq] at hct
    subst hct
    rw [wireSaltCtV_wireSaltCtOfV]
    exact hB cV rfl

private theorem simulateQ_qSlotRawLocal_enc_wireCtBounded {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim : ℕ)
    (x : ((slotOtccaTargetIface ℓ Pt).dom .enc).denote) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
    {out : ((slotOtccaTargetIface ℓ Pt).cod .enc).denote × (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      ((Comp.query (O := atomicFsOps ℓ Pt C encT) (I := slotOtccaTargetIface ℓ Pt)
        OTCCATag.enc (.var .zero)).eval (.cons x .nil))).run tbl)) :
    ∀ cV, out.1 = some cV → WireCtBounded cV := by
  change out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
    ((slotOtccaTargetIface ℓ Pt).dec .enc x <$> liftM ((unifSpec + AEADScheme.otccaSpec
        (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt).query
        ((slotOtccaTargetIface ℓ Pt).enc .enc x)))).run tbl) at hout
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map, Set.mem_image] at hout
  obtain ⟨⟨optCt, tbl'⟩, hraw, hEq⟩ := hout
  have hB := qSlotRawLocal_enc_wireCtBounded C Dh encPt encT idOf lam nf qSim (slotAdOfV x.1, x.2) tbl hraw
  intro cV hcV
  rcases optCt with _ | ct
  · rw [← hEq] at hcV; cases hcV
  · rw [← hEq] at hcV
    simp only [slotOtccaTargetIface, Option.map_some, Option.some.injEq] at hcV
    subst hcV
    exact hB ct rfl

attribute [local irreducible] qSlotRawLocal

private theorem initHybSessStExpr_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (b : Bool) : HybStInv 0
      ((initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam).eval (.cons (t := .bool) b .nil)) := by
  dsimp only [initHybSessStExpr]
  erw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
  refine ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ h => Bool.noConfusion h⟩

private theorem initRealSessComp_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) {hst : (hybSessStTy ℓ Pt).denote}
    (hhst : hst ∈ support ((initRealSessComp ℓ Pt C Dh encPt encT idOf lam).eval .nil)) : HybStInv 0 hst := by
  dsimp only [initRealSessComp, Comp.eval] at hhst
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hhst
  obtain ⟨b, _, rfl⟩ := hhst
  exact initHybSessStExpr_inv C Dh encPt encT idOf lam b

private theorem initSlotSessComp_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) {st : (slotSessStTy ℓ Pt).denote}
    (hst : st ∈ support ((initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)).eval .nil)) :
    HybStInv 0 st.1 := by
  dsimp only [initSlotSessComp, Comp.eval] at hst
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hst
  obtain ⟨b, _, rfl⟩ := hst
  exact initHybSessStExpr_inv C Dh encPt encT idOf lam b

/-- Parametric `iterM` bound for `prependNewSkippedBody`: every `true` entry in the output table
was either already `true` or strictly below `iV`. -/
private theorem iterM_skipped_inv {ι : Type} {T : OracleSpec.{0, 0} ι}
    {f : ℕ × (ℕ → Bool) → OracleComp T (ℕ × (ℕ → Bool))} (iV : ℕ)
    (hf : ∀ step out, out ∈ support (f step) → ∀ k, out.2 k = true → step.2 k = true ∨ k < iV) :
    ∀ (fuel : ℕ) (acc : ℕ × (ℕ → Bool)) {p : ℕ × (ℕ → Bool)},
      p ∈ support (iterM f fuel acc) →
      ∀ k, p.2 k = true → acc.2 k = true ∨ k < iV
  | 0, acc, p, hp, k, hk => by
    simp only [iterM, support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact Or.inl hk
  | fuel + 1, acc, p, hp, k, hk => by
    simp only [iterM, mem_support_bind_iff] at hp
    obtain ⟨acc1, h1, h2⟩ := hp
    rcases iterM_skipped_inv iV hf fuel acc1 h2 k hk with hOld | hLt
    · exact hf acc acc1 h1 k hOld
    · exact Or.inr hLt

private theorem iterM_skipped_slot_inv {ι₁ ι₂ σ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {T₂ : OracleSpec.{0, 0} ι₂}
    (impl : QueryImpl T₁ (StateT σ (OracleComp T₂))) {f : ℕ × (ℕ → Bool) → OracleComp T₁ (ℕ × (ℕ → Bool))} (iV : ℕ)
    (hf : ∀ step tbl0 out, out ∈ support ((simulateQ impl (f step)).run tbl0) →
      ∀ k, out.1.2 k = true → step.2 k = true ∨ k < iV) :
    ∀ (fuel : ℕ) (acc : ℕ × (ℕ → Bool)) (tbl0 : σ) {p : (ℕ × (ℕ → Bool)) × σ},
      p ∈ support ((simulateQ impl (iterM f fuel acc)).run tbl0) →
      ∀ k, p.1.2 k = true → acc.2 k = true ∨ k < iV
  | 0, acc, tbl0, p, hp, k, hk => by
    simp only [iterM, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact Or.inl hk
  | fuel + 1, acc, tbl0, p, hp, k, hk => by
    simp only [iterM, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨⟨acc1, tbl1⟩, h1, h2⟩ := hp
    rcases iterM_skipped_slot_inv impl iV hf fuel acc1 tbl1 h2 k hk with hOld | hLt
    · exact hf acc tbl0 (acc1, tbl1) h1 k hOld
    · exact Or.inr hLt

private abbrev fsCostedSig (ℓ : ℕ) (Pt : Type) : Sig :=
  CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt

private abbrev realHybI₀ (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface (fsCostedSig ℓ Pt)) (CryptoGames.OTCCA.Costed.idealSamplers
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)

private abbrev realHybI (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  (realHybI₀ ℓ Pt C encT).withSamp
    (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))

private abbrev slotHybI₀ (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  CryptoGames.OTCCA.Costed.otccaIface (S := fsCostedSig ℓ Pt)
    (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)
    (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1

private abbrev slotHybI (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  (slotHybI₀ ℓ Pt C encT).withSamp
    (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))

/-- Real-branch `encIdxBody` always outputs `WireCtBounded` ciphertexts. -/
private theorem realEncIdxBody_wireCtBounded {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (mSlot : ℕ)
    {Γ : List (Ty (fsCostedSig ℓ Pt))} (arg : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy)).denote)
    (ρ : Env (mapPureCtx (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    {cV : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (CryptoGames.FSAEAD.Costed.bt .ct)).denote}
    (hcV : cV ∈ support ((compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot
        (fun a => Comp.sample (I := realHybI ℓ Pt C encT) (Sum.inl (Sum.inr ())) a)
        (some (fun x => Comp.sample (I := realHybI ℓ Pt C encT)
          (Sum.inl (Sum.inr ())) (.fst x))))).eval (.cons arg ρ))) :
    WireCtBounded cV := by
  have hsIdeal : ∀ {Δ} (adV : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) (ρ' : Env Δ),
      cV ∈ support ((compWkTop1 (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt)
            (UniformSamplerTag.base b) .unit))).eval
        (.cons adV ρ')) → WireCtBounded cV := by
    intro Δ adV ρ' hmem
    rw [compWkTop1_eval] at hmem
    exact sampleIdealComp_wireCtBounded _ adV hmem
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.encIdxBody, compilePureComp, Comp.eval] at hcV
  split_ifs at hcV
  · erw [pure_bind] at hcV; exact hsIdeal _ _ hcV
  · erw [pure_bind] at hcV; exact hsIdeal _ _ hcV
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hsKeysT, compilePureExpr, mapPureVar, Expr.eval,
      Expr.v0, Expr.v1] at hcV
    simp_env_at hcV
    rcases hK : arg.2.2.2.1.2 (arg.1.1 - 1) with _ | kVal
    · rw [hK] at hcV; dsimp only at hcV; erw [pure_bind] at hcV; exact hsIdeal _ _ hcV
    · rw [hK] at hcV; dsimp only at hcV
      erw [support_pure, Set.mem_singleton_iff] at hcV
      rw [hcV]
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.aeadEncE,
        Computational.Proofs.ReductionDsl.FsAtomicBundles.hybOpMacro,
        prgZeroMacroBundle,
        compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1]
      erw [Expr.wkTop1_eval]
      exact aeadREncExpr_wireCtBounded ℓ Pt C encT idOf _

/-- Slot-branch `encIdxBody` always outputs `WireCtBounded` ciphertexts under `qSlotRawLocal`. -/
private theorem slotEncIdxBody_wireCtBounded {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim mSlot : ℕ)
    {Γ : List (Ty (fsCostedSig ℓ Pt))} (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy)).denote)
    (ρ : Env (mapPureCtx (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
    {out : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (CryptoGames.FSAEAD.Costed.bt .ct)).denote × (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot
          (fun a => Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) a)
          (some (fun iam => .bind
            (Comp.query (I := slotHybI ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
            (.caseOpt (.var .zero) (Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) (.fst (exprWk1 iam)))
              (.ret (.var .zero))))))).eval (.cons arg ρ))).run tbl)) :
    WireCtBounded out.1 := by
  have hsIdeal : ∀ {Δ} (adV : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) (ρ' : Env Δ)
      (tbl0 : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
      {o : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
        (CryptoGames.FSAEAD.Costed.bt .ct)).denote × (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote},
      o ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim) ((compWkTop1
          (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt)
              (UniformSamplerTag.base b) .unit))).eval
          (.cons adV ρ'))).run tbl0) → WireCtBounded o.1 := by
    intro Δ adV ρ' tbl0 o hmem
    rw [compWkTop1_eval] at hmem
    have h1 := mem_support_of_simulateQ_run (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim) _ tbl0 hmem
    exact sampleIdealComp_wireCtBounded _ adV h1
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.encIdxBody, compilePureComp, Comp.eval] at hout
  split_ifs at hout
  · erw [pure_bind] at hout; exact hsIdeal _ _ _ hout
  · rw [bind_assoc, pure_bind, compWkTop1_eval] at hout
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
    obtain ⟨⟨optCv, tbl1⟩, hq, hout⟩ := hout
    dsimp only [multiMacroBundle] at hq
    have hB := simulateQ_qSlotRawLocal_enc_wireCtBounded C Dh encPt encT idOf lam nf qSim _ tbl hq
    rcases optCv with _ | cV
    · dsimp only [compilePureExpr, mapPureVar, Expr.eval] at hout
      simp_env_at hout
      erw [pure_bind] at hout
      exact hsIdeal _ _ _ hout
    · dsimp only [compilePureExpr, mapPureVar, Expr.eval] at hout
      simp_env_at hout
      erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      exact hB cV rfl
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hsKeysT, compilePureExpr, mapPureVar, Expr.eval,
      Expr.v0, Expr.v1] at hout
    simp_env_at hout
    rcases hK : arg.2.2.2.1.2 (arg.1.1 - 1) with _ | kVal
    · rw [hK] at hout; dsimp only at hout
      erw [pure_bind] at hout
      exact hsIdeal _ _ tbl hout
    · rw [hK] at hout; dsimp only at hout
      erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [eq_pair_fst hout]
      change WireCtBounded (((aeadREncExpr ℓ Pt C encT idOf).wkTop1).eval (.cons _ _))
      erw [Expr.wkTop1_eval]
      exact aeadREncExpr_wireCtBounded ℓ Pt C encT idOf _

attribute [local irreducible] CryptoGames.FSAEAD.Thm5.Costed.encIdxBody

private theorem realPrependNewSkippedBody_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (fuel : ℕ) {Γ : List (Ty (fsCostedSig ℓ Pt))}
    (arg : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod .nat (.prod .nat (.tbl .bool)))).denote)
    (ρ : Env (mapPureCtx (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    {sk' : ℕ → Bool} (hsk' : sk' ∈ support ((compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 fuel)).eval
      (.cons arg ρ))) :
    ∀ k, sk' k = true → arg.2.2 k = true ∨ k < arg.2.1 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody,
    compilePureComp, Comp.eval, compilePureExpr, mapPureVar, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2] at hsk'
  simp_env_at hsk'
  rw [pure_bind, mem_support_bind_iff] at hsk'
  obtain ⟨p, hiter, hp⟩ := hsk'
  erw [support_pure, Set.mem_singleton_iff] at hp
  rw [hp]
  refine iterM_skipped_inv arg.2.1 (fun step out hout k hk => ?_) fuel (arg.1 + 1, arg.2.2) hiter
  erw [support_pure, Set.mem_singleton_iff] at hout
  rw [hout] at hk
  by_cases hlt : step.1 < arg.2.1
  · simp only [hlt, decide_true, ↓reduceIte] at hk
    by_cases hki : k = step.1
    · subst hki; exact Or.inr hlt
    · simp only [hki, ↓reduceIte] at hk; exact Or.inl hk
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hk
    exact Or.inl hk

private theorem slotPrependNewSkippedBody_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim fuel : ℕ)
    {Γ : List (Ty (fsCostedSig ℓ Pt))} (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod .nat (.prod .nat (.tbl .bool)))).denote)
    (ρ : Env (mapPureCtx (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) {out : (ℕ → Bool) × (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 fuel)).eval
        (.cons arg ρ))).run tbl)) :
    ∀ k, out.1 k = true → arg.2.2 k = true ∨ k < arg.2.1 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody,
    compilePureComp, Comp.eval, compilePureExpr, mapPureVar, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2] at hout
  simp_env_at hout
  rw [pure_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
  obtain ⟨⟨p, tbl1⟩, hiter, hp⟩ := hout
  erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
  have h1 : out.1 = p.2 := eq_pair_fst hp
  rw [h1]
  refine iterM_skipped_slot_inv (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
    arg.2.1 (fun step tbl0 o ho k hk => ?_) fuel (arg.1 + 1, arg.2.2) tbl hiter
  erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
  have ho1 := eq_pair_fst ho
  rw [ho1] at hk
  by_cases hlt : step.1 < arg.2.1
  · simp only [hlt, decide_true, ↓reduceIte] at hk
    by_cases hki : k = step.1
    · subst hki; exact Or.inr hlt
    · simp only [hki, ↓reduceIte] at hk; exact Or.inl hk
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hk
    exact Or.inl hk

attribute [local irreducible] CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody

/-- Real `genUpToC` preserves `(lastSentIdx, corrAt, recvIdx)` (`hst.1.1.1`) and `skipped`
(`hst.1.2.2.2.2`). -/
private theorem realGenUpTo_preserves {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (maxSkip jPos : ℕ)
    {Γ : List (Ty (fsCostedSig ℓ Pt))} (iE : Expr _ Γ .nat) (sE : Expr _ Γ CryptoGames.FSAEAD.Thm5.Costed.stTy)
    (ρ : Env (mapPureCtx (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    {hst' : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (CryptoGames.FSAEAD.Thm5.Costed.stTy
        (CK := BitVec 256) (MK := BitVec 256)
        (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))).denote}
    (hhst' : hst' ∈ support ((compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.FSAEAD.Thm5.Costed.genUpToC (I₀ := realHybI₀ ℓ Pt C encT)
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        maxSkip jPos iE sE)).eval ρ)) :
    let hst : (hybSessStTy ℓ Pt).denote :=
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) sE).eval ρ
    hst'.1.1 = hst.1.1 ∧ hst'.1.2.2.2 = hst.1.2.2.2 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.genUpToBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hhst'
  erw [pure_bind, pure_bind, mem_support_bind_iff] at hhst'
  obtain ⟨⟨kc', sl'⟩, _, hhst'⟩ := hhst'
  erw [support_pure, Set.mem_singleton_iff] at hhst'
  rw [hhst']
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.withKcE, CryptoGames.FSAEAD.Thm5.Costed.callE,
    compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
  simp_env
  exact ⟨rfl, rfl⟩

/-- Slot `genUpToBody` preserves `hst.1.1` and `hst.1.2.2.2`. -/
private theorem slotGenUpToBody_preserves {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim maxSkip jPos : ℕ)
    {Γ : List (Ty (fsCostedSig ℓ Pt))} (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod .nat CryptoGames.FSAEAD.Thm5.Costed.stTy)).denote)
    (ρ : Env (mapPureCtx (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
    {out : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (CryptoGames.FSAEAD.Thm5.Costed.stTy
        (CK := BitVec 256) (MK := BitVec 256)
        (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))).denote ×
      (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody
          (I₀ := slotHybI₀ ℓ Pt C encT)
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          maxSkip jPos)).eval (.cons arg ρ))).run tbl)) :
    out.1.1.1 = arg.2.1.1 ∧ out.1.1.2.2.2 = arg.2.1.2.2.2 := by
  have h1 := mem_support_of_simulateQ_run (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim) _ tbl hout
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.genUpToBody, compilePureComp, Comp.eval] at h1
  erw [pure_bind, mem_support_bind_iff] at h1
  obtain ⟨⟨kc', sl'⟩, _, hEq⟩ := h1
  erw [support_pure, Set.mem_singleton_iff] at hEq
  rw [hEq]
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.withKcE, CryptoGames.FSAEAD.Thm5.Costed.callE,
    compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
  simp_env
  exact ⟨rfl, rfl⟩

/-- Slot `genUpToC` preserves `hst.1.1` and `hst.1.2.2.2`. -/
private theorem slotGenUpTo_preserves {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim maxSkip jPos : ℕ)
    {Γ : List (Ty (fsCostedSig ℓ Pt))} (iE : Expr _ Γ .nat) (sE : Expr _ Γ CryptoGames.FSAEAD.Thm5.Costed.stTy)
    (ρ : Env (mapPureCtx (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
    {out : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (CryptoGames.FSAEAD.Thm5.Costed.stTy
        (CK := BitVec 256) (MK := BitVec 256)
        (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))).denote ×
      (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) (CryptoGames.FSAEAD.Thm5.Costed.genUpToC
          (I₀ := slotHybI₀ ℓ Pt C encT)
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          maxSkip jPos iE sE)).eval ρ)).run tbl)) :
    let hst : (hybSessStTy ℓ Pt).denote := (compilePureExpr (multiMacroBundle (Pt := Pt) C ℓ encT idOf) sE).eval ρ
    out.1.1.1 = hst.1.1 ∧ out.1.1.2.2.2 = hst.1.2.2.2 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.genUpToC,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  erw [pure_bind] at hout
  exact slotGenUpToBody_preserves (ℓ := ℓ) (Pt := Pt) C Dh encPt encT idOf lam nf qSim maxSkip jPos _ ρ tbl hout

attribute [local irreducible] CryptoGames.FSAEAD.Thm5.Costed.genUpToC

/-- Real `receiveBody` step bound under parametric `maxSkip`. -/
private theorem realReceiveBody_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (maxSkip jPos mSlot : ℕ) (la : Bool) (u : ℕ)
    {Γ : List (Ty (fsCostedSig ℓ Pt))} (arg : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
        CryptoGames.FSAEAD.Thm5.Costed.stTy)).denote)
    (ρ : Env (mapPureCtx (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    (hRi : arg.2.1.1.1.2.2 ≤ u * (maxSkip + 1)) (hSk : ∀ idx, arg.2.1.2.2.2.2 idx = true → idx ≤ u * (maxSkip + 1))
    {out : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg))) (CryptoGames.FSAEAD.Thm5.Costed.stTy
          (CK := BitVec 256) (MK := BitVec 256)
          (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)))).denote}
    (hout : out ∈ support ((compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := realHybI₀ ℓ Pt C encT)
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        maxSkip jPos mSlot la (some (fun _ => .ret .none)))).eval (.cons arg ρ))) :
    out.2.1.1.1.1.2 = arg.2.1.1.1.1.2 ∧
    out.2.1.1.1.2.2 = arg.2.1.1.1.2.2 ∧
    (∀ idx, out.2.1.2.2.2.2 idx = true → idx ≤ (u + 1) * (maxSkip + 1)) ∧
    (∀ i m, out.1 = some (i, m) → i ≤ (u + 1) * (maxSkip + 1)) := by
  rcases arg with ⟨⟨hint, ⟨adV, ⟨i, cV⟩⟩⟩, hst⟩
  change ℕ at i
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.receiveBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  have hSkCond : (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.FSAEAD.Thm5.Costed.skippedContainsE Expr.v0.snd.fst
        Expr.v0.fst.snd.snd.fst)).eval (Env.cons ((hint, adV, i, cV), hst) ρ) =
      hst.1.2.2.2.2 i := rfl
  rw [hSkCond] at hout
  by_cases hsk : hst.1.2.2.2.2 i = true
  · have hiLe : i ≤ (u + 1) * (maxSkip + 1) :=
      le_trans (hSk i hsk) (Nat.mul_le_mul_right _ (Nat.le_succ u))
    simp only [hsk, ↓reduceIte] at hout
    rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
    obtain ⟨optMsg, _, hout⟩ := hout
    dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0] at hout
    simp_env_at hout
    cases optMsg with
    | none =>
      try dsimp only at hout
      erw [support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1]
      simp_env
      exact ⟨rfl, rfl, fun idx h => le_trans (hSk idx h)
        (Nat.mul_le_mul_right _ (Nat.le_succ u)), fun _ _ h => by cases h⟩
    | some msg =>
      try dsimp only at hout
      erw [support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
      simp_env
      refine ⟨rfl, rfl, fun idx h => ?_, fun i' _ h => ?_⟩
      · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.skippedRemoveE, CryptoGames.FSAEAD.Thm5.Costed.callE,
          CryptoGames.FSAEAD.Thm5.Costed.skippedRemoveBody,
          CryptoGames.FSAEAD.Thm5.Costed.withSkippedE,
          compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2] at h
        simp_env_at h
        by_cases hidx : idx = i
        · subst hidx; simp at h
        · simp only [hidx, ↓reduceIte] at h
          exact le_trans (hSk idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))
      · injection h with hp; injection hp with hi' _; subst hi'; exact hiLe
  · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hout
    have hBadCond : (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.FSAEAD.Thm5.Costed.orE (Expr.v0.fst.snd.snd.fst.lt
            ((CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx Expr.v0.snd.fst).add (Expr.nat 1)))
          ((Expr.nat maxSkip).lt ((Expr.v0.fst.snd.snd.fst.sub
              (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx Expr.v0.snd.fst)).sub (Expr.nat 1))))).eval
        (Env.cons ((hint, adV, i, cV), hst) ρ) =
        (if decide (i < hst.1.1.1.2.2 + 1) = true then true else decide (maxSkip < i - hst.1.1.1.2.2 - 1)) := rfl
    rw [hBadCond] at hout
    by_cases hbad : (if decide (i < hst.1.1.1.2.2 + 1) = true then true
        else decide (maxSkip < i - hst.1.1.1.2.2 - 1)) = true
    · simp only [hbad, ↓reduceIte] at hout
      erw [support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0]
      simp_env
      exact ⟨rfl, rfl, fun idx h => le_trans (hSk idx h)
        (Nat.mul_le_mul_right _ (Nat.le_succ u)), fun _ _ h => by cases h⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hout
      have hiLe : i ≤ (u + 1) * (maxSkip + 1) := by
        have h1 : ¬ i < hst.1.1.1.2.2 + 1 := fun hc => hbad (by simp [hc])
        have h2 : ¬ maxSkip < i - hst.1.1.1.2.2 - 1 := fun hc => by simp [h1, hc] at hbad
        have hle2 : i - hst.1.1.1.2.2 - 1 ≤ maxSkip := Nat.not_lt.mp h2
        have hle3 : i ≤ (maxSkip + 1) + hst.1.1.1.2.2 := Nat.le_add_of_sub_le (Nat.le_add_of_sub_le hle2)
        calc i ≤ hst.1.1.1.2.2 + (maxSkip + 1) := Nat.add_comm _ _ ▸ hle3
          _ ≤ u * (maxSkip + 1) + 1 * (maxSkip + 1) := by rw [Nat.one_mul]; exact Nat.add_le_add_right hRi _
          _ = (u + 1) * (maxSkip + 1) := (Nat.add_mul u 1 _).symm
      split_ifs at hout
      · erw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout]
        dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0]
        simp_env
        exact ⟨rfl, rfl, fun idx h => le_trans (hSk idx h)
          (Nat.mul_le_mul_right _ (Nat.le_succ u)), fun _ _ h => by cases h⟩
      · rw [mem_support_bind_iff] at hout
        obtain ⟨hst', hgen, hout⟩ := hout
        obtain ⟨hh1, hh2⟩ := realGenUpTo_preserves C encT idOf maxSkip jPos _ _ _ hgen
        rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
        obtain ⟨optMsg, _, hout⟩ := hout
        dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0] at hout
        simp_env_at hout
        cases optMsg with
        | none =>
          try dsimp only at hout
          erw [support_pure, Set.mem_singleton_iff] at hout
          rw [hout]
          dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1]
          simp_env
          have hls : hst'.1.1.1.1.2 = hst.1.1.1.1.2 := congrArg (fun x => x.1.1.2) hh1
          have hri : hst'.1.1.1.2.2 = hst.1.1.1.2.2 := congrArg (fun x => x.1.2.2) hh1
          have hskEq : hst'.1.2.2.2.2 = hst.1.2.2.2.2 := congrArg Prod.snd hh2
          exact ⟨hls, hri, fun idx h => le_trans (hSk idx (hskEq ▸ h))
            (Nat.mul_le_mul_right _ (Nat.le_succ u)), fun _ _ h => by cases h⟩
        | some msg =>
          try dsimp only at hout
          rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
          obtain ⟨sk', hprep, hout⟩ := hout
          have hSkInv := realPrependNewSkippedBody_inv
            (Γ := CryptoGames.FSAEAD.Costed.bt .msg :: .opt (CryptoGames.FSAEAD.Costed.bt .msg) ::
              CryptoGames.FSAEAD.Thm5.Costed.stTy ::
              .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
                  (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
                CryptoGames.FSAEAD.Thm5.Costed.stTy :: Γ)
            C encT idOf maxSkip _ _ hprep
          erw [support_pure, Set.mem_singleton_iff] at hout
          have hOut1 := eq_pair_fst hout
          have hOutHs := eq_pair_fst (eq_pair_snd hout)
          have hOutLs : out.2.1.1.1.1.2 = hst'.1.1.1.1.2 :=
            congrArg (fun x => x.1.1.2) (eq_pair_fst hOutHs)
          have hOutRi : out.2.1.1.1.2.2 = hst'.1.1.1.2.2 :=
            congrArg (fun x => x.1.2.2) (eq_pair_fst hOutHs)
          have hOutSk : out.2.1.2.2.2.2 = sk' := eq_pair_snd (eq_pair_snd (eq_pair_snd (eq_pair_snd hOutHs)))
          have hls : hst'.1.1.1.1.2 = hst.1.1.1.1.2 := congrArg (fun x => x.1.1.2) hh1
          have hri : hst'.1.1.1.2.2 = hst.1.1.1.2.2 := congrArg (fun x => x.1.2.2) hh1
          have hskEq : hst'.1.2.2.2.2 = hst.1.2.2.2.2 := congrArg Prod.snd hh2
          rw [hOutLs, hOutRi, hOutSk, hls, hri]
          refine ⟨rfl, rfl, fun idx h => ?_, fun i' _ h => ?_⟩
          · rcases hSkInv idx h with hOld | hLt
            · change hst'.1.2.2.2.2 idx = true at hOld
              rw [hskEq] at hOld
              exact le_trans (hSk idx hOld) (Nat.mul_le_mul_right _ (Nat.le_succ u))
            · exact le_trans (Nat.le_of_lt hLt) hiLe
          · rw [hOut1] at h
            have hi' : i = i' := Option.some.inj h |> eq_pair_fst
            subst hi'; exact hiLe

/-- Slot `receiveBody` step bound under parametric `maxSkip` and `qSlotRawLocal`. -/
private theorem slotReceiveBody_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (nf : Bool) (qSim maxSkip N : ℕ) (la : Bool) (u : ℕ) {Γ : List (Ty (fsCostedSig ℓ Pt))}
    (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
        CryptoGames.FSAEAD.Thm5.Costed.stTy)).denote)
    (ρ : Env (mapPureCtx (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) (hRi : arg.2.1.1.1.2.2 ≤ u * (maxSkip + 1))
    (hSk : ∀ idx, arg.2.1.2.2.2.2 idx = true → idx ≤ u * (maxSkip + 1))
    {out : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg))) (CryptoGames.FSAEAD.Thm5.Costed.stTy
          (CK := BitVec 256) (MK := BitVec 256)
          (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)))).denote ×
      (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) (CryptoGames.FSAEAD.Thm5.Costed.receiveBody
          (I₀ := slotHybI₀ ℓ Pt C encT)
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          maxSkip N N la
          (some (fun iae => Comp.query (I := slotHybI ℓ Pt C encT)
            CryptoGames.OTCCA.Costed.OtccaTag.dec iae)))).eval (.cons arg ρ))).run tbl)) :
    out.1.2.1.1.1.1.2 = arg.2.1.1.1.1.2 ∧
    out.1.2.1.1.1.2.2 = arg.2.1.1.1.2.2 ∧
    (∀ idx, out.1.2.1.2.2.2.2 idx = true → idx ≤ (u + 1) * (maxSkip + 1)) ∧
    (∀ i m, out.1.1 = some (i, m) → i ≤ (u + 1) * (maxSkip + 1)) := by
  rcases arg with ⟨⟨hint, ⟨adV, ⟨i, cV⟩⟩⟩, hst⟩
  change ℕ at i
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.receiveBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  have hSkCond : (compilePureExpr (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.FSAEAD.Thm5.Costed.skippedContainsE Expr.v0.snd.fst
        Expr.v0.fst.snd.snd.fst)).eval (Env.cons ((hint, adV, i, cV), hst) ρ) =
      hst.1.2.2.2.2 i := rfl
  rw [hSkCond] at hout
  by_cases hsk : hst.1.2.2.2.2 i = true
  · have hiLe : i ≤ (u + 1) * (maxSkip + 1) :=
      le_trans (hSk i hsk) (Nat.mul_le_mul_right _ (Nat.le_succ u))
    simp only [hsk, ↓reduceIte] at hout
    rw [bind_assoc, pure_bind] at hout
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
    obtain ⟨⟨optMsg, tbl1⟩, _, hout⟩ := hout
    dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0] at hout
    simp_env_at hout
    cases optMsg with
    | none =>
      try dsimp only at hout
      erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1]
      simp_env
      exact ⟨rfl, rfl, fun idx h => le_trans (hSk idx h)
        (Nat.mul_le_mul_right _ (Nat.le_succ u)), fun _ _ h => by cases h⟩
    | some msg =>
      try dsimp only at hout
      erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
      simp_env
      refine ⟨rfl, rfl, fun idx h => ?_, fun i' _ h => ?_⟩
      · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.skippedRemoveE, CryptoGames.FSAEAD.Thm5.Costed.callE,
          CryptoGames.FSAEAD.Thm5.Costed.skippedRemoveBody,
          CryptoGames.FSAEAD.Thm5.Costed.withSkippedE,
          compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2] at h
        simp_env_at h
        by_cases hidx : idx = i
        · subst hidx; simp at h
        · simp only [hidx, ↓reduceIte] at h
          exact le_trans (hSk idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))
      · injection h with hp; injection hp with hi' _; subst hi'; exact hiLe
  · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hout
    have hBadCond : (compilePureExpr (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.FSAEAD.Thm5.Costed.orE (Expr.v0.fst.snd.snd.fst.lt
            ((CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx Expr.v0.snd.fst).add (Expr.nat 1)))
          ((Expr.nat maxSkip).lt ((Expr.v0.fst.snd.snd.fst.sub
              (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx Expr.v0.snd.fst)).sub (Expr.nat 1))))).eval
        (Env.cons ((hint, adV, i, cV), hst) ρ) =
        (if decide (i < hst.1.1.1.2.2 + 1) = true then true else decide (maxSkip < i - hst.1.1.1.2.2 - 1)) := rfl
    rw [hBadCond] at hout
    by_cases hbad : (if decide (i < hst.1.1.1.2.2 + 1) = true then true
        else decide (maxSkip < i - hst.1.1.1.2.2 - 1)) = true
    · simp only [hbad, ↓reduceIte] at hout
      erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0]
      simp_env
      exact ⟨rfl, rfl, fun idx h => le_trans (hSk idx h)
        (Nat.mul_le_mul_right _ (Nat.le_succ u)), fun _ _ h => by cases h⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hout
      have hiLe : i ≤ (u + 1) * (maxSkip + 1) := by
        have h1 : ¬ i < hst.1.1.1.2.2 + 1 := fun hc => hbad (by simp [hc])
        have h2 : ¬ maxSkip < i - hst.1.1.1.2.2 - 1 := fun hc => by simp [h1, hc] at hbad
        have hle2 : i - hst.1.1.1.2.2 - 1 ≤ maxSkip := Nat.not_lt.mp h2
        have hle3 : i ≤ (maxSkip + 1) + hst.1.1.1.2.2 := Nat.le_add_of_sub_le (Nat.le_add_of_sub_le hle2)
        calc i ≤ hst.1.1.1.2.2 + (maxSkip + 1) := Nat.add_comm _ _ ▸ hle3
          _ ≤ u * (maxSkip + 1) + 1 * (maxSkip + 1) := by rw [Nat.one_mul]; exact Nat.add_le_add_right hRi _
          _ = (u + 1) * (maxSkip + 1) := (Nat.add_mul u 1 _).symm
      split_ifs at hout
      · erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        rw [hout]
        dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0]
        simp_env
        exact ⟨rfl, rfl, fun idx h => le_trans (hSk idx h)
          (Nat.mul_le_mul_right _ (Nat.le_succ u)), fun _ _ h => by cases h⟩
      · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
        obtain ⟨⟨hst', tbl1⟩, hgen, hout⟩ := hout
        obtain ⟨hh1, hh2⟩ := slotGenUpTo_preserves C Dh encPt encT idOf lam nf qSim maxSkip N _ _ _ tbl hgen
        rw [bind_assoc, pure_bind] at hout
        rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
        obtain ⟨⟨optMsg, tbl2⟩, _, hout⟩ := hout
        dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0] at hout
        simp_env_at hout
        cases optMsg with
        | none =>
          try dsimp only at hout
          erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
          rw [hout]
          dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1]
          simp_env
          have hls : hst'.1.1.1.1.2 = hst.1.1.1.1.2 := congrArg (fun x => x.1.1.2) hh1
          have hri : hst'.1.1.1.2.2 = hst.1.1.1.2.2 := congrArg (fun x => x.1.2.2) hh1
          have hskEq : hst'.1.2.2.2.2 = hst.1.2.2.2.2 := congrArg Prod.snd hh2
          exact ⟨hls, hri, fun idx h => le_trans (hSk idx (hskEq ▸ h))
            (Nat.mul_le_mul_right _ (Nat.le_succ u)), fun _ _ h => by cases h⟩
        | some msg =>
          try dsimp only at hout
          rw [bind_assoc, pure_bind] at hout
          rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
          obtain ⟨⟨sk', tbl3⟩, hprep, hout⟩ := hout
          have hSkInv := slotPrependNewSkippedBody_inv
            (Γ := CryptoGames.FSAEAD.Costed.bt .msg :: .opt (CryptoGames.FSAEAD.Costed.bt .msg) ::
              CryptoGames.FSAEAD.Thm5.Costed.stTy ::
              .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
                  (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
                CryptoGames.FSAEAD.Thm5.Costed.stTy :: Γ)
            C Dh encPt encT idOf lam nf qSim maxSkip _ _ tbl2 hprep
          erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
          have hOut1 := eq_pair_fst (eq_pair_fst hout)
          have hOutHs := eq_pair_fst (eq_pair_snd (eq_pair_fst hout))
          have hOutLs : out.1.2.1.1.1.1.2 = hst'.1.1.1.1.2 :=
            congrArg (fun x => x.1.1.2) (eq_pair_fst hOutHs)
          have hOutRi : out.1.2.1.1.1.2.2 = hst'.1.1.1.2.2 :=
            congrArg (fun x => x.1.2.2) (eq_pair_fst hOutHs)
          have hOutSk : out.1.2.1.2.2.2.2 = sk' := eq_pair_snd (eq_pair_snd (eq_pair_snd (eq_pair_snd hOutHs)))
          have hls : hst'.1.1.1.1.2 = hst.1.1.1.1.2 := congrArg (fun x => x.1.1.2) hh1
          have hri : hst'.1.1.1.2.2 = hst.1.1.1.2.2 := congrArg (fun x => x.1.2.2) hh1
          have hskEq : hst'.1.2.2.2.2 = hst.1.2.2.2.2 := congrArg Prod.snd hh2
          rw [hOutLs, hOutRi, hOutSk, hls, hri]
          refine ⟨rfl, rfl, fun idx h => ?_, fun i' _ h => ?_⟩
          · rcases hSkInv idx h with hOld | hLt
            · change hst'.1.2.2.2.2 idx = true at hOld
              rw [hskEq] at hOld
              exact le_trans (hSk idx hOld) (Nat.mul_le_mul_right _ (Nat.le_succ u))
            · exact le_trans (Nat.le_of_lt hLt) hiLe
          · rw [hOut1] at h
            have hi' : i = i' := Option.some.inj h |> eq_pair_fst
            subst hi'; exact hiLe

attribute [local irreducible] CryptoGames.FSAEAD.Thm5.Costed.receiveBody


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ι : Type}
  {T : OracleSpec ι}

local notation "sSig" => atomicSig ℓ Pt

/-- Real `realTrStep` preserves `HybStInv (u + 1)` and bounds `(idx, ct)`. -/
private theorem realTrStep_inv
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
 (mSlot u : ℕ)
 (am : (Ty.prod (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote)
 (hst : (hybSessStTy ℓ Pt).denote) (hInv : HybStInv u hst)
 (out : (Ty.prod (.opt (lctT (ℓ := ℓ) (Pt := Pt))) (hybSessStTy ℓ Pt)).denote)
 (hout : out ∈ support ((realTrStep ℓ Pt C Dh encPt encT idOf lam mSlot mSlot).eval (.cons am (.cons hst .nil)))) :
    HybStInv (u + 1) out.2 ∧
    (∀ cv, out.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2) := by
  dsimp only [realTrStep] at hout
  erw [support_liftFsCoinComp_eq (Dh := Dh) (encPt := encPt) (lam := lam)] at hout
  let am0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))).denote := am
  let hst0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    CryptoGames.FSAEAD.Thm5.Costed.stTy).denote := hst
  have hout0 := mem_support_eval_of_env_eq (ρ₂ := Env.cons am0 (Env.cons hst0 Env.nil)) rfl hout
  clear hout; rename' hout0 => hout
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.transmitBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  rw [pure_bind] at hout
  split_ifs at hout
  · erw [support_pure, Set.mem_singleton_iff] at hout
    have hOut2 : out.2 = hst0 := congrArg Prod.snd hout
    have hOut1 : out.1 = none := congrArg Prod.fst hout
    exact ⟨hOut2 ▸ hInv.mono (Nat.le_succ u), fun _ h => by rw [hOut1] at h; cases h⟩
  · rw [mem_support_bind_iff] at hout
    obtain ⟨hst', hgen, hout⟩ := hout
    obtain ⟨hh1, hh2⟩ := realGenUpTo_preserves
      (Γ := [.prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))
          CryptoGames.FSAEAD.Thm5.Costed.stTy,
        .prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg),
        CryptoGames.FSAEAD.Thm5.Costed.stTy])
      C encT idOf maxForwardJumps mSlot _ _ _ hgen
    rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
    obtain ⟨ct, hct, hout⟩ := hout
    have hctB := realEncIdxBody_wireCtBounded
      (Γ := [CryptoGames.FSAEAD.Thm5.Costed.stTy,
        .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))
          CryptoGames.FSAEAD.Thm5.Costed.stTy,
        .prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg),
        CryptoGames.FSAEAD.Thm5.Costed.stTy])
      C encT idOf mSlot _ _ hct
    erw [support_pure, Set.mem_singleton_iff] at hout
    have hOut1 : out.1 = some (hst.1.1.1.1.2 + 1, ct) := congrArg Prod.fst hout
    have hOut2 := congrArg Prod.snd hout
    unfold HybStInv
    rw [hOut2]
    dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    simp_env
    have hri : hst'.1.1.1.2.2 = hst.1.1.1.2.2 := congrArg (fun x => x.1.2.2) hh1
    have hskEq : hst'.1.2.2.2.2 = hst.1.2.2.2.2 := congrArg Prod.snd hh2
    refine ⟨⟨Nat.succ_le_succ hInv.1, ?_, ?_⟩, fun cv hcv => ?_⟩
    · exact le_trans (hri ▸ hInv.2.1) (Nat.mul_le_mul_right _ (Nat.le_succ u))
    · intro idx h
      exact le_trans (hInv.2.2 idx (hskEq ▸ h)) (Nat.mul_le_mul_right _ (Nat.le_succ u))
    · rw [hOut1] at hcv
      have hEqCv := Option.some.inj hcv
      have hcv1 : cv.1 = hst.1.1.1.1.2 + 1 := (congrArg Prod.fst hEqCv).symm
      have hcv2 : cv.2 = ct := (congrArg Prod.snd hEqCv).symm
      rw [hcv1, hcv2]
      exact ⟨Nat.succ_le_succ hInv.1, hctB⟩

/-- Real `realChStep` preserves `HybStInv (u + 1)` and bounds `(idx, ct)`. -/
private theorem realChStep_inv
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
 (mSlot u : ℕ)
 (am : (Ty.prod (fig8PubAdT (ℓ := ℓ) (Pt := Pt))
 (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote)
 (hst : (hybSessStTy ℓ Pt).denote) (hInv : HybStInv u hst)
 (out : (Ty.prod (.opt (lctT (ℓ := ℓ) (Pt := Pt))) (hybSessStTy ℓ Pt)).denote)
 (hout : out ∈ support ((realChStep ℓ Pt C Dh encPt encT idOf lam mSlot mSlot).eval (.cons am (.cons hst .nil)))) :
    HybStInv (u + 1) out.2 ∧
    (∀ cv, out.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2) := by
  dsimp only [realChStep] at hout
  erw [support_liftFsCoinComp_eq (Dh := Dh) (encPt := encPt) (lam := lam)] at hout
  let am0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))).denote := am
  let hst0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    CryptoGames.FSAEAD.Thm5.Costed.stTy).denote := hst
  have hout0 := mem_support_eval_of_env_eq (ρ₂ := Env.cons am0 (Env.cons hst0 Env.nil)) rfl hout
  clear hout; rename' hout0 => hout
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.challengeBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  rw [pure_bind] at hout
  split_ifs at hout
  · erw [support_pure, Set.mem_singleton_iff] at hout
    have hOut2 : out.2 = hst0 := congrArg Prod.snd hout
    have hOut1 : out.1 = none := congrArg Prod.fst hout
    exact ⟨hOut2 ▸ hInv.mono (Nat.le_succ u), fun _ h => by rw [hOut1] at h; cases h⟩
  · rw [mem_support_bind_iff] at hout
    obtain ⟨hst', hgen, hout⟩ := hout
    obtain ⟨hh1, hh2⟩ := realGenUpTo_preserves
      (Γ := [.prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))
          CryptoGames.FSAEAD.Thm5.Costed.stTy,
        .prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)),
        CryptoGames.FSAEAD.Thm5.Costed.stTy])
      C encT idOf maxForwardJumps mSlot _ _ _ hgen
    rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
    obtain ⟨ct, hct, hout⟩ := hout
    have hctB := realEncIdxBody_wireCtBounded
      (Γ := [CryptoGames.FSAEAD.Thm5.Costed.stTy, .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))
          CryptoGames.FSAEAD.Thm5.Costed.stTy,
        .prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)),
        CryptoGames.FSAEAD.Thm5.Costed.stTy])
      C encT idOf mSlot _ _ hct
    erw [support_pure, Set.mem_singleton_iff] at hout
    have hOut1 : out.1 = some (hst.1.1.1.1.2 + 1, ct) := congrArg Prod.fst hout
    have hOut2 := congrArg Prod.snd hout
    unfold HybStInv
    rw [hOut2]
    dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    simp_env
    have hri : hst'.1.1.1.2.2 = hst.1.1.1.2.2 := congrArg (fun x => x.1.2.2) hh1
    have hskEq : hst'.1.2.2.2.2 = hst.1.2.2.2.2 := congrArg Prod.snd hh2
    refine ⟨⟨Nat.succ_le_succ hInv.1, ?_, ?_⟩, fun cv hcv => ?_⟩
    · exact le_trans (hri ▸ hInv.2.1) (Nat.mul_le_mul_right _ (Nat.le_succ u))
    · intro idx h
      exact le_trans (hInv.2.2 idx (hskEq ▸ h)) (Nat.mul_le_mul_right _ (Nat.le_succ u))
    · rw [hOut1] at hcv
      have hEqCv := Option.some.inj hcv
      have hcv1 : cv.1 = hst.1.1.1.1.2 + 1 := (congrArg Prod.fst hEqCv).symm
      have hcv2 : cv.2 = ct := (congrArg Prod.snd hEqCv).symm
      rw [hcv1, hcv2]
      exact ⟨Nat.succ_le_succ hInv.1, hctB⟩

omit [Zero Pt] [SampleableType Pt] in
private theorem realSenderKey_preserves
 (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qSim : ℕ)
 {Γ : List (Ty (fsCostedSig ℓ Pt))}
 (hst : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (CryptoGames.FSAEAD.Thm5.Costed.stTy
 (CK := BitVec 256) (MK := BitVec 256)
 (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))).denote)
 (ρ : Env (mapPureCtx (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
 {out : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (.prod (CryptoGames.FSAEAD.Costed.bt .ss)
 (CryptoGames.FSAEAD.Thm5.Costed.stTy (CK := BitVec 256) (MK := BitVec 256)
 (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)))).denote}
 (hout : out ∈ support ((compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
 (CryptoGames.FSAEAD.Thm5.Costed.senderKeyBody (I₀ := realHybI₀ ℓ Pt C encT)
 (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 qSim)).eval
 (.cons hst ρ))) :
    out.2.1 = hst.1 := by
  have hRev : ∀ {Δ : List (Ty (fsCostedSig ℓ Pt))}
      (s0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (CryptoGames.FSAEAD.Thm5.Costed.stTy
          (CK := BitVec 256) (MK := BitVec 256)
          (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))).denote)
      (ρ' : Env (mapPureCtx (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Δ))
      {o : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (.prod (CryptoGames.FSAEAD.Costed.bt .ss)
          (CryptoGames.FSAEAD.Thm5.Costed.stTy (CK := BitVec 256) (MK := BitVec 256)
            (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)))).denote},
      o ∈ support ((compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.FSAEAD.Thm5.Costed.revealBody (I₀ := realHybI₀ ℓ Pt C encT)
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1)).eval
          (.cons s0 ρ')) → o.2.1 = s0.1 := by
    intro Δ s0 ρ' o hmem
    rcases s0 with ⟨s0_1, _ | (_ | _)⟩
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.revealBody, compilePureComp, Comp.eval,
        compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hmem
      simp_env_at hmem
      erw [mem_support_bind_iff] at hmem
      obtain ⟨_, _, hEq⟩ := hmem
      erw [support_pure, Set.mem_singleton_iff] at hEq
      subst hEq; rfl
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.revealBody, compilePureComp, Comp.eval,
        compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hmem
      simp_env_at hmem
      erw [support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; rfl
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.revealBody, compilePureComp, Comp.eval,
        compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hmem
      simp_env_at hmem
      erw [mem_support_bind_iff] at hmem
      obtain ⟨_, _, hEq⟩ := hmem
      erw [support_pure, Set.mem_singleton_iff] at hEq
      subst hEq; rfl
  have h1 : (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt (Expr.fst Expr.v0))).eval (.cons hst ρ) =
      hst.1.1.1.2.1 := rfl
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.senderKeyBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  rw [h1] at hout
  cases hc1 : hst.1.1.1.2.1 with
  | none =>
    rw [hc1] at hout; dsimp only at hout
    exact hRev hst ρ hout
  | some c =>
    rw [hc1] at hout; dsimp only at hout
    have h2 : (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey (Expr.fst Expr.v1))).eval
        (.cons c (.cons hst ρ)) = hst.1.2.2.2.1 := rfl
    rw [h2] at hout
    cases hc2 : hst.1.2.2.2.1 with
    | none =>
      rw [hc2] at hout; dsimp only at hout
      erw [pure_bind] at hout
      have h3 : (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) Expr.v1).eval
          (.cons c (.cons hst ρ)) = hst := rfl
      rw [h3] at hout
      exact hRev (Δ := .nat :: CryptoGames.FSAEAD.Thm5.Costed.stTy :: Γ) hst (.cons c (.cons hst ρ)) hout
    | some w =>
      rw [hc2] at hout
      dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hout
      simp_env_at hout
      erw [mem_support_bind_iff] at hout
      obtain ⟨_, _, hEq⟩ := hout
      erw [support_pure, Set.mem_singleton_iff] at hEq
      subst hEq; rfl

/-- Real `realCsStep` preserves `HybStInv (u + 1)` and bounds `ss.lastIndex ≤ u`. -/
private theorem realCsStep_inv
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
 (qSim : ℕ) (la : Bool) (u : ℕ)
 (hst : (hybSessStTy ℓ Pt).denote) (hInv : HybStInv u hst)
 (out : (Ty.prod (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt))) (hybSessStTy ℓ Pt)).denote)
 (hout : out ∈ support ((realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la).eval (.cons () (.cons hst .nil)))) :
    HybStInv (u + 1) out.2 ∧
    (∀ sv, out.1 = some sv → (fsSendStOfV (ℓ := ℓ) (Pt := Pt) sv).lastIndex ≤ u) := by
  dsimp only [realCsStep] at hout
  erw [support_liftFsCoinComp_eq (Dh := Dh) (encPt := encPt) (lam := lam)] at hout
  let u0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy .unit).denote := ()
  let hst0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    CryptoGames.FSAEAD.Thm5.Costed.stTy).denote := hst
  have hout0 := mem_support_eval_of_env_eq (ρ₂ := Env.cons u0 (Env.cons hst0 Env.nil)) rfl hout
  clear hout; rename' hout0 => hout
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody, compilePureComp, Comp.eval] at hout
  rw [pure_bind] at hout
  split_ifs at hout
  · erw [support_pure, Set.mem_singleton_iff] at hout
    rw [hout]
    dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0]
    simp_env
    exact ⟨hInv.mono (Nat.le_succ u), fun _ h => by cases h⟩
  · erw [support_pure, Set.mem_singleton_iff] at hout
    rw [hout]
    dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0]
    simp_env
    exact ⟨⟨le_trans hInv.1 (Nat.le_succ u), le_trans hInv.2.1 (Nat.mul_le_mul_right _ (Nat.le_succ u)),
      fun idx h => le_trans (hInv.2.2 idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩,
      fun _ h => by cases h⟩
  · rw [mem_support_bind_iff] at hout
    obtain ⟨⟨w, hst'⟩, hsk, hout⟩ := hout
    erw [support_pure, Set.mem_singleton_iff] at hout
    rw [hout]
    dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
    simp_env
    have hEq := realSenderKey_preserves C encT idOf qSim hst _ hsk
    have hls : hst'.1.1.1.1.2 = hst.1.1.1.1.2 := congrArg (fun x => x.1.1.1.2) hEq
    have hri : hst'.1.1.1.2.2 = hst.1.1.1.2.2 := congrArg (fun x => x.1.1.2.2) hEq
    have hskEq : hst'.1.2.2.2.2 = hst.1.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hEq
    refine ⟨⟨?_, ?_, ?_⟩, fun sv hsv => ?_⟩
    · exact le_trans (hls ▸ hInv.1) (Nat.le_succ u)
    · exact le_trans (hri ▸ hInv.2.1) (Nat.mul_le_mul_right _ (Nat.le_succ u))
    · intro idx h
      exact le_trans (hInv.2.2 idx (hskEq ▸ h)) (Nat.mul_le_mul_right _ (Nat.le_succ u))
    · injection hsv with hsv; subst hsv
      exact hInv.1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem removeFromTransitE_fst_fst
 {O₁ : Ops (fsCostedSig ℓ Pt)} {O₂ : Ops (sSig)}
 {I₁ : Iface (fsCostedSig ℓ Pt) T} {I₂ : Iface (sSig) T}
 (M : PureMacroBundle O₁ O₂ I₁ I₂)
 {Γ : List (Ty (fsCostedSig ℓ Pt))} (q : ℕ)
 (stE : Expr O₁ Γ CryptoGames.FSAEAD.Thm5.Costed.hsTy)
 (iE : Expr O₁ Γ .nat) (ρ : Env (mapPureCtx M.baseTy Γ)) :
    ((compilePureExpr M (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitE q stE iE)).eval ρ).1.1 =
      ((compilePureExpr M stE).eval ρ).1.1 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitE, CryptoGames.FSAEAD.Thm5.Costed.callE,
    CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody,
    compilePureExpr, mapPureVar, Expr.eval, Expr.v0]
  simp_env

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem removeFromTransitE_snd_snd_snd
 {O₁ : Ops (fsCostedSig ℓ Pt)} {O₂ : Ops (sSig)}
 {I₁ : Iface (fsCostedSig ℓ Pt) T} {I₂ : Iface (sSig) T}
 (M : PureMacroBundle O₁ O₂ I₁ I₂)
 {Γ : List (Ty (fsCostedSig ℓ Pt))} (q : ℕ)
 (stE : Expr O₁ Γ CryptoGames.FSAEAD.Thm5.Costed.hsTy)
 (iE : Expr O₁ Γ .nat) (ρ : Env (mapPureCtx M.baseTy Γ)) :
    ((compilePureExpr M (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitE q stE iE)).eval ρ).2.2.2 =
      ((compilePureExpr M stE).eval ρ).2.2.2 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitE, CryptoGames.FSAEAD.Thm5.Costed.callE,
    CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody,
    compilePureExpr, mapPureVar, Expr.eval, Expr.v0]
  simp_env

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem mkHS_fst_fst_eval
 {O₁ : Ops (fsCostedSig ℓ Pt)} {O₂ : Ops (sSig)}
 {I₁ : Iface (fsCostedSig ℓ Pt) T} {I₂ : Iface (sSig) T}
 (M : PureMacroBundle O₁ O₂ I₁ I₂)
 {Γ : List (Ty (fsCostedSig ℓ Pt))}
 (b : Expr O₁ Γ .bool) (ls : Expr O₁ Γ .nat) (ca : Expr O₁ Γ (.opt .nat)) (ri : Expr O₁ Γ .nat)
 (en wn lf : Expr O₁ Γ .bool)
 (it : Expr O₁ Γ (.list CryptoGames.FSAEAD.Thm5.Costed.recTy))
 (ch : Expr O₁ Γ (.list .nat))
 (nk : Expr O₁ Γ .nat)
 (kt : Expr O₁ Γ (.tbl (.opt (CryptoGames.FSAEAD.Costed.bt .rs))))
 (ck : Expr O₁ Γ (.opt (CryptoGames.FSAEAD.Costed.bt .ss)))
 (sk : Expr O₁ Γ (.tbl .bool))
 (ρ : Env (mapPureCtx M.baseTy Γ)) :
    ((compilePureExpr M (CryptoGames.FSAEAD.Thm5.Costed.mkHS b ls ca ri en wn lf it ch nk kt ck sk)).eval ρ).1.1 =
      (((compilePureExpr M b).eval ρ, (compilePureExpr M ls).eval ρ),
       ((compilePureExpr M ca).eval ρ, (compilePureExpr M ri).eval ρ)) := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem mkHS_snd_snd_snd_eval
 {O₁ : Ops (fsCostedSig ℓ Pt)} {O₂ : Ops (sSig)}
 {I₁ : Iface (fsCostedSig ℓ Pt) T} {I₂ : Iface (sSig) T}
 (M : PureMacroBundle O₁ O₂ I₁ I₂)
 {Γ : List (Ty (fsCostedSig ℓ Pt))}
 (b : Expr O₁ Γ .bool) (ls : Expr O₁ Γ .nat) (ca : Expr O₁ Γ (.opt .nat)) (ri : Expr O₁ Γ .nat)
 (en wn lf : Expr O₁ Γ .bool)
 (it : Expr O₁ Γ (.list CryptoGames.FSAEAD.Thm5.Costed.recTy))
 (ch : Expr O₁ Γ (.list .nat))
 (nk : Expr O₁ Γ .nat)
 (kt : Expr O₁ Γ (.tbl (.opt (CryptoGames.FSAEAD.Costed.bt .rs))))
 (ck : Expr O₁ Γ (.opt (CryptoGames.FSAEAD.Costed.bt .ss)))
 (sk : Expr O₁ Γ (.tbl .bool))
 (ρ : Env (mapPureCtx M.baseTy Γ)) :
    ((compilePureExpr M
      (CryptoGames.FSAEAD.Thm5.Costed.mkHS b ls ca ri en wn lf it ch nk kt ck sk)).eval ρ).2.2.2 =
      ((compilePureExpr M ck).eval ρ, (compilePureExpr M sk).eval ρ) := rfl

private theorem compilePureComp_bind_ret_pair_eval
 {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
 {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
 (M : PureMacroBundle O₁ O₂ I₁ I₂)
 {t₁ t₂ r : Ty S₁}
 (body : Comp O₁ I₁ [.prod t₁ t₂, t₁, t₂] r)
 (x : (mapTy M.baseTy t₁).denote) (y : (mapTy M.baseTy t₂).denote) :
    (compilePureComp M (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body)).eval
      (.cons x (.cons y .nil)) =
    (compilePureComp M body).eval (.cons (x, y) (.cons x (.cons y .nil))) := by
  dsimp only [compilePureComp, Comp.eval, compilePureExpr, mapPureVar, Expr.eval, Env.get]
  exact pure_bind (x, y) _

/-- Real `realDlStep` preserves `HybStInv (u + 1)` and bounds accepted indices `≤ (u + 1) * (maxForwardJumps + 1)`. -/
private theorem realDlStep_inv
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
 (qSim mSlot : ℕ) (la : Bool) (u : ℕ)
 (qry : (Ty.prod (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))).denote)
 (hst : (hybSessStTy ℓ Pt).denote) (hInv : HybStInv u hst)
 (out : (Ty.prod (.opt (fsRrT (ℓ := ℓ) (Pt := Pt) PlainT)) (hybSessStTy ℓ Pt)).denote)
 (hout : out ∈ support ((realDlStep ℓ Pt C Dh encPt encT idOf lam qSim mSlot mSlot la).eval
 (.cons qry (.cons hst .nil)))) :
    HybStInv (u + 1) out.2 ∧
    (∀ i optM, out.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxForwardJumps + 1)) := by
  dsimp only [realDlStep] at hout
  erw [support_liftFsCoinComp_eq (Dh := Dh) (encPt := encPt) (lam := lam)] at hout
  let qry0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))).denote := qry
  let hst0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    CryptoGames.FSAEAD.Thm5.Costed.stTy).denote := hst
  have hout0 := mem_support_eval_of_env_eq (ρ₂ := Env.cons qry0 (Env.cons hst0 Env.nil)) rfl hout
  clear hout; rename' hout0 => hout
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.deliverBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  rw [pure_bind] at hout
  split_ifs at hout
  · erw [support_pure, Set.mem_singleton_iff] at hout
    have hOut2 : out.2 = hst0 := congrArg Prod.snd hout
    have hOut1 : out.1 = none := congrArg Prod.fst hout
    exact ⟨hOut2 ▸ hInv.mono (Nat.le_succ u), fun _ _ h => by rw [hOut1] at h; cases h⟩
  · dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0] at hout
    simp_env_at hout
    split at hout
    · erw [support_pure, Set.mem_singleton_iff] at hout
      have hOut2 : out.2 = hst0 := congrArg Prod.snd hout
      have hOut1 : out.1 = none := congrArg Prod.fst hout
      exact ⟨hOut2 ▸ hInv.mono (Nat.le_succ u), fun _ _ h => by rw [hOut1] at h; cases h⟩
    · rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
      obtain ⟨⟨optRes, hst'⟩, hrec, hout⟩ := hout
      obtain ⟨hls, hri, hsk, hiB⟩ :=
        realReceiveBody_step
          (Γ := [CryptoGames.FSAEAD.Thm5.Costed.recTy, .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
                (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
              CryptoGames.FSAEAD.Thm5.Costed.stTy,
            .prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)),
            CryptoGames.FSAEAD.Thm5.Costed.stTy])
          C encT idOf maxForwardJumps mSlot mSlot la u _ _ hInv.2.1 hInv.2.2 hrec
      unfold HybStInv
      cases optRes with
      | none =>
        try dsimp only at hout
        erw [support_pure, Set.mem_singleton_iff] at hout
        have hOut1 : out.1 = some (.inl ()) := eq_pair_fst hout
        have hOutLs : out.2.1.1.1.1.2 = hst'.1.1.1.1.2 := congrArg (fun x => x.1.1.1.1.2) (eq_pair_snd hout)
        have hOutRi : out.2.1.1.1.2.2 = hst'.1.1.1.2.2 := congrArg (fun x => x.1.1.1.2.2) (eq_pair_snd hout)
        have hOutSk : out.2.1.2.2.2.2 = hst'.1.2.2.2.2 := congrArg (fun x => x.1.2.2.2.2) (eq_pair_snd hout)
        rw [hOutLs, hOutRi, hOutSk]
        exact ⟨⟨le_trans (hls ▸ hInv.1) (Nat.le_succ u),
          le_trans (hri ▸ hInv.2.1) (Nat.mul_le_mul_right _ (Nat.le_succ u)), hsk⟩,
          fun _ _ h => by rw [hOut1] at h; cases Option.some.inj h⟩
      | some im =>
        try dsimp only at hout
        rcases im with ⟨i', m'⟩
        have hi' := hiB i' m' rfl
        erw [support_pure, Set.mem_singleton_iff] at hout
        have hOut1 := eq_pair_fst hout
        have hOutHs := eq_pair_fst (eq_pair_snd hout)
        have hMeta : out.2.1.1.1 = ((hst'.1.1.1.1.1, hst'.1.1.1.1.2), hst'.1.1.1.2.1,
              if decide (hst'.1.1.1.2.2 < i' + 1) = true then i' else hst'.1.1.1.2.2) := by
          have h0 := congrArg (fun x => x.1.1) hOutHs
          rw [removeFromTransitE_fst_fst] at h0
          exact h0
        have hOutLs : out.2.1.1.1.1.2 = hst'.1.1.1.1.2 := congrArg (fun x => x.1.2) hMeta
        have hOutRi : out.2.1.1.1.2.2 = (if decide (hst'.1.1.1.2.2 < i' + 1) = true then i' else hst'.1.1.1.2.2) :=
          congrArg (fun x => x.2.2) hMeta
        have hOutSk : out.2.1.2.2.2.2 = hst'.1.2.2.2.2 := by
          have h0 := congrArg (fun x => x.2.2.2) hOutHs
          rw [removeFromTransitE_snd_snd_snd] at h0
          exact congrArg Prod.snd h0
        rw [hOutLs, hOutRi, hOutSk]
        refine ⟨⟨le_trans (hls ▸ hInv.1) (Nat.le_succ u), ?_, hsk⟩, fun i0 _ h => ?_⟩
        · have hr0 : hst'.1.1.1.2.2 ≤ (u + 1) * (maxForwardJumps + 1) :=
            le_trans (hri ▸ hInv.2.1) (Nat.mul_le_mul_right _ (Nat.le_succ u))
          split_ifs <;> [exact hi'; exact hr0]
        · have hEq : out.1 = some (.inr (i0, _)) := h
          rw [hOut1] at hEq
          have hi0 := Option.some.inj hEq |> Sum.inr.inj |> eq_pair_fst
          change i' = i0 at hi0
          subst hi0; exact hi'

/-- Real `realIjStep` preserves `HybStInv (u + 1)` and bounds accepted indices `≤ (u + 1) * (maxForwardJumps + 1)`. -/
private theorem realIjStep_inv
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
 (qSim mSlot : ℕ) (la : Bool) (u : ℕ)
 (qry : (Ty.prod (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))).denote)
 (hst : (hybSessStTy ℓ Pt).denote) (hInv : HybStInv u hst)
 (out : (Ty.prod (.opt (fsRrT (ℓ := ℓ) (Pt := Pt) PlainT)) (hybSessStTy ℓ Pt)).denote)
 (hout : out ∈ support ((realIjStep ℓ Pt C Dh encPt encT idOf lam qSim mSlot mSlot la).eval
 (.cons qry (.cons hst .nil)))) :
    HybStInv (u + 1) out.2 ∧
    (∀ i optM, out.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxForwardJumps + 1)) := by
  dsimp only [realIjStep] at hout
  erw [support_liftFsCoinComp_eq (Dh := Dh) (encPt := encPt) (lam := lam)] at hout
  let qry0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))).denote := qry
  let hst0 : (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    CryptoGames.FSAEAD.Thm5.Costed.stTy).denote := hst
  have hout0 := mem_support_eval_of_env_eq (ρ₂ := Env.cons qry0 (Env.cons hst0 Env.nil)) rfl hout
  clear hout; rename' hout0 => hout
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.injectBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  rw [pure_bind] at hout
  split_ifs at hout
  · erw [support_pure, Set.mem_singleton_iff] at hout
    have hOut2 : out.2 = hst0 := congrArg Prod.snd hout
    have hOut1 : out.1 = none := congrArg Prod.fst hout
    exact ⟨hOut2 ▸ hInv.mono (Nat.le_succ u), fun _ _ h => by rw [hOut1] at h; cases h⟩
  · rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
    obtain ⟨⟨optRes, hst'⟩, hrec, hout⟩ := hout
    obtain ⟨hls, hri, hsk, hiB⟩ :=
      realReceiveBody_step
        (Γ := [.prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
            CryptoGames.FSAEAD.Thm5.Costed.stTy,
          .prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)),
          CryptoGames.FSAEAD.Thm5.Costed.stTy])
        C encT idOf maxForwardJumps mSlot mSlot la u _ _ hInv.2.1 hInv.2.2 hrec
    dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0] at hout
    simp_env_at hout
    unfold HybStInv
    cases optRes with
    | none =>
      try dsimp only at hout
      erw [support_pure, Set.mem_singleton_iff] at hout
      have hOut1 : out.1 = some (.inl ()) := eq_pair_fst hout
      have hOutLs : out.2.1.1.1.1.2 = hst'.1.1.1.1.2 := congrArg (fun x => x.1.1.1.1.2) (eq_pair_snd hout)
      have hOutRi : out.2.1.1.1.2.2 = hst'.1.1.1.2.2 := congrArg (fun x => x.1.1.1.2.2) (eq_pair_snd hout)
      have hOutSk : out.2.1.2.2.2.2 = hst'.1.2.2.2.2 := congrArg (fun x => x.1.2.2.2.2) (eq_pair_snd hout)
      rw [hOutLs, hOutRi, hOutSk]
      exact ⟨⟨le_trans (hls ▸ hInv.1) (Nat.le_succ u),
        le_trans (hri ▸ hInv.2.1) (Nat.mul_le_mul_right _ (Nat.le_succ u)), hsk⟩,
        fun _ _ h => by rw [hOut1] at h; cases Option.some.inj h⟩
    | some im =>
      try dsimp only at hout
      rcases im with ⟨i', m'⟩
      have hi' := hiB i' m' rfl
      erw [support_pure, Set.mem_singleton_iff] at hout
      have hOut1 := eq_pair_fst hout
      have hOutHs := eq_pair_fst (eq_pair_snd hout)
      have hMeta : out.2.1.1.1 = ((hst'.1.1.1.1.1, hst'.1.1.1.1.2), hst'.1.1.1.2.1,
            if decide (hst'.1.1.1.2.2 < i' + 1) = true then i' else hst'.1.1.1.2.2) := by
        have h0 := congrArg (fun x => x.1.1) hOutHs
        rw [removeFromTransitE_fst_fst] at h0
        exact h0
      have hOutLs : out.2.1.1.1.1.2 = hst'.1.1.1.1.2 := congrArg (fun x => x.1.2) hMeta
      have hOutRi : out.2.1.1.1.2.2 = (if decide (hst'.1.1.1.2.2 < i' + 1) = true then i' else hst'.1.1.1.2.2) :=
        congrArg (fun x => x.2.2) hMeta
      have hOutSk : out.2.1.2.2.2.2 = hst'.1.2.2.2.2 := by
        have h0 := congrArg (fun x => x.2.2.2) hOutHs
        rw [removeFromTransitE_snd_snd_snd] at h0
        exact congrArg Prod.snd h0
      rw [hOutLs, hOutRi, hOutSk]
      refine ⟨⟨le_trans (hls ▸ hInv.1) (Nat.le_succ u), ?_, hsk⟩, fun i0 _ h => ?_⟩
      · have hr0 : hst'.1.1.1.2.2 ≤ (u + 1) * (maxForwardJumps + 1) :=
          le_trans (hri ▸ hInv.2.1) (Nat.mul_le_mul_right _ (Nat.le_succ u))
        split_ifs <;> [exact hi'; exact hr0]
      · have hEq : out.1 = some (.inr (i0, _)) := h
        rw [hOut1] at hEq
        have hi0 := Option.some.inj hEq |> Sum.inr.inj |> eq_pair_fst
        change i' = i0 at hi0
        subst hi0; exact hi'

private theorem slotTransmitBody_step
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
 (nf : Bool) (qSim maxSkip N u : ℕ)
 {Γ : List (Ty (fsCostedSig ℓ Pt))}
 (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
 (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))).denote ×
 (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy CryptoGames.FSAEAD.Thm5.Costed.stTy).denote)
 (ρ : Env (mapPureCtx (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
 (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
 (hLs : arg.2.1.1.1.1.2 ≤ u)
 (hRi : arg.2.1.1.1.2.2 ≤ u * (maxSkip + 1))
 (hSk : ∀ idx, arg.2.1.2.2.2.2 idx = true → idx ≤ u * (maxSkip + 1))
 {out : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
 (.prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))) CryptoGames.FSAEAD.Thm5.Costed.stTy)).denote ×
 (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
 (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
 ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) (CryptoGames.FSAEAD.Thm5.Costed.transmitBody
 (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
 maxSkip N N
 (fun a => Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) a)
 (some (fun iam => .bind (Comp.query (I := slotHybI ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
 (.caseOpt (.var .zero) (Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) (.fst (exprWk1 iam)))
 (.ret (.var .zero))))))).eval (.cons arg ρ))).run tbl)) :
    (out.1.2.1.1.1.1.2 ≤ u + 1 ∧ out.1.2.1.1.1.2.2 ≤ (u + 1) * (maxSkip + 1) ∧
     ∀ idx, out.1.2.1.2.2.2.2 idx = true → idx ≤ (u + 1) * (maxSkip + 1)) ∧
    (∀ cv, out.1.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2) := by
  rcases arg with ⟨am, hst⟩
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.transmitBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  split_ifs at hout
  · erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    have h1 : out.1.1 = none := eq_pair_fst (eq_pair_fst hout)
    have h2 : out.1.2 = hst := eq_pair_snd (eq_pair_fst hout)
    rw [h2]
    exact ⟨⟨le_trans hLs (Nat.le_succ u), le_trans hRi (Nat.mul_le_mul_right _ (Nat.le_succ u)),
      fun idx h => le_trans (hSk idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩,
      fun _ h => by rw [h1] at h; cases h⟩
  · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
    obtain ⟨⟨hst', tbl1⟩, hgen, hout⟩ := hout
    obtain ⟨hh1, hh2⟩ := slotGenUpTo_preserves C Dh encPt encT idOf lam nf qSim maxSkip N _ _ _ tbl hgen
    have hri : hst'.1.1.1.2.2 = hst.1.1.1.2.2 := congrArg (fun x => x.1.2.2) hh1
    have hskEq : hst'.1.2.2.2.2 = hst.1.2.2.2.2 := congrArg Prod.snd hh2
    rw [bind_assoc, pure_bind] at hout
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
    obtain ⟨⟨ct, tbl2⟩, hct, hout⟩ := hout
    have hctB := slotEncIdxBody_wireCtBounded (ℓ := ℓ) (Pt := Pt) C Dh encPt encT idOf lam nf qSim N _ _ tbl1 hct
    erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    have h1 : out.1.1 = some (hst.1.1.1.1.2 + 1, ct) := eq_pair_fst (eq_pair_fst hout)
    have hHs := eq_pair_fst (eq_pair_snd (eq_pair_fst hout))
    have h2ls : out.1.2.1.1.1.1.2 = hst.1.1.1.1.2 + 1 :=
      congrArg (fun x => x.1.2) (eq_pair_fst (eq_pair_fst hHs))
    have h2ri : out.1.2.1.1.1.2.2 = hst'.1.1.1.2.2 :=
      congrArg (fun x => x.2.2) (eq_pair_fst (eq_pair_fst hHs))
    have h2sk : out.1.2.1.2.2.2.2 = hst'.1.2.2.2.2 := eq_pair_snd (eq_pair_snd (eq_pair_snd (eq_pair_snd hHs)))
    rw [h2ls, h2ri, h2sk, hri]
    refine ⟨⟨Nat.succ_le_succ hLs, le_trans hRi (Nat.mul_le_mul_right _ (Nat.le_succ u)), ?_⟩, fun cv hcv => ?_⟩
    · intro idx h; rw [hskEq] at h
      exact le_trans (hSk idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))
    · rw [h1] at hcv
      have hEqCv := Option.some.inj hcv
      have hcv1 : cv.1 = hst.1.1.1.1.2 + 1 := (eq_pair_fst hEqCv).symm
      have hcv2 : cv.2 = ct := (eq_pair_snd hEqCv).symm
      rw [hcv1, hcv2]
      exact ⟨Nat.succ_le_succ hLs, hctB⟩

end AutoVars

attribute [local irreducible] CryptoGames.FSAEAD.Thm5.Costed.transmitBody

/-- Slot `slotTrStep` preserves `HybStInv (u + 1)` and bounds `(idx, ct)`. -/
private theorem slotTrStep_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim N u : ℕ)
    (am : (Ty.prod (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote)
    (st : (slotSessStTy ℓ Pt).denote) (hInv : HybStInv u st.1)
    (out : (Ty.prod (.opt (lctT (ℓ := ℓ) (Pt := Pt))) (slotSessStTy ℓ Pt)).denote)
    (hout : out ∈ support ((slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim N).eval
        (.cons am (.cons st .nil)))) :
    HybStInv (u + 1) out.2.1 ∧
    (∀ cv, out.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2) := by
  rcases st with ⟨hst, tbl⟩
  dsimp only [slotTrStep] at hout
  rcases mem_support_liftSlotHybStep_local (Dh := Dh) (encPt := encPt) (idOf := idOf) (lam := lam)
      nf qSim _ am hst tbl hout with ⟨⟨⟨optCv, hstOut⟩, tblOut⟩, hrun, hOutEq⟩
  have hOut1 : out.1 = optCv := congrArg Prod.fst hOutEq
  have hOut21 : out.2.1 = hstOut := congrArg (fun x => x.2.1) hOutEq
  rw [hOut1, hOut21]; clear hout hOutEq hOut1 hOut21
  let am0 : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))).denote := am
  let hst0 : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    CryptoGames.FSAEAD.Thm5.Costed.stTy).denote := hst
  have hrun0 := mem_support_sim_eval_of_env_eq (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
    (ρ₂ := Env.cons am0 (Env.cons hst0 Env.nil)) rfl hrun
  erw [compilePureComp_bind_ret_pair_eval] at hrun0
  exact slotTransmitBody_step (Γ := [_, _]) C Dh encPt encT idOf lam nf qSim maxForwardJumps N u
    _ _ tbl hInv.1 hInv.2.1 hInv.2.2 hrun0

private theorem slotChallengeBody_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim maxSkip N u : ℕ)
    {Γ : List (Ty (fsCostedSig ℓ Pt))} (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))).denote ×
      (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy CryptoGames.FSAEAD.Thm5.Costed.stTy).denote)
    (ρ : Env (mapPureCtx (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) (hLs : arg.2.1.1.1.1.2 ≤ u)
    (hRi : arg.2.1.1.1.2.2 ≤ u * (maxSkip + 1)) (hSk : ∀ idx, arg.2.1.2.2.2.2 idx = true → idx ≤ u * (maxSkip + 1))
    {out : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))) CryptoGames.FSAEAD.Thm5.Costed.stTy)).denote ×
      (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) (CryptoGames.FSAEAD.Thm5.Costed.challengeBody
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          maxSkip N N
          (fun a => Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) a)
          (some (fun iam => .bind
            (Comp.query (I := slotHybI ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
            (.caseOpt (.var .zero) (Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) (.fst (exprWk1 iam)))
              (.ret (.var .zero))))))).eval (.cons arg ρ))).run tbl)) :
    (out.1.2.1.1.1.1.2 ≤ u + 1 ∧ out.1.2.1.1.1.2.2 ≤ (u + 1) * (maxSkip + 1) ∧
     ∀ idx, out.1.2.1.2.2.2.2 idx = true → idx ≤ (u + 1) * (maxSkip + 1)) ∧
    (∀ cv, out.1.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2) := by
  rcases arg with ⟨am, hst⟩
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.challengeBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  split_ifs at hout
  · erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    have h1 : out.1.1 = none := eq_pair_fst (eq_pair_fst hout)
    have h2 : out.1.2 = hst := eq_pair_snd (eq_pair_fst hout)
    rw [h2]
    exact ⟨⟨le_trans hLs (Nat.le_succ u), le_trans hRi (Nat.mul_le_mul_right _ (Nat.le_succ u)),
      fun idx h => le_trans (hSk idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩,
      fun _ h => by rw [h1] at h; cases h⟩
  · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
    obtain ⟨⟨hst', tbl1⟩, hgen, hout⟩ := hout
    obtain ⟨hh1, hh2⟩ := slotGenUpTo_preserves C Dh encPt encT idOf lam nf qSim maxSkip N _ _ _ tbl hgen
    have hri : hst'.1.1.1.2.2 = hst.1.1.1.2.2 := congrArg (fun x => x.1.2.2) hh1
    have hskEq : hst'.1.2.2.2.2 = hst.1.2.2.2.2 := congrArg Prod.snd hh2
    rw [bind_assoc, pure_bind] at hout
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
    obtain ⟨⟨ct, tbl2⟩, hct, hout⟩ := hout
    have hctB := slotEncIdxBody_wireCtBounded (ℓ := ℓ) (Pt := Pt) C Dh encPt encT idOf lam nf qSim N _ _ tbl1 hct
    erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    have h1 : out.1.1 = some (hst.1.1.1.1.2 + 1, ct) := eq_pair_fst (eq_pair_fst hout)
    have hHs := eq_pair_fst (eq_pair_snd (eq_pair_fst hout))
    have h2ls : out.1.2.1.1.1.1.2 = hst.1.1.1.1.2 + 1 :=
      congrArg (fun x => x.1.2) (eq_pair_fst (eq_pair_fst hHs))
    have h2ri : out.1.2.1.1.1.2.2 = hst'.1.1.1.2.2 :=
      congrArg (fun x => x.2.2) (eq_pair_fst (eq_pair_fst hHs))
    have h2sk : out.1.2.1.2.2.2.2 = hst'.1.2.2.2.2 := eq_pair_snd (eq_pair_snd (eq_pair_snd (eq_pair_snd hHs)))
    rw [h2ls, h2ri, h2sk, hri]
    refine ⟨⟨Nat.succ_le_succ hLs, le_trans hRi (Nat.mul_le_mul_right _ (Nat.le_succ u)), ?_⟩, fun cv hcv => ?_⟩
    · intro idx h; rw [hskEq] at h
      exact le_trans (hSk idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))
    · rw [h1] at hcv
      have hEqCv := Option.some.inj hcv
      have hcv1 : cv.1 = hst.1.1.1.1.2 + 1 := (eq_pair_fst hEqCv).symm
      have hcv2 : cv.2 = ct := (eq_pair_snd hEqCv).symm
      rw [hcv1, hcv2]
      exact ⟨Nat.succ_le_succ hLs, hctB⟩

attribute [local irreducible] CryptoGames.FSAEAD.Thm5.Costed.challengeBody

/-- Slot `slotChStep` preserves `HybStInv (u + 1)` and bounds `(idx, ct)`. -/
private theorem slotChStep_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim N u : ℕ)
    (am : (Ty.prod (fig8PubAdT (ℓ := ℓ) (Pt := Pt))
      (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote)
    (st : (slotSessStTy ℓ Pt).denote) (hInv : HybStInv u st.1)
    (out : (Ty.prod (.opt (lctT (ℓ := ℓ) (Pt := Pt))) (slotSessStTy ℓ Pt)).denote)
    (hout : out ∈ support ((slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim N).eval
        (.cons am (.cons st .nil)))) :
    HybStInv (u + 1) out.2.1 ∧
    (∀ cv, out.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2) := by
  rcases st with ⟨hst, tbl⟩
  dsimp only [slotChStep] at hout
  rcases mem_support_liftSlotHybStep_local (Dh := Dh) (encPt := encPt) (idOf := idOf) (lam := lam)
      nf qSim _ am hst tbl hout with ⟨⟨⟨optCv, hstOut⟩, tblOut⟩, hrun, hOutEq⟩
  have hOut1 : out.1 = optCv := congrArg Prod.fst hOutEq
  have hOut21 : out.2.1 = hstOut := congrArg (fun x => x.2.1) hOutEq
  rw [hOut1, hOut21]; clear hout hOutEq hOut1 hOut21
  let am0 : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))).denote := am
  let hst0 : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    CryptoGames.FSAEAD.Thm5.Costed.stTy).denote := hst
  have hrun0 := mem_support_sim_eval_of_env_eq (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
    (ρ₂ := Env.cons am0 (Env.cons hst0 Env.nil)) rfl hrun
  erw [compilePureComp_bind_ret_pair_eval] at hrun0
  exact slotChallengeBody_step (Γ := [_, _]) C Dh encPt encT idOf lam nf qSim maxForwardJumps N u
    _ _ tbl hInv.1 hInv.2.1 hInv.2.2 hrun0

/-- Slot `slotCsStep` delegates directly to `realCsStep`. -/
private theorem slotCsStep_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qSim : ℕ) (la : Bool) (u : ℕ)
    (st : (slotSessStTy ℓ Pt).denote) (hInv : HybStInv u st.1)
    (out : (Ty.prod (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt))) (slotSessStTy ℓ Pt)).denote)
    (hout : out ∈ support ((slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la).eval
        (.cons () (.cons st .nil)))) :
    HybStInv (u + 1) out.2.1 ∧
    (∀ sv, out.1 = some sv → (fsSendStOfV (ℓ := ℓ) (Pt := Pt) sv).lastIndex ≤ u) := by
  rcases st with ⟨hst, tbl⟩
  let cs := realCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la
  change out ∈ support ((Comp.bind (.ret (.fst (.var (.succ .zero)))) (.bind (cs.renameM renSwap2)
      (.ret (.pair (.fst (.var .zero))
        (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero)))))))))).eval
    (.cons () (.cons (hst, tbl) .nil))) at hout
  dsimp only [Comp.eval, Expr.eval] at hout
  simp_env_at hout
  simp only [pure_bind, renSwap2_eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
  obtain ⟨⟨optS, hst'⟩, hcs, rfl⟩ := hout
  exact realCsStep_inv C Dh encPt encT idOf lam qSim la u hst hInv (optS, hst') hcs

private theorem slotDeliverBody_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (nf : Bool) (qSim maxSkip N : ℕ) (la : Bool) (u : ℕ) {Γ : List (Ty (fsCostedSig ℓ Pt))}
    (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))).denote ×
      (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy CryptoGames.FSAEAD.Thm5.Costed.stTy).denote)
    (ρ : Env (mapPureCtx (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) (hLs : arg.2.1.1.1.1.2 ≤ u)
    (hRi : arg.2.1.1.1.2.2 ≤ u * (maxSkip + 1)) (hSk : ∀ idx, arg.2.1.2.2.2.2 idx = true → idx ≤ u * (maxSkip + 1))
    {out : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy)).denote ×
      (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) (CryptoGames.FSAEAD.Thm5.Costed.deliverBody
          (I₀ := slotHybI₀ ℓ Pt C encT)
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          maxSkip qSim N N la
          (some (fun iae => Comp.query (I := slotHybI ℓ Pt C encT)
            CryptoGames.OTCCA.Costed.OtccaTag.dec iae)))).eval (.cons arg ρ))).run tbl)) :
    (out.1.2.1.1.1.1.2 ≤ u + 1 ∧ out.1.2.1.1.1.2.2 ≤ (u + 1) * (maxSkip + 1) ∧
     ∀ idx, out.1.2.1.2.2.2.2 idx = true → idx ≤ (u + 1) * (maxSkip + 1)) ∧
    (∀ i optM, out.1.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxSkip + 1)) := by
  rcases arg with ⟨qry, hst⟩
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.deliverBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  split_ifs at hout
  · erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    have h1 : out.1.1 = none := congrArg (fun x => x.1.1) hout
    have h2 : out.1.2 = hst := congrArg (fun x => x.1.2) hout
    rw [h2]
    exact ⟨⟨le_trans hLs (Nat.le_succ u), le_trans hRi (Nat.mul_le_mul_right _ (Nat.le_succ u)),
      fun idx h => le_trans (hSk idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩,
      fun _ _ h => by rw [h1] at h; cases h⟩
  · dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0] at hout
    simp_env_at hout
    split at hout
    · erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      have h1 : out.1.1 = none := congrArg (fun x => x.1.1) hout
      have h2 : out.1.2 = hst := congrArg (fun x => x.1.2) hout
      rw [h2]
      exact ⟨⟨le_trans hLs (Nat.le_succ u), le_trans hRi (Nat.mul_le_mul_right _ (Nat.le_succ u)),
        fun idx h => le_trans (hSk idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩,
        fun _ _ h => by rw [h1] at h; cases h⟩
    · rw [bind_assoc, pure_bind] at hout
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
      obtain ⟨⟨⟨optRes, hst'⟩, tbl1⟩, hrec, hout⟩ := hout
      obtain ⟨hls, hri, hsk, hiB⟩ :=
        slotReceiveBody_step C Dh encPt encT idOf lam nf qSim maxSkip N la u _ _ tbl hRi hSk hrec
      cases optRes with
      | none =>
        try dsimp only at hout
        erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        have h1 : out.1.1 = some (.inl ()) := eq_pair_fst (eq_pair_fst hout)
        have hHs := eq_pair_fst (eq_pair_snd (eq_pair_fst hout))
        have h2ls : out.1.2.1.1.1.1.2 = hst'.1.1.1.1.2 :=
          congrArg (fun x => x.1.2) (eq_pair_fst (eq_pair_fst hHs))
        have h2ri : out.1.2.1.1.1.2.2 = hst'.1.1.1.2.2 :=
          congrArg (fun x => x.2.2) (eq_pair_fst (eq_pair_fst hHs))
        have h2sk : out.1.2.1.2.2.2.2 = hst'.1.2.2.2.2 := eq_pair_snd (eq_pair_snd (eq_pair_snd (eq_pair_snd hHs)))
        rw [h2ls, h2ri, h2sk, hls, hri]
        exact ⟨⟨le_trans hLs (Nat.le_succ u), le_trans hRi (Nat.mul_le_mul_right _ (Nat.le_succ u)), hsk⟩,
          fun _ _ h => by rw [h1] at h; cases Option.some.inj h⟩
      | some im =>
        try dsimp only at hout
        rcases im with ⟨i', m'⟩
        have hi' := hiB i' m' rfl
        erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        have h1 := eq_pair_fst (eq_pair_fst hout)
        have hHs := eq_pair_fst (eq_pair_snd (eq_pair_fst hout))
        have hMeta := congrArg (fun x => x.1.1) hHs
        rw [removeFromTransitE_fst_fst, mkHS_fst_fst_eval] at hMeta
        have h2ls : out.1.2.1.1.1.1.2 = hst'.1.1.1.1.2 := congrArg (fun x => x.1.2) hMeta
        have h2ri : out.1.2.1.1.1.2.2 = (if decide (hst'.1.1.1.2.2 < i' + 1) = true then i' else hst'.1.1.1.2.2) :=
          congrArg (fun x => x.2.2) hMeta
        have hTail := congrArg (fun x => x.2.2.2) hHs
        rw [removeFromTransitE_snd_snd_snd, mkHS_snd_snd_snd_eval] at hTail
        have h2sk : out.1.2.1.2.2.2.2 = hst'.1.2.2.2.2 := congrArg Prod.snd hTail
        rw [h2ls, h2ri, h2sk]
        refine ⟨⟨le_trans (hls ▸ hLs) (Nat.le_succ u), ?_, hsk⟩, fun i0 _ h => ?_⟩
        · have hr0 : hst'.1.1.1.2.2 ≤ (u + 1) * (maxSkip + 1) :=
            le_trans (hri ▸ hRi) (Nat.mul_le_mul_right _ (Nat.le_succ u))
          split_ifs <;> [exact hi'; exact hr0]
        · have hEq : out.1.1 = some (.inr (i0, _)) := h
          rw [h1] at hEq
          have hi0 := Option.some.inj hEq |> Sum.inr.inj |> eq_pair_fst
          change i' = i0 at hi0
          subst hi0; exact hi'

attribute [local irreducible] CryptoGames.FSAEAD.Thm5.Costed.deliverBody

/-- Slot `slotDlStep` preserves `HybStInv (u + 1)` and bounds accepted indices `≤ (u + 1) * (maxForwardJumps + 1)`. -/
private theorem slotDlStep_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim N : ℕ) (la : Bool) (u : ℕ)
    (qry : (Ty.prod (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))).denote)
    (st : (slotSessStTy ℓ Pt).denote) (hInv : HybStInv u st.1)
    (out : (Ty.prod (.opt (fsRrT (ℓ := ℓ) (Pt := Pt) PlainT)) (slotSessStTy ℓ Pt)).denote)
    (hout : out ∈ support ((slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim N la).eval
        (.cons qry (.cons st .nil)))) :
    HybStInv (u + 1) out.2.1 ∧
    (∀ i optM, out.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxForwardJumps + 1)) := by
  rcases st with ⟨hst, tbl⟩
  dsimp only [slotDlStep] at hout
  rcases mem_support_liftSlotHybStep_local (Dh := Dh) (encPt := encPt) (idOf := idOf) (lam := lam)
      nf qSim _ qry hst tbl hout with ⟨⟨⟨optRr, hstOut⟩, tblOut⟩, hrun, hOutEq⟩
  have hOut1 : out.1 = optRr := congrArg Prod.fst hOutEq
  have hOut21 : out.2.1 = hstOut := congrArg (fun x => x.2.1) hOutEq
  rw [hOut1, hOut21]; clear hout hOutEq hOut1 hOut21
  let qry0 : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))).denote := qry
  let hst0 : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    CryptoGames.FSAEAD.Thm5.Costed.stTy).denote := hst
  have hrun0 := mem_support_sim_eval_of_env_eq (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
    (ρ₂ := Env.cons qry0 (Env.cons hst0 Env.nil)) rfl hrun
  erw [compilePureComp_bind_ret_pair_eval] at hrun0
  exact slotDeliverBody_step (Γ := [_, _]) C Dh encPt encT idOf lam nf qSim maxForwardJumps N la u
    _ _ tbl hInv.1 hInv.2.1 hInv.2.2 hrun0

private theorem slotInjectBody_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (nf : Bool) (qSim maxSkip N : ℕ) (la : Bool) (u : ℕ) {Γ : List (Ty (fsCostedSig ℓ Pt))}
    (arg : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))).denote ×
      (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy CryptoGames.FSAEAD.Thm5.Costed.stTy).denote)
    (ρ : Env (mapPureCtx (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ))
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) (hLs : arg.2.1.1.1.1.2 ≤ u)
    (hRi : arg.2.1.1.1.2.2 ≤ u * (maxSkip + 1)) (hSk : ∀ idx, arg.2.1.2.2.2.2 idx = true → idx ≤ u * (maxSkip + 1))
    {out : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy)).denote ×
      (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) (CryptoGames.FSAEAD.Thm5.Costed.injectBody
          (I₀ := slotHybI₀ ℓ Pt C encT)
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          maxSkip qSim N N la
          (some (fun iae => Comp.query (I := slotHybI ℓ Pt C encT)
            CryptoGames.OTCCA.Costed.OtccaTag.dec iae)))).eval (.cons arg ρ))).run tbl)) :
    (out.1.2.1.1.1.1.2 ≤ u + 1 ∧ out.1.2.1.1.1.2.2 ≤ (u + 1) * (maxSkip + 1) ∧
     ∀ idx, out.1.2.1.2.2.2.2 idx = true → idx ≤ (u + 1) * (maxSkip + 1)) ∧
    (∀ i optM, out.1.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxSkip + 1)) := by
  rcases arg with ⟨qry, hst⟩
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.injectBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, Comp.eval] at hout
  split_ifs at hout
  · erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    have h1 : out.1.1 = none := congrArg (fun x => x.1.1) hout
    have h2 : out.1.2 = hst := congrArg (fun x => x.1.2) hout
    rw [h2]
    exact ⟨⟨le_trans hLs (Nat.le_succ u), le_trans hRi (Nat.mul_le_mul_right _ (Nat.le_succ u)),
      fun idx h => le_trans (hSk idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩,
      fun _ _ h => by rw [h1] at h; cases h⟩
  · rw [bind_assoc, pure_bind] at hout
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
    obtain ⟨⟨⟨optRes, hst'⟩, tbl1⟩, hrec, hout⟩ := hout
    obtain ⟨hls, hri, hsk, hiB⟩ :=
      slotReceiveBody_step C Dh encPt encT idOf lam nf qSim maxSkip N la u _ _ tbl hRi hSk hrec
    cases optRes with
    | none =>
      try dsimp only at hout
      erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      have h1 : out.1.1 = some (.inl ()) := eq_pair_fst (eq_pair_fst hout)
      have h2 : out.1.2 = hst' := eq_pair_snd (eq_pair_fst hout)
      rw [h2, hls, hri]
      exact ⟨⟨le_trans hLs (Nat.le_succ u), le_trans hRi (Nat.mul_le_mul_right _ (Nat.le_succ u)), hsk⟩,
        fun _ _ h => by rw [h1] at h; cases Option.some.inj h⟩
    | some im =>
      try dsimp only at hout
      rcases im with ⟨i', m'⟩
      have hi' := hiB i' m' rfl
      erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      have h1 := eq_pair_fst (eq_pair_fst hout)
      have hHs := eq_pair_fst (eq_pair_snd (eq_pair_fst hout))
      have hMeta := congrArg (fun x => x.1.1) hHs
      rw [removeFromTransitE_fst_fst, mkHS_fst_fst_eval] at hMeta
      have h2ls : out.1.2.1.1.1.1.2 = hst'.1.1.1.1.2 := congrArg (fun x => x.1.2) hMeta
      have h2ri : out.1.2.1.1.1.2.2 = (if decide (hst'.1.1.1.2.2 < i' + 1) = true then i' else hst'.1.1.1.2.2) :=
        congrArg (fun x => x.2.2) hMeta
      have hTail := congrArg (fun x => x.2.2.2) hHs
      rw [removeFromTransitE_snd_snd_snd, mkHS_snd_snd_snd_eval] at hTail
      have h2sk : out.1.2.1.2.2.2.2 = hst'.1.2.2.2.2 := congrArg Prod.snd hTail
      rw [h2ls, h2ri, h2sk]
      refine ⟨⟨le_trans (hls ▸ hLs) (Nat.le_succ u), ?_, hsk⟩, fun i0 _ h => ?_⟩
      · have hr0 : hst'.1.1.1.2.2 ≤ (u + 1) * (maxSkip + 1) :=
          le_trans (hri ▸ hRi) (Nat.mul_le_mul_right _ (Nat.le_succ u))
        split_ifs <;> [exact hi'; exact hr0]
      · have hEq : out.1.1 = some (.inr (i0, _)) := h
        rw [h1] at hEq
        have hi0 := Option.some.inj hEq |> Sum.inr.inj |> eq_pair_fst
        change i' = i0 at hi0
        subst hi0; exact hi'

attribute [local irreducible] CryptoGames.FSAEAD.Thm5.Costed.injectBody

/-- Slot `slotIjStep` preserves `HybStInv (u + 1)` and bounds accepted indices `≤ (u + 1) * (maxForwardJumps + 1)`. -/
private theorem slotIjStep_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim N : ℕ) (la : Bool) (u : ℕ)
    (qry : (Ty.prod (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))).denote)
    (st : (slotSessStTy ℓ Pt).denote) (hInv : HybStInv u st.1)
    (out : (Ty.prod (.opt (fsRrT (ℓ := ℓ) (Pt := Pt) PlainT)) (slotSessStTy ℓ Pt)).denote)
    (hout : out ∈ support ((slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim N la).eval
        (.cons qry (.cons st .nil)))) :
    HybStInv (u + 1) out.2.1 ∧
    (∀ i optM, out.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxForwardJumps + 1)) := by
  rcases st with ⟨hst, tbl⟩
  dsimp only [slotIjStep] at hout
  rcases mem_support_liftSlotHybStep_local (Dh := Dh) (encPt := encPt) (idOf := idOf) (lam := lam)
      nf qSim _ qry hst tbl hout with ⟨⟨⟨optRr, hstOut⟩, tblOut⟩, hrun, hOutEq⟩
  have hOut1 : out.1 = optRr := congrArg Prod.fst hOutEq
  have hOut21 : out.2.1 = hstOut := congrArg (fun x => x.2.1) hOutEq
  rw [hOut1, hOut21]; clear hout hOutEq hOut1 hOut21
  let qry0 : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))).denote := qry
  let hst0 : (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
    CryptoGames.FSAEAD.Thm5.Costed.stTy).denote := hst
  have hrun0 := mem_support_sim_eval_of_env_eq (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
    (ρ₂ := Env.cons qry0 (Env.cons hst0 Env.nil)) rfl hrun
  erw [compilePureComp_bind_ret_pair_eval] at hrun0
  exact slotInjectBody_step (Γ := [_, _]) C Dh encPt encT idOf lam nf qSim maxForwardJumps N la u
    _ _ tbl hInv.1 hInv.2.1 hInv.2.2 hrun0

/-! ## 2. `runLazyPubSess` & `routerQueryMacro` Raw Answer Invariant -/

/-- `BitCodec`-free raw answer invariant guaranteed by `runLazyPubSess` on simulated sessions. -/
@[expose] def RouterRawAns (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (u : ℕ) :
    (g : FSAEADTag) → ((fsaeadHeaderIface ℓ Pt).dom g).denote → ((fsaeadHeaderIface ℓ Pt).cod g).denote → Prop
  | .tr, _, optCv => ∀ cv, optCv = some cv →
      (lctOfV (ℓ := ℓ) (Pt := Pt) cv).1 ≤ u + 1 ∧
      (lctOfV (ℓ := ℓ) (Pt := Pt) cv).2.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24)
  | .ch, _, optCv => ∀ cv, optCv = some cv →
      (lctOfV (ℓ := ℓ) (Pt := Pt) cv).1 ≤ u + 1 ∧
      (lctOfV (ℓ := ℓ) (Pt := Pt) cv).2.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24)
  | .cs, _, optSv => ∀ sv, optSv = some sv →
      (fsSendStOfV (ℓ := ℓ) (Pt := Pt) sv).lastIndex ≤ u
  | .cr, _, optSR => optSR = none
  | .dl, (_, cvIn), optRr =>
      ∀ i optPm,
        Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
          (fun pm => (lpubOfV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2))) optRr =
          some (ReceiveResult.accepted i optPm) →
        i ≤ (u + 1) * (maxForwardJumps + 1) ∧
        (∀ pm, optPm = some pm → lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2 = some pm.1)
  | .ij, (_, cvIn), optRr =>
      ∀ i optPm,
        Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
          (fun pm => (lpubOfV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2))) optRr =
          some (ReceiveResult.accepted i optPm) →
        i ≤ (u + 1) * (maxForwardJumps + 1) ∧
        (∀ pm, optPm = some pm → lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2 = some pm.1)

/-- Generic `runLazyPubSess` step lemma unifying real and slot session wrappers. -/
private theorem runLazyPubSess_step_raw {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) {sTy : Ty (atomicSig ℓ Pt)} (SInv : ℕ → sTy.denote → Prop)
    (hSMono : ∀ {u₁ u₂ s}, u₁ ≤ u₂ → SInv u₁ s → SInv u₂ s)
    (mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy)
    (trS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy))
    (chS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy))
    (csS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt fsSendStT) sTy))
    (crS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy))
    (dlS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy))
    (ijS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy))
    (hInit : ∀ s0 ∈ support (mkInit.eval .nil), SInv 0 s0) (u : ℕ)
    (hTr : ∀ am s0, SInv u s0 → ∀ o ∈ support (trS.eval (.cons am (.cons s0 .nil))),
      SInv (u + 1) o.2 ∧ ∀ cv, o.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2)
    (hCh : ∀ am s0, SInv u s0 → ∀ o ∈ support (chS.eval (.cons am (.cons s0 .nil))),
      SInv (u + 1) o.2 ∧ ∀ cv, o.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2)
    (hCs : ∀ s0, SInv u s0 → ∀ o ∈ support (csS.eval (.cons () (.cons s0 .nil))),
      SInv (u + 1) o.2 ∧ ∀ sv, o.1 = some sv → (fsSendStOfV (ℓ := ℓ) (Pt := Pt) sv).lastIndex ≤ u)
    (hCr : ∀ s0, SInv u s0 → ∀ o ∈ support (crS.eval (.cons () (.cons s0 .nil))), SInv (u + 1) o.2 ∧ o.1 = none)
    (hDl : ∀ qry s0, SInv u s0 → ∀ o ∈ support (dlS.eval (.cons qry (.cons s0 .nil))),
      SInv (u + 1) o.2 ∧ ∀ i optM, o.1 = some (.inr (i, optM)) →
        i ≤ (u + 1) * (maxForwardJumps + 1))
    (hIj : ∀ qry s0, SInv u s0 → ∀ o ∈ support (ijS.eval (.cons qry (.cons s0 .nil))),
      SInv (u + 1) o.2 ∧ ∀ i optM, o.1 = some (.inr (i, optM)) →
        i ≤ (u + 1) * (maxForwardJumps + 1))
    (g : FSAEADTag) (payload : ((fsaeadHeaderIface ℓ Pt).dom g).denote)
    (entry : Bool × Option sTy.denote) (hEntry : ∀ s0, entry.2 = some s0 → SInv u s0)
    {out : ((fsaeadHeaderIface ℓ Pt).cod g).denote × (Bool × Option sTy.denote)} (hout : out ∈ support
      ((runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g).eval
        (.cons payload (.cons entry .nil)))) :
    (∀ s', out.2.2 = some s' → SInv (u + 1) s') ∧ RouterRawAns ℓ Pt u g payload out.1 := by
  have hEns : ∀ {Δ} (ρ' : Env Δ) {s0 : sTy.denote},
      s0 ∈ support (((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM renId1).eval
        (.cons entry.2 ρ')) → SInv u s0 := by
    intro Δ ρ' s0 hmem
    rw [renId1_eval] at hmem
    rcases he : entry.2 with _ | sExisting
    · rw [he] at hmem
      dsimp only [ensureSessInit, Comp.eval, Expr.eval, Env.get] at hmem
      rw [renEmpty_eval] at hmem
      exact hSMono (Nat.zero_le u) (hInit s0 hmem)
    · rw [he] at hmem
      simp only [ensureSessInit, Comp.eval, Expr.eval, Env.get, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact hEntry _ he
  cases g with
  | tr =>
    rcases payload with ⟨hdr, pv, m⟩
    dsimp only [runLazyPubSess, Comp.eval, Expr.eval, Env.get, Ty.denote] at hout
    simp only [pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨s0, hs0, o, ho, rfl⟩ := hout
    rw [renId2_eval] at ho
    obtain ⟨hS', hCv⟩ := hTr _ s0 (hEns _ hs0) o ho
    refine ⟨fun s' hs' => by injection hs' with hs'; subst hs'; exact hS', fun cv hcv => ?_⟩
    obtain ⟨hIdx, hW⟩ := hCv cv hcv
    exact ⟨hIdx, wireSaltCtOfV_ser_len hW⟩
  | ch =>
    rcases payload with ⟨hdr, ⟨pv0, m0⟩, ⟨pv1, m1⟩⟩
    dsimp only [runLazyPubSess, Comp.eval, Expr.eval, Env.get, Ty.denote] at hout
    simp only [pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨s0, hs0, o, ho, rfl⟩ := hout
    rw [renId2_eval] at ho
    obtain ⟨hS', hCv⟩ := hCh _ s0 (hEns _ hs0) o ho
    refine ⟨fun s' hs' => by injection hs' with hs'; subst hs'; exact hS', fun cv hcv => ?_⟩
    obtain ⟨hIdx, hW⟩ := hCv cv hcv
    exact ⟨hIdx, wireSaltCtOfV_ser_len hW⟩
  | cs =>
    dsimp only [runLazyPubSess, Comp.eval, Expr.eval, Env.get, Ty.denote] at hout
    simp only [pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨s0, hs0, o, ho, rfl⟩ := hout
    rw [renUnit2_eval] at ho
    obtain ⟨hS', hSv⟩ := hCs s0 (hEns _ hs0) o ho
    exact ⟨fun s' hs' => by injection hs' with hs'; subst hs'; exact hS', hSv⟩
  | cr =>
    dsimp only [runLazyPubSess, Comp.eval, Expr.eval, Env.get, Ty.denote] at hout
    simp only [pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨s0, hs0, o, ho, rfl⟩ := hout
    rw [renUnit2_eval] at ho
    obtain ⟨hS', hNone⟩ := hCr s0 (hEns _ hs0) o ho
    exact ⟨fun s' hs' => by injection hs' with hs'; subst hs'; exact hS', hNone⟩
  | dl =>
    rcases payload with ⟨hdr, cvIn⟩
    dsimp only [runLazyPubSess, Comp.eval, Ty.denote] at hout
    have hpub : (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (lPubOfExpr ℓ Pt C encT (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
          (.snd (.snd (.var .zero))))).eval (.cons (hdr, cvIn) (.cons entry .nil)) =
        (lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2).map
          (lpubV (ℓ := ℓ) (Pt := Pt)) := by
      rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam), lPubOfExpr_eval]; rfl
    rw [hpub] at hout
    cases hp : lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2 with
    | none =>
      rw [hp] at hout
      dsimp only [Option.map, Comp.eval, Expr.eval] at hout
      simp only [get_cons_zero, get_cons_succ] at hout
      erw [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact ⟨fun s' hs' => hSMono (Nat.le_succ u) (hEntry s' hs'), fun _ _ h => by cases h⟩
    | some pub =>
      rw [hp] at hout
      dsimp only [Option.map, Comp.eval, Expr.eval, Ty.denote] at hout
      simp only [get_cons_zero, get_cons_succ] at hout
      erw [pure_bind, mem_support_bind_iff] at hout
      obtain ⟨s0, hs0, hout⟩ := hout
      erw [pure_bind, mem_support_bind_iff] at hout
      obtain ⟨o, ho, hout⟩ := hout
      erw [pure_bind, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      rw [renId2_eval] at ho
      obtain ⟨hS', hAcc⟩ := hDl _ s0 (hEns _ hs0) o ho
      refine ⟨fun s' hs' => by injection hs' with hs'; subst hs'; exact hS', ?_⟩
      intro i optPm hdec
      rcases ho1 : o.1 with _ | (_ | ⟨i0, optM0⟩)
      · rw [ho1] at hdec; cases hdec
      · rw [ho1] at hdec; cases hdec
      · have hi0 := hAcc i0 optM0 ho1
        rw [ho1] at hdec
        cases optM0 with
        | none =>
          dsimp only [mapRrWithPubExpr, Expr.eval, Option.map, fsRrDec] at hdec
          injection hdec with hrr; injection hrr with hiEq hpmEq
          subst hiEq hpmEq
          exact ⟨hi0, fun _ h => by cases h⟩
        | some m' =>
          dsimp only [mapRrWithPubExpr, Expr.eval, Option.map, fsRrDec] at hdec
          simp only [get_cons_zero] at hdec
          rw [exprWk1_eval, exprWk1_eval, exprWk1_eval] at hdec
          dsimp only [Expr.eval] at hdec
          simp only [get_cons_zero, get_cons_succ] at hdec
          rw [lpubOfV_lpubV] at hdec
          injection hdec with hrr; injection hrr with hiEq hpmEq
          subst hiEq hpmEq
          refine ⟨hi0, fun pm hpm => ?_⟩
          injection hpm with hpm; subst hpm
          exact hp
  | ij =>
    rcases payload with ⟨hdr, cvIn⟩
    dsimp only [runLazyPubSess, Comp.eval, Ty.denote] at hout
    have hpub : (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (lPubOfExpr ℓ Pt C encT (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
          (.snd (.snd (.var .zero))))).eval (.cons (hdr, cvIn) (.cons entry .nil)) =
        (lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2).map
          (lpubV (ℓ := ℓ) (Pt := Pt)) := by
      rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam), lPubOfExpr_eval]; rfl
    rw [hpub] at hout
    cases hp : lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2 with
    | none =>
      rw [hp] at hout
      dsimp only [Option.map, Comp.eval, Expr.eval] at hout
      simp only [get_cons_zero, get_cons_succ] at hout
      erw [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      refine ⟨fun s' hs' => hSMono (Nat.le_succ u) (hEntry s' hs'), ?_⟩
      by_cases hb : entry.1 = true <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] <;>
        intro _ _ h <;> cases h
    | some pub =>
      rw [hp] at hout
      dsimp only [Option.map, Comp.eval, Expr.eval, Ty.denote] at hout
      simp only [get_cons_zero, get_cons_succ] at hout
      erw [pure_bind, mem_support_bind_iff] at hout
      obtain ⟨s0, hs0, hout⟩ := hout
      erw [pure_bind, mem_support_bind_iff] at hout
      obtain ⟨o, ho, hout⟩ := hout
      erw [pure_bind, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      rw [renId2_eval] at ho
      obtain ⟨hS', hAcc⟩ := hIj _ s0 (hEns _ hs0) o ho
      refine ⟨fun s' hs' => by injection hs' with hs'; subst hs'; exact hS', ?_⟩
      intro i optPm hdec
      rcases ho1 : o.1 with _ | (_ | ⟨i0, optM0⟩)
      · rw [ho1] at hdec; cases hdec
      · rw [ho1] at hdec; cases hdec
      · have hi0 := hAcc i0 optM0 ho1
        rw [ho1] at hdec
        cases optM0 with
        | none =>
          dsimp only [mapRrWithPubExpr, Expr.eval, Option.map, fsRrDec] at hdec
          injection hdec with hrr; injection hrr with hiEq hpmEq
          subst hiEq hpmEq
          exact ⟨hi0, fun _ h => by cases h⟩
        | some m' =>
          dsimp only [mapRrWithPubExpr, Expr.eval, Option.map, fsRrDec] at hdec
          simp only [get_cons_zero] at hdec
          rw [exprWk1_eval, exprWk1_eval, exprWk1_eval] at hdec
          dsimp only [Expr.eval] at hdec
          simp only [get_cons_zero, get_cons_succ] at hdec
          rw [lpubOfV_lpubV] at hdec
          injection hdec with hrr; injection hrr with hiEq hpmEq
          subst hiEq hpmEq
          refine ⟨hi0, fun pm hpm => ?_⟩
          injection hpm with hpm; subst hpm
          exact hp

/-- Per-session router table invariant after `u` multi-session queries. -/
def RouterStInv (ℓ : ℕ) (Pt : Type) (u : ℕ) (rSt : (routerStTy ℓ Pt).denote) : Prop :=
  (∀ s hst, (rSt.1 s).2 = some hst → HybStInv u hst) ∧
  (∀ s st, (rSt.2 s).2 = some st → HybStInv u st.1)

theorem RouterStInv.mono {ℓ : ℕ} {Pt : Type} {u₁ u₂ : ℕ} {rSt : (routerStTy ℓ Pt).denote}
    (hu : u₁ ≤ u₂) (h : RouterStInv ℓ Pt u₁ rSt) : RouterStInv ℓ Pt u₂ rSt :=
  ⟨fun s hst hs => (h.1 s hst hs).mono hu, fun s st hs => (h.2 s st hs).mono hu⟩

theorem RouterStInv.init (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    RouterStInv ℓ Pt 0
      ((initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])).eval (.cons (t := .unit) () .nil)) := by
  refine ⟨?_, ?_⟩
  · intro _ _ h
    dsimp only [initRouterStExpr, emptySaltSlotAtomExpr, Expr.eval] at h
    cases h
  · intro _ _ h
    dsimp only [initRouterStExpr, emptySaltSlotAtomExpr, Expr.eval] at h
    cases h

theorem routerQueryMacro_eval_same {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (stage la : Bool) (j qR : ℕ) (g : FSHdrTag)
    (payload : ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote) (rSt : (routerStTy ℓ Pt).denote) :
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
      (.cons (j, payload) (.cons rSt .nil)) =
      (((fsaeadHeaderIface ℓ Pt).dec (toFsTag g) payload <$>
          query ((fsaeadHeaderIface ℓ Pt).enc (toFsTag g) payload)) >>=
        fun v => pure (v, rSt)) := by
  dsimp only [routerQueryMacro]
  change (if decide (j = j) = true then _ else _) = _
  have hjj : decide (j = j) = true := decide_eq_true rfl
  rw [hjj]
  simp only [↓reduceIte]
  rfl

private abbrev SlotStInv {ℓ : ℕ} {Pt : Type} (u : ℕ) (st : (slotSessStTy ℓ Pt).denote) : Prop := HybStInv u st.1

private theorem routerRealLazy_step_raw {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (la : Bool) (sIdx qSim mSlotR u : ℕ)
    {rSt : (routerStTy ℓ Pt).denote} (hrSt : RouterStInv ℓ Pt u rSt)
    (g0 : FSAEADTag) (pl0 : ((fsaeadHeaderIface ℓ Pt).dom g0).denote)
    {z : ((fsaeadHeaderIface ℓ Pt).cod g0).denote × (Bool × Option (hybSessStTy ℓ Pt).denote)}
    (hz : z ∈ support ((runLazyPubSess ℓ Pt C Dh encPt encT lam (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
      (realTrStep ℓ Pt C Dh encPt encT idOf lam mSlotR mSlotR)
      (realChStep ℓ Pt C Dh encPt encT idOf lam mSlotR mSlotR)
      (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la)
      (realCrStep ℓ Pt C Dh encPt encT lam)
      (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim mSlotR mSlotR la)
      (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim mSlotR mSlotR la) g0).eval
      (.cons pl0 (.cons (rSt.1 sIdx) .nil)))) :
    RouterStInv ℓ Pt (u + 1) (fun k => if k = sIdx then z.2 else rSt.1 k, rSt.2) ∧
    RouterRawAns ℓ Pt u g0 pl0 z.1 := by
  have hStep := runLazyPubSess_step_raw (sTy := hybSessStTy ℓ Pt) C Dh encPt encT lam
    HybStInv (fun hu h => h.mono hu)
    (initRealSessComp ℓ Pt C Dh encPt encT idOf lam) (realTrStep ℓ Pt C Dh encPt encT idOf lam mSlotR mSlotR)
    (realChStep ℓ Pt C Dh encPt encT idOf lam mSlotR mSlotR) (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la)
    (realCrStep ℓ Pt C Dh encPt encT lam) (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim mSlotR mSlotR la)
    (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim mSlotR mSlotR la)
    (fun _ h => initRealSessComp_inv C Dh encPt encT idOf lam h) u
    (fun am s0 h o ho => realTrStep_inv C Dh encPt encT idOf lam mSlotR u am s0 h o ho)
    (fun am s0 h o ho => realChStep_inv C Dh encPt encT idOf lam mSlotR u am s0 h o ho)
    (fun s0 h o ho => realCsStep_inv C Dh encPt encT idOf lam qSim la u s0 h o ho) (fun _ h o ho => by
      dsimp only [realCrStep, Comp.eval, Expr.eval] at ho
      simp_env_at ho
      simp only [support_pure, Set.mem_singleton_iff] at ho
      subst ho; exact ⟨h.mono (Nat.le_succ u), rfl⟩)
    (fun qry s0 h o ho => realDlStep_inv C Dh encPt encT idOf lam qSim mSlotR la u qry s0 h o ho)
    (fun qry s0 h o ho => realIjStep_inv C Dh encPt encT idOf lam qSim mSlotR la u qry s0 h o ho)
    g0 pl0 (rSt.1 sIdx) (hrSt.1 sIdx) hz
  refine ⟨⟨fun k hst hk => ?_, (hrSt.mono (Nat.le_succ u)).2⟩, hStep.2⟩
  by_cases hks : k = sIdx
  · subst hks; simp only [↓reduceIte] at hk; exact hStep.1 hst hk
  · simp only [hks, ↓reduceIte] at hk; exact (hrSt.1 k hst hk).mono (Nat.le_succ u)

private theorem routerSlotLazy_step_raw {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (stage la : Bool) (sIdx qSim N u : ℕ)
    {rSt : (routerStTy ℓ Pt).denote} (hrSt : RouterStInv ℓ Pt u rSt)
    (g0 : FSAEADTag) (pl0 : ((fsaeadHeaderIface ℓ Pt).dom g0).denote)
    {z : ((fsaeadHeaderIface ℓ Pt).cod g0).denote × (Bool × Option (slotSessStTy ℓ Pt).denote)}
    (hz : z ∈ support ((runLazyPubSess ℓ Pt C Dh encPt encT lam
      (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
      (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
      (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
      (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la)
      (slotCrStep ℓ Pt C Dh encPt encT lam)
      (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
      (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) g0).eval
      (.cons pl0 (.cons (rSt.2 sIdx) .nil)))) :
    RouterStInv ℓ Pt (u + 1) (rSt.1, fun k => if k = sIdx then z.2 else rSt.2 k) ∧
    RouterRawAns ℓ Pt u g0 pl0 z.1 := by
  have hInit : ∀ s0 ∈ support ((initSlotSessComp ℓ Pt C Dh encPt encT
      (idOf := idOf) (lam := lam)).eval .nil), SlotStInv 0 s0 :=
    fun _ h => initSlotSessComp_inv C Dh encPt encT idOf lam h
  have hTr := slotTrStep_inv (ℓ := ℓ) (Pt := Pt) C Dh encPt encT idOf lam stage qSim N u
  have hCh := slotChStep_inv (ℓ := ℓ) (Pt := Pt) C Dh encPt encT idOf lam stage qSim N u
  have hCs := slotCsStep_inv (ℓ := ℓ) (Pt := Pt) C Dh encPt encT idOf lam qSim la u
  have hCr : ∀ s0, SlotStInv u s0 →
      ∀ o ∈ support ((slotCrStep ℓ Pt C Dh encPt encT lam).eval (.cons () (.cons s0 .nil))),
        SlotStInv (u + 1) o.2 ∧ o.1 = none := fun _ h o ho => by
    dsimp only [slotCrStep, Comp.eval, Expr.eval] at ho
    simp_env_at ho
    simp only [support_pure, Set.mem_singleton_iff] at ho
    subst ho; exact ⟨h.mono (Nat.le_succ u), rfl⟩
  have hDl := slotDlStep_inv (ℓ := ℓ) (Pt := Pt) C Dh encPt encT idOf lam stage qSim N la u
  have hIj := slotIjStep_inv (ℓ := ℓ) (Pt := Pt) C Dh encPt encT idOf lam stage qSim N la u
  have hStep := runLazyPubSess_step_raw (ℓ := ℓ) (Pt := Pt) (sTy := slotSessStTy ℓ Pt)
    C Dh encPt encT lam SlotStInv (fun hu h => h.mono hu)
    (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
    (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
    (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
    (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la)
    (slotCrStep ℓ Pt C Dh encPt encT lam)
    (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
    (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
    hInit u hTr hCh hCs hCr hDl hIj g0 pl0 (rSt.2 sIdx) (hrSt.2 sIdx) hz
  refine ⟨⟨(hrSt.mono (Nat.le_succ u)).1, fun k st hk => ?_⟩, hStep.2⟩
  by_cases hks : k = sIdx
  · subst hks; simp only [↓reduceIte] at hk; exact hStep.1 st hk
  · simp only [hks, ↓reduceIte] at hk; exact (hrSt.2 k st hk).mono (Nat.le_succ u)

/-- For any simulated session `sIdx ≠ j`, `routerQueryMacro` advances `RouterStInv u` to
`RouterStInv (u + 1)` and guarantees `RouterRawAns ℓ Pt u`. -/
theorem routerQueryMacro_step_raw {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qR sIdx u : ℕ) (hNe : sIdx ≠ j)
    (g : FSHdrTag) (payload : ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote)
    {rSt : (routerStTy ℓ Pt).denote} (hrSt : RouterStInv ℓ Pt u rSt)
    {y : ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote × (routerStTy ℓ Pt).denote}
    (hy : y ∈ support ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
      stage la j qR g).eval (.cons (sIdx, payload) (.cons rSt .nil)))) :
    RouterStInv ℓ Pt (u + 1) y.2 ∧ RouterRawAns ℓ Pt u (toFsTag g) payload y.1 := by
  have hRealOrSlot : (stage = false ∧ j < sIdx) ∨ (stage = true ∧ sIdx < j) ∨
      (stage = false ∧ sIdx < j) ∨ (stage = true ∧ j < sIdx) := by
    cases stage <;>
      rcases lt_trichotomy sIdx j with hlt | rfl | hgt <;>
      [exact Or.inr (Or.inr (Or.inl ⟨rfl, hlt⟩)); exact absurd rfl hNe;
       exact Or.inl ⟨rfl, hgt⟩;
       exact Or.inr (Or.inl ⟨rfl, hlt⟩); exact absurd rfl hNe;
       exact Or.inr (Or.inr (Or.inr ⟨rfl, hgt⟩))]
  have hne : decide (sIdx = j) = false := decide_eq_false hNe
  rcases hRealOrSlot with ⟨rfl, hgt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
  · have hnotlt : decide (sIdx < j) = false := decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hgt))
    dsimp only [routerQueryMacro] at hy
    change y ∈ support (if decide (sIdx = j) = true then _ else _) at hy
    rw [hne] at hy; simp only [Bool.false_eq_true, ↓reduceIte] at hy
    change y ∈ support (if decide (sIdx < j) = true then _ else _) at hy
    rw [hnotlt] at hy
    simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, Env.get, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [renId2_eval] at hz
    exact routerRealLazy_step_raw C Dh encPt encT idOf lam la sIdx (2 * qR + 4) 0 u hrSt (toFsTag g) payload hz
  · have hlt' : decide (sIdx < j) = true := decide_eq_true hlt
    dsimp only [routerQueryMacro] at hy
    change y ∈ support (if decide (sIdx = j) = true then _ else _) at hy
    rw [hne] at hy; simp only [Bool.false_eq_true, ↓reduceIte] at hy
    change y ∈ support (if decide (sIdx < j) = true then _ else _) at hy
    rw [hlt'] at hy
    simp only [↓reduceIte, Comp.eval, Expr.eval, Env.get, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [renId2_eval] at hz
    exact routerRealLazy_step_raw C Dh encPt encT idOf lam la sIdx (2 * qR + 4)
      (authHopCutoff maxForwardJumps qR la) u hrSt (toFsTag g) payload hz
  · have hlt' : decide (sIdx < j) = true := decide_eq_true hlt
    dsimp only [routerQueryMacro] at hy
    change y ∈ support (if decide (sIdx = j) = true then _ else _) at hy
    rw [hne] at hy; simp only [Bool.false_eq_true, ↓reduceIte] at hy
    change y ∈ support (if decide (sIdx < j) = true then _ else _) at hy
    rw [hlt'] at hy
    simp only [↓reduceIte, Comp.eval, Expr.eval, Env.get, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [renId2_eval] at hz
    exact routerSlotLazy_step_raw C Dh encPt encT idOf lam false la sIdx (2 * qR + 4)
      (authHopCutoff maxForwardJumps qR la) u hrSt (toFsTag g) payload hz
  · have hnotlt : decide (sIdx < j) = false := decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hgt))
    dsimp only [routerQueryMacro] at hy
    change y ∈ support (if decide (sIdx = j) = true then _ else _) at hy
    rw [hne] at hy; simp only [Bool.false_eq_true, ↓reduceIte] at hy
    change y ∈ support (if decide (sIdx < j) = true then _ else _) at hy
    rw [hnotlt] at hy
    simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, Env.get, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [renId2_eval] at hz
    exact routerSlotLazy_step_raw C Dh encPt encT idOf lam true la sIdx (2 * qR + 4)
      (authHopCutoff maxForwardJumps qR la) u hrSt (toFsTag g) payload hz

end Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter
