/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Canonical `Auth.int` Honest-Run State & Response-Length Certificate (`PqCanonAuthIntHonest`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Constructs `auHmHonestReachG` and `auHmHonestReach` directly on `canonAuHmR S b w hw0`, polymorphic
over any `D : AuHmDynReachG` from `PqCanonAuthIntSim`:

1. **`supportWhere` + `reSampC` + `canonPrfHmacC` Honest-Answer Reduction (§1):**
   Reduces `supportWhere (IntAnsHonest ...)` on `canonAuHmR S b w hw0` to `gsupp pqPrfHmacIface hmHonAns`
   on the uncanonicalized `prfHmac1KeyKindProgH S b`.
2. **Self-Contained Non-Indexed `HVal` Byte-Bound Abstract Interpreter (§2–§3):**
   Tracks `VTag × ℕ` byte-length bounds (`zero`, `pt := n / 18`, `ct := (n - 14000) / 9`,
   `both := max pt ct`) across both `Comp pqAtomicOps pqPrfHmacIface` (`evalHonC`) and legacy
   `Comp pqxdhOps pqPrimIface` (`evalLegC`), discharging `init`, all 5 offline base arms, all 4
   online pre-steps (`hmSendKC`, `hmRecvKC`), and `hmPostRunC` by `rfl`, paired with `RoBothExInv`
   for the `O(log cap)` shadow RO arms and post-step `syncRoBothC`.
3. **Early-Reject Lemmas (`m0.length ≠ m1.length` on `send*`, `KVal` `rfl` checker for
   `kemCt.length ≠ 1568` on `recv*`) & Encoded `AuthResponse` Bit-Length `≤ n` (§4–§5).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntHonest

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec instBitCodecBool instBitCodecList instBitCodecNat
  instBitCodecOption instBitCodecProd instBitCodecSum instBitCodecUInt8 instBitCodecUnit
  instBitCodecVector)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp CostedReduction Env Expr GameCodec Iface Ops
  PB Sig Ty UniformSamplerTag Var anyML bundleOfV bundleV consumeFirstML drKeyT findML foldML iterM
  mapML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery AuthResponse Bytes DRKey PreKeyBundleInput PreKeyMsg
  PrimBaseSpec PrimQuery Primitives QueryBudget Setup CryptoWellFormedPrimitivesδ authMaxMsgLen
  authMaxWireLen authSpec kyberCtLen kyberPkLen prfHmacSpec primImpl primSpec word256ToBytes)
open _root_.SignalPqxdh.NativeCodecs (enc instBitCodecAuthQuery instBitCodecAuthResponse
  instBitCodecDRKey instBitCodecHandshakeHdr instBitCodecPreKeyBundleInput instBitCodecPreKeyMsg)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec authQenc authRT authRdec
  hmacPrfOracle msgKeysT pqAuthPrimIface pqPrfHmacIface preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted (B PSamp PTag pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (authHybridStateFixedTy idealShadowTy
  liftPrimComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmPostHC hmRecvPrepC hmStTy muStTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface aiAuthPrim aiPrfHmac aop compRename
  embedCtx embedTy embedVar exprRename exprRename_eval liftRen mapAuthPrimQuery mapAuthPrimTag
  mapComp mapExpr mapOpExpr mapSamp tlAuthPrim tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authBaseAtomicTy authFixedAtomicTy authFixedShadowStTy
  authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy corruptFixedKB
  dispatchAuthQ emptyRoBothAvlE fixedHasWonE fixedRoCacheE fixedRootRoCacheE fixedSetRoCacheE
  fixedSetRootRoCacheE genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB liftExpr1 liftExpr2
  registerFixedKB roAvlTy roBothAvlTy roFixedShadowArmC roListAtomicTy roRootAvlTy
  roRootFixedShadowArmC roRootListAtomicTy roRootShadowStepC roShadowStepC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH (hmRecvKC
  hmSendKC intSendPrepKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  hmBaseArmC hmPostRunC hmRebuildE liftAuthPrim1 liftPrfHmac1 prfHmac1KeyKindProgH
  prfHmacKindInitC shA)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (aeadDec_byte_len_le aeadEnc_byte_len_le
  chainKdf_byte_lens deriveMsgKeys_byte_lens encode_bytes_len encode_nat_len_le
  encode_uint32_pqxdh_len hkdfDerive96_byte_lens rootCreateChain_byte_lens sigSign_byte_len)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.SpecG (wireEvalA_bind wireEvalA_ret)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh
  avoidsDhSecrets_of_not_contains compNoDhB_sound containsDhSecretsB)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed (hmH_noDh_handle)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (gsupp_shadowArmC gsupp_shadowBindC
  gsupp_shadowInitC word256ToBytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach (baseWithRo baseWithRoot
  fhstWithBase gsupp_dispatchAuthQ gsupp_liftAuthPrim1_eq gsupp_liftPrfHmac1_liftPrimComp
  gsupp_mapComp_tlPrfHmac_liftPrimComp gsupp_pqBaseSampFn_prfHmac respDrKeyVal respNoneVal
  respRootKdfVal stRoList stRootList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PBT PrfHmacTagInRange canonAuthPTagQuery
  canonPrfHmacC canonPrfHmacQuery canonPrfHmacR pqPrfHmacWireSecW tightWidths widenAeadDom
  widenDmkDom widenPBE widenPBE_eval widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (hmH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuHmR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuHmDynReach AuHmDynReachG
  AuHmHonestReach AuHmHonestReachG AuIntSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32
  RoAvlInv RoBothAvlInv RoRootAvlInv gsupp_mapQueryComp_subset roBothAvlInv_empty
  roRootShadowStepC_preserves roShadowStepC_preserves syncRoBothC_preserves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (IntAnsHonest PrimAnsHonest
  UnboundedAuthSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)
open Computational.Proofs.WordRAM.RamLib.Run (obind)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Honest Answer Predicate & Reduction from `canonAuHmR` to `prfHmac1KeyKindProgH` -/

private def hmHonAns : AnsPred pqPrfHmacIface :=
  fun g x y => ∃ a, IntAnsHonest ((pqPrfHmacWireSecW tightWidths).toQ g x) a ∧
    (pqPrfHmacWireSecW tightWidths).ansBack g x a = y

private def hmHonAnsAi : AnsPred aiPrfHmac.toIface := hmHonAns

private def hmPrimHonAns : AnsPred aiAuthPrim.toIface :=
  fun g x y => hmHonAns (.inl g) x y

private theorem mem_gsupp_comp_query_iff {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) {Γ : List (Ty pqAtomicSig)} (g : I.Tag)
    (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ) (y : (I.cod g).denote) :
    y ∈ gsupp I A (wireEval (.query g e) ρ) ↔ A g (e.eval ρ) y :=
  ⟨fun hy => gsupp_query_inr_subset A g (e.eval ρ) hy, mem_gsupp_query A g (e.eval ρ) y⟩

private theorem widenSigDom_eval_loc {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    (widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold widenSigDom; split_ifs with h; · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hm]

private theorem widenSpqrRecvDom_eval_loc {c M : ℕ+} (hc : c.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    (widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold widenSpqrRecvDom; split_ifs with h; · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hc]

private theorem widenDmkDom_eval_loc {s M : ℕ+} (hs : s.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) (ρ : Env Γ) :
    (widenDmkDom s M e).eval ρ = e.eval ρ := by
  unfold widenDmkDom; split_ifs with h; · cases h; rfl
  · simp only [Expr.eval, Env.get]; rcases e.eval ρ with ⟨k, _ | bs⟩ <;> simp [Expr.eval, widenPBE_eval hs]

private theorem widenAeadDom_eval_loc {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) (ρ : Env Γ) :
    (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom; split_ifs with h; · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval ha, widenPBE_eval hb]

private theorem gsupp_canonPrfHmacQuery_hmHonAns {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfHmacIface.Tag) (hg : PrfHmacTagInRange tightWidths g)
    (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g)) (ρ : Env Γ) :
    gsupp pqPrfHmacIface hmHonAns (wireEval (canonPrfHmacQuery tightWidths g e) ρ) ⊆
      gsupp pqPrfHmacIface hmHonAns (wireEval (.query g e) ρ) := by
  intro y hy; rw [mem_gsupp_comp_query_iff]
  rcases g with (t0 | t0) | m
  · dsimp only [canonPrfHmacQuery] at hy
    cases t0 with
    | sigSign m =>
      dsimp only [canonAuthPTagQuery] at hy
      have hy0 := (mem_gsupp_comp_query_iff hmHonAns (.inl (.inl (.sigSign tightWidths.sig))) _ ρ y).1 hy
      rwa [widenSigDom_eval_loc hg e ρ] at hy0
    | sigVerify m =>
      dsimp only [canonAuthPTagQuery] at hy
      have hy0 := (mem_gsupp_comp_query_iff hmHonAns (.inl (.inl (.sigVerify tightWidths.sig))) _ ρ y).1 hy
      rwa [widenSigDom_eval_loc hg e ρ] at hy0
    | hkdfDerive96 m =>
      dsimp only [canonAuthPTagQuery] at hy
      have hy0 := (mem_gsupp_comp_query_iff hmHonAns (.inl (.inl (.hkdfDerive96 tightWidths.hkdf))) _ ρ y).1 hy
      rwa [widenPBE_eval hg e ρ] at hy0
    | _ => exact (mem_gsupp_comp_query_iff hmHonAns _ e ρ y).1 hy
  · dsimp only [canonPrfHmacQuery] at hy
    cases t0 with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
      exact (mem_gsupp_comp_query_iff hmHonAns _ e ρ y).1 hy
    | deriveMsgKeys s =>
      dsimp only [canonAuthPTagQuery] at hy
      have hy0 := (mem_gsupp_comp_query_iff hmHonAns (.inl (.inr (.deriveMsgKeys tightWidths.dmk))) _ ρ y).1 hy
      rwa [widenDmkDom_eval_loc hg e ρ] at hy0
    | spqrInitSend p c =>
      dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with hpc
      · obtain ⟨rfl, rfl⟩ := hpc; exact (mem_gsupp_comp_query_iff hmHonAns _ e ρ y).1 hy
      · obtain ⟨z, hz, hy'⟩ := mem_gsupp_bind hy; have hy_eq := mem_gsupp_pure hy'
        obtain ⟨a, ha, hback⟩ := (mem_gsupp_comp_query_iff hmHonAns
          (.inl (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC))) e ρ z).1 hz
        refine ⟨a, ha, hback.trans (Eq.symm ?_)⟩
        subst hy_eq; rcases z with _ | ⟨_, _, _⟩ <;> simp [Expr.eval, widenPBE_eval hg.1, widenPBE_eval hg.2]
    | spqrInitRecv p c =>
      dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with hp
      · subst hp
        have hy0 := (mem_gsupp_comp_query_iff hmHonAns (.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC))) _ ρ y).1 hy
        rwa [widenSpqrRecvDom_eval_loc hg.2 e ρ] at hy0
      · obtain ⟨z, hz, hy'⟩ := mem_gsupp_bind hy; have hy_eq := mem_gsupp_pure hy'
        have hz0 := (mem_gsupp_comp_query_iff hmHonAns
          (.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC))) _ ρ z).1 hz
        rw [widenSpqrRecvDom_eval_loc hg.2 e ρ] at hz0
        obtain ⟨a, ha, hback⟩ := hz0; refine ⟨a, ha, hback.trans (Eq.symm ?_)⟩
        subst hy_eq; rcases z with _ | ⟨_, _⟩ <;> simp [Expr.eval, widenPBE_eval hg.1]
    | aeadEnc a m c =>
      dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with hc
      · subst hc
        have hy0 := (mem_gsupp_comp_query_iff hmHonAns (.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC))) _ ρ y).1 hy
        rwa [widenAeadDom_eval_loc hg.1 hg.2.1 e ρ] at hy0
      · obtain ⟨z, hz, hy'⟩ := mem_gsupp_bind hy; have hy_eq := mem_gsupp_pure hy'
        have hz0 := (mem_gsupp_comp_query_iff hmHonAns
          (.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC))) _ ρ z).1 hz
        rw [widenAeadDom_eval_loc hg.1 hg.2.1 e ρ] at hz0
        obtain ⟨ans, hans, hback⟩ := hz0; refine ⟨ans, hans, hback.trans (Eq.symm ?_)⟩
        subst hy_eq; simp [Expr.eval, widenPBE_eval hg.2.2]
    | aeadDec a c m =>
      dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with hm
      · subst hm
        have hy0 := (mem_gsupp_comp_query_iff hmHonAns (.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM))) _ ρ y).1 hy
        rwa [widenAeadDom_eval_loc hg.1 hg.2.1 e ρ] at hy0
      · obtain ⟨z, hz, hy'⟩ := mem_gsupp_bind hy; have hy_eq := mem_gsupp_pure hy'
        have hz0 := (mem_gsupp_comp_query_iff hmHonAns
          (.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM))) _ ρ z).1 hz
        rw [widenAeadDom_eval_loc hg.1 hg.2.1 e ρ] at hz0
        obtain ⟨ans, hans, hback⟩ := hz0; refine ⟨ans, hans, hback.trans (Eq.symm ?_)⟩
        subst hy_eq; rcases z with _ | _ <;> simp [Expr.eval, widenPBE_eval hg.2.2]
  · dsimp only [canonPrfHmacQuery] at hy
    exact (mem_gsupp_comp_query_iff hmHonAns (.inr tightWidths.hmac) _ ρ y).1 hy

private theorem gsupp_canonPrfHmacC_hmHonAns {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (hIn : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (PrfHmacTagInRange tightWidths) c) (ρ : Env Γ) :
    gsupp pqPrfHmacIface hmHonAns (wireEval (canonPrfHmacC tightWidths c) ρ) ⊆
      gsupp pqPrfHmacIface hmHonAns (wireEval c ρ) :=
  gsupp_mapQueryComp_subset _
    (fun g hg e ρ' => gsupp_canonPrfHmacQuery_hmHonAns g hg e ρ') c hIn ρ

private theorem freeze_supportWhere {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ∀ q : spec.Domain, spec.Range q → Prop}
    {oa : OracleComp (unifSpec + spec) α} {v : α}
    (hv : v ∈ supportWhere P oa) :
    ∃ oa' : OracleComp (unifSpec + spec) α, oa = oa' ∧ v ∈ supportWhere P oa' :=
  ⟨oa, rfl, hv⟩

private theorem wireSec_honest_imp {w : ℕ} (hw0 : 0 < w)
    {i1 : BitCodec (primSpec + prfHmacSpec).Domain}
    {i2 : BitCodec (Σ q : (primSpec + prfHmacSpec).Domain, (primSpec + prfHmacSpec).Range q)}
    (g : (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).Tag)
    (x : ((reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).dom g).denote)
    (y : (wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw0))).Range ⟨g, x⟩)
    (h : ∃ a, IntAnsHonest
        (@WireIso.toQ _ _ _ _ (auHmWS w hw0).domCodec (auHmWS w hw0).pairCodec i1 i2
          (@WireSec.wireIso _ _ _ _ _ _ i1 i2 (auHmWS w hw0)) ⟨g, x⟩) a ∧
      @WireIso.ansBack _ _ _ _ (auHmWS w hw0).domCodec (auHmWS w hw0).pairCodec i1 i2
        (@WireSec.wireIso _ _ _ _ _ _ i1 i2 (auHmWS w hw0)) ⟨g, x⟩ a = y) :
    hmHonAns g x y := h

private theorem gsupp_init_barrier {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} {w : ℕ} (hw0 : 0 < w)
    {J : Iface pqAtomicSig (PrimBaseSpec + hmacPrfOracle.spec)}
    (hJ : J = reSampI pqPrfHmacIface (pqBaseSampFn w hw0))
    (R : CostedReduction pqAtomicOps J G Cd rIn aIn aOut out)
    (R0 : CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out)
    (hR : HEq R (reSampR (pqBaseSampFn w hw0) (canonPrfHmacR tightWidths R0)))
    (ρ : Env [rIn])
    {AJ : AnsPred J}
    {oa' : OracleComp (unifSpec + wireSpec J) (Ty.prod aIn R.σ).denote}
    (hoa : wireEval R.init ρ = oa')
    {v : (Ty.prod aIn R.σ).denote}
    (hv1 : v ∈ gsupp J AJ oa')
    (hAJ : HEq AJ (hmHonAns : AnsPred (reSampI pqPrfHmacIface (pqBaseSampFn w hw0))))
    (hSub : gsupp pqPrfHmacIface hmHonAns (wireEval (canonPrfHmacC tightWidths R0.init) ρ) ⊆
      gsupp pqPrfHmacIface hmHonAns (wireEval R0.init ρ)) :
    ∃ s0 : R0.σ.denote, HEq v.2 s0 ∧
      (v.1, s0) ∈ gsupp pqPrfHmacIface hmHonAns (wireEval R0.init ρ) := by
  subst hoa; subst hJ; cases hR; cases hAJ
  cases R0 with | mk σ init handle finish =>
  refine ⟨v.2, HEq.rfl, ?_⟩
  have hv2 : (v.1, v.2) ∈ gsupp pqPrfHmacIface hmHonAns
      (wireEval (canonPrfHmacC tightWidths init) ρ) := by
    rw [← gsupp_pqBaseSampFn_prfHmac hw0 hmHonAns]
    exact hv1
  exact hSub hv2

private theorem gsupp_handle_barrier {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} {w : ℕ} (hw0 : 0 < w)
    {J : Iface pqAtomicSig (PrimBaseSpec + hmacPrfOracle.spec)}
    (hJ : J = reSampI pqPrfHmacIface (pqBaseSampFn w hw0))
    (R : CostedReduction pqAtomicOps J G Cd rIn aIn aOut out)
    (R0 : CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out)
    (hR : HEq R (reSampR (pqBaseSampFn w hw0) (canonPrfHmacR tightWidths R0)))
    (s : R.σ.denote) (q : Cd.Q.denote)
    {AJ : AnsPred J}
    {oa' : OracleComp (unifSpec + wireSpec J) (Ty.prod Cd.R R.σ).denote}
    (hoa : wireEval R.handle (.cons s (.cons q .nil)) = oa')
    {v : (Ty.prod Cd.R R.σ).denote}
    (hv1 : v ∈ gsupp J AJ oa')
    (hAJ : HEq AJ (hmHonAns : AnsPred (reSampI pqPrfHmacIface (pqBaseSampFn w hw0))))
    (hSub : ∀ s0 : R0.σ.denote,
      gsupp pqPrfHmacIface hmHonAns
        (wireEval (canonPrfHmacC tightWidths R0.handle) (.cons s0 (.cons q .nil))) ⊆
      gsupp pqPrfHmacIface hmHonAns (wireEval R0.handle (.cons s0 (.cons q .nil)))) :
    ∃ (s0 s1 : R0.σ.denote), HEq s s0 ∧ HEq v.2 s1 ∧
      (v.1, s1) ∈ gsupp pqPrfHmacIface hmHonAns (wireEval R0.handle (.cons s0 (.cons q .nil))) := by
  subst hoa; subst hJ; cases hR; cases hAJ
  cases R0 with | mk σ init handle finish =>
  refine ⟨s, v.2, HEq.rfl, HEq.rfl, ?_⟩
  have hv2 : (v.1, v.2) ∈ gsupp pqPrfHmacIface hmHonAns
      (wireEval (canonPrfHmacC tightWidths handle) (.cons s (.cons q .nil))) := by
    rw [← gsupp_pqBaseSampFn_prfHmac hw0 hmHonAns]
    exact hv1
  exact hSub s hv2

/-! ## §2. Self-Contained Non-Indexed `HVal` Byte-Bound Abstract Interpreter -/

private inductive VTag where
  | zero | pt | ct | both
  deriving DecidableEq

private def VTag.val (m_pt m_ct : ℕ) : VTag → ℕ
  | .zero => 0
  | .pt => m_pt
  | .ct => m_ct
  | .both => max m_pt m_ct

private def VTag.join : VTag → VTag → VTag
  | .zero, t | t, .zero => t
  | .pt, .pt => .pt
  | .ct, .ct => .ct
  | _, _ => .both

private def VTag.leB : VTag → VTag → Bool
  | .zero, _ => true
  | .pt, .pt | .pt, .both => true
  | .ct, .ct | .ct, .both => true
  | .both, .both => true
  | _, _ => false

private theorem VTag.leB_sound {m_pt m_ct : ℕ} {t1 t2 : VTag} (h : t1.leB t2 = true) :
    t1.val m_pt m_ct ≤ t2.val m_pt m_ct := by
  cases t1 <;> cases t2 <;> simp [VTag.leB, VTag.val] at h ⊢

private theorem VTag.leB_join_left (t1 t2 : VTag) : t1.leB (t1.join t2) = true := by
  cases t1 <;> cases t2 <;> rfl

private theorem VTag.leB_join_right (t1 t2 : VTag) : t2.leB (t1.join t2) = true := by
  cases t1 <;> cases t2 <;> rfl

private inductive HVal where
  | top
  | bot
  | bnd (t : VTag) (c : ℕ)
  | pair (a b : HVal)

private def withHV {α : Type} : HVal → (HVal → α) → α
  | .top, k => k .top
  | .bot, k => k .bot
  | .bnd .zero c, k => k (.bnd .zero c)
  | .bnd .pt c, k => k (.bnd .pt c)
  | .bnd .ct c, k => k (.bnd .ct c)
  | .bnd .both c, k => k (.bnd .both c)
  | .pair a b, k => k (.pair a b)

private theorem withHV_eq {α : Type} (x : HVal) (k : HVal → α) : withHV x k = k x := by
  rcases x with _ | _ | ⟨_ | _ | _ | _, _⟩ | ⟨_, _⟩ <;> rfl

private def mkBnd (t : VTag) (c : ℕ) : HVal :=
  if Nat.ble c c then
    match t with
    | .zero => .bnd .zero c
    | .pt => .bnd .pt c
    | .ct => .bnd .ct c
    | .both => .bnd .both c
  else .top

private theorem mkBnd_eq (t : VTag) (c : ℕ) : mkBnd t c = .bnd t c := by
  have hc : Nat.ble c c = true := by rw [Nat.ble_eq]
  cases t <;> simp [mkBnd, hc]

private def mkPair (a b : HVal) : HVal :=
  withHV a fun va => withHV b fun vb => .pair va vb

private theorem mkPair_eq (a b : HVal) : mkPair a b = .pair a b := by
  simp only [mkPair, withHV_eq]

private def fstHV : HVal → HVal
  | .pair a _ => a
  | .bot => .bot
  | _ => .top

private def sndHV : HVal → HVal
  | .pair _ b => b
  | .bot => .bot
  | _ => .top

private def joinHV : HVal → HVal → HVal
  | .bot, x => withHV x id
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .bnd t1 c1, .bnd t2 c2 => mkBnd (t1.join t2) (if Nat.ble c1 c2 then c2 else c1)
  | .pair a1 b1, .pair a2 b2 => mkPair (joinHV a1 a2) (joinHV b1 b2)
  | _, _ => .top

private def leHV : HVal → HVal → Bool
  | .bot, _ => true
  | _, .top => true
  | .bnd t1 c1, .bnd t2 c2 => t1.leB t2 && Nat.ble c1 c2
  | .pair a1 b1, .pair a2 b2 =>
      match leHV a1 a2 with
      | false => false
      | true => leHV b1 b2
  | _, _ => false

private def catHV : HVal → HVal → HVal
  | .bot, _ | _, .bot => .bot
  | .bnd t c1, .bnd .zero c2 => mkBnd t (c1 + c2)
  | .bnd .zero c1, .bnd t c2 => mkBnd t (c1 + c2)
  | _, _ => .top

private def consByteHV : HVal → HVal
  | .bot => .bot
  | .bnd vt c => mkBnd vt (c + 1)
  | _ => .top

private def getHV : List HVal → Nat → HVal
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getHV xs n
  | [], _ => .top

private def varIdx {S_sig : Sig} : {Γ : List (Ty S_sig)} → {t : Ty S_sig} → Var Γ t → Nat
  | _, _, .zero => 0
  | _, _, .succ v => varIdx v + 1

private def SatBaseHV (m_pt m_ct : ℕ) : (b : AtomicSort) → HVal → pqAtomicSig.den b → Prop
  | .pbytes _, .top, _ => True
  | .pbytes _, .bot, _ => False
  | .pbytes _, .bnd vt c, bs => bs.length ≤ vt.val m_pt m_ct + c
  | .pbytes _, .pair _ _, _ => False
  | .bytes _, .top, _ => True
  | .bytes _, .bot, _ => False
  | .bytes _, .bnd vt c, bs => bs.length ≤ vt.val m_pt m_ct + c
  | .bytes _, .pair _ _, _ => False
  | _, _, _ => True

private def SatHV (m_pt m_ct : ℕ) : (t : Ty pqAtomicSig) → HVal → t.denote → Prop
  | .base b, hv, v => SatBaseHV m_pt m_ct b hv v
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => True
  | .opt _, _, none => True
  | .opt a, hv, some x => SatHV m_pt m_ct a hv x
  | .prod _ _, .top, _ => True
  | .prod _ _, .bot, _ => False
  | .prod _ _, .bnd _ _, _ => False
  | .prod a b, .pair ha hb, v => SatHV m_pt m_ct a ha v.1 ∧ SatHV m_pt m_ct b hb v.2
  | .sum _ _, .top, _ => True
  | .sum _ _, .bot, _ => False
  | .sum _ _, .bnd _ _, _ => False
  | .sum a _, .pair ha _, .inl x => SatHV m_pt m_ct a ha x
  | .sum _ b, .pair _ hb, .inr y => SatHV m_pt m_ct b hb y
  | .list a, hv, xs => ∀ x ∈ xs, SatHV m_pt m_ct a hv x
  | .tbl a, hv, f => ∀ i, SatHV m_pt m_ct a hv (f i)

private theorem satHV_top (m_pt m_ct : ℕ) :
    ∀ (t : Ty pqAtomicSig) (v : t.denote), SatHV m_pt m_ct t .top v
  | .base b, _ => by cases (b : AtomicSort) <;> trivial
  | .unit, _ | .bool, _ | .nat, _ | .prod _ _, _ | .sum _ _, _ => trivial
  | .opt _, none => trivial
  | .opt a, some x => satHV_top m_pt m_ct a x
  | .list a, _ => fun x _ => satHV_top m_pt m_ct a x
  | .tbl a, f => fun i => satHV_top m_pt m_ct a (f i)

private theorem satHV_bot {m_pt m_ct : ℕ} :
    ∀ (t : Ty pqAtomicSig) (y : HVal) (v : t.denote),
      SatHV m_pt m_ct t .bot v → SatHV m_pt m_ct t y v
  | .base b, y, v, hs => by
      cases (b : AtomicSort) with
      | pbytes _ | bytes _ => exact False.elim hs
      | _ => trivial
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ => trivial
  | .opt _, _, none, _ => trivial
  | .opt a, y, some x, hs => satHV_bot a y x hs
  | .prod _ _, _, _, hs => False.elim hs
  | .sum _ _, _, _, hs => False.elim hs
  | .list a, y, _, hs => fun x hx => satHV_bot a y x (hs x hx)
  | .tbl a, y, f, hs => fun i => satHV_bot a y (f i) (hs i)

private theorem bndLe_sound {m_pt m_ct : ℕ} {t1 t2 : VTag} {c1 c2 len : ℕ}
    (h : (t1.leB t2 && Nat.ble c1 c2) = true)
    (hlen : len ≤ t1.val m_pt m_ct + c1) :
    len ≤ t2.val m_pt m_ct + c2 := by
  obtain ⟨ht, hc⟩ := Bool.and_eq_true_iff.1 h
  have htv := VTag.leB_sound (m_pt := m_pt) (m_ct := m_ct) ht
  rw [Nat.ble_eq] at hc
  omega

private theorem leHV_sound {m_pt m_ct : ℕ} :
    ∀ (t : Ty pqAtomicSig) {x y : HVal} {v : t.denote},
      leHV x y = true → SatHV m_pt m_ct t x v → SatHV m_pt m_ct t y v := by
  intro t; induction t with
  | unit | bool | nat => intro _ _ _ _ _; trivial
  | opt a iha => intro _ _ v hle hs; cases v with | none => trivial | some v => exact iha hle hs
  | list a iha => intro _ _ _ hle hs v hv; exact iha hle (hs v hv)
  | tbl a iha => intro _ _ _ hle hs i; exact iha hle (hs i)
  | base b =>
    intro x y v hle hs; cases x <;> cases y <;> simp only [leHV] at hle <;>
      first | exact Bool.noConfusion hle | exact satHV_top m_pt m_ct _ v | exact satHV_bot _ _ v hs
            | (cases (b : AtomicSort) <;> first | exact bndLe_sound hle hs | exact False.elim hs | trivial)
  | prod a b iha ihb =>
    intro x y v hle hs; cases x <;> cases y <;> simp only [leHV] at hle <;>
      first | exact Bool.noConfusion hle | exact satHV_top m_pt m_ct _ v | exact satHV_bot _ _ v hs
            | exact False.elim hs
            | (rename_i a1 b1 a2 b2; cases ha : leHV a1 a2 <;> rw [ha] at hle <;>
                [exact Bool.noConfusion hle; exact ⟨iha ha hs.1, ihb hle hs.2⟩])
  | sum a b iha ihb =>
    intro x y v hle hs; cases x <;> cases y <;> simp only [leHV] at hle <;>
      first | exact Bool.noConfusion hle | exact satHV_top m_pt m_ct _ v | exact satHV_bot _ _ v hs
            | exact False.elim hs
            | (rename_i a1 b1 a2 b2; cases ha : leHV a1 a2 <;> rw [ha] at hle <;>
                [exact Bool.noConfusion hle; (cases v with | inl v => exact iha ha hs | inr v => exact ihb hle hs)])

private theorem bndJoin_or {m_pt m_ct : ℕ} (t1 t2 : VTag) (c1 c2 len : ℕ)
    (h : len ≤ t1.val m_pt m_ct + c1 ∨ len ≤ t2.val m_pt m_ct + c2) :
    len ≤ (t1.join t2).val m_pt m_ct + (if Nat.ble c1 c2 then c2 else c1) := by
  have h1 := VTag.leB_sound (m_pt := m_pt) (m_ct := m_ct) (VTag.leB_join_left t1 t2)
  have h2 := VTag.leB_sound (m_pt := m_pt) (m_ct := m_ct) (VTag.leB_join_right t1 t2)
  by_cases hc : Nat.ble c1 c2 = true
  · simp only [hc, ↓reduceIte]; rw [Nat.ble_eq] at hc; omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have : ¬ c1 ≤ c2 := fun hle => hc (by rwa [Nat.ble_eq])
    omega

private theorem joinHV_or {m_pt m_ct : ℕ} :
    ∀ (t : Ty pqAtomicSig) (x y : HVal) {v : t.denote},
      (SatHV m_pt m_ct t x v ∨ SatHV m_pt m_ct t y v) → SatHV m_pt m_ct t (joinHV x y) v := by
  intro t; induction t with
  | unit | bool | nat => intro _ _ _ _; trivial
  | opt a iha =>
    intro x y v h; cases v with | none => trivial | some v => exact iha x y h
  | list a iha =>
    intro x y xs h v hv; exact iha x y (h.imp (fun h1 => h1 v hv) (fun h2 => h2 v hv))
  | tbl a iha =>
    intro x y f h i; exact iha x y (h.imp (fun h1 => h1 i) (fun h2 => h2 i))
  | base b =>
    intro x y v h; cases x <;> cases y <;> dsimp only [joinHV]
    all_goals first
      | exact satHV_top m_pt m_ct _ v
      | (rw [withHV_eq]; exact h.elim (satHV_bot _ _ v) id)
      | exact h.elim id (satHV_bot _ _ v)
      | (rw [mkBnd_eq]; cases (b : AtomicSort) <;> first | exact bndJoin_or _ _ _ _ _ h | trivial)
      | (rw [mkPair_eq]; cases (b : AtomicSort) <;> first | exact h.elim False.elim False.elim | trivial)
  | prod a b iha ihb =>
    intro x y v h; cases x <;> cases y <;> dsimp only [joinHV]
    all_goals first
      | exact satHV_top m_pt m_ct _ v
      | (rw [withHV_eq]; exact h.elim (satHV_bot _ _ v) id)
      | exact h.elim id (satHV_bot _ _ v)
      | exact h.elim False.elim False.elim
      | (rw [mkPair_eq]; exact ⟨iha _ _ (h.imp And.left And.left), ihb _ _ (h.imp And.right And.right)⟩)
  | sum a b iha ihb =>
    intro x y v h; cases x <;> cases y <;> dsimp only [joinHV]
    all_goals first
      | exact satHV_top m_pt m_ct _ v
      | (rw [withHV_eq]; exact h.elim (satHV_bot _ _ v) id)
      | exact h.elim id (satHV_bot _ _ v)
      | exact h.elim False.elim False.elim
      | (rw [mkPair_eq]; cases v with | inl v => exact iha _ _ h | inr v => exact ihb _ _ h)

private theorem joinHV_left {m_pt m_ct : ℕ} (t : Ty pqAtomicSig) (x y : HVal) {v : t.denote}
    (h : SatHV m_pt m_ct t x v) : SatHV m_pt m_ct t (joinHV x y) v := joinHV_or t x y (Or.inl h)

private theorem joinHV_right {m_pt m_ct : ℕ} (t : Ty pqAtomicSig) (x y : HVal) {v : t.denote}
    (h : SatHV m_pt m_ct t y v) : SatHV m_pt m_ct t (joinHV x y) v := joinHV_or t x y (Or.inr h)

private theorem fstHV_sound {m_pt m_ct : ℕ} {a b : Ty pqAtomicSig} {hv : HVal}
    {v : (Ty.prod a b).denote} (hs : SatHV m_pt m_ct (.prod a b) hv v) :
    SatHV m_pt m_ct a (fstHV hv) v.1 := by
  cases hv with
  | top => exact satHV_top m_pt m_ct a v.1
  | bot | bnd _ _ => exact False.elim hs
  | pair ha _ => exact hs.1

private theorem sndHV_sound {m_pt m_ct : ℕ} {a b : Ty pqAtomicSig} {hv : HVal}
    {v : (Ty.prod a b).denote} (hs : SatHV m_pt m_ct (.prod a b) hv v) :
    SatHV m_pt m_ct b (sndHV hv) v.2 := by
  cases hv with
  | top => exact satHV_top m_pt m_ct b v.2
  | bot | bnd _ _ => exact False.elim hs
  | pair _ hb => exact hs.2

private theorem catHV_sound {m_pt m_ct : ℕ} {w1 w2 : ℕ+} (a b : HVal) {x y : Bytes}
    (hx : SatHV m_pt m_ct (PB w1) a x) (hy : SatHV m_pt m_ct (PB w2) b y) :
    SatHV m_pt m_ct (PB (w1 + w2)) (catHV a b) (x ++ y) := by
  cases a with
  | bot | pair _ _ => exact False.elim hx
  | top =>
      cases b with
      | bot | pair _ _ => exact False.elim hy
      | _ => trivial
  | bnd t1 c1 =>
      cases b with
      | bot | pair _ _ => exact False.elim hy
      | top => trivial
      | bnd t2 c2 =>
          cases t1 <;> cases t2 <;> dsimp only [catHV]
          all_goals first
            | trivial
            | (rw [mkBnd_eq]; dsimp only [SatHV, SatBaseHV, VTag.val] at hx hy ⊢;
               rw [List.length_append]; omega)

private theorem consByteHV_sound {m_pt m_ct : ℕ} {b0 : UInt8} {w : ℕ+} (a : HVal) {x : Bytes}
    (hx : SatHV m_pt m_ct (PB w) a x) :
    SatHV m_pt m_ct (PB (w + 1)) (consByteHV a) (b0 :: x) := by
  cases a with
  | bot | pair _ _ => exact False.elim hx
  | top => trivial
  | bnd vt c =>
      dsimp only [consByteHV]; rw [mkBnd_eq]
      dsimp only [SatHV, SatBaseHV] at hx ⊢
      rw [List.length_cons]; omega

private def SatHEnv (m_pt m_ct : ℕ) : {Γ : List (Ty pqAtomicSig)} → List HVal → Env Γ → Prop
  | [], _, .nil => True
  | t :: _, env, .cons v ρ => SatHV m_pt m_ct t (getHV env 0) v ∧ SatHEnv m_pt m_ct (env.drop 1) ρ

private theorem satHEnv_nil {m_pt m_ct : ℕ} : SatHEnv m_pt m_ct [] .nil := trivial

private theorem satHEnv_cons {m_pt m_ct : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {hv : HVal} {env : List HVal} {v : t.denote} {ρ : Env Γ}
    (h1 : SatHV m_pt m_ct t hv v) (h2 : SatHEnv m_pt m_ct env ρ) :
    SatHEnv m_pt m_ct (hv :: env) (.cons v ρ) :=
  ⟨h1, h2⟩

private theorem satHEnv_get {m_pt m_ct : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {env : List HVal} {ρ : Env Γ}
      (v : Var Γ t),
      SatHEnv m_pt m_ct env ρ → SatHV m_pt m_ct t (getHV env (varIdx v)) (ρ.get v)
  | t :: _, _, [], .cons x _, .zero, _ => satHV_top m_pt m_ct t x
  | _ :: _, _, _ :: _, .cons _ _, .zero, h => h.1
  | _ :: _, _, [], .cons _ _, .succ w, h => satHEnv_get (env := []) w h.2
  | _ :: _, _, _ :: xs, .cons _ _, .succ w, h => satHEnv_get (env := xs) w h.2

private def evalHonOp : AtomicPureOp → HVal → HVal
  | .pbytesLit _ bs, _ => mkBnd .zero bs.length
  | .pbytesCat _ _, x => catHV (fstHV x) (sndHV x)
  | .pbytesCons _ _, x => consByteHV x
  | .pbytesWiden _ _, x => x
  | .pbytesTakeK _ k, _ => mkBnd .zero k.val
  | .pbytesTake _, x => sndHV x
  | .pbytesDrop _, x => sndHV x
  | .bv256ToPbytes32, _ => .bnd .zero 32
  | .bv128ToBytes16, _ => .bnd .zero 16
  | .bytesToPbytes _, x => x
  | _, _ => .top

private def evalLegOp : pqxdhOps.Op → HVal → HVal
  | .inl (.lit _ bs), _ => mkBnd .zero bs.length
  | .inl (.cat _ _), x => catHV (fstHV x) (sndHV x)
  | .inl (.cons _ _), x => consByteHV x
  | .inl (.widen _ _), x => x
  | .inl (.takeK _ k), _ => mkBnd .zero k.val
  | .inl (.take _), x => sndHV x
  | .inl (.drop _), x => sndHV x
  | _, _ => .top

private theorem evalHonOp_sound {m_pt m_ct : ℕ} (o : AtomicPureOp) (hv : HVal)
    (x : (pqAtomicOps.dom o).denote) (hx : SatHV m_pt m_ct (pqAtomicOps.dom o) hv x) :
    SatHV m_pt m_ct (pqAtomicOps.cod o) (evalHonOp o hv) (pqAtomicOps.eval o x) := by
  cases o with
  | pbytesLit _ bs =>
      dsimp only [evalHonOp]; rw [mkBnd_eq]
      change bs.length ≤ 0 + bs.length; omega
  | pbytesCat _ _ =>
      exact catHV_sound (fstHV hv) (sndHV hv) (fstHV_sound hx) (sndHV_sound hx)
  | pbytesCons _ _ =>
      exact consByteHV_sound hv hx
  | pbytesWiden _ _ =>
      cases hv <;> exact hx
  | pbytesTakeK _ k =>
      dsimp only [evalHonOp]; rw [mkBnd_eq]
      change (x.take k.val).length ≤ 0 + k.val
      have := List.length_take_le k.val x; omega
  | pbytesTake w =>
      have hs := sndHV_sound hx
      dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval, evalHonOp]
      cases h : sndHV hv <;> rw [h] at hs
      · trivial
      · exact False.elim hs
      · dsimp only [SatHV, SatBaseHV] at hs ⊢
        rw [List.length_take]; omega
      · exact False.elim hs
  | pbytesDrop w =>
      have hs := sndHV_sound hx
      dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval, evalHonOp]
      cases h : sndHV hv <;> rw [h] at hs
      · trivial
      · exact False.elim hs
      · dsimp only [SatHV, SatBaseHV] at hs ⊢
        rw [List.length_drop]; omega
      · exact False.elim hs
  | bv256ToPbytes32 =>
      change (word256ToBytes x).length ≤ 0 + 32
      rw [word256ToBytes_length]
  | bv128ToBytes16 =>
      change (_root_.ReductionDsl.toLEBytes 16 x).length ≤ 0 + 16
      simp [_root_.ReductionDsl.toLEBytes]
  | bytesToPbytes _ =>
      cases hv with
      | top => trivial
      | bot | pair _ _ => exact False.elim hx
      | bnd vt c =>
          dsimp only [SatHV, SatBaseHV] at hx ⊢
          change (CryptoVerification.E2E.toU8 x).length ≤ vt.val m_pt m_ct + c
          simpa [CryptoVerification.E2E.toU8] using hx
  | _ => exact satHV_top m_pt m_ct _ _

private def evalGenE {S_sig : Sig} {O : Ops S_sig} (evOp : O.Op → HVal → HVal) :
    {Γ : List (Ty S_sig)} → {t : Ty S_sig} → Expr O Γ t → List HVal → HVal
  | _, _, .var v, env => getHV env (varIdx v)
  | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ => .top
  | _, _, .add _ _, _ | _, _, .sub _ _, _ | _, _, .mulK _ _, _ => .top
  | _, _, .divK _ _, _ | _, _, .modK _ _, _ | _, _, .lt _ _, _ | _, _, .eqN _ _, _ => .top
  | _, _, .not _, _ | _, _, .and _ _, _ | _, _, .len _, _ | _, _, .anyB _ _ _, _ => .top
  | _, _, .ite _ a b, env => joinHV (evalGenE evOp a env) (evalGenE evOp b env)
  | _, _, .pair a b, env => mkPair (evalGenE evOp a env) (evalGenE evOp b env)
  | _, _, .fst a, env => fstHV (evalGenE evOp a env)
  | _, _, .snd a, env => sndHV (evalGenE evOp a env)
  | _, _, .inl a, env => mkPair (evalGenE evOp a env) .bot
  | _, _, .inr b, env => mkPair .bot (evalGenE evOp b env)
  | _, _, .none, _ => .bot
  | _, _, .some a, env => evalGenE evOp a env
  | _, _, .caseOpt e n s, env =>
      withHV (evalGenE evOp e env) fun he =>
        joinHV (evalGenE evOp n env) (evalGenE evOp s (he :: env))
  | _, _, .caseSum e l r, env =>
      withHV (evalGenE evOp e env) fun he =>
        joinHV (evalGenE evOp l (fstHV he :: env)) (evalGenE evOp r (sndHV he :: env))
  | _, _, .letE e b, env =>
      withHV (evalGenE evOp e env) fun ha =>
        evalGenE evOp b (ha :: env)
  | _, _, .op o a, env => evOp o (evalGenE evOp a env)
  | _, _, .nil, _ => .bot
  | _, _, .cons x xs, env => joinHV (evalGenE evOp x env) (evalGenE evOp xs env)
  | _, _, .take _ xs, env => evalGenE evOp xs env
  | _, _, .appendL _ xs ys, env => joinHV (evalGenE evOp xs env) (evalGenE evOp ys env)
  | _, _, .findB _ xs _, env => evalGenE evOp xs env
  | _, _, .mapB _ xs f, env =>
      withHV (evalGenE evOp xs env) fun hxs => evalGenE evOp f (hxs :: env)
  | _, _, .foldrB _ xs z f, env =>
      withHV (evalGenE evOp xs env) fun hxs =>
      withHV (evalGenE evOp z env) fun hz =>
        let hf := evalGenE evOp f (hxs :: hz :: env)
        if leHV hf hz then hz else .top
  | _, _, .tconst a, env => evalGenE evOp a env
  | _, _, .tget tbl _, env => evalGenE evOp tbl env
  | _, _, .tset tbl _ v, env => joinHV (evalGenE evOp tbl env) (evalGenE evOp v env)

private theorem evalHonE_sound {m_pt m_ct : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (env : List HVal) (ρ : Env Γ),
      SatHEnv m_pt m_ct env ρ → SatHV m_pt m_ct t (evalGenE evalHonOp e env) (e.eval ρ)
  | _, _, .var v, _, _, hρ => satHEnv_get v hρ
  | _, _, .unit, _, _, _ | _, _, .bool _, _, _, _ | _, _, .nat _, _, _, _ => trivial
  | _, _, .add _ _, _, _, _ | _, _, .sub _ _, _, _, _ | _, _, .mulK _ _, _, _, _ => trivial
  | _, _, .divK _ _, _, _, _ | _, _, .modK _ _, _, _, _
  | _, _, .lt _ _, _, _, _ | _, _, .eqN _ _, _, _, _ => trivial
  | _, _, .not _, _, _, _ | _, _, .and _ _, _, _, _
  | _, _, .len _, _, _, _ | _, _, .anyB _ _ _, _, _, _ => trivial
  | _, t, .ite _ a b, env, ρ, hρ => by
      dsimp only [evalGenE, Expr.eval]
      split_ifs
      · exact joinHV_left t _ _ (evalHonE_sound a env ρ hρ)
      · exact joinHV_right t _ _ (evalHonE_sound b env ρ hρ)
  | _, _, .pair a b, env, ρ, hρ => by
      dsimp only [evalGenE, Expr.eval]; rw [mkPair_eq]
      exact ⟨evalHonE_sound a env ρ hρ, evalHonE_sound b env ρ hρ⟩
  | _, _, .fst a, env, ρ, hρ => fstHV_sound (evalHonE_sound a env ρ hρ)
  | _, _, .snd a, env, ρ, hρ => sndHV_sound (evalHonE_sound a env ρ hρ)
  | _, _, .inl a, env, ρ, hρ => by
      dsimp only [evalGenE, Expr.eval]; rw [mkPair_eq]
      exact evalHonE_sound a env ρ hρ
  | _, _, .inr b, env, ρ, hρ => by
      dsimp only [evalGenE, Expr.eval]; rw [mkPair_eq]
      exact evalHonE_sound b env ρ hρ
  | _, _, .none, _, _, _ => trivial
  | _, _, .some a, env, ρ, hρ => evalHonE_sound a env ρ hρ
  | _, u, .caseOpt e n s, env, ρ, hρ => by
      dsimp only [evalGenE, Expr.eval]; rw [withHV_eq]
      have he := evalHonE_sound e env ρ hρ
      cases hv : e.eval ρ with
      | none => exact joinHV_left u _ _ (evalHonE_sound n env ρ hρ)
      | some v =>
          rw [hv] at he
          exact joinHV_right u _ _ (evalHonE_sound s _ (.cons v ρ) (satHEnv_cons he hρ))
  | _, v, .caseSum (t := a) (u := b) e l r, env, ρ, hρ => by
      dsimp only [evalGenE, Expr.eval]; rw [withHV_eq]
      have he := evalHonE_sound e env ρ hρ
      cases hv : e.eval ρ with
      | inl x =>
          rw [hv] at he
          have hx : SatHV m_pt m_ct a (fstHV (evalGenE evalHonOp e env)) x := by
            cases h0 : evalGenE evalHonOp e env <;> rw [h0] at he
            · exact satHV_top m_pt m_ct a x
            · exact False.elim he
            · exact False.elim he
            · exact he
          exact joinHV_left v _ _ (evalHonE_sound l _ (.cons x ρ) (satHEnv_cons hx hρ))
      | inr y =>
          rw [hv] at he
          have hy : SatHV m_pt m_ct b (sndHV (evalGenE evalHonOp e env)) y := by
            cases h0 : evalGenE evalHonOp e env <;> rw [h0] at he
            · exact satHV_top m_pt m_ct b y
            · exact False.elim he
            · exact False.elim he
            · exact he
          exact joinHV_right v _ _ (evalHonE_sound r _ (.cons y ρ) (satHEnv_cons hy hρ))
  | _, _, .letE a b, env, ρ, hρ => by
      dsimp only [evalGenE, Expr.eval]; rw [withHV_eq]
      exact evalHonE_sound b _ (.cons (a.eval ρ) ρ) (satHEnv_cons (evalHonE_sound a env ρ hρ) hρ)
  | _, _, .op o a, env, ρ, hρ =>
      evalHonOp_sound o (evalGenE evalHonOp a env) (a.eval ρ) (evalHonE_sound a env ρ hρ)
  | _, _, .nil, _, _, _ => fun _ h => nomatch h
  | _, .list a, .cons x xs, env, ρ, hρ => by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hmem
      · exact joinHV_left a _ _ (evalHonE_sound x env ρ hρ)
      · exact joinHV_right a _ _ (evalHonE_sound xs env ρ hρ y hmem)
  | _, _, .take _ xs, env, ρ, hρ =>
      fun y hy => evalHonE_sound xs env ρ hρ y (List.mem_of_mem_take hy)
  | _, .list a, .appendL _ xs ys, env, ρ, hρ => by
      intro y hy
      rcases List.mem_append.1 (List.mem_of_mem_take hy) with h1 | h2
      · exact joinHV_left a _ _ (evalHonE_sound xs env ρ hρ y h1)
      · exact joinHV_right a _ _ (evalHonE_sound ys env ρ hρ y h2)
  | _, _, .findB _ xs p, env, ρ, hρ => by
      dsimp only [evalGenE, Expr.eval]
      cases hfind : ((xs.eval ρ).take _).find? (fun x => p.eval (.cons x ρ)) with
      | none => trivial
      | some x =>
          exact evalHonE_sound xs env ρ hρ x (List.mem_of_mem_take (List.mem_of_find?_eq_some hfind))
  | _, _, .mapB _ xs f, env, ρ, hρ => by
      intro y hy
      dsimp only [evalGenE, Expr.eval] at hy ⊢; rw [withHV_eq]
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact evalHonE_sound f _ (.cons x ρ)
        (satHEnv_cons (evalHonE_sound xs env ρ hρ x (List.mem_of_mem_take hx)) hρ)
  | _, u, .foldrB _ xs z f, env, ρ, hρ => by
      dsimp only [evalGenE, Expr.eval]; rw [withHV_eq, withHV_eq]
      let hxsB := evalGenE evalHonOp xs env
      set hz := evalGenE evalHonOp z env
      set hf := evalGenE evalHonOp f (hxsB :: hz :: env)
      by_cases hle : leHV hf hz = true
      · simp only [hle, ↓reduceIte]
        have hxs := evalHonE_sound xs env ρ hρ
        have hz0 := evalHonE_sound z env ρ hρ
        have hLoop : ∀ (l : List _), (∀ x ∈ l, SatHV m_pt m_ct _ hxsB x) →
            SatHV m_pt m_ct u hz (l.foldr (fun x acc => f.eval (.cons x (.cons acc ρ))) (z.eval ρ)) := by
          intro l hl
          induction l with
          | nil => exact hz0
          | cons x l ih =>
              have hacc := ih (fun x' hx' => hl x' (List.mem_cons_of_mem x hx'))
              have hx := hl x (List.mem_cons_self ..)
              exact leHV_sound u hle
                (evalHonE_sound f _ (.cons x (.cons _ ρ)) (satHEnv_cons hx (satHEnv_cons hacc hρ)))
        exact hLoop _ (fun x hx => hxs x (List.mem_of_mem_take hx))
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]
        exact satHV_top m_pt m_ct u _
  | _, _, .tconst a, env, ρ, hρ => fun _ => evalHonE_sound a env ρ hρ
  | _, _, .tget tbl idx, env, ρ, hρ => evalHonE_sound tbl env ρ hρ (idx.eval ρ)
  | _, .tbl a, .tset tbl _ v, env, ρ, hρ => by
      intro i
      dsimp only [evalGenE, Expr.eval]
      split_ifs
      · exact joinHV_right a _ _ (evalHonE_sound v env ρ hρ)
      · exact joinHV_left a _ _ (evalHonE_sound tbl env ρ hρ i)

private theorem varIdx_embedVar :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (v : Var Γ t), varIdx (embedVar v) = varIdx v
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ w => congrArg (· + 1) (varIdx_embedVar w)

private theorem evalHonOp_mapOpExpr (o : pqxdhOps.Op)
    {Γ : List (Ty pqAtomicSig)} (a : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o)))
    (env : List HVal) :
    evalGenE evalHonOp (mapOpExpr o a) env = evalLegOp o (evalGenE evalHonOp a env) := by
  rcases o with o | o <;> cases o <;> rfl

private theorem evalHonE_mapExpr :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) (env : List HVal),
      evalGenE evalHonOp (mapExpr e) env = evalGenE evalLegOp e env := by
  intro Γ t e; induction e <;> intro env <;>
    simp [mapExpr, evalGenE, varIdx_embedVar, withHV_eq, evalHonOp_mapOpExpr, *]

private theorem evalLegE_sound {m_pt m_ct : ℕ} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (env : List HVal) (ρ : Env (embedCtx Γ))
    (hρ : SatHEnv m_pt m_ct env ρ) :
    SatHV m_pt m_ct (embedTy t) (evalGenE evalLegOp e env) ((mapExpr e).eval ρ) := by
  rw [← evalHonE_mapExpr e env]
  exact evalHonE_sound (mapExpr e) env ρ hρ

private def spqrSendOut : HVal → HVal → HVal
  | .bnd .zero ck, .bnd .zero cr =>
      mkPair (mkBnd .zero (ck + cr + 8128)) (mkPair .top (mkBnd .zero (ck + cr + 8128)))
  | .bot, .bnd .zero cr =>
      mkPair (mkBnd .zero (cr + 8128)) (mkPair .top (mkBnd .zero (cr + 8128)))
  | .bnd .zero ck, .bot =>
      mkPair (mkBnd .zero (ck + 8128)) (mkPair .top (mkBnd .zero (ck + 8128)))
  | .bot, .bot => mkPair .bot (mkPair .top .bot)
  | _, _ => .top

private def aeadEncOut : HVal → HVal
  | .bot => .bot
  | .bnd vt c => mkBnd vt (c + 24)
  | _ => .top

private def evalHonQ : pqPrfHmacIface.Tag → HVal → HVal
  | .inl (.inl .x25519), _ => .bnd .zero 32
  | .inl (.inl .x25519Base), _ => .bnd .zero 32
  | .inl (.inl .pow8), _ => .bnd .zero 32
  | .inl (.inl .sigPkGen), _ => .bnd .zero 32
  | .inl (.inl (.sigSign _)), _ => .bnd .zero 64
  | .inl (.inl .kemKeyGen), _ => mkPair (.bnd .zero 1568) (.bnd .zero 3168)
  | .inl (.inl .kemEncaps), _ => mkPair (.bnd .zero 32) (.bnd .zero 1568)
  | .inl (.inl .kemDecaps), _ => .bnd .zero 32
  | .inl (.inl (.hkdfDerive96 _)), _ =>
      mkPair (.bnd .zero 32) (mkPair (.bnd .zero 32) (.bnd .zero 32))
  | .inl (.inr .rootCreateChain), _ => mkPair (.bnd .zero 32) (.bnd .zero 32)
  | .inl (.inr .chainKdfSeed), _ => .bnd .zero 32
  | .inl (.inr .chainKdfNext), _ => .bnd .zero 32
  | .inl (.inr (.deriveMsgKeys _)), _ =>
      mkPair (.bnd .zero 32) (mkPair (.bnd .zero 32) (.bnd .zero 16))
  | .inl (.inr (.spqrInitSend _ _)), x => spqrSendOut (fstHV x) (sndHV x)
  | .inl (.inr (.aeadEnc _ _ _)), x => aeadEncOut (sndHV (sndHV x))
  | .inl (.inr (.aeadDec _ _ _)), x => sndHV (sndHV x)
  | .inr _, _ => .bnd .zero 32
  | _, _ => .top

private def evalLegQ : PTag → HVal → HVal
  | .x25519, _ | .x25519Base, _ | .pow8, _ | .sigPkGen, _ | .kemDecaps, _
  | .chainKdfSeed, _ | .chainKdfNext, _ => .bnd .zero 32
  | .sigSign _, _ => .bnd .zero 64
  | .kemKeyGen, _ => mkPair (.bnd .zero 1568) (.bnd .zero 3168)
  | .kemEncaps, _ => mkPair (.bnd .zero 32) (.bnd .zero 1568)
  | .hkdfDerive96 _, _ => mkPair (.bnd .zero 32) (mkPair (.bnd .zero 32) (.bnd .zero 32))
  | .rootCreateChain, _ => mkPair (.bnd .zero 32) (.bnd .zero 32)
  | .deriveMsgKeys _, _ => mkPair (.bnd .zero 32) (mkPair (.bnd .zero 32) (.bnd .zero 16))
  | .spqrInitSend _ _, x => spqrSendOut (fstHV x) (sndHV x)
  | .aeadEnc _ _ _, x => aeadEncOut (sndHV (sndHV x))
  | .aeadDec _ _ _, x => sndHV (sndHV x)
  | _, _ => .top

private def evalLegSamp : PSamp → HVal
  | .bool | .index _ => .top
  | .bytes32 => .bnd .zero 32
  | .random64 => .bnd .zero 64
  | .drKey96 => mkPair (.bnd .zero 32) (mkPair (.bnd .zero 32) (.bnd .zero 32))
  | .msgKeys80 => mkPair (.bnd .zero 32) (mkPair (.bnd .zero 32) (.bnd .zero 16))

private theorem spqr_arith {a b ck cr mA mM : ℕ}
    (h1 : a ≤ 0 + ck) (h2 : b ≤ 0 + cr)
    (hA : mA ≤ a + b + 8128) (hM : mM ≤ a + b + 8128) :
    mA ≤ 0 + (ck + cr + 8128) ∧ mM ≤ 0 + (ck + cr + 8128) := by
  omega

set_option linter.unusedSimpArgs false in
private theorem evalHonQ_sound {m_pt m_ct : ℕ} (g : pqPrfHmacIface.Tag)
    (hv : HVal) (x : (pqPrfHmacIface.dom g).denote) (y : (pqPrfHmacIface.cod g).denote)
    (hx : SatHV m_pt m_ct (pqPrfHmacIface.dom g) hv x) (hy : hmHonAns g x y) :
    SatHV m_pt m_ct (pqPrfHmacIface.cod g) (evalHonQ g hv) y := by
  obtain ⟨a, ha, rfl⟩ := hy
  rcases g with (t0 | t0) | m
  · dsimp only [pqPrfHmacWireSecW, IntAnsHonest, PrimAnsHonest] at ha ⊢
    obtain ⟨P, hP, _, hmem⟩ := ha
    cases t0 <;> simp only [AuthPTag.enc, primImpl, support_pure, Set.mem_singleton_iff] at hmem <;> subst hmem
    case x25519 => change (P.x25519 x.1 x.2).length ≤ 0 + 32; rw [hP.x25519_len]
    case x25519Base => change (P.x25519Base x).length ≤ 0 + 32; rw [hP.x25519Base_len]
    case pow8 => change (P.pow8 x).length ≤ 0 + 32; rw [hP.pow8_len]
    case sigPkGen => change (P.sigPkGen x).length ≤ 0 + 32; rw [hP.sigPkGen_eq_x25519Base, hP.x25519Base_len]
    case sigSign => change (P.sigSign x.1 x.2.1 x.2.2).length ≤ 0 + 64; rw [sigSign_byte_len hP]
    case kemKeyGen =>
      have hk := hP.kemKeyGen_valid x; dsimp only [kyberPkLen] at hk
      change (P.kemKeyGen x).1.length ≤ 0 + 1568 ∧ (P.kemKeyGen x).2.length ≤ 0 + 3168; omega
    case kemEncaps =>
      dsimp only [AuthPTag.dec, evalHonQ]; rw [mkPair_eq]
      rcases heq : P.kemEncaps x.1 x.2 with _ | ⟨ss, ct⟩
      · trivial
      · have hk := hP.kemEncaps_len x.1 x.2 ss ct heq; change ss.length ≤ 0 + 32 ∧ ct.length ≤ 0 + 1568; omega
    case kemDecaps =>
      dsimp only [AuthPTag.dec]
      rcases heq : P.kemDecaps x.1 x.2 with _ | ss
      · trivial
      · have hk := hP.kemDecaps_len x.1 x.2 ss heq; change ss.length ≤ 0 + 32; omega
    case hkdfDerive96 =>
      have hk := hkdfDerive96_byte_lens hP x
      change (P.hkdfDerive96 x).rootKey.length ≤ 0 + 32 ∧ (P.hkdfDerive96 x).chainKey.length ≤ 0 + 32 ∧
        (P.hkdfDerive96 x).pqrKey.length ≤ 0 + 32; omega
    case isCanonical | sigVerify => trivial
  · dsimp only [pqPrfHmacWireSecW, IntAnsHonest, PrimAnsHonest] at ha ⊢
    obtain ⟨P, hP, hSpqr, hmem⟩ := ha
    cases t0 <;> simp only [AuthPTag.enc, FirstMsgPTag.enc, primImpl, support_pure, Set.mem_singleton_iff] at hmem <;> subst hmem
    case rootCreateChain =>
      have hr := rootCreateChain_byte_lens hP x.1 x.2
      change (P.rootCreateChain x.1 x.2).1.length ≤ 0 + 32 ∧ (P.rootCreateChain x.1 x.2).2.length ≤ 0 + 32; omega
    case chainKdfSeed => have := (chainKdf_byte_lens hP x).1; change (P.chainKdfSeed x).length ≤ 0 + 32; omega
    case chainKdfNext => have := (chainKdf_byte_lens hP x).2; change (P.chainKdfNext x).length ≤ 0 + 32; omega
    case deriveMsgKeys =>
      have hd := deriveMsgKeys_byte_lens hP x.1 x.2
      change (P.deriveMsgKeys x.1 x.2).cipherKey.length ≤ 0 + 32 ∧ (P.deriveMsgKeys x.1 x.2).macKey.length ≤ 0 + 32 ∧
        (P.deriveMsgKeys x.1 x.2).iv.length ≤ 0 + 16; omega
    case spqrInitSend =>
      have hx1 := fstHV_sound hx; have hx2 := sndHV_sound hx; dsimp only [evalHonQ]
      cases hf1 : fstHV hv with
      | top | pair _ _ => exact satHV_top m_pt m_ct _ _
      | bot => rw [hf1] at hx1; exact False.elim hx1
      | bnd vt1 ck =>
        cases vt1 with
        | pt | ct | both => exact satHV_top m_pt m_ct _ _
        | zero =>
          cases hf2 : sndHV hv with
          | top | pair _ _ => exact satHV_top m_pt m_ct _ _
          | bot => rw [hf2] at hx2; exact False.elim hx2
          | bnd vt2 cr =>
            cases vt2 with
            | pt | ct | both => exact satHV_top m_pt m_ct _ _
            | zero =>
              rw [hf1] at hx1; rw [hf2] at hx2
              dsimp only [spqrSendOut, AuthPTag.dec, FirstMsgPTag.dec]; rw [mkPair_eq, mkPair_eq, mkBnd_eq]
              rcases heq : P.spqrInitSend x.1 x.2 with _ | ⟨stA, salt?, pqm⟩
              · trivial
              · obtain ⟨hA, hM⟩ := hSpqr.1 x.1 x.2 stA salt? pqm heq
                have hsp := spqr_arith hx1 hx2 hA hM
                exact ⟨hsp.1, satHV_top m_pt m_ct (.opt (PB 32)) salt?, hsp.2⟩
    case spqrInitRecv => exact satHV_top m_pt m_ct _ _
    case aeadEnc =>
      have hptS := sndHV_sound (sndHV_sound hx); dsimp only [evalHonQ]
      cases hptV : sndHV (sndHV hv) with
      | top | pair _ _ => exact satHV_top m_pt m_ct _ _
      | bot => rw [hptV] at hptS; exact False.elim hptS
      | bnd vt c0 =>
        rw [hptV] at hptS; dsimp only [aeadEncOut]; rw [mkBnd_eq]
        have hct := aeadEnc_byte_len_le hP (_root_.SignalPqxdh.Costed.msgKeysOfV x.1) x.2.1 x.2.2
        dsimp only [SatHV, SatBaseHV] at hptS ⊢
        change (P.aeadEnc (_root_.SignalPqxdh.Costed.msgKeysOfV x.1) x.2.1 x.2.2).length ≤ vt.val m_pt m_ct + (c0 + 24); omega
    case aeadDec =>
      have hctS := sndHV_sound (sndHV_sound hx); dsimp only [evalHonQ, AuthPTag.dec, FirstMsgPTag.dec]
      rcases heq : P.aeadDec _ x.2.1 x.2.2 with _ | pt; · trivial
      cases hctV : sndHV (sndHV hv) with
      | top => exact satHV_top m_pt m_ct _ _
      | bot | pair _ _ => rw [hctV] at hctS; exact False.elim hctS
      | bnd vt c0 =>
        rw [hctV] at hctS; have hpt := aeadDec_byte_len_le hP _ x.2.1 x.2.2 pt heq
        dsimp only [SatHV, SatBaseHV] at hctS ⊢; change pt.length ≤ vt.val m_pt m_ct + c0; omega
  · dsimp only [pqPrfHmacWireSecW, IntAnsHonest] at ha ⊢; change a.length ≤ 0 + 32; omega

private def evalGenC {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (evOp : O.Op → HVal → HVal) (evSmp : I.smp.Samp → HVal)
    (evQ : I.Tag → HVal → HVal) :
    {Γ : List (Ty S_sig)} → {t : Ty S_sig} → Comp O I Γ t → List HVal → HVal
  | _, _, .ret e, env => evalGenE evOp e env
  | _, _, .bind c k, env =>
      withHV (evalGenC evOp evSmp evQ c env) fun hc => evalGenC evOp evSmp evQ k (hc :: env)
  | _, _, .ite _ c d, env =>
      joinHV (evalGenC evOp evSmp evQ c env) (evalGenC evOp evSmp evQ d env)
  | _, _, .caseOpt e n s, env =>
      withHV (evalGenE evOp e env) fun he =>
        joinHV (evalGenC evOp evSmp evQ n env) (evalGenC evOp evSmp evQ s (he :: env))
  | _, _, .caseSum e l r, env =>
      withHV (evalGenE evOp e env) fun he =>
        joinHV (evalGenC evOp evSmp evQ l (fstHV he :: env))
               (evalGenC evOp evSmp evQ r (sndHV he :: env))
  | _, _, .sample s _, _ => evSmp s
  | _, _, .query g e, env => evQ g (evalGenE evOp e env)
  | _, _, .iter _ init body, env =>
      withHV (evalGenE evOp init env) fun hi =>
        let hb := evalGenC evOp evSmp evQ body (hi :: env)
        if leHV hb hi then hi else .top
  | _, _, .findM _ l _, env => evalGenE evOp l env
  | _, _, .anyM _ _ _, _ => .top
  | _, _, .mapM _ l f, env =>
      withHV (evalGenE evOp l env) fun hl => evalGenC evOp evSmp evQ f (hl :: env)
  | _, _, .consumeFirstM _ l _ mk, env =>
      withHV (evalGenE evOp l env) fun hl =>
        mkPair .top (joinHV hl (evalGenE evOp mk (hl :: env)))
  | _, _, .foldM _ l z f, env =>
      withHV (evalGenE evOp l env) fun hl =>
      withHV (evalGenE evOp z env) fun hz =>
        let hf := evalGenC evOp evSmp evQ f (hl :: hz :: env)
        if leHV hf hz then hz else .top

private abbrev evalHonC {Γ t} := @evalGenC pqAtomicSig pqAtomicOps _ _ pqPrfHmacIface
  evalHonOp (fun _ => .top) evalHonQ Γ t

private abbrev evalHonCAi {Γ t} := @evalGenC pqAtomicSig pqAtomicOps _ _ aiPrfHmac.toIface
  evalHonOp (fun _ => .top) evalHonQ Γ t

private abbrev evalLegC {Γ t} := @evalGenC pqSig pqxdhOps _ _ pqPrimIface
  evalLegOp evalLegSamp evalLegQ Γ t

section LoopSat

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (A : AnsPred I)

private theorem gsupp_iterM_sat {m_pt m_ct : ℕ} {t : Ty pqAtomicSig} {hi : HVal}
    {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote}
    (hf : ∀ a, SatHV m_pt m_ct t hi a → ∀ b ∈ gsupp I A (f a), SatHV m_pt m_ct t hi b) :
    ∀ (n : ℕ) (a : t.denote), SatHV m_pt m_ct t hi a →
      ∀ y ∈ gsupp I A (iterM f n a), SatHV m_pt m_ct t hi y
  | 0, _, ha, _, hy => (mem_gsupp_pure hy) ▸ ha
  | n + 1, a, ha, y, hy => by
      obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
      exact gsupp_iterM_sat hf n x (hf a ha x hx) y hy'

private theorem gsupp_findML_mem {α : Type}
    {p : α → OracleComp (unifSpec + wireSpec I) Bool} :
    ∀ (xs : List α) {y : Option α},
      y ∈ gsupp I A (findML p xs) → ∀ a, y = some a → a ∈ xs
  | [], _, hy, _, ha => by cases (mem_gsupp_pure hy).symm.trans ha
  | x :: xs, y, hy, a, ha => by
      obtain ⟨b, _, hy'⟩ := mem_gsupp_bind hy
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hy'
        exact List.mem_cons_of_mem x (gsupp_findML_mem xs hy' a ha)
      · simp only [↓reduceIte] at hy'
        cases (mem_gsupp_pure hy').symm.trans ha
        exact List.mem_cons_self ..

private theorem gsupp_mapML_sat {m_pt m_ct : ℕ} {a b : Ty pqAtomicSig} {ha hb : HVal}
    {f : a.denote → OracleComp (unifSpec + wireSpec I) b.denote}
    (hf : ∀ x, SatHV m_pt m_ct a ha x → ∀ y ∈ gsupp I A (f x), SatHV m_pt m_ct b hb y) :
    ∀ (xs : List a.denote), (∀ x ∈ xs, SatHV m_pt m_ct a ha x) →
      ∀ ys ∈ gsupp I A (mapML f xs), ∀ y ∈ ys, SatHV m_pt m_ct b hb y
  | [], _, _, hys, _, hy => by cases (mem_gsupp_pure hys) ▸ hy
  | x :: xs, hxs, ys, hys, y, hy => by
      obtain ⟨hd, hhd, hy1⟩ := mem_gsupp_bind hys
      obtain ⟨tl, htl, hy2⟩ := mem_gsupp_bind hy1
      have hys_eq := mem_gsupp_pure hy2
      subst hys_eq
      rcases List.mem_cons.1 hy with rfl | hmem
      · exact hf x (hxs x (List.mem_cons_self ..)) y hhd
      · exact gsupp_mapML_sat hf xs (fun x' hx' => hxs x' (List.mem_cons_of_mem x hx')) tl htl y hmem

private theorem gsupp_consumeFirstML_sat {m_pt m_ct : ℕ} {a : Ty pqAtomicSig} {hl hmk : HVal}
    {p : a.denote → OracleComp (unifSpec + wireSpec I) Bool}
    {mk : a.denote → a.denote}
    (hmkS : ∀ x, SatHV m_pt m_ct a hl x → SatHV m_pt m_ct a hmk (mk x)) :
    ∀ (xs : List a.denote), (∀ x ∈ xs, SatHV m_pt m_ct a hl x) →
      ∀ out ∈ gsupp I A (consumeFirstML p mk xs),
        SatHV m_pt m_ct (.prod .bool (.list a)) (mkPair .top (joinHV hl hmk)) out
  | [], _, out, hout => by
      rw [mkPair_eq]
      have hout_eq := mem_gsupp_pure hout
      subst hout_eq
      exact ⟨trivial, fun _ h => nomatch h⟩
  | x :: xs, hxs, out, hout => by
      rw [mkPair_eq]
      have hx := hxs x (List.mem_cons_self ..)
      have htl : ∀ x' ∈ xs, SatHV m_pt m_ct a hl x' :=
        fun x' hx' => hxs x' (List.mem_cons_of_mem x hx')
      obtain ⟨b, _, hout1⟩ := mem_gsupp_bind hout
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hout1
        obtain ⟨rest, hrest, hout2⟩ := mem_gsupp_bind hout1
        have hout_eq := mem_gsupp_pure hout2
        subst hout_eq
        have ih := gsupp_consumeFirstML_sat hmkS xs htl rest hrest
        rw [mkPair_eq] at ih
        refine ⟨trivial, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hmem
        · exact joinHV_left a hl hmk hx
        · exact ih.2 y hmem
      · simp only [↓reduceIte] at hout1
        have hout_eq := mem_gsupp_pure hout1
        subst hout_eq
        refine ⟨trivial, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hmem
        · exact joinHV_right a hl hmk (hmkS x hx)
        · exact joinHV_left a hl hmk (htl y hmem)

private theorem gsupp_foldML_sat {m_pt m_ct : ℕ} {a t : Ty pqAtomicSig} {hl hz : HVal}
    {f : a.denote → t.denote → OracleComp (unifSpec + wireSpec I) t.denote}
    (hf : ∀ x acc, SatHV m_pt m_ct a hl x → SatHV m_pt m_ct t hz acc →
      ∀ acc' ∈ gsupp I A (f x acc), SatHV m_pt m_ct t hz acc') :
    ∀ (xs : List a.denote) (acc : t.denote),
      (∀ x ∈ xs, SatHV m_pt m_ct a hl x) → SatHV m_pt m_ct t hz acc →
      ∀ y ∈ gsupp I A (foldML f acc xs), SatHV m_pt m_ct t hz y
  | [], _, _, hacc, _, hy => (mem_gsupp_pure hy) ▸ hacc
  | x :: xs, acc, hxs, hacc, y, hy => by
      obtain ⟨acc', hacc', hy'⟩ := mem_gsupp_bind hy
      exact gsupp_foldML_sat hf xs acc'
        (fun x' hx' => hxs x' (List.mem_cons_of_mem x hx'))
        (hf x acc (hxs x (List.mem_cons_self ..)) hacc acc' hacc') y hy'

end LoopSat

private theorem satHV_inl_fst {m_pt m_ct : ℕ} {a b : Ty pqAtomicSig} {hv : HVal} {x : a.denote}
    (h : SatHV m_pt m_ct (.sum a b) hv (.inl x)) : SatHV m_pt m_ct a (fstHV hv) x := by
  cases hv with | top => exact satHV_top m_pt m_ct a x | bot | bnd _ _ => exact False.elim h | pair _ _ => exact h

private theorem satHV_inr_snd {m_pt m_ct : ℕ} {a b : Ty pqAtomicSig} {hv : HVal} {y : b.denote}
    (h : SatHV m_pt m_ct (.sum a b) hv (.inr y)) : SatHV m_pt m_ct b (sndHV hv) y := by
  cases hv with | top => exact satHV_top m_pt m_ct b y | bot | bnd _ _ => exact False.elim h | pair _ _ => exact h

private theorem evalAtomicC_sound {m_pt m_ct : ℕ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (A : AnsPred I) (evQ : I.Tag → HVal → HVal)
    (hQ : ∀ (g : I.Tag) (hv : HVal) (x : (I.dom g).denote) (y : (I.cod g).denote),
      SatHV m_pt m_ct (I.dom g) hv x → A g x y → SatHV m_pt m_ct (I.cod g) (evQ g hv) y) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I Γ t) (env : List HVal) (ρ : Env Γ),
      SatHEnv m_pt m_ct env ρ →
      ∀ y ∈ gsupp I A (wireEval c ρ),
        SatHV m_pt m_ct t (evalGenC evalHonOp (fun _ => .top) evQ c env) y
  | _, _, .ret e, env, ρ, hρ, _, hy => (mem_gsupp_pure hy) ▸ evalHonE_sound e env ρ hρ
  | _, _, .bind c k, env, ρ, hρ, y, hy => by
      dsimp only [evalGenC]; rw [withHV_eq]; obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
      exact evalAtomicC_sound A evQ hQ k _ (.cons x ρ) (satHEnv_cons (evalAtomicC_sound A evQ hQ c env ρ hρ x hx) hρ) y hy'
  | _, t, .ite _ c d, env, ρ, hρ, y, hy => by
      dsimp only [evalGenC, wireEval] at hy ⊢; split_ifs at hy
      · exact joinHV_left t _ _ (evalAtomicC_sound A evQ hQ c env ρ hρ y hy)
      · exact joinHV_right t _ _ (evalAtomicC_sound A evQ hQ d env ρ hρ y hy)
  | _, u, .caseOpt e n s, env, ρ, hρ, y, hy => by
      dsimp only [evalGenC, wireEval] at hy ⊢; rw [withHV_eq]; have he := evalHonE_sound e env ρ hρ
      cases hv : e.eval ρ with
      | none => rw [hv] at hy; exact joinHV_left u _ _ (evalAtomicC_sound A evQ hQ n env ρ hρ y hy)
      | some x => rw [hv] at hy he; exact joinHV_right u _ _ (evalAtomicC_sound A evQ hQ s _ (.cons x ρ) (satHEnv_cons he hρ) y hy)
  | _, v, .caseSum e l r, env, ρ, hρ, y, hy => by
      dsimp only [evalGenC, wireEval] at hy ⊢; rw [withHV_eq]; have he := evalHonE_sound e env ρ hρ
      cases hv : e.eval ρ with
      | inl x => rw [hv] at hy he; exact joinHV_left v _ _ (evalAtomicC_sound A evQ hQ l _ (.cons x ρ) (satHEnv_cons (satHV_inl_fst he) hρ) y hy)
      | inr z => rw [hv] at hy he; exact joinHV_right v _ _ (evalAtomicC_sound A evQ hQ r _ (.cons z ρ) (satHEnv_cons (satHV_inr_snd he) hρ) y hy)
  | _, _, .sample _ _, _, _, _, y, _ => satHV_top m_pt m_ct _ y
  | _, _, .query g e, env, ρ, hρ, y, hy => by
      dsimp only [evalGenC]
      exact hQ g (evalGenE evalHonOp e env) (e.eval ρ) y (evalHonE_sound e env ρ hρ) ((mem_gsupp_comp_query_iff A g e ρ y).1 hy)
  | _, t, .iter n init body, env, ρ, hρ, y, hy => by
      dsimp only [evalGenC, wireEval] at hy ⊢; rw [withHV_eq]; set hi := evalGenE evalHonOp init env
      by_cases hle : leHV (evalGenC evalHonOp (fun _ => .top) evQ body (hi :: env)) hi = true
      · simp only [hle, ↓reduceIte]
        exact gsupp_iterM_sat A (fun a ha b hb' => leHV_sound t hle
          (evalAtomicC_sound A evQ hQ body (hi :: env) (.cons a ρ) (satHEnv_cons ha hρ) b hb'))
          n (init.eval ρ) (evalHonE_sound init env ρ hρ) y hy
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]; exact satHV_top m_pt m_ct t y
  | _, _, .findM _ l _, env, ρ, hρ, y, hy => by
      dsimp only [evalGenC, wireEval] at hy ⊢
      cases y with | none => trivial | some a => exact evalHonE_sound l env ρ hρ a (List.mem_of_mem_take (gsupp_findML_mem A _ hy a rfl))
  | _, _, .anyM _ _ _, _, _, _, _, _ => trivial
  | _, _, .mapM _ l f, env, ρ, hρ, y, hy => by
      dsimp only [evalGenC, wireEval] at hy ⊢; rw [withHV_eq]
      exact gsupp_mapML_sat A (fun x hx z hz => evalAtomicC_sound A evQ hQ f _ (.cons x ρ) (satHEnv_cons hx hρ) z hz)
        _ (fun x hx => evalHonE_sound l env ρ hρ x (List.mem_of_mem_take hx)) y hy
  | _, _, .consumeFirstM _ l _ mk, env, ρ, hρ, y, hy => by
      dsimp only [evalGenC, wireEval] at hy ⊢; rw [withHV_eq]
      exact gsupp_consumeFirstML_sat A (fun x hx => evalHonE_sound mk _ (.cons x ρ) (satHEnv_cons hx hρ))
        _ (fun x hx => evalHonE_sound l env ρ hρ x (List.mem_of_mem_take hx)) y hy
  | _, u, .foldM _ l z f, env, ρ, hρ, y, hy => by
      dsimp only [evalGenC, wireEval] at hy ⊢; rw [withHV_eq, withHV_eq]
      set hz := evalGenE evalHonOp z env
      by_cases hle : leHV (evalGenC evalHonOp (fun _ => .top) evQ f (evalGenE evalHonOp l env :: hz :: env)) hz = true
      · simp only [hle, ↓reduceIte]
        exact gsupp_foldML_sat A (fun x acc hx hacc acc' hacc' => leHV_sound u hle
          (evalAtomicC_sound A evQ hQ f _ (.cons x (.cons acc ρ)) (satHEnv_cons hx (satHEnv_cons hacc hρ)) acc' hacc'))
          _ (z.eval ρ) (fun x hx => evalHonE_sound l env ρ hρ x (List.mem_of_mem_take hx)) (evalHonE_sound z env ρ hρ) y hy
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]; exact satHV_top m_pt m_ct u y

private theorem evalHonC_sound {m_pt m_ct : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (env : List HVal) (ρ : Env Γ)
    (hρ : SatHEnv m_pt m_ct env ρ) :
    ∀ y ∈ gsupp pqPrfHmacIface hmHonAns (wireEval c ρ), SatHV m_pt m_ct t (evalHonC c env) y :=
  evalAtomicC_sound hmHonAns evalHonQ evalHonQ_sound c env ρ hρ

private theorem evalHonCAi_sound {m_pt m_ct : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps aiPrfHmac.toIface Γ t) (env : List HVal) (ρ : Env Γ)
    (hρ : SatHEnv m_pt m_ct env ρ) :
    ∀ y ∈ gsupp aiPrfHmac.toIface hmHonAnsAi (wireEval c ρ), SatHV m_pt m_ct t (evalHonCAi c env) y :=
  evalAtomicC_sound hmHonAnsAi evalHonQ evalHonQ_sound c env ρ hρ

private abbrev evalAP {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) :=
  wireEval (mapComp tlAuthPrim c) ρ

private theorem evalLegSamp_sound {m_pt m_ct : ℕ} {Γ : List (Ty pqAtomicSig)} (s : PSamp)
    (ρ : Env Γ) {y : (embedTy s.ty).denote}
    (hy : y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (wireEval (mapSamp aiAuthPrim s) ρ)) :
    SatHV m_pt m_ct (embedTy s.ty) (evalLegSamp s) y := by
  cases s with
  | bool | index _ => trivial
  | bytes32 =>
      obtain ⟨bv, _, hy1⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hy1
      exact le_of_eq (word256ToBytes_length (v := bv))
  | random64 =>
      obtain ⟨b1, _, hy1⟩ := mem_gsupp_bind hy; obtain ⟨b2, _, hy2⟩ := mem_gsupp_bind hy1
      cases mem_gsupp_pure hy2
      change (word256ToBytes b1 ++ word256ToBytes b2).length ≤ 0 + 64
      have h1 := word256ToBytes_length (v := b1); have h2 := word256ToBytes_length (v := b2)
      rw [List.length_append]; omega
  | drKey96 =>
      obtain ⟨b1, _, hy1⟩ := mem_gsupp_bind hy; obtain ⟨b2, _, hy2⟩ := mem_gsupp_bind hy1
      obtain ⟨b3, _, hy3⟩ := mem_gsupp_bind hy2; cases mem_gsupp_pure hy3
      dsimp only [evalLegSamp]; rw [mkPair_eq, mkPair_eq]
      exact ⟨le_of_eq (word256ToBytes_length (v := b1)), le_of_eq (word256ToBytes_length (v := b2)),
        le_of_eq (word256ToBytes_length (v := b3))⟩
  | msgKeys80 =>
      obtain ⟨b1, _, hy1⟩ := mem_gsupp_bind hy; obtain ⟨b2, _, hy2⟩ := mem_gsupp_bind hy1
      obtain ⟨b3, _, hy3⟩ := mem_gsupp_bind hy2; cases mem_gsupp_pure hy3
      dsimp only [evalLegSamp]; rw [mkPair_eq, mkPair_eq]
      exact ⟨le_of_eq (word256ToBytes_length (v := b1)), le_of_eq (word256ToBytes_length (v := b2)),
        by change (CryptoVerification.E2E.toU8 (_root_.ReductionDsl.toLEBytes 16 b3)).length ≤ 0 + 16
           simp [CryptoVerification.E2E.toU8, _root_.ReductionDsl.toLEBytes]⟩

private theorem evalHonQ_of_authPTag {m_pt m_ct : ℕ} {Δ : List (Ty pqAtomicSig)}
    {t : AuthPTag} {e' : Expr pqAtomicOps Δ t.dom} {hv : HVal} {ρ : Env Δ} {y : t.cod.denote}
    (hy : y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (wireEval (Comp.query (I := aiAuthPrim.toIface) t e') ρ))
    (hx : SatHV m_pt m_ct t.dom hv (e'.eval ρ)) :
    SatHV m_pt m_ct t.cod (evalHonQ (.inl t) hv) y :=
  evalHonQ_sound (.inl t) hv (e'.eval ρ) y hx ((mem_gsupp_comp_query_iff (I := aiAuthPrim.toIface) hmPrimHonAns t e' ρ y).1 hy)

private theorem evalLegQ_sound {m_pt m_ct : ℕ} {Γ : List (Ty pqSig)} (g : PTag)
    (e : Expr pqxdhOps Γ g.dom) (env : List HVal) (ρ : Env (embedCtx Γ))
    (hρ : SatHEnv m_pt m_ct env ρ) {y : (embedTy g.cod).denote}
    (hy : y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP (.query g e) ρ)) :
    SatHV m_pt m_ct (embedTy g.cod) (evalLegQ g (evalGenE evalLegOp e env)) y := by
  have hx := evalLegE_sound e env ρ hρ
  cases g <;> (
    dsimp only [evalAP, mapComp, tlAuthPrim, mapAuthPrimQuery] at hy
    exact evalHonQ_of_authPTag hy hx)

private theorem evalLegC_sound {m_pt m_ct : ℕ} :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps pqPrimIface Γ t) (env : List HVal) (ρ : Env (embedCtx Γ)),
      SatHEnv m_pt m_ct env ρ →
      ∀ y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP c ρ),
        SatHV m_pt m_ct (embedTy t) (evalLegC c env) y
  | _, _, .ret e, env, ρ, hρ, _, hy => (mem_gsupp_pure hy) ▸ evalLegE_sound e env ρ hρ
  | _, _, .bind c k, env, ρ, hρ, y, hy => by
      dsimp only [evalLegC, evalGenC]; rw [withHV_eq]; obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
      exact evalLegC_sound k _ (.cons x ρ) (satHEnv_cons (evalLegC_sound c env ρ hρ x hx) hρ) y hy'
  | _, t, .ite _ c d, env, ρ, hρ, y, hy => by
      dsimp only [evalLegC, evalGenC, evalAP, mapComp, wireEval] at hy ⊢; split_ifs at hy
      · exact joinHV_left (embedTy t) _ _ (evalLegC_sound c env ρ hρ y hy)
      · exact joinHV_right (embedTy t) _ _ (evalLegC_sound d env ρ hρ y hy)
  | _, u, .caseOpt e n s, env, ρ, hρ, y, hy => by
      dsimp only [evalLegC, evalGenC, evalAP, mapComp, wireEval] at hy ⊢; rw [withHV_eq]; have he := evalLegE_sound e env ρ hρ
      cases hv : (mapExpr e).eval ρ with
      | none => rw [hv] at hy; exact joinHV_left (embedTy u) _ _ (evalLegC_sound n env ρ hρ y hy)
      | some x => rw [hv] at hy he; exact joinHV_right (embedTy u) _ _ (evalLegC_sound s _ (.cons x ρ) (satHEnv_cons he hρ) y hy)
  | _, v, .caseSum e l r, env, ρ, hρ, y, hy => by
      dsimp only [evalLegC, evalGenC, evalAP, mapComp, wireEval] at hy ⊢; rw [withHV_eq]; have he := evalLegE_sound e env ρ hρ
      cases hv : (mapExpr e).eval ρ with
      | inl x => rw [hv] at hy he; exact joinHV_left (embedTy v) _ _ (evalLegC_sound l _ (.cons x ρ) (satHEnv_cons (satHV_inl_fst he) hρ) y hy)
      | inr z => rw [hv] at hy he; exact joinHV_right (embedTy v) _ _ (evalLegC_sound r _ (.cons z ρ) (satHEnv_cons (satHV_inr_snd he) hρ) y hy)
  | _, _, .sample s _, _, ρ, _, _, hy => evalLegSamp_sound s ρ hy
  | _, _, .query g e, env, ρ, hρ, _, hy => evalLegQ_sound g e env ρ hρ hy
  | _, t, .iter n init body, env, ρ, hρ, y, hy => by
      dsimp only [evalLegC, evalGenC, evalAP, mapComp, wireEval] at hy ⊢; rw [withHV_eq]; set hi := evalGenE evalLegOp init env
      by_cases hle : leHV (evalGenC evalLegOp evalLegSamp evalLegQ body (hi :: env)) hi = true
      · simp only [hle, ↓reduceIte]
        exact gsupp_iterM_sat hmPrimHonAns (fun a ha b hb' => leHV_sound (embedTy t) hle
          (evalLegC_sound body (hi :: env) (.cons a ρ) (satHEnv_cons ha hρ) b hb'))
          n ((mapExpr init).eval ρ) (evalLegE_sound init env ρ hρ) y hy
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]; exact satHV_top m_pt m_ct (embedTy t) y
  | _, _, .findM _ l _, env, ρ, hρ, y, hy => by
      dsimp only [evalLegC, evalGenC, evalAP, mapComp, wireEval] at hy ⊢
      cases y with | none => trivial | some a => exact evalLegE_sound l env ρ hρ a (List.mem_of_mem_take (gsupp_findML_mem hmPrimHonAns _ hy a rfl))
  | _, _, .anyM _ _ _, _, _, _, _, _ => trivial
  | _, _, .mapM _ l f, env, ρ, hρ, y, hy => by
      dsimp only [evalLegC, evalGenC, evalAP, mapComp, wireEval] at hy ⊢; rw [withHV_eq]
      exact gsupp_mapML_sat hmPrimHonAns (fun x hx z hz => evalLegC_sound f _ (.cons x ρ) (satHEnv_cons hx hρ) z hz)
        _ (fun x hx => evalLegE_sound l env ρ hρ x (List.mem_of_mem_take hx)) y hy
  | _, _, .consumeFirstM _ l _ mk, env, ρ, hρ, y, hy => by
      dsimp only [evalLegC, evalGenC, evalAP, mapComp, wireEval] at hy ⊢; rw [withHV_eq]
      exact gsupp_consumeFirstML_sat hmPrimHonAns (fun x hx => evalLegE_sound mk _ (.cons x ρ) (satHEnv_cons hx hρ))
        _ (fun x hx => evalLegE_sound l env ρ hρ x (List.mem_of_mem_take hx)) y hy
  | _, u, .foldM _ l z f, env, ρ, hρ, y, hy => by
      dsimp only [evalLegC, evalGenC, evalAP, mapComp, wireEval] at hy ⊢; rw [withHV_eq, withHV_eq]
      set hz := evalGenE evalLegOp z env
      by_cases hle : leHV (evalGenC evalLegOp evalLegSamp evalLegQ f (evalGenE evalLegOp l env :: hz :: env)) hz = true
      · simp only [hle, ↓reduceIte]
        exact gsupp_foldML_sat hmPrimHonAns (fun x acc hx hacc acc' hacc' => leHV_sound (embedTy u) hle
          (evalLegC_sound f _ (.cons x (.cons acc ρ)) (satHEnv_cons hx (satHEnv_cons hacc hρ)) acc' hacc'))
          _ ((mapExpr z).eval ρ) (fun x hx => evalLegE_sound l env ρ hρ x (List.mem_of_mem_take hx)) (evalLegE_sound z env ρ hρ) y hy
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]; exact satHV_top m_pt m_ct (embedTy u) y

/-! ## §3. State & Response Shapes, `rfl` Arm Certificates, & `RoBothExInv` -/

private def p32 : HVal := .bnd .zero 32
private def p64 : HVal := .bnd .zero 64
private def p1568 : HVal := .bnd .zero 1568
private def p3168 : HVal := .bnd .zero 3168
private def p8192 : HVal := .bnd .zero 8192

private def mkTup : List HVal → HVal
  | [] => .top
  | [x] => x
  | x :: xs => mkPair x (mkTup xs)

private def hbDrKey32 : HVal := mkTup [p32, p32, p32]
private def hbPair32 : HVal := mkPair p32 p32
private def hbPrinEntry : HVal := mkPair .top (mkTup [p32, p32, p32, p32, .top])
private def hbSpkEntry : HVal := mkPair .top (mkTup [p32, p32, p64, p3168, p1568, p64, .top])
private def hbOpkEntry : HVal := mkPair .top (mkTup [p32, p32, .top])

private def hbBaseSt : HVal :=
  mkTup [.top, .top, hbPrinEntry, hbSpkEntry, hbOpkEntry,
    .top, .top, .top, .top, .top, .top, .top, .top, .top,
    mkPair .top hbDrKey32, mkPair .top hbPair32, .top]

private def hbFixedSt : HVal := mkPair (mkPair hbBaseSt .top) .top

private def hbIdealSess : HVal :=
  mkTup [.top, .top, .top, .top, .top, .top, .top, .top, .top, .top,
    .top, .top, .top, .bnd .pt 0, hbDrKey32, p32, p32, p32, p32, .top]

private def hbShadow : HVal := mkPair hbIdealSess .top
private def hbHmCore : HVal := mkTup [.top, hbFixedSt, .top]
private def hbHmSt : HVal := mkPair (mkPair hbHmCore .top) hbShadow
private def hbSendQ : HVal := mkTup [.top, .top, .top, .bnd .pt 0, .bnd .pt 0]
private def hbRecvQ : HVal := mkTup [.top, .top, .top, .top, .top, .top, .bnd .ct 0]

private def hbPreKeyMsgSend : HVal :=
  mkPair (mkTup [p32, p32, .top, .top, .top, p1568])
         (mkTup [p32, p8192, .bnd .pt 32])

private def hbRespTarget : HVal :=
  mkTup [.top,
    hbPair32,
    p32,
    hbPair32,
    mkTup [p32, .top, p32, p64, mkPair .top p32, .top, p1568, p64],
    hbPreKeyMsgSend,
    mkTup [hbDrKey32, p32, p32, hbPreKeyMsgSend],
    .top,
    mkTup [hbDrKey32, p32, p32, .bnd .both 0],
    hbDrKey32,
    hbPair32,
    .top]

private def hbEncCont : HVal := mkTup [.top, .top, .top, .bnd .pt 24, .top]

private def hbCont : HVal :=
  mkPair (mkTup [.top, .top, mkPair (.bnd .pt 0) (.bnd .pt 0),
      mkTup [sndHV hbPrinEntry, .top, mkTup [.top, .top, .bnd .pt 0],
        mkTup [p32, p32, p32, p1568, p32, p32],
        hbDrKey32, mkTup [p32, p32, p32, p32],
        .top, p8192, .top, .top, mkPair .top hbDrKey32, mkPair .top hbPair32],
      hbFixedSt, hbEncCont])
    p32

private def hbHmPre : HVal :=
  mkPair (mkPair (mkPair (mkPair hbRespTarget hbFixedSt) .top) hbShadow) hbCont

private abbrev HmFullStTy : Ty pqAtomicSig := .prod (.prod (embedTy hmStTy) roBothAvlTy) shA

private def legBaseWrap {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF) :
    Comp pqxdhOps pqPrimIface [.prod authHybridStateFixedTy arg]
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
  step fhst x

private abbrev OnlineCtx0 (arg : Ty pqSig) : List (Ty pqSig) :=
  [.prod (.prod hmStTy arg) idealShadowTy]
private abbrev OnlineCtx2 (arg : Ty pqSig) : List (Ty pqSig) :=
  arg :: hmStTy :: OnlineCtx0 arg
private abbrev OnlineCtx3 (arg : Ty pqSig) : List (Ty pqSig) :=
  idealShadowTy :: OnlineCtx2 arg
private abbrev OnlineCtx4 (arg : Ty pqSig) : List (Ty pqSig) :=
  .nat :: OnlineCtx3 arg
private abbrev OnlineCtx5 (arg : Ty pqSig) : List (Ty pqSig) :=
  authHybridStateFixedTy :: OnlineCtx4 arg
private abbrev OnlinePreCtx (arg : Ty pqSig) : List (Ty pqSig) :=
  muStTy :: OnlineCtx5 arg

private abbrev SendCtx2 : List (Ty pqSig) :=
  OnlineCtx2 _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy
private abbrev SendCtx3 : List (Ty pqSig) :=
  OnlineCtx3 _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy
private abbrev SendCtx4 : List (Ty pqSig) :=
  OnlineCtx4 _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy
private abbrev SendCtx5 : List (Ty pqSig) :=
  OnlineCtx5 _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy
private abbrev SendPreCtx : List (Ty pqSig) :=
  OnlinePreCtx _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy

private abbrev RecvCtx2 : List (Ty pqSig) :=
  OnlineCtx2 _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy
private abbrev RecvCtx3 : List (Ty pqSig) :=
  OnlineCtx3 _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy
private abbrev RecvCtx4 : List (Ty pqSig) :=
  OnlineCtx4 _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy
private abbrev RecvCtx5 : List (Ty pqSig) :=
  OnlineCtx5 _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy
private abbrev RecvPreCtx : List (Ty pqSig) :=
  OnlinePreCtx _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy

/-- Kernel-opaque `Prop` wrapper around `leHV (evalLegC c env) b = true` preventing kernel
deep recursion (`evalLegC` CPS unfolding) when beta-reducing `preStep` / `step` at call sites. -/
private structure LegLeOk {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (env : List HVal) (b : HVal) : Prop where
  ok : leHV (evalLegC c env) b = true

/-- Kernel-opaque `Prop` wrapper around `leHV (evalHonCAi c env) b = true`. -/
private structure HonAiLeOk {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps aiPrfHmac.toIface Γ t) (env : List HVal) (b : HVal) : Prop where
  ok : leHV (evalHonCAi c env) b = true

private theorem hb_init_ok (S : Setup) (b : QueryBudget) :
    leHV (sndHV (evalHonC (prfHmac1KeyKindProgH S b).init [.top])) hbHmSt = true := rfl

private theorem hb_leg0_ok (F : AuthKindFuels) :
    LegLeOk (legBaseWrap (fun fhst u => initPrin1KeyFixedKB F fhst u)) [mkPair hbFixedSt .top]
      (mkPair hbRespTarget hbFixedSt) := ⟨rfl⟩

private theorem hb_leg1_ok (F : AuthKindFuels) :
    LegLeOk (legBaseWrap (fun fhst u => corruptFixedKB F fhst u)) [mkPair hbFixedSt .top]
      (mkPair hbRespTarget hbFixedSt) := ⟨rfl⟩

private theorem hb_leg2_ok (F : AuthKindFuels) :
    LegLeOk (legBaseWrap (fun fhst x => genSpkFixedKB F fhst x)) [mkPair hbFixedSt .top]
      (mkPair hbRespTarget hbFixedSt) := ⟨rfl⟩

private theorem hb_leg3_ok (F : AuthKindFuels) :
    LegLeOk (legBaseWrap (fun fhst x => genOpkFixedKB F fhst x)) [mkPair hbFixedSt .top]
      (mkPair hbRespTarget hbFixedSt) := ⟨rfl⟩

private theorem hb_leg11_ok :
    LegLeOk (legBaseWrap (fun fhst sk => registerFixedKB fhst sk)) [mkPair hbFixedSt .top]
      (mkPair hbRespTarget hbFixedSt) := ⟨rfl⟩

private theorem hb_send_true_ok (S : Setup) (F : AuthKindFuels) :
    LegLeOk
      (hmSendKC (Γ₁ := SendCtx4) (Γ₂ := SendCtx5) (Γ₃ := SendPreCtx)
        (Γ₄ := SendCtx2) (Γ₅ := SendCtx3) (Δ := SendPreCtx)
        S F.K_on F.K_ro true .zero .zero .zero .zero .zero)
      [.top, hbFixedSt, .top, hbShadow, hbSendQ, hbHmCore, .top] hbHmPre := ⟨rfl⟩

private theorem hb_send_false_ok (S : Setup) (F : AuthKindFuels) :
    LegLeOk
      (hmSendKC (Γ₁ := SendCtx4) (Γ₂ := SendCtx5) (Γ₃ := SendPreCtx)
        (Γ₄ := SendCtx2) (Γ₅ := SendCtx3) (Δ := SendPreCtx)
        S F.K_on F.K_ro false .zero .zero .zero .zero .zero)
      [.top, hbFixedSt, .top, hbShadow, hbSendQ, hbHmCore, .top] hbHmPre := ⟨rfl⟩

private theorem hb_recv_true_ok (S : Setup) (F : AuthKindFuels) :
    LegLeOk
      (hmRecvKC (Γ₁ := RecvCtx4) (Γ₂ := RecvCtx5) (Γ₃ := RecvPreCtx)
        (Γ₄ := RecvCtx2) (Γ₅ := RecvCtx3) (Δ := RecvPreCtx)
        S F.K_on F.K_ro true .zero .zero .zero .zero .zero)
      [.top, hbFixedSt, .top, hbShadow, hbRecvQ, hbHmCore, .top] hbHmPre := ⟨rfl⟩

private theorem hb_recv_false_ok (S : Setup) (F : AuthKindFuels) :
    LegLeOk
      (hmRecvKC (Γ₁ := RecvCtx4) (Γ₂ := RecvCtx5) (Γ₃ := RecvPreCtx)
        (Γ₄ := RecvCtx2) (Γ₅ := RecvCtx3) (Δ := RecvPreCtx)
        S F.K_on F.K_ro false .zero .zero .zero .zero .zero)
      [.top, hbFixedSt, .top, hbShadow, hbRecvQ, hbHmCore, .top] hbHmPre := ⟨rfl⟩

private theorem hb_post_send_ok (F : AuthKindFuels) :
    HonAiLeOk (mapComp tlPrfHmac
        (hmPostRunC
          (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy :: SendPreCtx)
          F.K_on (.succ (.succ (.succ .zero))) .zero
          (.succ (.succ (.succ (.succ .zero))))))
      [hbHmPre, .top, hbFixedSt, .top, hbShadow, .top, .top, .top]
      (mkPair (mkPair hbRespTarget hbHmCore) hbShadow) := ⟨rfl⟩

private theorem hb_post_recv_ok (F : AuthKindFuels) :
    HonAiLeOk (mapComp tlPrfHmac
        (hmPostRunC
          (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy :: RecvPreCtx)
          F.K_on (.succ (.succ (.succ .zero))) .zero
          (.succ (.succ (.succ (.succ .zero))))))
      [hbHmPre, .top, hbFixedSt, .top, hbShadow, .top, .top, .top]
      (mkPair (mkPair hbRespTarget hbHmCore) hbShadow) := ⟨rfl⟩

/-! ### `RoBothExInv` Preservation on `emptyRoBothAvlE`, `syncRoBothC`, & Shadow RO Arms -/

private def RoBothExInv (t : roBothAvlTy.denote) : Prop :=
  ∃ L_key m hBnd, RoBothAvlInv L_key m hBnd t

private theorem roBothExInv_empty {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    RoBothExInv (emptyRoBothAvlE.eval ρ) :=
  ⟨0, 0, 0, roBothAvlInv_empty 0 ρ⟩

private theorem ro_32_of_hbFixedSt {m_pt m_ct : ℕ} {fhst : authFixedAtomicTy.denote}
    (h : SatHV m_pt m_ct authFixedAtomicTy hbFixedSt fhst) :
    ∀ kv ∈ stRoList fhst.1.1, DrKeyBytes32 kv.2 := by
  intro kv hkv
  have he := h.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 kv hkv
  exact he.2

private theorem root_32_of_hbFixedSt {m_pt m_ct : ℕ} {fhst : authFixedAtomicTy.denote}
    (h : SatHV m_pt m_ct authFixedAtomicTy hbFixedSt fhst) :
    ∀ kv ∈ stRootList fhst.1.1, Pair32Bytes32 kv.2 := by
  intro kv hkv
  have he := h.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 kv hkv
  exact he.2

private theorem hbFixedSt_withRo {m_pt m_ct : ℕ} {fhst : authFixedAtomicTy.denote}
    {ro' : roListAtomicTy.denote}
    (h : SatHV m_pt m_ct authFixedAtomicTy hbFixedSt fhst)
    (hro : ∀ kv ∈ ro', kv ∈ stRoList fhst.1.1 ∨ DrKeyBytes32 kv.2) :
    SatHV m_pt m_ct authFixedAtomicTy hbFixedSt (fhstWithBase fhst (baseWithRo fhst.1.1 ro')) := by
  have hb := h.1.1
  exact ⟨⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun kv hkv => (hro kv hkv).elim (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 kv) (And.intro trivial),
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, h.1.2⟩, h.2⟩

private theorem hbFixedSt_withRoot {m_pt m_ct : ℕ} {fhst : authFixedAtomicTy.denote}
    {rt' : roRootListAtomicTy.denote}
    (h : SatHV m_pt m_ct authFixedAtomicTy hbFixedSt fhst)
    (hrt : ∀ kv ∈ rt', kv ∈ stRootList fhst.1.1 ∨ Pair32Bytes32 kv.2) :
    SatHV m_pt m_ct authFixedAtomicTy hbFixedSt (fhstWithBase fhst (baseWithRoot fhst.1.1 rt')) := by
  have hb := h.1.1
  exact ⟨⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun kv hkv => (hrt kv hkv).elim (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 kv) (And.intro trivial),
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, h.1.2⟩, h.2⟩

private theorem satHV_respNone {m_pt m_ct : ℕ} :
    SatHV m_pt m_ct authRespAtomicTy hbRespTarget respNoneVal := trivial

private theorem satHV_respDrKey {m_pt m_ct : ℕ} {dk : Bytes × Bytes × Bytes}
    (h : DrKeyBytes32 dk) :
    SatHV m_pt m_ct authRespAtomicTy hbRespTarget (respDrKeyVal dk) := h

private theorem satHV_respRootKdf {m_pt m_ct : ℕ} {kp : Bytes × Bytes}
    (h : Pair32Bytes32 kp) :
    SatHV m_pt m_ct authRespAtomicTy hbRespTarget (respRootKdfVal kp.1 kp.2) := h

private theorem elim_let_ite_step_ret_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) {Γ : List (Ty pqAtomicSig)} {t₀ t₁ t₂ : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ t₂} {e₀ : Expr pqAtomicOps Γ t₀}
    {b : Expr pqAtomicOps (t₀ :: Γ) .bool} {e_true : Expr pqAtomicOps (t₀ :: Γ) t₂}
    {c₁ : Comp pqAtomicOps I (t₀ :: Γ) t₁} {e₂ : Expr pqAtomicOps (t₁ :: t₀ :: Γ) t₂}
    (hc : c = .bind (.ret e₀) (.ite b (.ret e_true) (.bind c₁ (.ret e₂))))
    (ρ : Env Γ) (out : t₂.denote) {P : Prop}
    (hout : out ∈ gsupp I A (wireEval c ρ))
    (htrue : ∀ (p0 : t₀.denote), p0 = e₀.eval ρ → out = e_true.eval (.cons p0 ρ) → P)
    (hfalse : ∀ (p0 : t₀.denote) (stepOut : t₁.denote),
      p0 = e₀.eval ρ → stepOut ∈ gsupp I A (wireEval c₁ (.cons p0 ρ)) →
      out = e₂.eval (.cons stepOut (.cons p0 ρ)) → P) : P := by
  subst hc; obtain ⟨p0, hp0, h1⟩ := mem_gsupp_bind hout
  have hp0_eq := mem_gsupp_pure hp0
  dsimp only [wireEval] at h1; split_ifs at h1
  · exact htrue p0 hp0_eq (mem_gsupp_pure h1)
  · obtain ⟨stepOut, hstep, h2⟩ := mem_gsupp_bind h1
    exact hfalse p0 stepOut hp0_eq hstep (mem_gsupp_pure h2)

private theorem liftExpr1_eval_loc {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ =
      (mapExpr e : Expr pqAtomicOps [embedTy a] (embedTy b)).eval (.cons (argE.eval ρ) .nil) := by
  dsimp only [liftExpr1, Expr.eval]
  exact exprRename_eval (mapExpr e) _ (.cons (argE.eval ρ) .nil) (.cons (argE.eval ρ) ρ)
    fun v => by cases v with | zero => rfl | succ w => nomatch w

private theorem liftExpr2_eval_loc {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      (mapExpr e : Expr pqAtomicOps [embedTy a, embedTy b] (embedTy c)).eval
        (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil)) := by
  dsimp only [liftExpr2, Expr.eval]
  have h0 : (exprRename Var.succ arg0).eval (.cons (arg1.eval ρ) ρ) = arg0.eval ρ :=
    exprRename_eval arg0 _ ρ (.cons (arg1.eval ρ) ρ) fun _ => rfl
  rw [h0]
  exact exprRename_eval (mapExpr e) _
    (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
    (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) ρ))
    fun v => by
      cases v with
      | zero => rfl
      | succ w => cases w with | zero => rfl | succ u => nomatch u

private theorem fixedRoCacheE_eval_loc {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (ρ : Env Γ) :
    (fixedRoCacheE fhstE).eval ρ = stRoList (fhstE.eval ρ).1.1 := by
  rw [fixedRoCacheE, liftExpr1_eval_loc]; rfl

private theorem fixedRootRoCacheE_eval_loc {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (ρ : Env Γ) :
    (fixedRootRoCacheE fhstE).eval ρ = stRootList (fhstE.eval ρ).1.1 := by
  rw [fixedRootRoCacheE, liftExpr1_eval_loc]; rfl

private theorem fixedSetRoCacheE_eval_loc {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy)
    (roE : Expr pqAtomicOps Γ roListAtomicTy) (ρ : Env Γ) :
    (fixedSetRoCacheE fhstE roE).eval ρ =
      fhstWithBase (fhstE.eval ρ) (baseWithRo (fhstE.eval ρ).1.1 (roE.eval ρ)) := by
  dsimp only [fixedSetRoCacheE]; rw [liftExpr2_eval_loc]; rfl

private theorem fixedSetRootRoCacheE_eval_loc {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy)
    (rootE : Expr pqAtomicOps Γ roRootListAtomicTy) (ρ : Env Γ) :
    (fixedSetRootRoCacheE fhstE rootE).eval ρ =
      fhstWithBase (fhstE.eval ρ) (baseWithRoot (fhstE.eval ρ).1.1 (rootE.eval ρ)) := by
  dsimp only [fixedSetRootRoCacheE]; rw [liftExpr2_eval_loc]; rfl

private theorem aDrKeyAtomicE_eval_loc {Γ : List (Ty pqAtomicSig)}
    (dkE : Expr pqAtomicOps Γ (drKeyT (ℓ := 0) (Pt := Empty))) (ρ : Env Γ) :
    (aDrKeyAtomicE dkE).eval ρ = respDrKeyVal (dkE.eval ρ) := by
  rw [aDrKeyAtomicE, liftExpr1_eval_loc]; rfl

private theorem aRootKdfAtomicE_eval_loc {Γ : List (Ty pqAtomicSig)}
    (rkCkE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) :
    (aRootKdfAtomicE rkCkE).eval ρ = respRootKdfVal (rkCkE.eval ρ).1 (rkCkE.eval ρ).2 := by
  rw [aRootKdfAtomicE, liftExpr1_eval_loc]; rfl

private theorem env_get_zero_loc {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ_loc {a b : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

/-- Inductive `Prop` wrapper around `v ∈ gsupp I A (wireEval c ρ)`: kernel-opaque type
constructor preventing both elaborator and kernel `whnf` from unfolding `wireEval` on large ASTs. -/
private structure InGsuppW {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (A : AnsPred I) (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) (v : t.denote) : Prop where
  mem : v ∈ gsupp I A (wireEval c ρ)

/-- Inductive `Prop` wrapper around `v ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP c ρ)`. -/
private structure InGsuppAP {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) (v : (embedTy t).denote) : Prop where
  mem : v ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP c ρ)

private theorem syncRoBothC_exInv {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (ht : RoBothExInv (roBothE.eval ρ))
    (hRo : ∀ kv ∈ roListE.eval ρ, DrKeyBytes32 kv.2)
    (hRoot : ∀ kv ∈ rootListE.eval ρ, Pair32Bytes32 kv.2)
    {both' : roBothAvlTy.denote}
    (hboth' : InGsuppW A (syncRoBothC (I := I) cap roListE rootListE roBothE) ρ both') :
    RoBothExInv both' := by
  obtain ⟨L0, m, hBnd, hInv0⟩ := ht
  let L1 : ℕ := match (roListE.eval ρ).head? with | none => 0 | some kv => kv.1.length
  let L2 : ℕ := match (rootListE.eval ρ).head? with
    | none => 0 | some kv => max kv.1.1.length kv.1.2.length
  let L : ℕ := max L0 (max L1 L2)
  have hInvL : RoBothAvlInv L m hBnd (roBothE.eval ρ) :=
    hInv0.mono (Nat.le_max_left _ _) le_rfl le_rfl
  refine ⟨L, m + 1, max 1 hBnd + 2 * avlHeightCap cap,
    syncRoBothC_preserves A cap roListE rootListE roBothE ρ hInvL ?_ ?_ hboth'.mem⟩
  · intro kv hkv
    refine ⟨?_, hRo kv (List.mem_of_head? hkv)⟩
    have h1 : L1 = kv.1.length := by dsimp only [L1]; rw [hkv]
    omega
  · intro kv hkv
    refine ⟨?_, hRoot kv (List.mem_of_head? hkv)⟩
    have h2 : L2 = max kv.1.1.length kv.1.2.length := by dsimp only [L2]; rw [hkv]
    exact ⟨by omega, by omega⟩

private theorem roFixedShadowArmC_def_loc {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    roFixedShadowArmC Ai cap fsE secE =
      (Comp.ret (t := authFixedShadowStTy.prod (PB 192)) (.pair fsE secE)).bind
        (.ite (fixedHasWonE (.fst (.fst .v0)))
          (.ret (.pair aNoneAtomicE (.fst .v0)))
          ((roShadowStepC Ai cap
              (fixedRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)).bind
            (.ret (t := authRespAtomicTy.prod authFixedShadowStTy) (.pair (aDrKeyAtomicE (.fst .v0))
              (.pair (fixedSetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
                (.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1))))))))) := rfl

private theorem roRootFixedShadowArmC_def_loc {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    roRootFixedShadowArmC Ai cap fsE inpE =
      (Comp.ret (t := authFixedShadowStTy.prod (.prod (PB 32) (PB 32))) (.pair fsE inpE)).bind
        (.ite (fixedHasWonE (.fst (.fst .v0)))
          (.ret (.pair aNoneAtomicE (.fst .v0)))
          ((roRootShadowStepC Ai cap
              (fixedRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)).bind
            (.ret (t := authRespAtomicTy.prod authFixedShadowStTy) (.pair (aRootKdfAtomicE (.fst .v0))
              (.pair (fixedSetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
                (.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0)))))))) := rfl

private theorem roShadowStep_of {ι : Type} {T : OracleSpec ι} {Ai : AtomicIface T}
    {A : AnsPred Ai.toIface} {cap : ℕ} {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    {roListE : Expr pqAtomicOps Γ roListAtomicTy}
    {tblE : Expr pqAtomicOps Γ roAvlTy}
    {secE : Expr pqAtomicOps Γ (PB 192)} {ρ : Env Γ}
    {tbl0 : roAvlTy.denote}
    {out : (Ty.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy)).denote}
    (hout : out ∈ gsupp Ai.toIface A (wireEval (roShadowStepC Ai cap roListE tblE secE) ρ))
    (hTbl : tblE.eval ρ = tbl0)
    (ht : RoAvlInv L_key m hBnd tbl0)
    (hSec : (secE.eval ρ).length ≤ L_key) :
    DrKeyBytes32 out.1 ∧
      RoAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2 ∧
      (∀ kv ∈ out.2.1, kv ∈ roListE.eval ρ ∨ (kv.1 = secE.eval ρ ∧ DrKeyBytes32 kv.2)) :=
  roShadowStepC_preserves Ai A cap roListE tblE secE ρ hTbl ht hSec hout

private theorem roRootShadowStep_of {ι : Type} {T : OracleSpec ι} {Ai : AtomicIface T}
    {A : AnsPred Ai.toIface} {cap : ℕ} {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    {rootListE : Expr pqAtomicOps Γ roRootListAtomicTy}
    {tblE : Expr pqAtomicOps Γ roRootAvlTy}
    {inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))} {ρ : Env Γ}
    {tbl0 : roRootAvlTy.denote}
    {out : (Ty.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy)).denote}
    (hout : out ∈ gsupp Ai.toIface A (wireEval (roRootShadowStepC Ai cap rootListE tblE inpE) ρ))
    (hTbl : tblE.eval ρ = tbl0)
    (ht : RoRootAvlInv L_key m hBnd tbl0)
    (hInp : (inpE.eval ρ).1.length ≤ L_key ∧ (inpE.eval ρ).2.length ≤ L_key) :
    Pair32Bytes32 out.1 ∧
      RoRootAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2 ∧
      (∀ kv ∈ out.2.1, kv ∈ rootListE.eval ρ ∨ (kv.1 = inpE.eval ρ ∧ Pair32Bytes32 kv.2)) :=
  roRootShadowStepC_preserves Ai A cap rootListE tblE inpE ρ hTbl ht hInp hout

private theorem roFixedShadowArmC_exInv {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (A : AnsPred Ai.toIface) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    (hAvl : RoBothExInv (fsE.eval ρ).2)
    {out : (Ty.prod authRespAtomicTy authFixedShadowStTy).denote}
    (hout : out ∈ gsupp Ai.toIface A (wireEval (roFixedShadowArmC Ai cap fsE secE) ρ)) :
    (out = (respNoneVal, fsE.eval ρ)) ∨
      ∃ dk roList' roAvl',
        out = (respDrKeyVal dk, (fhstWithBase (fsE.eval ρ).1 (baseWithRo (fsE.eval ρ).1.1.1 roList'),
           (roAvl', (fsE.eval ρ).2.2))) ∧ DrKeyBytes32 dk ∧
        RoBothExInv (roAvl', (fsE.eval ρ).2.2) ∧
        (∀ kv ∈ roList', kv ∈ stRoList (fsE.eval ρ).1.1.1 ∨ DrKeyBytes32 kv.2) := by
  apply elim_let_ite_step_ret_loc (I := Ai.toIface) A (roFixedShadowArmC_def_loc Ai cap fsE secE) ρ out hout
  · intro p0 hp0_eq hret
    dsimp only [aNoneAtomicE, respNoneVal, Expr.eval, Expr.v0] at hret
    rw [env_get_zero_loc, congrArg Prod.fst hp0_eq] at hret; exact Or.inl hret
  · clear hout; intro p0 stepOut hp0_eq hstep hret
    have hp0_1 : p0.1 = fsE.eval ρ := congrArg Prod.fst hp0_eq
    have hp0_2 : p0.2 = secE.eval ρ := congrArg Prod.snd hp0_eq
    have ho : out = (respDrKeyVal stepOut.1, (fhstWithBase (fsE.eval ρ).1 (baseWithRo (fsE.eval ρ).1.1.1 stepOut.2.1),
        (stepOut.2.2, (fsE.eval ρ).2.2))) := by
      dsimp only [Expr.eval] at hret; rw [aDrKeyAtomicE_eval_loc, fixedSetRoCacheE_eval_loc] at hret
      dsimp only [Expr.eval, Expr.v0, Expr.v1] at hret
      rw [env_get_zero_loc, env_get_succ_loc, env_get_zero_loc, hp0_1] at hret; exact hret
    obtain ⟨L0, m, hBnd, hInv0⟩ := hAvl; let L := max L0 (secE.eval ρ).length
    have hInvL := hInv0.mono (L₂ := L) (Nat.le_max_left _ _) le_rfl le_rfl
    have hP := roShadowStep_of hstep (by dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero_loc, hp0_1]) hInvL.1
      (by dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero_loc, hp0_2]; exact Nat.le_max_right L0 _)
    exact Or.inr ⟨stepOut.1, stepOut.2.1, stepOut.2.2, ho, hP.1,
      ⟨L, m + 1, max 1 hBnd + 2 * avlHeightCap cap, hP.2.1, hInvL.2.mono le_rfl (Nat.le_succ m) (by omega)⟩,
      fun kv hkv => (hP.2.2 kv hkv).elim (fun hm => Or.inl (by
        rw [fixedRoCacheE_eval_loc] at hm; dsimp only [Expr.eval, Expr.v0] at hm
        rw [env_get_zero_loc, hp0_1] at hm; exact hm)) (fun h => Or.inr h.2)⟩

private theorem roRootFixedShadowArmC_exInv {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (A : AnsPred Ai.toIface) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    (hAvl : RoBothExInv (fsE.eval ρ).2)
    {out : (Ty.prod authRespAtomicTy authFixedShadowStTy).denote}
    (hout : out ∈ gsupp Ai.toIface A (wireEval (roRootFixedShadowArmC Ai cap fsE inpE) ρ)) :
    (out = (respNoneVal, fsE.eval ρ)) ∨
      ∃ kp rootList' rootAvl',
        out = (respRootKdfVal kp.1 kp.2, (fhstWithBase (fsE.eval ρ).1 (baseWithRoot (fsE.eval ρ).1.1.1 rootList'),
           ((fsE.eval ρ).2.1, rootAvl'))) ∧ Pair32Bytes32 kp ∧
        RoBothExInv ((fsE.eval ρ).2.1, rootAvl') ∧
        (∀ kv ∈ rootList', kv ∈ stRootList (fsE.eval ρ).1.1.1 ∨ Pair32Bytes32 kv.2) := by
  apply elim_let_ite_step_ret_loc (I := Ai.toIface) A (roRootFixedShadowArmC_def_loc Ai cap fsE inpE) ρ out hout
  · intro p0 hp0_eq hret
    dsimp only [aNoneAtomicE, respNoneVal, Expr.eval, Expr.v0] at hret
    rw [env_get_zero_loc, congrArg Prod.fst hp0_eq] at hret; exact Or.inl hret
  · clear hout; intro p0 stepOut hp0_eq hstep hret
    have hp0_1 : p0.1 = fsE.eval ρ := congrArg Prod.fst hp0_eq
    have hp0_2 : p0.2 = inpE.eval ρ := congrArg Prod.snd hp0_eq
    have ho : out = (respRootKdfVal stepOut.1.1 stepOut.1.2,
        (fhstWithBase (fsE.eval ρ).1 (baseWithRoot (fsE.eval ρ).1.1.1 stepOut.2.1),
         ((fsE.eval ρ).2.1, stepOut.2.2))) := by
      dsimp only [Expr.eval] at hret; rw [aRootKdfAtomicE_eval_loc, fixedSetRootRoCacheE_eval_loc] at hret
      dsimp only [Expr.eval, Expr.v0, Expr.v1] at hret
      rw [env_get_zero_loc, env_get_succ_loc, env_get_zero_loc, hp0_1] at hret; exact hret
    obtain ⟨L0, m, hBnd, hInv0⟩ := hAvl
    let L := max L0 (max (inpE.eval ρ).1.length (inpE.eval ρ).2.length)
    have hInvL := hInv0.mono (L₂ := L) (Nat.le_max_left _ _) le_rfl le_rfl
    have hP := roRootShadowStep_of hstep (by dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero_loc, hp0_1]) hInvL.2
      (by dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero_loc, hp0_2]; exact ⟨by dsimp [L]; omega, by dsimp [L]; omega⟩)
    exact Or.inr ⟨stepOut.1, stepOut.2.1, stepOut.2.2, ho, hP.1,
      ⟨L, m + 1, max 1 hBnd + 2 * avlHeightCap cap, hInvL.1.mono le_rfl (Nat.le_succ m) (by omega), hP.2.1⟩,
      fun kv hkv => (hP.2.2 kv hkv).elim (fun hm => Or.inl (by
        rw [fixedRootRoCacheE_eval_loc] at hm; dsimp only [Expr.eval, Expr.v0] at hm
        rw [env_get_zero_loc, hp0_1] at hm; exact hm)) (fun h => Or.inr h.2)⟩

/-! ## §4. Early-Reject Lemmas, Arm Preservation Wrappers, & Encoded Length `≤ n` -/

private theorem mem_evalAP_ret {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {e : Expr pqxdhOps Γ t} {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hy : y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP (.ret e) ρ)) :
    y = (mapExpr e).eval ρ :=
  mem_gsupp_pure hy

private theorem mem_gsuppAP_letV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : InGsuppAP (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k) ρ y) :
    ∃ x, x = (mapExpr e).eval ρ ∧ InGsuppAP (k .zero) (.cons x ρ) y := by
  obtain ⟨x, hx, hy1⟩ := mem_gsupp_bind hy.mem
  exact ⟨x, mem_gsupp_pure hx, ⟨hy1⟩⟩

private theorem mem_gsuppAP_letV_any {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : InGsuppAP (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k) ρ y) :
    ∃ x, InGsuppAP (k .zero) (.cons x ρ) y := by
  obtain ⟨x, _, hy1⟩ := mem_gsupp_bind hy.mem
  exact ⟨x, ⟨hy1⟩⟩

private theorem mem_gsuppAP_ret {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {e : Expr pqxdhOps Γ t} {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hy : InGsuppAP (.ret e) ρ y) :
    y = (mapExpr e).eval ρ :=
  mem_gsupp_pure hy.mem

private theorem mem_gsuppAP_ite {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {b : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps pqPrimIface Γ t}
    {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hy : InGsuppAP (.ite b c d) ρ y) :
    ((mapExpr b).eval ρ = true ∧ InGsuppAP c ρ y) ∨
      ((mapExpr b).eval ρ = false ∧ InGsuppAP d ρ y) := by
  have h := hy.mem
  dsimp only [evalAP, mapComp, wireEval] at h
  cases hb : (mapExpr b).eval ρ
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    exact Or.inr ⟨rfl, ⟨h⟩⟩
  · simp only [hb, ↓reduceIte] at h
    exact Or.inl ⟨rfl, ⟨h⟩⟩

private theorem mem_evalAP_bind {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP (.bind c k) ρ)) :
    ∃ x ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP c ρ),
      y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP k (.cons x ρ)) :=
  mem_gsupp_bind hy

private theorem mem_evalAP_ite {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {b : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps pqPrimIface Γ t}
    {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hy : y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP (.ite b c d) ρ)) :
    ((mapExpr b).eval ρ = true ∧ y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP c ρ)) ∨
      ((mapExpr b).eval ρ = false ∧ y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP d ρ)) := by
  dsimp only [evalAP, mapComp, wireEval] at hy
  cases hb : (mapExpr b).eval ρ
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
    exact Or.inr ⟨rfl, hy⟩
  · simp only [hb, ↓reduceIte] at hy
    exact Or.inl ⟨rfl, hy⟩

private theorem mem_evalAP_caseOpt {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps pqPrimIface Γ b}
    {s : Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP (.caseOpt e n s) ρ)) :
    ((mapExpr e).eval ρ = none ∧ y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP n ρ)) ∨
      ∃ v, (mapExpr e).eval ρ = some v ∧
        y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP s (.cons v ρ)) := by
  dsimp only [evalAP, mapComp, wireEval] at hy
  rcases he : (mapExpr e).eval ρ with _ | v <;> simp only [he] at hy
  · exact Or.inl ⟨rfl, hy⟩
  · exact Or.inr ⟨v, rfl, hy⟩

private theorem intSendPrepKC_none_concrete (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : (embedTy muStTy).denote) (fhst : authFixedAtomicTy.denote) (jt : ℕ)
    (sh : (embedTy idealShadowTy).denote) (xv : authSendQAtomicTy.denote)
    (s0 : (embedTy hmStTy).denote)
    (arg0 : (embedTy (.prod (.prod hmStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy) idealShadowTy)).denote)
    (hne : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {p? : (embedTy (.opt _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.intPrepTy)).denote}
    (hp : InGsuppAP (intSendPrepKC (Γ₁ := SendCtx5) (Γ₂ := SendCtx2) (Δ := SendPreCtx)
      S K_on K_ro opk .zero .zero)
      (.cons mst (.cons fhst (.cons jt (.cons sh (.cons xv (.cons s0 (.cons arg0 .nil))))))) p?) :
    p? = none := by
  obtain ⟨_, hp⟩ := mem_gsuppAP_letV_any hp
  obtain ⟨_, hp⟩ := mem_gsuppAP_letV_any hp
  obtain ⟨_, hp⟩ := mem_gsuppAP_letV_any hp
  obtain ⟨m0, hm0, hp⟩ := mem_gsuppAP_letV hp
  obtain ⟨m1, hm1, hp⟩ := mem_gsuppAP_letV hp
  obtain ⟨_, hp⟩ := mem_gsuppAP_letV_any hp
  rcases mem_gsuppAP_ite hp with ⟨_, ht⟩ | ⟨hf, hp'⟩
  · exact mem_gsuppAP_ret ht
  · clear hp'
    exfalso
    have hm0' : m0 = xv.2.2.2.1 := hm0
    have hm1' : m1 = xv.2.2.2.2 := hm1
    have hEq : (!(m0.length == m1.length)) = false := hf
    rw [hm0', hm1'] at hEq
    simp [hne] at hEq

/-! ### `KVal` `rfl` Abstract Checker for `kemDecaps` Length Rejection (`hmRecvPrepC`) -/

private inductive KVal where
  | any | badCt | optNone | pair (a b : KVal)

private def withKV {α : Type} : KVal → (KVal → α) → α
  | .any, k => k .any
  | .badCt, k => k .badCt
  | .optNone, k => k .optNone
  | .pair a b, k => k (.pair a b)

private theorem withKV_eq {α : Type} (x : KVal) (k : KVal → α) : withKV x k = k x := by
  cases x <;> rfl

private def mkKPair (a b : KVal) : KVal :=
  withKV a fun va => withKV b fun vb => .pair va vb

private def fstKV : KVal → KVal | .pair a _ => a | _ => .any
private def sndKV : KVal → KVal | .pair _ b => b | _ => .any

private def joinKV : KVal → KVal → KVal
  | .optNone, .optNone => .optNone
  | _, _ => .any

private def getKV : List KVal → Nat → KVal
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getKV xs n
  | [], _ => .any

private def evalKE : {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Expr pqxdhOps Γ t → List KVal → KVal
  | _, _, .var v, env => getKV env (varIdx v)
  | _, _, .pair a b, env => mkKPair (evalKE a env) (evalKE b env)
  | _, _, .fst a, env => fstKV (evalKE a env)
  | _, _, .snd a, env => sndKV (evalKE a env)
  | _, _, .none, _ => .optNone
  | _, _, .letE e b, env => withKV (evalKE e env) fun he => evalKE b (he :: env)
  | _, _, _, _ => .any

private def evalKC : {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    Comp pqxdhOps pqPrimIface Γ t → List KVal → KVal
  | _, _, .ret e, env => evalKE e env
  | _, _, .bind c k, env => withKV (evalKC c env) fun hc => evalKC k (hc :: env)
  | _, _, .ite _ c d, env => joinKV (evalKC c env) (evalKC d env)
  | _, _, .caseOpt e n s, env =>
      match evalKE e env with
      | .optNone => evalKC n env
      | _ => joinKV (evalKC n env) (evalKC s (.any :: env))
  | _, _, .caseSum _ l r, env => joinKV (evalKC l (.any :: env)) (evalKC r (.any :: env))
  | _, _, .query PTag.kemDecaps e, env =>
      match evalKE e env with
      | .pair _ .badCt => .optNone
      | _ => .any
  | _, _, _, _ => .any

private def SatKV : KVal → (t : Ty pqSig) → (embedTy t).denote → Prop
  | .any, _, _ => True
  | .badCt, .base (.bytes _), bs => bs.length ≠ kyberCtLen
  | .badCt, _, _ => False
  | .optNone, .opt _, o => o = none
  | .optNone, _, _ => False
  | .pair ka kb, .prod a b, p => SatKV ka a p.1 ∧ SatKV kb b p.2
  | .pair _ _, _, _ => False

private theorem satKV_any (t : Ty pqSig) (v : (embedTy t).denote) : SatKV .any t v := trivial

private def SatKEnv : {Γ : List (Ty pqSig)} → List KVal → Env (embedCtx Γ) → Prop
  | [], _, .nil => True
  | t :: _, env, .cons v ρ => SatKV (getKV env 0) t v ∧ SatKEnv (env.drop 1) ρ

private theorem satKEnv_cons {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {kv : KVal} {env : List KVal} {v : (embedTy t).denote} {ρ : Env (embedCtx Γ)}
    (hv : SatKV kv t v) (hρ : SatKEnv env ρ) :
    SatKEnv (Γ := t :: Γ) (kv :: env) (.cons v ρ) :=
  ⟨hv, hρ⟩

private theorem satKEnv_get :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} {env : List KVal} {ρ : Env (embedCtx Γ)} (v : Var Γ t),
      SatKEnv env ρ → SatKV (getKV env (varIdx v)) t (ρ.get (embedVar v))
  | _ :: _, _, [], .cons _ _, .zero, _ => trivial
  | _ :: _, _, _ :: _, .cons _ _, .zero, h => h.1
  | _ :: _, _, [], .cons _ _, .succ w, h => satKEnv_get (env := []) w h.2
  | _ :: _, _, _ :: xs, .cons _ _, .succ w, h => satKEnv_get (env := xs) w h.2

private theorem joinKV_left (t : Ty pqSig) (a b : KVal) {v : (embedTy t).denote}
    (ha : SatKV a t v) : SatKV (joinKV a b) t v := by
  cases a <;> cases b <;> first | exact satKV_any t v | exact ha

private theorem joinKV_right (t : Ty pqSig) (a b : KVal) {v : (embedTy t).denote}
    (hb : SatKV b t v) : SatKV (joinKV a b) t v := by
  cases a <;> cases b <;> first | exact satKV_any t v | exact hb

private theorem evalKE_sound :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t)
      (env : List KVal) (ρ : Env (embedCtx Γ)),
      SatKEnv env ρ → SatKV (evalKE e env) t ((mapExpr e).eval ρ)
  | _, _, .var v, _, _, hρ => satKEnv_get v hρ
  | _, _, .pair a b, env, ρ, hρ => by
      dsimp only [evalKE, mkKPair, mapExpr, Expr.eval]; rw [withKV_eq, withKV_eq]
      exact ⟨evalKE_sound a env ρ hρ, evalKE_sound b env ρ hρ⟩
  | _, _, .fst a, env, ρ, hρ => by
      have ha := evalKE_sound a env ρ hρ; dsimp only [evalKE, mapExpr, Expr.eval]
      cases h : evalKE a env <;> rw [h] at ha <;> first | exact satKV_any _ _ | exact ha.1
  | _, _, .snd a, env, ρ, hρ => by
      have ha := evalKE_sound a env ρ hρ; dsimp only [evalKE, mapExpr, Expr.eval]
      cases h : evalKE a env <;> rw [h] at ha <;> first | exact satKV_any _ _ | exact ha.2
  | _, _, .none, _, _, _ => rfl
  | _, _, .letE e b, env, ρ, hρ => by
      dsimp only [evalKE, mapExpr, Expr.eval]; rw [withKV_eq]
      exact evalKE_sound b _ (.cons _ ρ) (satKEnv_cons (evalKE_sound e env ρ hρ) hρ)
  | _, _, .unit, _, _, _ | _, _, .bool _, _, _, _ | _, _, .nat _, _, _, _
  | _, _, .add _ _, _, _, _ | _, _, .sub _ _, _, _, _ | _, _, .mulK _ _, _, _, _
  | _, _, .divK _ _, _, _, _ | _, _, .modK _ _, _, _, _ | _, _, .lt _ _, _, _, _
  | _, _, .eqN _ _, _, _, _ | _, _, .not _, _, _, _ | _, _, .and _ _, _, _, _
  | _, _, .ite _ _ _, _, _, _ | _, _, .inl _, _, _, _ | _, _, .inr _, _, _, _
  | _, _, .some _, _, _, _ | _, _, .caseOpt _ _ _, _, _, _ | _, _, .caseSum _ _ _, _, _, _
  | _, _, .op _ _, _, _, _ | _, _, .nil, _, _, _ | _, _, .cons _ _, _, _, _
  | _, _, .len _, _, _, _ | _, _, .take _ _, _, _, _ | _, _, .appendL _ _ _, _, _, _
  | _, _, .findB _ _ _, _, _, _ | _, _, .anyB _ _ _, _, _, _ | _, _, .mapB _ _ _, _, _, _
  | _, _, .foldrB _ _ _ _, _, _, _ | _, _, .tconst _, _, _, _ | _, _, .tget _ _, _, _, _
  | _, _, .tset _ _ _, _, _, _ => satKV_any _ _

private theorem evalKC_sound :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t)
      (env : List KVal) (ρ : Env (embedCtx Γ)),
      SatKEnv env ρ → ∀ y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP c ρ), SatKV (evalKC c env) t y
  | _, _, .ret e, env, ρ, hρ, _, hy => (mem_evalAP_ret hy) ▸ evalKE_sound e env ρ hρ
  | _, _, .bind c k, env, ρ, hρ, y, hy => by
      obtain ⟨x, hx, hy'⟩ := mem_evalAP_bind hy; dsimp only [evalKC]; rw [withKV_eq]
      exact evalKC_sound k _ (.cons x ρ) (satKEnv_cons (evalKC_sound c env ρ hρ x hx) hρ) y hy'
  | _, t, .ite _ c d, env, ρ, hρ, y, hy => by
      rcases mem_evalAP_ite hy with ⟨_, hc⟩ | ⟨_, hd⟩
      · exact joinKV_left t _ _ (evalKC_sound c env ρ hρ y hc)
      · exact joinKV_right t _ _ (evalKC_sound d env ρ hρ y hd)
  | _, t, .caseOpt e n s, env, ρ, hρ, y, hy => by
      have he := evalKE_sound e env ρ hρ; dsimp only [evalKC]
      rcases mem_evalAP_caseOpt hy with ⟨_, hn⟩ | ⟨v, hsome, hs⟩
      · cases evalKE e env <;> first | exact evalKC_sound n env ρ hρ y hn | exact joinKV_left t _ _ (evalKC_sound n env ρ hρ y hn)
      · cases hke : evalKE e env <;> rw [hke] at he
        · exact joinKV_right t _ _ (evalKC_sound s _ (.cons v ρ) (satKEnv_cons (satKV_any _ _) hρ) y hs)
        · exact False.elim he
        · cases he.symm.trans hsome
        · exact False.elim he
  | _, t, .caseSum e l r, env, ρ, hρ, y, hy => by
      dsimp only [evalAP, mapComp, wireEval, evalKC] at hy ⊢
      rcases hv : (mapExpr e).eval ρ with x | x <;> simp only [hv] at hy
      · exact joinKV_left t _ _ (evalKC_sound l _ (.cons x ρ) (satKEnv_cons (satKV_any _ _) hρ) y hy)
      · exact joinKV_right t _ _ (evalKC_sound r _ (.cons x ρ) (satKEnv_cons (satKV_any _ _) hρ) y hy)
  | _, _, .query g e, env, ρ, hρ, y, hy => by
      cases g with
      | kemDecaps =>
          have he := evalKE_sound e env ρ hρ; dsimp only [evalKC]
          cases hke : evalKE e env with
          | pair ka kb =>
              cases kb with
              | badCt =>
                  rw [hke] at he
                  obtain ⟨a, ⟨P, hP, _, hmem⟩, rfl⟩ :=
                    (mem_gsupp_comp_query_iff (I := aiAuthPrim.toIface) hmPrimHonAns (.inl .kemDecaps) (mapExpr e) ρ y).1 hy
                  simp only [AuthPTag.enc, _root_.ReductionDsl.PTag.enc, primImpl, support_pure] at hmem
                  subst hmem; exact hP.kemDecaps_len_reject ((mapExpr e).eval ρ).1 ((mapExpr e).eval ρ).2 he.2
              | _ => exact satKV_any _ _
          | _ => exact satKV_any _ _
      | _ => exact satKV_any _ _
  | _, _, .sample _ _, _, _, _, _, _ | _, _, .iter _ _ _, _, _, _, _, _
  | _, _, .findM _ _ _, _, _, _, _, _ | _, _, .anyM _ _ _, _, _, _, _, _
  | _, _, .mapM _ _ _, _, _, _, _, _ | _, _, .consumeFirstM _ _ _ _, _, _, _, _, _
  | _, _, .foldM _ _ _ _, _, _, _, _, _ => satKV_any _ _

private def kvBadHdr : KVal :=
  mkKPair .any (mkKPair .any (mkKPair .any (mkKPair .any (mkKPair .any .badCt))))
private def kvBadRecvQ : KVal :=
  mkKPair .any (mkKPair .any (mkKPair .any (mkKPair kvBadHdr .any)))

private theorem kv_recvPrep_true (S : Setup) (K_on : ℕ) :
    evalKC (hmRecvPrepC (Γ₁ := RecvCtx5) (Γ₂ := RecvCtx2) (Δ := RecvPreCtx) S K_on true
      .zero .zero)
      [.any, .any, .any, .any, kvBadRecvQ, .any, .any] = .optNone := rfl

private theorem kv_recvPrep_false (S : Setup) (K_on : ℕ) :
    evalKC (hmRecvPrepC (Γ₁ := RecvCtx5) (Γ₂ := RecvCtx2) (Δ := RecvPreCtx) S K_on false
      .zero .zero)
      [.any, .any, .any, .any, kvBadRecvQ, .any, .any] = .optNone := rfl

private theorem evalKC_soundW {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (env : List KVal) (ρ : Env (embedCtx Γ))
    (hρ : SatKEnv env ρ) (y : (embedTy t).denote) (hy : InGsuppAP c ρ y) :
    SatKV (evalKC c env) t y := by
  cases hy with
  | mk hy0 => exact evalKC_sound c env ρ hρ y hy0

private theorem hmRecvPrepC_none_concrete (S : Setup) (K_on : ℕ) (opk : Bool)
    (mst : (embedTy muStTy).denote) (fhst : authFixedAtomicTy.denote) (jt : ℕ)
    (sh : (embedTy idealShadowTy).denote) (xv : authRecvQAtomicTy.denote)
    (s0 : (embedTy hmStTy).denote)
    (arg0 : (embedTy (.prod (.prod hmStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy) idealShadowTy)).denote)
    (hne : xv.2.2.2.1.2.2.2.2.2.length ≠ kyberCtLen)
    {d? : (embedTy (.opt _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmRecvDataTy)).denote}
    (hd0 : InGsuppAP (hmRecvPrepC (Γ₁ := RecvCtx5) (Γ₂ := RecvCtx2) (Δ := RecvPreCtx) S K_on opk
      .zero .zero)
      (.cons mst (.cons fhst (.cons jt (.cons sh (.cons xv (.cons s0 (.cons arg0 .nil))))))) d?) :
    d? = none := by
  have hxKV : SatKV kvBadRecvQ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy xv :=
    ⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial, trivial, hne⟩, trivial⟩
  have hEnv : SatKEnv (Γ := RecvPreCtx) [.any, .any, .any, .any, kvBadRecvQ, .any, .any]
      (.cons mst (.cons fhst (.cons jt (.cons sh (.cons xv (.cons s0 (.cons arg0 .nil))))))) :=
    ⟨trivial, trivial, trivial, trivial, hxKV, trivial, trivial, trivial⟩
  have hSat := evalKC_soundW _ _ _ hEnv d? hd0
  cases opk
  · rw [kv_recvPrep_false] at hSat; exact hSat
  · rw [kv_recvPrep_true] at hSat; exact hSat

/-! ### Arm-Level Honest Preservation Helpers -/

private def HmHonestSt (n : ℕ) (s : HmFullStTy.denote) : Prop :=
  SatHV (n / 18) ((n - 14000) / 9) HmFullStTy hbHmSt s ∧ RoBothExInv s.1.2

private theorem gsupp_authPrim_ai {α : Type}
    (m : OracleComp (unifSpec + wireSpec aiAuthPrim.toIface) α) :
    gsupp pqAuthPrimIface (fun g x y => hmHonAns (.inl g) x y) m =
      gsupp aiAuthPrim.toIface hmPrimHonAns m := rfl

private theorem gsupp_prfHmac_ai {α : Type}
    (m : OracleComp (unifSpec + wireSpec aiPrfHmac.toIface) α) :
    gsupp pqPrfHmacIface hmHonAns m = gsupp aiPrfHmac.toIface hmHonAnsAi m := rfl

private theorem gsupp_tlPrfHmac_liftPrimComp_ai {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) :
    gsupp aiPrfHmac.toIface hmHonAnsAi
        (wireEval (mapComp tlPrfHmac
          (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c)) ρ) =
      gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP c ρ) :=
  (gsupp_prfHmac_ai _).symm.trans
    ((gsupp_mapComp_tlPrfHmac_liftPrimComp hmHonAns c ρ).trans (gsupp_authPrim_ai _))

private theorem dropShadow0_get_loc {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (xv : a.denote) (ρ : Env Γ) :
    ∀ {t} (v : Var [a] t), (Env.cons xv ρ).get (dropShadow0 v) = (Env.cons xv .nil).get v
  | _, .zero => rfl

private theorem gsuppW_shadowArmC {S : Setup} {q : Ty pqAtomicSig}
    (P : (authCodec S).R.denote → (Ty.prod (embedTy hmStTy) roBothAvlTy).denote → shA.denote → Prop)
    (c : Comp pqAtomicOps pqPrfHmacIface
      [q, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)))
    (xv : q.denote) (s : HmFullStTy.denote) (qt : (authCodec S).Q.denote)
    (hc : ∀ out, InGsuppW hmHonAns c (.cons xv (.cons s.1 (.cons qt .nil))) out → P out.1 out.2 s.2)
    (v : (Ty.prod (authCodec S).R HmFullStTy).denote)
    (hv : InGsuppW hmHonAns (shadowArmC c) (.cons xv (.cons s (.cons qt .nil))) v) :
    P v.1 v.2.1 v.2.2 :=
  gsupp_shadowArmC (P := P) hmHonAns (fun out hout => hc out ⟨hout⟩) v hv.mem

private theorem gsuppW_shadowBindC {S : Setup} {q t : Ty pqAtomicSig}
    (P : (authCodec S).R.denote → (Ty.prod (embedTy hmStTy) roBothAvlTy).denote → shA.denote → Prop)
    (c : Comp pqAtomicOps pqPrfHmacIface
      [q, .prod (embedTy hmStTy) roBothAvlTy, shA, (authCodec S).Q] (.prod t shA))
    (k : Comp pqAtomicOps pqPrfHmacIface
      [t, q, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)))
    (xv : q.denote) (s : HmFullStTy.denote) (qt : (authCodec S).Q.denote)
    (hk : ∀ out, InGsuppW hmHonAns c (.cons xv (.cons s.1 (.cons s.2 (.cons qt .nil)))) out →
      ∀ res, InGsuppW hmHonAns k (.cons out.1 (.cons xv (.cons s.1 (.cons qt .nil)))) res →
        P res.1 res.2 out.2)
    (v : (Ty.prod (authCodec S).R HmFullStTy).denote)
    (hv : InGsuppW hmHonAns (shadowBindC (t := t) c k) (.cons xv (.cons s (.cons qt .nil))) v) :
    P v.1 v.2.1 v.2.2 :=
  gsupp_shadowBindC (P := P) hmHonAns (fun out hout res hres => hk out ⟨hout⟩ res ⟨hres⟩) v hv.mem

private theorem mem_gsuppW_bind {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrfHmacIface Γ a} {k : Comp pqAtomicOps pqPrfHmacIface (a :: Γ) b}
    {ρ : Env Γ} {y : b.denote}
    (hy : InGsuppW hmHonAns (.bind c k) ρ y) :
    ∃ x, InGsuppW hmHonAns c ρ x ∧ InGsuppW hmHonAns k (.cons x ρ) y := by
  obtain ⟨x, hx, hy1⟩ := mem_gsupp_bind hy.mem
  exact ⟨x, ⟨hx⟩, ⟨hy1⟩⟩

private theorem mem_gsuppW_ret {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (hy : InGsuppW hmHonAns (.ret e) ρ y) :
    y = e.eval ρ :=
  mem_gsupp_pure hy.mem

private theorem mem_gsuppW_liftPrfHmac1_eq {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {v : (embedTy a).denote} (hev : e.eval ρ = v)
    {y : (embedTy r).denote}
    (hy : InGsuppW hmHonAns (liftPrfHmac1 c e) ρ y) :
    InGsuppW hmHonAnsAi (mapComp tlPrfHmac c) (.cons v .nil) y := by
  cases hev
  obtain ⟨arg0, harg0, hy1⟩ := mem_gsupp_bind hy.mem
  cases mem_gsupp_pure harg0
  have heq := wireEval_rename (mapComp tlPrfHmac c) dropShadow0 (.cons (e.eval ρ) .nil)
    (.cons (e.eval ρ) ρ) (dropShadow0_get_loc (e.eval ρ) ρ)
  refine ⟨?_⟩
  rw [← gsupp_prfHmac_ai]
  exact heq ▸ hy1

private theorem mem_gsuppW_letV_prfHmac_eq {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {v : (embedTy a).denote}
    (hev : (mapExpr e).eval ρ = v) {y : (embedTy b).denote}
    (hy : InGsuppW hmHonAnsAi
      (mapComp tlPrfHmac (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k)) ρ y) :
    InGsuppW hmHonAnsAi (mapComp tlPrfHmac (k .zero)) (.cons v ρ) y := by
  obtain ⟨x, hx, hy1⟩ := mem_gsupp_bind hy.mem
  cases (mem_gsupp_pure hx).trans hev
  exact ⟨hy1⟩

private theorem mem_gsuppW_bindV_liftPrimComp_prfHmac {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : InGsuppW hmHonAnsAi
      (mapComp tlPrfHmac
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
          (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c) k)) ρ y) :
    ∃ x, InGsuppAP c ρ x ∧ InGsuppW hmHonAnsAi (mapComp tlPrfHmac (k .zero)) (.cons x ρ) y := by
  obtain ⟨x, hx, hy1⟩ := mem_gsupp_bind hy.mem
  exact ⟨x, ⟨(gsupp_tlPrfHmac_liftPrimComp_ai c ρ) ▸ hx⟩, ⟨hy1⟩⟩

private def mkOnlinePreEnv {arg : Ty pqSig}
    (xv : (embedTy arg).denote) (s1 : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote)
    (s2 : shA.denote) : Env (embedCtx (OnlinePreCtx arg)) :=
  .cons s1.1.2.2 (.cons s1.1.2.1 (.cons s1.1.1
    (.cons s2 (.cons xv (.cons s1.1 (.cons ((s1.1, xv), s2) .nil))))))

private theorem hmPostRunC_inl_onlineW (K_on : ℕ) {arg : Ty pqSig}
    {pre : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy).denote}
    {r0 : (embedTy (.prod (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
      authHybridStateFixedTy) muStTy) idealShadowTy)).denote}
    (hpre : pre = .inl r0)
    (xv : (embedTy arg).denote) (s1 : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote)
    (s2 : shA.denote)
    {out : (embedTy (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
      hmStTy) idealShadowTy)).denote}
    (hout : InGsuppW hmHonAnsAi
      (mapComp tlPrfHmac
        (hmPostRunC
          (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy :: OnlinePreCtx arg)
          K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero))))))
      (.cons pre (mkOnlinePreEnv xv s1 s2)) out) :
    out = ((r0.1.1.1, (s1.1.1, (r0.1.1.2, r0.1.2))), r0.2) := by
  cases hpre
  have h := hout.mem
  dsimp only [mkOnlinePreEnv, hmPostRunC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    mapComp, wireEval] at h
  exact mem_gsupp_pure h

private theorem legLeOk_sound {m_pt m_ct : ℕ} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (env : List HVal) (b : HVal)
    (hok : LegLeOk c env b) (ρ : Env (embedCtx Γ))
    (hρ : SatHEnv m_pt m_ct env ρ) (y : (embedTy t).denote)
    (hy : y ∈ gsupp aiAuthPrim.toIface hmPrimHonAns (evalAP c ρ)) :
    SatHV m_pt m_ct (embedTy t) b y := by
  cases hok with
  | mk h => exact leHV_sound (embedTy t) h (evalLegC_sound c env ρ hρ y hy)

private theorem legLeOk_soundW {m_pt m_ct : ℕ} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (env : List HVal) (b : HVal)
    (hok : LegLeOk c env b) (ρ : Env (embedCtx Γ))
    (hρ : SatHEnv m_pt m_ct env ρ) (y : (embedTy t).denote) (hy : InGsuppAP c ρ y) :
    SatHV m_pt m_ct (embedTy t) b y := by
  cases hy with
  | mk hy0 => exact legLeOk_sound c env b hok ρ hρ y hy0

private theorem honAiLeOk_soundW {m_pt m_ct : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps aiPrfHmac.toIface Γ t) (env : List HVal) (b : HVal)
    (hok : HonAiLeOk c env b) (ρ : Env Γ)
    (hρ : SatHEnv m_pt m_ct env ρ) (y : t.denote) (hy : InGsuppW hmHonAnsAi c ρ y) :
    SatHV m_pt m_ct t b y := by
  cases hok with
  | mk h =>
    cases hy with
    | mk hy0 => exact leHV_sound t h (evalHonCAi_sound c env ρ hρ y hy0)

private theorem mem_gsuppAP_bindV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : InGsuppAP (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV c k) ρ y) :
    ∃ x, InGsuppAP c ρ x ∧ InGsuppAP (k .zero) (.cons x ρ) y := by
  obtain ⟨x, hx, hy1⟩ := mem_gsupp_bind hy.mem
  exact ⟨x, ⟨hx⟩, ⟨hy1⟩⟩

private theorem mem_gsuppAP_caseOptV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps pqPrimIface Γ b}
    {s : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : InGsuppAP (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV e n s) ρ y) :
    ((mapExpr e).eval ρ = none ∧ InGsuppAP n ρ y) ∨
      ∃ v, (mapExpr e).eval ρ = some v ∧ InGsuppAP (s .zero) (.cons v ρ) y := by
  have h := hy.mem
  dsimp only [evalAP, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    mapComp, wireEval] at h
  rcases he : (mapExpr e).eval ρ with _ | v <;> simp only [he] at h
  · exact Or.inl ⟨rfl, ⟨h⟩⟩
  · exact Or.inr ⟨v, rfl, ⟨h⟩⟩

private theorem hmBaseArm_honest (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (hok : LegLeOk (legBaseWrap step) [mkPair hbFixedSt .top]
      (mkPair hbRespTarget hbFixedSt))
    {n : ℕ} (xv : (embedTy arg).denote) (s : HmFullStTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : HmHonestSt n s)
    {v : (Ty.prod (authCodec S).R HmFullStTy).denote}
    (hv : InGsuppW hmHonAns (shadowArmC (hmBaseArmC S step)) (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ HmHonestSt n v.2 := by
  refine gsuppW_shadowArmC
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      HmHonestSt n (st, sh))
    (hmBaseArmC S step) xv s qt (fun out hout => ?_) v hv
  obtain ⟨rsf, hrsfW, hret⟩ := mem_gsuppW_bind hout
  have hout_eq : out = (rsf.1, ((s.1.1.1, (rsf.2, s.1.1.2.2)), s.1.2)) := by
    have h := mem_gsuppW_ret hret
    dsimp only [hmRebuildE, Expr.eval, Expr.v0, Expr.v2] at h
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at h
    exact h
  have hrsf := hrsfW.mem
  rw [gsupp_liftPrfHmac1_liftPrimComp hmHonAns, gsupp_liftAuthPrim1_eq, gsupp_authPrim_ai] at hrsf
  have hPair : (Expr.pair (.fst (.snd (.fst .v1))) .v0 :
      Expr pqAtomicOps [embedTy arg, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        (embedTy (.prod authHybridStateFixedTy arg))).eval
      (.cons xv (.cons s.1 (.cons qt .nil))) = (s.1.1.2.1, xv) := rfl
  rw [hPair] at hrsf
  have hEnv : SatHEnv (n / 18) ((n - 14000) / 9) [mkPair hbFixedSt .top]
      (.cons (s.1.1.2.1, xv) .nil : Env [embedTy (.prod authHybridStateFixedTy arg)]) := by
    rw [mkPair_eq]
    exact satHEnv_cons (t := embedTy (.prod authHybridStateFixedTy arg))
      ⟨hHon.1.1.1.2.1, satHV_top _ _ (embedTy arg) xv⟩ satHEnv_nil
  have hSat := legLeOk_sound (legBaseWrap step) [mkPair hbFixedSt .top] _ hok _ hEnv rsf hrsf
  rw [mkPair_eq] at hSat
  rw [hout_eq]
  exact ⟨hSat.1, ⟨⟨⟨trivial, hSat.2, trivial⟩, trivial⟩, hHon.1.2⟩, hHon.2⟩

private def hmOnlineArm (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ],
      Var Γ₁ .nat → Var Γ₂ authHybridStateFixedTy →
      Var Γ₃ muStTy → Var Γ₄ arg → Var Γ₅ idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy) :
    Comp pqAtomicOps pqPrfHmacIface
      [embedTy arg, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy) :=
  shadowBindC (t := embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy hmStTy))
    (liftPrfHmac1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)) fun jt =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun mst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV (liftPrimComp (preStep jt fhst mst x sh)) fun _pre =>
       hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero)))))
      (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.fst (.snd (.snd .v0))))
        (fixedRootRoCacheE (.fst (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

private theorem hmOnlineArm_unwrap_inner {S : Setup} {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ],
      Var Γ₁ .nat → Var Γ₂ authHybridStateFixedTy →
      Var Γ₃ muStTy → Var Γ₄ arg → Var Γ₅ idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy)
    (postC : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy :: OnlinePreCtx arg)
      (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy hmStTy) idealShadowTy))
    (xv : (embedTy arg).denote) (s1 : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote)
    (s2 : shA.denote) (qt : (authCodec S).Q.denote)
    {out : (embedTy (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
      hmStTy) idealShadowTy)).denote}
    (hout : InGsuppW hmHonAns
      (liftPrfHmac1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)) fun jt =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun fhst =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun mst =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV (liftPrimComp (preStep jt fhst mst x sh)) fun _pre =>
         postC)
        (.pair (.pair (.fst .v1) .v0) .v2))
      (.cons xv (.cons s1 (.cons s2 (.cons qt .nil)))) out) :
    ∃ pre, InGsuppAP (preStep (Γ₁ := OnlineCtx4 arg) (Γ₂ := OnlineCtx5 arg) (Γ₃ := OnlinePreCtx arg)
        (Γ₄ := OnlineCtx2 arg) (Γ₅ := OnlineCtx3 arg) (Δ := OnlinePreCtx arg)
        .zero .zero .zero .zero .zero)
        (mkOnlinePreEnv xv s1 s2) pre ∧
      InGsuppW hmHonAnsAi (mapComp tlPrfHmac postC)
        (.cons pre (mkOnlinePreEnv xv s1 s2)) out := by
  have h0 := mem_gsuppW_liftPrfHmac1_eq _ _ _ (v := ((s1.1, xv), s2)) rfl hout
  have h1 := mem_gsuppW_letV_prfHmac_eq (v := s1.1) rfl h0
  have h2 := mem_gsuppW_letV_prfHmac_eq (v := xv) rfl h1
  have h3 := mem_gsuppW_letV_prfHmac_eq (v := s2) rfl h2
  have h4 := mem_gsuppW_letV_prfHmac_eq (v := s1.1.1) rfl h3
  have h5 := mem_gsuppW_letV_prfHmac_eq (v := s1.1.2.1) rfl h4
  have h6 := mem_gsuppW_letV_prfHmac_eq (v := s1.1.2.2) rfl h5
  exact mem_gsuppW_bindV_liftPrimComp_prfHmac h6

private theorem hmOnlineArm_sync_tail {S : Setup} {q : Ty pqAtomicSig} {m_pt m_ct : ℕ} (cap : ℕ)
    (out1 : (embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy hmStTy)).denote)
    (xv : q.denote) (s1 : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) (qt : (authCodec S).Q.denote)
    (hAvl0 : RoBothExInv s1.2)
    (hFixed : SatHV m_pt m_ct authFixedAtomicTy hbFixedSt out1.2.2.1)
    {res : (Ty.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)).denote}
    (hres : InGsuppW hmHonAns
      (.bind (syncRoBothC cap
          (fixedRoCacheE (.fst (.snd (.snd .v0))))
          (fixedRootRoCacheE (.fst (.snd (.snd .v0))))
          (.snd .v2))
        (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))
      (.cons out1 (.cons xv (.cons s1 (.cons qt .nil)))) res) :
    ∃ roB', RoBothExInv roB' ∧ res = (out1.1, (out1.2, roB')) := by
  obtain ⟨roB', hroB', hret⟩ := mem_gsuppW_bind hres
  have hres_eq : res = (out1.1, (out1.2, roB')) := by
    have h := mem_gsuppW_ret hret
    dsimp only [Expr.eval, Expr.v0, Expr.v1] at h
    rw [env_get_zero_loc, env_get_succ_loc, env_get_zero_loc] at h
    exact h
  have hAvl' : RoBothExInv roB' := by
    refine syncRoBothC_exInv (I := pqPrfHmacIface) hmHonAns cap
      (fixedRoCacheE (.fst (.snd (.snd .v0))))
      (fixedRootRoCacheE (.fst (.snd (.snd .v0))))
      (.snd .v2)
      (.cons out1 (.cons xv (.cons s1 (.cons qt .nil))))
      (by
        dsimp only [Expr.eval, Expr.v2, Expr.v1, Expr.v0]
        rw [env_get_succ_loc, env_get_succ_loc, env_get_zero_loc]
        exact hAvl0)
      (fun kv hkv => ?_) (fun kv hkv => ?_) hroB'
    · rw [fixedRoCacheE_eval_loc] at hkv
      dsimp only [Expr.eval, Expr.v0] at hkv
      rw [env_get_zero_loc] at hkv
      exact ro_32_of_hbFixedSt hFixed kv hkv
    · rw [fixedRootRoCacheE_eval_loc] at hkv
      dsimp only [Expr.eval, Expr.v0] at hkv
      rw [env_get_zero_loc] at hkv
      exact root_32_of_hbFixedSt hFixed kv hkv
  exact ⟨roB', hAvl', hres_eq⟩

private theorem hmSendKC_eq_inl_of_prep_none (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xv : authSendQAtomicTy.denote) (s : HmFullStTy.denote)
    (hPrepNone : ∀ {p?}, InGsuppAP
      (intSendPrepKC (Γ₁ := SendCtx5) (Γ₂ := SendCtx2) (Δ := SendPreCtx)
        S F.K_on F.K_ro opk .zero .zero)
      (mkOnlinePreEnv (arg := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy) xv s.1 s.2) p? →
      p? = none)
    {pre : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy).denote}
    (hpre : InGsuppAP
      (hmSendKC (Γ₁ := SendCtx4) (Γ₂ := SendCtx5) (Γ₃ := SendPreCtx)
        (Γ₄ := SendCtx2) (Γ₅ := SendCtx3) (Δ := SendPreCtx)
        S F.K_on F.K_ro opk .zero .zero .zero .zero .zero)
      (mkOnlinePreEnv (arg := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy) xv s.1 s.2) pre) :
    pre = .inl (((respNoneVal, s.1.1.2.1), s.1.1.2.2), s.2) := by
  rcases mem_gsuppAP_ite hpre with ⟨_, ht⟩ | ⟨_, hf⟩
  · exact mem_gsuppAP_ret ht
  · obtain ⟨p?, hp, hk⟩ := mem_gsuppAP_bindV hf
    have hpNone := hPrepNone hp
    rcases mem_gsuppAP_caseOptV hk with ⟨_, ht⟩ | ⟨_, hv', _⟩
    · exact mem_gsuppAP_ret ht
    · cases hpNone.symm.trans hv'

private theorem hmRecvKC_eq_inl_of_prep_none (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xv : authRecvQAtomicTy.denote) (s : HmFullStTy.denote)
    (hPrepNone : ∀ {d?}, InGsuppAP
      (hmRecvPrepC (Γ₁ := RecvCtx5) (Γ₂ := RecvCtx2) (Δ := RecvPreCtx)
        S F.K_on opk .zero .zero)
      (mkOnlinePreEnv (arg := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy) xv s.1 s.2) d? →
      d? = none)
    {pre : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy).denote}
    (hpre : InGsuppAP
      (hmRecvKC (Γ₁ := RecvCtx4) (Γ₂ := RecvCtx5) (Γ₃ := RecvPreCtx)
        (Γ₄ := RecvCtx2) (Γ₅ := RecvCtx3) (Δ := RecvPreCtx)
        S F.K_on F.K_ro opk .zero .zero .zero .zero .zero)
      (mkOnlinePreEnv (arg := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy) xv s.1 s.2) pre) :
    ∃ fhst', fhst'.1.1 = s.1.1.2.1.1.1 ∧
      pre = .inl (((respNoneVal, fhst'), s.1.1.2.2), s.2) := by
  obtain ⟨d?, hd, hk⟩ := mem_gsuppAP_bindV hpre
  have hdNone := hPrepNone hd
  rcases mem_gsuppAP_caseOptV hk with ⟨_, ht⟩ | ⟨_, hv', _⟩
  · have hret := mem_gsuppAP_ret ht
    exact ⟨(s.1.1.2.1.1, (s.1.1.2.1.2.1 + 1, s.1.1.2.1.2.2)), rfl, hret⟩
  · cases hdNone.symm.trans hv'

private theorem hmOnlineArm_honest (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (hbArg : HVal)
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ],
      Var Γ₁ .nat → Var Γ₂ authHybridStateFixedTy →
      Var Γ₃ muStTy → Var Γ₄ arg → Var Γ₅ idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy)
    (hPreOk : LegLeOk
      (preStep (Γ₁ := OnlineCtx4 arg) (Γ₂ := OnlineCtx5 arg) (Γ₃ := OnlinePreCtx arg)
        (Γ₄ := OnlineCtx2 arg) (Γ₅ := OnlineCtx3 arg) (Δ := OnlinePreCtx arg)
        .zero .zero .zero .zero .zero)
      [.top, hbFixedSt, .top, hbShadow, hbArg, hbHmCore, .top] hbHmPre)
    (hPostOk : HonAiLeOk (mapComp tlPrfHmac
        (hmPostRunC
          (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy :: OnlinePreCtx arg)
          F.K_on (.succ (.succ (.succ .zero))) .zero
          (.succ (.succ (.succ (.succ .zero))))))
      [hbHmPre, .top, hbFixedSt, .top, hbShadow, .top, .top, .top]
      (mkPair (mkPair hbRespTarget hbHmCore) hbShadow))
    {n : ℕ} (xv : (embedTy arg).denote) (s : HmFullStTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : HmHonestSt n s)
    (hArg : SatHV (n / 18) ((n - 14000) / 9) (embedTy arg) hbArg xv)
    {v : (Ty.prod (authCodec S).R HmFullStTy).denote}
    (hvW : InGsuppW hmHonAns (hmOnlineArm S F preStep) (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ HmHonestSt n v.2 := by
  refine gsuppW_shadowBindC
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      HmHonestSt n (st, sh))
    _ _ xv s qt (fun out hout res hres => ?_) v hvW
  obtain ⟨pre, hpre, hout2⟩ := hmOnlineArm_unwrap_inner preStep
    (hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero)))))
    xv s.1 s.2 qt hout
  have hPreEnv : SatHEnv (n / 18) ((n - 14000) / 9)
      [.top, hbFixedSt, .top, hbShadow, hbArg, hbHmCore, .top]
      (mkOnlinePreEnv xv s.1 s.2) :=
    satHEnv_cons (satHV_top _ _ _ _)
      (satHEnv_cons hHon.1.1.1.2.1
        (satHEnv_cons trivial
          (satHEnv_cons hHon.1.2
            (satHEnv_cons hArg
              (satHEnv_cons hHon.1.1.1
                (satHEnv_cons (t := embedTy (.prod (.prod hmStTy arg) idealShadowTy))
                  (satHV_top _ _ _ _) satHEnv_nil))))))
  have hPreSat := legLeOk_soundW _ [.top, hbFixedSt, .top, hbShadow, hbArg, hbHmCore, .top] hbHmPre
    hPreOk (mkOnlinePreEnv xv s.1 s.2) hPreEnv pre hpre
  have hPostEnv : SatHEnv (n / 18) ((n - 14000) / 9)
      [hbHmPre, .top, hbFixedSt, .top, hbShadow, .top, .top, .top]
      (.cons pre (mkOnlinePreEnv xv s.1 s.2)) :=
    satHEnv_cons hPreSat
      (satHEnv_cons (satHV_top _ _ _ _)
        (satHEnv_cons hHon.1.1.1.2.1
          (satHEnv_cons trivial
            (satHEnv_cons hHon.1.2
              (satHEnv_cons (satHV_top _ _ _ _)
                (satHEnv_cons (satHV_top _ _ _ _)
                  (satHEnv_cons (t := embedTy (.prod (.prod hmStTy arg) idealShadowTy))
                    (satHV_top _ _ _ _) satHEnv_nil)))))))
  have hOutSat := honAiLeOk_soundW _
    [hbHmPre, .top, hbFixedSt, .top, hbShadow, .top, .top, .top] _
    hPostOk (.cons pre (mkOnlinePreEnv xv s.1 s.2)) hPostEnv out hout2
  rw [mkPair_eq, mkPair_eq] at hOutSat
  obtain ⟨roB', hAvl', hres_eq⟩ :=
    hmOnlineArm_sync_tail F.K_cap out.1 xv s.1 qt hHon.2 hOutSat.1.2.2.1 hres
  rw [hres_eq]
  exact ⟨hOutSat.1.1, ⟨⟨hOutSat.1.2, trivial⟩, hOutSat.2⟩, hAvl'⟩

private theorem sendArm_gsupp_of_len_ne (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {n : ℕ} (xv : authSendQAtomicTy.denote) (s : HmFullStTy.denote)
    (qt : (authCodec S).Q.denote)
    (hHon : HmHonestSt n s)
    (hne : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {v : (Ty.prod (authCodec S).R HmFullStTy).denote}
    (hvW : InGsuppW hmHonAns
      (hmOnlineArm S F (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro opk jt fhst mst x sh))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ HmHonestSt n v.2 := by
  refine gsuppW_shadowBindC
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      HmHonestSt n (st, sh))
    _ _ xv s qt (fun out hout res hres => ?_) v hvW
  obtain ⟨pre, hpre, hout2⟩ := hmOnlineArm_unwrap_inner
    (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro opk jt fhst mst x sh)
    (hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero)))))
    xv s.1 s.2 qt hout
  have hpre_eq := hmSendKC_eq_inl_of_prep_none S F opk xv s
    (fun hp => intSendPrepKC_none_concrete S F.K_on F.K_ro opk
      s.1.1.2.2 s.1.1.2.1 s.1.1.1 s.2 xv s.1.1 ((s.1.1, xv), s.2) hne hp)
    hpre
  have hout_eq : out = ((respNoneVal, s.1.1), s.2) :=
    hmPostRunC_inl_onlineW F.K_on hpre_eq xv s.1 s.2 hout2
  have hFixed : SatHV (n / 18) ((n - 14000) / 9) authFixedAtomicTy hbFixedSt out.1.2.2.1 :=
    (congrArg (fun z => z.1.2.2.1) hout_eq).symm ▸ hHon.1.1.1.2.1
  obtain ⟨roB', hAvl', hres_eq⟩ :=
    hmOnlineArm_sync_tail F.K_cap out.1 xv s.1 qt hHon.2 hFixed hres
  rw [hres_eq, hout_eq]
  exact ⟨satHV_respNone, ⟨⟨hHon.1.1.1, trivial⟩, hHon.1.2⟩, hAvl'⟩

private theorem recvArm_gsupp_of_kemCt_ne (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {n : ℕ} (xv : authRecvQAtomicTy.denote) (s : HmFullStTy.denote)
    (qt : (authCodec S).Q.denote)
    (hHon : HmHonestSt n s)
    (hne : xv.2.2.2.1.2.2.2.2.2.length ≠ kyberCtLen)
    {v : (Ty.prod (authCodec S).R HmFullStTy).denote}
    (hvW : InGsuppW hmHonAns
      (hmOnlineArm S F (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro opk jt fhst mst x sh))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ HmHonestSt n v.2 := by
  refine gsuppW_shadowBindC
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      HmHonestSt n (st, sh))
    _ _ xv s qt (fun out hout res hres => ?_) v hvW
  obtain ⟨pre, hpre, hout2⟩ := hmOnlineArm_unwrap_inner
    (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro opk jt fhst mst x sh)
    (hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero)))))
    xv s.1 s.2 qt hout
  obtain ⟨fhst', hbase, hpre_eq⟩ := hmRecvKC_eq_inl_of_prep_none S F opk xv s
    (fun hd => hmRecvPrepC_none_concrete S F.K_on opk
      s.1.1.2.2 s.1.1.2.1 s.1.1.1 s.2 xv s.1.1 ((s.1.1, xv), s.2) hne hd)
    hpre
  have hout_eq : out = ((respNoneVal, (s.1.1.1, (fhst', s.1.1.2.2))), s.2) :=
    hmPostRunC_inl_onlineW F.K_on hpre_eq xv s.1 s.2 hout2
  have hFhst' : SatHV (n / 18) ((n - 14000) / 9) authFixedAtomicTy hbFixedSt fhst' :=
    ⟨⟨hbase ▸ hHon.1.1.1.2.1.1.1, trivial⟩, trivial⟩
  have hFixed : SatHV (n / 18) ((n - 14000) / 9) authFixedAtomicTy hbFixedSt out.1.2.2.1 :=
    (congrArg (fun z => z.1.2.2.1) hout_eq).symm ▸ hFhst'
  obtain ⟨roB', hAvl', hres_eq⟩ :=
    hmOnlineArm_sync_tail F.K_cap out.1 xv s.1 qt hHon.2 hFixed hres
  rw [hres_eq, hout_eq]
  exact ⟨satHV_respNone, ⟨⟨⟨trivial, hFhst', trivial⟩, trivial⟩, hHon.1.2⟩, hAvl'⟩

private theorem roArm_honest (S : Setup) (F : AuthKindFuels)
    {n : ℕ} (xv : (PB 192 : Ty pqAtomicSig).denote) (s : HmFullStTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : HmHonestSt n s)
    {v : (Ty.prod (authCodec S).R HmFullStTy).denote}
    (hv : InGsuppW hmHonAns (shadowArmC (.bind
      (roFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0))))))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ HmHonestSt n v.2 := by
  refine gsuppW_shadowArmC (q := PB 192)
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      HmHonestSt n (st, sh))
    _ xv s qt (fun out hout => ?_) v hv
  obtain ⟨roOut, hroOut, hret⟩ := mem_gsuppW_bind hout
  have hout_eq : out = (roOut.1, ((s.1.1.1, (roOut.2.1, s.1.1.2.2)), roOut.2.2)) := by
    have h := mem_gsuppW_ret hret
    dsimp only [hmRebuildE, Expr.eval, Expr.v0, Expr.v2] at h
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at h
    exact h
  have hroOut' : roOut ∈ gsupp aiPrfHmac.toIface hmHonAnsAi
      (wireEval (roFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.cons xv (.cons s.1 (.cons qt .nil)))) := hroOut.mem
  have hFs : (Expr.pair (.fst (.snd (.fst .v1))) (.snd .v1) :
      Expr pqAtomicOps [PB 192, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        authFixedShadowStTy).eval (.cons xv (.cons s.1 (.cons qt .nil))) =
      (s.1.1.2.1, s.1.2) := rfl
  rcases roFixedShadowArmC_exInv aiPrfHmac hmHonAnsAi F.K_cap _ _ _ (by rw [hFs]; exact hHon.2)
      hroOut' with hNone | ⟨dk, roList', roAvl', hSome, hdk, hAvl', hList⟩
  · rw [hFs] at hNone; rw [hout_eq, hNone]
    exact ⟨satHV_respNone, hHon⟩
  · rw [hFs] at hSome hAvl' hList
    rw [hout_eq, hSome]
    exact ⟨satHV_respDrKey hdk,
      ⟨⟨⟨trivial, hbFixedSt_withRo hHon.1.1.1.2.1 hList, trivial⟩, trivial⟩, hHon.1.2⟩, hAvl'⟩

private theorem roRootArm_honest (S : Setup) (F : AuthKindFuels)
    {n : ℕ} (xv : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote) (s : HmFullStTy.denote)
    (qt : (authCodec S).Q.denote)
    (hHon : HmHonestSt n s)
    {v : (Ty.prod (authCodec S).R HmFullStTy).denote}
    (hv : InGsuppW hmHonAns (shadowArmC (.bind
      (roRootFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0))))))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ HmHonestSt n v.2 := by
  refine gsuppW_shadowArmC (q := .prod (PB 32) (PB 32))
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      HmHonestSt n (st, sh))
    _ xv s qt (fun out hout => ?_) v hv
  obtain ⟨roOut, hroOut, hret⟩ := mem_gsuppW_bind hout
  have hout_eq : out = (roOut.1, ((s.1.1.1, (roOut.2.1, s.1.1.2.2)), roOut.2.2)) := by
    have h := mem_gsuppW_ret hret
    dsimp only [hmRebuildE, Expr.eval, Expr.v0, Expr.v2] at h
    rw [env_get_zero_loc, env_get_succ_loc, env_get_succ_loc, env_get_zero_loc] at h
    exact h
  have hroOut' : roOut ∈ gsupp aiPrfHmac.toIface hmHonAnsAi
      (wireEval (roRootFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.cons xv (.cons s.1 (.cons qt .nil)))) := hroOut.mem
  have hFs : (Expr.pair (.fst (.snd (.fst .v1))) (.snd .v1) :
      Expr pqAtomicOps [.prod (PB 32) (PB 32), .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        authFixedShadowStTy).eval (.cons xv (.cons s.1 (.cons qt .nil))) =
      (s.1.1.2.1, s.1.2) := rfl
  rcases roRootFixedShadowArmC_exInv aiPrfHmac hmHonAnsAi F.K_cap _ _ _ (by rw [hFs]; exact hHon.2)
      hroOut' with hNone | ⟨kp, rootList', rootAvl', hSome, hkp, hAvl', hList⟩
  · rw [hFs] at hNone; rw [hout_eq, hNone]
    exact ⟨satHV_respNone, hHon⟩
  · rw [hFs] at hSome hAvl' hList
    rw [hout_eq, hSome]
    exact ⟨satHV_respRootKdf hkp,
      ⟨⟨⟨trivial, hbFixedSt_withRoot hHon.1.1.1.2.1 hList, trivial⟩, trivial⟩, hHon.1.2⟩, hAvl'⟩

private theorem noneArm_honest (S : Setup) {n : ℕ}
    (xv : (Ty.unit : Ty pqAtomicSig).denote) (s : HmFullStTy.denote) (qt : (authCodec S).Q.denote)
    (hHon : HmHonestSt n s)
    {v : (Ty.prod (authCodec S).R HmFullStTy).denote}
    (hv : InGsuppW hmHonAns (shadowArmC (.ret (.pair aNoneAtomicE .v1)))
      (.cons xv (.cons s (.cons qt .nil))) v) :
    SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ HmHonestSt n v.2 :=
  gsuppW_shadowArmC (q := .unit)
    (P := fun r st sh => SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r ∧
      HmHonestSt n (st, sh))
    (.ret (.pair aNoneAtomicE .v1)) xv s qt
    (fun out hout => by
      have ho := mem_gsuppW_ret hout
      dsimp only [aNoneAtomicE, Expr.eval, Expr.v1] at ho
      rw [env_get_succ_loc, env_get_zero_loc] at ho
      rw [ho]
      exact ⟨satHV_respNone, hHon⟩) v hv

/-! ### Query Input Bounds & Output `BitCodec.encode` Length `≤ n` -/

private theorem send_query_m0_m1_le {S : Setup} {n : ℕ} {t : AuthQuery S}
    (hq : ((authGame S).encQ t).length ≤ n) :
    (∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 → m0.length = m1.length → m0.length ≤ n / 18) ∧
    (∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 → m0.length = m1.length → m0.length ≤ n / 18) := by
  have henc : (BitCodec.encode t).length ≤ n := hq
  refine ⟨?_, ?_⟩ <;> (
    rintro u i bu m0 m1 rfl hmEq
    change (enc (_ : Nat) ++ enc u ++ enc i ++ enc bu ++ enc m0 ++ enc m1).length ≤ n at henc
    simp only [List.length_append, enc, encode_bytes_len, hmEq] at henc; omega)

private theorem recv_query_aeadCt_le {S : Setup} {n : ℕ} {t : AuthQuery S}
    (hq : ((authGame S).encQ t).length ≤ n) :
    (∀ k j o msg, t = .recvOPK k j o msg → msg.hdr.kemCt.length = kyberCtLen →
      msg.aeadCt.length ≤ (n - 14000) / 9) ∧
    (∀ k j l msg, t = .recvNoOPK k j l msg → msg.hdr.kemCt.length = kyberCtLen →
      msg.aeadCt.length ≤ (n - 14000) / 9) := by
  have henc : (BitCodec.encode t).length ≤ n := hq
  refine ⟨?_, ?_⟩ <;> (
    rintro k j o msg rfl hkem
    change (enc (_ : Nat) ++ enc k ++ enc j ++ enc o ++
      ((enc msg.hdr.ikAPk ++ enc msg.hdr.ekAPk ++ enc msg.hdr.spkId ++ enc msg.hdr.opkId? ++
        enc msg.hdr.pqspkId ++ enc msg.hdr.kemCt) ++ enc msg.ephAPk ++ enc msg.pqRatchetMsg ++ enc msg.aeadCt)).length ≤ n at henc
    simp only [List.length_append, enc, encode_bytes_len, hkem, kyberCtLen] at henc; omega)

private theorem enc_nat_len_le_12 {k : ℕ} (hk : k ≤ 11) : (enc k).length ≤ 12 := by
  change (BitCodec.encode k).length ≤ 12; have h1 := encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 4 := Nat.log_lt_of_lt_pow (by positivity) (by omega : k + 1 < 2 ^ 4)
  omega

private theorem enc_drKey_native_le {k : DRKey}
    (h : k.rootKey.length ≤ 0 + 32 ∧ k.chainKey.length ≤ 0 + 32 ∧ k.pqrKey.length ≤ 0 + 32) :
    (enc k).length ≤ 867 := by
  rcases k with ⟨rk, ck, pk⟩; dsimp only at h
  change (enc rk ++ enc ck ++ enc pk).length ≤ 867; simp only [List.length_append, enc, encode_bytes_len]; omega

private theorem enc_preKeyMsg_native_le {n : ℕ} {m : PreKeyMsg}
    (h : m.hdr.ikAPk.length ≤ 0 + 32 ∧ m.hdr.ekAPk.length ≤ 0 + 32 ∧ m.hdr.kemCt.length ≤ 0 + 1568 ∧
      m.ephAPk.length ≤ 0 + 32 ∧ m.pqRatchetMsg.length ≤ 0 + 8192 ∧ m.aeadCt.length ≤ n / 18 + 32) :
    (enc m).length ≤ 9 * (n / 18) + 89098 := by
  rcases m with ⟨⟨ikA, ekA, spkId, opkId?, pqspkId, kemCt⟩, ephA, pqMsg, aeadCt⟩; dsimp only at h
  have ho : (enc opkId?).length ≤ 33 := by
    rcases opkId? with _ | u; · simp [enc, BitCodec.encode]
    · change (true :: enc u).length ≤ 33; rw [List.length_cons, encode_uint32_pqxdh_len u]
  change ((enc ikA ++ enc ekA ++ enc spkId ++ enc opkId? ++ enc pqspkId ++ enc kemCt) ++
    enc ephA ++ enc pqMsg ++ enc aeadCt).length ≤ 9 * (n / 18) + 89098
  simp only [List.length_append, encode_bytes_len, encode_uint32_pqxdh_len]; omega

private theorem enc_bundle_native_le {bu : PreKeyBundleInput}
    (h : bu.ikB.length ≤ 0 + 32 ∧ bu.spkB.length ≤ 0 + 32 ∧ bu.spkSig.length ≤ 0 + 64 ∧
      (match bu.opkB? with | none => True | some p => p.2.length ≤ 0 + 32) ∧
      bu.pqspkB.length ≤ 0 + 1568 ∧ bu.pqspkSig.length ≤ 0 + 64) :
    (enc bu).length ≤ 16300 := by
  rcases bu with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩; dsimp only at h
  have hopk : (enc opkB?).length ≤ 323 := by
    rcases opkB? with _ | ⟨uid, opk⟩; · simp [enc, BitCodec.encode]
    · have : opk.length ≤ 0 + 32 := h.2.2.2.1
      change (true :: (enc uid ++ enc opk)).length ≤ 323
      rw [List.length_cons, List.length_append, encode_uint32_pqxdh_len uid, encode_bytes_len opk]; omega
  change (enc ikB ++ enc spkId ++ enc spkB ++ enc spkSig ++ enc opkB? ++
    enc pqspkId ++ enc pqspkB ++ enc pqspkSig).length ≤ 16300
  simp only [List.length_append, encode_bytes_len, encode_uint32_pqxdh_len]; omega

private def AuthRespOk (n : ℕ) : AuthResponse → Prop
  | .noneResp | .recvHonestResp => True
  | .initPrinResp a b | .corrResp a b | .rootKdfResp a b => a.length ≤ 0 + 32 ∧ b.length ≤ 0 + 32
  | .pkResp pk => pk.length ≤ 0 + 32
  | .bundleResp bu =>
      bu.ikB.length ≤ 0 + 32 ∧ bu.spkB.length ≤ 0 + 32 ∧ bu.spkSig.length ≤ 0 + 64 ∧
      (match bu.opkB? with | none => True | some p => p.2.length ≤ 0 + 32) ∧
      bu.pqspkB.length ≤ 0 + 1568 ∧ bu.pqspkSig.length ≤ 0 + 64
  | .sendFreshResp m =>
      m.hdr.ikAPk.length ≤ 0 + 32 ∧ m.hdr.ekAPk.length ≤ 0 + 32 ∧ m.hdr.kemCt.length ≤ 0 + 1568 ∧
      m.ephAPk.length ≤ 0 + 32 ∧ m.pqRatchetMsg.length ≤ 0 + 8192 ∧ m.aeadCt.length ≤ n / 18 + 32
  | .sendUnfreshResp k rk ck m =>
      (k.rootKey.length ≤ 0 + 32 ∧ k.chainKey.length ≤ 0 + 32 ∧ k.pqrKey.length ≤ 0 + 32) ∧
      rk.length ≤ 0 + 32 ∧ ck.length ≤ 0 + 32 ∧
      (m.hdr.ikAPk.length ≤ 0 + 32 ∧ m.hdr.ekAPk.length ≤ 0 + 32 ∧ m.hdr.kemCt.length ≤ 0 + 1568 ∧
       m.ephAPk.length ≤ 0 + 32 ∧ m.pqRatchetMsg.length ≤ 0 + 8192 ∧ m.aeadCt.length ≤ n / 18 + 32)
  | .recvUnfreshResp k rk ck pt =>
      (k.rootKey.length ≤ 0 + 32 ∧ k.chainKey.length ≤ 0 + 32 ∧ k.pqrKey.length ≤ 0 + 32) ∧
      rk.length ≤ 0 + 32 ∧ ck.length ≤ 0 + 32 ∧ pt.length ≤ max (n / 18) ((n - 14000) / 9) + 0
  | .drKeyResp k =>
      k.rootKey.length ≤ 0 + 32 ∧ k.chainKey.length ≤ 0 + 32 ∧ k.pqrKey.length ≤ 0 + 32
  | .dhSecretsResp _ _ _ _ => False

private theorem authRdec_ok {n : ℕ} (r : authRespAtomicTy.denote) (hNoDh : NoDhSecretsAuth r)
    (hr : SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r) :
    AuthRespOk n (authRdec r) := by
  rcases r with _ | _ | _ | _ | bu | m | x | _ | x | _ | _ | _
  · trivial
  · exact hr
  · exact hr
  · exact hr
  · refine ⟨hr.1, hr.2.2.1, hr.2.2.2.1, ?_, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
    have h4 := hr.2.2.2.2.1; dsimp only [bundleOfV]; cases h : bu.2.2.2.2.1 <;> rw [h] at h4
    · trivial
    · exact h4.2
  · exact ⟨hr.1.1, hr.1.2.1, hr.1.2.2.2.2.2, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  · exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1.1, hr.2.2.2.1.2.1, hr.2.2.2.1.2.2.2.2.2,
      hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
  · trivial
  · exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  · exact hr
  · exact hr
  · exact hNoDh.elim

private theorem encode_authResponse_le_n {n : ℕ} (hn : 524288 ≤ n)
    (resp : AuthResponse) (h : AuthRespOk n resp) : (BitCodec.encode resp).length ≤ n := by
  cases resp with
  | noneResp => have := enc_nat_len_le_12 (k := 0) (by omega); exact le_trans this (by omega)
  | initPrinResp a b =>
      have := enc_nat_len_le_12 (k := 1) (by omega); have := h.1; have := h.2
      change (enc (1 : Nat) ++ enc a ++ enc b).length ≤ n; simp only [List.length_append, encode_bytes_len]; omega
  | pkResp pk =>
      have := enc_nat_len_le_12 (k := 2) (by omega); have : pk.length ≤ 0 + 32 := h
      change (enc (2 : Nat) ++ enc pk).length ≤ n; simp only [List.length_append, encode_bytes_len]; omega
  | corrResp a b =>
      have := enc_nat_len_le_12 (k := 3) (by omega); have := h.1; have := h.2
      change (enc (3 : Nat) ++ enc a ++ enc b).length ≤ n; simp only [List.length_append, encode_bytes_len]; omega
  | bundleResp bu =>
      have := enc_nat_len_le_12 (k := 4) (by omega); have := enc_bundle_native_le h
      change (enc (4 : Nat) ++ enc bu).length ≤ n; rw [List.length_append]; omega
  | sendFreshResp m =>
      have := enc_nat_len_le_12 (k := 5) (by omega); have := enc_preKeyMsg_native_le (n := n) h
      change (enc (5 : Nat) ++ enc m).length ≤ n; rw [List.length_append]; omega
  | sendUnfreshResp k rk ck m =>
      have := enc_nat_len_le_12 (k := 6) (by omega); have := enc_drKey_native_le h.1
      have := h.2.1; have := h.2.2.1; have := enc_preKeyMsg_native_le (n := n) h.2.2.2
      change (enc (6 : Nat) ++ enc k ++ enc rk ++ enc ck ++ enc m).length ≤ n
      simp only [List.length_append, encode_bytes_len]; omega
  | recvHonestResp => have := enc_nat_len_le_12 (k := 7) (by omega); exact le_trans this (by omega)
  | recvUnfreshResp k rk ck pt =>
      have := enc_nat_len_le_12 (k := 8) (by omega); have := enc_drKey_native_le h.1
      have := h.2.1; have := h.2.2.1; have := h.2.2.2
      have hmax : max (n / 18) ((n - 14000) / 9) = (n - 14000) / 9 := Nat.max_eq_right (by omega)
      change (enc (8 : Nat) ++ enc k ++ enc rk ++ enc ck ++ enc pt).length ≤ n
      simp only [List.length_append, encode_bytes_len]; omega
  | drKeyResp k =>
      have := enc_nat_len_le_12 (k := 9) (by omega); have := enc_drKey_native_le h
      change (enc (9 : Nat) ++ enc k).length ≤ n; rw [List.length_append]; omega
  | rootKdfResp rk ck =>
      have := enc_nat_len_le_12 (k := 10) (by omega); have := h.1; have := h.2
      change (enc (10 : Nat) ++ enc rk ++ enc ck).length ≤ n; simp only [List.length_append, encode_bytes_len]; omega
  | dhSecretsResp _ _ _ _ => exact h.elim

private theorem encode_authRdec_le_n {n : ℕ} (hn : authWireMin ≤ n)
    {r : authRespAtomicTy.denote}
    (hNoDh : NoDhSecretsAuth r)
    (hr : SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget r) :
    (BitCodec.encode (authRdec r)).length ≤ n :=
  encode_authResponse_le_n (show 524288 ≤ n from hn) (authRdec r) (authRdec_ok r hNoDh hr)

/-! ## §5. Exported `auHmHonestReachG` and `auHmHonestReach` -/

private theorem prfHmac_cod_noDh (g : pqPrfHmacIface.Tag) :
    containsDhSecretsB (pqPrfHmacIface.cod g) = false := by
  rcases g with (t | t) | _
  · cases t <;> rfl
  · cases t <;> rfl
  · rfl

private theorem hmSt_noDh : containsDhSecretsB HmFullStTy = false := rfl

private theorem authQT_noDh {S : Setup} : containsDhSecretsB (authCodec S).Q = false := rfl

private theorem hmHandle_noDhSecrets (S : Setup) (b : QueryBudget)
    (s : HmFullStTy.denote) (q : (authCodec S).Q.denote)
    (v : ((authCodec S).R.denote × HmFullStTy.denote))
    (hv : v ∈ gsupp pqPrfHmacIface hmHonAns
      (wireEval (prfHmac1KeyKindProgH S b).handle (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ hmSt_noDh s,
     avoidsDhSecrets_of_not_contains _ authQT_noDh q, trivial⟩
  have hAv := compNoDhB_sound (I := pqPrfHmacIface) (fun s0 => by cases s0 <;> rfl)
    prfHmac_cod_noDh hmHonAns (prfHmac1KeyKindProgH S b).handle
    (.cons s (.cons q .nil)) hEnv (hmH_noDh_handle S b) v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

private theorem handle_to_gsuppW (S : Setup) (b : QueryBudget)
    (s : HmFullStTy.denote) (qt : (authCodec S).Q.denote)
    (v : (authCodec S).R.denote × HmFullStTy.denote)
    (hv : v ∈ gsupp pqPrfHmacIface hmHonAns
      (wireEval (prfHmac1KeyKindProgH S b).handle (.cons s (.cons qt .nil)))) :
    InGsuppW hmHonAns (prfHmac1KeyKindProgH S b).handle (.cons s (.cons qt .nil)) v :=
  ⟨hv⟩

private theorem gsuppW_dispatchAuthQ {S : Setup}
    {P : ((authCodec S).R.denote × HmFullStTy.denote) → Prop}
    (s : HmFullStTy.denote) (qt : (authCodec S).Q.denote)
    (c0 : Comp pqAtomicOps pqPrfHmacIface [.nat, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c1 : Comp pqAtomicOps pqPrfHmacIface [.nat, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c2 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat .nat, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c3 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat (.prod .nat .nat), HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c4 : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c5 : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c6 : Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c7 : Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c8 : Comp pqAtomicOps pqPrfHmacIface [PB 192, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c9 : Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c10 : Comp pqAtomicOps pqPrfHmacIface [.unit, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (c11 : Comp pqAtomicOps pqPrfHmacIface [PB 32, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (h0 : ∀ u, qt = .inl u → ∀ y, InGsuppW hmHonAns c0 (.cons u (.cons s (.cons qt .nil))) y → P y)
    (h1 : ∀ u, qt = .inr (.inl u) → ∀ y, InGsuppW hmHonAns c1 (.cons u (.cons s (.cons qt .nil))) y → P y)
    (h2 : ∀ x, qt = .inr (.inr (.inl x)) → ∀ y, InGsuppW hmHonAns c2 (.cons x (.cons s (.cons qt .nil))) y → P y)
    (h3 : ∀ x, qt = .inr (.inr (.inr (.inl x))) → ∀ y, InGsuppW hmHonAns c3 (.cons x (.cons s (.cons qt .nil))) y → P y)
    (h4 : ∀ x, qt = .inr (.inr (.inr (.inr (.inl x)))) → ∀ y, InGsuppW hmHonAns c4 (.cons x (.cons s (.cons qt .nil))) y → P y)
    (h5 : ∀ x, qt = .inr (.inr (.inr (.inr (.inr (.inl x))))) → ∀ y, InGsuppW hmHonAns c5 (.cons x (.cons s (.cons qt .nil))) y → P y)
    (h6 : ∀ x, qt = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → ∀ y, InGsuppW hmHonAns c6 (.cons x (.cons s (.cons qt .nil))) y → P y)
    (h7 : ∀ x, qt = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → ∀ y, InGsuppW hmHonAns c7 (.cons x (.cons s (.cons qt .nil))) y → P y)
    (h8 : ∀ x, qt = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → ∀ y, InGsuppW hmHonAns c8 (.cons x (.cons s (.cons qt .nil))) y → P y)
    (h9 : ∀ x, qt = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → ∀ y, InGsuppW hmHonAns c9 (.cons x (.cons s (.cons qt .nil))) y → P y)
    (h10 : ∀ x, qt = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → ∀ y, InGsuppW hmHonAns c10 (.cons x (.cons s (.cons qt .nil))) y → P y)
    (h11 : ∀ x, qt = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → ∀ y, InGsuppW hmHonAns c11 (.cons x (.cons s (.cons qt .nil))) y → P y)
    (v : (authCodec S).R.denote × HmFullStTy.denote)
    (hv : InGsuppW hmHonAns (dispatchAuthQ (.var (.succ .zero)) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11) (.cons s (.cons qt .nil)) v) :
    P v :=
  gsupp_dispatchAuthQ hmHonAns (.var (.succ .zero)) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    (.cons s (.cons qt .nil))
    (fun u hu y hy => h0 u hu y ⟨hy⟩)
    (fun u hu y hy => h1 u hu y ⟨hy⟩)
    (fun x hx y hy => h2 x hx y ⟨hy⟩)
    (fun x hx y hy => h3 x hx y ⟨hy⟩)
    (fun x hx y hy => h4 x hx y ⟨hy⟩)
    (fun x hx y hy => h5 x hx y ⟨hy⟩)
    (fun x hx y hy => h6 x hx y ⟨hy⟩)
    (fun x hx y hy => h7 x hx y ⟨hy⟩)
    (fun x hx y hy => h8 x hx y ⟨hy⟩)
    (fun x hx y hy => h9 x hx y ⟨hy⟩)
    (fun x hx y hy => h10 x hx y ⟨hy⟩)
    (fun x hx y hy => h11 x hx y ⟨hy⟩)
    v hv.mem

private theorem sendOPK_qenc_inv {S : Setup} {t : AuthQuery S} {x : authSendQAtomicTy.denote}
    (hx : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inl x))))) :
    ∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1 ∧
      x = (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) := by
  cases t <;> cases hx
  exact ⟨_, _, _, _, _, rfl, rfl⟩

private theorem sendNoOPK_qenc_inv {S : Setup} {t : AuthQuery S} {x : authSendQAtomicTy.denote}
    (hx : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inl x)))))) :
    ∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 ∧
      x = (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) := by
  cases t <;> cases hx
  exact ⟨_, _, _, _, _, rfl, rfl⟩

private theorem recvOPK_qenc_inv {S : Setup} {t : AuthQuery S} {x : authRecvQAtomicTy.denote}
    (hx : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) :
    ∃ k j o msg, t = .recvOPK k j o msg ∧
      x = (k.val, (j.val, (o.val, preKeyMsgV msg))) := by
  cases t <;> cases hx
  exact ⟨_, _, _, _, rfl, rfl⟩

private theorem recvNoOPK_qenc_inv {S : Setup} {t : AuthQuery S} {x : authRecvQAtomicTy.denote}
    (hx : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) :
    ∃ k j l msg, t = .recvNoOPK k j l msg ∧
      x = (k.val, (j.val, (l.val, preKeyMsgV msg))) := by
  cases t <;> cases hx
  exact ⟨_, _, _, _, rfl, rfl⟩

private theorem hmInit_honest (S : Setup) (b : QueryBudget) {n : ℕ} :
    ∀ v ∈ gsupp pqPrfHmacIface hmHonAns
      (wireEval (prfHmac1KeyKindProgH S b).init (.cons () .nil)),
      HmHonestSt n v.2 := by
  intro v hv'
  have hSat : SatHV (n / 18) ((n - 14000) / 9) HmFullStTy hbHmSt v.2 :=
    leHV_sound HmFullStTy (hb_init_ok S b)
      (sndHV_sound (evalHonC_sound (prfHmac1KeyKindProgH S b).init [.top] (.cons () .nil)
        (satHEnv_cons trivial satHEnv_nil) v hv'))
  have hAvl : RoBothExInv v.2.1.2 := by
    refine gsupp_shadowInitC
      (P := fun _ (st : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) _ => RoBothExInv st.2)
      hmHonAns (fun p hp => ?_) v hv'
    dsimp only [prfHmacKindInitC] at hp
    obtain ⟨init0, _, hret⟩ := mem_gsupp_bind hp
    have hp_eq := mem_gsupp_pure hret
    dsimp only [Expr.eval] at hp_eq
    rw [hp_eq]
    exact roBothExInv_empty _
  exact ⟨hSat, hAvl⟩

private theorem mk_hbSendQ_sat {m_pt m_ct : ℕ} (x : authSendQAtomicTy.denote)
    (hmEq : x.2.2.2.1.length = x.2.2.2.2.length)
    (hm0 : x.2.2.2.1.length ≤ m_pt) :
    SatHV m_pt m_ct authSendQAtomicTy hbSendQ x :=
  ⟨trivial, trivial, satHV_top _ _ _ _, hm0, show x.2.2.2.2.length ≤ m_pt + 0 by omega⟩

private theorem mk_hbRecvQ_sat {m_pt m_ct : ℕ} (x : authRecvQAtomicTy.denote)
    (hct : x.2.2.2.2.2.2.length ≤ m_ct) :
    SatHV m_pt m_ct authRecvQAtomicTy hbRecvQ x :=
  ⟨trivial, trivial, trivial, satHV_top _ _ _ _, trivial, trivial, hct⟩

private theorem hmHandle_honest (S : Setup) (b : QueryBudget) {n : ℕ} (hn : authWireMin ≤ n)
    (s : HmFullStTy.denote) (t : AuthQuery S)
    (v : (authCodec S).R.denote × HmFullStTy.denote)
    (hqn : ((authGame S).encQ t).length ≤ n)
    (hHon : HmHonestSt n s)
    (hv' : v ∈ gsupp pqPrfHmacIface hmHonAns
      (wireEval (prfHmac1KeyKindProgH S b).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ HmHonestSt n v.2 := by
  have hNoDh := hmHandle_noDhSecrets S b s ((authCodec S).qenc t) v hv'
  let F := AuthKindFuels.ofBudget S b; let qt := (authCodec S).qenc t
  suffices hOut : SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget v.1 ∧ HmHonestSt n v.2 from
    ⟨encode_authRdec_le_n hn hNoDh hOut.1, hOut.2⟩
  have hSend : ∀ (opk : Bool) (x : authSendQAtomicTy.denote)
      (hLen : x.2.2.2.1.length = x.2.2.2.2.length → x.2.2.2.1.length ≤ n / 18) (y),
      InGsuppW hmHonAns (hmOnlineArm S F (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro opk jt fhst mst x sh))
        (.cons x (.cons s (.cons qt .nil))) y →
      SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget y.1 ∧ HmHonestSt n y.2 := by
    intro opk x hLen y hy
    by_cases hmEq : x.2.2.2.1.length = x.2.2.2.2.length
    · cases opk
      · exact hmOnlineArm_honest S F hbSendQ _ (hb_send_false_ok S F) (hb_post_send_ok F) x s qt hHon (mk_hbSendQ_sat x hmEq (hLen hmEq)) hy
      · exact hmOnlineArm_honest S F hbSendQ _ (hb_send_true_ok S F) (hb_post_send_ok F) x s qt hHon (mk_hbSendQ_sat x hmEq (hLen hmEq)) hy
    · exact sendArm_gsupp_of_len_ne S F opk x s qt hHon hmEq hy
  have hRecv : ∀ (opk : Bool) (x : authRecvQAtomicTy.denote)
      (hLen : x.2.2.2.1.2.2.2.2.2.length = kyberCtLen → x.2.2.2.2.2.2.length ≤ (n - 14000) / 9) (y),
      InGsuppW hmHonAns (hmOnlineArm S F (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro opk jt fhst mst x sh))
        (.cons x (.cons s (.cons qt .nil))) y →
      SatHV (n / 18) ((n - 14000) / 9) authRespAtomicTy hbRespTarget y.1 ∧ HmHonestSt n y.2 := by
    intro opk x hLen y hy
    by_cases hkem : x.2.2.2.1.2.2.2.2.2.length = kyberCtLen
    · cases opk
      · exact hmOnlineArm_honest S F hbRecvQ _ (hb_recv_false_ok S F) (hb_post_recv_ok F) x s qt hHon (mk_hbRecvQ_sat x (hLen hkem)) hy
      · exact hmOnlineArm_honest S F hbRecvQ _ (hb_recv_true_ok S F) (hb_post_recv_ok F) x s qt hHon (mk_hbRecvQ_sat x (hLen hkem)) hy
    · exact recvArm_gsupp_of_kemCt_ne S F opk x s qt hHon hkem hy
  exact gsuppW_dispatchAuthQ s qt _ _ _ _ _ _ _ _ _ _ _ _
    (fun u _ _ hy => hmBaseArm_honest S _ (hb_leg0_ok F) u s qt hHon hy)
    (fun u _ _ hy => hmBaseArm_honest S _ (hb_leg1_ok F) u s qt hHon hy)
    (fun x _ _ hy => hmBaseArm_honest S _ (hb_leg2_ok F) x s qt hHon hy)
    (fun x _ _ hy => hmBaseArm_honest S _ (hb_leg3_ok F) x s qt hHon hy)
    (fun x hx y hy => hSend true x (fun hm => by obtain ⟨_, _, _, _, _, ht, rfl⟩ := sendOPK_qenc_inv hx; exact (send_query_m0_m1_le hqn).1 _ _ _ _ _ ht hm) y hy)
    (fun x hx y hy => hSend false x (fun hm => by obtain ⟨_, _, _, _, _, ht, rfl⟩ := sendNoOPK_qenc_inv hx; exact (send_query_m0_m1_le hqn).2 _ _ _ _ _ ht hm) y hy)
    (fun x hx y hy => hRecv true x (fun hk => by obtain ⟨_, _, _, _, ht, rfl⟩ := recvOPK_qenc_inv hx; exact (recv_query_aeadCt_le hqn).1 _ _ _ _ ht hk) y hy)
    (fun x hx y hy => hRecv false x (fun hk => by obtain ⟨_, _, _, _, ht, rfl⟩ := recvNoOPK_qenc_inv hx; exact (recv_query_aeadCt_le hqn).2 _ _ _ _ ht hk) y hy)
    (fun x _ _ hy => roArm_honest S F x s qt hHon hy)
    (fun x _ _ hy => roRootArm_honest S F x s qt hHon hy)
    (fun x _ _ hy => noneArm_honest S x s qt hHon hy)
    (fun x _ _ hy => hmBaseArm_honest S _ hb_leg11_ok x s qt hHon hy)
    v (handle_to_gsuppW S b s qt v hv')

set_option linter.style.haveILetI false in
/-- `AuIntSide`-parametric honest-run state & response-length certificate on `canonAuHmR`,
polymorphic over any `D : AuHmDynReachG` from `PqCanonAuthIntSim`. -/
noncomputable def auHmHonestReachG (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ n)
    (D : AuHmDynReachG S b Q_bare Q_short q_cap hSide) :
    AuHmHonestReachG S b hSide D where
  HonestSt s := ∀ s0 : HmFullStTy.denote, HEq s s0 → HmHonestSt n s0
  honInit := by
    intro hw0 e v hv s0 hs0
    obtain ⟨oa', hoa, hv0⟩ := freeze_supportWhere hv
    have hv1 := supportWhere_subset_gsupp
      (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) hmHonAns _
      (wireSec_honest_imp hw0) oa' hv0
    obtain ⟨s1, hs1, hv'⟩ := gsupp_init_barrier hw0 rfl
      (canonAuHmR S b w hw0) (prfHmac1KeyKindProgH S b) HEq.rfl (.cons () .nil) hoa hv1
      HEq.rfl (gsupp_canonPrfHmacC_hmHonAns (prfHmac1KeyKindProgH S b).init
        (hmH_inRange S b).init (.cons () .nil))
    have heq : s1 = s0 := eq_of_heq (hs1.symm.trans hs0)
    exact heq ▸ hmInit_honest S b (v.1, s1) hv'
  honStep := by
    intro hw0 e c0 c1 s t _ _ _ _ _ hlen _ hHon v hv
    obtain ⟨oa', hoa, hv0⟩ := freeze_supportWhere hv
    have hv1 := supportWhere_subset_gsupp
      (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) hmHonAns _
      (wireSec_honest_imp hw0) oa' hv0
    obtain ⟨s0, s1, hs0, hs1, hv'⟩ := gsupp_handle_barrier hw0 rfl
      (canonAuHmR S b w hw0) (prfHmac1KeyKindProgH S b) HEq.rfl s ((authCodec S).qenc t) hoa hv1
      HEq.rfl (fun s0 => gsupp_canonPrfHmacC_hmHonAns (prfHmac1KeyKindProgH S b).handle
        (hmH_inRange S b).handle (.cons s0 (.cons ((authCodec S).qenc t) .nil)))
    have hRes := hmHandle_honest S b hSide.2.1 s0 t (v.1, s1) (hlen.trans hq_cap) (hHon s0 hs0) hv'
    exact ⟨hRes.1, fun s2 hs2 => eq_of_heq (hs1.symm.trans hs2) ▸ hRes.2⟩

/-- Headline `UnboundedAuthSide` specialization of `auHmHonestReachG`. -/
noncomputable def auHmHonestReach (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs) :
    AuHmHonestReach S b hs D :=
  auHmHonestReachG S b (AuIntSide.of_unboundedAuthSide hs) le_rfl D

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntHonest
