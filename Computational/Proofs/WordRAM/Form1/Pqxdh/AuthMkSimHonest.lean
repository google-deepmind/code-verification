/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonestBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst

/-!
# Honest-Run State Preservation & Response Bit-Length `≤ n` for `canonAuMkR` (`AuthMkSimHonest`, `#18` / `#8`)

Untrusted proof-side module (`Computational/Proofs/`, `std3` axioms only). Proves `LegWPH` / `MkLegWP`
for `authMkSendPreKB`, `authMkRecvPreKB`, the 5 base arms, the 2 AVL-shadowed RO arms, and `revealDh`,
closing `mkHonestSt_init` and `mkHonestSt_step` on `canonAuMkR` along `MkAnsHonest`.
-/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonest

open Classical (propDecidable)
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyMsg QueryBudget Setup kyberCtLen)
open _root_.SignalPqxdh.Costed (authCodec pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (B authRdec bundleOfV bundleV pqPrimIface pqSig pqxdhOps
  preKeyMsgV)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext RSF RSH aNone aRecvUnfresh ahsBase ahsfHybrid ahsfMkSlots ahsfUpdSlots authHybridStateFixedTy authMkSaltCacheTy authRespTy authSlotStateTy authStateTy bindV buMk corruptFixedB drKeyTy eCaseOpt eMap fhstSetBase genOpkFixedB genSpkFixedB idealShadowTy initPrin1KeyFixedB letV liftPrimComp mkcMk pkmAeadCt preKeyMsgTy prfMkCoreTy prfMkStTy prfMkStepPreTy recvQTy registerFixedB sendQTy v parMatchedSess?)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfMk authQenc_eq embedEnv embedTy embedVal
  embedVal_projVal exprRename_eval mapComp mapExpr mapExpr_eval projVal projVal_embedVal tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aRootKdfAtomicE authFixedShadowStTy authRecvQAtomicTy authRespAtomicTy
  authSendQAtomicTy corruptFixedKB dispatchAuthQ fixedRoCacheE fixedRootRoCacheE fixedSetRoCacheE
  fixedSetRootRoCacheE genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB liftExpr1 liftExpr2
  registerFixedKB roAvlTy roBothAvlTy roFixedShadowArmC roListAtomicTy roRootAvlTy
  roRootFixedShadowArmC roRootListAtomicTy roRootShadowStepC roShadowStepC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (authMkRecvPreKB
  authMkSendPreKB dropShadow0 liftPrfMk1 mkBaseArmC mkPostRunC mkRebuildE prfMkKindHandleC
  prfMsgKeys1KeyKindProgH shA)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (mkH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (MkAnsHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32 RoAvlInv
  RoBothAvlInv RoRootAvlInv roRootShadowStepC_preserves roShadowStepC_preserves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (gsupp_shadowArmC gsupp_shadowBindC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegWP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP (MkLegWP mkLegWP_liftPrimComp
  mkLegWP_sound pullMkAns pullMkDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonestBase (CkBaseInv CkFhstInv CkShadowInv
  HonestMkAns LegWPH MkHonestSt MkPreOK MkSt RespFit RespFitR ckBaseInv_stUpd drKey32_to_bytes32
  encode_rdec_le_of_respFit eval_asOpkEntries eval_asPrincipals eval_asRoCache eval_asRootRoCache
  eval_asSpkBundles eval_iasCk1_1 eval_iasDrKey eval_iasRk1 eval_v_refl eval_v_step
  gsupp_canonAuMk_subset honest_aeadDec honest_aeadEnc honest_chainKdfNext honest_kemEncaps
  honest_kemKeyGen honest_sigSign honest_spqrInitSend honest_x25519Base legWP_bindV_triv
  legWP_caseOptV legWP_finishAuthHybridSendHC legWP_finishAuthRecvMkC legWP_finishAuthSendMkHC
  legWP_finishRecvUnmatchedMkPreC legWP_hkdfRoC_bytes legWP_ite legWP_letE legWP_letU legWP_letas
  legWP_prepareAuthHybridRecvHC legWP_query legWP_recvFinishTagRunC legWP_rootRoC_bytes legWP_sample
  mkInitC_raw_honest mkLegWP_mkPostRunC pullMkDom_true roListV rootListV
  supportWhere_mkHonest_sub_gsupp syncRoBothC_preserves_ex)

attribute [local instance] propDecidable

/-! ## §1. Online `authMkSendPreKB` and `authMkRecvPreKB` `LegWPH` Proofs -/
section OnlinePreArms

private theorem legWP_ret_sendPre {S : Setup} {Γ : List (Ty pqSig)}
    (e1 : Expr pqxdhOps ((RSH.prod idealShadowTy) :: Γ) .bool)
    (e2 : Expr pqxdhOps ((RSH.prod idealShadowTy) :: Γ) .nat)
    (e3 : Expr pqxdhOps ((RSH.prod idealShadowTy) :: Γ) .bool)
    (eRest : Expr pqxdhOps ((RSH.prod idealShadowTy) :: Γ)
      (.prod .nat (.prod authMkSaltCacheTy authSlotStateTy)))
    (ρ : Env Γ) (q : AuthQuery S) (out : (RSH.prod idealShadowTy).denote)
    (h : RespFit q out.1.1 ∧ CkBaseInv out.1.2.1 ∧ CkShadowInv out.2) :
    LegWPH (.ret (.pair (.inl (.pair (.fst (.fst (.var .zero)))
        (mkcMk e1 e2 e3 (.pair (.snd (.fst (.var .zero))) eRest)))) (.snd (.var .zero))))
      (.cons out ρ) (fun p => MkPreOK q p.1 ∧ CkShadowInv p.2) :=
  ⟨⟨h.1, h.2.1⟩, h.2.2⟩

private theorem legWP_ret_recvPre {S : Setup} {Γ : List (Ty pqSig)}
    (e1 : Expr pqxdhOps (RSH :: Γ) .bool)
    (e2 : Expr pqxdhOps (RSH :: Γ) .nat)
    (e3 : Expr pqxdhOps (RSH :: Γ) .bool)
    (e4 : Expr pqxdhOps (RSH :: Γ) .nat)
    (e5 : Expr pqxdhOps (RSH :: Γ) authMkSaltCacheTy)
    (e6 : Expr pqxdhOps (RSH :: Γ) authSlotStateTy)
    (ρ : Env Γ) (q : AuthQuery S) (out : RSH.denote)
    (h : RespFit q out.1 ∧ CkBaseInv out.2.1) :
    LegWPH (.ret (.inl (.pair (.fst (.var .zero))
        (mkcMk e1 e2 e3 (ahsfMkSlots (.snd (.var .zero)) e4 e5 e6)))))
      (.cons out ρ) (MkPreOK q) :=
  ⟨h.1, h.2⟩

private theorem legWP_ret_recvUpd {S : Setup} {Γ : List (Ty pqSig)}
    (e1 : Expr pqxdhOps (RSF :: Γ) .bool)
    (e2 : Expr pqxdhOps (RSF :: Γ) .nat)
    (e3 : Expr pqxdhOps (RSF :: Γ) .bool)
    (eSlots : Expr pqxdhOps (RSF :: Γ) authSlotStateTy)
    (ρ : Env Γ) (q : AuthQuery S) (res : RSF.denote)
    (h : RespFit q res.1 ∧ CkFhstInv res.2) :
    LegWPH (.ret (.inl (.pair (.fst (.var .zero))
        (mkcMk e1 e2 e3 (ahsfUpdSlots (.snd (.var .zero)) (slots := eSlots))))))
      (.cons res ρ) (MkPreOK q) :=
  ⟨h.1, by simpa [mkcMk, ahsfUpdSlots, Expr.eval, Env.get] using h.2⟩

private noncomputable def mkSendInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod prfMkStTy sendQTy) idealShadowTy] (.prod (.prod authRespTy prfMkStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (v s)) fun _bud =>
  letV (.snd (v s)) fun core =>
  bindV (liftPrimComp (authMkSendPreKB S F.K_on F.K_ro opk core x sh)) fun preSh =>
  letV (.fst (v preSh)) fun _pre =>
  letV (.snd (v preSh)) fun _sh1 =>
  mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
    (.succ .zero) .zero

private noncomputable def mkRecvInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod prfMkStTy recvQTy) idealShadowTy] (.prod (.prod authRespTy prfMkStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (v s)) fun _bud =>
  letV (.snd (v s)) fun core =>
  bindV (liftPrimComp
    (bindV (authMkRecvPreKB S F.K_on F.K_ro opk core x sh) fun r => .ret (.pair (v r) (v sh)))) fun preSh =>
  letV (.fst (v preSh)) fun _pre =>
  letV (.snd (v preSh)) fun _sh1 =>
  mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
    (.succ .zero) .zero

set_option linter.unusedSimpArgs false in
private theorem legWP_authMkSendPreKB {S : Setup} {K_on K_ro : ℕ} {opk : Bool}
    {core0 : prfMkCoreTy.denote} {bud0 : ℕ} {x0 : sendQTy.denote} {sh0 : idealShadowTy.denote}
    {s0 : prfMkStTy.denote}
    {top0 : (Ty.prod (.prod prfMkStTy sendQTy) idealShadowTy).denote}
    (q : AuthQuery S)
    (hq : (∃ u i bu, q = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨
          (∃ u i bu, q = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hFhst : CkFhstInv core0.2.2.2) (hSh : CkShadowInv sh0) :
    LegWPH (authMkSendPreKB
        (Γ₁ := [prfMkCoreTy, .nat, idealShadowTy, sendQTy, prfMkStTy,
          .prod (.prod prfMkStTy sendQTy) idealShadowTy])
        (Γ₂ := [sendQTy, prfMkStTy, .prod (.prod prfMkStTy sendQTy) idealShadowTy])
        (Γ₃ := [idealShadowTy, sendQTy, prfMkStTy, .prod (.prod prfMkStTy sendQTy) idealShadowTy])
        (Δ := [prfMkCoreTy, .nat, idealShadowTy, sendQTy, prfMkStTy,
          .prod (.prod prfMkStTy sendQTy) idealShadowTy])
        S K_on K_ro opk .zero .zero .zero)
      (.cons core0 (.cons bud0 (.cons sh0 (.cons x0 (.cons s0 (.cons top0 .nil))))))
      (fun ps => MkPreOK q ps.1 ∧ CkShadowInv ps.2) := by
  have hNone : MkPreOK q (.inl (aNone.eval .nil, core0)) ∧ CkShadowInv sh0 := ⟨⟨trivial, hFhst⟩, hSh⟩
  unfold authMkSendPreKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.authMkSendPreKB
  refine legWP_letas core0.1 rfl <| legWP_letas core0.2.1 rfl <| legWP_letas core0.2.2.1 rfl <|
    legWP_letas core0.2.2.2 rfl <| legWP_letU (fun _ => ?_)
  refine legWP_letas (Sum.inl (aNone.eval .nil, core0)) (by simp [aNone, Expr.eval, Env.get]) <|
    legWP_ite (fun _ => hNone) fun _ =>
    legWP_letas core0.2.2.2.1 (by simp [Env.get]) <|
    legWP_letas core0.2.2.2.1.1 (by simp [Env.get]) <|
    legWP_ite (fun _ => hNone) fun _ =>
    legWP_letas x0.2.2.1 (by simp [Expr.eval, Env.get]) <|
    legWP_letas x0.2.2.2.1 (by simp [Expr.eval, Env.get]) <|
    legWP_letas x0.2.2.2.2 (by simp [Expr.eval, Env.get]) <|
    legWP_letU fun _ => legWP_ite (fun _ => hNone) fun hneLen => ?_
  have hmEq : x0.2.2.2.1.length = x0.2.2.2.2.length := by simpa [Expr.eval, Env.get, beq_iff_eq] using hneLen
  refine legWP_ite (fun _ => hNone) fun _ => legWP_caseOptV (fun _ => hNone) fun uPair huf => ?_
  have huOK := hFhst.prin_ok uPair (List.mem_of_mem_take (List.mem_of_find?_eq_some huf))
  refine legWP_letas uPair.2 rfl <| legWP_bindV_triv _ fun _ => legWP_letU fun _ =>
    legWP_ite (fun _ => hNone) fun _ => legWP_letE fun msgPlain hmp => ?_
  have hmpEq : msgPlain.length = x0.2.2.2.1.length := by
    rw [hmp]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; split_ifs <;> omega
  refine legWP_bindV_triv _ fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_sample fun ekASk _ => legWP_sample fun _ _ => legWP_sample fun ephASk _ =>
    legWP_sample fun spqrCoins hSpqr => legWP_bindV_triv _ fun _ =>
    legWP_query (.sigVerify 33) fun _ _ => legWP_query (.sigVerify 1569) fun _ _ =>
    legWP_ite (fun _ => hNone) fun _ => legWP_query .kemEncaps fun _ henc =>
    legWP_caseOptV (fun _ => hNone) fun sc hsc0 => ?_
  have hsc := honest_kemEncaps henc hsc0
  refine legWP_letas sc.1 rfl <| legWP_letas sc.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    legWP_query .x25519Base fun ekAPk hek => legWP_query .x25519Base fun ephAPk heph => ?_
  have hek32 := (honest_x25519Base hek).le; have heph32 := (honest_x25519Base heph).le
  refine legWP_bindV_triv _ fun _ => legWP_letU fun _ => legWP_letU fun _ =>
    legWP_letas (ekASk, (ekAPk, (sc.1, (sc.2, (ephASk, ephAPk))))) (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    legWP_ite (fun _ => ?_) (fun _ => ?_)
  · refine legWP_sample fun drKey hdk => legWP_sample fun rk1 hrk1 => ?_
    have hdkB := drKey32_to_bytes32 hdk
    refine legWP_query (.spqrInitSend 32 _) fun _ hsp => legWP_caseOptV (fun _ => hNone) fun sp hsp0 => ?_
    have hpq := honest_spqrInitSend hsp hdk.2.2.le hSpqr.le hsp0
    refine legWP_letas sp.2.1 rfl <| legWP_letas sp.2.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
      legWP_letU fun _ => legWP_letU fun _ => legWP_letE fun fhst' hfhst' => ?_
    have hFhst' : CkFhstInv fhst' := by
      rw [hfhst']; simpa only [ahsfUpdSlots, ahsfHybrid, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hFhst
    refine legWP_ite (fun _ => ?_) (fun _ => legWP_ite (fun _ => ?_) (fun _ => ?_))
    · exact legWP_sample fun ck11 hck11 =>
        ⟨⟨hFhst', hq, hmEq, hmpEq, huOK.2.1, hek32, hsc.2.le, heph32, hpq, hdkB, hrk1.le, hck11.le⟩,
         by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hSh⟩
    · exact legWP_sample fun ck11 hck11 => legWP_sample fun _ _ =>
        legWP_finishAuthSendMkHC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q
          (by simpa only [eval_v_step, eval_v_refl, Env.get] using hFhst') (by simpa only [eval_v_step, eval_v_refl, Env.get] using hSh)
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hq) (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hmEq)
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hmpEq) (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using huOK.2.1)
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hek32) (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hsc.2.le)
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using heph32) (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hpq)
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hdkB) (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hrk1.le)
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hck11.le)
          fun res hres => ⟨⟨hres.1, hres.2.1⟩, hres.2.2⟩
    · exact legWP_sample fun _ _ => legWP_sample fun ck11 hck11 =>
        legWP_query (.deriveMsgKeys 32) fun _ _ =>
          legWP_finishAuthSendMkHC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q
            (by simpa only [eval_v_step, eval_v_refl, Env.get] using hFhst') (by simpa only [eval_v_step, eval_v_refl, Env.get] using hSh)
            (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hq) (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hmEq)
            (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hmpEq) (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using huOK.2.1)
            (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hek32) (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hsc.2.le)
            (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using heph32) (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hpq)
            (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hdkB) (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hrk1.le)
            (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hck11.le)
            fun res hres => ⟨⟨hres.1, hres.2.1⟩, hres.2.2⟩
  · refine legWP_query .x25519 fun _ _ => legWP_query .x25519 fun _ _ =>
      legWP_query .x25519 fun _ _ => legWP_bindV_triv _ fun _ => legWP_letU fun _ => ?_
    refine legWP_hkdfRoC_bytes (by simpa only [eval_v_step, eval_v_refl, Env.get] using hFhst.ro_ok) fun drOut ⟨hdkB, hroC'⟩ => ?_
    refine legWP_letas drOut.1 rfl <| legWP_letas drOut.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
      legWP_query .x25519 fun _ _ => ?_
    refine legWP_rootRoC_bytes (by simpa only [eval_v_step, eval_v_refl, Env.get] using hFhst.root_ok) fun rkOut ⟨hrk1, hrtC'⟩ => ?_
    refine legWP_letas rkOut.1.1 rfl <| legWP_letas rkOut.1.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
      legWP_letas rkOut.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
      legWP_query .chainKdfSeed fun _ _ => legWP_query .chainKdfNext fun ck11 hck11 =>
      legWP_query (.spqrInitSend 32 _) fun _ hsp => legWP_caseOptV (fun _ => hNone) fun sp hsp0 => ?_
    have hpq := honest_spqrInitSend hsp hdkB.2.2 hSpqr.le hsp0
    refine legWP_letas sp.2.1 rfl <| legWP_letas sp.2.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
      legWP_query (.deriveMsgKeys 32) fun _ _ => legWP_letU fun _ =>
      legWP_query (.aeadEnc 8318 _ _) fun aeadCt hct => ?_
    have hctLe : aeadCt.length ≤ x0.2.2.2.1.length + 24 := by
      have hc0 := honest_aeadEnc hct; simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get, hmpEq] using hc0
    apply legWP_finishAuthHybridSendHC _ _ _ _ q
    · simp only [eval_v_step, eval_v_refl, Env.get]; exact hFhst
    · simp only [eval_v_step, eval_v_refl, Env.get]; exact hSh
    · dsimp only [Expr.eval]
      simp only [eval_v_step, eval_v_refl, Env.get]
      exact ⟨hq, hmEq, huOK.2.1, hek32, hsc.2.le, heph32, hpq, hctLe, hdkB, hrk1,
        (honest_chainKdfNext hck11).le, hroC', hrtC'⟩
    · exact fun out h => legWP_ret_sendPre _ _ _ _ _ q out h

private theorem eval_eCaseOpt_v_zero_none {Γ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (ρ : Env Γ) (kn : Expr pqxdhOps (.opt τ₁ :: Γ) τ₂)
    (ks : Var (τ₁ :: .opt τ₁ :: Γ) τ₁ → Expr pqxdhOps (τ₁ :: .opt τ₁ :: Γ) τ₂) :
    (eCaseOpt (v (.zero : Var (.opt τ₁ :: Γ) (.opt τ₁))) kn ks).eval (.cons (t := .opt τ₁) none ρ) =
      kn.eval (.cons (t := .opt τ₁) none ρ) := rfl

private theorem eval_pair3_snd2 {Γ : List (Ty pqSig)} {τ₁ τ₂ τ₃ : Ty pqSig}
    (e1 : Expr pqxdhOps Γ τ₁) (e2 : Expr pqxdhOps Γ τ₂) (e3 : Expr pqxdhOps Γ τ₃) (ρ : Env Γ) :
    ((Expr.pair e1 (.pair e2 e3)).eval ρ).2.2 = e3.eval ρ := rfl

private theorem eval_pkmAeadCt {Γ : List (Ty pqSig)}
    (m : Expr pqxdhOps Γ preKeyMsgTy) (ρ : Env Γ) :
    (pkmAeadCt m).eval ρ = (m.eval ρ).2.2.2 := rfl

private theorem respFit_aRecvUnfresh {S : Setup} (q : AuthQuery S) (msg0 : PreKeyMsg)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    {dk' : drKeyTy.denote} {rk' ck' pt' : Bytes}
    (hkem : msg0.hdr.kemCt.length = kyberCtLen) (hdk' : DrKeyBytes32 dk')
    (hrk' : rk'.length ≤ 32) (hck' : ck'.length ≤ 32) (hpt' : pt'.length ≤ msg0.aeadCt.length) :
    RespFit q ((aRecvUnfresh (.var .zero) (.var (.succ .zero))
        (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))).eval
        (.cons dk' (.cons rk' (.cons ck' (.cons pt' .nil))))) := by
  dsimp only [RespFit, aRecvUnfresh, authRdec, RespFitR, Expr.eval, Env.get]
  rcases hq with ⟨u, j, o, rfl⟩ | ⟨u, j, l, rfl⟩ <;>
    exact ⟨hkem, hdk'.1, hdk'.2.1, hdk'.2.2, hrk', hck', hpt'⟩

private theorem eval_eCaseOpt_some6 {Γ : List (Ty pqSig)} {τ₁ α₁ α₂ α₃ α₅ α₆ : Ty pqSig}
    (x : τ₁.denote) (ρ : Env Γ)
    (e1 : Expr pqxdhOps (τ₁ :: .opt τ₁ :: Γ) α₁) (e2 : Expr pqxdhOps (τ₁ :: .opt τ₁ :: Γ) α₂)
    (e3 : Expr pqxdhOps (τ₁ :: .opt τ₁ :: Γ) α₃) (e5 : Expr pqxdhOps (τ₁ :: .opt τ₁ :: Γ) α₅)
    (e6 : Expr pqxdhOps (τ₁ :: .opt τ₁ :: Γ) α₆)
    {y1 : α₁.denote} {y2 : α₂.denote} {y3 : α₃.denote} {y4 : τ₁.denote}
    {y5 : α₅.denote} {y6 : α₆.denote}
    (h : (eCaseOpt (v (.zero : Var (.opt τ₁ :: Γ) (.opt τ₁))) .none fun pt =>
      .some (.pair e1 (.pair e2 (.pair e3 (.pair (v pt) (.pair e5 e6)))))).eval
        (.cons (t := .opt τ₁) (some x) ρ) = some (y1, y2, y3, y4, y5, y6)) :
    e1.eval (.cons x (.cons (t := .opt τ₁) (some x) ρ)) = y1 ∧
    e2.eval (.cons x (.cons (t := .opt τ₁) (some x) ρ)) = y2 ∧
    e3.eval (.cons x (.cons (t := .opt τ₁) (some x) ρ)) = y3 ∧
    x = y4 ∧
    e5.eval (.cons x (.cons (t := .opt τ₁) (some x) ρ)) = y5 ∧
    e6.eval (.cons x (.cons (t := .opt τ₁) (some x) ρ)) = y6 := by
  have h0 : some (e1.eval (.cons x (.cons (t := .opt τ₁) (some x) ρ)),
      e2.eval (.cons x (.cons (t := .opt τ₁) (some x) ρ)),
      e3.eval (.cons x (.cons (t := .opt τ₁) (some x) ρ)), x,
      e5.eval (.cons x (.cons (t := .opt τ₁) (some x) ρ)),
      e6.eval (.cons x (.cons (t := .opt τ₁) (some x) ρ))) =
      some (y1, y2, y3, y4, y5, y6) := h
  obtain ⟨h1, h0⟩ := Prod.mk.inj (Option.some.inj h0)
  obtain ⟨h2, h0⟩ := Prod.mk.inj h0
  obtain ⟨h3, h0⟩ := Prod.mk.inj h0
  obtain ⟨h4, h0⟩ := Prod.mk.inj h0
  obtain ⟨h5, h6⟩ := Prod.mk.inj h0
  exact ⟨h1, h2, h3, h4, h5, h6⟩

set_option linter.unusedSimpArgs false in
private theorem legWP_authMkRecvPreKB {S : Setup} {K_on K_ro : ℕ} {opk : Bool}
    {core0 : prfMkCoreTy.denote} {bud0 : ℕ} {x0 : recvQTy.denote} {sh0 : idealShadowTy.denote}
    {s0 : prfMkStTy.denote}
    {top0 : (Ty.prod (.prod prfMkStTy recvQTy) idealShadowTy).denote}
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hFhst : CkFhstInv core0.2.2.2) (hSh : CkShadowInv sh0) :
    LegWPH (authMkRecvPreKB
        (Γ₁ := [prfMkCoreTy, .nat, idealShadowTy, recvQTy, prfMkStTy,
          .prod (.prod prfMkStTy recvQTy) idealShadowTy])
        (Γ₂ := [recvQTy, prfMkStTy, .prod (.prod prfMkStTy recvQTy) idealShadowTy])
        (Γ₃ := [idealShadowTy, recvQTy, prfMkStTy, .prod (.prod prfMkStTy recvQTy) idealShadowTy])
        (Δ := [prfMkCoreTy, .nat, idealShadowTy, recvQTy, prfMkStTy,
          .prod (.prod prfMkStTy recvQTy) idealShadowTy])
        S K_on K_ro opk .zero .zero .zero)
      (.cons core0 (.cons bud0 (.cons sh0 (.cons x0 (.cons s0 (.cons top0 .nil))))))
      (MkPreOK q) := by
  unfold authMkRecvPreKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.authMkRecvPreKB
  refine legWP_letas core0.1 rfl <| legWP_letas core0.2.1 rfl <| legWP_letas core0.2.2.1 rfl <|
    legWP_letas core0.2.2.2 rfl <| legWP_letU fun _ =>
    legWP_letas core0.2.2.2.1 (by simp [Env.get]) <|
    legWP_letU fun _ => legWP_letU fun _ =>
    legWP_letas (preKeyMsgV msg0) (by simpa [Expr.eval, Env.get] using hMsg) <|
    legWP_letU fun _ =>
    legWP_prepareAuthHybridRecvHC opk _ _ _ _ msg0 (by simpa [Env.get] using hMsg)
      (by simpa [Env.get] using hFhst) (by simpa [Env.get] using hSh)
      (legWP_caseOptV (fun _ => ⟨trivial, hFhst⟩)
        fun _ h => by cases h) ?_
  rintro prep0 ⟨hkem, hBase, hMatched, hTag⟩
  refine legWP_caseOptV (fun h => by cases h) fun prep hprep => ?_; cases Option.some.inj hprep
  refine legWP_letas prep0.2.2.2.2.2.2.2.2.1.1 rfl <| legWP_letas prep0.2.2.2.2.2.2.2.2.2 rfl <|
    legWP_letU fun _ => legWP_ite (fun _ => ?_) (fun _ => ?_)
  · refine legWP_caseOptV (fun _ => ?_) (fun s hm => ?_)
    · refine legWP_sample fun drKey hdk => legWP_sample fun rk1 hrk1 => ?_
      have hdkB := drKey32_to_bytes32 hdk
      refine legWP_query (.spqrInitRecv 32 _) fun _ _ => legWP_caseOptV
        (fun _ => legWP_recvFinishTagRunC _ .none _ q (by simpa [Env.get] using hTag)
          (fun _ _ _ _ _ _ h => by cases h)
          fun out h => legWP_ret_recvPre _ _ _ _ _ _ _ q out h)
        fun _ _ => legWP_letU fun _ => legWP_letU fun _ =>
          legWP_finishRecvUnmatchedMkPreC _ _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hkem
            (by simpa [Expr.eval, Env.get] using hdkB) (by simpa [Expr.eval, Env.get] using hrk1.le)
            (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
    · simp only [parMatchedSess?, eval_v_step, eval_v_refl, Env.get] at hm
      have hsOK := hMatched s hm
      refine legWP_ite (fun _ => ?_) (fun _ => ?_)
      · refine legWP_query (.spqrInitRecv 32 _) fun _ _ => legWP_caseOptV
          (fun _ => legWP_recvFinishTagRunC _ .none _ q (by simpa [Env.get] using hTag)
            (fun _ _ _ _ _ _ h => by cases h)
            fun out h => legWP_ret_recvPre _ _ _ _ _ _ _ q out h)
          fun _ _ => legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ =>
            legWP_ite (fun _ => ?_) (fun _ => ?_)
        · refine legWP_ite (fun _ => ?_) (fun _ => ?_)
          · exact legWP_finishAuthRecvMkC _ _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hkem
              (by simpa [eval_iasDrKey, Env.get] using hsOK.1)
              (by simpa [eval_iasRk1, Env.get] using hsOK.2.1)
              (by simpa [eval_iasCk1_1, Env.get] using hsOK.2.2)
              (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
              fun res hres => legWP_ret_recvUpd _ _ _ _ _ q res hres
          · refine legWP_caseOptV (fun _ => ?_) (fun _ _ => ?_)
            · exact ⟨msg0, by simp [Expr.eval, Env.get], hq, hkem,
                by simpa [eval_iasDrKey, Expr.eval, Env.get] using hsOK.1,
                by simpa [eval_iasRk1, Expr.eval, Env.get] using hsOK.2.1,
                by simpa [eval_iasCk1_1, Expr.eval, Env.get] using hsOK.2.2,
                by simpa [Expr.eval, Env.get] using hBase,
                by simpa [Expr.eval, Env.get] using hTag⟩
            · exact legWP_finishAuthRecvMkC _ _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hkem
                (by simpa [eval_iasDrKey, Env.get] using hsOK.1)
                (by simpa [eval_iasRk1, Env.get] using hsOK.2.1)
                (by simpa [eval_iasCk1_1, Env.get] using hsOK.2.2)
                (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
                fun res hres => legWP_ret_recvUpd _ _ _ _ _ q res hres
        · refine legWP_ite (fun _ => ?_) (fun _ => ?_)
          · refine legWP_ite (fun _ => ?_) (fun _ => ?_)
            · exact legWP_finishAuthRecvMkC _ _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hkem
                (by simpa [eval_iasDrKey, Env.get] using hsOK.1)
                (by simpa [eval_iasRk1, Env.get] using hsOK.2.1)
                (by simpa [eval_iasCk1_1, Env.get] using hsOK.2.2)
                (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
                fun res hres => legWP_ret_recvUpd _ _ _ _ _ q res hres
            · refine legWP_caseOptV (fun _ => ?_) (fun _ _ => ?_)
              · exact legWP_sample fun _ _ => legWP_letU fun _ =>
                  legWP_finishAuthRecvMkC _ _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hkem
                    (by simpa [eval_iasDrKey, Env.get] using hsOK.1)
                    (by simpa [eval_iasRk1, Env.get] using hsOK.2.1)
                    (by simpa [eval_iasCk1_1, Env.get] using hsOK.2.2)
                    (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
                    fun res hres => legWP_ret_recvUpd _ _ _ _ _ q res hres
              · exact legWP_finishAuthRecvMkC _ _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hkem
                  (by simpa [eval_iasDrKey, Env.get] using hsOK.1)
                  (by simpa [eval_iasRk1, Env.get] using hsOK.2.1)
                  (by simpa [eval_iasCk1_1, Env.get] using hsOK.2.2)
                  (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
                  fun res hres => legWP_ret_recvUpd _ _ _ _ _ q res hres
          · exact legWP_query (.deriveMsgKeys 32) fun _ _ =>
              legWP_finishAuthRecvMkC _ _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hkem
                (by simpa [eval_iasDrKey, Env.get] using hsOK.1)
                (by simpa [eval_iasRk1, Env.get] using hsOK.2.1)
                (by simpa [eval_iasCk1_1, Env.get] using hsOK.2.2)
                (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
                fun res hres => legWP_ret_recvUpd _ _ _ _ _ q res hres
      · refine legWP_sample fun rk1 hrk1 => legWP_query (.spqrInitRecv 32 _) fun _ _ => legWP_caseOptV
          (fun _ => legWP_recvFinishTagRunC _ .none _ q (by simpa [Env.get] using hTag)
            (fun _ _ _ _ _ _ h => by cases h)
            (fun out h => legWP_ret_recvPre _ _ _ _ _ _ _ q out h))
          fun _ _ => legWP_letU fun _ => legWP_letU fun _ =>
            legWP_finishRecvUnmatchedMkPreC _ _ _ _ _ _ _ _ _ q msg0 (by simp [Env.get]) hq hkem
              (by simpa [eval_iasDrKey, Env.get] using hsOK.1)
              (by simpa [Expr.eval, Env.get] using hrk1.le)
              (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
  · refine legWP_hkdfRoC_bytes (by simpa [Env.get] using hBase.ro_ok) fun drOut ⟨hdkB, hroC'⟩ => ?_
    refine legWP_letas drOut.1 rfl <| legWP_letas drOut.2 (by simp [Expr.eval, Env.get]) <|
      legWP_rootRoC_bytes (by simpa [Env.get] using hBase.root_ok) fun rkOut ⟨hrk1, hrtC'⟩ => ?_
    refine legWP_letas rkOut.1.1 rfl <| legWP_letas rkOut.1.2 (by simp [Expr.eval, Env.get]) <|
      legWP_letas rkOut.2 (by simp [Expr.eval, Env.get]) <|
      legWP_query .chainKdfSeed fun _ _ => legWP_query .chainKdfNext fun ck11 hck11 =>
      legWP_query (.spqrInitRecv 32 _) fun _ _ => legWP_caseOptV (fun _ => ?_) (fun _ _ => ?_)
    · apply legWP_recvFinishTagRunC _ .none _ q
      · simp only [eval_v_step, eval_v_refl, Env.get]; exact hTag
      · intro _ _ _ _ _ _ h; cases h
      · exact fun out h => legWP_ret_recvPre _ _ _ _ _ _ _ q out h
    · refine legWP_query (.deriveMsgKeys 32) fun _ _ => legWP_letU fun _ =>
        legWP_query (.aeadDec 8318 _ _) fun pt? hdec => legWP_letE fun resV hresV => ?_
      apply legWP_recvFinishTagRunC _ _ _ q
      · simp only [eval_v_step, eval_v_refl, Env.get]; exact hTag
      · intro dk' rk' ck' pt' ro' rt' hsome
        simp only [eval_v_refl, Env.get] at hsome; rw [hresV] at hsome
        cases pt? with
        | none =>
            rw [eval_eCaseOpt_v_zero_none] at hsome
            nomatch hsome
        | some pt =>
            have hpt : pt.length ≤ msg0.aeadCt.length := by
              have h0 := honest_aeadDec hdec rfl
              rw [eval_pair3_snd2, eval_pkmAeadCt] at h0
              simpa only [eval_v_step, eval_v_refl, Env.get, preKeyMsgV] using h0
            obtain ⟨hdkE, hrkE, hckE, hptE, hroE, hrtE⟩ := eval_eCaseOpt_some6 pt _ _ _ _ _ _ hsome
            have hdk' : DrKeyBytes32 dk' := by
              rw [← hdkE]; simpa only [eval_v_step, eval_v_refl, Env.get] using hdkB
            have hrk' : rk'.length ≤ 32 := by
              rw [← hrkE]; simpa only [eval_v_step, eval_v_refl, Env.get] using hrk1
            have hck' : ck'.length ≤ 32 := by
              rw [← hckE]; simpa only [eval_v_step, eval_v_refl, Env.get] using (honest_chainKdfNext hck11).le
            have hpt' : pt'.length ≤ msg0.aeadCt.length := hptE ▸ hpt
            exact ⟨respFit_aRecvUnfresh q msg0 hq hkem hdk' hrk' hck' hpt',
              by rw [← hroE]; simpa only [eval_v_step, eval_v_refl, Env.get] using hroC',
              by rw [← hrtE]; simpa only [eval_v_step, eval_v_refl, Env.get] using hrtC'⟩
      · exact fun out hout => legWP_ret_recvPre _ _ _ _ _ _ _ q out hout

end OnlinePreArms

/-! ## §2. `GsuppOK` Arm Combinators, Base/RO Arms, & `mkHonestSt_init` / `mkHonestSt_step` -/
section ArmDispatchAndStep

private def GsuppOK {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) (A : AnsPred I)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ)
    (P : t.denote → Prop) : Prop :=
  ∀ y ∈ gsupp I A (wireEval c ρ), P y

private theorem GsuppOK.run {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t} {ρ : Env Γ}
    {P : t.denote → Prop} (h : GsuppOK I A c ρ P) {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval c ρ)) : P y := h y hy

private theorem GsuppOK.ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ t} {ρ : Env Γ}
    {P : t.denote → Prop} (h : P (e.eval ρ)) : GsuppOK I A (.ret e) ρ P :=
  fun _ hy => (mem_gsupp_pure hy).symm ▸ h

private theorem GsuppOK.bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ a}
    {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {R : a.denote → Prop} {P : b.denote → Prop}
    (hc : GsuppOK I A c ρ R) (hk : ∀ x, R x → GsuppOK I A k (.cons x ρ) P) :
    GsuppOK I A (.bind c k) ρ P :=
  fun y hy => let ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; hk x (hc x hx) y hyk

private theorem GsuppOK.letC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ a}
    {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hk : GsuppOK I A k (.cons (e.eval ρ) ρ) P) : GsuppOK I A (.bind (.ret e) k) ρ P :=
  GsuppOK.bind (GsuppOK.ret rfl) (fun _ hx => hx.symm ▸ hk)

private theorem GsuppOK.ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {b : Expr pqAtomicOps Γ .bool}
    {c d : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (ht : b.eval ρ = true → GsuppOK I A c ρ P) (hf : b.eval ρ = false → GsuppOK I A d ρ P) :
    GsuppOK I A (.ite b c d) ρ P := fun y hy => by
  cases hb : b.eval ρ <;>
    [exact hf hb y (by simpa only [wireEval, hb, Bool.false_eq_true, ↓reduceIte] using hy);
     exact ht hb y (by simpa only [wireEval, hb, ↓reduceIte] using hy)]

private theorem GsuppOK.shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {R : (Ty.prod r σR).denote → Prop} {P : (Ty.prod r (Ty.prod σR sh)).denote → Prop}
    (harm : GsuppOK I A arm (.cons xv (.cons p.1 ρ)) R) (hP : ∀ out, R out → P (out.1, (out.2, p.2))) :
    GsuppOK I A (shadowArmC (sh := sh) arm) (.cons xv (.cons p ρ)) P :=
  gsupp_shadowArmC (P := fun x y z => P (x, (y, z))) A (fun out hout => hP out (harm out hout))

private theorem GsuppOK.shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {R₀ : (Ty.prod t sh).denote → Prop} {P : (Ty.prod r (Ty.prod σR sh)).denote → Prop}
    (hpre : GsuppOK I A pre (.cons xv (.cons p.1 (.cons p.2 ρ))) R₀)
    (hpost : ∀ out, R₀ out → GsuppOK I A post (.cons out.1 (.cons xv (.cons p.1 ρ)))
      (fun res => P (res.1, (res.2, out.2)))) :
    GsuppOK I A (shadowBindC pre post) (.cons xv (.cons p ρ)) P :=
  gsupp_shadowBindC (P := fun x y z => P (x, (y, z))) A
    (fun out hout res hres => hpost out (hpre out hout) res hres)

private theorem mem_gsupp_liftPrfMk1 {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {y : (embedTy r).denote}
    (hy : y ∈ gsupp pqPrfMkIface HonestMkAns (wireEval (liftPrfMk1 c e) ρ)) :
    y ∈ gsupp pqPrfMkIface HonestMkAns (wireEval (mapComp tlPrfMk c) (.cons (e.eval ρ) .nil)) := by
  dsimp only [liftPrfMk1, wireEval] at hy
  obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
  have hxeq := mem_gsupp_pure hx; subst hxeq
  have hren := wireEval_rename (mapComp tlPrfMk c) (dropShadow0 (a := embedTy a) (Γ := Γ))
    (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ) (fun {_} v => match v with | .zero => rfl)
  exact hren ▸ hy'

private theorem GsuppOK.liftPrfMk1 {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {P : r.denote → Prop}
    (h : MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) c (.cons (projVal a (e.eval ρ)) .nil) P) :
    GsuppOK pqPrfMkIface HonestMkAns (liftPrfMk1 c e) ρ (fun y => P (projVal r y)) := by
  have hs := (mkLegWP_sound HonestMkAns (fun _ _ => True) c (.cons (projVal a (e.eval ρ)) .nil) P h).2
  have hEnv : embedEnv (.cons (projVal a (e.eval ρ)) .nil) = .cons (e.eval ρ) .nil := by
    simp only [embedEnv, embedVal_projVal]
  rw [hEnv] at hs
  exact fun y hy => hs y (mem_gsupp_liftPrfMk1 c e ρ hy)

private theorem eval_liftExpr1 {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ = embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  dsimp only [liftExpr1, Expr.eval]; rw [exprRename_eval (mapExpr e) _ (.cons (argE.eval ρ) .nil) _
    (fun {_} wv => match wv with | .zero => rfl | .succ w => nomatch w),
    ← show embedEnv (.cons (projVal a (argE.eval ρ)) .nil) = .cons (argE.eval ρ) .nil from
      congrArg (Env.cons · .nil) (embedVal_projVal a (argE.eval ρ)), mapExpr_eval]

private theorem eval_liftExpr2 {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c) (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  dsimp only [liftExpr2, Expr.eval]; rw [exprRename_eval arg0 Var.succ ρ _ (fun {_} _ => rfl),
    exprRename_eval (mapExpr e) _ (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil)) _
      (fun {_} wv => match wv with | .zero => rfl | .succ .zero => rfl | .succ (.succ w) => nomatch w),
    ← show embedEnv (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil)) =
        .cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil) from
      congrArg₂ Env.cons (embedVal_projVal a _) (congrArg (Env.cons · .nil) (embedVal_projVal b _)), mapExpr_eval]

private theorem embedVal_roList (l : (Ty.list (.prod (B 192) drKeyTy)).denote) :
    embedVal (.list (.prod (B 192) drKeyTy)) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem projVal_roList (l : (embedTy (.list (.prod (B 192) drKeyTy))).denote) :
    projVal (.list (.prod (B 192) drKeyTy)) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem embedVal_rtList (l : (Ty.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))).denote) :
    embedVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem projVal_rtList (l : (embedTy (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32))))).denote) :
    projVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih

private theorem eval_fixedRoCacheE {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy)) (ρ : Env Γ) :
    (fixedRoCacheE fhstE).eval ρ = roListV (projVal authHybridStateFixedTy (fhstE.eval ρ)).1.1 := by
  unfold fixedRoCacheE; rw [eval_liftExpr1]; exact embedVal_roList _
private theorem eval_fixedRootRoCacheE {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy)) (ρ : Env Γ) :
    (fixedRootRoCacheE fhstE).eval ρ = rootListV (projVal authHybridStateFixedTy (fhstE.eval ρ)).1.1 := by
  unfold fixedRootRoCacheE; rw [eval_liftExpr1]; exact embedVal_rtList _

private theorem ckFhstInv_fhstSetBase {Γ : List (Ty pqSig)}
    (fhst : Expr pqxdhOps Γ authHybridStateFixedTy) (base' : Expr pqxdhOps Γ authStateTy)
    (ρ : Env Γ) (hb : CkBaseInv (base'.eval ρ)) : CkFhstInv ((fhstSetBase fhst base').eval ρ) := hb

private theorem ckFhstInv_fixedSetRo {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy))
    (roE : Expr pqAtomicOps Γ (embedTy (.list (.prod (B 192) drKeyTy)))) (ρ : Env Γ)
    (hF : CkFhstInv (projVal authHybridStateFixedTy (fhstE.eval ρ)))
    (hRo : ∀ kv ∈ roE.eval ρ, DrKeyBytes32 kv.2) :
    CkFhstInv (projVal authHybridStateFixedTy ((fixedSetRoCacheE fhstE roE).eval ρ)) := by
  unfold fixedSetRoCacheE; dsimp only; rw [eval_liftExpr2, projVal_embedVal, projVal_roList]
  exact ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [eval_asPrincipals, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.prin_ok)
    (by simpa [eval_asSpkBundles, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.spk_ok)
    (by simpa [eval_asOpkEntries, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.opk_ok)
    (by simpa [Expr.eval, Env.get] using hRo)
    (by simpa [eval_asRootRoCache, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.root_ok))

private theorem ckFhstInv_fixedSetRootRo {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy))
    (rtE : Expr pqAtomicOps Γ (embedTy (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))))) (ρ : Env Γ)
    (hF : CkFhstInv (projVal authHybridStateFixedTy (fhstE.eval ρ)))
    (hRt : ∀ kv ∈ rtE.eval ρ, Pair32Bytes32 kv.2) :
    CkFhstInv (projVal authHybridStateFixedTy ((fixedSetRootRoCacheE fhstE rtE).eval ρ)) := by
  unfold fixedSetRootRoCacheE; dsimp only; rw [eval_liftExpr2, projVal_embedVal, projVal_rtList]
  exact ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [eval_asPrincipals, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.prin_ok)
    (by simpa [eval_asSpkBundles, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.spk_ok)
    (by simpa [eval_asOpkEntries, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.opk_ok)
    (by simpa [eval_asRoCache, ahsBase, ahsfHybrid, Expr.eval, Env.get] using hF.ro_ok)
    (by simpa [Expr.eval, Env.get] using hRt))

private theorem GsuppOK.roStep (cap : ℕ) {L m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    {rtT : roRootAvlTy.denote} (rtTbl : RoRootAvlInv L m hBnd rtT) (ht : RoAvlInv L m hBnd (tblE.eval ρ))
    (hSec : (secE.eval ρ).length ≤ L) :
    GsuppOK aiPrfMk.toIface HonestMkAns (roShadowStepC aiPrfMk cap roListE tblE secE) ρ
      (fun out => DrKeyBytes32 out.1 ∧ (∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' (out.2.2, rtT)) ∧
        ∀ kv ∈ out.2.1, kv ∈ roListE.eval ρ ∨ (kv.1 = secE.eval ρ ∧ DrKeyBytes32 kv.2)) :=
  fun _ hout => let ⟨h1, h2, h3⟩ := roShadowStepC_preserves aiPrfMk HonestMkAns cap roListE tblE secE ρ rfl ht hSec hout
    ⟨h1, ⟨L, m + 1, _, h2, rtTbl.mono le_rfl (Nat.le_succ m) (by omega)⟩, h3⟩

private theorem GsuppOK.roRootStep (cap : ℕ) {L m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    {roT : roAvlTy.denote} (roTbl : RoAvlInv L m hBnd roT) (ht : RoRootAvlInv L m hBnd (tblE.eval ρ))
    (hInp : (inpE.eval ρ).1.length ≤ L ∧ (inpE.eval ρ).2.length ≤ L) :
    GsuppOK aiPrfMk.toIface HonestMkAns (roRootShadowStepC aiPrfMk cap rootListE tblE inpE) ρ
      (fun out => Pair32Bytes32 out.1 ∧ (∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' (roT, out.2.2)) ∧
        ∀ kv ∈ out.2.1, kv ∈ rootListE.eval ρ ∨ (kv.1 = inpE.eval ρ ∧ Pair32Bytes32 kv.2)) :=
  fun _ hout => let ⟨h1, h2, h3⟩ := roRootShadowStepC_preserves aiPrfMk HonestMkAns cap rootListE tblE inpE ρ rfl ht hInp hout
    ⟨h1, ⟨L, m + 1, _, roTbl.mono le_rfl (Nat.le_succ m) (by omega), h2⟩, h3⟩

private noncomputable def dispEvalAux {S : Setup} {σ out : Ty pqAtomicSig}
    (q : (authCodec S).Q.denote) (ρ : Env [σ, (authCodec S).Q])
    (a0 a1 : Comp pqAtomicOps pqPrfMkIface (.nat :: [σ, (authCodec S).Q]) out)
    (a2 : Comp pqAtomicOps pqPrfMkIface (.prod .nat .nat :: [σ, (authCodec S).Q]) out)
    (a3 : Comp pqAtomicOps pqPrfMkIface (.prod .nat (.prod .nat .nat) :: [σ, (authCodec S).Q]) out)
    (a4 a5 : Comp pqAtomicOps pqPrfMkIface (authSendQAtomicTy :: [σ, (authCodec S).Q]) out)
    (a6 a7 : Comp pqAtomicOps pqPrfMkIface (authRecvQAtomicTy :: [σ, (authCodec S).Q]) out)
    (a8 : Comp pqAtomicOps pqPrfMkIface (PB 192 :: [σ, (authCodec S).Q]) out)
    (a9 : Comp pqAtomicOps pqPrfMkIface (.prod (PB 32) (PB 32) :: [σ, (authCodec S).Q]) out)
    (a10 : Comp pqAtomicOps pqPrfMkIface (.unit :: [σ, (authCodec S).Q]) out)
    (a11 : Comp pqAtomicOps pqPrfMkIface (PB 32 :: [σ, (authCodec S).Q]) out) :
    OracleComp (unifSpec + wireSpec pqPrfMkIface) out.denote :=
  match q with
  | .inl x => wireEval a0 (.cons x ρ) | .inr (.inl x) => wireEval a1 (.cons x ρ)
  | .inr (.inr (.inl x)) => wireEval a2 (.cons x ρ) | .inr (.inr (.inr (.inl x))) => wireEval a3 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inl x)))) => wireEval a4 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => wireEval a5 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => wireEval a6 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => wireEval a7 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => wireEval a8 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => wireEval a9 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) => wireEval a10 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) => wireEval a11 (.cons x ρ)

private theorem wireEval_dispAux {S : Setup} {σ out : Ty pqAtomicSig}
    (s : σ.denote) (q : (authCodec S).Q.denote) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :
    wireEval (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (.cons s (.cons q .nil)) =
    dispEvalAux q (.cons s (.cons q .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  dsimp only [dispatchAuthQ, dispEvalAux, wireEval, Expr.eval, Env.get]
  rcases q with x | x | x | x | x | x | x | x | x | x | x | x; · rfl
  all_goals dsimp only [wireEval, Expr.eval, Env.get, Expr.v0]
            exact wireEval_rename _ _ (.cons x (.cons s (.cons _ .nil))) _ (fun {_} wv => by cases wv <;> rfl)

private theorem dispEvalAux_qenc {S : Setup} {σ out : Ty pqAtomicSig}
    (t : AuthQuery S) (ρ : Env [σ, (authCodec S).Q]) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :
    dispEvalAux (out := out) ((authCodec S).qenc t) ρ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =
    match t with
    | .initPrin u => wireEval a0 (.cons u.val ρ) | .corruptIK u => wireEval a1 (.cons u.val ρ)
    | .genSPK u j => wireEval a2 (.cons (u.val, j.val) ρ) | .genOPK u j o => wireEval a3 (.cons (u.val, (j.val, o.val)) ρ)
    | .sendOPK u i bu m0 m1 => wireEval a4 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
    | .sendNoOPK u i bu m0 m1 => wireEval a5 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
    | .recvOPK u j o msg => wireEval a6 (.cons (embedVal recvQTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) ρ)
    | .recvNoOPK u j l msg => wireEval a7 (.cons (embedVal recvQTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) ρ)
    | .roQuery sec => wireEval a8 (.cons sec ρ) | .roRootQuery rk dh => wireEval a9 (.cons (rk, dh) ρ)
    | .revealDhSecrets => wireEval a10 (.cons () ρ) | .registerKey sk => wireEval a11 (.cons sk ρ) := by
  rw [authQenc_eq t]; cases t <;> rfl

private theorem GsuppOK.dispAuthQ {S : Setup} {σ out : Ty pqAtomicSig}
    (s : σ.denote) (t : AuthQuery S) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) {P : out.denote → Prop}
    (h0 : ∀ u, t = .initPrin u → GsuppOK pqPrfMkIface HonestMkAns a0 (.cons u.val (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h1 : ∀ u, t = .corruptIK u → GsuppOK pqPrfMkIface HonestMkAns a1 (.cons u.val (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h2 : ∀ u j, t = .genSPK u j → GsuppOK pqPrfMkIface HonestMkAns a2 (.cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h3 : ∀ u j o, t = .genOPK u j o → GsuppOK pqPrfMkIface HonestMkAns a3 (.cons (u.val, (j.val, o.val)) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h4 : ∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 → GsuppOK pqPrfMkIface HonestMkAns a4 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h5 : ∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 → GsuppOK pqPrfMkIface HonestMkAns a5 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h6 : ∀ u j o msg, t = .recvOPK u j o msg → GsuppOK pqPrfMkIface HonestMkAns a6 (.cons (embedVal recvQTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h7 : ∀ u j l msg, t = .recvNoOPK u j l msg → GsuppOK pqPrfMkIface HonestMkAns a7 (.cons (embedVal recvQTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h8 : ∀ sec, t = .roQuery sec → GsuppOK pqPrfMkIface HonestMkAns a8 (.cons sec (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h9 : ∀ rk dh, t = .roRootQuery rk dh → GsuppOK pqPrfMkIface HonestMkAns a9 (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h10 : t = .revealDhSecrets → GsuppOK pqPrfMkIface HonestMkAns a10 (.cons () (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h11 : ∀ sk, t = .registerKey sk → GsuppOK pqPrfMkIface HonestMkAns a11 (.cons sk (.cons s (.cons ((authCodec S).qenc t) .nil))) P) :
    GsuppOK pqPrfMkIface HonestMkAns
      (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
        a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (.cons s (.cons ((authCodec S).qenc t) .nil)) P := by
  intro y hy; rw [wireEval_dispAux, dispEvalAux_qenc] at hy; cases t with
  | initPrin u => exact h0 u rfl y hy | corruptIK u => exact h1 u rfl y hy
  | genSPK u j => exact h2 u j rfl y hy | genOPK u j o => exact h3 u j o rfl y hy
  | sendOPK u i bu m0 m1 => exact h4 u i bu m0 m1 rfl y hy
  | sendNoOPK u i bu m0 m1 => exact h5 u i bu m0 m1 rfl y hy
  | recvOPK u j o msg => exact h6 u j o msg rfl y hy
  | recvNoOPK u j l msg => exact h7 u j l msg rfl y hy
  | roQuery sec => exact h8 sec rfl y hy | roRootQuery rk dh => exact h9 rk dh rfl y hy
  | revealDhSecrets => exact h10 rfl y hy | registerKey sk => exact h11 sk rfl y hy

private theorem GsuppOK.syncRoBoth {cap : ℕ} {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (ht : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ))
    (hRo : ∀ kv ∈ roListE.eval ρ, DrKeyBytes32 kv.2)
    (hRoot : ∀ kv ∈ rootListE.eval ρ, Pair32Bytes32 kv.2) :
    GsuppOK pqPrfMkIface HonestMkAns (syncRoBothC (I := pqPrfMkIface) cap roListE rootListE roBothE) ρ
      (fun both' => ∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' both') :=
  fun _ hb => syncRoBothC_preserves_ex roListE rootListE roBothE ρ ht hRo hRoot hb

attribute [local irreducible] GsuppOK

private theorem mkHonestSt_mkRebuildE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy prfMkStTy)) (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (ρ : Env Γ) (sh : shA.denote)
    (hFhst : CkFhstInv (projVal authHybridStateFixedTy (fsE.eval ρ).1))
    (hSh : CkShadowInv (projVal idealShadowTy sh))
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (fsE.eval ρ).2) :
    MkHonestSt ((mkRebuildE sE fsE).eval ρ, sh) := ⟨hFhst, hSh, hAvl⟩

private theorem projVal_rsf (x : (embedTy RSF).denote) :
    projVal RSF x = (projVal _root_.SignalPqxdh.LegacyCosted.authRT x.1,
      projVal authHybridStateFixedTy x.2) := rfl

private theorem projVal_mkOut_sh (x : (embedTy (.prod (.prod authRespTy prfMkStTy) idealShadowTy)).denote) :
    projVal (.prod (.prod authRespTy prfMkStTy) idealShadowTy) x =
      ((projVal _root_.SignalPqxdh.LegacyCosted.authRT x.1.1, projVal prfMkStTy x.1.2),
       projVal idealShadowTy x.2) := rfl

private theorem projVal_prfMkSt_fhst (s : (embedTy prfMkStTy).denote) :
    (projVal prfMkStTy s).2.2.2.2 = projVal authHybridStateFixedTy s.2.2.2.2 := rfl

private theorem mkBaseArm_honest {S : Setup} {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (xv : (embedTy arg).denote) (s : MkSt.denote) (ρ : Env Γ)
    (hSt : MkHonestSt s)
    (hWP : LegWPH
      (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
      (.cons (projVal authHybridStateFixedTy s.1.1.2.2.2.2, projVal arg xv) .nil)
      (fun rsf => RespFit t rsf.1 ∧ CkFhstInv rsf.2)) :
    GsuppOK pqPrfMkIface HonestMkAns (shadowArmC (sh := shA) (mkBaseArmC S step)) (.cons xv (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ MkHonestSt vr.2) := by
  refine GsuppOK.shadowArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec t out.1)).length ≤ n ∧ MkHonestSt (out.2, s.2))
    ?_ (fun _ h => h)
  unfold mkBaseArmC
  refine GsuppOK.bind
    (GsuppOK.liftPrfMk1 (a := .prod authHybridStateFixedTy arg) (r := RSF)
      (P := fun rsf => RespFit t rsf.1 ∧ CkFhstInv rsf.2) _ _ _ ?_)
    (fun rsf hrsf => ?_)
  · rw [pullMkDom_true]
    refine mkLegWP_liftPrimComp _ _ _ ?_
    have hEq : projVal (.prod authHybridStateFixedTy arg) (s.1.1.2.2.2.2, xv) =
      (projVal authHybridStateFixedTy s.1.1.2.2.2.2, projVal arg xv) := rfl
    exact hEq ▸ hWP
  · rw [projVal_rsf] at hrsf
    exact GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht rsf.1 hrsf.1,
      mkHonestSt_mkRebuildE (.fst .v2) (.pair (.snd .v0) (.snd .v2)) _ s.2 hrsf.2 hSt.2.1 hSt.2.2⟩

private theorem mkOnlineArm_honest {S : Setup} {F : AuthKindFuels} {arg : Ty pqSig}
    (inner : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod prfMkStTy arg) idealShadowTy] (.prod (.prod authRespTy prfMkStTy) idealShadowTy))
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (xv : (embedTy arg).denote) (s : MkSt.denote) (ρ : Env Γ)
    (hSt : MkHonestSt s)
    (hWP : MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) inner
      (.cons ((projVal prfMkStTy s.1.1, projVal arg xv), projVal idealShadowTy s.2) .nil)
      (fun rs => RespFit t rs.1.1 ∧ CkFhstInv rs.1.2.2.2.2.2 ∧ CkShadowInv rs.2)) :
    GsuppOK pqPrfMkIface HonestMkAns
      (shadowBindC (t := embedTy (.prod authRespTy prfMkStTy))
        (liftPrfMk1 inner (.pair (.pair (.fst .v1) .v0) .v2))
        (.bind (syncRoBothC F.K_cap
            (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
            (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
            (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))))
      (.cons xv (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ MkHonestSt vr.2) := by
  refine GsuppOK.shadowBindC
    (GsuppOK.liftPrfMk1 (a := .prod (.prod prfMkStTy arg) idealShadowTy)
      (r := .prod (.prod authRespTy prfMkStTy) idealShadowTy)
      (P := fun rs => RespFit t rs.1.1 ∧ CkFhstInv rs.1.2.2.2.2.2 ∧ CkShadowInv rs.2) _ _ _ hWP)
    (fun out hout => ?_)
  rw [projVal_mkOut_sh, projVal_prfMkSt_fhst] at hout
  refine GsuppOK.bind
    (R := fun both' => ∃ L m hBnd, RoBothAvlInv L m hBnd both')
    (GsuppOK.syncRoBoth _ _ _ _ (by simpa [Expr.eval, Expr.v2, Env.get] using hSt.2.2)
      (by rw [eval_fixedRoCacheE]; exact hout.2.1.ro_ok)
      (by rw [eval_fixedRootRoCacheE]; exact hout.2.1.root_ok))
    (fun both' hAvl' => GsuppOK.ret
      ⟨encode_rdec_le_of_respFit hn t ht out.1.1 hout.1, hout.2.1, hout.2.2, hAvl'⟩)

private theorem mkRoArm_honest {S : Setup} {F : AuthKindFuels} {n : ℕ} (hn : authWireMin ≤ n)
    (sec : Bytes) (ht : ((authGame S).encQ (.roQuery sec)).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (s : MkSt.denote) (ρ : Env Γ) (hSt : MkHonestSt s) :
    GsuppOK pqPrfMkIface HonestMkAns
      (shadowArmC (sh := shA) (.bind
        (roFixedShadowArmC aiPrfMk F.K_cap (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))) (.cons sec (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) vr.1)).length ≤ n ∧ MkHonestSt vr.2) := by
  refine GsuppOK.shadowArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) out.1)).length ≤ n ∧ MkHonestSt (out.2, s.2))
    ?_ (fun _ h => h)
  refine GsuppOK.bind (R := fun (r0 : (Ty.prod authRespAtomicTy authFixedShadowStTy).denote) =>
      (BitCodec.encode ((authCodec S).rdec (.roQuery sec) r0.1)).length ≤ n ∧
      CkFhstInv (projVal authHybridStateFixedTy r0.2.1) ∧ (∃ L m hBnd, RoBothAvlInv L m hBnd r0.2.2)) ?_
    (fun r0 hr0 => GsuppOK.ret ⟨hr0.1, mkHonestSt_mkRebuildE (.fst .v2) (.snd .v0) _ s.2 hr0.2.1 hSt.2.1 hr0.2.2⟩)
  unfold roFixedShadowArmC; apply GsuppOK.letC; refine GsuppOK.ite (fun _ => ?_) (fun _ => ?_)
  · exact GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roQuery sec) ht _ trivial, hSt.1, hSt.2.2⟩
  · obtain ⟨L, m, hBnd, hAvl⟩ := hSt.2.2
    refine GsuppOK.bind (GsuppOK.roStep F.K_cap (fixedRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0) _
      (hAvl.2.mono (Nat.le_max_left L sec.length) le_rfl le_rfl)
      (hAvl.1.mono (Nat.le_max_left L sec.length) le_rfl le_rfl)
      (Nat.le_max_right L sec.length)) (fun stepOut ⟨hdk, hAvl', hList⟩ => ?_)
    have hRo' : ∀ kv ∈ stepOut.2.1, DrKeyBytes32 kv.2 := fun kv hkv => by
      rcases hList kv hkv with hmem | ⟨_, hd⟩ <;>
        [exact hSt.1.ro_ok kv (by rwa [eval_fixedRoCacheE] at hmem); exact hd]
    refine GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roQuery sec) ht _ ?_,
      ckFhstInv_fixedSetRo _ _ _ hSt.1 hRo', hAvl'⟩
    unfold aDrKeyAtomicE; dsimp only [Expr.eval]; rw [eval_liftExpr1, projVal_embedVal]; exact hdk

private theorem mkRoRootArm_honest {S : Setup} {F : AuthKindFuels} {n : ℕ} (hn : authWireMin ≤ n)
    (rk dh : Bytes) (ht : ((authGame S).encQ (.roRootQuery rk dh)).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (s : MkSt.denote) (ρ : Env Γ) (hSt : MkHonestSt s) :
    GsuppOK pqPrfMkIface HonestMkAns
      (shadowArmC (sh := shA) (.bind
        (roRootFixedShadowArmC aiPrfMk F.K_cap (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))) (.cons (rk, dh) (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) vr.1)).length ≤ n ∧ MkHonestSt vr.2) := by
  refine GsuppOK.shadowArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) out.1)).length ≤ n ∧ MkHonestSt (out.2, s.2))
    ?_ (fun _ h => h)
  refine GsuppOK.bind (R := fun (r0 : (Ty.prod authRespAtomicTy authFixedShadowStTy).denote) =>
      (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) r0.1)).length ≤ n ∧
      CkFhstInv (projVal authHybridStateFixedTy r0.2.1) ∧ (∃ L m hBnd, RoBothAvlInv L m hBnd r0.2.2)) ?_
    (fun r0 hr0 => GsuppOK.ret ⟨hr0.1, mkHonestSt_mkRebuildE (.fst .v2) (.snd .v0) _ s.2 hr0.2.1 hSt.2.1 hr0.2.2⟩)
  unfold roRootFixedShadowArmC; apply GsuppOK.letC; refine GsuppOK.ite (fun _ => ?_) (fun _ => ?_)
  · exact GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roRootQuery rk dh) ht _ trivial, hSt.1, hSt.2.2⟩
  · obtain ⟨L, m, hBnd, hAvl⟩ := hSt.2.2
    refine GsuppOK.bind (GsuppOK.roRootStep F.K_cap (fixedRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0) _
      (hAvl.1.mono (Nat.le_max_left L (max rk.length dh.length)) le_rfl le_rfl)
      (hAvl.2.mono (Nat.le_max_left L (max rk.length dh.length)) le_rfl le_rfl)
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
       Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩)
      (fun stepOut ⟨hkp, hAvl', hList⟩ => ?_)
    have hRt' : ∀ kv ∈ stepOut.2.1, Pair32Bytes32 kv.2 := fun kv hkv => by
      rcases hList kv hkv with hmem | ⟨_, hd⟩ <;>
        [exact hSt.1.root_ok kv (by rwa [eval_fixedRootRoCacheE] at hmem); exact hd]
    refine GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roRootQuery rk dh) ht _ ?_,
      ckFhstInv_fixedSetRootRo _ _ _ hSt.1 hRt', hAvl'⟩
    unfold aRootKdfAtomicE; dsimp only [Expr.eval]; rw [eval_liftExpr1, projVal_embedVal]; exact hkp

private theorem legWP_initPrinKB {S : Setup} {F : AuthKindFuels}
    (u : Fin S.N_id) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWPH (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun u' => initPrin1KeyFixedKB F f u')
      (.cons (fhst, u.val) .nil) (fun rsf => RespFit (.initPrin u) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas u.val rfl ?_; unfold initPrin1KeyFixedKB initPrin1KeyFixedB
  refine legWP_letas fhst.1.1 (by simp) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ => legWP_sample fun s0 hs0 => legWP_query .x25519Base fun _ hik => ?_
  have hik32 := (honest_x25519Base hik).le
  refine ⟨⟨hik32, hik32⟩, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun e he => ?_) (by simpa [Env.get] using hF.spk_ok) (by simpa [Env.get] using hF.opk_ok)
    (by simpa [Env.get] using hF.ro_ok) (by simpa [Env.get] using hF.root_ok))⟩
  simp only [Expr.eval, eval_asPrincipals, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hm <;> [exact ⟨hs0.le, hik32, hs0.le, hik32⟩; exact hF.prin_ok e hm]

private theorem legWP_corruptKB {S : Setup} {F : AuthKindFuels}
    (u : Fin S.N_id) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWPH (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun u' => corruptFixedKB F f u')
      (.cons (fhst, u.val) .nil) (fun rsf => RespFit (.corruptIK u) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas u.val rfl ?_; unfold corruptFixedKB corruptFixedB
  refine legWP_letas fhst.1.1 (by simp) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_caseOptV (fun _ => ⟨trivial, hF⟩) fun e hf => ?_
  have heOK := hF.prin_ok e (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  refine ⟨⟨heOK.1, heOK.2.2.1⟩, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun e' he' => ?_) (by simpa [Env.get] using hF.spk_ok) (by simpa [Env.get] using hF.opk_ok)
    (by simpa [Env.get] using hF.ro_ok) (by simpa [Env.get] using hF.root_ok))⟩
  simp only [eMap, Expr.eval, eval_asPrincipals, eval_v_step, eval_v_refl, Env.get, List.mem_map] at he'
  obtain ⟨e0, he0, rfl⟩ := he'; have h0 := hF.prin_ok e0 (List.mem_of_mem_take he0); split_ifs <;> exact h0

private theorem legWP_genSpkKB {S : Setup} {F : AuthKindFuels}
    (u : Fin S.N_id) (j : Fin S.N_recv) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWPH (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun x => genSpkFixedKB F f x)
      (.cons (fhst, (u.val, j.val)) .nil) (fun rsf => RespFit (.genSPK u j) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas (u.val, j.val) rfl ?_; unfold genSpkFixedKB genSpkFixedB
  refine legWP_letas fhst.1.1 (by simp) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ => legWP_caseOptV (fun _ => ⟨trivial, hF⟩) fun uE hf => ?_
  have huOK := hF.prin_ok uE (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  refine legWP_sample fun _ hspkSk => legWP_query .x25519Base fun _ hspkPk =>
    legWP_sample fun _ _ => legWP_query (.sigSign 33) fun _ hsig1 =>
    legWP_sample fun _ _ => legWP_query .kemKeyGen fun _ hkp =>
    legWP_sample fun _ _ => legWP_query (.sigSign 1569) fun _ hsig2 => ?_
  have hp1 := (honest_x25519Base hspkPk).le; have hs1 := (honest_sigSign hsig1).le
  have hkp' := honest_kemKeyGen hkp; have hs2 := (honest_sigSign hsig2).le
  refine ⟨?_, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [Env.get] using hF.prin_ok) (fun e he => ?_) (by simpa [Env.get] using hF.opk_ok)
    (by simpa [Env.get] using hF.ro_ok) (by simpa [Env.get] using hF.root_ok))⟩
  · dsimp only [RespFit, authRdec, RespFitR, buMk, bundleOfV, Expr.eval, Env.get]
    exact ⟨huOK.2.1, hp1, hs1, fun _ hp => by simp [Expr.eval] at hp, hkp'.1.le, hs2⟩
  · simp only [Expr.eval, eval_asSpkBundles, eval_v_step, eval_v_refl, Env.get] at he
    rcases List.mem_cons.mp he with rfl | hm <;>
      [exact ⟨hspkSk.le, hp1, hs1, hkp'.2.le, hkp'.1.le, hs2⟩; exact hF.spk_ok e hm]

private theorem legWP_genOpkKB {S : Setup} {F : AuthKindFuels}
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWPH (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun x => genOpkFixedKB F f x)
      (.cons (fhst, (u.val, (j.val, o.val))) .nil) (fun rsf => RespFit (.genOPK u j o) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas (u.val, (j.val, o.val)) rfl ?_; unfold genOpkFixedKB genOpkFixedB
  refine legWP_letas fhst.1.1 (by simp) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ => legWP_sample fun _ hsk => legWP_query .x25519Base fun _ hpk => ?_
  have hpk32 := (honest_x25519Base hpk).le
  refine ⟨hpk32, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [Env.get] using hF.prin_ok) (by simpa [Env.get] using hF.spk_ok) (fun e he => ?_)
    (by simpa [Env.get] using hF.ro_ok) (by simpa [Env.get] using hF.root_ok))⟩
  simp only [Expr.eval, eval_asOpkEntries, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hm <;> [exact ⟨hsk.le, hpk32⟩; exact hF.opk_ok e hm]

private theorem legWP_registerKB {S : Setup}
    (sk : Bytes) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWPH (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun sk' => registerFixedKB f sk')
      (.cons (fhst, sk) .nil) (fun rsf => RespFit (S := S) (.registerKey sk) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas sk rfl ?_; unfold registerFixedKB registerFixedB
  refine legWP_letas fhst.1.1 (by simp) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
      legWP_query .x25519Base fun _ hpk => legWP_query .pow8 fun _ _ =>
        ⟨(honest_x25519Base hpk).le, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa [Env.get] using hF.prin_ok) (by simpa [Env.get] using hF.spk_ok)
          (by simpa [Env.get] using hF.opk_ok) (by simpa [Env.get] using hF.ro_ok)
          (by simpa [Env.get] using hF.root_ok))⟩

private theorem mkLegWP_letV
    {gAns : ∀ g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag,
      (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g).denote →
      (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.cod g).denote → Prop}
    {gQ : ∀ g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag,
      (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g).denote → Prop}
    {Γ : List (Ty pqSig)} {a b : Ty pqSig} (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env Γ) {P : b.denote → Prop} (val : a.denote) (hval : e.eval ρ = val)
    (hk : MkLegWP gAns gQ (k .zero) (.cons val ρ) P) :
    MkLegWP gAns gQ (letV e k) ρ P := by
  dsimp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, MkLegWP]
  rwa [hval]

private theorem mkLegWP_bindV
    {gAns : ∀ g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag,
      (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g).denote →
      (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.cod g).denote → Prop}
    {gQ : ∀ g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag,
      (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g).denote → Prop}
    {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env Γ) (Q : a.denote → Prop) {P : b.denote → Prop}
    (hc : MkLegWP gAns gQ c ρ Q)
    (hk : ∀ x : a.denote, Q x → MkLegWP gAns gQ (k .zero) (.cons x ρ) P) :
    MkLegWP gAns gQ (bindV c k) ρ P :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP.MkLegWP.mono c hk hc

section InnerArmsWP
attribute [local irreducible] authMkSendPreKB authMkRecvPreKB

private theorem mkSendInner_wp {S : Setup} {F : AuthKindFuels} {opk : Bool}
    {s0 : prfMkStTy.denote} {x0 : sendQTy.denote} {sh0 : idealShadowTy.denote} (q : AuthQuery S)
    (hq : (∃ u i bu, q = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨
          (∃ u i bu, q = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hFhst : CkFhstInv s0.2.2.2.2) (hSh : CkShadowInv sh0) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) (mkSendInner S F opk)
      (.cons ((s0, x0), sh0) .nil)
      (fun rs => RespFit q rs.1.1 ∧ CkFhstInv rs.1.2.2.2.2.2 ∧ CkShadowInv rs.2) := by
  unfold mkSendInner
  refine mkLegWP_letV _ _ _ s0 rfl <| mkLegWP_letV _ _ _ x0 rfl <|
    mkLegWP_letV _ _ _ sh0 rfl <| mkLegWP_letV _ _ _ s0.1 rfl <|
    mkLegWP_letV _ _ _ s0.2 rfl ?_
  refine mkLegWP_bindV _ _ _ (fun ps : prfMkStepPreTy.denote × idealShadowTy.denote =>
      MkPreOK q ps.1 ∧ CkShadowInv ps.2)
    (by rw [pullMkDom_true]
        exact mkLegWP_liftPrimComp _ _ _ (legWP_authMkSendPreKB q hq hFhst hSh))
    (fun ps hps => ?_)
  refine mkLegWP_letV _ _ _ ps.1 rfl <| mkLegWP_letV _ _ _ ps.2 rfl ?_
  exact mkLegWP_mkPostRunC (S := S) (K_on := F.K_on)
    (Δ := [idealShadowTy, prfMkStepPreTy, .prod prfMkStepPreTy idealShadowTy,
      prfMkCoreTy, .nat, idealShadowTy, sendQTy, prfMkStTy,
      .prod (.prod prfMkStTy sendQTy) idealShadowTy])
    (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero))) (.succ .zero) .zero
    (.cons ps.2 (.cons ps.1 (.cons ps (.cons s0.2 (.cons s0.1
      (.cons sh0 (.cons x0 (.cons s0 (.cons ((s0, x0), sh0) .nil)))))))))
    q
    (by simpa [v, Ext.wk, Expr.eval, Env.get] using hFhst)
    (by simpa [v, Ext.wk, Expr.eval, Env.get] using hps.1)
    (by simpa [v, Ext.wk, Expr.eval, Env.get] using hps.2)

private theorem mkRecvInner_wp {S : Setup} {F : AuthKindFuels} {opk : Bool}
    {s0 : prfMkStTy.denote} {x0 : recvQTy.denote} {sh0 : idealShadowTy.denote}
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hFhst : CkFhstInv s0.2.2.2.2) (hSh : CkShadowInv sh0) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) (mkRecvInner S F opk)
      (.cons ((s0, x0), sh0) .nil)
      (fun rs => RespFit q rs.1.1 ∧ CkFhstInv rs.1.2.2.2.2.2 ∧ CkShadowInv rs.2) := by
  unfold mkRecvInner
  refine mkLegWP_letV _ _ _ s0 rfl <| mkLegWP_letV _ _ _ x0 rfl <|
    mkLegWP_letV _ _ _ sh0 rfl <| mkLegWP_letV _ _ _ s0.1 rfl <|
    mkLegWP_letV _ _ _ s0.2 rfl ?_
  have hPreB : LegWPH
      (bindV
        (authMkRecvPreKB
          (Γ₁ := [prfMkCoreTy, .nat, idealShadowTy, recvQTy, prfMkStTy,
            .prod (.prod prfMkStTy recvQTy) idealShadowTy])
          (Γ₂ := [recvQTy, prfMkStTy, .prod (.prod prfMkStTy recvQTy) idealShadowTy])
          (Γ₃ := [idealShadowTy, recvQTy, prfMkStTy, .prod (.prod prfMkStTy recvQTy) idealShadowTy])
          (Δ := [prfMkCoreTy, .nat, idealShadowTy, recvQTy, prfMkStTy,
            .prod (.prod prfMkStTy recvQTy) idealShadowTy])
          S F.K_on F.K_ro opk .zero .zero .zero)
        fun r => .ret (.pair (v r)
          (v (.zero : Var [idealShadowTy, recvQTy, prfMkStTy,
            .prod (.prod prfMkStTy recvQTy) idealShadowTy] idealShadowTy))))
      (.cons s0.2 (.cons s0.1 (.cons sh0 (.cons x0 (.cons s0 (.cons ((s0, x0), sh0) .nil))))))
      (fun ps => MkPreOK q ps.1 ∧ CkShadowInv ps.2) := by
    dsimp only [bindV, LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]
    exact LegWP.mono _ (fun r hr => ⟨hr, hSh⟩) (legWP_authMkRecvPreKB q msg0 hMsg hq hFhst hSh)
  refine mkLegWP_bindV _ _ _ (fun ps : prfMkStepPreTy.denote × idealShadowTy.denote =>
      MkPreOK q ps.1 ∧ CkShadowInv ps.2)
    (by rw [pullMkDom_true]; exact mkLegWP_liftPrimComp _ _ _ hPreB)
    (fun ps hps => ?_)
  refine mkLegWP_letV _ _ _ ps.1 rfl <| mkLegWP_letV _ _ _ ps.2 rfl ?_
  exact mkLegWP_mkPostRunC (S := S) (K_on := F.K_on)
    (Δ := [idealShadowTy, prfMkStepPreTy, .prod prfMkStepPreTy idealShadowTy,
      prfMkCoreTy, .nat, idealShadowTy, recvQTy, prfMkStTy,
      .prod (.prod prfMkStTy recvQTy) idealShadowTy])
    (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero))) (.succ .zero) .zero
    (.cons ps.2 (.cons ps.1 (.cons ps (.cons s0.2 (.cons s0.1
      (.cons sh0 (.cons x0 (.cons s0 (.cons ((s0, x0), sh0) .nil)))))))))
    q
    (by simpa [v, Ext.wk, Expr.eval, Env.get] using hFhst)
    (by simpa [v, Ext.wk, Expr.eval, Env.get] using hps.1)
    (by simpa [v, Ext.wk, Expr.eval, Env.get] using hps.2)

end InnerArmsWP

private theorem mkKindHandle_honest_ok {S : Setup} {b : QueryBudget} {n : ℕ}
    (hn : authWireMin ≤ n) (s : MkSt.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : MkHonestSt s) :
    GsuppOK pqPrfMkIface HonestMkAns
      (prfMkKindHandleC S (AuthKindFuels.ofBudget S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ MkHonestSt vr.2) := by
  set F := AuthKindFuels.ofBudget S b
  unfold prfMkKindHandleC; dsimp only
  refine GsuppOK.dispAuthQ s t _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u rfl
    exact mkBaseArm_honest (arg := .nat) (fun fhst u' => initPrin1KeyFixedKB F fhst u')
      hn (.initPrin u) ht u.val s _ hSt (legWP_initPrinKB u _ hSt.1)
  · rintro u rfl
    exact mkBaseArm_honest (arg := .nat) (fun fhst u' => corruptFixedKB F fhst u')
      hn (.corruptIK u) ht u.val s _ hSt (legWP_corruptKB u _ hSt.1)
  · rintro u j rfl
    exact mkBaseArm_honest (arg := .prod .nat .nat) (fun fhst x => genSpkFixedKB F fhst x)
      hn (.genSPK u j) ht (u.val, j.val) s _ hSt (legWP_genSpkKB u j _ hSt.1)
  · rintro u j o rfl
    exact mkBaseArm_honest (arg := .prod .nat (.prod .nat .nat)) (fun fhst x => genOpkFixedKB F fhst x)
      hn (.genOPK u j o) ht (u.val, (j.val, o.val)) s _ hSt (legWP_genOpkKB u j o _ hSt.1)
  · rintro u i bu m0 m1 rfl
    exact mkOnlineArm_honest (F := F) (arg := sendQTy) (mkSendInner S F true)
      hn (.sendOPK u i bu m0 m1) ht (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) s _ hSt
      (by rw [projVal_embedVal]
          exact mkSendInner_wp (.sendOPK u i bu m0 m1) (Or.inl ⟨u, i, bu, rfl⟩)
            (by simpa [projVal_prfMkSt_fhst] using hSt.1) hSt.2.1)
  · rintro u i bu m0 m1 rfl
    exact mkOnlineArm_honest (F := F) (arg := sendQTy) (mkSendInner S F false)
      hn (.sendNoOPK u i bu m0 m1) ht (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) s _ hSt
      (by rw [projVal_embedVal]
          exact mkSendInner_wp (.sendNoOPK u i bu m0 m1) (Or.inr ⟨u, i, bu, rfl⟩)
            (by simpa [projVal_prfMkSt_fhst] using hSt.1) hSt.2.1)
  · rintro u j o msg rfl
    exact mkOnlineArm_honest (F := F) (arg := recvQTy) (mkRecvInner S F true)
      hn (.recvOPK u j o msg) ht (embedVal recvQTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) s _ hSt
      (by rw [projVal_embedVal]
          exact mkRecvInner_wp (.recvOPK u j o msg) msg rfl (Or.inl ⟨u, j, o, rfl⟩)
            (by simpa [projVal_prfMkSt_fhst] using hSt.1) hSt.2.1)
  · rintro u j l msg rfl
    exact mkOnlineArm_honest (F := F) (arg := recvQTy) (mkRecvInner S F false)
      hn (.recvNoOPK u j l msg) ht (embedVal recvQTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) s _ hSt
      (by rw [projVal_embedVal]
          exact mkRecvInner_wp (.recvNoOPK u j l msg) msg rfl (Or.inr ⟨u, j, l, rfl⟩)
            (by simpa [projVal_prfMkSt_fhst] using hSt.1) hSt.2.1)
  · rintro sec rfl; exact mkRoArm_honest hn sec ht s _ hSt
  · rintro rk dh rfl; exact mkRoRootArm_honest hn rk dh ht s _ hSt
  · rintro rfl
    exact GsuppOK.shadowArmC (R := fun out => out = (Sum.inl (), s.1)) (GsuppOK.ret rfl)
      (fun _ hout => by rcases hout with rfl
                        exact ⟨encode_rdec_le_of_respFit hn .revealDhSecrets ht (Sum.inl ()) trivial, hSt⟩)
  · rintro sk rfl
    exact mkBaseArm_honest (arg := B 32) (fun fhst sk' => registerFixedKB fhst sk')
      hn (.registerKey sk) ht sk s _ hSt (legWP_registerKB sk _ hSt.1)

section TopHonestReach
attribute [local irreducible] MkHonestSt

set_option linter.style.haveILetI false in
theorem mkHonestSt_init {S : Setup} {b : QueryBudget} {w : ℕ} (hw6 : 6 ≤ w) :
    let hw0 : 0 < w := by omega
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let e := (auMkWS w hw6).wireIso
    ∀ v ∈ supportWhere (fun q y => ∃ a, MkAnsHonest (e.toQ q) a ∧ e.ansBack q a = y)
      (wireEval (canonAuMkR S b w hw0).init (.cons () .nil)),
      MkHonestSt v.2 := by
  intro hw0
  letI := (auMkWS w hw6).domCodec
  letI := (auMkWS w hw6).pairCodec
  intro _ v hv
  have hvG := supportWhere_mkHonest_sub_gsupp hw6 _ hv
  unfold canonAuMkR at hvG
  have hvRaw := gsupp_canonAuMk_subset hw0 (prfMsgKeys1KeyKindProgH S b).init
    (RedQueriesIn.init (mkH_inRange S b)) (.cons () .nil) hvG
  unfold prfMsgKeys1KeyKindProgH at hvRaw
  exact mkInitC_raw_honest S b v hvRaw

private theorem gsupp_canonAuMk_handle_at {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    (s : MkSt.denote) (q : (authCodec S).Q.denote) :
    gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw0)) HonestMkAns
      (wireEval (canonAuMkR S b w hw0).handle (.cons s (.cons q .nil))) ⊆
      gsupp pqPrfMkIface HonestMkAns
        (wireEval (prfMkKindHandleC S (AuthKindFuels.ofBudget S b)) (.cons s (.cons q .nil))) := by
  unfold canonAuMkR
  have h := gsupp_canonAuMk_subset hw0 (prfMsgKeys1KeyKindProgH S b).handle
    (RedQueriesIn.handle (mkH_inRange S b)) (.cons s (.cons q .nil))
  unfold prfMsgKeys1KeyKindProgH at h
  exact h

set_option linter.style.haveILetI false in
theorem mkHonestSt_step {S : Setup} {b : QueryBudget} {w n : ℕ} (hw6 : 6 ≤ w)
    (hn : authWireMin ≤ n) (s : MkSt.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : MkHonestSt s) :
    let hw0 : 0 < w := by omega
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let e := (auMkWS w hw6).wireIso
    ∀ v ∈ supportWhere (fun q y => ∃ a, MkAnsHonest (e.toQ q) a ∧ e.ansBack q a = y)
      (wireEval (canonAuMkR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ MkHonestSt v.2 := by
  intro hw0
  letI := (auMkWS w hw6).domCodec
  letI := (auMkWS w hw6).pairCodec
  intro _ v hv
  have hvG := supportWhere_mkHonest_sub_gsupp hw6 _ hv
  have hvRaw := gsupp_canonAuMk_handle_at hw0 s ((authCodec S).qenc t) hvG
  exact (mkKindHandle_honest_ok (b := b) hn s t ht hSt).run hvRaw

end TopHonestReach

end ArmDispatchAndStep

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonest
