/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes

/-!
# Answer-Guard Bridges & Structural `compCapsOK` Certificates for `Auth.int` (`PqCanonAuthIntDynCaps`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps

open OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (B Comp Expr Iface Ops Sig Ty Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (PSamp pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT RSF ahsBase ahsUpd ahsfHybrid
  anyMV asOpkEntries asPrincipals asSpkBundles authHybridStateFixedTy authStateTy bindV caseOptV
  caseSumV checkBundleProvenanceExactHC corruptFixedB eAny eCaseOpt eFind eLet2 eMap findHonestC
  findHonestHC findMV fhstSetBase genOpkFixedB genSpkFixedB hkdfRoC idealShadowTy
  initPrin1KeyFixedB isAdvRegC isGameOpkHC isGameSpkHC koskBundleOkHC koskSenderOkC kyberCheckE
  letV liftPrimComp matchIdealHC preKeyBundleTy principalEntryTy queryPrim recvQTy
  registerFixedB rootRoC sampleChal samplePrim sendQTy stUpd v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (spkHonIdealFromPeerHC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (dedupE encPostC finErasedE finishIntHC
  forgeRetIdC hmEncPreIdC hmFinishC hmForgeIdC hmInitCK hmKeyIdC hmPostHC hmPreHTy hmRecvDataTy
  hmRecvPrepC hmSchedFinC hmSendTailHC hmStTy intPrepTy muStTy pendFilterE pendHitE queryHmacEval
  schedArgsTy schedFinArgsTy schedPrepArgsTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac castLegacySamp compRename embedTy
  exprRename mapAuthPrimQuery mapComp mapExpr mapOpExpr mapSamp tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap
  avlInsertAtPathC avlPathItemTy avlRebalanceStepE avlSearchB192C avlSearchPair32C avlTy
  joinHeightE mkShapeNodeE nodeHeightE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  corruptFixedKB fixedSetRoCacheE fixedSetRootRoCacheE genOpkFixedKB genSpkFixedKB
  initPrin1KeyFixedKB liftExpr1 liftExpr2 registerFixedKB roFixedShadowArmC roRootFixedShadowArmC
  syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH (hmRecvKC
  hmRecvTailKC hmSchedKC hmSchedPrepKC hmSendKC intSendPrepKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (hmBaseArmC
  hmPostRunC liftPrfHmac1 prfHmac1KeyKindProgH prfHmacKindFinishC prfHmacKindInitC shA)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (prfHmac_hPA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (EvalParams Lin10 VShp
  VShpOK checkQueryArgShp compCapsOK evalQueryAnsShp exprCapsOK isFixedSortB layAnsShp sampCapsOK
  wfShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (checkQueryArgShp_sound
  compCapsOK_canonPrfHmacC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (hmArm1 hmArm10 hmArm11 hmArm12
  hmArm2 hmArm3 hmArm4 hmArm5 hmArm6 hmArm7 hmArm8 hmArm9 hmN0 hmOnlineArmC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (auHmShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqChalAnsBudget)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfHmacAnsBridge sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length pb_aEnc)

/-! ## §1. Answer-Guard Bridges (`auHmAns` → `.worst`, `auHmShortAns` → `.short`) -/

@[expose] def hmWorstAns : AnsPred pqPrfHmacIface :=
  nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap)

private def layAnsFixedOK : {t : Ty pqAtomicSig} → Lay t → Bool
  | _, .unit | _, .bool => true
  | _, .base b _ =>
      match b with
      | .pbytes _ => true
      | .bytes _ => false
      | _ => isFixedSortB b
  | _, .opt L => layAnsFixedOK L
  | _, .prod L M | _, .sum L M => layAnsFixedOK L && layAnsFixedOK M
  | _, _ => false

private theorem layAnsFixedOK_codLay (g : pqPrfHmacIface.Tag) :
    layAnsFixedOK (pqPrfHmacAnsBridge.codLay g) = true := by
  rcases g with (t0 | fm) | m
  · cases t0 <;> rfl
  · cases fm <;> rfl
  · rfl

private theorem layEnc_pbytes_len {m : ℕ+}
    (fr : Computational.Proofs.WordRAM.Native.Layout.Frame)
    (v : (Ty.base (S := pqAtomicSig) (.pbytes m)).denote) {cap : ℕ}
    (hlen : (layEnc sEnc (Lay.base (S := pqAtomicSig) (.pbytes m) fr) v).length ≤ cap) :
    (v : Bytes).length ≤ cap / 9 := by
  rw [sEnc_eq_aEnc] at hlen
  simp only [layEnc, pb_aEnc, bytes_encode_length] at hlen
  omega

private theorem wfShp_layAnsShp (B_ans : Lin10) :
    ∀ {t : Ty pqAtomicSig} (L : Lay t), layAnsFixedOK L = true → wfShp t (layAnsShp B_ans L) = true
  | _, .unit, _ => rfl
  | _, .bool, _ => rfl
  | _, .base b _, h => by
    cases b with
    | pbytes _ => rfl
    | bytes _ => exact Bool.noConfusion h
    | _ => exact h
  | _, .opt L, h => wfShp_layAnsShp B_ans L h
  | _, .prod L M, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    dsimp only [layAnsShp, wfShp]
    rw [wfShp_layAnsShp B_ans L h1, wfShp_layAnsShp B_ans M h2]
    rfl
  | _, .sum L M, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    dsimp only [layAnsShp, wfShp]
    rw [wfShp_layAnsShp B_ans L h1, wfShp_layAnsShp B_ans M h2]
    rfl
  | _, .nat, h | _, .natFix _, h | _, .list _, h | _, .tag _, h => Bool.noConfusion h

private theorem layAnsShp_vshpOK (P' : EvalParams) {cap : ℕ} :
    ∀ {t : Ty pqAtomicSig} (L : Lay t), layAnsFixedOK L = true → ∀ (v : t.denote),
      (layEnc sEnc L v).length ≤ cap →
      VShpOK P' t v (layAnsShp (Lin10.const (cap / 9)) L)
  | _, .unit, _, _, _ => trivial
  | _, .bool, _, _, _ => trivial
  | _, .base b fr, h, v, hlen => by
    cases b with
    | pbytes m =>
      have hb := layEnc_pbytes_len fr v hlen
      dsimp only [layAnsShp, VShpOK, Lin10.eval, Lin10.const]
      omega
    | bytes _ => exact Bool.noConfusion h
    | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 | pk | idKey | plain | fin _ | pt
    | ghostSt | binSt =>
      exact h
  | _, .opt L, h, none, _ => ⟨wfShp_layAnsShp _ L h, trivial⟩
  | _, .opt L, h, some a, hlen =>
    ⟨wfShp_layAnsShp _ L h,
     layAnsShp_vshpOK P' L h a (by simp only [layEnc, List.length_cons] at hlen; omega)⟩
  | _, .prod L M, h, v, hlen => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨layAnsShp_vshpOK P' L h1 v.1 (by simp only [layEnc, List.length_append] at hlen; omega),
      layAnsShp_vshpOK P' M h2 v.2 (by simp only [layEnc, List.length_append] at hlen; omega)⟩
  | _, .sum L M, h, .inl a, hlen => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨wfShp_layAnsShp _ L h1, wfShp_layAnsShp _ M h2,
      layAnsShp_vshpOK P' L h1 a (by simp only [layEnc, List.length_cons] at hlen; omega)⟩
  | _, .sum L M, h, .inr b, hlen => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨wfShp_layAnsShp _ L h1, wfShp_layAnsShp _ M h2,
      layAnsShp_vshpOK P' M h2 b (by simp only [layEnc, List.length_cons] at hlen; omega)⟩
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .list _, h, _, _ | _, .tag _, h, _, _ =>
    Bool.noConfusion h

theorem hmWorstAns_vshpOK {B_mk B_dom B_ad B_arg : Lin10}
    (P' : EvalParams) (_hW : P'.w1 + P'.w2 + P'.w3 + P'.w4 ≤ P'.W0)
    (g : pqPrfHmacIface.Tag) (sa : VShp) (x : (pqPrfHmacIface.dom g).denote)
    (y : (pqPrfHmacIface.cod g).denote)
    (_hwf : wfShp (pqPrfHmacIface.dom g) sa = true)
    (_hx : VShpOK P' (pqPrfHmacIface.dom g) x sa)
    (_hchk : checkQueryArgShp B_mk B_dom B_ad B_arg g sa = true)
    (hy : hmWorstAns g x y) :
    VShpOK P' (pqPrfHmacIface.cod g) y (evalQueryAnsShp .worst g sa) := by
  have hno := layAnsFixedOK_codLay g
  rcases g with (t0 | fm) | m
  · cases t0 with
    | kemKeyGen | kemEncaps =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay _) y).length ≤ 262144 := by
        simpa [hmWorstAns, nativeAnsAG, auPrfHmacCapG,
          Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG] using hy
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay _) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
    | isCanonical | sigVerify _ =>
      dsimp only [evalQueryAnsShp, pqPrfHmacAnsBridge,
        Computational.Proofs.WordRAM.Native.PqAnsBridge.pqPrfHmacCodLay, layAnsShp, VShpOK]
      trivial
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _
    | kemDecaps | hkdfDerive96 _ =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay _) y).length ≤ 131072 := by
        simpa [hmWorstAns, nativeAnsAG, auPrfHmacCapG,
          Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG] using hy
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay _) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
  · cases fm with
    | spqrInitSend p c | spqrInitRecv p c | aeadEnc p c m | aeadDec p c m =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay _) y).length ≤ 8388608 := by
        simpa [hmWorstAns, nativeAnsAG, auPrfHmacCapG,
          Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG, authAnsCap] using hy
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay _) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay _) y).length ≤ 131072 := by
        simpa [hmWorstAns, nativeAnsAG, auPrfHmacCapG,
          Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG] using hy
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay _) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
  · have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay (.inr m)) y).length ≤ 131072 := by
      simpa [hmWorstAns, nativeAnsAG, auPrfHmacCapG] using hy
    have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay (.inr m)) hno y hlen
    dsimp only [evalQueryAnsShp]; exact hv

private theorem enc_nat_14_le : (BitCodec.encode (14 : Nat)).length ≤ 12 := by
  have h1 := encode_nat_len_le 14
  have h2 : Nat.log 2 (14 + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by decide)
  omega

set_option linter.style.haveILetI false in
theorem hmShortAns_vshpOK (w : ℕ) (hw0 : 0 < w)
    {B_mk B_dom B_ad B_arg : Lin10}
    (P' : EvalParams) (hW : P'.w1 + P'.w2 + P'.w3 + P'.w4 ≤ P'.W0)
    (g : pqPrfHmacIface.Tag) (sa : VShp) (x : (pqPrfHmacIface.dom g).denote)
    (y : (pqPrfHmacIface.cod g).denote)
    (hwf : wfShp (pqPrfHmacIface.dom g) sa = true)
    (hx : VShpOK P' (pqPrfHmacIface.dom g) x sa)
    (hchk : checkQueryArgShp B_mk B_dom B_ad B_arg g sa = true)
    (hy : (auHmShortAns w hw0 : AnsPred pqPrfHmacIface) g x y) :
    VShpOK P' (pqPrfHmacIface.cod g) y (evalQueryAnsShp .short g sa) := by
  have hno := layAnsFixedOK_codLay g
  rcases g with (t0 | fm) | m
  · cases t0 with
    | kemKeyGen =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay (.inl (.inl .kemKeyGen))) y).length
          ≤ 131072 :=
        prfHmac_hPA tightWidths (pqBaseSampFn w hw0) (.inl (.inl .kemKeyGen)) x y le_rfl hy.1
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay (.inl (.inl .kemKeyGen))) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
    | kemEncaps =>
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay (.inl (.inl .kemEncaps))) y).length
          ≤ 131072 :=
        prfHmac_hPA tightWidths (pqBaseSampFn w hw0) (.inl (.inl .kemEncaps)) x y le_rfl hy.1
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay (.inl (.inl .kemEncaps))) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | sigSign _ | sigVerify _
    | kemDecaps | hkdfDerive96 _ =>
      exact hmWorstAns_vshpOK P' hW (.inl (.inl _)) sa x y hwf hx hchk hy.2
  · cases fm with
    | spqrInitSend p c =>
      have hq := checkQueryArgShp_sound hW B_mk B_dom B_ad B_arg
        (.inl (.inr (.spqrInitSend p c))) sa x hchk hx
      rcases x with ⟨k, r⟩
      obtain ⟨hk, hr⟩ := hq
      have hCap : pqChalAnsBudget (pqPrfHmacAnsBridge.toQ (.inl (.inr (.spqrInitSend p c))) (k, r))
          ≤ 263700 := by
        have h14 := enc_nat_14_le
        change 2 * (BitCodec.encode (14 : Nat) ++ BitCodec.encode (k : Bytes) ++
            BitCodec.encode (r : Bytes)).length + 2 ^ 18 ≤ 263700
        simp only [List.length_append]
        rw [encode_bytes_len (k : Bytes), encode_bytes_len (r : Bytes)]
        change (k : Bytes).length ≤ 32 at hk
        change (r : Bytes).length ≤ 32 at hr
        omega
      have hlen : (layEnc sEnc (pqPrfHmacAnsBridge.codLay (.inl (.inr (.spqrInitSend p c)))) y).length
          ≤ 263700 :=
        prfHmac_hPA tightWidths (pqBaseSampFn w hw0)
          (.inl (.inr (.spqrInitSend p c))) (k, r) y hCap hy.1
      have hv := layAnsShp_vshpOK P' (pqPrfHmacAnsBridge.codLay _) hno y hlen
      dsimp only [evalQueryAnsShp]; exact hv
    | spqrInitRecv p c | aeadEnc p c m | aeadDec p c m
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
      exact hmWorstAns_vshpOK P' hW (.inl (.inr _)) sa x y hwf hx hchk hy.2
  · exact hmWorstAns_vshpOK P' hW (.inr m) sa x y hwf hx hchk hy.2

/-! ## §2. Structural `compCapsOK` Certificates -/

@[expose] def hmKmax (b : QueryBudget) : Nat :=
  max 400 (3 * b.q_total + 1)

@[expose] def noLoopsE {S : Sig} {O : Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .len a
  | _, _, .tconst a => noLoopsE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      noLoopsE a && noLoopsE b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      noLoopsE c && noLoopsE a && noLoopsE b
  | _, _, .appendL _ _ _ | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _
  | _, _, .foldrB _ _ _ _ => false

private theorem exprCapsOK_of_noLoops {K_max : Nat} {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) (h : noLoopsE e = true) :
    exprCapsOK K_max e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h; exact ⟨iha h1, ihb h2⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
      obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
      exact ⟨ihc h1, iha h2, ihb h3⟩
  | appendL _ _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
      exact Bool.noConfusion h

private theorem exprCapsOK_exprRename {K_max : Nat} {Γ Δ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (f : ∀ {x}, Var Γ x → Var Δ x) (e : Expr pqAtomicOps Γ t) :
    exprCapsOK K_max (exprRename f e) ↔ exprCapsOK K_max e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih => exact ih f
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb =>
      exact and_congr (iha f) (ihb f)
  | letE _ _ iha ihb => exact and_congr (iha f) (ihb _)
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      exact and_congr (ihc f) (and_congr (iha f) (ihb f))
  | caseOpt _ _ _ ihc iha ihb => exact and_congr (ihc f) (and_congr (iha f) (ihb _))
  | caseSum _ _ _ ihc iha ihb => exact and_congr (ihc f) (and_congr (iha _) (ihb _))
  | appendL _ _ _ iha ihb => exact and_congr Iff.rfl (and_congr (iha f) (ihb f))
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      exact and_congr Iff.rfl (and_congr (iha f) (ihb _))
  | foldrB _ _ _ _ ihl ihz ihf =>
      exact and_congr Iff.rfl (and_congr (ihl f) (and_congr (ihz f) (ihf _)))

private theorem compCapsOK_compRename {K_max N0 : Nat} {Γ Δ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (f : ∀ {x}, Var Γ x → Var Δ x)
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    compCapsOK K_max N0 (compRename f c) ↔ compCapsOK K_max N0 c := by
  induction c generalizing Δ with
  | ret e | query _ e => exact exprCapsOK_exprRename f e
  | sample _ e => exact and_congr Iff.rfl (exprCapsOK_exprRename f e)
  | bind _ _ ihc ihk => exact and_congr (ihc f) (ihk _)
  | ite b _ _ ihc ihd => exact and_congr (exprCapsOK_exprRename f b) (and_congr (ihc f) (ihd f))
  | caseOpt b _ _ ihc ihd => exact and_congr (exprCapsOK_exprRename f b) (and_congr (ihc f) (ihd _))
  | caseSum b _ _ ihc ihd => exact and_congr (exprCapsOK_exprRename f b) (and_congr (ihc _) (ihd _))
  | iter _ e _ ih => exact and_congr Iff.rfl (and_congr (exprCapsOK_exprRename f e) (ih _))
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      exact and_congr Iff.rfl (and_congr (exprCapsOK_exprRename f l) (ih _))
  | consumeFirstM _ l _ mk ih =>
      exact and_congr Iff.rfl (and_congr (exprCapsOK_exprRename f l)
        (and_congr (ih _) (exprCapsOK_exprRename _ mk)))
  | foldM _ l z _ ih =>
      exact and_congr Iff.rfl (and_congr (exprCapsOK_exprRename f l)
        (and_congr (exprCapsOK_exprRename f z) (ih _)))

@[expose] def legExprCapsOK (K_max : Nat) :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Expr pqxdhOps Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      legExprCapsOK K_max a ∧ legExprCapsOK K_max b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .len a
  | _, _, .tconst a => legExprCapsOK K_max a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      legExprCapsOK K_max c ∧ legExprCapsOK K_max a ∧ legExprCapsOK K_max b
  | _, _, .appendL K a b => K ≤ K_max ∧ legExprCapsOK K_max a ∧ legExprCapsOK K_max b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      K ≤ K_max ∧ legExprCapsOK K_max l ∧ legExprCapsOK K_max p
  | _, _, .foldrB K l z f =>
      K ≤ K_max ∧ legExprCapsOK K_max l ∧ legExprCapsOK K_max z ∧ legExprCapsOK K_max f

private theorem legExprCapsOK_of_noLoops {K_max : Nat} {Γ : List (Ty pqSig)}
    {t : Ty pqSig} (e : Expr pqxdhOps Γ t) (h : noLoopsE e = true) :
    legExprCapsOK K_max e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h; exact ⟨iha h1, ihb h2⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
      obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
      exact ⟨ihc h1, iha h2, ihb h3⟩
  | appendL _ _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
      exact Bool.noConfusion h

@[expose] def legPSampOK (N0 : Nat) : PSamp → Prop
  | .index M => M ≤ 2 * N0
  | _ => True

@[expose] def legCompCapsOK {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers) (K_max N0 : Nat) :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Comp pqxdhOps I Γ t → Prop
  | _, _, .ret e | _, _, .query _ e => legExprCapsOK K_max e
  | _, _, .sample s e => legPSampOK N0 (castLegacySamp hsmp s) ∧ legExprCapsOK K_max e
  | _, _, .bind c k => legCompCapsOK hsmp K_max N0 c ∧ legCompCapsOK hsmp K_max N0 k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      legExprCapsOK K_max b ∧ legCompCapsOK hsmp K_max N0 c ∧ legCompCapsOK hsmp K_max N0 d
  | _, _, .iter n e body => n ≤ 400 ∧ legExprCapsOK K_max e ∧ legCompCapsOK hsmp K_max N0 body
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
      K ≤ K_max ∧ legExprCapsOK K_max l ∧ legCompCapsOK hsmp K_max N0 p
  | _, _, .consumeFirstM K l p mk =>
      K ≤ K_max ∧ legExprCapsOK K_max l ∧ legCompCapsOK hsmp K_max N0 p ∧ legExprCapsOK K_max mk
  | _, _, .foldM K l z f =>
      K ≤ K_max ∧ legExprCapsOK K_max l ∧ legExprCapsOK K_max z ∧ legCompCapsOK hsmp K_max N0 f

private theorem exprCapsOK_mapOpExpr {K_max : Nat} {Γ : List (Ty pqAtomicSig)}
    (o : pqxdhOps.Op) (a : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o)))
    (ha : exprCapsOK K_max a) :
    exprCapsOK K_max (mapOpExpr o a) := by
  rcases o with o | o <;> cases o <;> exact ha

private theorem exprCapsOK_mapExpr {K_max : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (he : legExprCapsOK K_max e) :
    exprCapsOK K_max (mapExpr e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o a ih => exact exprCapsOK_mapOpExpr o _ (ih he)
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
      exact ⟨iha he.1, ihb he.2⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb => exact ⟨ihc he.1, iha he.2.1, ihb he.2.2⟩
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      exact ⟨he.1, iha he.2.1, ihb he.2.2⟩
  | foldrB _ _ _ _ ihl ihz ihf =>
      exact ⟨he.1, ihl he.2.1, ihz he.2.2.1, ihf he.2.2.2⟩

private theorem compCapsOK_mapSamp {K_max N0 : Nat} {Γ : List (Ty pqAtomicSig)}
    (s : PSamp) (hs : legPSampOK N0 s) :
    compCapsOK K_max N0 (mapSamp aiPrfHmac (Γ := Γ) s) := by
  cases s with
  | bool | index _ => exact ⟨hs, trivial⟩
  | bytes32 => exact ⟨⟨trivial, trivial⟩, exprCapsOK_of_noLoops _ rfl⟩
  | random64 => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, exprCapsOK_of_noLoops _ rfl⟩
  | drKey96 | msgKeys80 =>
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
        exprCapsOK_of_noLoops _ rfl⟩

private theorem compCapsOK_tlPrfHmac_mapQuery {K_max N0 : Nat} {Γ : List (Ty pqAtomicSig)}
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.dom g)))
    (he : exprCapsOK K_max e) :
    compCapsOK K_max N0 (tlPrfHmac.mapQuery g e) := by
  rcases g with t | m
  · cases t <;> exact he
  · exact he

private theorem compCapsOK_mapComp_tlPrfHmac {K_max N0 : Nat}
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t)
    (hc : legCompCapsOK tlPrfHmac.hsmp K_max N0 c) :
    compCapsOK K_max N0 (mapComp tlPrfHmac c) := by
  induction c with
  | ret e => exact exprCapsOK_mapExpr e hc
  | sample s _ => exact compCapsOK_mapSamp s hc.1
  | query g e => exact compCapsOK_tlPrfHmac_mapQuery g (mapExpr e) (exprCapsOK_mapExpr e hc)
  | bind _ _ ihc ihk => exact ⟨ihc hc.1, ihk hc.2⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      exact ⟨exprCapsOK_mapExpr b hc.1, ihc hc.2.1, ihd hc.2.2⟩
  | iter _ e _ ih => exact ⟨hc.1, exprCapsOK_mapExpr e hc.2.1, ih hc.2.2⟩
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      exact ⟨hc.1, exprCapsOK_mapExpr l hc.2.1, ih hc.2.2⟩
  | consumeFirstM _ l _ mk ih =>
      exact ⟨hc.1, exprCapsOK_mapExpr l hc.2.1, ih hc.2.2.1, exprCapsOK_mapExpr mk hc.2.2.2⟩
  | foldM _ l z _ ih =>
      exact ⟨hc.1, exprCapsOK_mapExpr l hc.2.1, exprCapsOK_mapExpr z hc.2.2.1, ih hc.2.2.2⟩

private theorem legCompCapsOK_liftPrimComp {K_max N0 : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t)
    (hc : legCompCapsOK rfl K_max N0 c) :
    legCompCapsOK (I := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface) tlPrfHmac.hsmp K_max N0
      (liftPrimComp c) := by
  induction c with
  | ret _ | query _ _ | sample _ _ => exact hc
  | bind _ _ ihc ihk => exact ⟨ihc hc.1, ihk hc.2⟩
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      exact ⟨hc.1, ihc hc.2.1, ihd hc.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      exact ⟨hc.1, hc.2.1, ih hc.2.2⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨hc.1, hc.2.1, ih hc.2.2.1, hc.2.2.2⟩
  | foldM _ _ _ _ ih => exact ⟨hc.1, hc.2.1, hc.2.2.1, ih hc.2.2.2⟩

private theorem compCapsOK_liftPrfHmac1 {K_max N0 : Nat} {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    (hc : legCompCapsOK tlPrfHmac.hsmp K_max N0 c)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    (he : exprCapsOK K_max e) :
    compCapsOK K_max N0 (liftPrfHmac1 c e) :=
  ⟨he, (compCapsOK_compRename _ _).mpr (compCapsOK_mapComp_tlPrfHmac c hc)⟩

private theorem exprCapsOK_liftExpr1 {K_max : Nat} {a b : Ty pqSig}
    (body : Expr pqxdhOps [a] b) (hb : legExprCapsOK K_max body)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (he : exprCapsOK K_max e) :
    exprCapsOK K_max (liftExpr1 body e) :=
  ⟨he, (exprCapsOK_exprRename _ _).mpr (exprCapsOK_mapExpr body hb)⟩

private theorem exprCapsOK_liftExpr2 {K_max : Nat} {a b c : Ty pqSig}
    (body : Expr pqxdhOps [a, b] c) (hb : legExprCapsOK K_max body)
    {Γ : List (Ty pqAtomicSig)} (e1 : Expr pqAtomicOps Γ (embedTy a))
    (e2 : Expr pqAtomicOps Γ (embedTy b))
    (h1 : exprCapsOK K_max e1) (h2 : exprCapsOK K_max e2) :
    exprCapsOK K_max (liftExpr2 body e1 e2) :=
  ⟨h2, (exprCapsOK_exprRename _ _).mpr h1, (exprCapsOK_exprRename _ _).mpr (exprCapsOK_mapExpr body hb)⟩

private theorem exprCapsOK_avlRebalanceStepE {K_max : Nat} {Γ : List (Ty pqAtomicSig)}
    (item : Expr pqAtomicOps Γ _) (acc : Expr pqAtomicOps Γ _)
    (hi : exprCapsOK K_max item) (ha : exprCapsOK K_max acc) :
    exprCapsOK K_max (avlRebalanceStepE item acc) := by
  have hj : ∀ {Δ} (a b : Expr pqAtomicOps Δ .nat),
      exprCapsOK K_max (joinHeightE a b) ↔ exprCapsOK K_max a ∧ exprCapsOK K_max b :=
    fun _ _ => ⟨fun h => h.1.1, fun ⟨h1, h2⟩ => ⟨⟨⟨h1, h2⟩, h2, h1⟩, trivial⟩⟩
  have hn : ∀ {Δ} (s : Expr pqAtomicOps Δ _) (i : Expr pqAtomicOps Δ .nat),
      exprCapsOK K_max (nodeHeightE s i) ↔ exprCapsOK K_max s ∧ exprCapsOK K_max i :=
    fun _ _ => Iff.rfl
  have hm : ∀ {Δ} (l r h : Expr pqAtomicOps Δ .nat),
      exprCapsOK K_max (mkShapeNodeE l r h) ↔
        exprCapsOK K_max l ∧ exprCapsOK K_max r ∧ exprCapsOK K_max h :=
    fun _ _ _ => Iff.rfl
  simp only [avlRebalanceStepE, hj, hn, hm, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    exprCapsOK, and_self, and_true]
  exact ⟨hi, ha⟩

private theorem compCapsOK_avlSearchB192C {K_max N0 cap : Nat} (hAvl : avlHeightCap cap ≤ 400)
    {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (B 192) V)) (keyE : Expr pqAtomicOps Γ (B 192))
    (ht : exprCapsOK K_max tblE) (hk : exprCapsOK K_max keyE) :
    compCapsOK K_max N0 (avlSearchB192C cap tblE keyE) :=
  ⟨⟨ht, hk⟩, ⟨hAvl, exprCapsOK_of_noLoops _ rfl, exprCapsOK_of_noLoops _ rfl,
    exprCapsOK_of_noLoops _ rfl, exprCapsOK_of_noLoops _ rfl⟩, exprCapsOK_of_noLoops _ rfl⟩

private theorem compCapsOK_avlSearchPair32C {K_max N0 cap : Nat} (hAvl : avlHeightCap cap ≤ 400)
    {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.prod (B 32) (B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (B 32) (B 32)))
    (ht : exprCapsOK K_max tblE) (hk : exprCapsOK K_max keyE) :
    compCapsOK K_max N0 (avlSearchPair32C cap tblE keyE) :=
  ⟨⟨ht, hk⟩, ⟨hAvl, exprCapsOK_of_noLoops _ rfl, exprCapsOK_of_noLoops _ rfl,
    exprCapsOK_of_noLoops _ rfl, exprCapsOK_of_noLoops _ rfl⟩, exprCapsOK_of_noLoops _ rfl⟩

private theorem compCapsOK_avlInsertAtPathC {K_max N0 cap : Nat}
    (hAvlK : avlHeightCap cap ≤ K_max)
    {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V)) (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V)
    (ht : exprCapsOK K_max tblE) (hp : exprCapsOK K_max pathE)
    (hk : exprCapsOK K_max keyE) (hv : exprCapsOK K_max valE) :
    compCapsOK K_max N0 (avlInsertAtPathC cap tblE pathE keyE valE) :=
  ⟨⟨⟨ht, hp⟩, hk, hv⟩, exprCapsOK_of_noLoops _ rfl,
    ⟨hAvlK, trivial, exprCapsOK_of_noLoops _ rfl, exprCapsOK_avlRebalanceStepE _ _ trivial trivial⟩,
    exprCapsOK_of_noLoops _ rfl⟩

private theorem compCapsOK_syncRoBothC {K_max N0 cap : Nat}
    (h1 : 1 ≤ K_max) (hAvl : avlHeightCap cap ≤ 400) (hAvlK : avlHeightCap cap ≤ K_max)
    {Γ : List (Ty pqAtomicSig)}
    (roL : Expr pqAtomicOps Γ _) (rootL : Expr pqAtomicOps Γ _) (roB : Expr pqAtomicOps Γ _)
    (hL1 : exprCapsOK K_max roL) (hL2 : exprCapsOK K_max rootL) (hB : exprCapsOK K_max roB) :
    compCapsOK K_max N0 (syncRoBothC cap roL rootL roB) :=
  ⟨⟨hL1, hL2, hB⟩,
   ⟨⟨trivial, trivial⟩, ⟨h1, trivial, trivial⟩, trivial, ⟨exprCapsOK_of_noLoops _ rfl,
     compCapsOK_avlSearchB192C hAvl _ _ (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
     trivial, compCapsOK_avlInsertAtPathC hAvlK _ _ _ _
       (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl)
       (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl), trivial⟩⟩,
   ⟨⟨trivial, trivial⟩, ⟨h1, trivial, trivial⟩, trivial, ⟨exprCapsOK_of_noLoops _ rfl,
     compCapsOK_avlSearchPair32C hAvl _ _ (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
     trivial, compCapsOK_avlInsertAtPathC hAvlK _ _ _ _
       (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl)
       (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl), trivial⟩⟩,
   trivial, trivial⟩

private theorem compCapsOK_roFixedShadowArmC {K_max N0 cap : Nat}
    (hAvl : avlHeightCap cap ≤ 400) (hAvlK : avlHeightCap cap ≤ K_max)
    {Γ : List (Ty pqAtomicSig)} (fsE : Expr pqAtomicOps Γ _) (secE : Expr pqAtomicOps Γ _)
    (hf : exprCapsOK K_max fsE) (hs : exprCapsOK K_max secE) :
    compCapsOK K_max N0 (roFixedShadowArmC aiPrfHmac cap fsE secE) :=
  ⟨⟨hf, hs⟩,
   exprCapsOK_liftExpr1 (K_max := K_max) _ (legExprCapsOK_of_noLoops _ rfl) _ (exprCapsOK_of_noLoops _ rfl),
   exprCapsOK_of_noLoops _ rfl,
   ⟨⟨exprCapsOK_liftExpr1 (K_max := K_max) _ (legExprCapsOK_of_noLoops _ rfl) _ (exprCapsOK_of_noLoops _ rfl),
     exprCapsOK_of_noLoops _ rfl⟩,
    compCapsOK_avlSearchB192C hAvl _ _ (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
    exprCapsOK_of_noLoops _ rfl,
    ⟨compCapsOK_mapSamp .drKey96 trivial,
     compCapsOK_avlInsertAtPathC hAvlK _ _ _ _
       (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl)
       (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
     exprCapsOK_of_noLoops _ rfl⟩,
    exprCapsOK_of_noLoops _ rfl⟩,
   ⟨exprCapsOK_of_noLoops _ rfl,
    by dsimp only [fixedSetRoCacheE]
       exact exprCapsOK_liftExpr2 (K_max := K_max) _ (legExprCapsOK_of_noLoops _ rfl) _ _
         (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
    exprCapsOK_of_noLoops _ rfl⟩⟩

private theorem compCapsOK_roRootFixedShadowArmC {K_max N0 cap : Nat}
    (hAvl : avlHeightCap cap ≤ 400) (hAvlK : avlHeightCap cap ≤ K_max)
    {Γ : List (Ty pqAtomicSig)} (fsE : Expr pqAtomicOps Γ _) (inpE : Expr pqAtomicOps Γ _)
    (hf : exprCapsOK K_max fsE) (hi : exprCapsOK K_max inpE) :
    compCapsOK K_max N0 (roRootFixedShadowArmC aiPrfHmac cap fsE inpE) :=
  ⟨⟨hf, hi⟩,
   exprCapsOK_liftExpr1 (K_max := K_max) _ (legExprCapsOK_of_noLoops _ rfl) _ (exprCapsOK_of_noLoops _ rfl),
   exprCapsOK_of_noLoops _ rfl,
   ⟨⟨exprCapsOK_liftExpr1 (K_max := K_max) _ (legExprCapsOK_of_noLoops _ rfl) _ (exprCapsOK_of_noLoops _ rfl),
     exprCapsOK_of_noLoops _ rfl⟩,
    compCapsOK_avlSearchPair32C hAvl _ _ (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
    exprCapsOK_of_noLoops _ rfl,
    ⟨⟨compCapsOK_mapSamp .bytes32 trivial, compCapsOK_mapSamp .bytes32 trivial,
      exprCapsOK_of_noLoops _ rfl⟩,
     compCapsOK_avlInsertAtPathC hAvlK _ _ _ _
       (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl)
       (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
     exprCapsOK_of_noLoops _ rfl⟩,
    exprCapsOK_of_noLoops _ rfl⟩,
   ⟨exprCapsOK_of_noLoops _ rfl,
    by dsimp only [fixedSetRootRoCacheE]
       exact exprCapsOK_liftExpr2 (K_max := K_max) _ (legExprCapsOK_of_noLoops _ rfl) _ _
         (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
    exprCapsOK_of_noLoops _ rfl⟩⟩

private theorem compCapsOK_shadowArmC {K_max N0 : Nat} {a σR sh r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: Γ) (.prod r σR))
    (h : compCapsOK K_max N0 arm) :
    compCapsOK K_max N0 (shadowArmC (sh := sh) arm) :=
  ⟨trivial, (compCapsOK_compRename _ _).mpr h, trivial, trivial, trivial⟩

private theorem compCapsOK_shadowFstC {K_max N0 : Nat} {σR sh r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqPrfHmacIface (σR :: Γ) r)
    (h : compCapsOK K_max N0 c) :
    compCapsOK K_max N0 (shadowFstC (sh := sh) c) :=
  ⟨trivial, (compCapsOK_compRename _ _).mpr h⟩

private theorem compCapsOK_shadowInitC {K_max N0 : Nat} {u σR sh : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ (.prod u σR))
    (sh0 : Expr pqAtomicOps (.prod u σR :: Γ) sh)
    (hc : compCapsOK K_max N0 c) (hs : exprCapsOK K_max sh0) :
    compCapsOK K_max N0 (shadowInitC c sh0) :=
  ⟨hc, trivial, trivial, hs⟩

private theorem compCapsOK_shadowBindC {K_max N0 : Nat} {a σR sh t r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfHmacIface (t :: a :: σR :: Γ) (.prod r σR))
    (hpre : compCapsOK K_max N0 pre) (hpost : compCapsOK K_max N0 post) :
    compCapsOK K_max N0 (shadowBindC pre post) :=
  ⟨trivial, trivial, (compCapsOK_compRename _ _).mpr hpre,
   ⟨trivial, (compCapsOK_compRename _ _).mpr hpost⟩, trivial, trivial, trivial⟩

/-! ### Legacy `Comp pqxdhOps` combinators -/

local macro "nl" : term => `(legExprCapsOK_of_noLoops _ rfl)

private theorem leg_findHonestC {K_max N0 K : Nat} {S : Setup} (hK : K ≤ K_max)
    {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ _)
    (hik : legExprCapsOK K_max ik) :
    legCompCapsOK rfl K_max N0 (findHonestC S K st ik) :=
  ⟨hik, le_trans (Nat.min_le_left _ _) hK, nl, nl, nl, nl⟩

private theorem leg_findHonestHC {K_max N0 K : Nat} {S : Setup} (hK : K ≤ K_max)
    {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ _)
    (hik : legExprCapsOK K_max ik) :
    legCompCapsOK rfl K_max N0 (findHonestHC S K st ik) :=
  ⟨hik, le_trans (Nat.min_le_left _ _) hK, nl, nl, nl⟩

private theorem leg_isAdvRegC {K_max N0 K : Nat} (hK : K ≤ K_max)
    {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ _)
    (hpk : legExprCapsOK K_max pk) :
    legCompCapsOK rfl K_max N0 (isAdvRegC K st pk) :=
  ⟨hpk, hK, nl, nl⟩

private theorem leg_isGameSpkHC {K_max N0 K : Nat} {S : Setup} (hK : K ≤ K_max)
    {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ _)
    (hpk : legExprCapsOK K_max pk) :
    legCompCapsOK rfl K_max N0 (isGameSpkHC S K st pk) :=
  ⟨hpk, le_trans (Nat.min_le_left _ _) hK, nl, nl, nl⟩

private theorem leg_isGameOpkHC {K_max N0 K : Nat} {S : Setup} (hK : K ≤ K_max)
    {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ _)
    (hpk : legExprCapsOK K_max pk) :
    legCompCapsOK rfl K_max N0 (isGameOpkHC S K st pk) :=
  ⟨hpk, le_trans (Nat.min_le_left _ _) hK, nl, nl, nl⟩

private theorem leg_koskBundleOkHC {K_max N0 K : Nat} {S : Setup} (hK : K ≤ K_max)
    {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    legCompCapsOK rfl K_max N0 (koskBundleOkHC S K st bu : Comp pqxdhOps pqPrimIface Δ _) :=
  ⟨leg_findHonestHC hK st _ nl, leg_isAdvRegC hK st _ nl,
   leg_isGameSpkHC hK st _ nl, leg_isAdvRegC hK st _ nl,
   nl, nl, leg_isGameOpkHC hK st _ nl, leg_isAdvRegC hK st _ nl, nl⟩

private theorem leg_koskSenderOkC {K_max N0 K : Nat} {S : Setup} (hK : K ≤ K_max)
    {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ _)
    (hik : legExprCapsOK K_max ik) :
    legCompCapsOK rfl K_max N0 (koskSenderOkC S K st ik) :=
  ⟨hik, leg_findHonestC hK st _ nl, leg_isAdvRegC hK st _ nl, nl⟩

private theorem leg_checkBundleProvenanceExactHC {K_max N0 K : Nat} {S : Setup} (hK : K ≤ K_max)
    {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    legCompCapsOK rfl K_max N0 (checkBundleProvenanceExactHC S K st bu : Comp pqxdhOps pqPrimIface Δ _) :=
  ⟨leg_findHonestHC hK st _ nl, nl, nl, nl, ⟨hK, nl, nl⟩, ⟨hK, nl, nl⟩,
   ⟨nl, nl, nl, le_trans (Nat.min_le_left _ _) hK, nl, nl, nl⟩, nl⟩

private theorem leg_spkHonIdealFromPeerHC {K_max N0 K : Nat} {S : Setup} (hK : K ≤ K_max)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} (st : Var Γ₁ authStateTy)
    (pp : Var Γ₂ (.opt (.prod .nat principalEntryTy))) (bu : Var Γ₃ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    legCompCapsOK rfl K_max N0 (spkHonIdealFromPeerHC S K st pp bu : Comp pqxdhOps pqPrimIface Δ _) :=
  ⟨nl, nl, nl, nl, nl, le_trans (Nat.min_le_left _ _) hK, nl, nl, nl⟩

private theorem leg_hkdfRoC {K_max N0 K : Nat} (hK : K ≤ K_max)
    {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ] (sec : Expr pqxdhOps Δ _)
    (hsec : legExprCapsOK K_max sec) :
    legCompCapsOK rfl K_max N0 (hkdfRoC K st sec) :=
  ⟨hsec, ⟨hK, nl, nl⟩, ⟨⟨trivial, trivial⟩, nl⟩, nl⟩

private theorem leg_rootRoC {K_max N0 K : Nat} (hK : K ≤ K_max)
    {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ] (rk dh : Expr pqxdhOps Δ _)
    (hrk : legExprCapsOK K_max rk) (hdh : legExprCapsOK K_max dh) :
    legCompCapsOK rfl K_max N0 (rootRoC K st rk dh) :=
  ⟨⟨hrk, hdh⟩, ⟨hK, nl, nl⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, nl⟩, nl⟩

private theorem leg_matchIdealHC {K_max N0 : Nat}
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    (ikB : Var Γ₁ _) (spkB : Var Γ₂ _) (opkB? : Var Γ₃ _) (pqspkB : Var Γ₄ _)
    (hdr : Var Γ₅ _) (s : Var Γ₆ _)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    legCompCapsOK rfl K_max N0 (matchIdealHC ikB spkB opkB? pqspkB hdr s : Comp pqxdhOps pqPrimIface Δ _) :=
  ⟨nl, nl, nl, nl, ⟨nl, ⟨nl, nl, nl⟩, nl, nl, nl, nl⟩, nl, nl, nl⟩

private theorem leg_hmKeyIdC {K_max N0 K : Nat} (hK : K ≤ K_max) {Δ : List PT}
    (a : Expr pqxdhOps Δ _) (ha : legExprCapsOK K_max a) :
    legCompCapsOK rfl K_max N0 (hmKeyIdC K a) :=
  ⟨ha, nl, nl, ⟨hK, nl, nl⟩, ⟨⟨trivial, trivial⟩, nl, nl⟩, nl⟩

private theorem leg_encPostC {K_max N0 K : Nat} (hK : K ≤ K_max) {Δ : List PT}
    (a : Expr pqxdhOps Δ _) (ha : legExprCapsOK K_max a) :
    legCompCapsOK rfl K_max N0 (encPostC K a) :=
  ⟨ha, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl,
   nl, nl, nl, ⟨hK, nl, nl, nl⟩, nl, nl, hK, nl, nl⟩

private theorem leg_hmEncPreIdC {K_max N0 K : Nat} (hK : K ≤ K_max) {Δ : List PT}
    (a : Expr pqxdhOps Δ _) (ha : legExprCapsOK K_max a) :
    legCompCapsOK rfl K_max N0 (hmEncPreIdC K a) :=
  ⟨ha, nl, nl, nl, nl, nl, ⟨hK, nl, nl⟩,
   ⟨leg_hmKeyIdC hK _ nl, nl, nl, nl, nl, nl, nl,
    ⟨⟨trivial, trivial⟩, nl⟩, nl, nl, nl⟩,
   nl⟩

private theorem leg_hmForgeIdC {K_max N0 K : Nat} (hK : K ≤ K_max) {Δ : List PT}
    (a : Expr pqxdhOps Δ _) (ha : legExprCapsOK K_max a) :
    legCompCapsOK rfl K_max N0 (hmForgeIdC K a) :=
  ⟨ha, nl, nl, nl, nl, nl, ⟨⟨hK, nl, nl⟩, nl, nl⟩, nl,
   leg_hmKeyIdC hK _ nl, nl, nl, nl, nl, ⟨⟨hK, nl, nl⟩, nl, nl⟩,
   nl, ⟨nl, nl, nl, nl⟩, nl⟩

private theorem leg_forgeRetIdC {K_max N0 K : Nat} (hK : K ≤ K_max) {Γ₁ Δ : List PT}
    (fc : Var Γ₁ _) [Ext Γ₁ Δ] (idx : Expr pqxdhOps Δ _) (cache' : Expr pqxdhOps Δ _)
    (hi : legExprCapsOK K_max idx) (hc : legExprCapsOK K_max cache') :
    legCompCapsOK rfl K_max N0 (forgeRetIdC K fc idx cache') :=
  ⟨⟨hi, hc⟩, leg_hmForgeIdC hK _ nl, nl⟩

private theorem leg_finishIntHC {K_max N0 : Nat} {Γ₁ Δ : List PT}
    (sh : Var Γ₁ idealShadowTy) [Ext Γ₁ Δ] (a : Expr pqxdhOps Δ _)
    (ha : legExprCapsOK K_max a) :
    legCompCapsOK rfl K_max N0 (finishIntHC sh a) :=
  ⟨ha, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl,
   nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl,
   nl, nl, ⟨nl, nl, nl, nl⟩, nl, nl, nl, nl, nl⟩

private theorem leg_intSendPrepKC {K_max N0 K_on K_ro : Nat} {S : Setup}
    (hKon : K_on ≤ K_max) (hKro : K_ro ≤ K_max) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    legCompCapsOK rfl K_max N0 (intSendPrepKC S K_on K_ro opk fhst x : Comp pqxdhOps pqPrimIface Δ _) := by
  cases opk <;>
  exact ⟨nl, nl, nl, nl, nl, nl, nl, nl, ⟨hKon, nl, nl⟩, nl, ⟨hKon, nl, nl⟩, nl, nl,
    leg_findHonestHC hKon _ _ nl, nl, nl, nl, nl, leg_koskBundleOkHC hKon _ _,
    nl, nl, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
    nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl,
    leg_checkBundleProvenanceExactHC hKon _ _,
    leg_spkHonIdealFromPeerHC hKon _ _ _, nl, nl, nl, nl, nl, nl, nl, nl, nl,
    ⟨nl, ⟨⟨trivial, trivial⟩, nl⟩, leg_hkdfRoC hKro _ _ nl⟩, nl, nl,
    ⟨nl, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, nl⟩, leg_rootRoC hKro _ _ _ nl nl⟩,
    nl, nl, nl, ⟨nl, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, nl⟩, nl, nl, nl⟩,
    nl, nl, nl, nl, nl, nl, nl, nl, nl⟩

private theorem leg_hmSendTailHC {K_max N0 K_on : Nat} {S : Setup} (hKon : K_on ≤ K_max)
    (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ sendQTy) (p : Var Γ₅ intPrepTy) (sh : Var Γ₆ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    legCompCapsOK rfl K_max N0 (hmSendTailHC S K_on opk jt fhst mst x p sh : Comp pqxdhOps pqPrimIface Δ _) := by
  cases opk <;>
  exact ⟨nl, nl, nl, nl, nl, nl,
    ⟨leg_hmEncPreIdC hKon _ nl, nl, ⟨leg_finishIntHC _ _ nl, nl⟩, nl⟩,
    nl, nl, leg_finishIntHC _ _ nl, nl⟩

private theorem leg_hmSendKC {K_max N0 K_on K_ro : Nat} {S : Setup}
    (hKon : K_on ≤ K_max) (hKro : K_ro ≤ K_max) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    legCompCapsOK rfl K_max N0 (hmSendKC S K_on K_ro opk jt fhst mst x sh : Comp pqxdhOps pqPrimIface Δ _) := by
  cases opk <;>
  exact ⟨nl, nl, leg_intSendPrepKC hKon hKro _ fhst x, nl, nl,
    leg_hmSendTailHC hKon _ jt fhst mst x .zero sh⟩

private theorem leg_hmRecvPrepC {K_max N0 K_on : Nat} {S : Setup} (hKon : K_on ≤ K_max)
    (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    legCompCapsOK rfl K_max N0 (hmRecvPrepC S K_on opk fhst x : Comp pqxdhOps pqPrimIface Δ _) := by
  cases opk
  · exact ⟨nl, nl, nl, nl, nl, nl, nl, ⟨hKon, nl, nl⟩, nl, leg_koskSenderOkC hKon _ _ nl,
      nl, nl, ⟨hKon, nl, nl⟩, nl, ⟨hKon, nl, nl⟩, nl, nl, nl, nl,
      nl, nl, ⟨nl, nl, nl, ⟨hKon, nl, nl⟩, nl, nl⟩,
      nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl,
      ⟨nl, nl, nl, nl⟩, nl, leg_findHonestC hKon _ _ nl, nl⟩
  · exact ⟨nl, nl, nl, nl, nl, nl, nl, ⟨hKon, nl, nl⟩, nl, leg_koskSenderOkC hKon _ _ nl,
      nl, nl, ⟨hKon, nl, nl⟩, nl, ⟨hKon, nl, nl⟩, nl, nl, nl,
      ⟨⟨hKon, nl, nl⟩, nl, nl, nl, nl⟩,
      nl, nl, ⟨nl, nl, nl, ⟨hKon, nl, nl⟩, nl, nl⟩,
      nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl,
      ⟨nl, nl, nl, nl⟩, nl, leg_findHonestC hKon _ _ nl, nl⟩

private theorem leg_hmSchedPrepKC {K_max N0 K_on K_ro : Nat} {S : Setup}
    (hKon : K_on ≤ K_max) (hKro : K_ro ≤ K_max) {Γ₀ Δ : List PT}
    (sh : Var Γ₀ idealShadowTy) [Ext Γ₀ Δ] (a : Expr pqxdhOps Δ schedPrepArgsTy)
    (ha : legExprCapsOK K_max a) :
    legCompCapsOK rfl K_max N0 (hmSchedPrepKC S K_on K_ro sh a) :=
  ⟨ha, nl, nl, nl, nl, nl, nl, nl, nl, leg_findHonestC hKon _ _ nl,
   nl, nl, nl, nl, ⟨le_trans (Nat.min_le_left _ _) hKon, nl, leg_matchIdealHC _ _ _ _ _ _⟩,
   nl, nl, ⟨nl, ⟨nl, ⟨⟨trivial, trivial⟩, nl⟩, nl⟩, leg_hkdfRoC hKro _ _ nl⟩,
   nl, nl, nl, ⟨nl, nl, nl, nl, nl⟩,
   ⟨nl, ⟨nl, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, nl⟩,
     ⟨nl, nl, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, nl⟩⟩, leg_rootRoC hKro _ _ _ nl nl⟩,
   nl, nl, nl,
   ⟨nl, ⟨nl, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, nl⟩,
     ⟨nl, nl, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, nl⟩⟩, nl, nl, nl⟩,
   nl, nl, nl, nl, nl, nl⟩

private theorem leg_hmSchedFinC {K_max N0 K_on : Nat} {S : Setup} (hKon : K_on ≤ K_max)
    {Δ : List PT} (a : Expr pqxdhOps Δ schedFinArgsTy) (ha : legExprCapsOK K_max a) :
    legCompCapsOK rfl K_max N0 (hmSchedFinC S K_on a) :=
  ⟨ha, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl, nl,
   nl, nl, nl, nl,
   ⟨nl, leg_forgeRetIdC hKon _ _ _ nl nl, nl,
    ⟨nl, nl, leg_forgeRetIdC hKon _ _ _ nl nl⟩,
    nl, ⟨⟨hKon, nl, nl⟩, leg_forgeRetIdC hKon _ _ _ nl nl, leg_forgeRetIdC hKon _ _ _ nl nl⟩,
    leg_forgeRetIdC hKon _ _ _ nl nl⟩,
   nl, nl, nl, nl, nl⟩

private theorem leg_hmSchedKC {K_max N0 K_on K_ro : Nat} {S : Setup}
    (hKon : K_on ≤ K_max) (hKro : K_ro ≤ K_max) {Γ₀ Δ : List PT}
    (sh : Var Γ₀ idealShadowTy) [Ext Γ₀ Δ] (a : Expr pqxdhOps Δ schedArgsTy)
    (ha : legExprCapsOK K_max a) :
    legCompCapsOK rfl K_max N0 (hmSchedKC S K_on K_ro sh a) :=
  ⟨ha, nl, nl, nl, nl, nl, leg_hmSchedPrepKC hKon hKro sh _ nl, nl, nl,
   leg_hmSchedFinC hKon _ nl⟩

private theorem leg_hmRecvTailKC {K_max N0 K_on K_ro : Nat} {S : Setup}
    (hKon : K_on ≤ K_max) (hKro : K_ro ≤ K_max) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy) (sh : Var Γ₆ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    legCompCapsOK rfl K_max N0 (hmRecvTailKC S K_on K_ro opk jt fhst mst x d sh : Comp pqxdhOps pqPrimIface Δ _) := by
  cases opk
  · exact ⟨nl, nl, nl, nl, nl, nl, nl, nl, nl, leg_hmSchedKC hKon hKro sh _ nl,
      nl, nl, nl, nl, nl⟩
  · refine ⟨nl, nl, nl, nl, nl, nl, nl, nl, nl, leg_hmSchedKC hKon hKro sh _ nl,
      nl, nl, nl, ?_, nl⟩
    dsimp only [finErasedE, ↓reduceIte]
    exact ⟨nl, nl, nl, ⟨nl, nl, nl, nl, ⟨hKon, nl, nl⟩, nl⟩, nl⟩

private theorem leg_hmRecvKC {K_max N0 K_on K_ro : Nat} {S : Setup}
    (hKon : K_on ≤ K_max) (hKro : K_ro ≤ K_max) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ recvQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    legCompCapsOK rfl K_max N0 (hmRecvKC S K_on K_ro opk jt fhst mst x sh : Comp pqxdhOps pqPrimIface Δ _) :=
  ⟨leg_hmRecvPrepC hKon opk fhst x, nl, nl, leg_hmRecvTailKC hKon hKro opk jt fhst mst x .zero sh, nl⟩

private theorem leg_hmPostRunC {K_max N0 K_on : Nat} (hKon : K_on ≤ K_max)
    {Δ : List PT} (jt : Var Δ .nat) (pre : Var Δ _) (sh : Var Δ idealShadowTy) :
    legCompCapsOK (I := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface) tlPrfHmac.hsmp K_max N0
      (hmPostRunC K_on jt pre sh) :=
  ⟨nl, nl, ⟨nl, nl, nl⟩,
   legCompCapsOK_liftPrimComp _
     ⟨nl, nl, nl, nl, nl, nl, nl, nl, nl, leg_encPostC hKon _ nl, leg_finishIntHC sh _ nl, nl⟩,
   nl⟩

theorem hmCanon_capsOK (S : Setup) (b : QueryBudget) (hq192 : b.q_total ≤ 2 ^ 192) :
    let F := AuthKindFuels.ofBudget S b
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).init) ∧
    compCapsOK (hmKmax b) (hmN0 S b)
      (canonPrfHmacC tightWidths (shadowFstC (sh := shA) (Γ := [.bool]) (prfHmacKindFinishC F))) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm1 S F)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm2 S F)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm3 S F)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm4 S F)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm5 S F)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm6 S F)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm7 S F)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm8 S F)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm9 S F)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm10 S F)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm11 S)) ∧
    compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmArm12 S)) := by
  intro F
  have h1K : 1 ≤ hmKmax b := le_trans (by decide) (le_max_left 400 _)
  have hKon : F.K_on ≤ hmKmax b := by
    have := AuthKindFuels.K_on_le_q_total S b
    have := le_max_right 400 (3 * b.q_total + 1)
    dsimp only [F, hmKmax]; omega
  have hKro : F.K_ro ≤ hmKmax b := by
    have := AuthKindFuels.K_ro_le_q_total S b
    have := le_max_right 400 (3 * b.q_total + 1)
    dsimp only [F, hmKmax]; omega
  have hKcapLt : F.K_cap < 2 ^ 195 := by
    have : F.M_off ≤ b.q_total := Nat.min_le_right _ _
    have : F.M_on ≤ b.q_total := Nat.min_le_right _ _
    change F.M_off + 2 * F.M_on + 1 < 2 ^ 195; omega
  have hAvl : avlHeightCap F.K_cap ≤ 400 := by
    have := bits_le_of_lt_two_pow (by decide) hKcapLt
    unfold avlHeightCap; omega
  have hAvlK : avlHeightCap F.K_cap ≤ hmKmax b := le_trans hAvl (le_max_left 400 _)
  have hSampInit : min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot ≤ 2 * hmN0 S b := by
    have := Nat.min_le_left b.q_total S.N_send_tot
    have := Nat.min_le_left b.q_total S.N_recv_tot
    have := le_max_right 1 b.q_total
    dsimp only [hmN0]; omega
  have hOnArm : ∀ {arg : Ty pqSig}
      (preStep : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
        [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ],
        Var Γ₁ .nat → Var Γ₂ authHybridStateFixedTy → Var Γ₃ muStTy →
        Var Γ₄ arg → Var Γ₅ idealShadowTy → Comp pqxdhOps pqPrimIface Δ hmPreHTy),
      (∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
        [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
        (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
        (x : Var Γ₄ arg) (sh : Var Γ₅ idealShadowTy),
        legCompCapsOK rfl (hmKmax b) (hmN0 S b) (preStep (Δ := Δ) jt fhst mst x sh)) →
      compCapsOK (hmKmax b) (hmN0 S b) (canonPrfHmacC tightWidths (hmOnlineArmC S F preStep)) := by
    intro arg preStep hPre
    apply compCapsOK_canonPrfHmacC
    apply compCapsOK_shadowBindC
    · apply compCapsOK_liftPrfHmac1
      · refine ⟨nl, nl, nl, nl, nl, nl, ?_, leg_hmPostRunC hKon _ _ _⟩
        apply legCompCapsOK_liftPrimComp
        exact hPre _ _ _ _ _
      · exact exprCapsOK_of_noLoops _ rfl
    · exact ⟨compCapsOK_syncRoBothC h1K hAvl hAvlK _ _ _
        (exprCapsOK_liftExpr1 (K_max := hmKmax b) _ (legExprCapsOK_of_noLoops _ rfl) _ (exprCapsOK_of_noLoops _ rfl))
        (exprCapsOK_liftExpr1 (K_max := hmKmax b) _ (legExprCapsOK_of_noLoops _ rfl) _ (exprCapsOK_of_noLoops _ rfl))
        trivial,
        exprCapsOK_of_noLoops _ rfl⟩
  have hBaseArm : ∀ {arg : Ty pqSig}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF),
      (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ arg),
        legCompCapsOK rfl (hmKmax b) (hmN0 S b) (step (Δ := Δ) fhst x)) →
      compCapsOK (hmKmax b) (hmN0 S b)
        (canonPrfHmacC tightWidths
          (shadowArmC (sh := shA) (Γ := [(authCodec S).Q]) (hmBaseArmC S step))) := by
    intro arg step hStep
    apply compCapsOK_canonPrfHmacC
    apply compCapsOK_shadowArmC
    refine ⟨?_, exprCapsOK_of_noLoops _ rfl⟩
    apply compCapsOK_liftPrfHmac1
    · apply legCompCapsOK_liftPrimComp
      exact ⟨nl, nl, hStep _ _⟩
    · exact exprCapsOK_of_noLoops _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    hOnArm _ (fun _ _ _ _ _ => leg_hmSendKC hKon hKro true _ _ _ _ _),
    hOnArm _ (fun _ _ _ _ _ => leg_hmSendKC hKon hKro false _ _ _ _ _),
    hOnArm _ (fun _ _ _ _ _ => leg_hmRecvKC hKon hKro true _ _ _ _ _),
    hOnArm _ (fun _ _ _ _ _ => leg_hmRecvKC hKon hKro false _ _ _ _ _),
    ?_, ?_, ?_, ?_⟩
  · apply compCapsOK_canonPrfHmacC
    apply compCapsOK_shadowInitC
    · refine ⟨?_, exprCapsOK_of_noLoops _ rfl⟩
      apply compCapsOK_mapComp_tlPrfHmac
      exact ⟨⟨hSampInit, trivial⟩, ⟨trivial, trivial⟩, nl⟩
    · trivial
  · apply compCapsOK_canonPrfHmacC
    apply compCapsOK_shadowFstC
    refine ⟨trivial, (compCapsOK_compRename _ _).mpr ?_⟩
    apply compCapsOK_mapComp_tlPrfHmac
    exact ⟨nl, nl, nl,
      ⟨hKon, nl, nl⟩,
      ⟨hKon, nl, nl, ⟨hKon, nl, nl⟩, nl, nl⟩,
      ⟨hKon, nl, ⟨nl, ⟨trivial, trivial⟩, nl⟩, nl, hKon, nl, nl⟩,
      nl, nl, hKon, nl, nl⟩
  · exact hBaseArm _ fun _ _ => ⟨nl, nl, nl, ⟨hKon, nl, nl⟩, nl, ⟨trivial, trivial⟩, nl, nl⟩
  · exact hBaseArm _ fun _ _ =>
      ⟨nl, nl, nl, ⟨hKon, nl, nl⟩, nl, nl, ⟨⟨nl, nl, ⟨hKon, nl, nl⟩, nl⟩, nl⟩, nl⟩
  · exact hBaseArm _ fun _ _ => ⟨nl, nl, nl, ⟨hKon, nl, nl⟩, nl, ⟨hKon, nl, nl⟩, nl,
      ⟨trivial, trivial⟩, nl, ⟨trivial, trivial⟩, nl, ⟨trivial, trivial⟩, nl,
      ⟨trivial, trivial⟩, nl, nl⟩
  · exact hBaseArm _ fun _ _ => ⟨nl, nl, nl, ⟨hKon, nl, nl⟩, nl, ⟨trivial, trivial⟩, nl, nl⟩
  · apply compCapsOK_canonPrfHmacC
    apply compCapsOK_shadowArmC
    exact ⟨compCapsOK_roFixedShadowArmC hAvl hAvlK _ _
      (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl), exprCapsOK_of_noLoops _ rfl⟩
  · apply compCapsOK_canonPrfHmacC
    apply compCapsOK_shadowArmC
    exact ⟨compCapsOK_roRootFixedShadowArmC hAvl hAvlK _ _
      (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl), exprCapsOK_of_noLoops _ rfl⟩
  · apply compCapsOK_canonPrfHmacC
    apply compCapsOK_shadowArmC
    exact ⟨exprCapsOK_of_noLoops _ rfl, exprCapsOK_of_noLoops _ rfl⟩
  · exact hBaseArm _ fun _ _ => ⟨nl, nl, nl, nl, nl, nl, nl, nl⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps
