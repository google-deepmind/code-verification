/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhCompQFitRestrict
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# `canonAuTGdhR` handle: `AuSigShortDom` queries under `auTGdhShortAns` (`AuthGdhDynXShort`)

Untrusted, proof-side only.

Re-certifies the 12 `handle` arms with the tight query checker (`tight = true`) at the lowered
`spqrInitSend` output cap `29300` bytes (`auGdhLowCapG`), so every issued query satisfies
`AuSigShortDom`. The lowered cap is justified under `auTGdhShortAns`: a `spqrInitSend` query with
`32`-byte arguments has `pqChalAnsBudget ≤ 263320 ≤ 29300 * 9` (`auGdhLowCapG_of_shortAns`), and
`compQFit_restrict_ans` moves the fit from the lowered-cap guard to `auTGdhShortAns`.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXShort

open _root_.SignalPqxdh (AuthQuery QueryBudget Setup primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.ReductionDsl (Env Expr Ty pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1gArm_initPrin
  a1gArm_corrupt a1gArm_genOPK a1gArm_recv a1gArm_roQuery a1gArm_revealDh a1gArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_sendH
  a1gArm_genSPKH a1gArm_roRootQueryH a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigShortDom AuSigQArgInv CheckPostGen
  NatLN checkCompPost auSigQShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auGdhStShp auGdhHdlPostShp
  auTGdhShortAns auTGdhN0 AuTGdhStOK checkPostGen_dispatchAuthQ_gdh exists_bigW
  auGdh_envLevCapOk_handle auGdh_compLNOk_handle canonKiTruncQuery_gsupp_leafG auTGdhD)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep (qcap_setup_le_N0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev (auTGdh_qencLev auTGdh_qencLN)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auPTagCapG nativeAnsAG
  layEnc_le_of_shortAnsAt)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  CanonWidths canonAuthPTagQuery canonAuthSigDdhQuery canonAuthPTag tightWidths widenAeadDom
  widenPBE_eval widenSpqrRecvDom PBT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthSigDdhTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR canonAuTruncQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqChalAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)

/-! ## Lowered per-tag answer cap -/

/-- `auAuthSigDdhCapG authAnsCap` with the `spqrInitSend` cap lowered to `29300 * 9` bits. -/
@[expose] def auGdhLowCapG : pqAuthSigAndDdhIface.Tag → ℕ
  | .inl (.inr (.spqrInitSend _ _)) => 29300 * 9
  | g => auAuthSigDdhCapG authAnsCap g

theorem auGdhLowCapG_send (p c) :
    auGdhLowCapG (.inl (.inr (.spqrInitSend p c))) ≤ 29300 * 9 := le_rfl

theorem auGdhLowCapG_le (g : pqAuthSigAndDdhIface.Tag) :
    auGdhLowCapG g ≤ auAuthSigDdhCapG authAnsCap g := by
  rcases g with (pt | ft) | (_ | ⟨⟩)
  · cases pt <;> exact le_rfl
  · cases ft <;> first
      | exact le_rfl
      | (simp only [auGdhLowCapG, auAuthSigDdhCapG, auPTagCapG, authAnsCap]; norm_num)
  · exact le_rfl
  · exact le_rfl

theorem auGdhLowCapG_canon (W : CanonWidths) (g : pqAuthSigAndDdhIface.Tag) :
    auGdhLowCapG (canonAuthSigDdhTag W g) ≤ auGdhLowCapG g := by
  rcases g with (pt | ft) | (_ | ⟨⟩)
  · cases pt <;> exact le_rfl
  · cases ft <;> simp [canonAuthSigDdhTag, canonAuthPTag, auGdhLowCapG, auAuthSigDdhCapG, auPTagCapG]
  · exact le_rfl
  · exact le_rfl

/-! ## Tight arm certificates at `spqrSendCap = 29300` -/

theorem auGdh_certT_arm1 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_initPrin (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm2 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_corrupt (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm3 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_genSPKH (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm4 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_genOPK (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm5 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) true) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm6 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) false) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm7 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) true) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm8 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) false) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm9 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_roQuery (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm10 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm11 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_revealDh (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certT_arm12 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_registerKey (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

/-- Tight `CheckPostGen` for the whole `a1g2KindProgH` `handle` at `spqrSendCap = 29300`. -/
theorem auGdh_checkPostGenT_handle (S : Setup) (b : QueryBudget) :
    CheckPostGen 29300 true (.cons auGdhStShp (.cons auSigQShp .nil))
      (clampIn1 (a1g2KindProgH S b)).handle auGdhHdlPostShp :=
  checkPostGen_dispatchAuthQ_gdh
    (.leaf (auGdh_certT_arm1 S b)) (.leaf (auGdh_certT_arm2 S b)) (.leaf (auGdh_certT_arm3 S b))
    (.leaf (auGdh_certT_arm4 S b)) (.leaf (auGdh_certT_arm5 S b)) (.leaf (auGdh_certT_arm6 S b))
    (.leaf (auGdh_certT_arm7 S b)) (.leaf (auGdh_certT_arm8 S b)) (.leaf (auGdh_certT_arm9 S b))
    (.leaf (auGdh_certT_arm10 S b)) (.leaf (auGdh_certT_arm11 S b)) (.leaf (auGdh_certT_arm12 S b))

section HandleSoundT

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (ValLev sumCapsComp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (valLev_mono)
open _root_.MainSecurity (Fits)

/-- Tight `CheckPostGen.sound` on the raw `handle` under the lowered cap `auGdhLowCapG`. -/
theorem auGdh_handle_soundT (S : Setup) (b : QueryBudget) {L1 L2 L3 q_cap N w : ℕ}
    (hsum : L1 + L2 + L3 ≤ q_cap / 9) (hL : q_cap / 9 ≤ 2 ^ 192)
    {s : a1g2ShadowStTy.denote} {x : authQueryAtomicTy.denote}
    (hsV : ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhStShp s)
    (hxV : ValLev L1 L2 L3 (q_cap / 9) authQueryAtomicTy auSigQShp x)
    (hN : 9000000000 + 10 * (q_cap / 9) + sumCapsComp (clampIn1 (a1g2KindProgH S b)).handle ≤ N)
    (hsN : NatLN N a1g2ShadowStTy s) (hxN : NatLN N authQueryAtomicTy x)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    (hNF : Fits w (N + auTGdhD S b + 1)) :
    compQFit (nativeAnsAG pqAuthSigDdhAnsBridge auGdhLowCapG)
      (AuSigQArgInv (q_cap / 9) true) (clampIn1 (a1g2KindProgH S b)).handle
      (.cons s (.cons x .nil)) :=
  (CheckPostGen.sound (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num) hL (by omega) (by omega)
    (by omega) le_rfl hsum hbFits hioFits true auGdhLowCapG_send auGdhLowCapG_le
    (auGdh_checkPostGenT_handle S b) (.cons s (.cons x .nil)) N hN hNF auGdh_envLevCapOk_handle
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hsV, hxV, trivial⟩
    ⟨hsN, hxN, trivial⟩ (auGdh_compLNOk_handle S b)).2.1

/-- Width-free tight query invariant on the raw `handle` under `auGdhLowCapG`. -/
theorem auGdh_handle_qfitT (S : Setup) (b : QueryBudget) {L1 L2 L3 q_cap N : ℕ}
    (hsum : L1 + L2 + L3 ≤ q_cap / 9) (hL : q_cap / 9 ≤ 2 ^ 192)
    {s : a1g2ShadowStTy.denote} {x : authQueryAtomicTy.denote}
    (hsV : ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhStShp s)
    (hxV : ValLev L1 L2 L3 (q_cap / 9) authQueryAtomicTy auSigQShp x)
    (hN : 9000000000 + 10 * (q_cap / 9) + sumCapsComp (clampIn1 (a1g2KindProgH S b)).handle ≤ N)
    (hsN : NatLN N a1g2ShadowStTy s) (hxN : NatLN N authQueryAtomicTy x) :
    compQFit (nativeAnsAG pqAuthSigDdhAnsBridge auGdhLowCapG)
      (AuSigQArgInv (q_cap / 9) true) (clampIn1 (a1g2KindProgH S b)).handle
      (.cons s (.cons x .nil)) := by
  obtain ⟨w, hM, hio⟩ := exists_bigW
    (9 * (4000000 + 10 * (q_cap / 9)) + 512 + (N + auTGdhD S b + 1) +
      (4000000 + 10 * (q_cap / 9) + 16))
  have hio' : Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1) <  2 ^ w := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hio
    omega
  exact auGdh_handle_soundT S b (w := w) hsum hL hsV hxV hN hsN hxN
    (show _ < 2 ^ w by omega) hio' (show _ < 2 ^ w by omega)

end HandleSoundT

/-! ## `AuSigShortDom` across `canonKiTruncQuery` -/

private theorem widenSpqrRecvDom_eval_eq'' {c M : ℕ+} (hc : c.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    (widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, _root_.ReductionDsl.Env.get, widenPBE_eval hc]

private theorem widenAeadDom_eval_eq'' {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))))
    (ρ : Env Γ) :
    (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, _root_.ReductionDsl.Env.get, widenPBE_eval ha, widenPBE_eval hb]

/-- `canonAuthSigDdhQuery W` preserves `AuSigShortDom` on every in-range tag. -/
theorem compQFit_canonAuthSigDdhQuery_shortDom (W : CanonWidths)
    (A : AnsPred pqAuthSigAndDdhIface) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : AuthSigDdhTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    (hdom : AuSigShortDom g (e.eval ρ)) :
    compQFit A AuSigShortDom (canonAuthSigDdhQuery W g e) ρ := by
  rcases g with t | (m | ⟨⟩)
  · have ht : AuthPTagInRange W t := hg
    rcases t with t | t
    · cases t <;> exact trivial
    · cases t with
      | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact trivial
      | spqrInitSend p c =>
          simp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; exact hdom
          · exact ⟨hdom, fun _ _ => trivial⟩
      | spqrInitRecv p c =>
          simp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with hp
          · subst hp
            change AuSigShortDom (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
              ((widenSpqrRecvDom c W.spqrRecvC e).eval ρ)
            rw [widenSpqrRecvDom_eval_eq'' ht.2]; exact hdom
          · refine ⟨?_, fun _ _ => trivial⟩
            change AuSigShortDom (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
              ((widenSpqrRecvDom c W.spqrRecvC e).eval ρ)
            rw [widenSpqrRecvDom_eval_eq'' ht.2]; exact hdom
      | aeadEnc a m c =>
          simp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with hc
          · subst hc
            change AuSigShortDom (.inl (.inr (.aeadEnc W.encA W.encM W.encC)))
              ((widenAeadDom a m W.encA W.encM e).eval ρ)
            rw [widenAeadDom_eval_eq'' ht.1 ht.2.1]; exact hdom
          · refine ⟨?_, fun _ _ => trivial⟩
            change AuSigShortDom (.inl (.inr (.aeadEnc W.encA W.encM W.encC)))
              ((widenAeadDom a m W.encA W.encM e).eval ρ)
            rw [widenAeadDom_eval_eq'' ht.1 ht.2.1]; exact hdom
      | aeadDec a c m =>
          simp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with hm
          · subst hm
            change AuSigShortDom (.inl (.inr (.aeadDec W.decA W.decC W.decM)))
              ((widenAeadDom a c W.decA W.decC e).eval ρ)
            rw [widenAeadDom_eval_eq'' ht.1 ht.2.1]; exact hdom
          · refine ⟨?_, fun _ _ => trivial⟩
            change AuSigShortDom (.inl (.inr (.aeadDec W.decA W.decC W.decM)))
              ((widenAeadDom a c W.decA W.decC e).eval ρ)
            rw [widenAeadDom_eval_eq'' ht.1 ht.2.1]; exact hdom
  · exact trivial
  · exact trivial

/-- `canonAuTruncQuery W` preserves `AuSigShortDom` on every in-range tag. -/
theorem compQFit_canonKiTruncQuery_shortDom (W : CanonWidths)
    (A : AnsPred pqAuthSigAndDdhIface) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : AuthSigDdhTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    (hdom : AuSigShortDom g (e.eval ρ)) :
    compQFit A AuSigShortDom (canonAuTruncQuery W g e) ρ := by
  have h := compQFit_canonAuthSigDdhQuery_shortDom W A g hg e ρ hdom
  rcases g with (t | t) | (m | ⟨⟩)
  · cases t with
    | isCanonical => exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
    | _ => exact ⟨h, fun _ _ => trivial⟩
  · exact h
  · exact ⟨h, fun _ _ => trivial⟩
  · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩

/-! ## `auTGdhShortAns` implies the lowered-cap guard on `AuSigShortDom` queries -/

set_option linter.style.haveILetI false in
/-- On `AuSigShortDom` queries, `auTGdhShortAns` answers satisfy the lowered-cap guard
(`spqrInitSend` with `32`-byte arguments has `pqChalAnsBudget ≤ 263320 ≤ 29300 * 9`). -/
theorem auGdhLowCapG_of_shortAns {w : ℕ} (hw0 : 0 < w)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote)
    (hq : AuSigShortDom g x) (h : auTGdhShortAns w hw0 g x y) :
    nativeAnsAG pqAuthSigDdhAnsBridge auGdhLowCapG g x y := by
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt <;> exact h.2
  · cases ft with
    | spqrInitSend p c =>
        letI := (kiSdWS w hw0).domCodec
        letI := (kiSdWS w hw0).pairCodec
        have hShort := h.1
        have htoQ : (kiSdWS w hw0).wireIso.toQ ⟨.inl (.inr (.spqrInitSend p c)), x⟩ =
            pqAuthSigDdhAnsBridge.toQ (.inl (.inr (.spqrInitSend p c))) x := rfl
        have hShortW : _root_.MainSecurity.ShortAnsAt
            (primSpec + sigAndDdhSpec) pqChalAnsBudget
            (pqAuthSigDdhAnsBridge.toQ (.inl (.inr (.spqrInitSend p c))) x)
            (pqAuthSigDdhAnsBridge.ansFwd (.inl (.inr (.spqrInitSend p c))) x y) := by
          have hback : (kiSdWS w hw0).wireIso.ansBack ⟨(.inl (.inr (.spqrInitSend p c))), x⟩
              (pqAuthSigDdhAnsBridge.ansFwd (.inl (.inr (.spqrInitSend p c))) x y) = y :=
            pqAuthSigDdhAnsBridge.back_fwd (.inl (.inr (.spqrInitSend p c))) x y
          have h1 := (shortAnsAt_wireIso_iff (kiSdWS w hw0).wireIso pqChalAnsBudget
            ⟨(.inl (.inr (.spqrInitSend p c))), x⟩ (pqAuthSigDdhAnsBridge.ansFwd (.inl (.inr (.spqrInitSend p c))) x y)).mpr
            (by rw [hback]; exact hShort)
          exact h1
        have hlen := layEnc_le_of_shortAnsAt pqAuthSigDdhAnsBridge hShortW
        have h14 : (_root_.MainSecurity.BitCodec.encode (14 : ℕ)).length ≤ 10 := by
          have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le 14
          have h2 : Nat.log 2 (14 + 1) < 4 := Nat.log_lt_of_lt_pow (by positivity) (by decide)
          omega
        rcases x with ⟨k, r⟩
        obtain ⟨hk, hr⟩ := hq
        have hB : pqChalAnsBudget
            (pqAuthSigDdhAnsBridge.toQ (.inl (.inr (.spqrInitSend p c))) (k, r)) ≤ 29300 * 9 := by
          change 2 * (_root_.MainSecurity.BitCodec.encode (14 : ℕ) ++ _root_.MainSecurity.BitCodec.encode k ++ _root_.MainSecurity.BitCodec.encode r).length +
            2 ^ 18 ≤ 29300 * 9
          have ek := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len k
          have er := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len r
          simp only [List.length_append]
          omega
        exact hlen.trans hB
    | _ => exact h.2
  · exact h.2
  · exact h.2

/-! ## `qShortStepOn_shortDom` -/

private theorem hN_of_N0' {S : Setup} {b : QueryBudget} {q_cap N : ℕ}
    (hN0 : auTGdhN0 S b q_cap ≤ N) :
    9000000000 + 10 * (q_cap / 9) +
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sumCapsComp
        (clampIn1 (a1g2KindProgH S b)).handle ≤ N := by
  unfold auTGdhN0 at hN0; omega

/-- **Short-domain query step** (`#5`): every query issued by the `canonAuTGdhR` handle under
`auTGdhShortAns` satisfies `AuSigShortDom`, provided `q_cap / 9 ≤ 2 ^ 17`. -/
theorem auTGdh_qShortStep_shortDom (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hq17 : q_cap / 9 ≤ 2 ^ 17) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) {s : (a1g2KindProgH S b).σ.denote}
    (hN0 : auTGdhN0 S b q_cap ≤ N) (hs : AuTGdhStOK S b q_cap N s) :
    compQFit (auTGdhShortAns w hw0) AuSigShortDom
      (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono
    ((qcap_setup_le_N0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  have hq := auGdh_handle_qfitT S b hsum (hq17.trans (by norm_num)) hs.1 hxV (hN_of_N0' hN0)
    hs.2 hxN
  refine Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhCompQFitRestrict.compQFit_restrict_ans
    (A := nativeAnsAG (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.ansBridgeReSamp
      pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auGdhLowCapG)
    (fun g x y hx hy => auGdhLowCapG_of_shortAns hw0 g x y hx hy) _ _ ?_
  exact
    (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.compQFit_reSampC_iff
      (pqBaseSampFn w hw0)
      (fun s x => OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)) _ _ _ _).mpr
      (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort.compQFit_mapQueryComp_in
        (fun g e => canonAuTruncQuery tightWidths g e) (AuthSigDdhTagInRange tightWidths)
        (nativeAnsAG pqAuthSigDdhAnsBridge auGdhLowCapG)
        (nativeAnsAG pqAuthSigDdhAnsBridge auGdhLowCapG)
        (AuSigQArgInv (q_cap / 9) true) AuSigShortDom
        (fun g hg e ρ' => canonKiTruncQuery_gsupp_leafG tightWidths _
          (auGdhLowCapG_canon tightWidths) g hg e ρ')
        (fun g hg e ρ' h => compQFit_canonKiTruncQuery_shortDom tightWidths _ g hg e ρ'
          (h.2.2.2 rfl hq17))
        _ (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)).handle _ hq)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXShort
