/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore

/-!
# Tight `handle` step and per-kind response length on `canonAuTGdhR` (`AuthGdhRespSound`)

Untrusted, proof-side only.

* `auTGdh_tightHdl`: from the tight state shape `auGdhTightStShp` (plus `AuTGdhStOK`), every
  `canonAuTGdhR` `handle` output has response shape `auGdhRespShpK 30000 932068` and tight state.
* `auTGdh_roHdl`: on random-oracle queries (`authQueryKind t = 1`) the response has shape
  `auGdhRespShpK 0 0` (dispatch reduction to the RO arm + the `auGdh_certRo_arm9/10` certs).
* `auTGdh_respStep_of`: the per-kind encoded `authRdec` bound of `AuTGdhDynReachG.respStep`, given
  `NoDhSecretsAuth` on the response.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespSound

open OracleComp OracleSpec
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRespAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_roQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH
  a1gArm_roRootQueryH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (CheckPostGen EnvLevShp NatLN ValLev
  auSigQShp compDelta compLNOk envLevCapOk sumCapsComp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuTGdhStOK auTGdhAns auTGdhN0
  auGdh_capSend auGdh_compLNOk_handle auTGdh_handle_gsupp_raw exists_bigW valLev_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep (qcap_setup_le_N0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev (auTGdh_qencLev auTGdh_qencLN)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespEnc (auGdhRespShpK
  authRdec_encode_le_of_valLev)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep (auGdhTightStShp auGdhTightHdlPostShp
  auGdhRoHdlPostShp auGdh_checkPostGenR_handle auGdh_envLevCapOkR_handle auGdh_certRo_arm9
  auGdh_certRo_arm10)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)

/-! ## Tight `handle` post (all arms) -/

/-- Width-free tight post for the raw `handle`. -/
theorem auGdhT_handle_post (S : Setup) (b : QueryBudget) {L1 L2 L3 q_cap N : ℕ}
    (hsum : L1 + L2 + L3 ≤ q_cap / 9) (hL : q_cap / 9 ≤ 2 ^ 192)
    {s : a1g2ShadowStTy.denote} {x : authQueryAtomicTy.denote}
    (hsV : ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhTightStShp s)
    (hxV : ValLev L1 L2 L3 (q_cap / 9) authQueryAtomicTy auSigQShp x)
    (hN : 9000000000 + 10 * (q_cap / 9) + sumCapsComp (clampIn1 (a1g2KindProgH S b)).handle ≤ N)
    (hsN : NatLN N a1g2ShadowStTy s) (hxN : NatLN N authQueryAtomicTy x) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons x .nil))),
        ValLev 0 0 0 (q_cap / 9) _ auGdhTightHdlPostShp v := by
  obtain ⟨w, hM, hio⟩ := exists_bigW
    (9 * (4000000 + 10 * (q_cap / 9)) + 512 +
      (N + compDelta (clampIn1 (a1g2KindProgH S b)).handle + 1) +
      (4000000 + 10 * (q_cap / 9) + 16))
  have hio' : Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1) < 2 ^ w := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hio
    omega
  have hNF : N + compDelta (clampIn1 (a1g2KindProgH S b)).handle + 1 < 2 ^ w := by omega
  have H := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.CheckPostGen.sound
    (w := w) (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num) hL (by omega) (by omega)
    (by omega) le_rfl hsum (show _ < 2 ^ w by omega) hio' false auGdh_capSend (fun _ => le_rfl)
    (auGdh_checkPostGenR_handle S b) (.cons s (.cons x .nil)) N hN hNF
    auGdh_envLevCapOkR_handle
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hsV, hxV, trivial⟩
    ⟨hsN, hxN, trivial⟩ (auGdh_compLNOk_handle S b)
  exact fun v hv => (H.1 v hv).1

/-- **Tight `handle` step on `canonAuTGdhR`:** response at `auGdhRespShpK 30000 932068`, state at
`auGdhTightStShp`. -/
theorem auTGdh_tightHdl (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : (a1g2KindProgH S b).σ.denote}
    (hN0 : auTGdhN0 S b q_cap ≤ N) (hs : AuTGdhStOK S b q_cap N s)
    (hsT : ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhTightStShp s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      ValLev 0 0 0 (q_cap / 9) _ auGdhTightHdlPostShp v := by
  intro v hv
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono
    ((qcap_setup_le_N0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  have hN : 9000000000 + 10 * (q_cap / 9) +
      sumCapsComp (clampIn1 (a1g2KindProgH S b)).handle ≤ N := by
    unfold auTGdhN0 at hN0; omega
  exact auGdhT_handle_post S b hsum hL hsT hxV hN hs.2 hxN v
    (auTGdh_handle_gsupp_raw S b hw0 s _ hv)

/-! ## Random-oracle arms -/

private theorem wireEval_caseSum_inl' {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {U V R : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum U V)}
    {l : Comp pqAtomicOps I (U :: Γ) R} {r : Comp pqAtomicOps I (V :: Γ) R}
    {ρ : Env Γ} {x : U.denote} (he : e.eval ρ = .inl x) :
    wireEval (.caseSum e l r) ρ = wireEval l (.cons x ρ) := by
  dsimp only [wireEval]; rw [he]

private theorem wireEval_caseSum_inr' {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {U V R : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum U V)}
    {l : Comp pqAtomicOps I (U :: Γ) R} {r : Comp pqAtomicOps I (V :: Γ) R}
    {ρ : Env Γ} {y : V.denote} (he : e.eval ρ = .inr y) :
    wireEval (.caseSum e l r) ρ = wireEval r (.cons y ρ) := by
  dsimp only [wireEval]; rw [he]

section Disp

variable {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
  {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
  {qE : Expr pqAtomicOps Γ authQueryAtomicTy} {ρ : Env Γ}
  {a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out}
  {a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
  {a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
  {a5 a6 : Comp pqAtomicOps I
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy
      :: Γ) out}
  {a7 a8 : Comp pqAtomicOps I
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy
      :: Γ) out}
  {a9 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 192 :: Γ) out}
  {a10 : Comp pqAtomicOps I (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32) :: Γ) out}
  {a11 : Comp pqAtomicOps I (.unit :: Γ) out}
  {a12 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 32 :: Γ) out}

theorem wireEval_dispatchAuthQ_ro {sec : (_root_.ReductionDsl.PB 192).denote}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec))))))))) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a9 (.cons sec ρ) := by
  unfold dispatchAuthQ
  rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inl' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

theorem wireEval_dispatchAuthQ_roRoot
    {x : (Ty.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)).denote}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a10 (.cons x ρ) := by
  unfold dispatchAuthQ
  rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inl' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

end Disp

theorem auGdh_envLevCapOkRo9 :
    envLevCapOk (EnvLevShp.cons auSigQShp.2.2.2.2.2.2.2.2.1 (EnvLevShp.cons auGdhTightStShp
      (EnvLevShp.cons (t := authQueryAtomicTy) auSigQShp .nil))) = true := by
  kernel_rfl

theorem auGdh_envLevCapOkRo10 :
    envLevCapOk (EnvLevShp.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (EnvLevShp.cons auGdhTightStShp
      (EnvLevShp.cons (t := authQueryAtomicTy) auSigQShp .nil))) = true := by
  kernel_rfl

theorem auGdh_compLNOk_ro9 (S : Setup) (b : QueryBudget) :
    compLNOk (a1gArm_roQuery (AuthKindFuels.ofBudget S b)) = true := by
  kernel_rfl

theorem auGdh_compLNOk_ro10 (S : Setup) (b : QueryBudget) :
    compLNOk (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b)) = true := by
  kernel_rfl

/-- **RO-kind response shape on `canonAuTGdhR`:** for `kind t ≠ 0`, every `handle` response has
shape `auGdhRespShpK 0 0`. -/
theorem auTGdh_roHdl (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    (hk : (authGame S).kind t ≠ 0)
    {s : (a1g2KindProgH S b).σ.denote}
    (hN0 : auTGdhN0 S b q_cap ≤ N) (hs : AuTGdhStOK S b q_cap N s)
    (hsT : ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhTightStShp s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      ValLev 0 0 0 (q_cap / 9) authRespAtomicTy (auGdhRespShpK 0 0) v.1 := by
  intro v hv
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono
    ((qcap_setup_le_N0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  have hraw := auTGdh_handle_gsupp_raw S b hw0 s _ hv
  -- generic soundness of a single RO arm at the tight state
  have armSound : ∀ {u : Ty pqAtomicSig} (qs : Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.TyLev u)
      (a : Comp pqAtomicOps pqAuthSigAndDdhIface (u :: [a1g2ShadowStTy, authQueryAtomicTy])
        (.prod authRespAtomicTy a1g2ShadowStTy)) (y : u.denote),
      CheckPostGen 932068 false (.cons qs (.cons auGdhTightStShp (.cons auSigQShp .nil))) a
        auGdhRoHdlPostShp →
      envLevCapOk (EnvLevShp.cons qs (EnvLevShp.cons auGdhTightStShp
        (EnvLevShp.cons (t := authQueryAtomicTy) auSigQShp .nil))) = true →
      compLNOk a = true →
      ValLev L1 L2 L3 (q_cap / 9) u qs y → NatLN N u y →
      wireEval (clampIn1 (a1g2KindProgH S b)).handle
          (.cons s (.cons ((authCodec S).qenc t) .nil)) =
        wireEval a (.cons y (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      ∀ v ∈ gsupp pqAuthSigAndDdhIface
          (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
          (wireEval (clampIn1 (a1g2KindProgH S b)).handle
            (.cons s (.cons ((authCodec S).qenc t) .nil))),
        ValLev 0 0 0 (q_cap / 9) authRespAtomicTy (auGdhRespShpK 0 0) v.1 := by
    intro u qs a y hchk hcap hln hyV hyN heq v hv
    rw [heq] at hv
    let N' := N + 9000000000 + 10 * (q_cap / 9) + sumCapsComp a
    obtain ⟨w', hM, hio⟩ := exists_bigW
      (9 * (4000000 + 10 * (q_cap / 9)) + 512 + (N' + compDelta a + 1) +
        (4000000 + 10 * (q_cap / 9) + 16))
    have hio' : Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w' *
        (16 * (w' + 4000000 + 10 * (q_cap / 9) + 16) + 1) < 2 ^ w' := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hio
      omega
    have hNN : N ≤ N' := by omega
    have H := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.CheckPostGen.sound
      (w := w') (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num) hL (by omega) (by omega)
      (by omega) le_rfl hsum (show _ < 2 ^ w' by omega) hio' false auGdh_capSend
      (fun _ => le_rfl) hchk (.cons y (.cons s (.cons ((authCodec S).qenc t) .nil))) N' (by omega) (show _ < 2 ^ w' by omega) hcap
      ⟨hyV, valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hsT, hxV,
        trivial⟩
      ⟨NatLN.mono hNN _ hyN, NatLN.mono hNN _ hs.2, NatLN.mono hNN _ hxN, trivial⟩ hln
    exact (H.1 v hv).1.1
  cases t with
  | roQuery sec =>
    exact armSound _ _ _ (.leaf (auGdh_certRo_arm9 S b)) auGdh_envLevCapOkRo9
      (auGdh_compLNOk_ro9 S b) hxV hxN (wireEval_dispatchAuthQ_ro (qE := .v1) rfl) v hraw
  | roRootQuery a c =>
    exact armSound _ _ _ (.leaf (auGdh_certRo_arm10 S b)) auGdh_envLevCapOkRo10
      (auGdh_compLNOk_ro10 S b) hxV hxN (wireEval_dispatchAuthQ_roRoot (qE := .v1) rfl) v hraw
  | _ => exact absurd rfl hk

/-! ## Per-kind encoded response length -/

/-- **`respStep` core:** per-kind encoded `authRdec` length from the tight state, given
`NoDhSecretsAuth` on every response in support. -/
theorem auTGdh_respStep_of (S : Setup) (b : QueryBudget) {w q_cap N n : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : (a1g2KindProgH S b).σ.denote}
    (hN0 : auTGdhN0 S b q_cap ≤ N) (hs : AuTGdhStOK S b q_cap N s)
    (hsT : ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhTightStShp s)
    (hno : ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      NoDhSecretsAuth v.1) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (_root_.MainSecurity.BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000 := by
  intro v hv
  split_ifs with hk
  · have H := (auTGdh_tightHdl S b hw0 hL t ht hN0 hs hsT v hv).1
    have := authRdec_encode_le_of_valLev v.1 (hno v hv) H
    change (_root_.MainSecurity.BitCodec.encode
      (_root_.SignalPqxdh.Costed.authRdec v.1)).length ≤ _
    omega
  · have H := auTGdh_roHdl S b hw0 hL t ht hk hN0 hs hsT v hv
    have := authRdec_encode_le_of_valLev v.1 (hno v hv) H
    change (_root_.MainSecurity.BitCodec.encode
      (_root_.SignalPqxdh.Costed.authRdec v.1)).length ≤ _
    omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespSound
