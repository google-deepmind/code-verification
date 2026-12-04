/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach

/-!
# Headroom & Symbolic-Free Shape Algebra (`BLen`, `LN`, `TyCk`) for `Auth.ck` (`AuthCkSimBase1`, `#17`)

Untrusted proof module (`std3` axioms only). Establishes `ParamAuthSide` word-width headroom,
`ckM0_bounds`, the linear byte/nat shape lattices (`BLen`, `LN`, `TyCk`), `ValCkShift`,
`EnvCkShift`, `ValFitsW`/`EnvFitsW`/`Ty.io` bridges, and pure-operator soundness (`evalOpCk_sound`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1

open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ramTime)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Env PB Ty Var atomicPureOps bits pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authWireMin)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (pbVarint_length_le_bits)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (sEnc_bytes_len sEnc_pbytes_len
  sEnc_pu32_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG auPrfMkCapG
  nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (q_total_le_two_pow_192_of_ramWidthOK)

/-! ## §1. Parametric Unbounded-`n` Side Condition (`ParamAuthSide`), Caps, & Headroom -/

@[expose] def ParamAuthSide (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop :=
  RAMWordWindow w ∧ authWireMin ≤ n ∧ SetupFits32 S ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)

theorem UnboundedAuthSide.toParam {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : ParamAuthSide S b w n :=
  ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

@[expose] def ckM0 (b : QueryBudget) : ℕ := max (2 ^ 32) (8 * b.q_total + 4096)

abbrev mkM0 := ckM0

@[expose] def AuCkShortDom0 : (t : AuthPTag) → t.dom.denote → Prop
  | .inr (.spqrInitSend _ _), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (k, m) => k.length ≤ 32 ∧ m.length ≤ 131072
  | .inr (.aeadEnc _ _ _), ((ck, mk, iv), ad, pt) =>
      ck.length ≤ 16384 ∧ mk.length ≤ 16384 ∧ iv.length ≤ 16384 ∧
      ad.length ≤ 180000 ∧ pt.length ≤ 131072
  | .inr (.aeadDec _ _ _), ((ck, mk, iv), ad, ct) =>
      ck.length ≤ 16384 ∧ mk.length ≤ 16384 ∧ iv.length ≤ 16384 ∧
      ad.length ≤ 180000 ∧ ct.length ≤ 131072
  | _, _ => True

abbrev AuShortPTag := AuCkShortDom0

@[expose] def AuMkShortDom : (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → Prop
  | .inl t, x => AuShortPTag t x
  | .inr _, _ => True

@[expose] def auCkRawAns : AnsPred pqAuthPrimIface :=
  nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)

@[expose] def auCkTightCapG : AuthPTag → ℕ
  | .inr (.spqrInitSend _ _) => 270000
  | t => auAuthPrimCapG authAnsCap t

@[expose] def auCkTightRawAns : AnsPred pqAuthPrimIface :=
  nativeAnsAG pqAuthPrimAnsBridge auCkTightCapG

@[expose] def auMkRawAns : AnsPred pqPrfMkIface :=
  nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap)

@[expose] def auMkTightCapG : pqPrfMkIface.Tag → ℕ
  | .inl (.inr (.spqrInitSend _ _)) => 270000
  | g => auPrfMkCapG authAnsCap g

@[expose] def auMkTightRawAns : AnsPred pqPrfMkIface :=
  nativeAnsAG pqPrfMkAnsBridge auMkTightCapG

theorem auAuthPrimCapG_canon_eq (W : CanonWidths) (cap : ℕ) (t : AuthPTag) :
    auAuthPrimCapG cap (canonAuthPTag W t) = auAuthPrimCapG cap t := by
  rcases t with pt | ft
  · cases pt <;> rfl
  · cases ft <;> simp [canonAuthPTag, auAuthPrimCapG, auPTagCapG]

theorem auCkTightCapG_canon_eq (W : CanonWidths) (t : AuthPTag) :
    auCkTightCapG (canonAuthPTag W t) = auCkTightCapG t := by
  rcases t with pt | ft
  · cases pt <;> rfl
  · cases ft <;> simp [canonAuthPTag, auCkTightCapG, auAuthPrimCapG, auPTagCapG]

theorem auPrfMkCapG_canonL (W : CanonWidths) (cap : ℕ) (t : AuthPTag) :
    auPrfMkCapG cap (.inl (canonAuthPTag W t)) = auPrfMkCapG cap (.inl t) :=
  auAuthPrimCapG_canon_eq W cap t

theorem auPrfMkCapG_canonR (W : CanonWidths) (cap : ℕ) (s : ℕ+) :
    auPrfMkCapG cap (.inr W.prfMk) = auPrfMkCapG cap (.inr s) := rfl

theorem auMkTightCapG_canonL (W : CanonWidths) (t : AuthPTag) :
    auMkTightCapG (.inl (canonAuthPTag W t)) = auMkTightCapG (.inl t) := by
  rcases t with pt | ft
  · cases pt <;> rfl
  · cases ft <;> simp [canonAuthPTag, auMkTightCapG, auPrfMkCapG, auPTagCapG]

theorem ParamAuthSide.word_room {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : ParamAuthSide S b w n) :
    (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) + authNIO n + 1) * (w + 1) < 2 ^ w := by
  have hw := hs.2.2.2; unfold RAMWidthOK at hw
  set M := (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) + authNIO n + 1) * (w + 1)
  exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) M) (Nat.pow_le_pow_right (by decide) hw)

private theorem min_time_floor (S : Setup) (b : QueryBudget) (q_off nIO : ℕ) :
    32000 * 587776 + 500 * ((b.q_total + 1) * (nIO + 1)) ≤ pqxdhRAMTimeMin S b q_off nIO := by
  have hrt : ∀ c : ℕ, 32000 * c + 500 * ((b.q_total + 1) * (nIO + 1)) ≤
      ramTime c b.q_total nIO := fun c => by
    simp only [ramTime, MainSecurity.RAMBound.ramTimeK, MainSecurity.RAMBound.ramQueryIOK,
      MainSecurity.RAMBound.ramTime0]; omega
  refine le_min
    (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 32000
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels.stepCostBudgetRAM_floor S b)) _) (hrt _)) ?_
  have hfl : 587776 ≤ stepCostBudgetSplitRAM S b q_off :=
    le_trans (Nat.le_add_left 587776 _) (le_trans (Nat.le_add_right _ _)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels.stepCostBudgetSplitRAM_decomp S b q_off))
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 32000 hfl) _) (hrt _)

theorem ParamAuthSide.q_le_192 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : ParamAuthSide S b w n) : b.q_total ≤ 2 ^ 192 :=
  q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2

private theorem log2_lt {n k : ℕ} (hk : 0 < k) (hlt : n < 2 ^ k) : Nat.log 2 n < k := by
  by_cases hz : n = 0
  · subst hz; simpa using hk
  · exact Nat.log_lt_of_lt_pow hz hlt

theorem ParamAuthSide.avlH_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : ParamAuthSide S b w n) :
    avlHeightCap (AuthKindFuels.ofBudget S b).K_cap ≤ 400 := by
  have hq := hs.q_le_192
  have hcap : (AuthKindFuels.ofBudget S b).K_cap < 2 ^ 195 := by
    dsimp only [AuthKindFuels.ofBudget]
    have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
    have := Nat.min_le_right b.q_on b.q_total
    have : 6 * (2 : ℕ) ^ 192 + 2 < 2 ^ 195 := by decide
    omega
  have hlog := log2_lt (by decide) hcap
  unfold avlHeightCap bits; omega

theorem mkM0_bounds {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : ParamAuthSide S b w n) :
    let F := AuthKindFuels.ofBudget S b
    4294967296 ≤ mkM0 b ∧
    S.N_id ≤ mkM0 b ∧ S.N_recv ≤ mkM0 b ∧ S.N_opk ≤ mkM0 b ∧
    S.N_no_opk ≤ mkM0 b ∧ S.N_send_opk ≤ mkM0 b ∧ S.N_send_no_opk ≤ mkM0 b ∧
    F.K_on ≤ mkM0 b ∧ F.K_ro ≤ mkM0 b ∧ F.K_cap ≤ mkM0 b ∧
    avlHeightCap F.K_cap ≤ mkM0 b ∧ min b.q_total S.N_sess_tot ≤ mkM0 b ∧
    min b.q_total S.N_recv_tot + 1 ≤ mkM0 b ∧
    min F.K_on S.N_dh ≤ mkM0 b ∧ 4 * min F.K_on S.N_dh ≤ mkM0 b := by
  intro F
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs.2.2.1
  have hH : avlHeightCap F.K_cap ≤ 400 := hs.avlH_le
  have h232 : 4294967296 ≤ mkM0 b := Nat.le_max_left _ _
  have hq8 : 8 * b.q_total + 4096 ≤ mkM0 b := Nat.le_max_right _ _
  have hKon : F.K_on ≤ b.q_total := Nat.min_le_left _ _
  have hKro : F.K_ro ≤ b.q_total := Nat.min_le_left _ _
  have hKcap : F.K_cap ≤ 3 * b.q_total + 1 := by
    dsimp only [F, AuthKindFuels.ofBudget]
    have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
    have := Nat.min_le_right b.q_on b.q_total; omega
  have hSess : min b.q_total S.N_sess_tot ≤ b.q_total := Nat.min_le_left _ _
  have hRecvT : min b.q_total S.N_recv_tot ≤ b.q_total := Nat.min_le_left _ _
  have hDh : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  exact ⟨h232, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem ckM0_bounds {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : ParamAuthSide S b w n) :
    let F := AuthKindFuels.ofBudget S b
    4294967296 ≤ ckM0 b ∧
    S.N_id ≤ ckM0 b ∧ S.N_recv ≤ ckM0 b ∧ S.N_opk ≤ ckM0 b ∧
    S.N_no_opk ≤ ckM0 b ∧ S.N_send_opk ≤ ckM0 b ∧ S.N_send_no_opk ≤ ckM0 b ∧
    F.K_on ≤ ckM0 b ∧ F.K_ro ≤ ckM0 b ∧ F.K_cap ≤ ckM0 b ∧
    avlHeightCap F.K_cap ≤ ckM0 b ∧ min b.q_total S.N_sess_tot ≤ ckM0 b ∧
    min F.K_on S.N_dh ≤ ckM0 b ∧ 4 * min F.K_on S.N_dh ≤ ckM0 b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, h14, h15⟩ := mkM0_bounds hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h14, h15⟩

private theorem headroom_arith {w n Lq M0 H Mst B_bytes B_nat T0 N0 Q0 : ℕ}
    (hroom : (2 * T0 + N0 + 1) * (w + 1) < 2 ^ w)
    (hfl : 18808832000 + 500 * ((Q0 + 1) * (N0 + 1)) ≤ T0)
    (hH : H ≤ 400) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hnIO1 : n + 262144 ≤ N0) (hnIO2 : 1048576 ≤ N0)
    (hLq : 9 * Lq ≤ n) (hMst : Mst ≤ 1204 * Q0) (hM0 : M0 ≤ 4294971392 + 8 * Q0)
    (hbb : B_bytes = 4000000 + 8 * Lq)
    (hbn : B_nat = 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq) :
    WidenRoom w (B_bytes + 64) ∧ WidenRoom w (authAnsCap / 9) ∧
    Fits w (opFitsK * w * (16 * (B_bytes / 32 + 6) + 2)) ∧
    Fits w (9 * B_bytes + 513) ∧ Fits w B_nat ∧ (∀ k, k ≤ B_nat → Nat.log 2 k < 192) := by
  have hopK : opFitsK = 16 := rfl
  have hA : authAnsCap / 9 ≤ B_bytes + 64 := by
    rw [hbb]
    exact le_trans (by decide : authAnsCap / 9 ≤ 4000000)
      (le_trans (Nat.le_add_right 4000000 (8 * Lq)) (Nat.le_add_right _ 64))
  have h9Lq : 9 * Lq ≤ (Q0 + 1) * (N0 + 1) :=
    le_trans hLq (le_trans (Nat.le_add_right n 262144)
      (le_trans hnIO1 (le_trans (Nat.le_succ N0) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))))
  have hadd2T : 2 * T0 ≤ 2 * T0 + N0 + 1 :=
    le_trans (Nat.le_add_right (2 * T0) N0) (Nat.le_add_right (2 * T0 + N0) 1)
  have h2T : 37617664000 + 1000 * ((Q0 + 1) * (N0 + 1)) ≤ 2 * T0 := by
    have e : 37617664000 + 1000 * ((Q0 + 1) * (N0 + 1)) =
        2 * (18808832000 + 500 * ((Q0 + 1) * (N0 + 1))) := by ring
    rw [e]; exact Nat.mul_le_mul_left 2 hfl
  have hMain : opFitsK * w * (16 * (B_bytes / 32 + 6) + 2) < 2 ^ w := by
    rw [hopK]
    have hmul : 16 * (16 * (B_bytes / 32 + 6) + 2) ≤ 2 * T0 := by
      have h1 := Nat.div_le_self B_bytes 32
      have h2 : 16 * (16 * (B_bytes / 32 + 6) + 2) ≤ 1024001568 + 2048 * Lq := by
        calc 16 * (16 * (B_bytes / 32 + 6) + 2)
            ≤ 16 * (16 * (B_bytes + 6) + 2) :=
              Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.add_le_add_right h1 6)) 2)
          _ = 1024001568 + 2048 * Lq := by rw [hbb]; ring
      have h3 : 2048 * Lq ≤ 1000 * ((Q0 + 1) * (N0 + 1)) :=
        le_trans (Nat.mul_le_mul_right Lq (by decide : 2048 ≤ 1000 * 9))
          (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1000 h9Lq)
      exact le_trans h2 (le_trans (Nat.add_le_add (by decide) h3) h2T)
    have eq1 : 16 * w * (16 * (B_bytes / 32 + 6) + 2) =
        16 * (16 * (B_bytes / 32 + 6) + 2) * w := by ring
    rw [eq1]
    exact lt_of_le_of_lt (Nat.mul_le_mul (le_trans hmul hadd2T) (Nat.le_succ w)) hroom
  have hBdiv : B_bytes ≤ 32 * (B_bytes / 32 + 1) := by
    calc B_bytes = 32 * (B_bytes / 32) + B_bytes % 32 := (Nat.div_add_mod B_bytes 32).symm
      _ ≤ 32 * (B_bytes / 32) + 32 :=
        Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt B_bytes (by decide : 0 < 32))) _
      _ = 32 * (B_bytes / 32 + 1) := by ring
  have h9B64 : 9 * (B_bytes + 64) + 513 ≤ opFitsK * w * (16 * (B_bytes / 32 + 6) + 2) := by
    rw [hopK]; set D := B_bytes / 32
    have h1 : 9 * (32 * (D + 1) + 64) + 513 ≤ 1024 * (16 * (D + 6) + 2) := by
      calc 9 * (32 * (D + 1) + 64) + 513 = 288 * D + 1377 := by ring
        _ ≤ 16384 * D + 100352 := Nat.add_le_add (Nat.mul_le_mul_right D (by decide)) (by decide)
        _ = 1024 * (16 * (D + 6) + 2) := by ring
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (Nat.add_le_add_right hBdiv 64)) 513)
      (le_trans h1 (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left 16 hw64)))
  have hWidenB64 : WidenRoom w (B_bytes + 64) := by
    refine ⟨lt_of_le_of_lt ?_ hMain,
      lt_of_le_of_lt (le_trans (Nat.add_le_add_left (by decide) _) h9B64) hMain⟩
    rw [hopK]; apply Nat.mul_le_mul_left; set D := B_bytes / 32
    have hD : (B_bytes + 64 + 31) / 32 ≤ D + 3 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
      calc B_bytes + 64 + 31 ≤ 32 * (D + 1) + 95 := by have := hBdiv; omega
        _ < 32 * (D + 1) + 96 := Nat.add_lt_add_left (by decide) _
        _ = 32 * (D + 4) := by ring))
    calc 2 * ((B_bytes + 64 + 31) / 32 + 1) + 1
        ≤ 2 * ((D + 3) + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hD 1)) 1
      _ = 2 * D + 9 := by ring
      _ ≤ 16 * D + 98 := Nat.add_le_add (Nat.mul_le_mul_right D (by decide)) (by decide)
      _ = 16 * (D + 6) + 2 := by ring
  have hBnFit : Fits w B_nat := by
    unfold Fits; refine lt_of_le_of_lt ?_ hroom
    have p1 : B_nat ≤ 34363772736 + 4880 * Q0 + 8 * Lq := by
      rw [hbn]
      calc 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq
          ≤ 4000000 + 8 * (4294971392 + 8 * Q0) + 4 * (1204 * Q0) + 4 * 400 + 8 * Lq :=
            Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
              (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hM0) _)
              (Nat.mul_le_mul_left 4 hMst)) (Nat.mul_le_mul_left 4 hH)) _
        _ = 34363772736 + 4880 * Q0 + 8 * Lq := by ring
    have hqN : 4880 * Q0 ≤ 500 * ((Q0 + 1) * (N0 + 1)) := by
      calc 4880 * Q0 ≤ 4880 * (Q0 + 1) := Nat.mul_le_mul_left 4880 (Nat.le_succ Q0)
        _ ≤ (500 * 1048577) * (Q0 + 1) := Nat.mul_le_mul_right (Q0 + 1) (by decide)
        _ = 500 * ((Q0 + 1) * 1048577) := by ring
        _ ≤ 500 * ((Q0 + 1) * (N0 + 1)) :=
          Nat.mul_le_mul_left 500 (Nat.mul_le_mul_left (Q0 + 1) (Nat.succ_le_succ hnIO2))
    have hlN : 8 * Lq ≤ 500 * ((Q0 + 1) * (N0 + 1)) :=
      le_trans (Nat.mul_le_mul_right Lq (by decide : 8 ≤ 9))
        (le_trans h9Lq (Nat.le_mul_of_pos_left _ (by decide : 0 < 500)))
    have p2 : 34363772736 + 4880 * Q0 + 8 * Lq ≤ 2 * T0 := by
      calc 34363772736 + 4880 * Q0 + 8 * Lq
          = 34363772736 + (4880 * Q0 + 8 * Lq) := by ring
        _ ≤ 37617664000 + (500 * ((Q0 + 1) * (N0 + 1)) + 500 * ((Q0 + 1) * (N0 + 1))) :=
          Nat.add_le_add (by decide) (Nat.add_le_add hqN hlN)
        _ = 37617664000 + 1000 * ((Q0 + 1) * (N0 + 1)) := by ring
        _ ≤ 2 * T0 := h2T
    exact le_trans (le_trans (le_trans p1 p2) hadd2T) (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
  have hBn192 : B_nat < 2 ^ 192 :=
    lt_of_lt_of_le hBnFit (Nat.pow_le_pow_right (by decide) hw192)
  exact ⟨hWidenB64, hWidenB64.mono hA, hMain,
    lt_of_le_of_lt (le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (Nat.le_add_right B_bytes 64)) 513) h9B64) hMain,
    hBnFit, fun k hk => log2_lt (by decide) (lt_of_le_of_lt hk hBn192)⟩

theorem ParamAuthSide.headroom64 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : ParamAuthSide S b w n) :
    let Lq := n / 9
    let M0 := mkM0 b
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    let Mst := b.q_total * (4 + 3 * H)
    let B_bytes := 4000000 + 8 * Lq
    let B_nat := 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq
    WidenRoom w (B_bytes + 64) ∧
    WidenRoom w (authAnsCap / 9) ∧
    Fits w (opFitsK * w * (16 * (B_bytes / 32 + 6) + 2)) ∧
    Fits w (9 * B_bytes + 513) ∧
    Fits w B_nat ∧
    (∀ k, k ≤ B_nat → Nat.log 2 k < 192) := by
  intro Lq M0 H Mst B_bytes B_nat
  have hH : H ≤ 400 := hs.avlH_le
  have hMst : Mst ≤ 1204 * b.q_total := by
    dsimp only [Mst]; rw [Nat.mul_comm 1204 b.q_total]
    exact Nat.mul_le_mul_left b.q_total (by omega)
  have hM0 : M0 ≤ 4294971392 + 8 * b.q_total := by
    dsimp only [M0, mkM0, ckM0]
    have h1 : (2 : ℕ) ^ 32 = 4294967296 := by decide
    rw [h1]
    exact max_le (Nat.le_trans (by decide) (Nat.le_add_right _ _)) (by
      generalize b.q_total = Q; omega)
  exact headroom_arith hs.word_room (min_time_floor S b (b.q_ro + b.q_roRoot) (authNIO n))
    hH hs.1.1 hs.1.2 (Nat.le_max_left _ _) (Nat.le_max_right _ _) (Nat.mul_div_le n 9)
    hMst hM0 rfl rfl

theorem ParamAuthSide.headroom {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : ParamAuthSide S b w n) :
    let Lq := n / 9
    let M0 := ckM0 b
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    let Mst := b.q_total * (4 + 3 * H)
    let B_bytes := 4000000 + 8 * Lq
    let B_nat := 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq
    WidenRoom w B_bytes ∧
    WidenRoom w (authAnsCap / 9) ∧
    Fits w (opFitsK * w * (16 * (B_bytes / 32 + 6) + 2)) ∧
    Fits w (9 * B_bytes + 513) ∧
    Fits w B_nat ∧
    (∀ k, k ≤ B_nat → Nat.log 2 k < 192) := by
  obtain ⟨hW64, hWA, hOp, h9B, hBn, hLog⟩ := hs.headroom64
  exact ⟨hW64.mono (Nat.le_add_right _ 64), hWA, hOp, h9B, hBn, hLog⟩

/-! ## §2. Symbolic-Free `BLen` + `LN` + `TyCk` Lattices -/

section ShapeAlgebra

set_option linter.unusedSimpArgs false

structure BLen where
  c  : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ
  kq : ℕ
  deriving DecidableEq, Repr

@[expose] def BLen.eval (L1 L2 L3 L4 Lq : ℕ) (b : BLen) : ℕ :=
  b.c + b.k1 * L1 + b.k2 * L2 + b.k3 * L3 + b.k4 * L4 + b.kq * Lq

@[expose] def BLen.const (c : ℕ) : BLen := ⟨c, 0, 0, 0, 0, 0⟩
@[expose] def BLen.inc (d : ℕ) (b : BLen) : BLen := ⟨b.c + d, b.k1, b.k2, b.k3, b.k4, b.kq⟩
@[expose] def BLen.add (a b : BLen) : BLen :=
  ⟨a.c + b.c, a.k1 + b.k1, a.k2 + b.k2, a.k3 + b.k3, a.k4 + b.k4, a.kq + b.kq⟩
@[expose] def BLen.join (a b : BLen) : BLen :=
  ⟨max a.c b.c, max a.k1 b.k1, max a.k2 b.k2, max a.k3 b.k3, max a.k4 b.k4, max a.kq b.kq⟩
@[expose] def BLen.kqTot (b : BLen) : ℕ := max (max b.k1 b.k2) (max b.k3 b.k4) + b.kq
@[expose] def BLen.normLq (b : BLen) : BLen := ⟨b.c, 0, 0, 0, 0, b.kqTot⟩
@[expose] def BLen.leB (a b : BLen) : Bool :=
  decide (a.c ≤ b.c) && decide (a.k1 ≤ b.k1) && decide (a.k2 ≤ b.k2) &&
    decide (a.k3 ≤ b.k3) && decide (a.k4 ≤ b.k4) && decide (a.kq ≤ b.kq)
@[expose] def BLen.okCap (b : BLen) : Bool := b.leB ⟨4000000, 2, 2, 2, 2, 4⟩

theorem BLen.eval_join_left (L1 L2 L3 L4 Lq : ℕ) (a b : BLen) :
    a.eval L1 L2 L3 L4 Lq ≤ (a.join b).eval L1 L2 L3 L4 Lq := by
  simp only [BLen.join, BLen.eval]
  have := Nat.mul_le_mul_right L1 (Nat.le_max_left a.k1 b.k1)
  have := Nat.mul_le_mul_right L2 (Nat.le_max_left a.k2 b.k2)
  have := Nat.mul_le_mul_right L3 (Nat.le_max_left a.k3 b.k3)
  have := Nat.mul_le_mul_right L4 (Nat.le_max_left a.k4 b.k4)
  have := Nat.mul_le_mul_right Lq (Nat.le_max_left a.kq b.kq)
  have := Nat.le_max_left a.c b.c; omega

theorem BLen.eval_join_right (L1 L2 L3 L4 Lq : ℕ) (a b : BLen) :
    b.eval L1 L2 L3 L4 Lq ≤ (a.join b).eval L1 L2 L3 L4 Lq := by
  simp only [BLen.join, BLen.eval]
  have := Nat.mul_le_mul_right L1 (Nat.le_max_right a.k1 b.k1)
  have := Nat.mul_le_mul_right L2 (Nat.le_max_right a.k2 b.k2)
  have := Nat.mul_le_mul_right L3 (Nat.le_max_right a.k3 b.k3)
  have := Nat.mul_le_mul_right L4 (Nat.le_max_right a.k4 b.k4)
  have := Nat.mul_le_mul_right Lq (Nat.le_max_right a.kq b.kq)
  have := Nat.le_max_right a.c b.c; omega

theorem BLen.eval_le_of_leB {a b : BLen} (h : a.leB b = true) (L1 L2 L3 L4 Lq : ℕ) :
    a.eval L1 L2 L3 L4 Lq ≤ b.eval L1 L2 L3 L4 Lq := by
  simp only [BLen.leB, Bool.and_eq_true, decide_eq_true_eq] at h; simp only [BLen.eval]
  have := Nat.mul_le_mul_right L1 h.1.1.1.1.2; have := Nat.mul_le_mul_right L2 h.1.1.1.2
  have := Nat.mul_le_mul_right L3 h.1.1.2; have := Nat.mul_le_mul_right L4 h.1.2
  have := Nat.mul_le_mul_right Lq h.2; omega

theorem BLen.eval_le_normLq {L1 L2 L3 L4 Lq : ℕ} (hsum : L1 + L2 + L3 + L4 ≤ Lq) (b : BLen) :
    b.eval L1 L2 L3 L4 Lq ≤ b.normLq.eval L1 L2 L3 L4 Lq := by
  set M := max (max b.k1 b.k2) (max b.k3 b.k4)
  have m1 : b.k1 * L1 ≤ M * L1 :=
    Nat.mul_le_mul_right L1 (le_trans (Nat.le_max_left b.k1 b.k2) (Nat.le_max_left _ _))
  have m2 : b.k2 * L2 ≤ M * L2 :=
    Nat.mul_le_mul_right L2 (le_trans (Nat.le_max_right b.k1 b.k2) (Nat.le_max_left _ _))
  have m3 : b.k3 * L3 ≤ M * L3 :=
    Nat.mul_le_mul_right L3 (le_trans (Nat.le_max_left b.k3 b.k4) (Nat.le_max_right _ _))
  have m4 : b.k4 * L4 ≤ M * L4 :=
    Nat.mul_le_mul_right L4 (le_trans (Nat.le_max_right b.k3 b.k4) (Nat.le_max_right _ _))
  have msum : M * L1 + M * L2 + M * L3 + M * L4 ≤ M * Lq := by
    rw [show M * L1 + M * L2 + M * L3 + M * L4 = M * (L1 + L2 + L3 + L4) by ring]
    exact Nat.mul_le_mul_left M hsum
  simp only [BLen.normLq, BLen.kqTot, BLen.eval, Nat.zero_mul, Nat.add_mul]
  change b.c + b.k1 * L1 + b.k2 * L2 + b.k3 * L3 + b.k4 * L4 + b.kq * Lq ≤
    b.c + 0 + 0 + 0 + 0 + (M * Lq + b.kq * Lq)
  omega

theorem BLen.eval_le_cap {b : BLen} (h : b.okCap = true)
    {L1 L2 L3 L4 Lq : ℕ} (hsum : L1 + L2 + L3 + L4 ≤ Lq) :
    b.eval L1 L2 L3 L4 Lq ≤ 4000000 + 8 * Lq := by
  have hn := BLen.eval_le_normLq hsum b
  simp only [BLen.okCap, BLen.leB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hm := Nat.mul_le_mul_right Lq (show b.kqTot ≤ 8 by dsimp only [BLen.kqTot]; omega)
  simp only [BLen.normLq, BLen.eval, Nat.zero_mul, Nat.add_zero] at hn ⊢; omega

structure LN where
  c   : ℕ
  k0  : ℕ
  kst : ℕ
  kh  : ℕ
  klq : ℕ
  deriving DecidableEq, Repr

@[expose] def LN.eval (M0 Mst H Lq : ℕ) (l : LN) : ℕ :=
  l.c + l.k0 * M0 + l.kst * Mst + l.kh * H + l.klq * Lq

@[expose] def LN.zero : LN := ⟨0, 0, 0, 0, 0⟩
@[expose] def LN.const (c : ℕ) : LN := ⟨c, 0, 0, 0, 0⟩
@[expose] def LN.lit0 : LN := ⟨0, 1, 0, 0, 0⟩
@[expose] def LN.stBase : LN := ⟨0, 1, 1, 0, 0⟩
@[expose] def LN.inc (d : ℕ) (l : LN) : LN := ⟨l.c + d, l.k0, l.kst, l.kh, l.klq⟩
@[expose] def LN.incH (d : ℕ) (l : LN) : LN := ⟨l.c, l.k0, l.kst, l.kh + d, l.klq⟩
@[expose] def LN.incM0 (d : ℕ) (l : LN) : LN := ⟨l.c, l.k0 + d, l.kst, l.kh, l.klq⟩
@[expose] def LN.add (a b : LN) : LN :=
  ⟨a.c + b.c, a.k0 + b.k0, a.kst + b.kst, a.kh + b.kh, a.klq + b.klq⟩
@[expose] def LN.join (a b : LN) : LN :=
  ⟨max a.c b.c, max a.k0 b.k0, max a.kst b.kst, max a.kh b.kh, max a.klq b.klq⟩
@[expose] def LN.leB (a b : LN) : Bool :=
  decide (a.c ≤ b.c) && decide (a.k0 ≤ b.k0) && decide (a.kst ≤ b.kst) &&
    decide (a.kh ≤ b.kh) && decide (a.klq ≤ b.klq)
@[expose] def LN.stepHB (d : ℕ) (inv s2 : LN) : Bool :=
  decide (s2.c ≤ inv.c + d) && decide (s2.k0 ≤ inv.k0) && decide (s2.kst ≤ inv.kst) &&
    decide (s2.kh ≤ inv.kh) && decide (s2.klq ≤ inv.klq)
@[expose] def LN.stepStB (l : LN) : Bool :=
  decide (l.c ≤ 4) && decide (l.k0 ≤ 1) && decide (l.kst ≤ 1) &&
    decide (l.kh ≤ 3) && decide (l.klq = 0)
@[expose] def LN.okCap (l : LN) : Bool := l.leB ⟨3990000, 7, 4, 4, 8⟩

theorem LN.eval_join_left (M0 Mst H Lq : ℕ) (a b : LN) :
    a.eval M0 Mst H Lq ≤ (a.join b).eval M0 Mst H Lq := by
  simp only [LN.join, LN.eval]
  have := Nat.mul_le_mul_right M0 (Nat.le_max_left a.k0 b.k0)
  have := Nat.mul_le_mul_right Mst (Nat.le_max_left a.kst b.kst)
  have := Nat.mul_le_mul_right H (Nat.le_max_left a.kh b.kh)
  have := Nat.mul_le_mul_right Lq (Nat.le_max_left a.klq b.klq)
  have := Nat.le_max_left a.c b.c; omega

theorem LN.eval_join_right (M0 Mst H Lq : ℕ) (a b : LN) :
    b.eval M0 Mst H Lq ≤ (a.join b).eval M0 Mst H Lq := by
  simp only [LN.join, LN.eval]
  have := Nat.mul_le_mul_right M0 (Nat.le_max_right a.k0 b.k0)
  have := Nat.mul_le_mul_right Mst (Nat.le_max_right a.kst b.kst)
  have := Nat.mul_le_mul_right H (Nat.le_max_right a.kh b.kh)
  have := Nat.mul_le_mul_right Lq (Nat.le_max_right a.klq b.klq)
  have := Nat.le_max_right a.c b.c; omega

theorem LN.eval_le_of_leB {a b : LN} (h : a.leB b = true) (M0 Mst H Lq : ℕ) :
    a.eval M0 Mst H Lq ≤ b.eval M0 Mst H Lq := by
  simp only [LN.leB, Bool.and_eq_true, decide_eq_true_eq] at h; simp only [LN.eval]
  have := Nat.mul_le_mul_right M0 h.1.1.1.2; have := Nat.mul_le_mul_right Mst h.1.1.2
  have := Nat.mul_le_mul_right H h.1.2; have := Nat.mul_le_mul_right Lq h.2; omega

theorem LN.eval_stepHB {d : ℕ} {inv s2 : LN} (h : LN.stepHB d inv s2 = true) (M0 Mst H Lq : ℕ) :
    s2.eval M0 Mst H Lq ≤ inv.eval M0 Mst H Lq + d := by
  simp only [LN.stepHB, Bool.and_eq_true, decide_eq_true_eq] at h; simp only [LN.eval]
  have := Nat.mul_le_mul_right M0 h.1.1.1.2; have := Nat.mul_le_mul_right Mst h.1.1.2
  have := Nat.mul_le_mul_right H h.1.2; have := Nat.mul_le_mul_right Lq h.2; omega

theorem LN.eval_incH (d M0 Mst H Lq : ℕ) (l : LN) :
    (l.incH d).eval M0 Mst H Lq = l.eval M0 Mst H Lq + d * H := by
  simp only [LN.incH, LN.eval, Nat.add_mul]; omega

theorem LN.eval_incM0 (d M0 Mst H Lq : ℕ) (l : LN) :
    (l.incM0 d).eval M0 Mst H Lq = l.eval M0 Mst H Lq + d * M0 := by
  simp only [LN.incM0, LN.eval, Nat.add_mul]; omega

theorem LN.eval_le_cap_shift {l : LN} (h : l.okCap = true) {M0 sh0 : ℕ} (hsh : sh0 ≤ M0)
    (Mst H Lq : ℕ) :
    l.eval M0 Mst H Lq + sh0 ≤ 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq := by
  have hb := LN.eval_le_of_leB h M0 Mst H Lq; simp only [LN.eval] at hb ⊢; omega

@[expose] def auCkBaseOk : AtomicSort → Bool
  | .pbytes _ | .bytes _ | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ => true
  | _ => false

@[expose] def auCkTyOk : Ty pqAtomicSig → Bool
  | .base s => auCkBaseOk s | .unit | .bool | .nat => true
  | .opt t | .list t | .tbl t => auCkTyOk t
  | .prod t u | .sum t u => auCkTyOk t && auCkTyOk u

@[expose] def auCkFlatTy : Ty pqAtomicSig → Bool
  | .base s => auCkBaseOk s | .unit | .bool | .nat => true
  | .opt t => auCkFlatTy t | .prod t u | .sum t u => auCkFlatTy t && auCkFlatTy u
  | .list _ | .tbl _ => false

@[expose] def tyNodeCnt : Ty pqAtomicSig → ℕ
  | .base _ | .unit | .bool | .nat | .list _ | .tbl _ => 1
  | .opt t => tyNodeCnt t + 1
  | .prod t u | .sum t u => tyNodeCnt t + tyNodeCnt u + 1

@[reducible, expose] def BaseCk : AtomicSort → Type
  | .pbytes _ | .bytes _ => BLen | .fin _ => LN | _ => Unit

@[expose] def baseCkBot (b : BLen) (l : LN) : (s : AtomicSort) → BaseCk s
  | .pbytes _ | .bytes _ => b | .fin _ => l
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .pk | .idKey
  | .plain | .pt | .ghostSt | .binSt => ()

@[expose] def baseCkJoin : (s : AtomicSort) → BaseCk s → BaseCk s → BaseCk s
  | .pbytes _, a, b | .bytes _, a, b => a.join b | .fin _, a, b => a.join b
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => ()

@[expose] def baseCkLeB : (s : AtomicSort) → BaseCk s → BaseCk s → Bool
  | .pbytes _, a, b | .bytes _, a, b => a.leB b | .fin _, a, b => a.leB b
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => true

@[expose] def baseCkStepHB (d : ℕ) : (s : AtomicSort) → BaseCk s → BaseCk s → Bool
  | .pbytes _, inv, s2 | .bytes _, inv, s2 => s2.leB inv
  | .fin _, inv, s2 => LN.stepHB d inv s2
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => true

@[expose] def baseCkStepStB : (s : AtomicSort) → BaseCk s → BaseCk s → Bool
  | .pbytes _, out, st | .bytes _, out, st => out.normLq.leB st
  | .fin _, out, _ => out.stepStB
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => true

@[expose] def baseCkNormSt : (s : AtomicSort) → BaseCk s → BaseCk s
  | .pbytes _, b | .bytes _, b => b.normLq | .fin _, _ => LN.stBase | _, a => a

@[expose] def baseCkIncH (d : ℕ) : (s : AtomicSort) → BaseCk s → BaseCk s
  | .fin _, l => l.incH d | _, a => a

@[expose] def baseCkIncM0 (d : ℕ) : (s : AtomicSort) → BaseCk s → BaseCk s
  | .fin _, l => l.incM0 d | _, a => a

@[expose] def baseCkCapOk : (s : AtomicSort) → BaseCk s → Bool
  | .pbytes _, b | .bytes _, b => b.okCap | .fin _, l => l.okCap | s, _ => auCkBaseOk s

@[reducible, expose] def TyCk : Ty pqAtomicSig → Type
  | .base s => BaseCk s | .unit | .bool => Unit | .nat => LN
  | .opt t | .tbl t => TyCk t | .prod t u | .sum t u => TyCk t × TyCk u
  | .list t => LN × TyCk t

@[expose] def tyCkBot (b : BLen) (l : LN) : (t : Ty pqAtomicSig) → TyCk t
  | .base s => baseCkBot b l s | .unit | .bool => () | .nat => l
  | .opt t | .tbl t => tyCkBot b l t
  | .prod t u | .sum t u => (tyCkBot b l t, tyCkBot b l u)
  | .list t => (l, tyCkBot b l t)

@[expose] def tyCkJoin : (t : Ty pqAtomicSig) → TyCk t → TyCk t → TyCk t
  | .base s, a, b => baseCkJoin s a b | .unit, _, _ | .bool, _, _ => ()
  | .nat, a, b => a.join b | .opt t, a, b | .tbl t, a, b => tyCkJoin t a b
  | .prod t u, a, b | .sum t u, a, b => (tyCkJoin t a.1 b.1, tyCkJoin u a.2 b.2)
  | .list t, a, b => (a.1.join b.1, tyCkJoin t a.2 b.2)

@[expose] def tyCkLeB : (t : Ty pqAtomicSig) → TyCk t → TyCk t → Bool
  | .base s, a, b => baseCkLeB s a b | .unit, _, _ | .bool, _, _ => true
  | .nat, a, b => a.leB b | .opt t, a, b | .tbl t, a, b => tyCkLeB t a b
  | .prod t u, a, b | .sum t u, a, b => tyCkLeB t a.1 b.1 && tyCkLeB u a.2 b.2
  | .list t, a, b => a.1.leB b.1 && tyCkLeB t a.2 b.2

@[expose] def tyCkStepHB (d : ℕ) : (t : Ty pqAtomicSig) → TyCk t → TyCk t → Bool
  | .base s, inv, s2 => baseCkStepHB d s inv s2 | .unit, _, _ | .bool, _, _ => true
  | .nat, inv, s2 => LN.stepHB d inv s2
  | .opt t, inv, s2 | .tbl t, inv, s2 => tyCkStepHB d t inv s2
  | .prod t u, inv, s2 | .sum t u, inv, s2 => tyCkStepHB d t inv.1 s2.1 && tyCkStepHB d u inv.2 s2.2
  | .list t, inv, s2 => LN.stepHB d inv.1 s2.1 && tyCkStepHB d t inv.2 s2.2

@[expose] def tyCkStepStB : (t : Ty pqAtomicSig) → TyCk t → TyCk t → Bool
  | .base s, out, st => baseCkStepStB s out st | .unit, _, _ | .bool, _, _ => true
  | .nat, out, _ => out.stepStB
  | .opt t, out, st | .tbl t, out, st => tyCkStepStB t out st
  | .prod t u, out, st | .sum t u, out, st => tyCkStepStB t out.1 st.1 && tyCkStepStB u out.2 st.2
  | .list t, out, st => out.1.stepStB && tyCkStepStB t out.2 st.2

@[expose] def tyCkNormSt : (t : Ty pqAtomicSig) → TyCk t → TyCk t
  | .base s, a => baseCkNormSt s a | .unit, _ | .bool, _ => () | .nat, _ => LN.stBase
  | .opt t, a | .tbl t, a => tyCkNormSt t a
  | .prod t u, a | .sum t u, a => (tyCkNormSt t a.1, tyCkNormSt u a.2)
  | .list t, a => (LN.stBase, tyCkNormSt t a.2)

@[expose] def tyCkIncH (d : ℕ) : (t : Ty pqAtomicSig) → TyCk t → TyCk t
  | .base s, a => baseCkIncH d s a | .unit, _ | .bool, _ => () | .nat, a => a.incH d
  | .opt t, a | .tbl t, a => tyCkIncH d t a
  | .prod t u, a | .sum t u, a => (tyCkIncH d t a.1, tyCkIncH d u a.2)
  | .list t, a => (a.1.incH d, tyCkIncH d t a.2)

@[expose] def tyCkIncM0 (d : ℕ) : (t : Ty pqAtomicSig) → TyCk t → TyCk t
  | .base s, a => baseCkIncM0 d s a | .unit, _ | .bool, _ => () | .nat, a => a.incM0 d
  | .opt t, a | .tbl t, a => tyCkIncM0 d t a
  | .prod t u, a | .sum t u, a => (tyCkIncM0 d t a.1, tyCkIncM0 d u a.2)
  | .list t, a => (a.1.incM0 d, tyCkIncM0 d t a.2)

@[expose] def tyCkCapOk : (t : Ty pqAtomicSig) → TyCk t → Bool
  | .base s, b => baseCkCapOk s b | .unit, _ | .bool, _ => true | .nat, l => l.okCap
  | .opt t, a | .tbl t, a => tyCkCapOk t a
  | .prod t u, a | .sum t u, a => tyCkCapOk t a.1 && tyCkCapOk u a.2
  | .list t, a => a.1.okCap && tyCkCapOk t a.2

@[expose] def ValCkShift (L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ) :
    (t : Ty pqAtomicSig) → TyCk t → t.denote → Prop
  | .base (.pbytes _), b, v | .base (.bytes _), b, v => List.length v ≤ b.eval L1 L2 L3 L4 Lq
  | .base (.fin _), l, v => v.val ≤ l.eval M0 Mst H Lq + sh0
  | .base s, _, _ => auCkBaseOk s = true
  | .unit, _, _ | .bool, _, _ | .opt _, _, none => True
  | .nat, l, n => n ≤ l.eval M0 Mst H Lq + sh0
  | .opt t, sh, some x => ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t sh x
  | .prod t u, sh, v =>
      ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t sh.1 v.1 ∧
      ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 u sh.2 v.2
  | .sum t _, sh, .inl x => ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t sh.1 x
  | .sum _ u, sh, .inr y => ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 u sh.2 y
  | .list t, sh, xs =>
      xs.length ≤ sh.1.eval M0 Mst H Lq + sh0 ∧
      ∀ x ∈ xs, ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t sh.2 x
  | .tbl t, sh, f => ∀ i, ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t sh (f i)

abbrev ValCk (L1 L2 L3 L4 M0 Mst H Lq : ℕ) := ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0

@[expose] def TyCkRel (RB : BLen → BLen → Prop) (RN : LN → LN → Prop) :
    (t : Ty pqAtomicSig) → TyCk t → TyCk t → Prop
  | .base (.pbytes _), a, b | .base (.bytes _), a, b => RB a b
  | .base (.fin _), a, b | .nat, a, b => RN a b
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => True
  | .opt t, a, b | .tbl t, a, b => TyCkRel RB RN t a b
  | .prod t u, a, b | .sum t u, a, b => TyCkRel RB RN t a.1 b.1 ∧ TyCkRel RB RN u a.2 b.2
  | .list t, a, b => RN a.1 b.1 ∧ TyCkRel RB RN t a.2 b.2

theorem valCkShift_rel {L1 L2 L3 L4 M0 Mst H Lq sh0 L1' L2' L3' L4' M0' Mst' H' Lq' sh1 : ℕ}
    {RB : BLen → BLen → Prop} {RN : LN → LN → Prop}
    (hB : ∀ a b, RB a b → a.eval L1 L2 L3 L4 Lq ≤ b.eval L1' L2' L3' L4' Lq')
    (hN : ∀ a b, RN a b → a.eval M0 Mst H Lq + sh0 ≤ b.eval M0' Mst' H' Lq' + sh1) :
    ∀ (t : Ty pqAtomicSig) (a b : TyCk t) {v : t.denote},
      TyCkRel RB RN t a b → ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t a v →
      ValCkShift L1' L2' L3' L4' M0' Mst' H' Lq' sh1 t b v
  | .base s, a, b, _, hr, hv => by
      cases s
      case pbytes _ | bytes _ => exact le_trans hv (hB a b hr)
      case fin _ => exact le_trans hv (hN a b hr)
      all_goals exact hv
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ | .opt _, _, _, none, _, _ => trivial
  | .nat, a, b, _, hr, hv => le_trans hv (hN a b hr)
  | .opt t, a, b, some _, hr, hv => valCkShift_rel hB hN t a b hr hv
  | .prod t u, a, b, _, hr, hv =>
      ⟨valCkShift_rel hB hN t a.1 b.1 hr.1 hv.1, valCkShift_rel hB hN u a.2 b.2 hr.2 hv.2⟩
  | .sum t _, a, b, .inl _, hr, hv => valCkShift_rel hB hN t a.1 b.1 hr.1 hv
  | .sum _ u, a, b, .inr _, hr, hv => valCkShift_rel hB hN u a.2 b.2 hr.2 hv
  | .list t, a, b, _, hr, hv =>
      ⟨le_trans hv.1 (hN a.1 b.1 hr.1), fun x hx => valCkShift_rel hB hN t a.2 b.2 hr.2 (hv.2 x hx)⟩
  | .tbl t, a, b, _, hr, hv => fun i => valCkShift_rel hB hN t a b hr (hv i)

theorem tyCkRel_eq (t : Ty pqAtomicSig) (a : TyCk t) : TyCkRel Eq Eq t a a := by
  induction t <;> try trivial
  case base s => cases s <;> trivial
  case opt t ih | tbl t ih => exact ih a
  case prod t u iht ihu | sum t u iht ihu => exact ⟨iht a.1, ihu a.2⟩
  case list t ih => exact ⟨rfl, ih a.2⟩

theorem valCkShift_mono_sh {L1 L2 L3 L4 M0 Mst H Lq s0 s1 : ℕ} (hs : s0 ≤ s1)
    (t : Ty pqAtomicSig) (sh : TyCk t) {v : t.denote}
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq s0 t sh v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq s1 t sh v :=
  valCkShift_rel (fun _ _ h => h ▸ le_rfl) (fun _ _ h => by subst h; omega) t sh sh
    (tyCkRel_eq t sh) hv

theorem valCkShift_join_left {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ}
    (t : Ty pqAtomicSig) (a b : TyCk t) {v : t.denote}
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t a v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t (tyCkJoin t a b) v := by
  refine valCkShift_rel
    (RB := fun (x y : BLen) => ∃ z, y = BLen.join x z)
    (RN := fun (x y : LN) => ∃ z, y = LN.join x z)
    (fun x _ ⟨z, hy⟩ => hy ▸ BLen.eval_join_left _ _ _ _ _ x z)
    (fun x _ ⟨z, hy⟩ => hy ▸ Nat.add_le_add_right (LN.eval_join_left _ _ _ _ x z) _)
    t a (tyCkJoin t a b) ?_ hv
  clear v hv; revert a b
  induction t with
  | base s => intro a b; cases s <;> first | exact ⟨b, rfl⟩ | trivial
  | unit | bool => intros; trivial
  | nat => intro a b; exact ⟨b, rfl⟩
  | opt _ ih | tbl _ ih => intro a b; exact ih a b
  | prod _ _ iht ihu | sum _ _ iht ihu => intro a b; exact ⟨iht a.1 b.1, ihu a.2 b.2⟩
  | list _ ih => intro a b; exact ⟨⟨b.1, rfl⟩, ih a.2 b.2⟩

theorem valCkShift_join_right {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ}
    (t : Ty pqAtomicSig) (a b : TyCk t) {v : t.denote}
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t b v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t (tyCkJoin t a b) v := by
  refine valCkShift_rel
    (RB := fun (x y : BLen) => ∃ z, y = BLen.join z x)
    (RN := fun (x y : LN) => ∃ z, y = LN.join z x)
    (fun x _ ⟨z, hy⟩ => hy ▸ BLen.eval_join_right _ _ _ _ _ z x)
    (fun x _ ⟨z, hy⟩ => hy ▸ Nat.add_le_add_right (LN.eval_join_right _ _ _ _ z x) _)
    t b (tyCkJoin t a b) ?_ hv
  clear v hv; revert a b
  induction t with
  | base s => intro a b; cases s <;> first | exact ⟨a, rfl⟩ | trivial
  | unit | bool => intros; trivial
  | nat => intro a b; exact ⟨a, rfl⟩
  | opt _ ih | tbl _ ih => intro a b; exact ih a b
  | prod _ _ iht ihu | sum _ _ iht ihu => intro a b; exact ⟨iht a.1 b.1, ihu a.2 b.2⟩
  | list _ ih => intro a b; exact ⟨⟨a.1, rfl⟩, ih a.2 b.2⟩

private theorem tyCkLeB_rel (t : Ty pqAtomicSig) (a b : TyCk t) (h : tyCkLeB t a b = true) :
    TyCkRel (fun x y => x.leB y = true) (fun x y => x.leB y = true) t a b := by
  induction t with
  | base s => cases s <;> first | exact h | trivial
  | unit | bool => trivial
  | nat => exact h
  | opt _ ih | tbl _ ih => exact ih a b h
  | prod _ _ iht ihu | sum _ _ iht ihu =>
      simp only [tyCkLeB, Bool.and_eq_true] at h; exact ⟨iht a.1 b.1 h.1, ihu a.2 b.2 h.2⟩
  | list _ ih =>
      simp only [tyCkLeB, Bool.and_eq_true] at h; exact ⟨h.1, ih a.2 b.2 h.2⟩

theorem valCkShift_of_leB {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ}
    (t : Ty pqAtomicSig) (a b : TyCk t) {v : t.denote}
    (hle : tyCkLeB t a b = true) (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t a v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t b v :=
  valCkShift_rel (fun _ _ h => BLen.eval_le_of_leB h _ _ _ _ _)
    (fun _ _ h => Nat.add_le_add_right (LN.eval_le_of_leB h _ _ _ _) _)
    t a b (tyCkLeB_rel t a b hle) hv

theorem valCkShift_stepHB {L1 L2 L3 L4 M0 Mst H Lq d j : ℕ}
    (t : Ty pqAtomicSig) (inv s2 : TyCk t) {v : t.denote}
    (hst : tyCkStepHB d t inv s2 = true)
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq (d * j) t s2 v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq (d * (j + 1)) t inv v := by
  refine valCkShift_rel (RB := fun x y => x.leB y = true) (RN := fun x y => LN.stepHB d y x = true)
    (fun _ _ h => BLen.eval_le_of_leB h _ _ _ _ _)
    (fun x y h => by have := LN.eval_stepHB h M0 Mst H Lq; rw [Nat.mul_add, Nat.mul_one]; omega)
    t s2 inv ?_ hv
  clear v hv; revert inv s2
  induction t with
  | base s => intro inv s2 hst; cases s <;> first | exact hst | trivial
  | unit | bool => intros; trivial
  | nat => intro inv s2 hst; exact hst
  | opt _ ih | tbl _ ih => intro inv s2 hst; exact ih inv s2 hst
  | prod _ _ iht ihu | sum _ _ iht ihu =>
      intro inv s2 hst; simp only [tyCkStepHB, Bool.and_eq_true] at hst
      exact ⟨iht inv.1 s2.1 hst.1, ihu inv.2 s2.2 hst.2⟩
  | list _ ih =>
      intro inv s2 hst; simp only [tyCkStepHB, Bool.and_eq_true] at hst
      exact ⟨hst.1, ih inv.2 s2.2 hst.2⟩

theorem valCkShift_to_incH {L1 L2 L3 L4 M0 Mst H Lq d j : ℕ} (hj : j ≤ H)
    (t : Ty pqAtomicSig) (inv : TyCk t) {v : t.denote}
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq (d * j) t inv v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 t (tyCkIncH d t inv) v := by
  refine valCkShift_rel (RB := Eq) (RN := fun x y => y = x.incH d)
    (fun _ _ h => h ▸ le_rfl)
    (fun x _ hy => by subst hy; rw [LN.eval_incH]; have := Nat.mul_le_mul_left d hj; omega)
    t inv (tyCkIncH d t inv) ?_ hv
  clear v hv; revert inv
  induction t with
  | base s => intro inv; cases s <;> trivial
  | unit | bool => intros; trivial
  | nat => intro _; rfl
  | opt _ ih | tbl _ ih => intro inv; exact ih inv
  | prod _ _ iht ihu | sum _ _ iht ihu => intro inv; exact ⟨iht inv.1, ihu inv.2⟩
  | list _ ih => intro inv; exact ⟨rfl, ih inv.2⟩

theorem valCkShift_to_incM0 {L1 L2 L3 L4 M0 Mst H Lq d j : ℕ} (hj : j ≤ M0)
    (t : Ty pqAtomicSig) (inv : TyCk t) {v : t.denote}
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq (d * j) t inv v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 t (tyCkIncM0 d t inv) v := by
  refine valCkShift_rel (RB := Eq) (RN := fun x y => y = x.incM0 d)
    (fun _ _ h => h ▸ le_rfl)
    (fun x _ hy => by subst hy; rw [LN.eval_incM0]; have := Nat.mul_le_mul_left d hj; omega)
    t inv (tyCkIncM0 d t inv) ?_ hv
  clear v hv; revert inv
  induction t with
  | base s => intro inv; cases s <;> trivial
  | unit | bool => intros; trivial
  | nat => intro _; rfl
  | opt _ ih | tbl _ ih => intro inv; exact ih inv
  | prod _ _ iht ihu | sum _ _ iht ihu => intro inv; exact ⟨iht inv.1, ihu inv.2⟩
  | list _ ih => intro inv; exact ⟨rfl, ih inv.2⟩

theorem valCk_stepSt {L1 L2 L3 L4 M0 Mst H Lq : ℕ} (hsum : L1 + L2 + L3 + L4 ≤ Lq)
    (t : Ty pqAtomicSig) (out st : TyCk t) {v : t.denote}
    (hst : tyCkStepStB t out (tyCkNormSt t st) = true)
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 t out v) :
    ValCkShift 0 0 0 0 M0 (Mst + (4 + 3 * H)) H Lq 0 t (tyCkNormSt t st) v := by
  refine valCkShift_rel (RB := fun x y => x.normLq.leB y = true)
    (RN := fun x y => x.stepStB = true ∧ y = LN.stBase)
    (fun x y h => le_trans (BLen.eval_le_normLq hsum x) (by
      have h2 := BLen.eval_le_of_leB h 0 0 0 0 Lq
      simp only [BLen.normLq, BLen.eval] at h2 ⊢; omega))
    (fun x _ ⟨h, hy⟩ => by
      subst hy
      simp only [LN.stepStB, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [LN.stBase, LN.eval, Nat.one_mul, Nat.zero_mul]
      have := Nat.mul_le_mul_right M0 h.1.1.1.2; have := Nat.mul_le_mul_right Mst h.1.1.2
      have := Nat.mul_le_mul_right H h.1.2; rw [h.2, Nat.zero_mul]; omega)
    t out (tyCkNormSt t st) ?_ hv
  clear v hv; revert out st
  induction t with
  | base s => intro out st hst; cases s <;> first | exact hst | exact ⟨hst, rfl⟩ | trivial
  | unit | bool => intros; trivial
  | nat => intro out _ hst; exact ⟨hst, rfl⟩
  | opt _ ih | tbl _ ih => intro out st hst; exact ih out st hst
  | prod _ _ iht ihu | sum _ _ iht ihu =>
      intro out st hst; simp only [tyCkStepStB, tyCkNormSt, Bool.and_eq_true] at hst
      exact ⟨iht out.1 st.1 hst.1, ihu out.2 st.2 hst.2⟩
  | list _ ih =>
      intro out st hst; simp only [tyCkStepStB, tyCkNormSt, Bool.and_eq_true] at hst
      exact ⟨⟨hst.1, rfl⟩, ih out.2 st.2 hst.2⟩

theorem valCk_weaken_L {L1 L2 L3 L4 M0 Mst H Lq : ℕ}
    (t : Ty pqAtomicSig) (st : TyCk t) {v : t.denote}
    (hv : ValCkShift 0 0 0 0 M0 Mst H Lq 0 t (tyCkNormSt t st) v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 t (tyCkNormSt t st) v := by
  refine valCkShift_rel (RB := fun (x y : BLen) => ∃ z : BLen, x = z.normLq ∧ y = z.normLq) (RN := Eq)
    (fun _ _ ⟨z, hx, hy⟩ => by subst hx; subst hy; simp [BLen.normLq, BLen.eval])
    (fun _ _ h => h ▸ le_rfl) t _ _ ?_ hv
  clear v hv; revert st
  induction t with
  | base s => intro st; cases s <;> first | exact ⟨st, rfl, rfl⟩ | trivial
  | unit | bool => intros; trivial
  | nat => intro _; rfl
  | opt _ ih | tbl _ ih => intro st; exact ih st
  | prod _ _ iht ihu | sum _ _ iht ihu => intro st; exact ⟨iht st.1, ihu st.2⟩
  | list _ ih => intro st; exact ⟨rfl, ih st.2⟩

inductive EnvCkShp : List (Ty pqAtomicSig) → Type
  | nil : EnvCkShp []
  | cons {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} : TyCk t → EnvCkShp Γ → EnvCkShp (t :: Γ)

@[expose] def EnvCkShp.get : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvCkShp Γ → Var Γ t → TyCk t
  | _, _, .cons s _, .zero => s
  | _, _, .cons _ sh, .succ v => sh.get v

@[expose] def EnvCkShift (L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ) :
    {Γ : List (Ty pqAtomicSig)} → EnvCkShp Γ → Env Γ → Prop
  | [], .nil, .nil => True
  | t :: _, .cons s sh, .cons x ρ =>
      ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t s x ∧ EnvCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 sh ρ

@[expose] def envCkCapOk : {Γ : List (Ty pqAtomicSig)} → EnvCkShp Γ → Bool
  | [], .nil => true
  | t :: _, .cons s sh => tyCkCapOk t s && envCkCapOk sh

theorem envCkShift_get {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (sh : EnvCkShp Γ) (ρ : Env Γ) (v : Var Γ t),
      EnvCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 sh ρ →
        ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t (sh.get v) (ρ.get v)
  | _ :: _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ sh, .cons _ ρ, .succ v, h => envCkShift_get sh ρ v h.2

theorem envCkShift_mono_sh {L1 L2 L3 L4 M0 Mst H Lq s0 s1 : ℕ} (hs : s0 ≤ s1) :
    ∀ {Γ : List (Ty pqAtomicSig)} (sh : EnvCkShp Γ) (ρ : Env Γ),
      EnvCkShift L1 L2 L3 L4 M0 Mst H Lq s0 sh ρ → EnvCkShift L1 L2 L3 L4 M0 Mst H Lq s1 sh ρ
  | [], .nil, .nil, _ => trivial
  | t :: _, .cons s sh, .cons _ ρ, h =>
      ⟨valCkShift_mono_sh hs t s h.1, envCkShift_mono_sh hs sh ρ h.2⟩

theorem tyCkCapOk_bot {b : BLen} {l : LN} (hb : b.okCap = true) (hl : l.okCap = true) :
    ∀ (t : Ty pqAtomicSig), auCkTyOk t = true → tyCkCapOk t (tyCkBot b l t) = true
  | .base s, ht => by cases s <;> first | exact hb | exact hl | exact ht
  | .unit, _ | .bool, _ => rfl | .nat, _ => hl
  | .opt t, ht | .tbl t, ht => tyCkCapOk_bot hb hl t ht
  | .prod t u, ht | .sum t u, ht => by
      simp only [auCkTyOk, Bool.and_eq_true] at ht
      simp [tyCkCapOk, tyCkBot, tyCkCapOk_bot hb hl t ht.1, tyCkCapOk_bot hb hl u ht.2]
  | .list t, ht => by simp [tyCkCapOk, tyCkBot, hl, tyCkCapOk_bot hb hl t ht]

theorem tyCkCapOk_join : ∀ (t : Ty pqAtomicSig) (a b : TyCk t),
    tyCkCapOk t a = true → tyCkCapOk t b = true → tyCkCapOk t (tyCkJoin t a b) = true
  | .base s, a, b, ha, hb => by
      cases s
      case pbytes _ | bytes _ =>
        simp only [tyCkCapOk, baseCkCapOk, baseCkJoin, BLen.okCap, BLen.leB, BLen.join,
          Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
        exact ⟨⟨⟨⟨⟨max_le ha.1.1.1.1.1 hb.1.1.1.1.1, max_le ha.1.1.1.1.2 hb.1.1.1.1.2⟩,
          max_le ha.1.1.1.2 hb.1.1.1.2⟩, max_le ha.1.1.2 hb.1.1.2⟩,
          max_le ha.1.2 hb.1.2⟩, max_le ha.2 hb.2⟩
      case fin _ =>
        simp only [tyCkCapOk, baseCkCapOk, baseCkJoin, LN.okCap, LN.leB, LN.join,
          Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
        exact ⟨⟨⟨⟨max_le ha.1.1.1.1 hb.1.1.1.1, max_le ha.1.1.1.2 hb.1.1.1.2⟩,
          max_le ha.1.1.2 hb.1.1.2⟩, max_le ha.1.2 hb.1.2⟩, max_le ha.2 hb.2⟩
      all_goals exact ha
  | .unit, _, _, _, _ | .bool, _, _, _, _ => rfl
  | .nat, a, b, ha, hb => by
      change LN.okCap (LN.join a b) = true
      change LN.okCap a = true at ha
      change LN.okCap b = true at hb
      dsimp only [LN.okCap, LN.leB, LN.join] at ha hb ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
      exact ⟨⟨⟨⟨max_le ha.1.1.1.1 hb.1.1.1.1, max_le ha.1.1.1.2 hb.1.1.1.2⟩,
        max_le ha.1.1.2 hb.1.1.2⟩, max_le ha.1.2 hb.1.2⟩, max_le ha.2 hb.2⟩
  | .opt t, a, b, ha, hb | .tbl t, a, b, ha, hb => tyCkCapOk_join t a b ha hb
  | .prod t u, a, b, ha, hb | .sum t u, a, b, ha, hb => by
      simp only [tyCkCapOk, Bool.and_eq_true] at ha hb ⊢
      exact ⟨tyCkCapOk_join t a.1 b.1 ha.1 hb.1, tyCkCapOk_join u a.2 b.2 ha.2 hb.2⟩
  | .list t, a, b, ha, hb => by
      simp only [tyCkCapOk, Bool.and_eq_true] at ha hb ⊢
      refine ⟨?_, tyCkCapOk_join t a.2 b.2 ha.2 hb.2⟩
      simp only [LN.okCap, LN.leB, LN.join, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
      exact ⟨⟨⟨⟨max_le ha.1.1.1.1.1 hb.1.1.1.1.1, max_le ha.1.1.1.1.2 hb.1.1.1.1.2⟩,
        max_le ha.1.1.1.2 hb.1.1.1.2⟩, max_le ha.1.1.2 hb.1.1.2⟩, max_le ha.1.2 hb.1.2⟩

private theorem base_sEnc_le {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ} (hsum : L1 + L2 + L3 + L4 ≤ Lq)
    (hsh : sh0 ≤ M0) (s : AtomicSort) (sh : BaseCk s) (v : pqAtomicSig.den s)
    (hcap : baseCkCapOk s sh = true)
    (hlog192 : ∀ k, k ≤ 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq → Nat.log 2 k < 192)
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (.base s) sh v) :
    (sEnc (S := pqAtomicSig) s v).length ≤ 9 * (4000000 + 8 * Lq) + 513 := by
  cases s with
  | pbytes _ => rw [sEnc_pbytes_len]; have := BLen.eval_le_cap hcap hsum; dsimp only [ValCkShift] at hv; omega
  | bytes _ => rw [sEnc_bytes_len]; have := BLen.eval_le_cap hcap hsum; dsimp only [ValCkShift] at hv; omega
  | fin _ =>
      change (BitCodec.encode v.val).length ≤ _
      have hl := LN.eval_le_cap_shift hcap hsh Mst H Lq
      have := hlog192 v.val (le_trans hv hl)
      have hlen := Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le v.val
      unfold bits at hlen; omega
  | pu32 => rw [sEnc_pu32_len]; omega
  | u8 => change (BitCodec.encode (α := BitVec 8) v).length ≤ _; simp
  | u32 => change (BitCodec.encode (α := BitVec 32) v).length ≤ _; simp
  | u64 => change (BitCodec.encode (α := BitVec 64) v).length ≤ _; simp
  | bv128 => change (BitCodec.encode (α := BitVec 128) v).length ≤ _; simp
  | bv256 => change (BitCodec.encode (α := BitVec 256) v).length ≤ _; simp
  | bv512 => change (BitCodec.encode (α := BitVec 512) v).length ≤ _; simp
  | pk | idKey | plain | pt | ghostSt | binSt => exact Bool.noConfusion hv

theorem valCkShift_valFitsW {w L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ}
    (hsum : L1 + L2 + L3 + L4 ≤ Lq) (hsh : sh0 ≤ M0)
    (hB : Fits w (9 * (4000000 + 8 * Lq) + 513))
    (hN : Fits w (4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq))
    (hlog192 : ∀ k, k ≤ 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq → Nat.log 2 k < 192) :
    ∀ (t : Ty pqAtomicSig) (sh : TyCk t) {v : t.denote},
      tyCkCapOk t sh = true → ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t sh v → ValFitsW w sEnc t v
  | .base s, sh, v, hc, hv => fits_mono (base_sEnc_le hsum hsh s sh v hc hlog192 hv) hB
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .opt _, _, none, _, _ => trivial
  | .nat, sh, _, hc, hv => fits_mono (le_trans hv (LN.eval_le_cap_shift hc hsh Mst H Lq)) hN
  | .opt t, sh, some _, hc, hv => valCkShift_valFitsW hsum hsh hB hN hlog192 t sh hc hv
  | .prod t u, sh, _, hc, hv => by
      simp only [tyCkCapOk, Bool.and_eq_true] at hc
      exact ⟨valCkShift_valFitsW hsum hsh hB hN hlog192 t sh.1 hc.1 hv.1,
        valCkShift_valFitsW hsum hsh hB hN hlog192 u sh.2 hc.2 hv.2⟩
  | .sum t _, sh, .inl _, hc, hv => by
      simp only [tyCkCapOk, Bool.and_eq_true] at hc
      exact valCkShift_valFitsW hsum hsh hB hN hlog192 t sh.1 hc.1 hv
  | .sum _ u, sh, .inr _, hc, hv => by
      simp only [tyCkCapOk, Bool.and_eq_true] at hc
      exact valCkShift_valFitsW hsum hsh hB hN hlog192 u sh.2 hc.2 hv
  | .list t, sh, _, hc, hv => by
      simp only [tyCkCapOk, Bool.and_eq_true] at hc
      exact ⟨fits_mono (le_trans hv.1 (LN.eval_le_cap_shift hc.1 hsh Mst H Lq)) hN,
        fun x hx => valCkShift_valFitsW hsum hsh hB hN hlog192 t sh.2 hc.2 (hv.2 x hx)⟩
  | .tbl t, sh, _, hc, hv => fun i _ => valCkShift_valFitsW hsum hsh hB hN hlog192 t sh hc (hv i)

theorem flat_ty_io_le {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ}
    (hsum : L1 + L2 + L3 + L4 ≤ Lq) (hsh : sh0 ≤ M0)
    (hlog192 : ∀ k, k ≤ 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq → Nat.log 2 k < 192) :
    ∀ (t : Ty pqAtomicSig) (sh : TyCk t) (v : t.denote),
      auCkFlatTy t = true → tyCkCapOk t sh = true →
      ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t sh v →
      t.io v ≤ tyNodeCnt t * ((4000000 + 8 * Lq) / 32 + 6)
  | .base s, sh, v, _, hc, hv => by
      dsimp only [Ty.io, tyNodeCnt, Nat.one_mul]
      cases s with
      | pbytes _ | bytes _ =>
          have := BLen.eval_le_cap hc hsum; dsimp only [ValCkShift] at hv
          change (v.length + 31) / 32 + 1 ≤ _; omega
      | fin _ =>
          have hl := LN.eval_le_cap_shift hc hsh Mst H Lq
          have := hlog192 v.val (le_trans hv hl)
          change bits v.val / 256 + 1 ≤ _; unfold bits; omega
      | pu32 | u8 | u32 | u64 | bv128 | bv256 => change 1 ≤ _; omega
      | bv512 => change 2 ≤ _; omega
      | pk | idKey | plain | pt | ghostSt | binSt => exact Bool.noConfusion hv
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => by
      dsimp only [Ty.io, tyNodeCnt]; omega
  | .opt _, _, none, _, _, _ => by
      dsimp only [Ty.io, tyNodeCnt]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .nat, sh, n, _, hc, hv => by
      have hl := LN.eval_le_cap_shift hc hsh Mst H Lq
      have := hlog192 n (le_trans hv hl)
      dsimp only [Ty.io, tyNodeCnt]; unfold bits; omega
  | .opt t, sh, some x, hf, hc, hv => by
      have ih := flat_ty_io_le hsum hsh hlog192 t sh x hf hc hv
      dsimp only [Ty.io, tyNodeCnt]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .prod t u, sh, v, hf, hc, hv => by
      simp only [auCkFlatTy, tyCkCapOk, Bool.and_eq_true] at hf hc
      have ih1 := flat_ty_io_le hsum hsh hlog192 t sh.1 v.1 hf.1 hc.1 hv.1
      have ih2 := flat_ty_io_le hsum hsh hlog192 u sh.2 v.2 hf.2 hc.2 hv.2
      dsimp only [Ty.io, tyNodeCnt]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .sum t _, sh, .inl x, hf, hc, hv => by
      simp only [auCkFlatTy, tyCkCapOk, Bool.and_eq_true] at hf hc
      have ih := flat_ty_io_le hsum hsh hlog192 t sh.1 x hf.1 hc.1 hv
      dsimp only [Ty.io, tyNodeCnt]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .sum _ u, sh, .inr y, hf, hc, hv => by
      simp only [auCkFlatTy, tyCkCapOk, Bool.and_eq_true] at hf hc
      have ih := flat_ty_io_le hsum hsh hlog192 u sh.2 y hf.2 hc.2 hv
      dsimp only [Ty.io, tyNodeCnt]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .list _, _, _, hf, _, _ | .tbl _, _, _, hf, _, _ => Bool.noConfusion hf

/-! ### Pure-Operator Evaluator & Soundness (`evalOpCk`, `evalOpCk_sound`) -/

@[expose] def evalOpCkRaw : (o : AtomicPureOp) → TyCk (pqAtomicOps.dom o) →
    Option (TyCk (pqAtomicOps.cod o))
  | .pbytesLit _ v, _ | .bytesLit _ v, _ => some (.const v.length)
  | .pbytesCat _ _, (a, b) | .bytesCat _ _, (a, b) => some (a.add b)
  | .bytesAppend8, (a, _) => some (a.inc 8)
  | .bytesAppend16, (a, _) => some (a.inc 16)
  | .pbytesCons _ _, a | .bytesCons _ _, a => some (a.inc 1)
  | .pbytesWiden _ _, a | .bytesWiden _ _, a | .pbytesToBytes _, a | .bytesToPbytes _, a => some a
  | .pbytesTakeK _ k, _ | .bytesTakeK _ k, _ => some (.const k)
  | .pbytesTake _, (_, b) | .bytesTake _, (_, b)
  | .pbytesDrop _, (_, b) | .bytesDrop _, (_, b) => some b
  | .pbytesLen _, b | .bytesLen _, b => some ⟨b.c, 0, 0, 0, b.kqTot⟩
  | .pbVarint, _ => some (.const 193)
  | .bv256ToPbytes32, _ | .bv256ToBytes32, _ => some (.const 32)
  | .u32BeBytes, _ => some (.const 4)
  | .u64LeBytes, _ => some (.const 8)
  | .bv128ToBytes16, _ => some (.const 16)
  | .bv512ToBytes64, _ | .bv512ToPbytes64, _ => some (.const 64)
  | .u8ToNat, _ | .pu32ToNat, _ | .u32ToNat, _ => some LN.lit0
  | .finVal _, l => some l
  | .pbytesEq _ _, _ | .bytesEq _ _, _ | .bytesLtOp _ _, _ | .finEq _, _ | .checkShortCiphertext, _
  | .pu32Lit _, _ | .pu32OfNat, _ | .pu32Eq, _ | .pu32ToU32, _ | .u32ToPu32, _
  | .u8Lit _, _ | .u8OfNat, _ | .u8Eq, _ | .u8Lt, _
  | .u32Lit _, _ | .u32OfNat, _ | .u32Eq, _ | .u32Lt, _ | .u32Add, _ | .u32Sub, _
  | .u64Lit _, _ | .u64OfNat, _ | .u64Eq, _ | .u64Lt, _ | .u64Add, _ | .u64Sub, _ | .u64Trunc8, _
  | .bytesToU64Le, _ | .bv128Lit _, _ | .bv128Eq, _ | .bv128Xor, _ | .bytesToBv128, _
  | .bv256Lit _, _ | .bv256Eq, _ | .pbytesToBv256, _ | .bytesToBv256, _
  | .bv512Lit _, _ => some ()
  | _, _ => none

@[expose] def evalOpCk (o : AtomicPureOp) (s : TyCk (pqAtomicOps.dom o)) :
    Option (TyCk (pqAtomicOps.cod o)) :=
  match evalOpCkRaw o s with
  | some s' => if tyCkCapOk (pqAtomicOps.cod o) s' then some s' else none
  | none => none

theorem evalOpCk_unfold {o : AtomicPureOp} {s : TyCk (pqAtomicOps.dom o)}
    {s' : TyCk (pqAtomicOps.cod o)} (h : evalOpCk o s = some s') :
    evalOpCkRaw o s = some s' ∧ tyCkCapOk (pqAtomicOps.cod o) s' = true := by
  dsimp only [evalOpCk] at h; rcases hr : evalOpCkRaw o s with _ | r <;> simp [hr] at h
  exact ⟨h.2 ▸ rfl, h.2 ▸ h.1⟩

theorem evalOpCk_flat {o : AtomicPureOp} {s : TyCk (pqAtomicOps.dom o)}
    {s' : TyCk (pqAtomicOps.cod o)} (h : evalOpCk o s = some s') :
    auCkFlatTy (pqAtomicOps.dom o) = true ∧ auCkFlatTy (pqAtomicOps.cod o) = true ∧
      tyNodeCnt (pqAtomicOps.dom o) + tyNodeCnt (pqAtomicOps.cod o) ≤ 16 := by
  have ⟨hr, _⟩ := evalOpCk_unfold h
  cases o <;> simp [evalOpCkRaw] at hr <;>
    simp [auCkFlatTy, auCkBaseOk, tyNodeCnt, pqAtomicOps, atomicPureOps, AtomicPureOp.dom,
      AtomicPureOp.cod, PB, ReductionDsl.B, ReductionDsl.PU32, ReductionDsl.U8, ReductionDsl.U32,
      ReductionDsl.U64, ReductionDsl.BV128, ReductionDsl.BV256, ReductionDsl.BV512]

theorem evalOpCk_sound {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ}
    (hsum : L1 + L2 + L3 + L4 ≤ Lq) (hsh : sh0 ≤ M0) (hM0 : 4294967296 ≤ M0)
    (hlog192 : ∀ k, k ≤ 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq → Nat.log 2 k < 192)
    (o : AtomicPureOp) (s : TyCk (pqAtomicOps.dom o)) {s' : TyCk (pqAtomicOps.cod o)}
    (ho0 : evalOpCk o s = some s') (hdomCap : tyCkCapOk (pqAtomicOps.dom o) s = true)
    (v : (pqAtomicOps.dom o).denote)
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (pqAtomicOps.dom o) s v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (pqAtomicOps.cod o) s' (pqAtomicOps.eval o v) := by
  have ⟨ho, _⟩ := evalOpCk_unfold ho0
  cases o
  case pbytesLit _ _ =>
    cases ho; simp [ValCkShift, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB, BLen.const, BLen.eval]
  case bytesLit _ _ =>
    cases ho; simp [ValCkShift, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B, BLen.const, BLen.eval]
  case pbytesCat _ _ =>
    cases ho
    dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, PB] at hv ⊢
    dsimp only [ValCkShift, BLen.add, BLen.eval] at hv ⊢
    rw [List.length_append, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  case bytesCat _ _ =>
    cases ho
    dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B] at hv ⊢
    dsimp only [ValCkShift, BLen.add, BLen.eval] at hv ⊢
    rw [List.length_append, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  case bytesAppend8 =>
    cases ho
    dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B] at hv ⊢
    have h1 : v.1.length ≤ s.1.eval L1 L2 L3 L4 Lq := hv.1
    have h2 := List.length_take_le 8 v.2
    dsimp only [ValCkShift, BLen.inc, BLen.eval] at h1 ⊢
    rw [List.length_append]; omega
  case bytesAppend16 =>
    cases ho
    dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B] at hv ⊢
    have h1 : v.1.length ≤ s.1.eval L1 L2 L3 L4 Lq := hv.1
    have h2 := List.length_take_le 16 v.2
    dsimp only [ValCkShift, BLen.inc, BLen.eval] at h1 ⊢
    rw [List.length_append]; omega
  case pbytesCons _ _ =>
    cases ho
    dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, PB] at hv ⊢
    dsimp only [ValCkShift, BLen.inc, BLen.eval] at hv ⊢
    rw [List.length_cons]; omega
  case bytesCons _ _ =>
    cases ho
    dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B] at hv ⊢
    dsimp only [ValCkShift, BLen.inc, BLen.eval] at hv ⊢
    rw [List.length_cons]; omega
  case pbytesWiden _ _ | bytesWiden _ _ | finVal _ => cases ho; exact hv
  case pbytesTakeK _ k =>
    cases ho
    dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB]
    simp [ValCkShift, BLen.const, BLen.eval]
  case bytesTakeK _ k =>
    cases ho
    dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B]
    simp [ValCkShift, BLen.const, BLen.eval]
  case pbytesTake _ =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, PB] at hv ⊢
    dsimp only [ValCkShift] at hv ⊢; exact le_trans (List.length_take_le' v.1 v.2) hv.2
  case bytesTake _ =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B] at hv ⊢
    dsimp only [ValCkShift] at hv ⊢; exact le_trans (List.length_take_le' v.1 v.2) hv.2
  case pbytesDrop _ =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, PB] at hv ⊢
    dsimp only [ValCkShift] at hv ⊢; simp only [List.length_drop]; exact le_trans (Nat.sub_le _ _) hv.2
  case bytesDrop _ =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B] at hv ⊢
    dsimp only [ValCkShift] at hv ⊢; simp only [List.length_drop]; exact le_trans (Nat.sub_le _ _) hv.2
  case pbytesLen _ =>
    cases ho; have hn := BLen.eval_le_normLq hsum s
    have hv' : List.length v ≤ s.eval L1 L2 L3 L4 Lq := hv
    change List.length v ≤ LN.eval M0 Mst H Lq ⟨s.c, 0, 0, 0, s.kqTot⟩ + sh0
    simp only [BLen.normLq, BLen.eval, LN.eval, Nat.zero_mul] at hv' hn ⊢
    omega
  case bytesLen _ =>
    cases ho; have hn := BLen.eval_le_normLq hsum s
    have hv' : List.length v ≤ s.eval L1 L2 L3 L4 Lq := hv
    change List.length v ≤ LN.eval M0 Mst H Lq ⟨s.c, 0, 0, 0, s.kqTot⟩ + sh0
    simp only [BLen.normLq, BLen.eval, LN.eval, Nat.zero_mul] at hv' hn ⊢
    omega
  case pbVarint =>
    cases ho; have hl := LN.eval_le_cap_shift hdomCap hsh Mst H Lq
    have := hlog192 v (le_trans hv hl)
    have hpb := pbVarint_length_le_bits v
    dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB]
    dsimp only [ValCkShift, BLen.const, BLen.eval]
    unfold bits at hpb; omega
  case pbytesToBytes _ =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, PB, ReductionDsl.B] at hv ⊢
    dsimp only [ValCkShift] at hv ⊢
    simpa [CryptoVerification.E2E.ofU8] using hv
  case bytesToPbytes _ =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, PB, ReductionDsl.B] at hv ⊢
    dsimp only [ValCkShift] at hv ⊢
    simpa [CryptoVerification.E2E.toU8] using hv
  case bv256ToPbytes32 =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB]
    simp [ValCkShift, BLen.const, BLen.eval, SignalPqxdh.word256ToBytes]
  case bv256ToBytes32 =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B]
    simp [ValCkShift, BLen.const, BLen.eval, CryptoGames.HMAC.keyToBytes32]
  case u32BeBytes =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B]
    simp [ValCkShift, BLen.const, BLen.eval, CryptoGames.HMAC.toBEBytes]
  case u64LeBytes =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B]
    simp [ValCkShift, BLen.const, BLen.eval, ReductionDsl.toLEBytes]
  case bv128ToBytes16 =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B]
    simp [ValCkShift, BLen.const, BLen.eval, ReductionDsl.toLEBytes]
  case bv512ToBytes64 =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, ReductionDsl.B]
    simp [ValCkShift, BLen.const, BLen.eval, CryptoVerification.LibsignalSpqrV1.coinBytes_length]
  case bv512ToPbytes64 =>
    cases ho; dsimp only [pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB]
    simp [ValCkShift, BLen.const, BLen.eval, CryptoVerification.E2E.toU8, CryptoVerification.LibsignalSpqrV1.coinBytes_length]
  case u8ToNat =>
    cases ho
    change BitVec.toNat v ≤ LN.lit0.eval M0 Mst H Lq + sh0
    simp only [LN.lit0, LN.eval, Nat.one_mul, Nat.zero_mul]
    have hlt : BitVec.toNat v < 256 := v.isLt; omega
  case pu32ToNat =>
    cases ho
    change v.toNat ≤ LN.lit0.eval M0 Mst H Lq + sh0
    simp only [LN.lit0, LN.eval, Nat.one_mul, Nat.zero_mul]
    have hlt : v.toNat < 4294967296 := v.toBitVec.isLt; omega
  case u32ToNat =>
    cases ho
    change BitVec.toNat v ≤ LN.lit0.eval M0 Mst H Lq + sh0
    simp only [LN.lit0, LN.eval, Nat.one_mul, Nat.zero_mul]
    have hlt : BitVec.toNat v < 4294967296 := v.isLt; omega
  case pbytesEq _ _ | bytesEq _ _ | bytesLtOp _ _ | finEq _ | checkShortCiphertext
     | pu32Lit _ | pu32OfNat | pu32Eq | pu32ToU32 | u32ToPu32
     | u8Lit _ | u8OfNat | u8Eq | u8Lt
     | u32Lit _ | u32OfNat | u32Eq | u32Lt | u32Add | u32Sub
     | u64Lit _ | u64OfNat | u64Eq | u64Lt | u64Add | u64Sub | u64Trunc8
     | bytesToU64Le | bv128Lit _ | bv128Eq | bv128Xor | bytesToBv128
     | bv256Lit _ | bv256Eq | pbytesToBv256 | bytesToBv256 | bv512Lit _ =>
    cases ho; simp [ValCkShift, auCkBaseOk, pqAtomicOps, atomicPureOps, AtomicPureOp.cod,
      ReductionDsl.PU32, ReductionDsl.U8, ReductionDsl.U32, ReductionDsl.U64,
      ReductionDsl.BV128, ReductionDsl.BV256, ReductionDsl.BV512]
  all_goals nomatch ho

end ShapeAlgebra

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1
