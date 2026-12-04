/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8DFChalAnsA appears in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8DFAnsCap appears in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import Fig8DFROutBound appears in exported theorems

/-!
# Per-arm `OutP` (`Fig8DFRMatch ∧ Fig8DFROutBound`) bridges from `fig8DFChalAnsA` (C4B, `#53`)

**Not trusted.** Discharges the exact `KitSessTriple.handle` / `DFSimPkg.of_sessOK` output predicate
`Fig8DFRMatch t r ∧ Fig8DFROutBound w n q r` for all 6 arms of `challSimDF'PaperProg` directly
from the wire answer predicate `fig8DFChalAnsA w (fig8DFAnsCap ℓ q n g) capNat (.inr (.inr g)) x y`
(equivalently `dfChalAnsA_at w capPrim (fig8DFAnsCap ℓ q n) capNat (.inr (.inr g)) x y`!).

Covers:
* **`none` fallbacks** (`outP_inl_none`, `outP_dl_none`, `outP_cr_none`): valid for any `t`.
* **`.tr` (`simTransmitC'DFPaper`)**: `outP_tr_of_ans` (forwarded `.tr` answer).
* **`.ch` (`simChallC'DFPaper`)**: `outP_ch_of_tr_ans` (forwards a **`.tr`** query, returning arm 0).
* **`.dl` (`simDeliverCDF`)**: `outP_dl_of_ans` (raw `.dl` answer) **and** `outP_dl_clearMsg_of_ans`
  (message-cleared `some (.inr (ti, ii, none))` derived from `some (.inr (ti, ii, m?))`).
* **`.ij` (`simInjectCDF`)**: `outP_ij_of_ans`.
* **`.cr` (`simCorrCDFPaper`)**: `outP_cr_of_ans` (discharging the sparse `vrTbl` invariant
  `∀ k > tc, vrTbl k = none` directly from `fig8DFChalAnsA`'s 4th field via
  `Option.map_eq_none_iff`).
* **`.df` (`simDeliverForgeCDF`)**: `outP_df_of_ans`.
* **`ValFitsW` `MsgOK` / `CtOK` projections** (`valFitsW_ct_of_tr_ans`, `valFitsW_msg_of_qenc_tr`,
  `valFitsW_msg_of_qenc_ch`, `valFitsW_ct_of_qenc_dl`, `valFitsW_ct_of_qenc_ij`,
  `valFitsW_ct_of_qenc_df`) for threading the `MirrorReach` payload predicates.
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (SMTagDF fig8CtT fig8CtOfV fig8SmCodecDF fig8SmIfaceDF fig8StT lpubT PlainT smRrT)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFOutP

open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch fig8SmRTSer
  fig8SmRTSer_bits_arm0 fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)

section OutP

variable {ℓ w n q capNat : ℕ} {Pt : Type} [BitCodec Pt]

/-! ### 1. `none` fallback branches -/

theorem outP_inl_none (t : (Fig8DFG Pt ℓ).Domain) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) t (.inl none) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl none) := by
  refine ⟨Or.inl rfl, ?_⟩
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl none)).length ≤ 48 * ℓ + 2 ^ 26
  rw [fig8SmRTSer_bits_arm0]
  change 1 ≤ 48 * ℓ + 2 ^ 26
  omega

theorem outP_arm2_none (t : (Fig8DFG Pt ℓ).Domain) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) t (.inr (.inr none)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr none)) := by
  refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr none))).length ≤
    48 * ℓ + 2 ^ 28 * (q + 2)
  rw [fig8SmRTSer_bits_arm2]
  change 1 ≤ 48 * ℓ + 2 ^ 28 * (q + 2)
  omega

/-! ### 2. Answer-backed branches (`fig8DFChalAnsA`) -/

private theorem encode_recvResult_clearMsg_le {M : Type} [BitCodec M]
    (t i : ℕ) (m? : Option M) :
    (BitCodec.encode (some (CryptoGames.SM.RecvResult.accepted t i (none : Option M)))).length ≤
      (BitCodec.encode (some (CryptoGames.SM.RecvResult.accepted t i m?))).length := by
  cases m? with
  | none => exact le_rfl
  | some m =>
      simp only [BitCodec.encode, List.length_cons, List.length_append, List.length_nil]
      omega

section AnsBacked

variable [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Arm 0 (`.tr`): `simTransmitC'DFPaper` postcondition from `fig8DFChalAnsA … .tr`. -/
theorem outP_tr_of_ans (p : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote)
    (y : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n .tr) capNat (.inr (.inr .tr)) x y) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) (.inl (.inl (.inl (.inl (.inl (p, m, r)))))) (.inl y) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y) := by
  refine ⟨Or.inr (Or.inr (Or.inr trivial)), ?_⟩
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl y)).length ≤ 48 * ℓ + 2 ^ 26
  rw [fig8SmRTSer_bits_arm0]
  have hlen : (BitCodec.encode (y.map fig8CtOfV)).length ≤ fig8DFAnsCap ℓ q n .tr := h.1
  dsimp only [fig8DFAnsCap] at hlen
  omega

/-- Arm 0 (`.ch`): `simChallC'DFPaper` returns a `.tr` ciphertext response against a `.ch` query. -/
theorem outP_ch_of_tr_ans (p : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256))
    (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote)
    (y : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n .tr) capNat (.inr (.inr .tr)) x y) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) (.inl (.inl (.inl (.inl (.inr (p, m₀, m₁, r)))))) (.inl y) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y) := by
  refine ⟨Or.inr (Or.inr (Or.inr trivial)), ?_⟩
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl y)).length ≤ 48 * ℓ + 2 ^ 26
  rw [fig8SmRTSer_bits_arm0]
  have hlen : (BitCodec.encode (y.map fig8CtOfV)).length ≤ fig8DFAnsCap ℓ q n .tr := h.1
  dsimp only [fig8DFAnsCap] at hlen
  omega

/-- Arm 1 (`.dl`, raw answer): `simDeliverCDF` postcondition from `fig8DFChalAnsA … .dl`. -/
theorem outP_dl_of_ans (p : Party) (c : Fig8C Pt)
    (x : ((fig8SmIfaceDF ℓ Pt).dom .dl).denote)
    (y : Option (smRrT (ℓ := ℓ) (Pt := Pt) (.prod lpubT PlainT)).denote)
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n .dl) capNat (.inr (.inr .dl)) x y) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) (.inl (.inl (.inl (.inr (p, c))))) (.inr (.inl y)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)) := by
  refine ⟨Or.inr (Or.inr (Or.inr trivial)), ?_⟩
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y))).length ≤
    2 * n + 48 * ℓ + 2 ^ 26
  rw [fig8SmRTSer_bits_arm1]
  have hlen := h.1
  dsimp only [fig8DFAnsCap] at hlen
  exact hlen.trans (by omega)

/-- Arm 1 (`.dl`, message-cleared branch): stripping the plaintext in
`some (.inr (ti, ii, m?))` to `some (.inr (ti, ii, none))` preserves `Fig8DFROutBound`. -/
theorem outP_dl_clearMsg_of_ans (p : Party) (c : Fig8C Pt)
    (x : ((fig8SmIfaceDF ℓ Pt).dom .dl).denote)
    (ti ii : ℕ) (m? : Option (ReductionDsl.Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT).denote)
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n .dl) capNat (.inr (.inr .dl)) x
      (some (.inr (ti, (ii, m?))))) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) (.inl (.inl (.inl (.inr (p, c)))))
        (.inr (.inl (some (.inr (ti, (ii, none)))))) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (ti, (ii, none)))))) := by
  refine ⟨Or.inr (Or.inr (Or.inr trivial)), ?_⟩
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
      (.inr (.inl (some (.inr (ti, (ii, none))))))).length ≤ 2 * n + 48 * ℓ + 2 ^ 26
  rw [fig8SmRTSer_bits_arm1]
  have hlen := h.1
  dsimp only [fig8DFAnsCap] at hlen
  refine (encode_recvResult_clearMsg_le ti ii _).trans (hlen.trans (by omega))

/-- Arm 1 (`.ij`): `simInjectCDF` postcondition from `fig8DFChalAnsA … .ij`. -/
theorem outP_ij_of_ans (p : Party) (c : Fig8C Pt)
    (x : ((fig8SmIfaceDF ℓ Pt).dom .ij).denote)
    (y : Option (smRrT (ℓ := ℓ) (Pt := Pt) (.prod lpubT PlainT)).denote)
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n .ij) capNat (.inr (.inr .ij)) x y) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) (.inl (.inl (.inr (p, c)))) (.inr (.inl y)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)) := by
  refine ⟨Or.inr (Or.inr (Or.inr trivial)), ?_⟩
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y))).length ≤
    2 * n + 48 * ℓ + 2 ^ 26
  rw [fig8SmRTSer_bits_arm1]
  have hlen := h.1
  dsimp only [fig8DFAnsCap] at hlen
  exact hlen.trans (by omega)

/-- Arm 1 (`.df`): `simDeliverForgeCDF` postcondition from `fig8DFChalAnsA … .df`. -/
theorem outP_df_of_ans (p : Party) (c₁ c₂ : Fig8C Pt)
    (x : ((fig8SmIfaceDF ℓ Pt).dom .df).denote)
    (y : Option (smRrT (ℓ := ℓ) (Pt := Pt) (.prod lpubT PlainT)).denote)
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n .df) capNat (.inr (.inr .df)) x y) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) (.inr (p, c₁, c₂)) (.inr (.inl y)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)) := by
  refine ⟨Or.inr (Or.inr (Or.inr trivial)), ?_⟩
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y))).length ≤
    2 * n + 48 * ℓ + 2 ^ 26
  rw [fig8SmRTSer_bits_arm1]
  have hlen := h.1
  dsimp only [fig8DFAnsCap] at hlen
  exact hlen.trans (by omega)

/-- Arm 2 (`.cr`): `simCorrCDFPaper` postcondition from `fig8DFChalAnsA … .cr` (also discharges
the sparse `vrTbl` tail condition `∀ k > tc, vrTbl k = none` required by `Fig8DFRMatch`). -/
theorem outP_cr_of_ans (p : Party)
    (x : ((fig8SmIfaceDF ℓ Pt).dom .cr).denote)
    (y : Option (fig8StT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n .cr) capNat (.inr (.inr .cr)) x y) :
    Fig8DFRMatch (ℓ := ℓ) (Pt := Pt) (.inl (.inr p)) (.inr (.inr y)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr y)) := by
  refine ⟨?_, ?_⟩
  · cases y with
    | none => exact Or.inr (Or.inr (Or.inl rfl))
    | some v =>
        rcases v with ⟨pb, rk, vs?, vrTbl, γv, cur?, tc⟩
        right; right; right
        intro k hk
        have hcr := h.2.2.2 _ rfl k hk
        exact Option.map_eq_none_iff.mp hcr
  · show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr y))).length ≤
      48 * ℓ + 2 ^ 28 * (q + 2)
    rw [fig8SmRTSer_bits_arm2]
    have hlen := h.1
    dsimp only [fig8DFAnsCap] at hlen
    exact hlen.trans (by omega)

/-! ### 3. `ValFitsW` projections for `MirrorReach` payload predicates (`MsgOK`, `CtOK`) -/

/-- Extract `ValFitsW` of a `.tr` ciphertext response `some c` directly from `fig8DFChalAnsA`. -/
theorem valFitsW_ct_of_tr_ans {cap : ℕ}
    (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote)
    (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w cap capNat (.inr (.inr .tr)) x (some c)) :
    ValFitsW w (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) c :=
  h.2.1

end AnsBacked

/-! ### 4. Input message `ValFitsW` projections from `(fig8SmCodecDF ℓ Pt).qenc` -/

theorem valFitsW_msg_of_qenc_tr (p : Party) (m : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256))
    (hq : ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q
      ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inl (p, m, r)))))))) :
    ValFitsW w (aEnc ℓ Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
      (ReductionDsl.lpubV m.1, m.2) :=
  hq.2.1

theorem valFitsW_msg0_of_qenc_ch (p : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256))
    (hq : ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q
      ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inr (p, m₀, m₁, r)))))))) :
    ValFitsW w (aEnc ℓ Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
      (ReductionDsl.lpubV m₀.1, m₀.2) :=
  hq.2.1

theorem valFitsW_msg1_of_qenc_ch (p : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256))
    (hq : ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q
      ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inr (p, m₀, m₁, r)))))))) :
    ValFitsW w (aEnc ℓ Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
      (ReductionDsl.lpubV m₁.1, m₁.2) :=
  hq.2.2.1

end OutP

end Computational.Proofs.WordRAM.Session.ChallSimDFOutP
