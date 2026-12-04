/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts  -- proof-setup: allow-public-import dfTightQPre, smDFSrcSig, smDFSrcIface, dfTightChalWeight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime  -- proof-setup: allow-public-import MirrorRegime and MirrorReach appear in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8DFQueryFit, sessSendMaxF8, sessQueryMaxF8, fig8DFAnsCap appear in exported theorems

/-!
# Assembly bridges for `challSimDF'PaperAtomicProg` (C4B, SESS-ODF-3 `#53`)

**Not trusted.** Clean, standalone glue lemmas connecting the `SrcOK` handlers of `#53`
(`ChallSimDFHandler{Transmit,Challenge,Deliver,InjectDF,Corrupt,Stitch}`) to `KitSessTriple`:

1. **`valFitsW_toVal_mirrorEnc` (`reachVal`):** For any `qFuel ≤ q + 2` and reachable mirror state
   `st : Thm1.Mirror …` under `MirrorRegime w q qep capNat`, the compiled target state
   `toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st)` satisfies `ValFitsW w (aEnc ℓ Pt)`.
2. **`dfTightQPre` bounds from `fig8DFQueryFit`:** Coin-stripping and query-length bridges for all
   6 tags of `Fig8DFG Pt ℓ`:
   * `.tr`: `(p, m, none)` has wire bit-length `≤` `(p, m, r)` (`≤ sessSendMaxF8 ℓ + 1`).
   * `.ch`: `(p, (if b then m₁ else m₀), none)` as a `.tr` query has wire bit-length `≤` the
     incoming `.ch` query `(p, m₀, m₁, r)` (`≤ sessSendMaxF8 ℓ + 1`).
   * `.dl`, `.ij`, `.df`: exact length `1 + (BitCodec.encode q).length ≤ sessQueryMaxF8 ℓ n + 1`.
   * `.cr`: exact wire length **`4` bits** (`≤ sessQueryMaxF8 ℓ n + 1`).
3. **Parametric per-handler dynamic weight ceilings** (`97 * Lq + dfTightChalWeight w (fig8DFAnsCap
   ℓ q n) g`, `w ≤ 192`):
   * `.tr` / `.ch`: `≤ 6756 * ℓ + 3 * 2 ^ 30` (fits `2 ^ 20 * ℓ + 2 ^ 36 * (q + 2)`).
   * `.ij` / `.df` / `.dl` (query weight alone): `≤ 330 * n + 6756 * ℓ + 3 * 2 ^ 30` (leaves
     `270 * n` below the `600 * n` slope, or `120 * n` below `450 * n`).
   * `.cr` (exact `4`-bit query): `≤ 2 ^ 42 * (q + 2)` (`9000 * 2 ^ 28 * (q + 2) + 192 + 60388`,
     within `2 ^ 42 * (q + 2)` with `1.82×` margin).
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C)
open CryptoGames.SM (mirrorTy mirrorEnc gsEnc recEnc posEnc)
open CryptoVerification.E2E.RAM (Fig8DFG)
open MainSecurity (BitCodec Fits)
open ReductionDsl (SMTagDF fig8CtT fig8SmIfaceDF lpubV lpubOfV fig8CtV fig8CtOfV
  boolToParty partyToBool)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFReachVal

open Computational.Proofs.ReductionDsl.MacroLift (mapTy toVal)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM fig8MsgT)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (fits_mono')
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime (MirrorRegime)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (dfTightQPre smDFSrcIface)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8DFToQ fig8SmDFWireBij
  boolToParty_partyToBool lpubOfV_lpubV fig8CtOfV_fig8CtV)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFQueryFit fig8DFAnsCap
  sessSendMaxF8 sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfTightChalWeight)

/-! ## 1. `reachVal`: `MirrorReach` implies `ValFitsW` on `toVal … (mirrorEnc st)` -/

section ReachVal

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

/-- Every record/list/counter inside a `MirrorReach` state fits a `w`-bit word under
`MirrorRegime w q qep capNat` (for any `qFuel ≤ q + 2`). -/
theorem valFitsW_toVal_mirrorEnc {q qep capNat qFuel k : ℕ}
    {MsgOK : LibsignalMsgPublicPart × Plain ℓ → Prop} {CtOK : Fig8C Pt → Prop}
    {st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    (hReg : MirrorRegime w q qep capNat) (hqf : qFuel ≤ q + 2)
    (hMsg : ∀ m, MsgOK m →
      ValFitsW w (aEnc ℓ Pt) (fig8MsgT ℓ Pt) (toDenSM ℓ Pt .msg m))
    (hCt : ∀ c, CtOK c →
      ValFitsW w (aEnc ℓ Pt) fig8CtT (toDenSM ℓ Pt .ct c))
    (hreach : MirrorReach MsgOK CtOK capNat qep qFuel k st) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (fSortSM ℓ Pt) mirrorTy)
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st)) := by
  have hqepFits : ∀ n, n ≤ qep → Fits w n := fun _ hn => fits_mono' hn hReg.hqep
  have hqFuelFits : ∀ n, n ≤ qFuel → Fits w n := fun _ hn => fits_mono' (hn.trans hqf) hReg.hK
  have hMaxEpFits : ∀ n, n ≤ max qep capNat → Fits w n := fun _ hn =>
    fits_mono' (by omega) hReg.hD
  have hMaxIdxFits : ∀ n, n ≤ max qFuel capNat → Fits w n := fun _ hn =>
    fits_mono' (by
      have : max qFuel capNat ≤ qFuel + max qep capNat := by omega
      omega) hReg.hD
  have hCompLenFits : Fits w st.comp.length := by
    have h1 : st.comp.length ≤ (qFuel - k) * qFuel := hreach.comp_le
    have h2 : (qFuel - k) * qFuel ≤ qFuel * qFuel := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h3 : qFuel * qFuel ≤ (q + 2) * (q + 2) := Nat.mul_le_mul hqf hqf
    exact fits_mono' (by omega) hReg.hD
  have hTransLen : Fits w st.trans.length :=
    hqFuelFits _ (by have := hreach.trans_le; omega)
  have hChallLen : Fits w st.chall.length :=
    hqFuelFits _ (by have := hreach.chall_le; omega)
  have hLeaksLen : Fits w st.leaks.length :=
    hqFuelFits _ (by have := hreach.leaks_le; omega)
  have hCorrsLen : Fits w st.corrs.length :=
    hqFuelFits _ (by have := hreach.corrs_le; omega)
  dsimp only [mirrorEnc, gsEnc, toVal, ValFitsW]
  refine ⟨⟨trivial, trivial⟩, trivial, trivial,
    ⟨hMaxEpFits _ (hreach.epoch_le .A), hMaxEpFits _ (hreach.epoch_le .B)⟩,
    ⟨hqFuelFits _ (by have := hreach.idx_le .A; omega),
      hqFuelFits _ (by have := hreach.idx_le .B; omega)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `tL : Option ℕ`
    cases htL : st.tL with
    | none => trivial
    | some l => exact hMaxEpFits l (hreach.tL_ok l htL)
  · -- `trans : List recTy`
    simp only [List.length_map, List.mem_map]
    refine ⟨hTransLen, ?_⟩
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    obtain ⟨hep, hidx, hm, hc⟩ := hreach.trans_ok r hr
    exact ⟨⟨trivial, hqepFits _ hep, hqFuelFits _ hidx⟩, hMsg r.msg hm, hCt r.ct hc⟩
  · -- `chall : List posTy`
    simp only [List.length_map, List.mem_map]
    refine ⟨hChallLen, ?_⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hep, hidx⟩ := hreach.chall_pos p hp
    exact ⟨trivial, hqepFits _ hep, hqFuelFits _ hidx⟩
  · -- `comp : List posTy`
    simp only [List.length_map, List.mem_map]
    refine ⟨hCompLenFits, ?_⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hep, hidx⟩ := hreach.comp_pos p hp
    exact ⟨trivial, hqepFits _ hep, hqFuelFits _ hidx⟩
  · -- `maxAcc : (.tbl .nat) × (.tbl .nat)`
    exact ⟨fun i _ => hMaxIdxFits _ (hreach.maxAcc_le .A i),
      fun i _ => hMaxIdxFits _ (hreach.maxAcc_le .B i)⟩
  · -- `leaks : List ℕ`
    simp only [List.length_map, List.mem_map]
    refine ⟨hLeaksLen, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    exact hMaxEpFits l (hreach.leaks_ok l hl)
  · -- `corrs : List (Bool × ℕ)`
    simp only [List.length_map, List.mem_map]
    refine ⟨hCorrsLen, ?_⟩
    rintro _ ⟨_, ⟨pe, hpe, rfl⟩, rfl⟩
    exact ⟨trivial, hMaxEpFits _ (hreach.corrs_ok pe hpe)⟩

end ReachVal

/-! ## 2. Coin-stripping & query-length bounds (`fig8DFQueryFit → dfTightQPre`) -/

section QueryLengths

private theorem encode_option_none_le {α : Type} [BitCodec α] (o : Option α) :
    (BitCodec.encode (none : Option α)).length ≤ (BitCodec.encode o).length := by
  cases o with
  | none => exact le_rfl
  | some a => simp [BitCodec.encode]

private theorem encode_inr_length {α β : Type} [BitCodec α] [BitCodec β] (b : β) :
    (BitCodec.encode (Sum.inr b : α ⊕ β)).length = (BitCodec.encode b).length + 1 := by
  simp [BitCodec.encode]

private theorem encode_inl_length {α β : Type} [BitCodec α] [BitCodec β] (a : α) :
    (BitCodec.encode (Sum.inl a : α ⊕ β)).length = (BitCodec.encode a).length + 1 := by
  simp [BitCodec.encode]

private theorem encode_prod_length {α β : Type} [BitCodec α] [BitCodec β] (a : α) (b : β) :
    (BitCodec.encode (a, b)).length =
      (BitCodec.encode a).length + (BitCodec.encode b).length := by
  simp [BitCodec.encode]

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Dropping coins in a `.tr` query never increases its `BitCodec.encode` length. -/
theorem encode_tr_strip_le (p : Party) (m : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256)) :
    (BitCodec.encode (Sum.inr ((Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (p, m, (none : Option (BitVec 256))))))) : (Fig8DFG Pt ℓ).Domain)) :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length ≤
    (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (p, m, r))))) : (Fig8DFG Pt ℓ).Domain)).length + 1 := by
  have hr := encode_option_none_le r
  simp only [encode_inr_length, encode_inl_length, encode_prod_length]
  omega

/-- Stripping a `.ch` query `(p, m₀, m₁, r)` down to a `.tr` query `(p, m_b, none)` never
increases its `BitCodec.encode` length (for either `b : Bool`). -/
theorem encode_ch_to_tr_strip_le (b : Bool) (p : Party)
    (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    (BitCodec.encode (Sum.inr ((Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (p, (if b then m₁ else m₀), (none : Option (BitVec 256))))))) : (Fig8DFG Pt ℓ).Domain)) :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length ≤
    (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr
      (p, m₀, m₁, r))))) : (Fig8DFG Pt ℓ).Domain)).length + 1 := by
  have hr := encode_option_none_le r
  simp only [encode_inr_length, encode_inl_length, encode_prod_length]
  cases b <;> simp <;> omega

variable [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- `dfTightQPre` for `.tr` coin-stripped queries from `fig8DFQueryFit ℓ n`. -/
theorem dfTightQPre_tr_strip_of_fit {n : ℕ} {α : Type} (aux : α)
    (p : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (hfit : fig8DFQueryFit (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (.inl (p, m, r))))))) :
    dfTightQPre (ℓ := ℓ) (Pt := Pt) (sessSendMaxF8 ℓ + 1) .tr
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .tr)
        (partyToBool p, m, none)) aux := by
  dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ, toVal, toDenSM]
  rcases m with ⟨pub, plain⟩
  simp only [boolToParty_partyToBool, lpubOfV_lpubV, Option.map_none]
  exact (encode_tr_strip_le p (pub, plain) r).trans (Nat.add_le_add_right hfit 1)

/-- `dfTightQPre` for `.ch` forwarded as coin-stripped `.tr` from `fig8DFQueryFit ℓ n`. -/
theorem dfTightQPre_ch_to_tr_strip_of_fit {n : ℕ} {α : Type} (aux : α) (b : Bool)
    (p : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (hfit : fig8DFQueryFit (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (.inr (p, m₀, m₁, r))))))) :
    dfTightQPre (ℓ := ℓ) (Pt := Pt) (sessSendMaxF8 ℓ + 1) .tr
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .tr)
        (partyToBool p, (if b then m₁ else m₀), none)) aux := by
  dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ, toVal, toDenSM]
  cases b
  · rcases m₀ with ⟨pub0, plain0⟩
    simp only [Bool.false_eq_true, ↓reduceIte, boolToParty_partyToBool, lpubOfV_lpubV,
      Option.map_none]
    exact (encode_ch_to_tr_strip_le false p (pub0, plain0) m₁ r).trans (Nat.add_le_add_right hfit 1)
  · rcases m₁ with ⟨pub1, plain1⟩
    simp only [↓reduceIte, boolToParty_partyToBool, lpubOfV_lpubV, Option.map_none]
    exact (encode_ch_to_tr_strip_le true p m₀ (pub1, plain1) r).trans (Nat.add_le_add_right hfit 1)

/-- `dfTightQPre` for `.dl` from `fig8DFQueryFit ℓ n`. -/
theorem dfTightQPre_dl_of_fit {n : ℕ} {α : Type} (aux : α) (p : Party) (c : Fig8C Pt)
    (hfit : fig8DFQueryFit ℓ n (.inl (.inl (.inl (.inr (p, c)))))) :
    dfTightQPre (ℓ := ℓ) (Pt := Pt) (sessQueryMaxF8 ℓ n + 1) .dl
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .dl)
        (partyToBool p, c)) aux := by
  dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ, toVal, toDenSM]
  simp only [boolToParty_partyToBool, fig8CtOfV_fig8CtV, encode_inr_length]
  exact Nat.add_le_add_right hfit 1

/-- `dfTightQPre` for `.ij` from `fig8DFQueryFit ℓ n`. -/
theorem dfTightQPre_ij_of_fit {n : ℕ} {α : Type} (aux : α) (p : Party) (c : Fig8C Pt)
    (hfit : fig8DFQueryFit ℓ n (.inl (.inl (.inr (p, c))))) :
    dfTightQPre (ℓ := ℓ) (Pt := Pt) (sessQueryMaxF8 ℓ n + 1) .ij
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .ij)
        (partyToBool p, c)) aux := by
  dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ, toVal, toDenSM]
  simp only [boolToParty_partyToBool, fig8CtOfV_fig8CtV, encode_inr_length]
  exact Nat.add_le_add_right hfit 1

/-- `dfTightQPre` for `.cr` (exact `4`-bit wire encoding, independent of `n`/`ℓ`!). -/
theorem dfTightQPre_cr_exact {α : Type} (aux : α) (p : Bool) :
    dfTightQPre (ℓ := ℓ) (Pt := Pt) 4 .cr p aux := by
  dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ]
  simp only [encode_inr_length, encode_inl_length]
  cases p <;> simp [boolToParty, BitCodec.encode]

/-- `dfTightQPre` for `.df` from `fig8DFQueryFit ℓ n`. -/
theorem dfTightQPre_df_of_fit {n : ℕ} {α : Type} (aux : α) (p : Party) (c₁ c₂ : Fig8C Pt)
    (hfit : fig8DFQueryFit ℓ n (.inr (p, c₁, c₂))) :
    dfTightQPre (ℓ := ℓ) (Pt := Pt) (sessQueryMaxF8 ℓ n + 1) .df
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .df)
        (partyToBool p, (c₁, c₂))) aux := by
  dsimp only [dfTightQPre, fig8SmDFWireBij, fig8DFToQ, toVal, toDenSM]
  simp only [boolToParty_partyToBool, fig8CtOfV_fig8CtV, encode_inr_length]
  exact Nat.add_le_add_right hfit 1

end QueryLengths

/-! ## 3. Exact per-handler dynamic weight ceilings (`w ≤ 192`) -/

section Weights

/-- Handler 1 & 2 (`.tr` / `.ch` forwarded to `.tr`) dynamic query bound. -/
theorem dfTightStep_tr_le {ℓ w n q : ℕ} (hw192 : w ≤ 192) :
    97 * (sessSendMaxF8 ℓ + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .tr ≤
      2 ^ 20 * ℓ + 2 ^ 36 * (q + 2) := by
  simp only [sessSendMaxF8, dfTightChalWeight, fig8DFAnsCap]
  omega

/-- Handlers 4 & 6 (`.ij` / `.df`) and handler 3 (`.dl`) query-site weight ceiling
(`330 * n` slope, leaving `120 * n` below `450 * n` and `270 * n` below `600 * n`). -/
theorem dfTightStep_dl_ij_df_le {ℓ w n q : ℕ} (hw192 : w ≤ 192) (g : SMTagDF)
    (hg : g = .dl ∨ g = .ij ∨ g = .df) :
    97 * (sessQueryMaxF8 ℓ n + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) g ≤
      330 * n + 2 ^ 20 * ℓ + 2 ^ 36 * (q + 2) := by
  rcases hg with rfl | rfl | rfl <;>
    (simp only [sessQueryMaxF8, dfTightChalWeight, fig8DFAnsCap]; omega)

/-- Handler 5 (`.cr`, exact `4`-bit wire query) dynamic weight ceiling: clears
`2 ^ 42 * (q + 2)` (`9000 * 2 ^ 28 * (q + 2) + 192 + 60388 ≤ 2 ^ 42 * (q + 2)`, matching
`outerDFXS = 600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)`). -/
theorem dfTightStep_cr_le {ℓ w n q : ℕ} (hw192 : w ≤ 192) :
    97 * 4 + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .cr ≤
      2 ^ 42 * (q + 2) := by
  simp only [dfTightChalWeight, fig8DFAnsCap]
  omega

end Weights

end Computational.Proofs.WordRAM.Session.ChallSimDFReachVal
