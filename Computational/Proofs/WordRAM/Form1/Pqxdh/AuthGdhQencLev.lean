/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# `qenc` → `ValLev` / `NatLN` at `auSigQShp` (`AuthGdhQencLev`)

Untrusted, proof-side only.

Turns the caller's encoded-query length bound `((authGame S).encQ t).length ≤ q_cap` into the
`AuthSigValLev` reflective-bound facts on the in-DSL query `(authCodec S).qenc t`:

* `authQuery_wire_bytes_le`: `9 * (sum of wire byte fields) ≤ q_cap` per constructor.
* `authQenc_valLev`: `ValLev L1 L2 L3 L4 authQT auSigQShp ((authCodec S).qenc t)` whenever
  `q_cap / 9 ≤ L4` and `(L1, L2, L3)` dominate `auQL t` (`= (|ikAPk|, |ephAPk|, |pqRatchetMsg|)` on
  `recvOPK`/`recvNoOPK`, `0` otherwise). `authQenc_valLev_auQL` packages the canonical choice
  `(auQL t, q_cap / 9)` together with `L1 + L2 + L3 ≤ L4`, and `authQenc_valLev_unif` the uniform
  `L1 = L2 = L3 = L4 = L` choice.
* `authQenc_natLN`: `NatLN (2 ^ 32) authQT ((authCodec S).qenc t)` from `SetupFits32 S` (the `.nat`
  leaves are `Fin` indices); `authQenc_natLN_setup` is the setup-free variant.
* `tyLevCapOk_auSigQShp` and `authQenc_valFitsW`: the `ValFitsW` corollary used by `fitsStep`.

No new hypothesis is introduced: the only input is the `encQ` bound already present in
`stStep` / `fitsStep`.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (AuthQuery PreKeyBundleInput PreKeyMsg Setup)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhSetupSum)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen NatLN ValLev auSigQShp)

/-! ## 1. Wire byte bounds from the `encQ` length -/

/-- Wire byte-length bounds extracted directly from `((authGame S).encQ t).length ≤ n`. -/
theorem authQuery_wire_bytes_le {S : Setup} {n : ℕ} :
    (∀ u i bu m0 m1, ((authGame S).encQ (.sendOPK u i bu m0 m1)).length ≤ n →
      9 * (bu.ikB.length + bu.spkB.length + bu.spkSig.length +
        (bu.opkB?.map Prod.snd |>.getD []).length + bu.pqspkB.length +
        bu.pqspkSig.length + m0.length + m1.length) ≤ n) ∧
    (∀ u i bu m0 m1, ((authGame S).encQ (.sendNoOPK u i bu m0 m1)).length ≤ n →
      9 * (bu.ikB.length + bu.spkB.length + bu.spkSig.length +
        (bu.opkB?.map Prod.snd |>.getD []).length + bu.pqspkB.length +
        bu.pqspkSig.length + m0.length + m1.length) ≤ n) ∧
    (∀ k j o (m : PreKeyMsg), ((authGame S).encQ (.recvOPK k j o m)).length ≤ n →
      9 * (m.hdr.ikAPk.length + m.hdr.ekAPk.length + m.hdr.kemCt.length +
        m.ephAPk.length + m.pqRatchetMsg.length + m.aeadCt.length) ≤ n) ∧
    (∀ k j l (m : PreKeyMsg), ((authGame S).encQ (.recvNoOPK k j l m)).length ≤ n →
      9 * (m.hdr.ikAPk.length + m.hdr.ekAPk.length + m.hdr.kemCt.length +
        m.ephAPk.length + m.pqRatchetMsg.length + m.aeadCt.length) ≤ n) ∧
    (∀ sec, ((authGame S).encQ (.roQuery sec)).length ≤ n → 9 * sec.length ≤ n) ∧
    (∀ rk dh, ((authGame S).encQ (.roRootQuery rk dh)).length ≤ n →
      9 * (rk.length + dh.length) ≤ n) ∧
    (∀ sk, ((authGame S).encQ (.registerKey sk)).length ≤ n → 9 * sk.length ≤ n) := by
  have hBu : ∀ bu : PreKeyBundleInput,
      9 * (bu.ikB.length + bu.spkB.length + bu.spkSig.length +
        (bu.opkB?.map Prod.snd |>.getD []).length + bu.pqspkB.length +
        bu.pqspkSig.length) ≤ (BitCodec.encode bu).length := fun bu => by
    change _ ≤ (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
      BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
      BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length
    have hopk : 9 * (bu.opkB?.map Prod.snd |>.getD []).length ≤
        (BitCodec.encode bu.opkB?).length := by
      cases bu.opkB? with
      | none => simp [Option.getD]
      | some p =>
        change 9 * p.2.length ≤ (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length
        rw [List.length_cons, List.length_append, bytes_encode_length p.2]; omega
    simp only [List.length_append, bytes_encode_length]; omega
  have hMsg : ∀ m : PreKeyMsg,
      9 * (m.hdr.ikAPk.length + m.hdr.ekAPk.length + m.hdr.kemCt.length +
        m.ephAPk.length + m.pqRatchetMsg.length + m.aeadCt.length) ≤
        (BitCodec.encode m).length := fun m => by
    change _ ≤ ((BitCodec.encode m.hdr.ikAPk ++ BitCodec.encode m.hdr.ekAPk ++
      BitCodec.encode m.hdr.spkId ++ BitCodec.encode m.hdr.opkId? ++
      BitCodec.encode m.hdr.pqspkId ++ BitCodec.encode m.hdr.kemCt) ++
      BitCodec.encode m.ephAPk ++ BitCodec.encode m.pqRatchetMsg ++
      BitCodec.encode m.aeadCt).length
    simp only [List.length_append, bytes_encode_length]; omega
  refine ⟨fun u i bu m0 m1 h => ?_, fun u i bu m0 m1 h => ?_,
    fun k j o m h => ?_, fun k j l m h => ?_,
    fun sec h => ?_, fun rk dh h => ?_, fun sk h => ?_⟩
  · change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at h
    have hb := hBu bu
    simp only [List.length_append, bytes_encode_length] at h; omega
  · change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at h
    have hb := hBu bu
    simp only [List.length_append, bytes_encode_length] at h; omega
  · change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode o ++ BitCodec.encode m).length ≤ n at h
    have hm := hMsg m
    simp only [List.length_append] at h; omega
  · change (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode l ++ BitCodec.encode m).length ≤ n at h
    have hm := hMsg m
    simp only [List.length_append] at h; omega
  · change (BitCodec.encode (8 : ℕ) ++ BitCodec.encode sec).length ≤ n at h
    rw [List.length_append, bytes_encode_length] at h; omega
  · change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode rk ++ BitCodec.encode dh).length ≤ n at h
    simp only [List.length_append, bytes_encode_length] at h; omega
  · change (BitCodec.encode (11 : ℕ) ++ BitCodec.encode sk).length ≤ n at h
    rw [List.length_append, bytes_encode_length] at h; omega

/-! ## 2. `ValLev` at `auSigQShp` -/

/-- Per-query `(L1, L2, L3)` read by `auSigQShp`: `(|ikAPk|, |ephAPk|, |pqRatchetMsg|)` on the two
receive constructors and `0` elsewhere. -/
@[expose] def auQL {S : Setup} : AuthQuery S → ℕ × ℕ × ℕ
  | .recvOPK _ _ _ m => (m.hdr.ikAPk.length, m.ephAPk.length, m.pqRatchetMsg.length)
  | .recvNoOPK _ _ _ m => (m.hdr.ikAPk.length, m.ephAPk.length, m.pqRatchetMsg.length)
  | _ => (0, 0, 0)

/-- A `.nat` leaf at shape `false` is unconstrained. -/
private theorem valLev_natFalse {L1 L2 L3 L4 : ℕ} {v : ℕ} : ValLev L1 L2 L3 L4 .nat false v :=
  fun h => Bool.noConfusion h

/-- A byte leaf of length `≤ L4` meets the `⟨0, 0, 0, 0, 1⟩` bound. -/
private theorem le_l4b {L1 L2 L3 L4 n : ℕ} (h : n ≤ L4) :
    n ≤ BLen.eval L1 L2 L3 L4 ⟨0, 0, 0, 0, 1⟩ := by
  simp only [BLen.eval]; omega

/-- `ValLev` of a pre-key message at `auSigPkmShp` from per-field byte bounds. -/
private theorem valLev_pkm {L1 L2 L3 L4 : ℕ} (m : PreKeyMsg)
    (h1 : m.hdr.ikAPk.length ≤ L1) (h2 : m.ephAPk.length ≤ L2) (h3 : m.pqRatchetMsg.length ≤ L3)
    (hek : m.hdr.ekAPk.length ≤ L4) (hkem : m.hdr.kemCt.length ≤ L4)
    (hct : m.aeadCt.length ≤ L4) :
    ValLev L1 L2 L3 L4 _root_.SignalPqxdh.Costed.preKeyMsgT
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.auSigPkmShp
      (_root_.SignalPqxdh.Costed.preKeyMsgV m) := by
  simp only [ValLev, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.auSigPkmShp,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.auSigHdrShp,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.tyLevConst,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.baseLevConst,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.auSigBaseOk,
    _root_.SignalPqxdh.Costed.preKeyMsgV, _root_.ReductionDsl.hdrV, BLen.eval]
  refine ⟨⟨by omega, by omega, trivial, ?_, trivial, by omega⟩, by omega, by omega, by omega⟩
  cases m.hdr.opkId? <;> trivial

/-- `ValLev` of a bundle-plus-messages payload at the all-`L4` shape. -/
private theorem valLev_bundle {L1 L2 L3 L4 : ℕ} (bu : PreKeyBundleInput)
    (hik : bu.ikB.length ≤ L4) (hspk : bu.spkB.length ≤ L4) (hss : bu.spkSig.length ≤ L4)
    (hopk : (bu.opkB?.map Prod.snd |>.getD []).length ≤ L4) (hpq : bu.pqspkB.length ≤ L4)
    (hps : bu.pqspkSig.length ≤ L4) :
    ValLev L1 L2 L3 L4 (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))
      (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.tyLevConst ⟨0, 0, 0, 0, 1⟩ _)
      (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu) := by
  simp only [ValLev, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.tyLevConst,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.baseLevConst,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.auSigBaseOk,
    _root_.ReductionDsl.bundleV, BLen.eval]
  refine ⟨by omega, trivial, by omega, by omega, ?_, trivial, by omega, by omega⟩
  rcases h : bu.opkB? with _ | ⟨id, pk⟩
  · trivial
  · rw [h] at hopk
    simp only [Option.map, Option.getD] at hopk
    exact ⟨rfl, le_l4b hopk⟩

/-- **`qenc` → `ValLev` at `auSigQShp`:** from the caller's `((authGame S).encQ t).length ≤ q_cap`,
every wire byte field of `(authCodec S).qenc t` meets its `auSigQShp` bound as soon as
`q_cap / 9 ≤ L4` and `auQL t ≤ (L1, L2, L3)` componentwise. -/
theorem authQenc_valLev {S : Setup} {q_cap L1 L2 L3 L4 : ℕ} (t : AuthQuery S)
    (hq : ((authGame S).encQ t).length ≤ q_cap) (hL4 : q_cap / 9 ≤ L4)
    (hL1 : (auQL t).1 ≤ L1) (hL2 : (auQL t).2.1 ≤ L2) (hL3 : (auQL t).2.2 ≤ L3) :
    ValLev L1 L2 L3 L4 _ auSigQShp ((authCodec S).qenc t) := by
  obtain ⟨hSO, hSN, hRO, hRN, hRo, hRR, hReg⟩ := authQuery_wire_bytes_le (S := S) (n := q_cap)
  have h9 : ∀ x : ℕ, 9 * x ≤ q_cap → x ≤ L4 := fun x hx => by omega
  cases t with
  | initPrin u | corruptIK u | genSPK u j | genOPK u j o | revealDhSecrets =>
    simp [ValLev, auSigQShp, authCodec, _root_.SignalPqxdh.Costed.authQenc,
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.tyLevConst]
  | sendOPK u i bu m0 m1 =>
    have h := hSO u i bu m0 m1 hq
    refine ⟨valLev_natFalse, valLev_natFalse, valLev_bundle bu ?_ ?_ ?_ ?_ ?_ ?_,
      le_l4b (h9 m0.length (by omega)), le_l4b (h9 m1.length (by omega))⟩ <;>
      exact h9 _ (by omega)
  | sendNoOPK u i bu m0 m1 =>
    have h := hSN u i bu m0 m1 hq
    refine ⟨valLev_natFalse, valLev_natFalse, valLev_bundle bu ?_ ?_ ?_ ?_ ?_ ?_,
      le_l4b (h9 m0.length (by omega)), le_l4b (h9 m1.length (by omega))⟩ <;>
      exact h9 _ (by omega)
  | recvOPK k j o m =>
    have h := hRO k j o m hq
    simp only [auQL] at hL1 hL2 hL3
    exact ⟨valLev_natFalse, valLev_natFalse, valLev_natFalse, valLev_pkm m hL1 hL2 hL3 (h9 _ (by omega))
      (h9 _ (by omega)) (h9 _ (by omega))⟩
  | recvNoOPK k j l m =>
    have h := hRN k j l m hq
    simp only [auQL] at hL1 hL2 hL3
    exact ⟨valLev_natFalse, valLev_natFalse, valLev_natFalse, valLev_pkm m hL1 hL2 hL3 (h9 _ (by omega))
      (h9 _ (by omega)) (h9 _ (by omega))⟩
  | roQuery sec =>
    have h := hRo sec hq
    change sec.length ≤ BLen.eval L1 L2 L3 L4 ⟨0, 0, 0, 0, 1⟩
    simp only [BLen.eval]; have := h9 _ h; omega
  | roRootQuery rk dh =>
    have h := hRR rk dh hq
    change rk.length ≤ BLen.eval L1 L2 L3 L4 ⟨0, 0, 0, 0, 1⟩ ∧
      dh.length ≤ BLen.eval L1 L2 L3 L4 ⟨0, 0, 0, 0, 1⟩
    simp only [BLen.eval]
    exact ⟨by have := h9 rk.length (by omega); omega, by have := h9 dh.length (by omega); omega⟩
  | registerKey sk =>
    have h := hReg sk hq
    change sk.length ≤ BLen.eval L1 L2 L3 L4 ⟨0, 0, 0, 0, 1⟩
    simp only [BLen.eval]; have := h9 _ h; omega

/-- `auQL t` sums to at most `q_cap / 9` (the `hsum : L1 + L2 + L3 ≤ L4` side condition of the
`AuthSigValLev` join/normalisation lemmas). -/
theorem auQL_sum_le {S : Setup} {q_cap : ℕ} (t : AuthQuery S)
    (hq : ((authGame S).encQ t).length ≤ q_cap) :
    (auQL t).1 + (auQL t).2.1 + (auQL t).2.2 ≤ q_cap / 9 := by
  obtain ⟨-, -, hRO, hRN, -, -, -⟩ := authQuery_wire_bytes_le (S := S) (n := q_cap)
  cases t with
  | recvOPK k j o m => have := hRO k j o m hq; simp only [auQL]; omega
  | recvNoOPK k j l m => have := hRN k j l m hq; simp only [auQL]; omega
  | _ => simp only [auQL]; omega

/-- Canonical `(auQL t, q_cap / 9)` packaging: `ValLev` plus `L1 + L2 + L3 ≤ L4`. -/
theorem authQenc_valLev_auQL {S : Setup} {q_cap : ℕ} (t : AuthQuery S)
    (hq : ((authGame S).encQ t).length ≤ q_cap) :
    (auQL t).1 + (auQL t).2.1 + (auQL t).2.2 ≤ q_cap / 9 ∧
      ValLev (auQL t).1 (auQL t).2.1 (auQL t).2.2 (q_cap / 9) _ auSigQShp
        ((authCodec S).qenc t) :=
  ⟨auQL_sum_le t hq, authQenc_valLev t hq le_rfl le_rfl le_rfl le_rfl⟩

/-! ## 3. `NatLN` on `qenc` -/

/-- Setup-only `NatLN` on `qenc t` (the `.nat` leaves are `Fin` indices). -/
theorem authQenc_natLN_setup {S : Setup} (t : AuthQuery S) :
    NatLN (auTGdhSetupSum S) _ ((authCodec S).qenc t) := by
  have hb : ∀ (bu : PreKeyBundleInput),
      NatLN (auTGdhSetupSum S) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))
        (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu) := fun bu =>
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.natLN_of_noNatList _ _ _ rfl
  have hm : ∀ (m : PreKeyMsg),
      NatLN (auTGdhSetupSum S) _root_.SignalPqxdh.Costed.preKeyMsgT
        (_root_.SignalPqxdh.Costed.preKeyMsgV m) := fun m =>
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.natLN_of_noNatList _ _ _ rfl
  cases t with
  | initPrin u | corruptIK u =>
    change u.val ≤ _; have := u.isLt; unfold auTGdhSetupSum; omega
  | genSPK u j =>
    change u.val ≤ _ ∧ j.val ≤ _; have := u.isLt; have := j.isLt; unfold auTGdhSetupSum; omega
  | genOPK u j o =>
    change u.val ≤ _ ∧ j.val ≤ _ ∧ o.val ≤ _
    have := u.isLt; have := j.isLt; have := o.isLt; unfold auTGdhSetupSum; omega
  | sendOPK u i bu m0 m1 =>
    refine ⟨?_, ?_, hb bu, trivial, trivial⟩ <;>
      first
      | (change u.val ≤ _; have := u.isLt; unfold auTGdhSetupSum; omega)
      | (change i.val ≤ _; have := i.isLt; unfold auTGdhSetupSum; omega)
  | sendNoOPK u i bu m0 m1 =>
    refine ⟨?_, ?_, hb bu, trivial, trivial⟩ <;>
      first
      | (change u.val ≤ _; have := u.isLt; unfold auTGdhSetupSum; omega)
      | (change i.val ≤ _; have := i.isLt; unfold auTGdhSetupSum; omega)
  | recvOPK k j o m =>
    refine ⟨?_, ?_, ?_, hm m⟩
    · change k.val ≤ _; have := k.isLt; unfold auTGdhSetupSum; omega
    · change j.val ≤ _; have := j.isLt; unfold auTGdhSetupSum; omega
    · change o.val ≤ _; have := o.isLt; unfold auTGdhSetupSum; omega
  | recvNoOPK k j l m =>
    refine ⟨?_, ?_, ?_, hm m⟩
    · change k.val ≤ _; have := k.isLt; unfold auTGdhSetupSum; omega
    · change j.val ≤ _; have := j.isLt; unfold auTGdhSetupSum; omega
    · change l.val ≤ _; have := l.isLt; unfold auTGdhSetupSum; omega
  | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
    first | exact trivial | exact ⟨trivial, trivial⟩

/-! ## 4. L1 consumer statements (`auTGdh_qencLev`, `auTGdh_qencLN`) -/

/-- **L1 target:** `ValLev` of `qenc t` at `auSigQShp` with `L4 = q_cap / 9` and some
`(L1, L2, L3)` (namely `auQL t`) satisfying `L1 + L2 + L3 ≤ L4`. -/
theorem auTGdh_qencLev (S : Setup) {q_cap : ℕ} (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) :
    ∃ L1 L2 L3 : ℕ, L1 + L2 + L3 ≤ q_cap / 9 ∧
      ValLev L1 L2 L3 (q_cap / 9) _root_.SignalPqxdh.Costed.authQT auSigQShp
        ((authCodec S).qenc t) :=
  ⟨_, _, _, authQenc_valLev_auQL t ht⟩

/-- **L1 target:** `NatLN (q_cap + auTGdhSetupSum S)` on `qenc t` (every `.nat` leaf of `qenc t` is a
`Fin` index, so the `encQ` bound is not even needed). -/
theorem auTGdh_qencLN (S : Setup) {q_cap : ℕ} (t : AuthQuery S)
    (_ht : ((authGame S).encQ t).length ≤ q_cap) :
    NatLN (q_cap + auTGdhSetupSum S) _root_.SignalPqxdh.Costed.authQT ((authCodec S).qenc t) :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono (Nat.le_add_left _ _) _
    (authQenc_natLN_setup t)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev
