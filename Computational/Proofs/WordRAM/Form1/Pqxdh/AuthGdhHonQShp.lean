/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev  -- proof-setup: allow-public-import

/-!
# Honest Query Shape with Message-Level Tracking (`AuthGdhHonQShp`)

Untrusted, proof-side only.

* `auHonQShp : TyLev authQT` is `auSigQShp` with different level assignments:
  - on `sendOPK` / `sendNoOPK`, the plaintexts `m0` and `m1` are at `L1` (`⟨0, 1, 0, 0, 0⟩`);
  - on `recvOPK` / `recvNoOPK`, `aeadCt` is at `L2` (`⟨0, 0, 1, 0, 0⟩`), and the other
    pre-key-message byte fields (`ikAPk`, `ekAPk`, `kemCt`, `ephAPk`, `pqRatchetMsg`) are at `L4`;
  - every other byte field is at `L4`, as before. `L3` is unused.
* `auQL1 t` is `max |m0| |m1|` on the send constructors (else `0`). `auQL2 t` is `|aeadCt|` on the
  receive constructors (else `0`).
* `auTGdh_qencLevHon`: `auQL1 t + auQL2 t ≤ q_cap / 9` and
  `ValLev (auQL1 t) (auQL2 t) 0 (q_cap / 9) authQT auHonQShp (qenc t)`.
* `auQL1_mul18_le`: `18 * auQL1 t ≤ q_cap` when the two send plaintexts have equal length
  (`AuSendLenEq t`).
* `auQL2_kem_le`: `9 * (auRecvKemLen t + auQL2 t) ≤ q_cap`, where `auRecvKemLen t` is
  `|m.hdr.kemCt|` on the receive constructors (else `0`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp

open _root_.SignalPqxdh (AuthQuery PreKeyBundleInput PreKeyMsg Setup)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen TyLev ValLev tyLevConst)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev (authQuery_wire_bytes_le)

/-! ## 1. The shape -/

/-- Pre-key-message header shape: all byte fields at `L4`. -/
@[expose] def auHonHdrShp : TyLev (ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)) :=
  (⟨0, 0, 0, 0, 1⟩, (⟨0, 0, 0, 0, 1⟩,
    (tyLevConst (.const 0) _, (tyLevConst (.const 0) _,
      (tyLevConst (.const 0) _, ⟨0, 0, 0, 0, 1⟩)))))

/-- Pre-key-message shape: `aeadCt` at `L2`, the rest at `L4`. -/
@[expose] def auHonPkmShp : TyLev _root_.SignalPqxdh.Costed.preKeyMsgT :=
  (auHonHdrShp, (⟨0, 0, 0, 0, 1⟩, (⟨0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 0⟩)))

/-- Honest query shape: send plaintexts at `L1`, receive `aeadCt` at `L2`, everything else at
`L4`. -/
@[expose] def auHonQShp : TyLev _root_.SignalPqxdh.Costed.authQT :=
  let L4b : BLen := ⟨0, 0, 0, 0, 1⟩
  let L1b : BLen := ⟨0, 1, 0, 0, 0⟩
  (tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _,
    ((tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _, (L1b, L1b)))),
    ((tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _, (L1b, L1b)))),
    ((tyLevConst (.const 0) _, (tyLevConst (.const 0) _, (tyLevConst (.const 0) _, auHonPkmShp))),
    ((tyLevConst (.const 0) _, (tyLevConst (.const 0) _, (tyLevConst (.const 0) _, auHonPkmShp))),
    (tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _, tyLevConst L4b _)))))))))))

/-! ## 2. Per-query levels -/

/-- `L1` of a query: `max |m0| |m1|` on the send constructors, else `0`. -/
@[expose] def auQL1 {S : Setup} : AuthQuery S → ℕ
  | .sendOPK _ _ _ m0 m1 => max m0.length m1.length
  | .sendNoOPK _ _ _ m0 m1 => max m0.length m1.length
  | _ => 0

/-- `L2` of a query: `|aeadCt|` on the receive constructors, else `0`. -/
@[expose] def auQL2 {S : Setup} : AuthQuery S → ℕ
  | .recvOPK _ _ _ m => m.aeadCt.length
  | .recvNoOPK _ _ _ m => m.aeadCt.length
  | _ => 0

/-- The two send plaintexts have equal length (`True` off the send constructors). -/
@[expose] def AuSendLenEq {S : Setup} : AuthQuery S → Prop
  | .sendOPK _ _ _ m0 m1 => m0.length = m1.length
  | .sendNoOPK _ _ _ m0 m1 => m0.length = m1.length
  | _ => True

/-- `|m.hdr.kemCt|` on the receive constructors, else `0`. -/
@[expose] def auRecvKemLen {S : Setup} : AuthQuery S → ℕ
  | .recvOPK _ _ _ m => m.hdr.kemCt.length
  | .recvNoOPK _ _ _ m => m.hdr.kemCt.length
  | _ => 0

/-! ## 3. `ValLev` at `auHonQShp` -/

private theorem valLev_natFalse {L1 L2 L3 L4 : ℕ} {v : ℕ} : ValLev L1 L2 L3 L4 .nat false v :=
  fun h => Bool.noConfusion h

private theorem valLev_pkmHon {L1 L2 L3 L4 : ℕ} (m : PreKeyMsg)
    (hik : m.hdr.ikAPk.length ≤ L4) (hek : m.hdr.ekAPk.length ≤ L4)
    (hkem : m.hdr.kemCt.length ≤ L4) (heph : m.ephAPk.length ≤ L4)
    (hpq : m.pqRatchetMsg.length ≤ L4) (hct : m.aeadCt.length ≤ L2) :
    ValLev L1 L2 L3 L4 _root_.SignalPqxdh.Costed.preKeyMsgT auHonPkmShp
      (_root_.SignalPqxdh.Costed.preKeyMsgV m) := by
  simp only [ValLev, auHonPkmShp, auHonHdrShp, tyLevConst,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.baseLevConst,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.auSigBaseOk,
    _root_.SignalPqxdh.Costed.preKeyMsgV, _root_.ReductionDsl.hdrV, BLen.eval]
  refine ⟨⟨by omega, by omega, trivial, ?_, trivial, by omega⟩, by omega, by omega, by omega⟩
  cases m.hdr.opkId? <;> trivial

private theorem le_l4bH {L1 L2 L3 L4 n : ℕ} (h : n ≤ L4) :
    n ≤ BLen.eval L1 L2 L3 L4 ⟨0, 0, 0, 0, 1⟩ := by
  simp only [BLen.eval]; omega

private theorem valLev_bundleHon {L1 L2 L3 L4 : ℕ} (bu : PreKeyBundleInput)
    (hik : bu.ikB.length ≤ L4) (hspk : bu.spkB.length ≤ L4) (hss : bu.spkSig.length ≤ L4)
    (hopk : (bu.opkB?.map Prod.snd |>.getD []).length ≤ L4) (hpq : bu.pqspkB.length ≤ L4)
    (hps : bu.pqspkSig.length ≤ L4) :
    ValLev L1 L2 L3 L4 (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))
      (tyLevConst ⟨0, 0, 0, 0, 1⟩ _)
      (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu) := by
  simp only [ValLev, tyLevConst,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.baseLevConst,
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.auSigBaseOk,
    _root_.ReductionDsl.bundleV, BLen.eval]
  refine ⟨by omega, trivial, by omega, by omega, ?_, trivial, by omega, by omega⟩
  rcases h : bu.opkB? with _ | ⟨id, pk⟩
  · trivial
  · rw [h] at hopk
    simp only [Option.map, Option.getD] at hopk
    exact ⟨rfl, le_l4bH hopk⟩

private theorem le_l1b {L1 L2 L3 L4 n : ℕ} (h : n ≤ L1) :
    n ≤ BLen.eval L1 L2 L3 L4 ⟨0, 1, 0, 0, 0⟩ := by
  simp only [BLen.eval]; omega

/-- **`qenc` → `ValLev` at `auHonQShp`** with `L1 = auQL1 t`, `L2 = auQL2 t`, `L3 = 0`, and
`L4 = q_cap / 9`. -/
theorem authQenc_valLevHon {S : Setup} {q_cap : ℕ} (t : AuthQuery S)
    (hq : ((authGame S).encQ t).length ≤ q_cap) :
    ValLev (auQL1 t) (auQL2 t) 0 (q_cap / 9) _ auHonQShp ((authCodec S).qenc t) := by
  obtain ⟨hSO, hSN, hRO, hRN, hRo, hRR, hReg⟩ := authQuery_wire_bytes_le (S := S) (n := q_cap)
  have h9 : ∀ x : ℕ, 9 * x ≤ q_cap → x ≤ q_cap / 9 := fun x hx => by omega
  cases t with
  | initPrin u | corruptIK u | genSPK u j | genOPK u j o | revealDhSecrets =>
    simp [ValLev, auHonQShp, authCodec, _root_.SignalPqxdh.Costed.authQenc, tyLevConst]
  | sendOPK u i bu m0 m1 =>
    have h := hSO u i bu m0 m1 hq
    refine ⟨valLev_natFalse, valLev_natFalse, valLev_bundleHon bu ?_ ?_ ?_ ?_ ?_ ?_,
      le_l1b (le_max_left _ _), le_l1b (le_max_right _ _)⟩ <;>
      exact h9 _ (by omega)
  | sendNoOPK u i bu m0 m1 =>
    have h := hSN u i bu m0 m1 hq
    refine ⟨valLev_natFalse, valLev_natFalse, valLev_bundleHon bu ?_ ?_ ?_ ?_ ?_ ?_,
      le_l1b (le_max_left _ _), le_l1b (le_max_right _ _)⟩ <;>
      exact h9 _ (by omega)
  | recvOPK k j o m =>
    have h := hRO k j o m hq
    exact ⟨valLev_natFalse, valLev_natFalse, valLev_natFalse,
      valLev_pkmHon m (h9 _ (by omega)) (h9 _ (by omega)) (h9 _ (by omega)) (h9 _ (by omega))
        (h9 _ (by omega)) le_rfl⟩
  | recvNoOPK k j l m =>
    have h := hRN k j l m hq
    exact ⟨valLev_natFalse, valLev_natFalse, valLev_natFalse,
      valLev_pkmHon m (h9 _ (by omega)) (h9 _ (by omega)) (h9 _ (by omega)) (h9 _ (by omega))
        (h9 _ (by omega)) le_rfl⟩
  | roQuery sec =>
    have h := hRo sec hq
    change sec.length ≤ BLen.eval _ _ _ _ ⟨0, 0, 0, 0, 1⟩
    simp only [BLen.eval]; have := h9 _ h; omega
  | roRootQuery rk dh =>
    have h := hRR rk dh hq
    change rk.length ≤ BLen.eval _ _ _ _ ⟨0, 0, 0, 0, 1⟩ ∧
      dh.length ≤ BLen.eval _ _ _ _ ⟨0, 0, 0, 0, 1⟩
    simp only [BLen.eval]
    exact ⟨by have := h9 rk.length (by omega); omega, by have := h9 dh.length (by omega); omega⟩
  | registerKey sk =>
    have h := hReg sk hq
    change sk.length ≤ BLen.eval _ _ _ _ ⟨0, 0, 0, 0, 1⟩
    simp only [BLen.eval]; have := h9 _ h; omega

/-- `auQL1 t + auQL2 t ≤ q_cap / 9`. -/
theorem auQL12_sum_le {S : Setup} {q_cap : ℕ} (t : AuthQuery S)
    (hq : ((authGame S).encQ t).length ≤ q_cap) :
    auQL1 t + auQL2 t ≤ q_cap / 9 := by
  obtain ⟨hSO, hSN, hRO, hRN, -, -, -⟩ := authQuery_wire_bytes_le (S := S) (n := q_cap)
  cases t with
  | sendOPK u i bu m0 m1 => have := hSO u i bu m0 m1 hq; simp only [auQL1, auQL2]; omega
  | sendNoOPK u i bu m0 m1 => have := hSN u i bu m0 m1 hq; simp only [auQL1, auQL2]; omega
  | recvOPK k j o m => have := hRO k j o m hq; simp only [auQL1, auQL2]; omega
  | recvNoOPK k j l m => have := hRN k j l m hq; simp only [auQL1, auQL2]; omega
  | _ => simp only [auQL1, auQL2]; omega

/-- **Honest `qenc` levels.** `ValLev (auQL1 t) (auQL2 t) 0 (q_cap / 9)` at `auHonQShp`, with
`auQL1 t + auQL2 t ≤ q_cap / 9`. -/
theorem auTGdh_qencLevHon (S : Setup) {q_cap : ℕ} (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) :
    auQL1 t + auQL2 t ≤ q_cap / 9 ∧
      ValLev (auQL1 t) (auQL2 t) 0 (q_cap / 9) _root_.SignalPqxdh.Costed.authQT auHonQShp
        ((authCodec S).qenc t) :=
  ⟨auQL12_sum_le t ht, authQenc_valLevHon t ht⟩

/-- **Send slack.** With equal-length plaintexts, `18 * auQL1 t ≤ q_cap`. -/
theorem auQL1_mul18_le {S : Setup} {q_cap : ℕ} (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) (heq : AuSendLenEq t) :
    18 * auQL1 t ≤ q_cap := by
  obtain ⟨hSO, hSN, -, -, -, -, -⟩ := authQuery_wire_bytes_le (S := S) (n := q_cap)
  cases t with
  | sendOPK u i bu m0 m1 =>
    have := hSO u i bu m0 m1 ht; simp only [AuSendLenEq] at heq; simp only [auQL1]; omega
  | sendNoOPK u i bu m0 m1 =>
    have := hSN u i bu m0 m1 ht; simp only [AuSendLenEq] at heq; simp only [auQL1]; omega
  | _ => simp only [auQL1]; omega

/-- **Receive slack.** `9 * (auRecvKemLen t + auQL2 t) ≤ q_cap`. -/
theorem auQL2_kem_le {S : Setup} {q_cap : ℕ} (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) :
    9 * (auRecvKemLen t + auQL2 t) ≤ q_cap := by
  obtain ⟨-, -, hRO, hRN, -, -, -⟩ := authQuery_wire_bytes_le (S := S) (n := q_cap)
  cases t with
  | recvOPK k j o m => have := hRO k j o m ht; simp only [auRecvKemLen, auQL2]; omega
  | recvNoOPK k j l m => have := hRN k j l m ht; simp only [auRecvKemLen, auQL2]; omega
  | _ => simp only [auRecvKemLen, auQL2]; omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp
