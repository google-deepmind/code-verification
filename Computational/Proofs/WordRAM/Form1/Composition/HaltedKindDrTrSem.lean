/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`GhostSnapWFW`, `Sat`, `ofCapAndNat`, `aEnc` appear in exported signatures)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# `drStep_sem` (send / `trArm` half): value-level semantic facts

Semantic (non-size) facts used by the `KSupp` proof of the DR transmit arm `haltedDrTrStepC`:

* **§1 answer caps ⇒ byte lengths.** A `B 32` value under the `ofCapAndNat cap 0` answer shape has
  `9 * len + 1 ≤ cap`. So the `.spqrBraidSend` cap (`2 ^ 20` bits) bounds the new V1 state by
  `< 2 ^ 17` bytes, and the `.signalMsgEncode` cap (`18 ℓ + 8192` bits) bounds the honest wire by
  `≤ 2 ℓ + 911 ≤ 2 ℓ + 130000` bytes.
* **§2 ghost snapshot after send.** `drSendPostE` re-joins the split ghost with epoch `ep' ≤ k + 1`,
  an arbitrary sender chain, and a fresh `pqRatchetState` (from `.spqrStateJoin`, `≤ 352000`
  bytes). The result satisfies `GhostSnapWFW (k + 1)`.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem

open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (B Ty atomicSig drSenderChainT ghostJoinEval ghostPartsT ghostSplitEval)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostJoinEval_wfW_and_fits
  ghostJoinPartsShpW ghostSnapPartsShpW ghostSnapWFW_sat_parts)

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-! ## §1. Answer caps ⇒ byte lengths -/

theorem bytes_len_le_of_sat {s₁ cap : ℕ} (bs : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (h : Sat (aEnc ℓ Pt) (B (ℓ := ℓ) (Pt := Pt) 32) (s₁, cap) bs) :
    9 * bs.length + 1 ≤ cap := by
  have h2 : (aEnc ℓ Pt (.bytes 32) bs).length ≤ cap := h.2
  rw [aEnc_bytes_length] at h2
  exact h2

/-- `.spqrBraidSend`-style answer `(ok, some (v₁, rest))` under `ofCapAndNat cap 0`: the leading
`B 32` component (the new V1 state) satisfies `9 * |v₁| + 1 ≤ cap`. -/
theorem sat_cap_some_fst_bytes {t₁ t₂ : Ty (atomicSig ℓ Pt)} {cap : ℕ}
    {y : (Ty.prod t₁ (.opt (.prod (B (ℓ := ℓ) (Pt := Pt) 32) t₂))).denote}
    (h : Sat (aEnc ℓ Pt) _ (ofCapAndNat cap 0 _) y)
    {v₁ : (B (ℓ := ℓ) (Pt := Pt) 32).denote} {r : t₂.denote} (hy : y.2 = some (v₁, r)) :
    9 * v₁.length + 1 ≤ cap := by
  obtain ⟨y₁, y₂⟩ := y
  dsimp only at hy
  subst hy
  exact bytes_len_le_of_sat (s₁ := cap + 2) v₁ h.2.1

theorem v1_len_le_of_cap20 {v₁ : Bytes} (h : 9 * v₁.length + 1 ≤ 2 ^ 20) :
    v₁.length ≤ 2 ^ 17 := by
  omega

theorem wire_len_le_of_msgEncodeCap {w : Bytes} (h : 9 * w.length + 1 ≤ 18 * ℓ + 8192) :
    w.length ≤ 2 * ℓ + 130000 := by
  omega

/-! ## §2. Ghost snapshot after the send re-join -/

/-- **Send re-join preserves `GhostSnapWFW` at `k + 1`.** Starting from a `GhostSnapWFW k` ghost
`g` split as `ghostSplitEval g`, replacing the epoch by any `ep' ≤ k + 1`, the sender chain by any
`sc'`, and the `pqRatchetState` by any `pq` with `|pq| ≤ 352000` yields a `GhostSnapWFW (k + 1)`
ghost after `ghostJoinEval`. -/
theorem ghostSnapWFW_join_send {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) {g : GhostState Bytes}
    (hg : GhostSnapWFW k g)
    {isB ver locId remId? rk prevCtr pend ep cEps sc? rcs pqSt}
    (hsplit : ghostSplitEval (ℓ := ℓ) (Pt := Pt) g =
      (isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt))
    (ep' : ℕ) (hep' : ep' ≤ k + 1)
    (sc' : Option (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pq : (B (ℓ := ℓ) (Pt := Pt) 32).denote) (hpq : pq.length ≤ 352000) :
    GhostSnapWFW (k + 1) (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (isB, ver, locId, remId?, rk, prevCtr, pend, ep', cEps, sc', rcs, pq)) := by
  have hs := ghostSnapWFW_sat_parts (ℓ := ℓ) (Pt := Pt) hg
  rw [hsplit] at hs
  dsimp only [ghostPartsT, _root_.ReductionDsl.drRecvChainT, drSenderChainT, _root_.ReductionDsl.PK,
    _root_.ReductionDsl.IdKey, _root_.ReductionDsl.BV256, _root_.ReductionDsl.U32, B, ghostSnapPartsShpW, Sat,
    atomicSig] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, ⟨hcl, hce⟩, -, h11, -⟩ := hs
  refine (ghostJoinEval_wfW_and_fits (w := 64) (le_refl 64) (by decide) hk ?_).1
  dsimp only [ghostPartsT, _root_.ReductionDsl.drRecvChainT, drSenderChainT, _root_.ReductionDsl.PK,
    _root_.ReductionDsl.IdKey, _root_.ReductionDsl.BV256, _root_.ReductionDsl.U32, B, ghostJoinPartsShpW, Sat,
    atomicSig]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, hep', ⟨hcl, fun e he => (hce e he).trans (Nat.le_succ k)⟩,
    ?_, h11, ?_⟩
  · cases sc' with
    | none => exact trivial
    | some sc =>
        obtain ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩ := sc
        dsimp only [Sat, atomicSig, _root_.ReductionDsl.AtomicSort.blocks]
        exact ⟨⟨⟨le_rfl, by change (BitCodec.encode pub).length ≤ 256; rw [pk_len]⟩,
            ⟨le_rfl, by change (BitCodec.encode priv).length ≤ 256; rw [encode_bv_length]⟩⟩,
          ⟨⟨le_rfl, by change (BitCodec.encode ck).length ≤ 256; rw [encode_bv_length]⟩,
            ⟨le_rfl, by change (BitCodec.encode idx).length ≤ 32; rw [encode_bv_length]⟩⟩⟩
  · refine ⟨by show (pq.length + 32 - 1) / 32 ≤ 11000; omega, ?_⟩
    show (aEnc ℓ Pt (.bytes 32) pq).length ≤ 9 * 352000 + 1
    rw [aEnc_bytes_length]
    omega

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
