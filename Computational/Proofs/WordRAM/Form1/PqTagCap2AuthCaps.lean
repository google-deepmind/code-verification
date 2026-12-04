/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (re-exported for downstream Auth reach modules)
public import Computational.Proofs.WordRAM.Form1.PqTagCapRespGuards
-- proof-setup: allow-public-import (re-exported for downstream Auth modules)
public import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
-- proof-setup: allow-public-import (`pqCap`, `pqOpHooks`, `CapSound`, `sEnc` in statements)
public import Computational.Proofs.WordRAM.Compile.NatRangePq
-- proof-setup: allow-public-import (`Shp.unif` in statements)
public import Computational.Proofs.WordRAM.Compile.NatRangeUnif
-- proof-setup: allow-public-import (re-exported for downstream Auth reach modules)
public import Computational.Proofs.WordRAM.Compile.NatRangeCut
-- proof-setup: allow-public-import (`SetupFits32` in statements)
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic

/-!
# `pqCap` hook soundness and `NatsLe` / `authQ_natsLe32` helpers (`PqTagCap2AuthCaps`)

Untrusted, proof-side only. Provides `pqCap_sound`, `pqOpHooks_pqCap_sound`, `NatsLe`,
`natsLe_mono`, `authQ_natsLe32`, and `sat_unif_of_fits`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCap2AuthCaps

open _root_.ReductionDsl (Ty pqAtomicSig pqAtomicOps pqAtomicOps_sizeHonest pqAtomicSig_ioCapSound)
open _root_.SignalPqxdh (Setup SetupFits32 AuthQuery)
open _root_.SignalPqxdh.Costed (authCodec authQT authQenc)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (atomicLeafIO_empty)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (CapSound lenCap_sound)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqCap pqOpHooks pqOpHooks_sound)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif)

theorem pqCap_sound : CapSound sEnc pqCap :=
  lenCap_sound sEnc 768 (atomicLeafIO_empty 0).len_le pqAtomicSig_ioCapSound

theorem pqOpHooks_pqCap_sound : (pqOpHooks pqCap).Sound sEnc :=
  pqOpHooks_sound sEnc pqCap pqCap_sound pqAtomicOps_sizeHonest pqAtomicSig_ioCapSound

/-- Every `.nat` leaf in `v` is at most `N`. -/
@[expose] def NatsLe (N : Nat) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base _, _ | .unit, _ | .bool, _ => True
  | .nat, k => k ≤ N
  | .opt _, Option.none => True
  | .opt t, Option.some a => NatsLe N t a
  | .prod t u, v => NatsLe N t v.1 ∧ NatsLe N u v.2
  | .sum t _, Sum.inl a => NatsLe N t a
  | .sum _ u, Sum.inr b => NatsLe N u b
  | .list t, l => ∀ x ∈ l, NatsLe N t x
  | .tbl t, f => ∀ i, NatsLe N t (f i)

private def noNatB : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => noNatB t
  | .prod t u | .sum t u => noNatB t && noNatB u

private theorem natsLe_of_noNatB (N : Nat) :
    ∀ (t : Ty pqAtomicSig), noNatB t = true → ∀ v : t.denote, NatsLe N t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .nat, h, _ => by cases h
  | .opt _, _, Option.none => trivial
  | .opt t, h, Option.some a => natsLe_of_noNatB N t h a
  | .prod t u, h, v => by
    simp only [noNatB, Bool.and_eq_true] at h
    exact ⟨natsLe_of_noNatB N t h.1 v.1, natsLe_of_noNatB N u h.2 v.2⟩
  | .sum t _, h, Sum.inl a => by
    simp only [noNatB, Bool.and_eq_true] at h
    exact natsLe_of_noNatB N t h.1 a
  | .sum _ u, h, Sum.inr b => by
    simp only [noNatB, Bool.and_eq_true] at h
    exact natsLe_of_noNatB N u h.2 b
  | .list _, h, _ | .tbl _, h, _ => by cases h

theorem natsLe_mono {N N' : Nat} (h : N ≤ N') :
    ∀ (t : Ty pqAtomicSig) (v : t.denote), NatsLe N t v → NatsLe N' t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, hk => hk.trans h
  | .opt _, Option.none, _ => trivial
  | .opt t, Option.some a, hv => natsLe_mono h t a hv
  | .prod t u, v, hv => ⟨natsLe_mono h t v.1 hv.1, natsLe_mono h u v.2 hv.2⟩
  | .sum t _, Sum.inl a, hv => natsLe_mono h t a hv
  | .sum _ u, Sum.inr b, hv => natsLe_mono h u b hv
  | .list t, _, hv => fun x hx => natsLe_mono h t x (hv x hx)
  | .tbl t, _, hv => fun i => natsLe_mono h t _ (hv i)

theorem authQ_natsLe32 (S : Setup) (hS : SetupFits32 S) (t : AuthQuery S) :
    NatsLe (2 ^ 32) (authCodec S).Q ((authCodec S).qenc t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have f : ∀ {M : Nat} (u : Fin M), M ≤ 2 ^ 32 → u.val ≤ 2 ^ 32 := fun u h =>
    (Nat.le_of_lt u.isLt).trans h
  change NatsLe (2 ^ 32) authQT (authQenc t)
  cases t with
  | initPrin u => exact f u h1
  | corruptIK u => exact f u h1
  | genSPK u j => exact ⟨f u h1, f j h2⟩
  | genOPK u j o => exact ⟨f u h1, f j h2, f o h3⟩
  | sendOPK u i _ _ _ => exact ⟨f u h1, f i h5, natsLe_of_noNatB _ _ rfl _⟩
  | sendNoOPK u i _ _ _ => exact ⟨f u h1, f i h6, natsLe_of_noNatB _ _ rfl _⟩
  | recvOPK k j o _ => exact ⟨f k h1, f j h2, f o h3, natsLe_of_noNatB _ _ rfl _⟩
  | recvNoOPK k j l _ => exact ⟨f k h1, f j h2, f l h4, natsLe_of_noNatB _ _ rfl _⟩
  | roQuery _ => trivial
  | roRootQuery _ _ => exact ⟨trivial, trivial⟩
  | revealDhSecrets => trivial
  | registerKey _ => trivial

theorem sat_unif_of_fits {B N : Nat} (hBN : B ≤ N) :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      t.Fits B v → NatsLe N t v → Sat sEnc t (Shp.unif pqCap B N t) v
  | .base b, v, hf, _ => ⟨hf, pqCap_sound b v B hf⟩
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, _, hn => hn
  | .opt _, Option.none, _, _ => trivial
  | .opt t, Option.some a, hf, hn => sat_unif_of_fits hBN t a hf hn
  | .prod t u, v, hf, hn =>
    ⟨sat_unif_of_fits hBN t v.1 hf.1 hn.1, sat_unif_of_fits hBN u v.2 hf.2 hn.2⟩
  | .sum t _, Sum.inl a, hf, hn => sat_unif_of_fits hBN t a hf hn
  | .sum _ u, Sum.inr b, hf, hn => sat_unif_of_fits hBN u b hf hn
  | .list t, _, hf, hn =>
    ⟨hf.1.trans hBN, fun x hx => sat_unif_of_fits hBN t x (hf.2 x hx) (hn x hx)⟩
  | .tbl t, _, hf, hn => fun i => sat_unif_of_fits hBN t _ (hf i) (hn i)

end Computational.Proofs.WordRAM.Form1.PqTagCap2AuthCaps
