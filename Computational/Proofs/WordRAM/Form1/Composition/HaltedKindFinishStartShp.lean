/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KESuppNF`, `compKindAnsPred`, `hwPos`, `RAMWordWindow` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
-- proof-setup: allow-public-import (`spkBodyArgTy`, `liftE2EExpr`, `finishSpkWithPqrClampedBodyE` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBodyStmt
-- proof-setup: allow-public-import (consolidated AutoCompHaltedKindReachSem signature dependencies)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem
-- proof-setup: allow-public-import (`kindReachShp`, `kindDrvShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
-- proof-setup: allow-public-import (`KindReach`, `kindUniformShp`, `kindSessHShp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`FinishSpkBodySemShpNF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExtra
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLiftRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF
import Computational.Proofs.WordRAM.Session.RouterMacroCerts

/-!
# `finishStart_shp_le`: shape half of the halted finishStart arm (#66 P3b-1, Track B)

Untrusted, proofs only (`Computational/Proofs/`). Proves the `hFinShp` premise of
`HaltedKindArmShp.kindHandleShpNF`: from `m < qTot ∧ KindReach (m + 1) σ` (plus the two
`keyIndRdec` caps), every support point of `finishStartSpkHaltedClampedE` satisfies
`Sat (kindReachShp (qTot - m))`.

* `FinishSpkBodyPostShp` / `FinishSpkBodySemShpNF` (imported from H-B's
  `HaltedKindFinishStartBody`): the strengthened lifted-body statement, taken by
  `finishStart_shp_le` as the hypothesis `hBody` and discharged by `finishSpkBodyShp_sem` in
  `finishStart_shp_le_closed`.
* `finishStart_walk`: the outer `KESuppNF` walk (`letE σH` → `liftLet1E` body → `caseOpt` guard /
  slot → clamped tracker snoc), generic in the body post `BP`, tracker post `TP`, state
  pre `Inv` and state post `Out`. It serves both the semantic and the shape half.
* `initKemTrack_shp` / `snocTrack_gen`: a freshly initialised tracker has shape
  `kindSessHShp ℓ 0` (V1 bytes `≤ 2 ^ 17` from the `2 ^ 20` guard cap of `.spqrNegotiateInit`).
* `finishStart_shp_step`: the state-level shape step `k → k + 1`.
* `finishStart_shp_le`: the `hFinShp` statement.
* `finishStart_shp_le_closed`: the same, with `hBody` discharged (no extra premises beyond
  `hWin` / `SetupFits32 S`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartShp

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicE2EOps atomicSig keyIndRdec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy drvBitE spkBodyArgTy
  liftE2EExpr finishSpkWithPqrClampedBodyE finishStartSpkHaltedClampedE initV1BraidStE2EE
  initKemTrackE2EE initKemFailSessionTrackE2EE snocAtomicE)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach kindUniformShp
  kindUniformShp_le kindSessHShp kindSessHShp_le KindReach.step_noop)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (kindDrvShpK
  kindReachShp kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem (fsCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem (mem_take_snoc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (bytes_len_le_of_sat
  v1_len_le_of_cap20)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (ghostSnapWFW_sat_ghostSt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (sat_fin sat_sid
  sat_pu32)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (sat_idKey sat_bv256 sat_u64)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF (initV1_len)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody
  (FinishSpkBodyPostShp FinishSpkBodySemShpNF finishSpkBodyShp_sem)

/-! ## 2. State-level shape step -/

section State

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

omit [BitCodec Pt] in
/-- Monotonicity of `kindDrvShpK` in the step bound. -/
theorem kindDrvShpK_le (nIO : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Shp.Le (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO k₁) (kindDrvShpK S ℓ nIO k₂) := by
  have hs := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl 500) (le_refl (2 ^ 17)) hk (le_refl (2 ^ 32)) t
  have hw := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl (nIO + 500)) (le_refl (nIO + 2 ^ 17)) hk (le_refl (2 ^ 32)) t
  have hg := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl (2 * ℓ + 2 ^ 21)) (le_refl (18 * ℓ + 2 ^ 25)) hk (Nat.add_le_add_right hk (2 ^ 32)) t
  have h0 := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl 500) (le_refl (2 ^ 17)) (le_refl 0) (le_refl 0) t
  exact ⟨⟨⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _, hw _, hs _⟩⟩,
    ⟨hk, hs _⟩, ⟨⟨hk, hs _⟩, ⟨hk, hs _⟩⟩,
    ⟨hk, hs _, hs _, hs _, hs _, hs _, hg _⟩,
    ⟨hk, hs _⟩, h0 _, trivial, trivial⟩

/-- `IdKey` leaves fit the `small` slot. -/
theorem sat_idKey_small {k : ℕ} (v : (_root_.ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _) v := by
  have h := sat_idKey (ℓ := ℓ) (Pt := Pt) (K := 256) le_rfl v
  exact sat_mono (aEnc ℓ Pt) _ _ _ v (by change 256 + 2 ≤ 500 ∧ 256 ≤ 2 ^ 17; norm_num) h

/-- `BV256` leaves fit the `small` slot. -/
theorem sat_bv256_small {k : ℕ} (v : (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _) v := by
  have h := sat_bv256 (ℓ := ℓ) (Pt := Pt) (K := 256) le_rfl v
  exact sat_mono (aEnc ℓ Pt) _ _ _ v (by change 256 + 2 ≤ 500 ∧ 256 ≤ 2 ^ 17; norm_num) h

/-- `PU32` leaves fit the `small` slot. -/
theorem sat_pu32_small {k : ℕ} (v : UInt32) :
    Sat (aEnc ℓ Pt) (.base _root_.ReductionDsl.AtomicSort.pu32)
      (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _) v := by
  have h := sat_pu32 (ℓ := ℓ) (Pt := Pt) (N := 2 ^ 12) le_rfl v
  obtain ⟨h1, h2⟩ := h
  exact ⟨Nat.le_trans h1 (by change 2 ^ 12 / 288 + 1 ≤ 500; norm_num),
    Nat.le_trans h2 (by change 2 ^ 12 ≤ 2 ^ 17; norm_num)⟩

/-- Session ids fit the `small` slot (all leaves are `Fin` sorts below `2 ^ 32`). -/
theorem sat_sid_small (hS : _root_.SignalPqxdh.SetupFits32 S) {k : ℕ}
    (v : (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _) v :=
  sat_sid hS 0 v

/-- Instance metadata fits the `small` slot. -/
theorem sat_meta_small (hS : _root_.SignalPqxdh.SetupFits32 S) {k : ℕ}
    (mt : (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)).denote) :
    Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _) mt := by
  obtain ⟨hId, hRecv, -⟩ := hS
  obtain ⟨b₁, b₂, o₁, o₂, o₃⟩ := mt
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩
  · cases o₁ with
    | none => trivial
    | some i => exact sat_fin 0 hId i
  · cases o₂ with
    | none => trivial
    | some i => exact sat_fin 0 hRecv i
  · cases o₃ with
    | none => trivial
    | some p => exact sat_pu32_small (k := k) p

/-- A fresh ghost record (`GhostSnapWFW 0` snapshots, zero tail) fits `gsShp` at any `k`. -/
theorem sat_gs0 {k : ℕ}
    (gs : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)).denote)
    (h₁ : GhostSnapWFW 0 gs.1.1) (h₂ : GhostSnapWFW 0 gs.1.2) (ht : gs.2.2 =
        (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
          ((fun _ => 0, fun _ => 0), ([], [])))))))))) :
    Sat (aEnc ℓ Pt) _ (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) k (k + 2 ^ 32) _) gs := by
  obtain ⟨⟨g₁, g₂⟩, b, t⟩ := gs
  change t = _ at ht
  subst ht
  have hg : ∀ g, GhostSnapWFW 0 g →
      Sat (aEnc ℓ Pt) (_root_.ReductionDsl.GhostStT (ℓ := ℓ) (Pt := Pt))
        (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g := by
    intro g hg
    have h := ghostSnapWFW_sat_ghostSt (ℓ := ℓ) (Pt := Pt) (Nat.zero_le _) hg
    obtain ⟨h1, h2⟩ := h
    have e1 : 2 ^ 20 ≤ 2 * ℓ + 2 ^ 21 := le_trans (by norm_num) (Nat.le_add_left _ _)
    have e2 : 2 ^ 25 ≤ 18 * ℓ + 2 ^ 25 := Nat.le_add_left _ _
    exact ⟨Nat.le_trans h1 e1, Nat.le_trans h2 e2⟩
  refine ⟨⟨hg g₁ h₁, hg g₂ h₂⟩, trivial, trivial, ⟨Nat.zero_le _, Nat.zero_le _⟩,
    ⟨Nat.zero_le _, Nat.zero_le _⟩, trivial, ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩, ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
    ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩

omit [BitCodec Pt] in
/-- Length of a clamped snoc. -/
theorem len_take_snoc_le {α : Type} (n : ℕ) (l : List α) (a : α) {K : ℕ} (h : l.length ≤ K) :
    (List.take n (l ++ [a])).length ≤ K + 1 := by
  rw [List.length_take, List.length_append, List.length_singleton]; omega

/-- **State-level shape step.** From the shape at `k` of `(d, ss)`, a body post
`FinishSpkBodyPostShp` from `d` to `d'`, and a session list that is unchanged or the clamped snoc
of a tracker of shape `kindSessHShp ℓ 0`, the result has the shape at `k + 1`. -/
theorem finishStart_shp_step (hS : _root_.SignalPqxdh.SetupFits32 S) {nIO k epMax nI : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k) s)
    {d' : (drvTy S ℓ Pt).denote} (hd : FinishSpkBodyPostShp S ℓ Pt epMax nI s.1 d')
    (ss' : List (sessHTy ℓ Pt).denote)
    (hs : ss' = s.2 ∨ ∃ sh : (sessHTy ℓ Pt).denote,
      ss' = List.take (nI + 1) (s.2 ++ [sh]) ∧ Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh) :
    Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (k + 1)) (d', ss') := by
  obtain ⟨hD, hSl, hSs⟩ := h
  have hD' := sat_mono (aEnc ℓ Pt) _ _ _ _ (kindDrvShpK_le (S := S) (ℓ := ℓ) (Pt := Pt) nIO
    (Nat.le_succ k)) hD
  have hsh : Shp.Le (sessHTy ℓ Pt) (kindSessHShp ℓ k) (kindSessHShp ℓ (k + 1)) :=
    kindSessHShp_le ℓ (Nat.le_succ k)
  refine ⟨?_, ?_⟩
  · rcases hd with rfl | ⟨x, mt, rfl, -, ⟨e, he, hx⟩, hgs⟩
    · exact hD'
    · obtain ⟨⟨hA, hB, hC, hSn⟩, hE, hF, ⟨hIl, -⟩, ⟨hMl, -⟩, hK⟩ := hD
      obtain ⟨hA', hB', hC', hSn'⟩ := hD'.1
      obtain ⟨-, -, ⟨-, hI'⟩, ⟨-, hM'⟩, -⟩ := hD'.2
      refine ⟨hD'.1, hD'.2.1, hD'.2.2.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hD'.2.2.2.2.2⟩
      · exact len_take_snoc_le _ _ _ hIl
      · intro y hy
        rcases mem_take_snoc hy with hy | rfl
        · exact hI' y hy
        · refine ⟨sat_sid_small (k := 0) hS _, ?_, sat_idKey_small (k := 0) _,
            sat_idKey_small (k := 0) _, sat_bv256_small (k := 0) _, ?_⟩
          · rw [hx]
            exact sat_mono (aEnc ℓ Pt) _ _ _ _
              (kindUniformShp_le (le_refl _) (le_refl _) (Nat.le_succ k) (le_refl _) _)
              (hSn.2 e he).2.2
          · rcases hxg : y.2.2.2.2.2 with _ | gs
            · trivial
            · obtain ⟨h₁, h₂, ht⟩ := hgs gs hxg
              exact sat_gs0 gs h₁ h₂ ht
      · exact len_take_snoc_le _ _ _ hMl
      · intro y hy
        rcases mem_take_snoc hy with hy | rfl
        · exact hM' y hy
        · exact sat_meta_small (k := 0) hS y
  · rcases hs with rfl | ⟨sh, rfl, hsh0⟩
    · exact ⟨hSl.trans (Nat.le_succ k), fun y hy => sat_mono (aEnc ℓ Pt) _ _ _ _ hsh (hSs y hy)⟩
    · refine ⟨len_take_snoc_le _ _ _ hSl, ?_⟩
      intro y hy
      rcases mem_take_snoc hy with hy | rfl
      · exact sat_mono (aEnc ℓ Pt) _ _ _ _ hsh (hSs y hy)
      · exact sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ (Nat.zero_le _)) hsh0

omit [BitCodec Pt] in
private theorem pow_lits :
    (2 : ℕ) ^ 17 = 131072 ∧ (2 : ℕ) ^ 21 = 2097152 ∧ (2 : ℕ) ^ 32 = 4294967296 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- **State-level shape post of the arm.** From `KindReach (m + 1) s` with `m < qTot`, a body post
`FinishSpkBodyPostShp` and a session list that is unchanged or a clamped snoc of a tracker of shape
`kindSessHShp ℓ 0`, the result has the shape at `qTot - m`. -/
theorem finishStart_shp_state (hS : _root_.SignalPqxdh.SetupFits32 S) {nIO : ℕ} {b : QueryBudget}
    {qStart qTot m epMax nI : ℕ} (hm : m < qTot)
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReach S ℓ nIO b qStart qTot (m + 1) s)
    {d' : (drvTy S ℓ Pt).denote} (hd : FinishSpkBodyPostShp S ℓ Pt epMax nI s.1 d')
    (ss' : List (sessHTy ℓ Pt).denote)
    (hs : ss' = s.2 ∨ ∃ sh : (sessHTy ℓ Pt).denote,
      ss' = List.take (nI + 1) (s.2 ++ [sh]) ∧ Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh) :
    Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) (d', ss') := by
  have h0 := ((kindReach_iff S ℓ nIO b qStart qTot (m + 1) s).1 h).1
  have h1 := finishStart_shp_step hS h0 hd ss' hs
  rwa [show qTot - (m + 1) + 1 = qTot - m by omega] at h1

/-- The session-tracker leaf predicate at step bound `0`. -/
@[expose] def sh0 (t : Ty (atomicSig ℓ Pt)) (v : t.denote) : Prop :=
  Sat (aEnc ℓ Pt) t (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) 0 (0 + 2 ^ 32) t) v

/-- V1 states of `≤ 2 ^ 17` bytes fit the tracker leaf slot. -/
theorem sh0_v1 (bs : (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (h : bs.length ≤ 2 ^ 17) :
    sh0 (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32) bs := by
  obtain ⟨h17, h21, -⟩ := pow_lits
  refine ⟨?_, ?_⟩
  · dsimp only [atomicSig, _root_.ReductionDsl.AtomicSort.blocks]
    simp only [PNat.val_ofNat]
    rw [h17] at h
    have := Nat.div_le_self (bs.length + 32 - 1) 32
    change _ ≤ 2 * ℓ + 130000
    omega
  · change (aEnc ℓ Pt (.bytes 32) bs).length ≤ 18 * ℓ + 2 ^ 21
    rw [aEnc_bytes_length, h21]
    rw [h17] at h
    omega

/-- `U64` values fit the tracker leaf slot. -/
theorem sh0_u64 (v : BitVec 64) : sh0 (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt)) v := by
  obtain ⟨a1, a2⟩ := sat_u64 (ℓ := ℓ) (Pt := Pt) (K := 64) le_rfl v
  have e1 : 64 + 2 ≤ 2 * ℓ + 130000 := by omega
  have e2 : 64 ≤ 18 * ℓ + 2 ^ 21 := le_trans (by norm_num) (Nat.le_add_left _ _)
  exact ⟨Nat.le_trans a1 e1, Nat.le_trans a2 e2⟩

end State

/-! ## 3. Tracker shape and the expression walk -/

section Walk

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [Inhabited Pt] [Zero Pt] in
/-- Trivial post for any expression. -/
private theorem kETs {hw : 0 < w}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **Tracker shape.** Every support point of `initKemTrackE2EE` fits `(kindSessHShp ℓ 0).1`. -/
theorem initKemTrack_shp (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (pqrKeyE : Expr KO Γ (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initKemTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) pqrKeyE)
      (fun _ t => sh0 _ t) := by
  unfold initKemTrackE2EE
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kETs _) ?_
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ => sh0 _) (Rb := fun _ => sh0 _)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => sh0_u64 _) ?_
    fun _ _ _ _ ha hb => ⟨ha, hb⟩
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ => sh0 _) (Rb := fun _ => sh0 _)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
    fun _ _ _ _ ha hb => ⟨ha, hb⟩
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ => sh0 _) (Rb := fun _ => sh0 _) ?_
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ =>
      ⟨⟨Nat.zero_le _, fun _ h => nomatch h⟩, ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩,
        trivial⟩)
    fun _ _ _ _ ha hb => ⟨ha, hb⟩
  exact HaltedKindKSuppCong.KESuppNF.pair (initV1_len hWin true _) (initV1_len hWin false _)
    fun _ _ _ _ h₁ h₂ => ⟨sh0_v1 _ h₁, sh0_v1 _ h₂⟩

/-- **Session-tracker snoc, shape.** The clamped `snocAtomicE n xs (initKemFailSessionTrackE2EE k)`
returns `take (n + 1) (xs ++ [sh])` for a tracker `sh` of shape `kindSessHShp ℓ 0`. -/
theorem snocTrack_shp (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (n : ℕ) (xsE : Expr KO Γ (.list (sessHTy ℓ Pt)))
    (hxs : Computational.Proofs.ReductionDsl.OpQuery.qFree
      (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
        (_root_.SignalPqxdh.keyIndSpec S) MP)
      xsE = true)
    (kE : Expr KO Γ (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (snocAtomicE n xsE (initKemFailSessionTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) kE))
      (fun ρ l => ∃ sh : (sessHTy ℓ Pt).denote, l = List.take (n + 1) (xsE.eval ρ ++ [sh]) ∧
        Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh) := by
  unfold snocAtomicE initKemFailSessionTrackE2EE
  have hTr := HaltedKindKSuppCong.KESuppNF.pair
    (R := fun _ (sh : (sessHTy ℓ Pt).denote) => Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh)
    (initKemTrack_shp (S := S) (cap := cap) (P := P) hWin kE)
    (HaltedKindKSuppExtra.KESuppNF.nil (S := S))
    fun _ _ y _ ha hb => by
      subst hb
      exact ⟨ha, Nat.zero_le _, fun _ h => nomatch h⟩
  have hCons := HaltedKindKSuppExtra.KESuppNF.cons hTr
    (HaltedKindKSuppExtra.KESuppNF.nil (S := S) (a := sessHTy ℓ Pt))
  refine HaltedKindKSupp.KESuppNF.conseq
    (HaltedKindKSuppExtra.KESuppNF.appendL (n + 1)
      (Ra := fun ρ l => l = xsE.eval ρ) (HaltedKindKSuppExpr.KESuppNF.of_qFree hxs fun _ _ => rfl)
      hCons) (fun _ h => h) ?_
  rintro ρ y _ ⟨_, _, rfl, ⟨sh, _, hsh, rfl, rfl⟩, rfl⟩
  exact ⟨sh, rfl, hsh⟩

/-- **`finishStart_shp_le`**: the `hFinShp` premise of `HaltedKindArmShp.kindHandleShpNF`, from the
shape-strengthened body statement `FinishSpkBodySemShpNF` (H-B) and `SetupFits32 S`. -/
theorem finishStart_shp_le (hWin : RAMWordWindow w) (hS : _root_.SignalPqxdh.SetupFits32 S)
    (nIO : ℕ) (b bOn : QueryBudget) (qStart qTot m epMax : ℕ)
    (hBody : FinishSpkBodySemShpNF S ℓ Pt MP w (hwPos hWin) cap epMax bOn qStart)
    (Γ' : List (Ty (atomicSig ℓ Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2) := by
  have key : ∀ (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote)
      (d' : (drvTy S ℓ Pt).denote), m < qTot → KindReach S ℓ nIO b qStart qTot (m + 1) s →
      FinishSpkBodyPostShp S ℓ Pt epMax (min qStart (min bOn.q_total S.N_send_tot)) s.1 d' →
      ∀ ss', (ss' = s.2 ∨ ∃ sh : (sessHTy ℓ Pt).denote,
        ss' = List.take (min qStart (min bOn.q_total S.N_send_tot) + 1) (s.2 ++ [sh]) ∧
        Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh) →
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) (d', ss') :=
    fun s d' hm hK hd ss' hs => finishStart_shp_state hS hm hK hd ss' hs
  unfold finishStartSpkHaltedClampedE
  -- `letE σH`
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun (ρ : Env (fsCtx S ℓ Pt Γ')) x => x = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  -- `letE (liftLet1E arg body)`
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (r : (Ty.prod (Ty.prod _ _) _).denote) =>
      FinishSpkBodyPostShp S ℓ Pt epMax
      (min qStart (min bOn.q_total S.N_send_tot)) (envHd ρ').1 r.1.2) ?_ ?_
  · refine HaltedKindKSuppLiftRen.KESuppNF.liftLet1E
      (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (x : (Ty.prod _ (Ty.prod _ _)).denote) =>
        x.2.1 = (envHd ρ').1)
      (Q := fun _ => True) ?_ hBody (fun _ _ _ _ => trivial) ?_
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ' _ => ?_
      cases ρ' with
      | cons _ _ => rfl
    · intro ρ' x y _ hx hy
      have hy' : FinishSpkBodyPostShp S ℓ Pt epMax (min qStart (min bOn.q_total S.N_send_tot))
          x.2.1 y.1.2 := hy
      rw [hx] at hy'
      exact hy'
  -- guard failure / slot failure / tracker snoc
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kETs _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ'' h => ?_
    cases ρ'' with
    | cons r ρ' =>
      cases ρ' with
      | cons s ρ =>
        obtain ⟨⟨⟨h0, hs⟩, hr⟩, -⟩ := h
        exact key s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _ (Or.inl rfl)
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kETs _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ3 h => ?_
    cases ρ3 with
    | cons _ ρ'' =>
      cases ρ'' with
      | cons r ρ' =>
        cases ρ' with
        | cons s ρ =>
          obtain ⟨⟨⟨⟨h0, hs⟩, hr⟩, -⟩, -⟩ := h
          exact key s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _ (Or.inl rfl)
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
    (Rb := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: Ty.prod _ _ :: _))
      (y : (Ty.prod _ _).denote) => y.1 = (ρ4.get (.succ (.succ .zero))).1.2 ∧
      ∃ sh : (sessHTy ℓ Pt).denote,
        y.2 = List.take (min qStart (min bOn.q_total S.N_send_tot) + 1)
          ((ρ4.get (.succ (.succ (.succ .zero)))).2 ++ [sh]) ∧
        Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh)
    (kETs _) ?_ ?_
  · exact HaltedKindKSuppCong.KESuppNF.pair
      (HaltedKindKSuppExpr.KESuppNF.of_qFree
        (R := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: Ty.prod _ _ :: _)) d =>
        d = (ρ4.get (.succ (.succ .zero))).1.2) rfl fun _ _ => rfl)
      (snocTrack_shp (S := S) (cap := cap) hWin _ _ rfl _) fun _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩
  · intro ρ4
    cases ρ4 with
    | cons k ρ3 =>
      cases ρ3 with
      | cons n ρ'' =>
        cases ρ'' with
        | cons r ρ' =>
          cases ρ' with
          | cons s ρ =>
            rintro x ⟨y₁, y₂⟩ ⟨⟨⟨⟨h0, hs⟩, hr⟩, -⟩, -⟩ - ⟨hy₁, sh, hy₂, hv⟩
            change y₁ = r.1.2 at hy₁
            change y₂ = List.take _ (s.2 ++ [sh]) at hy₂
            subst hy₁ hy₂
            exact key s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _
              (Or.inr ⟨sh, rfl, hv⟩)

/-- **Closed `hFinShp`.** `finishStart_shp_le` with `hBody` discharged by H-B's
`finishSpkBodyShp_sem`. The ghost bound `epMax` of `FinishSpkBodyPostShp` does not occur in the
conclusion (the shape step only uses the `GhostSnapWFW 0` initial-record clause), so it is
instantiated to `0`, and `hep144 : 0 ≤ 2 ^ 144` is `Nat.zero_le _`; no `P6` parameter is needed. -/
theorem finishStart_shp_le_closed (hWin : RAMWordWindow w) (hS : _root_.SignalPqxdh.SetupFits32 S)
    (nIO : ℕ) (b bOn : QueryBudget) (qStart qTot m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2) :=
  finishStart_shp_le hWin hS nIO b bOn qStart qTot m 0
    (finishSpkBodyShp_sem hWin (Nat.zero_le _) bOn qStart) Γ'

end Walk

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartShp
