/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`compKindAnsPred` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`finishHaltedSendBodyC`, `sendJoinedTy` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
-- proof-setup: allow-public-import (`kindUniformShp`, `kindSessHShp` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`ShTrackWF` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
-- proof-setup: allow-public-import (`TrV1OK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# `sh'` half of the transmit-arm shape (`HaltedKindStepShpTrSh`, #66 Track B)

Untrusted, proofs only.

NF support facts (`KSuppNF`, at `A := compKindAnsPred … cap`) for the session-tracker half of
`TrArmShp` (`HaltedKindStepShp`):

* `stepKemFailSend_shp`: the halted tracker send step `stepKemFailSendAtomicC` maps a tracker of
  shape `trShpK ℓ Pt k` to one that, *if* `TrV1OK`, has shape `trShpK ℓ Pt (k + 1)`. The new
  `sentB` entry's payload suffix is bounded by the `2 ^ 20`-bit `.spqrBraidSend` guard; the
  send-counter tables grow by at most `1`; the coins / candidate leaves are fixed-width.
* `finishHaltedSendBody_shShp`: `finishHaltedSendBodyC` maps a session tracker of shape
  `kindSessHShp ℓ k` to one that, *if* `ShTrackWF ℓ`, has shape `kindSessHShp ℓ (k + 1)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT kemCoinsT
  kemSentEntryT e2eEmbed trMk stepPostKemSendE stepKemFailSendC stepKemFailSendPairC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree
  KESuppNF.letE KESuppNF.snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.pair
  KESuppNF.caseOpt KSuppNF.ret KSuppNF.caseOpt KSuppNF.ite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF.bind)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns (KESuppNF.tabledOp_ans)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy stepKemFailSendAtomicC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC sendJoinedTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp
  kindUniformShp_le kindSessHShp kindSessHShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem (TrV1OK)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w cap : ℕ}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the source interface (section-variable capture). -/
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

/-! ## §1. Tracker shape and leaf facts -/

/-- Tracker shape at step bound `k` (the tracker slot of `kindSessHShp ℓ k`). -/
@[expose] def trShpK (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (kemTrackT ℓ Pt) :=
  kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) k (k + 2 ^ 32) _

omit [BitCodec Pt] in
theorem trShpK_le (k : ℕ) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le (kemTrackT ℓ Pt) (trShpK ℓ Pt k)
      (trShpK ℓ Pt (k + 1)) :=
  kindUniformShp_le (le_refl _) (le_refl _) (Nat.le_succ k) (Nat.add_le_add_right (Nat.le_succ k) _) _

/-- Block count of a `w`-byte-block slice is at most its byte length. -/
private theorem blocks_le (n : ℕ) (w : ℕ+) : (n + (w : ℕ) - 1) / (w : ℕ) ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Nat.div_eq_of_lt (by have := w.pos; omega)).le
  · apply Nat.div_le_of_le_mul
    obtain ⟨a, ha⟩ : ∃ a, (w : ℕ) = a + 1 := ⟨(w : ℕ) - 1, by have := w.pos; omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
    rw [ha]
    have : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
    omega

private theorem sat_bytes {w' : ℕ+} {sz bt : ℕ}
    (x : (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) w').denote)
    (hsz : x.length ≤ sz) (hbt : 9 * x.length + 1 ≤ bt) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) w') (sz, bt) x :=
  ⟨(blocks_le x.length w').trans hsz, by
    show (aEnc ℓ Pt (.bytes w') x).length ≤ bt
    rw [aEnc_bytes_length]; exact hbt⟩

private theorem sat_bytes32_v1 (x : (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (h : x.length ≤ 2 ^ 17) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x := by
  refine ⟨?_, ?_⟩
  · show (x.length + 32 - 1) / 32 ≤ 2 * ℓ + 130000
    omega
  · show (aEnc ℓ Pt (.bytes 32) x).length ≤ 18 * ℓ + 2 ^ 21
    rw [aEnc_bytes_length]; omega

private theorem sat_u64 (x : (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x := by
  refine ⟨show 1 ≤ 2 * ℓ + 130000 by omega, ?_⟩
  show (BitCodec.encode (α := BitVec 64) x).length ≤ 18 * ℓ + 2 ^ 21
  rw [encode_bv_length]; omega

private theorem sat_u32 (x : (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x := by
  refine ⟨show 1 ≤ 2 * ℓ + 130000 by omega, ?_⟩
  show (BitCodec.encode (α := BitVec 32) x).length ≤ 18 * ℓ + 2 ^ 21
  rw [encode_bv_length]; omega

private theorem sat_bv256 (x : (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x := by
  refine ⟨show 1 ≤ 2 * ℓ + 130000 by omega, ?_⟩
  show (BitCodec.encode (α := BitVec 256) x).length ≤ 18 * ℓ + 2 ^ 21
  rw [encode_bv_length]; omega

private theorem sat_bv512 (x : (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x := by
  refine ⟨show 2 ≤ 2 * ℓ + 130000 by omega, ?_⟩
  show (BitCodec.encode (α := BitVec 512) x).length ≤ 18 * ℓ + 2 ^ 21
  rw [encode_bv_length]; omega

private theorem sat_coins {L N : ℕ} (c : (kemCoinsT ℓ Pt).denote) :
    Sat (aEnc ℓ Pt) (kemCoinsT ℓ Pt)
      (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) L N _) c := by
  rcases c with u | s | ⟨s, r⟩
  · exact trivial
  · exact sat_bv512 s
  · exact ⟨sat_bv512 s, sat_bv256 r⟩

private theorem sat_cand {L N : ℕ}
    (cd : (Ty.opt (.prod (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
      (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)))).denote) :
    Sat (aEnc ℓ Pt) (.opt (.prod _root_.ReductionDsl.BV512 _root_.ReductionDsl.BV256))
      (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) L N _) cd := by
  rcases cd with _ | ⟨s, r⟩
  · exact trivial
  · exact ⟨sat_bv512 s, sat_bv256 r⟩

/-- A tracker with only its candidate replaced keeps (and enlarges to `k + 1`) its shape. -/
private theorem sat_trCand {k : ℕ} (tr : (kemTrackT ℓ Pt).denote)
    (h : Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr)
    (cd : (Ty.opt (.prod (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
      (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)))).denote) :
    Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (trShpK ℓ Pt (k + 1))
      (tr.1, tr.2.1, tr.2.2.1, tr.2.2.2.1, tr.2.2.2.2.1, cd) := by
  have hm := sat_mono (aEnc ℓ Pt) _ _ _ tr (trShpK_le k) h
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, sat_cand cd⟩

/-- `tset m I (m I + 1)` stays below `N + 1` when `m` is below `N`. -/
private theorem tset_le {N : ℕ} (m : ℕ → ℕ) (hm : ∀ j, m j ≤ N) (I j : ℕ) :
    (if j = I then m I + 1 else m j) ≤ N + 1 := by
  split
  · exact Nat.succ_le_succ (hm I)
  · exact (hm j).trans (Nat.le_succ N)

/-- The `.spqrBraidSend` `some` payload type. -/
local notation "AnsT" => Ty.prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
  (Ty.prod (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt))
    (Ty.prod (Ty.opt (Ty.prod (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt))
      (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))))
      (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 64)))

/-- The full post-send tracker has shape `trShpK (k + 1)` (abstract form). -/
private theorem sat_trFull {k K : ℕ} (tr : (kemTrackT ℓ Pt).denote)
    (h : Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr) (c' : (kemCoinsT ℓ Pt).denote)
    (st' : (Ty.prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)).denote)
    (hst : st'.1.length ≤ 2 ^ 17 ∧ st'.2.length ≤ 2 ^ 17)
    (ep : (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt)).denote)
    (pay : (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 64).denote)
    (hpay : (aEnc ℓ Pt (.bytes 64) pay).length ≤ 2 ^ 20)
    (ctr : (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote)
    (sc' : (Ty.prod (.tbl .nat) (.tbl .nat) : Ty (atomicSig ℓ Pt)).denote)
    (hsc : ∀ j, sc'.1 j ≤ k + 2 ^ 32 + 1 ∧ sc'.2 j ≤ k + 2 ^ 32 + 1)
    (cd : (Ty.opt (.prod (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
      (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)))).denote) :
    Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (trShpK ℓ Pt (k + 1))
      (tr.1, c', st', (tr.2.2.2.1 ++ [((ep, pay), ctr)]).take K, sc', cd) := by
  have hm := sat_mono (aEnc ℓ Pt) _ _ _ tr (trShpK_le k) h
  rw [aEnc_bytes_length] at hpay
  refine ⟨hm.1, sat_coins c', ⟨sat_bytes32_v1 _ hst.1, sat_bytes32_v1 _ hst.2⟩, ⟨?_, ?_⟩,
    ⟨fun j => ?_, fun j => ?_⟩, sat_cand cd⟩
  · show ((tr.2.2.2.1 ++ [((ep, pay), ctr)]).take K).length ≤ k + 1
    refine (List.length_take_le' _ _).trans ?_
    rw [List.length_append, List.length_singleton]
    exact Nat.succ_le_succ h.2.2.2.1.1
  · intro x hx
    rcases List.mem_append.1 (List.mem_of_mem_take hx) with hx | hx
    · exact hm.2.2.2.1.2 x hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨⟨sat_u64 ep, sat_bytes (sz := 2 * ℓ + 130000) (bt := 18 * ℓ + 2 ^ 21) pay
        (by omega) (by omega)⟩, sat_u32 ctr⟩
  · show sc'.1 j ≤ k + 1 + 2 ^ 32
    exact (hsc j).1.trans (Nat.add_right_comm k (2 ^ 32) 1).le
  · show sc'.2 j ≤ k + 1 + 2 ^ 32
    exact (hsc j).2.trans (Nat.add_right_comm k (2 ^ 32) 1).le

/-! ## §2. The tracker send step -/

/-- Trivial post for any computation. -/
private theorem kT {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp KO KI Γ t) : KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

/-- Trivial post for any expression. -/
private theorem kET {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **`stepPostKemSendE` advances the tracker shape** on both output trackers (each under its
`TrV1OK` antecedent). -/
theorem stepPostKemSend_shp [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) (q k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    {Pre : Env Γ → Prop} (trE : Expr KO Γ (kemTrackT ℓ Pt)) (qBE : Expr KO Γ .bool)
    (rqE : Expr KO Γ _root_.ReductionDsl.BV512)
    (candE : Expr KO Γ (.opt (.prod _root_.ReductionDsl.BV512 _root_.ReductionDsl.BV256)))
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr)) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
        trE qBE rqE candE)
      (fun _ y => (TrV1OK y.1 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.1) ∧
        (TrV1OK y.2 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.2)) := by
  unfold stepPostKemSendE
  refine KESuppNF.letE (Ra := fun _ (x : (Ty.prod (kemTrackT ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) x.1)
    (KESuppNF.pair htr (kET _) fun _ _ _ _ h _ => h) ?_
  refine KESuppNF.caseOpt
    (Re := fun _ (o : Option (AnsT).denote) =>
      ∀ a, o = some a → Sat (aEnc ℓ Pt) AnsT (ofCapAndNat (2 ^ 20) 0 AnsT) a) ?_ ?_ ?_
  · refine KESuppNF.snd ?_
    refine KESuppNF.tabledOp_ans hWin _ rfl _ (by exact trivial) (kET _) ?_
    intro ρ x _ _ y hy a ha
    obtain ⟨y₁, y₂⟩ := y
    dsimp only at ha
    subst ha
    exact (hy rfl).2.2
  · refine KESuppNF.pair
      (Ra := fun _ (t : (kemTrackT ℓ Pt).denote) =>
        TrV1OK t → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) t)
      (Rb := fun _ (t : (kemTrackT ℓ Pt).denote) =>
        TrV1OK t → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) t)
      (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      (KESuppNF.of_qFree rfl fun ρ hp => ?_) fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
    · cases ρ with
      | cons x ρ =>
        obtain ⟨tr, qb, rq, cd⟩ := x
        exact fun _ => sat_trCand tr hp.1.2 cd
    · cases ρ with
      | cons x ρ =>
        obtain ⟨tr, qb, rq, cd⟩ := x
        exact fun _ => sat_trCand tr hp.1.2 cd
  · refine KESuppNF.pair
      (Ra := fun _ (t : (kemTrackT ℓ Pt).denote) =>
        TrV1OK t → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) t)
      (Rb := fun _ (t : (kemTrackT ℓ Pt).denote) =>
        TrV1OK t → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) t)
      (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      (KESuppNF.of_qFree rfl fun ρ hp => ?_) fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
    · cases ρ with
      | cons v ρ =>
        cases ρ with
        | cons x ρ =>
          intro hV
          have hv := hp.2 v rfl
          have htr0 := hp.1.2
          obtain ⟨tr, qb, rq, cd⟩ := x
          have hsc := htr0.2.2.2.2.1
          cases qb
          · refine sat_trFull tr htr0 _ _ ?_ _ _ ?_ _ _ ?_ _
            · exact hV
            · exact hv.2.2.2.2
            · intro j
              exact ⟨tset_le _ hsc.1 _ j, (hsc.2 j).trans (Nat.le_succ _)⟩
          · refine sat_trFull tr htr0 _ _ ?_ _ _ ?_ _ _ ?_ _
            · exact hV
            · exact hv.2.2.2.2
            · intro j
              exact ⟨(hsc.1 j).trans (Nat.le_succ _), tset_le _ hsc.2 _ j⟩
    · cases ρ with
      | cons v ρ =>
        cases ρ with
        | cons x ρ =>
          obtain ⟨tr, qb, rq, cd⟩ := x
          exact fun _ => sat_trCand tr hp.1.2 cd

/-- **`stepKemFailSendAtomicC` advances the tracker shape** (under the output's `TrV1OK`). -/
theorem stepKemFailSend_shp [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) (q k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    {Pre : Env Γ → Prop} (trE : Expr KO Γ (kemTrackT ℓ Pt)) (qBE : Expr KO Γ .bool)
    (rqE : Expr KO Γ _root_.ReductionDsl.BV512)
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (stepKemFailSendAtomicC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) q (I := KI) trE qBE rqE)
      (fun _ y => TrV1OK y.2 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.2) := by
  unfold stepKemFailSendAtomicC stepKemFailSendC stepKemFailSendPairC
  refine KSuppNF.bind
    (Ra := fun _ (y : (Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)).denote) =>
      (TrV1OK y.1 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.1) ∧
        (TrV1OK y.2 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.2)) ?_ ?_
  · refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (kemTrackT ℓ Pt) _).denote) =>
        Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) x.1)
      (KSuppNF.ret (KESuppNF.pair htr (kET _) fun _ _ _ _ h _ => h)) ?_
    refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.ret (stepPostKemSend_shp hWin q k _ _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_))
    cases ρ with
    | cons c ρ =>
      cases ρ with
      | cons x ρ => exact hp.1.2
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    cases ρ with
    | cons p ρ =>
      obtain ⟨_, h1, h2⟩ := hp
      obtain ⟨⟨e, c, st, sb, sc, cd⟩, t2⟩ := p
      cases cd with
      | none => exact h1
      | some _ => exact h2

/-- **`sh'` half of `TrArmShp`**: `finishHaltedSendBodyC` maps a session tracker of shape
`kindSessHShp ℓ k` to one that, if `ShTrackWF ℓ`, has shape `kindSessHShp ℓ (k + 1)`. -/
theorem finishHaltedSendBody_shShp [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) (q k : ℕ)
    {Δctx : List (Ty (atomicSig ℓ Pt))} {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) (envHd ρ).2.2.1 ∧
      ShTrackWF ℓ (envHd ρ).2.2.1) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) y.2.2) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl) ?_ ?_
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    cases ρ with
    | cons x ρ =>
      exact fun _ => sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ (Nat.le_succ k))
        (hPre _ hp.1).1
  · refine KSuppNF.bind
      (Ra := fun _ (y : (Ty.prod Ty.bool (kemTrackT ℓ Pt)).denote) =>
        TrV1OK y.2 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.2)
      (stepKemFailSend_shp hWin q k _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
    · cases ρ with
      | cons v ρ =>
        cases ρ with
        | cons x ρ => exact (hPre _ hp.1).1.1
    · refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
      · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        cases ρ with
        | cons y ρ =>
          cases ρ with
          | cons v ρ =>
            cases ρ with
            | cons x ρ =>
              intro hwf
              have hs := (hPre _ hp.1.1.1).1
              exact ⟨hp.1.2 hwf.1, hs.2.1.trans (Nat.le_succ k), hs.2.2⟩
      · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        cases ρ with
        | cons y ρ =>
          cases ρ with
          | cons v ρ =>
            cases ρ with
            | cons x ρ =>
              intro hwf
              have hs := (hPre _ hp.1.1.1).1
              refine ⟨hp.1.2 hwf.1, Nat.succ_le_succ hs.2.1, fun e he => ?_⟩
              have hl := hwf.2 e he
              exact ⟨sat_bytes (sz := 2 * ℓ + 130000) (bt := 9 * (2 * ℓ + 130000) + 1) e.1 hl
                (by omega), trivial⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh
