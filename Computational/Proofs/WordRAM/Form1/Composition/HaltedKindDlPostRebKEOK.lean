/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `Sat`, `kindSessHShp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Deliver-arm tracker rebuild leaf (`HaltedKindDlPostRebKEOK`, #67 Dl)

Untrusted, proofs only. Shared frame types / shapes of `stepKemFailDeliverE` and the minimal-frame
`KEOK` of the tracker rebuild after a successful `spqrBraidRecv` at static budget `dlRebC ℓ`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostRebKEOK

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp Env Expr Ops Ty atomicSig atomicE2EOps atomicPureOps
  B U32 U64 BV256)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK kindSessHShp
  kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (fits_of_lt64)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK (PureBnd)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed
  embedE2EShape kemTrackT kemSentEntryT e2eEmbed trE_st trE_e trE_c pSet b64Take48ToB32E)

/-- Static work of the tracker rebuild after a successful braid receive. -/
@[expose] def dlRebC (ℓ : ℕ) : ℕ := 1600 * (2 * ℓ + 2 ^ 19)

/-- The `stepKemFailDeliverE` let-bound triple `(tr, (qB, j))`. -/
abbrev stepT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (kemTrackT ℓ Pt) (.prod .bool .nat)

/-- Payload of a successful braid receive. -/
abbrev recvSomeT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (.prod (U64 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt)))) (B (ℓ := ℓ) (Pt := Pt) 32)

/-- Sent-entry shape inside `(kindSessHShp ℓ k).1`. -/
@[expose] def entShpK (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (kemSentEntryT ℓ Pt) :=
  kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) k (k + 2 ^ 32) (kemSentEntryT ℓ Pt)

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem eval_pureE_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    (op : AtomicPureOp) (a : AE Γ ((atomicPureOps ℓ Pt).dom op)) (ρ : Env Γ) :
    ((EMB).pureE op a).eval ρ = (atomicPureOps ℓ Pt).eval op (a.eval ρ) := rfl

omit [DecidableEq Pt] [Zero Pt] in
private theorem pureBnd_b64Take48_eq0 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {suf : AE Γ (B (ℓ := ℓ) (Pt := Pt) 64)}
    (hsuf : PureBnd ℓ w Pt MP suf P 0)
    (hlen : ∀ ρ, P ρ → (suf.eval ρ).length ≤ 2 * ℓ + 233016) :
    PureBnd ℓ w Pt MP
      ((EMB).pureE (.bytesEq 32 32)
        (.pair (b64Take48ToB32E EMB suf) ((EMB).pureE (.bytesLit 32 [0#8]) .unit)))
      P (1600 * (ℓ / 16 + 7600)) := by
  have h96 : ∀ x, ((atomicPureOps ℓ Pt).eval .spqrAssembleMsg x).length ≤ 96 :=
    fun _ => List.length_take_le 96 _
  let argAsm : AE Γ ((atomicPureOps ℓ Pt).dom .spqrAssembleMsg) :=
    .pair ((EMB).pureE (.u64Lit 0#64) .unit) (.pair ((EMB).pureE (.u32Lit 0#32) .unit) suf)
  let asmE : AE Γ (B (ℓ := ℓ) (Pt := Pt) 32) := (EMB).pureE .spqrAssembleMsg argAsm
  have hAsm : PureBnd ℓ w Pt MP asmE P (1600 * (ℓ / 16 + 7350)) := by
    refine (PureBnd.atomicOp hWin (Bo := 1600 * (ℓ / 16 + 7330)) .spqrAssembleMsg argAsm
      (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) hsuf))
      (fun ρ _ => fits_of_lt64 hWin (by
        have h := h96 (argAsm.eval ρ)
        change (aEnc ℓ Pt (.bytes 32) ((atomicPureOps ℓ Pt).eval .spqrAssembleMsg (argAsm.eval ρ))).length < 2 ^ 64
        rw [aEnc_bytes_length]; omega))
      (fun ρ hP => by
        have hs := hlen ρ hP; have h := h96 (argAsm.eval ρ)
        simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, argAsm, Expr.eval] at h ⊢
        omega)
      (fun ρ hP => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
        have hs := hlen ρ hP; have h := h96 (argAsm.eval ρ)
        simp only [compSz, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.cost,
          argAsm, Expr.eval] at h ⊢
        omega))).mono (by omega)
  have hAsmLen : ∀ ρ, (asmE.eval ρ).length ≤ 96 := fun ρ => by
    dsimp only [asmE]; rw [eval_pureE_eq (MP := MP) .spqrAssembleMsg argAsm ρ]; exact h96 _
  have hDrop : PureBnd ℓ w Pt MP (b64Take48ToB32E EMB suf) P (1600 * (ℓ / 16 + 7420)) := by
    unfold b64Take48ToB32E
    have hb3 : _root_.ReductionDsl.bits 3 = 2 := by decide
    refine (PureBnd.atomicOp hWin (Bo := 1600 * 50) (.bytesDrop 32) (.pair (.nat 3) asmE)
      (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) hAsm)
      (fun ρ _ => fits_of_lt64 hWin (by
        have h := hAsmLen ρ
        dsimp only [Expr.eval]
        generalize (asmE.eval ρ) = out at h ⊢
        change (aEnc ℓ Pt (.bytes 32) (List.drop 3 out)).length < 2 ^ 64
        rw [aEnc_bytes_length, List.length_drop]; omega))
      (fun ρ _ => by
        have h := hAsmLen ρ
        dsimp only [Expr.eval]
        generalize (asmE.eval ρ) = out at h ⊢
        simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.eval,
          List.length_drop, hb3]
        omega)
      (fun ρ _ => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
        have h := hAsmLen ρ
        dsimp only [Expr.eval]
        generalize (asmE.eval ρ) = out at h ⊢
        simp only [compSz, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.cost,
          AtomicPureOp.eval, List.length_drop, PNat.val_ofNat, hb3]
        omega))).mono (by omega)
  refine (PureBnd.atomicOp hWin (Bo := 1600 * 70) (.bytesEq 32 32)
    (.pair (b64Take48ToB32E EMB suf) ((EMB).pureE (.bytesLit 32 [0#8]) .unit))
    (PureBnd.pair hDrop (PureBnd.ofStatic hWin _ rfl))
    (fun _ _ => trivial)
    (fun ρ _ => by
      have h1 : ((b64Take48ToB32E EMB suf).eval ρ).length ≤ 96 := by
        unfold b64Take48ToB32E
        rw [eval_pureE_eq (MP := MP) (.bytesDrop 32) (.pair (.nat 3) asmE) ρ]
        have h2 := hAsmLen ρ
        dsimp only [Expr.eval]
        generalize (asmE.eval ρ) = out at h2 ⊢
        change (List.drop 3 out).length ≤ 96
        rw [List.length_drop]; omega
      dsimp only [Expr.eval]
      generalize ((b64Take48ToB32E EMB suf).eval ρ) = out at h1 ⊢
      change (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (out, [0#8]) ≤ 2 ^ 40
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, List.length_singleton]
      omega)
    (fun ρ _ => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      have hw : 64 ≤ w := hWin.1
      dsimp only [Expr.eval]
      generalize ((b64Take48ToB32E EMB suf).eval ρ) = out
      change 1600 * (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) +
        1600 * compSz ℓ Pt w (.bytesEq 32 32) (out, [0#8]) ≤ 1600 * 70
      have hdiv : min out.length ([0#8] : List (BitVec 8)).length / w = 0 :=
        Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.min_le_right _ _) (by change 1 < w; omega))
      simp only [compSz, AtomicPureOp.cost, PNat.val_ofNat, hdiv]
      omega))).mono (by simp only [PNat.val_ofNat, List.length_singleton]; omega)

/-- Minimal-frame tracker rebuild. -/
theorem reb_min_keok (k : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hℓ : ℓ < 10 ^ 6) :
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt])
      (fun ρ => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1
          (envHd (envTl (envTl ρ))).1 ∧
        Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) (envHd (envTl ρ)))
      (let newV1 := Expr.snd .v0
       let mEp2 := Expr.fst (.fst .v1)
       let mSuf2 := b64Take48ToB32E EMB (.snd (.fst .v1))
       let tr2 := Expr.fst .v2
       let q2 := Expr.fst (.snd .v2)
       let e2 := trE_e tr2
       let c2 := trE_c tr2
       let v1Pair' := pSet (trE_st tr2) q2 newV1
       let rest2 := Expr.snd (.snd (.snd tr2))
       let eNext := (EMB).pureE .u64Add (.pair e2 ((EMB).pureE (.u64Lit 1#64) .unit))
       let isNoneNext := Expr.and
         ((EMB).pureE .u64Eq (.pair mEp2 eNext))
         ((EMB).pureE (.bytesEq 32 32) (.pair mSuf2 ((EMB).pureE (.bytesLit 32 [0#8]) .unit)))
       let isBoth := Expr.caseSum c2 (.bool false) (.caseSum .v0 (.bool false) (.bool true))
       let advance := Expr.and isNoneNext isBoth
       (.pair (.ite advance eNext e2)
         (.pair (.ite advance (.inl .unit) c2) (.pair v1Pair' rest2)) :
         AE [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] (kemTrackT ℓ Pt)))
      (fun _ _ => True) (dlRebC ℓ) := by
  have _ := hPt; have _ : Nonempty (Decidable ((0 : Pt) = (0 : Pt))) := ⟨inferInstance⟩
  refine PureBnd.toKEOK_post ?hpb (fun _ _ => trivial)
  case hpb =>
    have hEq0 : PureBnd ℓ w Pt MP
        ((EMB).pureE (.bytesEq 32 32)
          (.pair (b64Take48ToB32E EMB (.snd (.fst .v1))) ((EMB).pureE (.bytesLit 32 [0#8]) .unit)))
        (fun ρ : Env [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] =>
          Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd (envTl (envTl ρ))).1 ∧
          Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) (envHd (envTl ρ)))
        (1600 * (ℓ / 16 + 7600)) :=
      pureBnd_b64Take48_eq0 hWin hℓ (PureBnd.ofStatic hWin _ rfl) fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨ent, _ | ⟨_, _⟩⟩⟩
        have hbits : (aEnc ℓ Pt (.bytes 64) ent.1.2).length ≤ 18 * ℓ + 2 ^ 21 := h.2.1.2.2
        have h9 := aEnc_bytes_length ℓ Pt 64 ent.1.2
        change ent.1.2.length ≤ 2 * ℓ + 233016; omega
    refine (PureBnd.pair
      (PureBnd.ite
        (PureBnd.and (PureBnd.and (PureBnd.ofStatic hWin _ rfl) hEq0) (PureBnd.ofStatic hWin _ rfl))
        (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl))
      (PureBnd.pair
        (PureBnd.ite
          (PureBnd.and (PureBnd.and (PureBnd.ofStatic hWin _ rfl) hEq0) (PureBnd.ofStatic hWin _ rfl))
          (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl))
        (PureBnd.ofStatic hWin _ rfl))).mono (by unfold dlRebC; omega)

end Leaves

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostRebKEOK
