/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindReach`, `GhostSnapWFW`, `drvTy`, `sessHTy` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`KindReachSem` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# `finishStart_sem`: semantic (non-size) facts for the `finishStartSpkHaltedClampedE` arm (#66 P3a)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.ReductionDsl (bits ghostJoinEval)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (ghostSnapWFW_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindReachSem)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq
  encode_privateKey_eq_bytesToKey32)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

/-! ## 1. List clamp & semantic `.ghostStateJoin` rule -/

theorem mem_take_snoc {α : Type} {K : ℕ} {xs : List α} {x y : α}
    (hy : y ∈ List.take K (xs ++ [x])) : y ∈ xs ∨ y = x := by
  simpa only [List.mem_append, List.mem_singleton] using List.mem_of_mem_take hy

private theorem length_flatMap_le_mul_fs {α β : Type} (c : ℕ) (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ c) → (xs.flatMap f).length ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have hl := length_flatMap_le_mul_fs c f l fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem ghostJoinEval_wfW_sem {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hep144 : epMax ≤ 2 ^ 144) (isB : Bool) (ver : BitVec 32)
    (locId : (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : BitVec 256) (prevCtr : BitVec 32) (pend : Bool) (ep : ℕ) (cEps : List ℕ)
    (sc? : Option (ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (rcs : List (ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pqSt : (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (hep : ep ≤ epMax) (hcEpsLen : cEps.length ≤ 5) (hcEps : ∀ e ∈ cEps, e ≤ epMax)
    (hmks : ∀ rc ∈ rcs, rc.2.2.length ≤ 2000) (hpq : pqSt.length ≤ 352000) :
    GhostSnapWFW epMax (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) := by
  set g := ghostJoinEval (ℓ := ℓ) (Pt := Pt)
    (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))
  have hSnap : _root_.Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.SnapWFProd g := by
    refine ⟨by dsimp only [g, ghostJoinEval]; rw [List.length_map]; exact List.length_take_le 5 rcs,
      fun rc hrc => ?_⟩
    rcases List.mem_map.1 hrc with ⟨⟨_, _, mks⟩, htake, rfl⟩
    refine ⟨by rw [List.length_map]; exact hmks _ (List.mem_of_mem_take htake), fun mk hmk => ?_⟩
    rcases List.mem_map.1 hmk with ⟨⟨_, _⟩, _, rfl⟩; simp [CryptoGames.HMAC.keyToBytes32]
  have hpqEnc : (BitCodec.encode g.session.pqRatchetState).length ≤ 9 * 352000 + 1 := by
    have h9 : (BitCodec.encode (α := List (BitVec 8)) pqSt).length = 9 * pqSt.length + 1 :=
      aEnc_bytes_length ℓ Pt 32 pqSt
    change (BitCodec.encode (α := List (BitVec 8)) pqSt).length ≤ _; omega
  have hbits144 : bits (2 ^ 144) ≤ 146 := by decide
  have hencLen : (BitCodec.encode g).length ≤ 2 ^ 25 := by
    have heq := congrArg List.length (encode_ghostState_eq g)
    have hver := encode_bv_length g.session.sessionVersion
    have hloc := encode_identityKey_len g.session.localIdentity
    have hrem : (BitCodec.encode g.session.remoteIdentity).length ≤ 257 := by
      cases g.session.remoteIdentity with
      | none => decide
      | some ik => change (true :: BitCodec.encode ik).length ≤ 257; simp [encode_identityKey_len]
    have hrk := encode_bv_length g.session.rootKey
    have hpc := encode_bv_length g.session.previousCounter
    have hsc : (BitCodec.encode g.session.senderChain).length ≤ 801 := by
      rcases g.session.senderChain with _ | ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
      · decide
      · change (true :: ((BitCodec.encode pub ++ BitCodec.encode priv) ++
          (BitCodec.encode ck ++ BitCodec.encode idx))).length ≤ 801
        have hpriv : (BitCodec.encode priv).length = 256 := by
          rw [← encode_privateKey_eq_bytesToKey32, encode_bv_length]
        simp only [List.length_cons, List.length_append, pk_len, hpriv, encode_bv_length]; omega
    have hdrop : ((g.session.receiverChains.drop 5).flatMap fun rc => true :: BitCodec.encode rc).length = 0 := by
      rw [List.drop_eq_nil_of_le hSnap.1]; rfl
    have hrcsFlat : ((g.session.receiverChains.take 5).flatMap fun rc => true :: BitCodec.encode rc).length ≤
        5 * 644548 := by
      have ht5 := List.length_take_le 5 g.session.receiverChains
      have hfl := length_flatMap_le_mul_fs 644548 (fun rc => true :: BitCodec.encode rc)
        (g.session.receiverChains.take 5) fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hSnap.2 rc (List.mem_of_mem_take hrc)
          rcases rc with ⟨srk, ck?, mks⟩; dsimp only at hmkL hmkS
          have hck : (BitCodec.encode ck?).length ≤ 290 := by
            rcases ck? with _ | ⟨k, i⟩
            · decide
            · change (true :: (BitCodec.encode k ++ BitCodec.encode i)).length ≤ 290
              simp only [List.length_cons, List.length_append, encode_bv_length]; omega
          have hmks' : (BitCodec.encode mks).length ≤ 2000 * 322 + 1 := by
            rw [encodeList_eq_flatMap]; simp only [List.length_append, List.length_singleton]
            have := length_flatMap_le_mul_fs 322 (fun mk => true :: BitCodec.encode mk) mks fun mk hmk => by
              have hs := hmkS mk hmk; rcases mk with ⟨sd, ctr⟩; dsimp only at hs
              change (true :: (BitCodec.encode sd ++ BitCodec.encode ctr)).length ≤ 322
              have hsd : (BitCodec.encode sd).length = 9 * sd.length + 1 := aEnc_bytes_length ℓ Pt 32 sd
              simp only [List.length_cons, List.length_append, hsd, hs, encode_bv_length]; omega
            omega
          change (true :: (BitCodec.encode srk ++ (BitCodec.encode ck? ++ BitCodec.encode mks))).length ≤ 644548
          simp only [List.length_cons, List.length_append, pk_len]; omega
      omega
    have hepB : (BitCodec.encode g.epoch).length ≤ 294 := by
      have := encode_nat_length_le ep; have := bits_mono (hep.trans hep144); change (BitCodec.encode ep).length ≤ _; omega
    have hcEpsB : (g.chainEpochs.flatMap fun e => true :: BitCodec.encode e).length ≤ 5 * 295 := by
      have := length_flatMap_le_mul_fs 295 (fun e : ℕ => true :: BitCodec.encode e) g.chainEpochs fun e he => by
        have := encode_nat_length_le e; have := bits_mono ((hcEps e he).trans hep144)
        simp only [List.length_cons]; omega
      have hceL : g.chainEpochs.length = cEps.length := rfl; omega
    simp only [List.length_append, List.length_cons, List.length_nil] at heq; omega
  exact ⟨hSnap, hep, hcEps, hcEpsLen, hencLen⟩

/-! ## 2. The two `initFixedSpkGsE` parties are `GhostSnapWFW epMax` -/

theorem initFixedSpkAlice_wfW {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt] (hep144 : epMax ≤ 2 ^ 144)
    (isB : Bool) (ver : BitVec 32) (locId : (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : BitVec 256) (prevCtr : BitVec 32) (pend : Bool)
    (sc? : Option (ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (srk : (ReductionDsl.PK (ℓ := ℓ) (Pt := Pt)).denote) (ck? : Option (BitVec 256 × BitVec 32))
    (pqSt : (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote) (hpq : pqSt.length ≤ 352000) :
    GhostSnapWFW epMax (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (0, ([0], (sc?,
        ([(srk, (ck?, []))], pqSt)))))))))))) :=
  ghostJoinEval_wfW_sem hep144 _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (by simp)
    (fun _ he => by rw [List.mem_singleton] at he; omega)
    (fun _ hrc => by rw [List.mem_singleton] at hrc; subst hrc; simp) hpq

theorem initFixedSpkBob_wfW {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt] (hep144 : epMax ≤ 2 ^ 144)
    (isB : Bool) (ver : BitVec 32) (locId : (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : BitVec 256) (prevCtr : BitVec 32) (pend : Bool)
    (sc? : Option (ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pqSt : (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote) (hpq : pqSt.length ≤ 352000) :
    GhostSnapWFW epMax (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (0, ([], (sc?, ([], pqSt)))))))))))) :=
  ghostJoinEval_wfW_sem hep144 _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (by simp)
    (fun _ he => nomatch he) (fun _ hrc => nomatch hrc) hpq

/-! ## 3. Semantic part of `KindReach` and its preservation across `finishStart` -/

section Sem

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

@[expose] def DrvSem (k n : ℕ) (d : (drvTy S ℓ Pt).denote) : Prop :=
  d.2.2.2.1.length ≤ n + 1 ∧ d.2.2.2.2.1.length ≤ n + 1 ∧
    ∀ x ∈ d.2.2.2.1, ∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW k gs.1.1 ∧ GhostSnapWFW k gs.1.2

@[expose] def SessSem (n : ℕ) (ss : List (sessHTy ℓ Pt).denote) : Prop :=
  ss.length ≤ n + 1 ∧
    ∀ sh ∈ ss, (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000

@[expose] def KindReachSemM (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  m ≤ qTot ∧ DrvSem (S := S) (ℓ := ℓ) (Pt := Pt) (qTot - m) nInst s.1 ∧
    SessSem (ℓ := ℓ) (Pt := Pt) nInst s.2

@[expose] def drvWithInsts (d : (drvTy S ℓ Pt).denote)
    (is : List (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy
      (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)).denote)
    (ms : List (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy
      (Pt := Pt) (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)).denote) :
    (drvTy S ℓ Pt).denote :=
  (d.1, (d.2.1, (d.2.2.1, (is, (ms, d.2.2.2.2.2)))))

omit [BitCodec Pt] in
theorem drvSem_mono {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) {d : (drvTy S ℓ Pt).denote}
    (h : DrvSem k₁ n d) : DrvSem k₂ n d :=
  ⟨h.1, h.2.1, fun x hx gs hgs =>
    ⟨ghostSnapWFW_mono hk (h.2.2 x hx gs hgs).1, ghostSnapWFW_mono hk (h.2.2 x hx gs hgs).2⟩⟩

theorem kindReachSem_iff_M {b : QueryBudget} {qStart qTot m : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote} :
    KindReachSem S ℓ b qStart qTot m s ↔ KindReachSemM S ℓ b qStart qTot m s :=
  ⟨fun ⟨hm, hgs, ⟨hI, hM, hS⟩, htr⟩ => ⟨hm, ⟨hI, hM, hgs⟩, ⟨hS, htr⟩⟩,
   fun ⟨hm, ⟨hI, hM, hgs⟩, ⟨hS, htr⟩⟩ => ⟨hm, hgs, ⟨hI, hM, hS⟩, htr⟩⟩

theorem finishStart_kindReachSem {b : QueryBudget} {qStart qTot m : ℕ} (hm : m < qTot)
    {d : (drvTy S ℓ Pt).denote} {ss : List (sessHTy ℓ Pt).denote}
    (h : KindReachSem S ℓ b qStart qTot (m + 1) (d, ss))
    (d' : (drvTy S ℓ Pt).denote) (ss' : List (sessHTy ℓ Pt).denote)
    (hd : d' = d ∨ ∃ x mt, d' = drvWithInsts d
        (List.take (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (d.2.2.2.1 ++ [x]))
        (List.take (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (d.2.2.2.2.1 ++ [mt])) ∧
      ∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW (qTot - m) gs.1.1 ∧ GhostSnapWFW (qTot - m) gs.1.2)
    (hs : ss' = ss ∨ ∃ sh : (sessHTy ℓ Pt).denote,
      ss' = List.take (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (ss ++ [sh]) ∧
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []) :
    KindReachSem S ℓ b qStart qTot m (d', ss') := by
  obtain ⟨-, hD, hS⟩ := kindReachSem_iff_M.1 h
  have hk : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  refine kindReachSem_iff_M.2 ⟨hm.le, ?_, ?_⟩
  · rcases hd with rfl | ⟨x, mt, rfl, hx⟩
    · exact drvSem_mono hk hD
    · refine ⟨List.length_take_le _ _, List.length_take_le _ _, fun y hy gs hgs => ?_⟩
      rcases mem_take_snoc hy with hy | rfl
      · exact ⟨ghostSnapWFW_mono hk (hD.2.2 y hy gs hgs).1, ghostSnapWFW_mono hk (hD.2.2 y hy gs hgs).2⟩
      · exact hx gs hgs
  · rcases hs with rfl | ⟨sh, rfl, hv1, hw⟩
    · exact hS
    · refine ⟨List.length_take_le _ _, fun y hy => ?_⟩
      rcases mem_take_snoc hy with hy | rfl
      · exact hS.2 y hy
      · exact ⟨hv1, fun _ he => by rw [hw] at he; cases he⟩

end Sem

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem
