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

Untrusted, proofs only (`Computational/Proofs/`). Track B of the generic-`KindOK` route: this file
holds only the *semantic* sub-lemmas of the `FinishStartCert` arm. All size/fits/cost facts come
from GENERIC-KOK's Track A walker.

The arm (`HaltedStartSessionSim.finishStartSpkHaltedClampedE`, with `b := onlineClampedBudget b`)
* snocs one `e2eModelInstTy` entry onto `insts` and one entry onto `instMeta`, both via
  `listSnocE nInst = appendL (nInst + 1)`, i.e. `take (nInst + 1) (xs ++ [x])`;
* the new entry's game state comes from `initFixedSpkGsE`, whose two `GhostStT` parties are
  `.ghostStateJoin` of parts with epoch `0`, chain epochs `[0]`/`[]`, `≤ 1` receiver chain with an
  empty message-key list, and `pqRatchetState := ` the `.spqrV1InitOp` answer;
* optionally snocs one tracker `initKemFailSessionTrackE2EE` onto the session list via
  `snocAtomicE nInst = appendL (nInst + 1)`. That tracker has V1 states taken from the
  `.spqrNegotiateInit` answer (or `[]`) and an empty `honestWires` list.

Here `nInst = min qStart (min (min b.q_on b.q_total) S.N_send_tot)` is literally `KindReach`'s
`nInst` (`onlineClampedBudget_q_total`).

The section names the semantic part of `KindReach` (`DrvSem`, `SessSem`, `KindReachSemM`) and
proves the following:
* `ghostJoinEval_wfW_sem`: `GhostSnapWFW epMax` of a `.ghostStateJoin` result from purely
  semantic part facts (epoch counters, chain epochs, receiver-chain/message-key list lengths,
  `pqRatchetState` byte length);
* `initFixedSpk{Alice,Bob}_wfW`: these hold for every `epMax` on the `initFixedSpkGsE` parts, for
  *any* tabled answers, given only the `.spqrV1InitOp` answer byte cap;
* the clamp lemmas `take_snoc_length_le` and `mem_take_snoc`;
* `drvSem_snoc` / `sessSem_snoc`: preservation across the finishStart snocs;
* `finishStart_sem_post`: `KindReachSemM (m + 1) s` (with `m < qTot`) and the arm's output form
  give `KindReachSemM m s'`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes)
open _root_.ReductionDsl (atomicSig bits ghostJoinEval ghostPartsT)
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

/-! ## 1. List clamp (`appendL (nInst + 1)` snoc) -/

theorem take_snoc_length_le {α : Type} (K : ℕ) (xs : List α) (x : α) :
    (List.take K (xs ++ [x])).length ≤ K :=
  List.length_take_le K _

theorem mem_take_snoc {α : Type} {K : ℕ} {xs : List α} {x y : α}
    (hy : y ∈ List.take K (xs ++ [x])) : y ∈ xs ∨ y = x := by
  have h := List.mem_of_mem_take hy
  rw [List.mem_append, List.mem_singleton] at h
  exact h

/-- Length clamp in `KindReach` shape form: `≤ min (n + 1) k` before ⇒ `≤ min (n + 1) (k + 1)`
after the `take (n + 1)` snoc. -/
theorem take_snoc_length_le_min {α : Type} {n k : ℕ} {xs : List α} (x : α)
    (h : xs.length ≤ min (n + 1) k) :
    (List.take (n + 1) (xs ++ [x])).length ≤ min (n + 1) (k + 1) := by
  rw [List.length_take, List.length_append, List.length_singleton]
  omega

/-! ## 2. `GhostSnapWFW` of a `.ghostStateJoin` result from semantic part facts -/

private theorem length_flatMap_le_mul_fs {α β : Type} (c : ℕ) (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ c) → (xs.flatMap f).length ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := length_flatMap_le_mul_fs c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- **Semantic `.ghostStateJoin` rule.** `GhostSnapWFW epMax (ghostJoinEval p)` follows from:
epoch `≤ epMax`; `≤ 5` chain epochs, each `≤ epMax`; every receiver chain has `≤ 2000` message
keys; and `pqRatchetState` has `≤ 352000` bytes. The fixed-width fields (keys, `U32`s) need no
hypothesis. Mirrors `SpkSessOKLib.ghostJoinEval_wfW_and_fits` without the `Sat` shape premise. -/
theorem ghostJoinEval_wfW_sem {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt] (hep144 : epMax ≤ 2 ^ 144)
    (isB : Bool) (ver : BitVec 32) (locId : (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : BitVec 256) (prevCtr : BitVec 32) (pend : Bool) (ep : ℕ) (cEps : List ℕ)
    (sc? : Option (ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (rcs : List (ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pqSt : (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (hep : ep ≤ epMax) (hcEpsLen : cEps.length ≤ 5) (hcEps : ∀ e ∈ cEps, e ≤ epMax)
    (hmks : ∀ rc ∈ rcs, rc.2.2.length ≤ 2000) (hpq : pqSt.length ≤ 352000) :
    GhostSnapWFW epMax (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) := by
  have hSnap : _root_.Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.SnapWFProd
      (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
        (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) := by
    refine ⟨by dsimp only [ghostJoinEval]; rw [List.length_map]; exact List.length_take_le 5 rcs, ?_⟩
    intro rc hrc
    dsimp only [ghostJoinEval] at hrc
    rw [List.mem_map] at hrc
    obtain ⟨⟨srk, ck?, mks⟩, htake, rfl⟩ := hrc
    have hmem : (srk, (ck?, mks)) ∈ rcs := List.mem_of_mem_take htake
    have hmkLen := hmks _ hmem
    refine ⟨by rw [List.length_map]; exact hmkLen, ?_⟩
    intro mk hmk
    rw [List.mem_map] at hmk
    obtain ⟨⟨sd, ctr⟩, _, rfl⟩ := hmk
    simp [CryptoGames.HMAC.keyToBytes32]
  set g := ghostJoinEval (ℓ := ℓ) (Pt := Pt)
    (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))
  have hpqEnc : (BitCodec.encode g.session.pqRatchetState).length ≤ 9 * 352000 + 1 := by
    have h9 : (BitCodec.encode (α := List (BitVec 8)) pqSt).length = 9 * pqSt.length + 1 :=
      aEnc_bytes_length ℓ Pt 32 pqSt
    change (BitCodec.encode (α := List (BitVec 8)) pqSt).length ≤ 9 * 352000 + 1
    omega
  have hbits144 : bits (2 ^ 144) ≤ 146 := by decide
  have hencLen : (BitCodec.encode g).length ≤ 2 ^ 25 := by
    have heq := congrArg List.length (encode_ghostState_eq g)
    have hver : (BitCodec.encode g.session.sessionVersion).length = 32 := encode_bv_length _
    have hloc : (BitCodec.encode g.session.localIdentity).length = 256 := encode_identityKey_len _
    have hrem : (BitCodec.encode g.session.remoteIdentity).length ≤ 257 := by
      cases g.session.remoteIdentity with
      | none => decide
      | some ik => change (true :: BitCodec.encode ik).length ≤ 257; simp [encode_identityKey_len]
    have hrk : (BitCodec.encode g.session.rootKey).length = 256 := encode_bv_length _
    have hpc : (BitCodec.encode g.session.previousCounter).length = 32 := encode_bv_length _
    have hsc : (BitCodec.encode g.session.senderChain).length ≤ 801 := by
      cases g.session.senderChain with
      | none => decide
      | some sc =>
          rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
          change (true :: ((BitCodec.encode pub ++ BitCodec.encode priv) ++
            (BitCodec.encode ck ++ BitCodec.encode idx))).length ≤ 801
          have hpriv : (BitCodec.encode priv).length = 256 := by
            rw [← encode_privateKey_eq_bytesToKey32, encode_bv_length]
          simp only [List.length_cons, List.length_append, pk_len, hpriv, encode_bv_length]
          omega
    have hdrop : ((g.session.receiverChains.drop 5).flatMap fun rc =>
        true :: BitCodec.encode rc).length = 0 := by
      have h5 : g.session.receiverChains.length ≤ 5 := hSnap.1
      rw [List.drop_eq_nil_of_le h5]; rfl
    have hrcsFlat : (((g.session.receiverChains.take 5).flatMap fun rc =>
        true :: BitCodec.encode rc)).length ≤ 5 * (1 + 256 + 290 + (2000 * 322 + 1)) := by
      have ht5 : (g.session.receiverChains.take 5).length ≤ 5 := List.length_take_le 5 _
      have hfl := length_flatMap_le_mul_fs 644548 (fun rc => true :: BitCodec.encode rc)
        (g.session.receiverChains.take 5) (fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hSnap.2 rc (List.mem_of_mem_take hrc)
          rcases rc with ⟨srk, ck?, mks⟩
          dsimp only at hmkL hmkS
          have hck : (BitCodec.encode ck?).length ≤ 290 := by
            cases ck? with
            | none => decide
            | some ck =>
                rcases ck with ⟨k, i⟩
                change (true :: (BitCodec.encode k ++ BitCodec.encode i)).length ≤ 290
                simp only [List.length_cons, List.length_append, encode_bv_length]; omega
          have hmks' : (BitCodec.encode mks).length ≤ 2000 * 322 + 1 := by
            rw [encodeList_eq_flatMap]
            simp only [List.length_append, List.length_singleton]
            have hfl2 := length_flatMap_le_mul_fs 322 (fun mk => true :: BitCodec.encode mk) mks
              (fun mk hmk => by
                have hs := hmkS mk hmk
                rcases mk with ⟨sd, ctr⟩
                dsimp only at hs
                change (true :: (BitCodec.encode sd ++ BitCodec.encode ctr)).length ≤ 322
                have hsd : (BitCodec.encode sd).length = 9 * sd.length + 1 :=
                  aEnc_bytes_length ℓ Pt 32 sd
                simp only [List.length_cons, List.length_append, hsd, hs, encode_bv_length]; omega)
            omega
          change (true :: (BitCodec.encode srk ++ (BitCodec.encode ck? ++ BitCodec.encode mks))).length
            ≤ 644548
          simp only [List.length_cons, List.length_append, pk_len]; omega)
      omega
    have hepB : (BitCodec.encode g.epoch).length ≤ 2 * 146 + 2 := by
      have hgep : g.epoch = ep := rfl
      rw [hgep]
      have h1 := encode_nat_length_le ep
      have h2 := bits_mono (hep.trans hep144)
      omega
    have hcEpsB : ((g.chainEpochs.flatMap fun e => true :: BitCodec.encode e)).length ≤
        5 * 295 := by
      have hfl := length_flatMap_le_mul_fs 295 (fun e : ℕ => true :: BitCodec.encode e)
        g.chainEpochs (fun e he => by
          have h1 := encode_nat_length_le e
          have h2 := bits_mono ((hcEps e he).trans hep144)
          simp only [List.length_cons]; omega)
      have hceL : g.chainEpochs.length = cEps.length := rfl
      omega
    simp only [List.length_append, List.length_cons, List.length_nil] at heq
    omega
  exact ⟨hSnap, hep, hcEps, hcEpsLen, hencLen⟩

/-! ## 3. The two `initFixedSpkGsE` parties are `GhostSnapWFW epMax` for every `epMax` -/

/-- Alice's `initFixedSpkAliceE` join parts, in both `sessionRootCreateChain` arms: epoch `0`,
chain epochs `[0]`, one receiver chain with no message keys, and `pqRatchetState` the
`.spqrV1InitOp` answer. All other fields are arbitrary (tabled answers). -/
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
    (fun e he => by rw [List.mem_singleton] at he; omega)
    (fun rc hrc => by rw [List.mem_singleton] at hrc; subst hrc; simp) hpq

/-- Bob's `initFixedSpkBobE` join parts: epoch `0`, no chain epochs, no receiver chains, and
`pqRatchetState` the `.spqrV1InitOp` answer. -/
theorem initFixedSpkBob_wfW {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt] (hep144 : epMax ≤ 2 ^ 144)
    (isB : Bool) (ver : BitVec 32) (locId : (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : BitVec 256) (prevCtr : BitVec 32) (pend : Bool)
    (sc? : Option (ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pqSt : (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote) (hpq : pqSt.length ≤ 352000) :
    GhostSnapWFW epMax (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (0, ([], (sc?, ([], pqSt)))))))))))) :=
  ghostJoinEval_wfW_sem hep144 _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (by simp)
    (fun e he => by simp at he) (fun rc hrc => by simp at hrc) hpq

/-- Byte cap from a bit cap under `aEnc` byte encoding (`9 * len + 1` bits): an answer of
`≤ 2 ^ 20` encoded bits (`e2eOpGuardCap`) has `≤ 2 ^ 17` bytes, and in particular `≤ 352000`. -/
theorem bytes_len_le_of_enc_le {len : ℕ} (h : 9 * len + 1 ≤ 2 ^ 20) : len ≤ 2 ^ 17 := by
  omega

theorem bytes_len_le_352000_of_enc_le {len : ℕ} (h : 9 * len + 1 ≤ 2 ^ 20) : len ≤ 352000 := by
  omega

/-- V1 state picked by `initV1BraidStE2EE` from the `.spqrNegotiateInit` answer's `.snd`. -/
theorem v1Pick_len_le {o : Option (Option Bytes)} {cap : ℕ}
    (h : ∀ b, o = some (some b) → b.length ≤ cap) :
    (match o with
      | some (some b) => b
      | _ => ([] : Bytes)).length ≤ cap := by
  rcases o with _ | _ | b
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact h b rfl

/-! ## 4. Semantic part of `KindReach` and its preservation across the finishStart arm -/

section Sem

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Semantic driver-state facts at step budget `k`: `insts` and `instMeta` lengths `≤ n + 1` (the
`appendL (n + 1)` clamp), and every active instance game state has `GhostSnapWFW k` on both
parties. -/
@[expose] def DrvSem (k n : ℕ) (d : (drvTy S ℓ Pt).denote) : Prop :=
  d.2.2.2.1.length ≤ n + 1 ∧ d.2.2.2.2.1.length ≤ n + 1 ∧
    ∀ x ∈ d.2.2.2.1, ∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW k gs.1.1 ∧ GhostSnapWFW k gs.1.2

/-- Semantic session-list facts: length `≤ n + 1` (clamp); `KindReach` clause 5 (V1 bytes
`≤ 2 ^ 17` on both parties, `honestWires` bytes `≤ 2 * ℓ + 130000`). -/
@[expose] def SessSem (n : ℕ) (ss : List (sessHTy ℓ Pt).denote) : Prop :=
  ss.length ≤ n + 1 ∧
    ∀ sh ∈ ss, (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000

/-- `KindReachSem` regrouped as `m ≤ qTot`, `DrvSem (qTot - m)` and `SessSem` at `KindReach`'s
`nInst` (`kindReachSem_iff_M`). -/
@[expose] def KindReachSemM (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  m ≤ qTot ∧ DrvSem (S := S) (ℓ := ℓ) (Pt := Pt) (qTot - m) nInst s.1 ∧
    SessSem (ℓ := ℓ) (Pt := Pt) nInst s.2

/-- `drvSetInstsAndMetaE` on the denotation: replace `insts` and `instMeta`. -/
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

omit [BitCodec Pt] in
/-- **finishStart driver snoc.** `DrvSem k n d`, `k ≤ k'`, and a new instance whose game state
(if any) is `GhostSnapWFW k'` on both parties give `DrvSem k' n` after the clamped snoc on both
`insts` and `instMeta`. -/
theorem drvSem_snoc {k k' n : ℕ} (hk : k ≤ k') {d : (drvTy S ℓ Pt).denote}
    (h : DrvSem k n d) (x) (mt)
    (hx : ∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW k' gs.1.1 ∧ GhostSnapWFW k' gs.1.2) :
    DrvSem k' n (drvWithInsts d (List.take (n + 1) (d.2.2.2.1 ++ [x]))
      (List.take (n + 1) (d.2.2.2.2.1 ++ [mt]))) := by
  refine ⟨List.length_take_le _ _, List.length_take_le _ _, ?_⟩
  intro y hy gs hgs
  rcases mem_take_snoc hy with hy | rfl
  · exact ⟨ghostSnapWFW_mono hk (h.2.2 y hy gs hgs).1, ghostSnapWFW_mono hk (h.2.2 y hy gs hgs).2⟩
  · exact hx gs hgs

omit [BitCodec Pt] in
theorem sessSem_snoc {n : ℕ} {ss : List (sessHTy ℓ Pt).denote} (h : SessSem n ss)
    (sh : (sessHTy ℓ Pt).denote)
    (hv1 : sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) (hw : sh.2 = []) :
    SessSem n (List.take (n + 1) (ss ++ [sh])) := by
  refine ⟨List.length_take_le _ _, ?_⟩
  intro y hy
  rcases mem_take_snoc hy with hy | rfl
  · exact h.2 y hy
  · exact ⟨hv1, fun e he => by rw [hw] at he; cases he⟩

theorem kindReachSemM_step_noop {b : QueryBudget} {qStart qTot m₁ m₂ : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReachSemM S ℓ b qStart qTot m₁ s) (hm : m₂ ≤ m₁) :
    KindReachSemM S ℓ b qStart qTot m₂ s :=
  ⟨hm.trans h.1, drvSem_mono (Nat.sub_le_sub_left hm qTot) h.2.1, h.2.2⟩

/-- **`finishStart_sem` post (state level).** From `KindReachSemM (m + 1) (d, ss)` with
`m < qTot`, every output form of `finishStartSpkHaltedClampedE` satisfies `KindReachSemM m`:
* the driver is either unchanged (guard or slot failure) or the clamped `insts`/`instMeta` snoc
  of an instance whose game state (if any) is `GhostSnapWFW (qTot - m)` on both parties
  (`initFixedSpk{Alice,Bob}_wfW` give this for any budget);
* the session list is either unchanged or the clamped snoc of a tracker with V1 bytes
  `≤ 2 ^ 17` and no wires. -/
theorem finishStart_sem_post {b : QueryBudget} {qStart qTot m : ℕ} (hm : m < qTot)
    {d : (drvTy S ℓ Pt).denote} {ss : List (sessHTy ℓ Pt).denote}
    (h : KindReachSemM S ℓ b qStart qTot (m + 1) (d, ss))
    (d' : (drvTy S ℓ Pt).denote) (ss' : List (sessHTy ℓ Pt).denote)
    (hd : d' = d ∨ ∃ x mt, d' = drvWithInsts d
        (List.take (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (d.2.2.2.1 ++ [x]))
        (List.take (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (d.2.2.2.2.1 ++ [mt])) ∧
      ∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW (qTot - m) gs.1.1 ∧ GhostSnapWFW (qTot - m) gs.1.2)
    (hs : ss' = ss ∨ ∃ sh : (sessHTy ℓ Pt).denote,
      ss' = List.take (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (ss ++ [sh]) ∧
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []) :
    KindReachSemM S ℓ b qStart qTot m (d', ss') := by
  obtain ⟨-, hD, hS⟩ := h
  have hk : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  refine ⟨hm.le, ?_, ?_⟩
  · rcases hd with rfl | ⟨x, mt, rfl, hx⟩
    · exact drvSem_mono hk hD
    · exact drvSem_snoc hk hD x mt hx
  · rcases hs with rfl | ⟨sh, rfl, hv1, hw⟩
    · exact hS
    · exact sessSem_snoc hS sh hv1 hw

/-- `KindReachSem` (from `HaltedKindReachSplit`) is the regrouped `KindReachSemM`. -/
theorem kindReachSem_iff_M {b : QueryBudget} {qStart qTot m : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote} :
    KindReachSem S ℓ b qStart qTot m s ↔ KindReachSemM S ℓ b qStart qTot m s := by
  constructor
  · rintro ⟨hm, hgs, ⟨hI, hM, hS⟩, htr⟩
    exact ⟨hm, ⟨hI, hM, hgs⟩, ⟨hS, htr⟩⟩
  · rintro ⟨hm, ⟨hI, hM, hgs⟩, ⟨hS, htr⟩⟩
    exact ⟨hm, hgs, ⟨hI, hM, hS⟩, htr⟩

/-- **`finishStart_sem` post on `KindReachSem`.** `finishStart_sem_post` stated on the shared
semantic part `HaltedKindReachSplit.KindReachSem`. -/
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
    KindReachSem S ℓ b qStart qTot m (d', ss') :=
  kindReachSem_iff_M.2 (finishStart_sem_post hm (kindReachSem_iff_M.1 h) d' ss' hd hs)

end Sem

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem
