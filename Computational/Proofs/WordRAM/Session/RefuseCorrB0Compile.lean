/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import linkRegs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.PmOmega
import Computational.Proofs.WordRAM.Link.NativeRelocCap
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import specHonest, restrictHonest
import Computational.Proofs.WordRAM.Session.AutoSessRestRam

/-!
# Standalone Native Word-RAM Compiler for `RefuseB0.refuseCorrB0` (`RefuseCorrB0Compile`)

**Not trusted** (`0` `ReductionDsl` imports). Compiles the early-Bob-corruption refusal wrapper
`RefuseB0.refuseCorrB0` (`ComposedNative.lean`) directly to a macro-free (`RAMMacros.none`)
`OracleRAMTransducer` on `advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()` (parametric in any
primitive oracle `Prim : OracleSpec ιP`):

* Why standalone native compilation is required: in `SessLay`, `aFrame .ghostSt = none`
  (`GhostState Bytes` is not DSL-heap-deserializable), while `refuseCorrB0` never inspects the
  `GhostState Bytes` payload of `.corr` answers — it either refuses `.corr .B` locally (`[false]`,
  `0` queries) when `epoch .B = 0 ∨ epoch .A < 10`, or forwards `.corr P` untouched.
* Tracks `(epoch .A, epoch .B, idx .A, idx .B)` in persistent registers and `trans` as an
  append-only table of `≤ q` records `(alive, sender, ep, idx, cBitLen, cWordPtr)` with packed
  canonical `BitCodec.encode c` blobs (`LawfulBitCodec Bytes`), implementing `onSend` (prepend),
  `onDeliver` (`find?` via reverse scan), and `onAccept` (`filter` via `alive := 0`) with zero
  list shifting and unconditional fault-freedom along all `ShortAnsAt` paths.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile

open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_natToBits lawfulBitCodec_bitVec
  lawfulBitCodec_bool lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_option
  lawfulBitCodec_prod lawfulBitCodec_sum lawfulBitCodec_vector)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt
  and_two_pow_div bitsToNat_append_single exec_bin exec_branch_eq_true exec_branch_lt_true
  exec_const exec_jump packBits_getElem packBits_length packBits_nil
  ramRunHaltsAt_of_supportAnsAt streamAppendCode streamAppendCode_exec streamAppendCode_length
  supportAnsAt_subset_support tailBits tailBits_length tailBits_nil tail_word_lt
  tail_word_writeWords unpackWords_congr unpackWords_getElem unpackWords_length unpackWords_zero
  wordsFor_gt_div_of_lt wordsFor_le_self wordsFor_mono writeWords_cons writeWords_in writeWords_nil
  writeWords_out writeWords_packBits_snoc)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt natFieldBits_le_of_lt_pow
  natToBits_length_le ramExec ramExec_det_halt ramExec_step ramRunPhase_eq_ramExec
  ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (narrowHonest restrictHonest
  simulateQ_narrowHonest specHonest unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Session.AutoSessRestRam (blkNoStore blkWritesReg instrIsStore
  instrWritesReg ramExec_runSeg_at ramExec_straight_at runSeg runSegSafe runSeg_mem_of_no_store
  runSeg_regs_of_not_written runStraightData runStraightSafe runStraightTouched)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator
  PrivateKey PublicKey ReceiverChain SenderChain SessionState)
open _root_.CryptoGames.SM (MakesAtMostQueries Pos RecvResult challQuery corrQuery deliverQuery
  injectQuery transmitQuery)
open _root_.CryptoVerification.E2E (Bytes)
open _root_.CryptoVerification.E2E.RAM (SessG advWire gameOf)
open _root_.CryptoVerification.E2E.RefuseB0 (RefuseState refuseChall refuseCorr refuseCorrB0
  refuseCorrB0Impl refuseDeliver refuseInject refuseTransmit)
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer
  OracleRangeCodec RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt TransducerWireSpec WireCodec
  ansBudgetSum bitsToNat evalRAMPhase natFieldBits natToBits nativeGameCodec nativeGameCodecR
  nativeWire packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits
  ramRunHaltsAt ramRunWithin ramStep ramStepWithin restrictAnsAt runRAMHandleLoop specAnsAt
  stepFuel supportAnsAt unifBridge unpackWords wordsFor writeWords)
open OracleComp (isQueryBoundP_query_bind_iff)

/-! ## §1. Pure `BitCodec`, `Party.sendsIn`, and `RefuseState` table representation lemmas -/

section PureLemmas

theorem lawful_bytes : LawfulBitCodec Bytes :=
  lawfulBitCodec_list (lawfulBitCodec_bitVec 8)

theorem encode_bytes_inj {c₁ c₂ : Bytes} :
    BitCodec.encode c₁ = BitCodec.encode c₂ ↔ c₁ = c₂ := by
  refine ⟨fun h => ?_, congrArg BitCodec.encode⟩
  have h1 := lawful_bytes c₁ []
  have h2 := lawful_bytes c₂ []
  rw [List.append_nil] at h1 h2
  rw [h, h2] at h1
  exact Prod.mk.inj (Option.some.inj h1) |>.1.symm

theorem packBits_eq_iff {w : ℕ} (hw : 0 < w) {bs₁ bs₂ : List Bool}
    (hlen : bs₁.length = bs₂.length) :
    packBits w bs₁ = packBits w bs₂ ↔ bs₁ = bs₂ := by
  refine ⟨fun hp => ?_, congrArg (packBits w)⟩
  have u1 := unpackWords_writeWords_packBits hw (fun _ => 0) 0 bs₁
  have u2 := unpackWords_writeWords_packBits hw (fun _ => 0) 0 bs₂
  rw [hp, hlen, u2] at u1
  exact u1.symm

/-- Unified parity formula for `P.sendsIn (ep + 1)`: `A` (`pBit = 0`) sends when `ep % 2 = 0`,
`B` (`pBit = 1`) sends when `ep % 2 = 1`. -/
@[expose] def partyBit : Party → ℕ
  | .A => 0
  | .B => 1

@[expose] def partyOfBit (b : ℕ) : Party :=
  if b = 0 then .A else .B

@[simp] theorem partyOfBit_partyBit (P : Party) : partyOfBit (partyBit P) = P := by
  cases P <;> rfl

theorem partyBit_lt_two (P : Party) : partyBit P < 2 := by
  cases P <;> decide

theorem partyBit_other (P : Party) : partyBit P.other = 1 - partyBit P := by
  cases P <;> rfl

theorem sendsIn_succ_eq (P : Party) (ep : ℕ) :
    P.sendsIn (ep + 1) = decide (ep % 2 = partyBit P) := by
  cases P with
  | A =>
      simp only [Party.sendsIn, partyBit]
      by_cases h : ep % 2 = 0
      · simp [h, show (ep + 1) % 2 = 1 by pm_omega]
      · simp [h, show (ep + 1) % 2 = 0 by pm_omega]
  | B =>
      simp only [Party.sendsIn, partyBit]
      by_cases h : ep % 2 = 1
      · simp [h, show (ep + 1) % 2 = 0 by pm_omega]
      · simp [h, show (ep + 1) % 2 = 1 by pm_omega]

theorem encode_party_eq (P : Party) : BitCodec.encode P = [P == .B] := by
  cases P <;> rfl

theorem encode_sess_corr {ℓ : ℕ} (P : Party) :
    BitCodec.encode (Sum.inr P : (SessG ℓ).Domain) = [true, P == .B] := by
  cases P <;> rfl

theorem encode_sess_inject {ℓ : ℕ} (P : Party) (c : Bytes) :
    BitCodec.encode (Sum.inl (.inr (P, c)) : (SessG ℓ).Domain) =
      [false, true, P == .B] ++ BitCodec.encode c := by
  cases P <;> rfl

theorem encode_sess_deliver {ℓ : ℕ} (P : Party) (c : Bytes) :
    BitCodec.encode (Sum.inl (.inl (.inr (P, c))) : (SessG ℓ).Domain) =
      [false, false, true, P == .B] ++ BitCodec.encode c := by
  cases P <;> rfl

theorem encode_sess_chall {ℓ : ℕ} (P : Party) (m₀ m₁ : Plain ℓ) (r : Option (BitVec 512)) :
    BitCodec.encode (Sum.inl (.inl (.inl (.inr (P, m₀, m₁, r)))) : (SessG ℓ).Domain) =
      [false, false, false, true, P == .B] ++ BitCodec.encode (m₀, m₁, r) := by
  cases P <;> rfl

theorem encode_sess_transmit {ℓ : ℕ} (P : Party) (m : Plain ℓ) (r : Option (BitVec 512)) :
    BitCodec.encode (Sum.inl (.inl (.inl (.inl (P, m, r)))) : (SessG ℓ).Domain) =
      [false, false, false, false, P == .B] ++ BitCodec.encode (m, r) := by
  cases P <;> rfl

/-- Logical append-only table entry `(alive, pos, c)` mirroring `RefuseState.trans`. -/
structure TransRec where
  alive : Bool
  pos : Pos
  ct : Bytes

/-- Convert append-only table `es` (oldest first, newest at end) into `RefuseState.trans`
(newest first). -/
@[expose] def recsToTrans : List TransRec → List (Pos × Bytes)
  | [] => []
  | e :: rest => recsToTrans rest ++ if e.alive then [(e.pos, e.ct)] else []

theorem recsToTrans_append_live (es : List TransRec) (pos : Pos) (c : Bytes) :
    recsToTrans (es ++ [⟨true, pos, c⟩]) = (pos, c) :: recsToTrans es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.cons_append, recsToTrans, ih, List.cons_append]

theorem recsToTrans_killPos (es : List TransRec) (pos : Pos) :
    recsToTrans (es.map fun e => { e with alive := e.alive && (e.pos != pos) }) =
      (recsToTrans es).filter (fun pc => pc.1 != pos) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.map_cons, recsToTrans, ih, List.filter_append]
      cases e.alive <;> by_cases hp : (e.pos != pos) = true <;> simp [hp]

/-- Reverse-scan lookup on `es` (from index `es.length - 1` down to `0`) matches `List.find?` on
`recsToTrans es`. -/
@[expose] def revFindPos (P : Party) (cBits : List Bool) : List TransRec → Option Pos
  | [] => none
  | e :: rest =>
      match revFindPos P cBits rest with
      | some pos => some pos
      | none =>
          if e.alive && (e.pos.sender == P.other) && decide (BitCodec.encode e.ct = cBits) then
            some e.pos
          else none

theorem revFindPos_eq_find (P : Party) (c : Bytes) (es : List TransRec) :
    revFindPos P (BitCodec.encode c) es =
      ((recsToTrans es).find? (fun pc => pc.1.sender == P.other && decide (pc.2 = c))).map
        Prod.fst := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp only [revFindPos, recsToTrans, List.find?_append, encode_bytes_inj]
      rcases hR : (recsToTrans rest).find?
          (fun pc => pc.1.sender == P.other && decide (pc.2 = c)) with _ | ⟨pos, ct⟩
      · rw [hR] at ih ⊢
        simp only [Option.map_none, Option.none_or] at ih ⊢
        rw [ih]
        cases e.alive with
        | false => simp
        | true =>
            simp only [Bool.true_and, ↓reduceIte, List.find?_singleton]
            cases (e.pos.sender == P.other && decide (e.ct = c))
            all_goals simp
      · rw [hR] at ih ⊢
        simp only [Option.map_some, Option.some_or] at ih ⊢
        rw [ih]

/-- Observable-answer side condition on `SessG ℓ`:
1. any `.transmit` or `.chall` `some c` has `(BitCodec.encode c).length ≤ ctCap`, and
2. any `.inject` `some (.accepted t' i' _)` carries `t', i' < 2 ^ w`.
Satisfied on all honest and intermediate-simulated Session games (`ctCap = 128 * ℓ + 2 ^ 24`,
`Repr_valFitsW`, `NatLeavesLt (2 ^ 60)`). -/
@[expose] def SessHonestAns {ℓ : ℕ} (ctCap w : ℕ) :
    (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop
  | .inl (.inl (.inl (.inl _))), some c => (BitCodec.encode c).length ≤ ctCap
  | .inl (.inl (.inl (.inr _))), some c => (BitCodec.encode c).length ≤ ctCap
  | .inl (.inr _), some (.accepted t' i' _) => t' < 2 ^ (w - 2) ∧ i' < 2 ^ w
  | _, _ => True

private theorem lawful_via_eq {α β : Type} [BitCodec α] [iβ : BitCodec β]
    {f : β → α} {g : α → β} (hEq : iβ = BitCodec.via f g)
    (hα : LawfulBitCodec α) (hfg : ∀ x, g (f x) = x) :
    LawfulBitCodec β := by
  subst hEq
  intro x rest
  change (BitCodec.decode (α := α) (BitCodec.encode (f x) ++ rest)).map
    (fun p => (g p.1, p.2)) = some (x, rest)
  rw [hα (f x) rest]
  simp [hfg x]

theorem lawful_party : LawfulBitCodec Party := by
  intro p rest; cases p <;> rfl

theorem lawful_ghostState_bytes : LawfulBitCodec (GhostState Bytes) :=
  let lv32 := lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8)
  let hPK : LawfulBitCodec PublicKey :=
    lawful_via_eq (f := PublicKey.bytes) (g := PublicKey.mk) rfl
      lv32 (fun ⟨_⟩ => rfl)
  let hIK : LawfulBitCodec IdentityKey :=
    lawful_via_eq (f := IdentityKey.publicKey) (g := IdentityKey.mk) rfl hPK
      (fun ⟨_⟩ => rfl)
  let hSK : LawfulBitCodec PrivateKey :=
    lawful_via_eq (f := PrivateKey.bytes) (g := PrivateKey.mk) rfl
      lv32 (fun ⟨_⟩ => rfl)
  let hKP : LawfulBitCodec KeyPair :=
    lawful_via_eq (f := fun k => (k.publicKey, k.privateKey)) (g := fun p => ⟨p.1, p.2⟩) rfl
      (lawfulBitCodec_prod hPK hSK) (fun ⟨_, _⟩ => rfl)
  let hCK : LawfulBitCodec ChainKey :=
    lawful_via_eq (f := fun c => (c.key, c.index)) (g := fun p => ⟨p.1, p.2⟩) rfl
      (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_bitVec 32))
      (fun ⟨_, _⟩ => rfl)
  let hMKG : LawfulBitCodec MessageKeyGenerator :=
    lawful_via_eq (f := fun m => (m.seed, m.counter)) (g := fun p => ⟨p.1, p.2⟩) rfl
      (lawfulBitCodec_prod lawful_bytes (lawfulBitCodec_bitVec 32))
      (fun ⟨_, _⟩ => rfl)
  let hSC : LawfulBitCodec SenderChain :=
    lawful_via_eq (f := fun c => (c.ratchetKey, c.chainKey)) (g := fun p => ⟨p.1, p.2⟩) rfl
      (lawfulBitCodec_prod hKP hCK) (fun ⟨_, _⟩ => rfl)
  let hRC : LawfulBitCodec ReceiverChain :=
    lawful_via_eq (f := fun c => (c.senderRatchetKey, c.chainKey, c.messageKeys))
      (g := fun p => ⟨p.1, p.2.1, p.2.2⟩) rfl
      (lawfulBitCodec_prod hPK
        (lawfulBitCodec_prod (lawfulBitCodec_option hCK) (lawfulBitCodec_list hMKG)))
      (fun ⟨_, _, _⟩ => rfl)
  let hSS : LawfulBitCodec (SessionState Bytes) :=
    lawful_via_eq
      (f := fun s => (s.sessionVersion, s.localIdentity, s.remoteIdentity, s.rootKey,
        s.previousCounter, s.senderChain, s.receiverChains, s.pendingPreKey, s.pqRatchetState))
      (g := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
        p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩) rfl
      (lawfulBitCodec_prod (lawfulBitCodec_bitVec 32)
        (lawfulBitCodec_prod hIK (lawfulBitCodec_prod (lawfulBitCodec_option hIK)
        (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256)
        (lawfulBitCodec_prod (lawfulBitCodec_bitVec 32)
        (lawfulBitCodec_prod (lawfulBitCodec_option hSC)
        (lawfulBitCodec_prod (lawfulBitCodec_list hRC)
        (lawfulBitCodec_prod lawfulBitCodec_bool lawful_bytes))))))))
      fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl
  lawful_via_eq (f := fun g => (g.party, g.session, g.epoch, g.chainEpochs))
    (g := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩) rfl
    (lawfulBitCodec_prod lawful_party
      (lawfulBitCodec_prod hSS (lawfulBitCodec_prod lawfulBitCodec_nat
        (lawfulBitCodec_list lawfulBitCodec_nat))))
    fun ⟨_, _, _, _⟩ => rfl

theorem lawful_recvResult_plain {ℓ : ℕ} : LawfulBitCodec (RecvResult (Plain ℓ)) := by
  have hOpt := lawfulBitCodec_option (lawfulBitCodec_prod lawfulBitCodec_nat
    (lawfulBitCodec_prod lawfulBitCodec_nat
      (lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)))))
  intro r rest
  cases r with
  | rejected => exact congrArg (Option.map _) (hOpt none rest)
  | accepted t i m => exact (congrArg (Option.map _) (hOpt (some (t, i, m)) rest)).trans rfl

theorem lawful_sessG_domain {ℓ : ℕ} : LawfulBitCodec (SessG ℓ).Domain := by
  have hPlain := lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)
  have hCoins := lawfulBitCodec_option (lawfulBitCodec_bitVec 512)
  exact lawfulBitCodec_sum
    (lawfulBitCodec_sum
      (lawfulBitCodec_sum
        (lawfulBitCodec_sum
          (lawfulBitCodec_prod lawful_party (lawfulBitCodec_prod hPlain hCoins))
          (lawfulBitCodec_prod lawful_party
            (lawfulBitCodec_prod hPlain (lawfulBitCodec_prod hPlain hCoins))))
        (lawfulBitCodec_prod lawful_party lawful_bytes))
      (lawfulBitCodec_prod lawful_party lawful_bytes))
    lawful_party

theorem lawful_sessG_range {ℓ : ℕ} (gq : (SessG ℓ).Domain) :
    @LawfulBitCodec ((SessG ℓ).Range gq) (OracleRangeCodec.codec (G := SessG ℓ) gq) := by
  rcases gq with (((_ | _) | _) | _) | _
  · exact lawfulBitCodec_option lawful_bytes
  · exact lawfulBitCodec_option lawful_bytes
  · exact lawfulBitCodec_option lawful_recvResult_plain
  · exact lawfulBitCodec_option lawful_recvResult_plain
  · exact lawfulBitCodec_option lawful_ghostState_bytes

theorem encode_sessG_sigma {ℓ : ℕ} (gq : (SessG ℓ).Domain) (ans : (SessG ℓ).Range gq) :
    BitCodec.encode (⟨gq, ans⟩ : Σ q', (SessG ℓ).Range q') =
      BitCodec.encode gq ++ @BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans := by
  rcases gq with (((_ | _) | _) | _) | _ <;> rfl

theorem encode_prim_sessG_inr {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ}
    [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (gq : (SessG ℓ).Domain) (ans : (SessG ℓ).Range gq) :
    BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : (Prim + SessG ℓ).Domain, (Prim + SessG ℓ).Range q') =
      (true :: BitCodec.encode gq) ++
        @BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans := by
  change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (SessG ℓ).Range q') = _
  rw [encode_sessG_sigma, List.cons_append]

theorem partyBit_inj {a b : Party} : partyBit a = partyBit b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem revFindPos_append_singleton (P : Party) (cBits : List Bool)
    (xs : List TransRec) (e : TransRec) :
    revFindPos P cBits (xs ++ [e]) =
      if e.alive && (e.pos.sender == P.other) && decide (BitCodec.encode e.ct = cBits) then
        some e.pos
      else revFindPos P cBits xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, revFindPos, ih]
      cases (e.alive && (e.pos.sender == P.other) && decide (BitCodec.encode e.ct = cBits))
      all_goals simp

theorem revFindPos_take_succ (P : Party) (cBits : List Bool) (es : List TransRec)
    {j : ℕ} (hj : j < es.length) :
    revFindPos P cBits (es.take (j + 1)) =
      if es[j].alive && (es[j].pos.sender == P.other) &&
          decide (BitCodec.encode es[j].ct = cBits) then
        some es[j].pos
      else revFindPos P cBits (es.take j) := by
  rw [List.take_succ_eq_append_getElem hj, revFindPos_append_singleton]

theorem encode_opt_recv_none {ℓ : ℕ} :
    @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ none = [false] := rfl

theorem encode_opt_recv_rejected {ℓ : ℕ} :
    @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ (some .rejected) = [true, false] := rfl

theorem encode_opt_recv_accepted {ℓ : ℕ} (t' i' : ℕ) (m : Option (Plain ℓ)) :
    @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ (some (.accepted t' i' m)) =
      true :: true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ BitCodec.encode m)) := rfl

theorem encode_opt_bytes_none :
    @BitCodec.encode (Option Bytes) _ none = [false] := rfl

theorem encode_opt_bytes_some (c : Bytes) :
    @BitCodec.encode (Option Bytes) _ (some c) = true :: BitCodec.encode c := rfl

end PureLemmas

/-! ## §2. Bit-stream, framed-`ℕ`, and word-equality RAM gadgets -/

section Gadgets

theorem progAt_append_left {r : ℕ} {p a b : RAMProgram r} {pc : ℕ}
    (h : ProgAt p pc (a ++ b)) : ProgAt p pc a :=
  fun k hk => by
    rw [h k (by simp [List.length_append]; pm_omega), List.getElem_append_left hk]

theorem progAt_append_right {r : ℕ} {p a b : RAMProgram r} {pc : ℕ}
    (h : ProgAt p pc (a ++ b)) : ProgAt p (pc + a.length) b :=
  fun k hk => by
    have hk' : a.length + k < (a ++ b).length := by simp [List.length_append]; pm_omega
    have h0 := h (a.length + k) hk'
    rw [show pc + (a.length + k) = pc + a.length + k by pm_omega] at h0
    rw [h0, List.getElem_append_right (Nat.le_add_right _ _)]
    simp

private theorem progAt_take {r : ℕ} {p seg : RAMProgram r} {pc n : ℕ}
    (h : ProgAt p pc seg) : ProgAt p pc (seg.take n) := fun k hk => by
  simpa [List.getElem_take] using h k (lt_of_lt_of_le hk (List.length_take_le' n seg))

private theorem finset_insert_ico_sub {s t : Finset ℕ} {a lo hi : ℕ}
    (hlo : lo ≤ a) (hhi : a < hi) (hs : s ⊆ t ∪ Finset.Ico lo hi) :
    insert a s ⊆ t ∪ Finset.Ico lo hi :=
  Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hlo, hhi⟩)) hs

private theorem finset_ico_sub_union {s t : Finset ℕ} {a b lo hi : ℕ}
    (hlo : lo ≤ a) (hhi : b ≤ hi) (hs : s ⊆ t ∪ Finset.Ico lo hi) :
    s ∪ Finset.Ico a b ⊆ t ∪ Finset.Ico lo hi :=
  Finset.union_subset hs ((Finset.Ico_subset_Ico hlo hhi).trans Finset.subset_union_right)

private theorem finset_ins_slot {s t : Finset ℕ} {addr lo hi : ℕ}
    (hlo : lo ≤ addr) (hhi : addr + 6 ≤ hi) (hs : s ⊆ t ∪ Finset.Ico lo hi) :
    ∀ (ds : List ℕ), (∀ d ∈ ds, d < 6) →
      (ds.map (addr + ·)).foldr insert s ⊆ t ∪ Finset.Ico lo hi
  | [], _ => hs
  | d :: ds, hds => by
      dsimp only [List.map, List.foldr]
      exact finset_insert_ico_sub (by pm_omega)
        (by
          have := hds d List.mem_cons_self
          pm_omega)
        (finset_ins_slot hlo hhi hs ds fun x hx => hds x (List.mem_cons_of_mem _ hx))

section SegHelpers

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r w basePC pc0 maxTime : ℕ} {p seg : RAMProgram r}

private theorem runSeg_step_le (W : List (Fin r)) (P : ℕ → RAMData r → Finset ℕ → Prop)
    (hProg : ProgAt p basePC seg) (hNoWr : ∀ rg : Fin r, rg ∉ W → blkWritesReg rg seg = false)
    (k : ℕ) (c : RAMCfg r) (hpc : c.pc = pc0) (hTime : c.time + k ≤ maxTime)
    (hRun : ∃ n ≤ k, runSegSafe w basePC seg n pc0 c.data ∧
      let res := runSeg basePC seg n pc0 c.data c.touched
      P res.1 res.2.1 res.2.2) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + k ∧ P c'.pc c'.data c'.touched ∧
      ∀ rg : Fin r, rg ∉ W → c'.data.regs rg = c.data.regs rg :=
  let ⟨n, hn, hS, hP⟩ := hRun
  ⟨_, ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg n c hpc hS
    ((Nat.add_le_add_left hn c.time).trans hTime), rfl, Nat.add_le_add_left hn c.time, hP,
    fun rg hrg => runSeg_regs_of_not_written basePC seg rg (hNoWr rg hrg) n pc0 c.data c.touched⟩

private theorem runSeg_step_noStore_le (W : List (Fin r)) (P : ℕ → RAMData r → Finset ℕ → Prop)
    (hProg : ProgAt p basePC seg) (hNoStore : blkNoStore seg = true)
    (hNoWr : ∀ rg : Fin r, rg ∉ W → blkWritesReg rg seg = false)
    (k : ℕ) (c : RAMCfg r) (hpc : c.pc = pc0) (hTime : c.time + k ≤ maxTime)
    (hRun : ∃ n ≤ k, runSegSafe w basePC seg n pc0 c.data ∧
      let res := runSeg basePC seg n pc0 c.data c.touched
      P res.1 res.2.1 res.2.2) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time ≤ c.time + k ∧
      P c'.pc c'.data c'.touched ∧
      ∀ rg : Fin r, rg ∉ W → c'.data.regs rg = c.data.regs rg :=
  let ⟨n, hn, hS, hP⟩ := hRun
  ⟨_, ramExec_runSeg_at (spec := spec) (w := w) (maxTime := maxTime) hProg n c hpc hS
    ((Nat.add_le_add_left hn c.time).trans hTime),
    runSeg_mem_of_no_store basePC seg hNoStore n pc0 c.data c.touched,
    rfl, Nat.add_le_add_left hn c.time, hP,
    fun rg hrg => runSeg_regs_of_not_written basePC seg rg (hNoWr rg hrg) n pc0 c.data c.touched⟩

end SegHelpers

private theorem fits_shift_bit {w k : ℕ} (b : Bool) (hk : k < w) :
    Fits w ((if b then 1 else 0) <<< k) := by
  cases b
  · simp [Nat.shiftLeft_eq]
    exact Nat.two_pow_pos w
  · simp [Nat.shiftLeft_eq]
    exact Nat.pow_lt_pow_right (by decide) hk

/-- Distinctness contract for `rdBitCode` (`8` instructions). -/
structure RdBitRegs {r : ℕ} (rBase rCur rDst rS1 rS2 rOne rW : Fin r) : Prop where
  mut_nodup : [rCur, rDst, rS1, rS2].Nodup
  ro_disj : ∀ x ∈ [rBase, rOne, rW], x ∉ [rCur, rDst, rS1, rS2]

/-- Read bit `regs rCur` of packed words at `regs rBase` into `rDst ∈ {0, 1}` and increment `rCur`
(`8` instructions, `8` steps). -/
@[expose] def rdBitCode {r : ℕ} (rBase rCur rDst rS1 rS2 rOne rW : Fin r) : RAMProgram r :=
  [ .bin .mod rDst rCur rW,
    .bin .shiftLeft rDst rOne rDst,
    .bin .div rS1 rCur rW,
    .bin .add rS1 rS1 rBase,
    .load rS2 rS1,
    .bin .and rS2 rS2 rDst,
    .bin .div rDst rS2 rDst,
    .bin .add rCur rCur rOne ]

@[simp] theorem rdBitCode_length {r : ℕ} (rBase rCur rDst rS1 rS2 rOne rW : Fin r) :
    (rdBitCode rBase rCur rDst rS1 rS2 rOne rW).length = 8 := rfl

theorem rdBitCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rDst rS1 rS2 rOne rW : Fin r} {basePC totalBits : ℕ}
    (hw : 0 < w)
    (hR : RdBitRegs rBase rCur rDst rS1 rS2 rOne rW)
    (hProg : ProgAt p basePC (rdBitCode rBase rCur rDst rS1 rS2 rOne rW))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hOne : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hLt : c.data.regs rCur < totalBits)
    (hFitCur1 : Fits w (c.data.regs rCur + 1))
    (hFitAddr : Fits w (c.data.regs rBase + c.data.regs rCur / w))
    (hTime : c.time + 8 ≤ maxTime) :
    let bs := unpackWords w c.data.mem (c.data.regs rBase) totalBits
    let b := bs[c.data.regs rCur]'(by rw [unpackWords_length hw]; exact hLt)
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 8 ∧
      c'.data.mem = c.data.mem ∧
      c'.data.regs rDst = (if b then 1 else 0) ∧
      c'.data.regs rCur = c.data.regs rCur + 1 ∧
      c'.queries = c.queries ∧
      c'.touched = insert (c.data.regs rBase + c.data.regs rCur / w) c.touched ∧
      c'.time = c.time + 8 ∧
      ∀ rg : Fin r, rg ∉ [rCur, rDst, rS1, rS2] → c'.data.regs rg = c.data.regs rg := by
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hCD, hCS1, hCS2⟩, ⟨hDS1, hDS2⟩, hS1S2, -⟩ := hnd
  have hBN := hR.ro_disj rBase (by simp)
  have hON := hR.ro_disj rOne (by simp)
  have hWN := hR.ro_disj rW (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hBN hON hWN
  let cur := c.data.regs rCur
  let base := c.data.regs rBase
  let sh := 1 <<< (cur % w)
  have hRemLt : cur % w < w := Nat.mod_lt cur hw
  have hShEq : sh = 2 ^ (cur % w) := by simp [sh, Nat.shiftLeft_eq]
  have hFitSh : Fits w sh := hShEq.symm ▸ Nat.pow_lt_pow_right (by decide) hRemLt
  have hBitEq : (c.data.mem (base + cur / w) &&& sh) / sh =
      if (c.data.mem (base + cur / w)).testBit (cur % w) then 1 else 0 := by
    rw [hShEq, and_two_pow_div]
  have hRun :
      runStraightSafe w (rdBitCode rBase rCur rDst rS1 rS2 rOne rW) c.data ∧
      (runStraightData (rdBitCode rBase rCur rDst rS1 rS2 rOne rW) c.data).mem = c.data.mem ∧
      (runStraightData (rdBitCode rBase rCur rDst rS1 rS2 rOne rW) c.data).regs rDst =
        (if (c.data.mem (base + cur / w)).testBit (cur % w) then 1 else 0) ∧
      (runStraightData (rdBitCode rBase rCur rDst rS1 rS2 rOne rW) c.data).regs rCur = cur + 1 ∧
      runStraightTouched (rdBitCode rBase rCur rDst rS1 rS2 rOne rW) c.data c.touched =
        insert (base + cur / w) c.touched := by
    seg_simp [rdBitCode, hOne, hW, hCD, hCS1, hCS2, hDS1, hDS2, hS1S2,
      (Ne.symm hCD), (Ne.symm hCS1), (Ne.symm hCS2), (Ne.symm hDS1), (Ne.symm hDS2),
      (Ne.symm hS1S2), hBN.1, hBN.2.1, hBN.2.2.1, hBN.2.2.2, hON.1, hON.2.1, hON.2.2.1,
      hON.2.2.2, hWN.1, hWN.2.1, hWN.2.2.1, hWN.2.2.2,
      show c.data.regs rCur = cur from rfl, show c.data.regs rBase = base from rfl,
      show 1 <<< (cur % w) = sh from rfl, Nat.add_comm (cur / w) base, hBitEq,
      show Fits w (cur % w) from lt_trans hRemLt Nat.lt_two_pow_self, hFitSh,
      show Fits w (cur / w) from lt_of_le_of_lt (Nat.div_le_self cur w) (lt_trans (Nat.lt_succ_self _) hFitCur1),
      show Fits w (base + cur / w) from hFitAddr,
      show Fits w (c.data.mem (base + cur / w) &&& sh) from lt_of_le_of_lt Nat.and_le_right hFitSh,
      show Fits w (if (c.data.mem (base + cur / w)).testBit (cur % w) then 1 else 0) from by
        simpa using fits_shift_bit _ hw,
      show Fits w (cur + 1) from hFitCur1]
  exact ⟨_, ramExec_straight_at (spec := spec) (w := w) (maxTime := maxTime)
    (rdBitCode rBase rCur rDst rS1 rS2 rOne rW) c hpc hProg hRun.1 (by simpa using hTime),
    rfl, hRun.2.1, (unpackWords_getElem hw c.data.mem base totalBits cur hLt).symm ▸ hRun.2.2.1,
    hRun.2.2.2.1, rfl, hRun.2.2.2.2, rfl, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      seg_simp [rdBitCode, hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2]⟩

/-- Distinctness contract for `bitSlicePackCode` (`23` instructions). -/
structure BitSliceRegs {r : ℕ}
    (rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 : Fin r) : Prop where
  mut_nodup : [rDstLen, rIdx, rT1, rT2, rT3].Nodup
  ro_disj : ∀ x ∈ [rSrcBase, rSrcOff, rLen, rDstBase, rZero, rOne, rW],
    x ∉ [rDstLen, rIdx, rT1, rT2, rT3]

/-- Extract `regs rLen` bits starting at bit offset `regs rSrcOff` of `regs rSrcBase` into
`writeWords mem (regs rDstBase) (packBits w slice)` (`23` instructions, `≤ 22 * len + 3` steps). -/
@[expose] def bitSlicePackCode {r : ℕ}
    (rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 : Fin r)
    (basePC : ℕ) : RAMProgram r :=
  let o := basePC + 2
  [ .const rDstLen 0,
    .const rIdx 0,
    .branch (.eq rIdx rLen) (o + 22),
    .bin .add rT3 rSrcOff rIdx,
    .bin .div rT1 rT3 rW,
    .bin .add rT1 rSrcBase rT1,
    .load rT2 rT1,
    .bin .mod rT1 rT3 rW,
    .bin .shiftLeft rT1 rOne rT1,
    .bin .and rT2 rT2 rT1,
    .bin .div rT1 rT2 rT1,
    .bin .mod rT2 rDstLen rW,
    .bin .div rT3 rDstLen rW,
    .bin .add rT3 rDstBase rT3,
    .branch (.eq rT2 rZero) (o + 14),
    .jump (o + 15),
    .store rT3 rZero,
    .bin .shiftLeft rT1 rT1 rT2,
    .load rT2 rT3,
    .bin .or rT2 rT2 rT1,
    .store rT3 rT2,
    .bin .add rDstLen rDstLen rOne,
    .bin .add rIdx rIdx rOne,
    .jump o ]

@[simp] theorem bitSlicePackCode_length {r : ℕ}
    (rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 : Fin r)
    (basePC : ℕ) :
    (bitSlicePackCode rSrcBase rSrcOff rLen rDstBase rDstLen
      rZero rOne rW rIdx rT1 rT2 rT3 basePC).length = 24 := rfl

theorem bitSlicePackCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 : Fin r}
    {basePC : ℕ}
    (hw : 0 < w)
    (hR : BitSliceRegs rSrcBase rSrcOff rLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3)
    (hProg : ProgAt p basePC (bitSlicePackCode rSrcBase rSrcOff rLen rDstBase rDstLen
      rZero rOne rW rIdx rT1 rT2 rT3 basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hZ : c.data.regs rZero = 0) (hO : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hDisj : c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcOff + c.data.regs rLen) ≤
        c.data.regs rDstBase ∨
      c.data.regs rDstBase + wordsFor w (c.data.regs rLen) ≤ c.data.regs rSrcBase)
    (hFitEnd : Fits w (c.data.regs rSrcOff + c.data.regs rLen))
    (hFitSAddr : Fits w (c.data.regs rSrcBase +
      wordsFor w (c.data.regs rSrcOff + c.data.regs rLen)))
    (hFitLen : Fits w (c.data.regs rLen))
    (hFitDAddr : Fits w (c.data.regs rDstBase + wordsFor w (c.data.regs rLen)))
    (hTime : c.time + (22 * c.data.regs rLen + 3) ≤ maxTime) :
    let slice := (unpackWords w c.data.mem (c.data.regs rSrcBase)
      (c.data.regs rSrcOff + c.data.regs rLen)).drop (c.data.regs rSrcOff)
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 24 ∧
      c'.data.regs rDstLen = c.data.regs rLen ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs rDstBase) (packBits w slice) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs rSrcBase)
          (c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcOff + c.data.regs rLen)) ∪
        Finset.Ico (c.data.regs rDstBase)
          (c.data.regs rDstBase + wordsFor w (c.data.regs rLen)) ∧
      c'.time ≤ c.time + (22 * c.data.regs rLen + 3) ∧
      ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rT1, rT2, rT3] → c'.data.regs rg = c.data.regs rg := by
  intro slice
  have hNoWr : ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rT1, rT2, rT3] →
      blkWritesReg rg (bitSlicePackCode rSrcBase rSrcOff rLen rDstBase rDstLen
        rZero rOne rW rIdx rT1 rT2 rT3 basePC) = false := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    simp [bitSlicePackCode, blkWritesReg, instrWritesReg, Ne.symm hrg.1, Ne.symm hrg.2.1,
      Ne.symm hrg.2.2.1, Ne.symm hrg.2.2.2.1, Ne.symm hrg.2.2.2.2]
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hDL_I, hDL_1, hDL_2, hDL_3⟩, ⟨hI_1, hI_2, hI_3⟩, ⟨h1_2, h1_3⟩, h2_3, -⟩ := hnd
  have nSO := hR.ro_disj rSrcOff (by simp)
  have nSB := hR.ro_disj rSrcBase (by simp)
  have nDB := hR.ro_disj rDstBase (by simp)
  have nZ := hR.ro_disj rZero (by simp)
  have nO := hR.ro_disj rOne (by simp)
  have nW := hR.ro_disj rW (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nSO nSB nDB nZ nO nW
  let m0 := c.data.mem
  let r0 := c.data.regs
  let tcB := c.touched ∪ Finset.Ico (r0 rSrcBase) (r0 rSrcBase + wordsFor w (r0 rSrcOff + r0 rLen)) ∪
    Finset.Ico (r0 rDstBase) (r0 rDstBase + wordsFor w (r0 rLen))
  let W : List (Fin r) := [rDstLen, rIdx, rT1, rT2, rT3]
  have hStep := fun (P : ℕ → RAMData r → Finset ℕ → Prop) (n : ℕ) (c1 : RAMCfg r) {pc1 : ℕ}
      (hpc1 : c1.pc = pc1) (ht1 : c1.time + n ≤ maxTime)
      (hR1 : runSegSafe w basePC _ n pc1 c1.data ∧
        let res := runSeg basePC _ n pc1 c1.data c1.touched
        P res.1 res.2.1 res.2.2) =>
    runSeg_step_le (spec := spec) (w := w) (maxTime := maxTime) W P hProg hNoWr n c1 hpc1 ht1
      ⟨n, le_rfl, hR1⟩
  have hSliceLen : slice.length = r0 rLen := by simp [slice, r0, List.length_drop, unpackWords_length hw]
  have hLoop : ∀ (rem k : ℕ) (c : RAMCfg r),
      k + rem = r0 rLen → c.pc = basePC + 2 → c.data.regs rIdx = k → c.data.regs rDstLen = k →
      c.data.mem = writeWords m0 (r0 rDstBase) (packBits w (slice.take k)) →
      (∀ rg : Fin r, rg ∉ W → c.data.regs rg = r0 rg) →
      c.touched ⊆ tcB → c.time + (22 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 24 ∧ c'.data.regs rDstLen = r0 rLen ∧
        c'.data.mem = writeWords m0 (r0 rDstBase) (packBits w slice) ∧
        c'.queries = c.queries ∧ c'.touched ⊆ tcB ∧ c'.time ≤ c.time + (22 * rem + 1) ∧
        ∀ rg : Fin r, rg ∉ W → c'.data.regs rg = r0 rg := by
    intro rem
    induction rem with
    | zero =>
        intro k c hkrem hpc hIdx hDL hMem hFr hTc hTm
        have hk : k = r0 rLen := by pm_omega
        subst hk
        rw [List.take_of_length_le hSliceLen.le] at hMem
        exact ⟨_, exec_branch_eq_true (spec := spec) c (hpc ▸ (hProg 2 (by simp)))
          (hIdx.trans (hFr rLen (hR.ro_disj rLen (by simp))).symm) (by pm_omega),
          rfl, hDL, hMem, rfl, hTc, le_rfl, hFr⟩
    | succ rem ih =>
        intro k c hkrem hpc hIdx hDL hMem hFr hTc hTm
        have hkLt : k < r0 rLen := by pm_omega
        have hkNe : k ≠ r0 rLen := by pm_omega
        let curAcc := slice.take k
        have hAccLen : curAcc.length = k := by
          simp [curAcc, List.length_take, hSliceLen, Nat.min_eq_left hkLt.le]
        let pos := r0 rSrcOff + k
        have hPosLt : pos < r0 rSrcOff + r0 rLen := by pm_omega
        have hSLt : k < slice.length := hSliceLen.symm ▸ hkLt
        let b := slice[k]'hSLt
        have hb_eq : b = (m0 (r0 rSrcBase + pos / w)).testBit (pos % w) := by
          dsimp [b, slice, m0, r0]
          rw [List.getElem_drop]
          exact unpackWords_getElem hw m0 (r0 rSrcBase) (r0 rSrcOff + r0 rLen) pos hPosLt
        have hSrcQ : pos / w < wordsFor w (r0 rSrcOff + r0 rLen) := wordsFor_gt_div_of_lt hw hPosLt
        have hDstQ : k / w < wordsFor w (r0 rLen) := wordsFor_gt_div_of_lt hw hkLt
        have hReadSrc : c.data.mem (r0 rSrcBase + pos / w) = m0 (r0 rSrcBase + pos / w) := by
          rw [hMem]
          refine writeWords_out _ _ _ _ ?_
          rw [packBits_length hw, hAccLen]
          have := wordsFor_mono w hkLt.le
          rcases hDisj with hd | hd
          · exact Or.inl (by
              dsimp only [r0] at hSrcQ ⊢
              pm_omega)
          · exact Or.inr (le_trans (Nat.add_le_add_left this _) (hd.trans (Nat.le_add_right _ _)))
        have hFitPos : Fits w pos := lt_of_lt_of_le hPosLt hFitEnd.le
        have hPRemLt : pos % w < w := Nat.mod_lt pos hw
        let shS := 1 <<< (pos % w)
        have hShSEq : shS = 2 ^ (pos % w) := by simp [shS, Nat.shiftLeft_eq]
        have hFitShS : Fits w shS := hShSEq.symm ▸ Nat.pow_lt_pow_right (by decide) hPRemLt
        let bitN := if b then 1 else 0
        have hDivS : (m0 (r0 rSrcBase + pos / w) &&& shS) / shS = bitN := by
          rw [hShSEq, and_two_pow_div, ← hb_eq]
        have hKRemLt : k % w < w := Nat.mod_lt k hw
        let newW := bitsToNat (tailBits w curAcc ++ [b])
        obtain ⟨c₁₂, hSeg12, hq12, ht12,
            ⟨hPc12, hMem12, hTch12, hT1_12, hT2_12, hT3_12, hDL12, hIdx12⟩, hFr12'⟩ :=
          hStep (fun pc d tc => pc = basePC + 14 ∧ d.mem = c.data.mem ∧
              tc = insert (r0 rSrcBase + pos / w) c.touched ∧
              d.regs rT1 = bitN ∧ d.regs rT2 = k % w ∧ d.regs rT3 = r0 rDstBase + k / w ∧
              d.regs rDstLen = k ∧ d.regs rIdx = k)
            12 c hpc (by pm_omega) (by
              seg_simp [bitSlicePackCode, hIdx, hDL, hFr rLen (hR.ro_disj rLen (by simp)),
                hFr rSrcOff (hR.ro_disj rSrcOff (by simp)), hFr rSrcBase (hR.ro_disj rSrcBase (by simp)),
                hFr rDstBase (hR.ro_disj rDstBase (by simp)),
                (hFr rZero (hR.ro_disj rZero (by simp))).trans hZ,
                (hFr rOne (hR.ro_disj rOne (by simp))).trans hO,
                (hFr rW (hR.ro_disj rW (by simp))).trans hW,
                hkNe, hDL_I, hDL_1, hDL_2, hDL_3, hI_1, hI_2, hI_3, h1_2, h1_3, h2_3,
                (Ne.symm hDL_I), (Ne.symm hDL_1), (Ne.symm hDL_2), (Ne.symm hDL_3), (Ne.symm hI_1),
                (Ne.symm hI_2), (Ne.symm hI_3), (Ne.symm h1_2), (Ne.symm h1_3), (Ne.symm h2_3),
                nSO.2.2.1, nSO.2.2.2.1, nSO.2.2.2.2, nSB.2.2.1, nSB.2.2.2.1, nSB.2.2.2.2,
                nDB.2.2.1, nDB.2.2.2.1, nDB.2.2.2.2, nZ.2.2.1, nZ.2.2.2.1, nZ.2.2.2.2,
                nO.2.2.1, nO.2.2.2.1, nO.2.2.2.2, nW.2.2.1, nW.2.2.2.1, nW.2.2.2.2,
                hReadSrc, show r0 rSrcOff + k = pos from rfl, show 1 <<< (pos % w) = shS from rfl,
                hDivS, hFitPos, show Fits w (pos / w) from lt_of_le_of_lt (Nat.div_le_self pos w) hFitPos,
                show Fits w (r0 rSrcBase + pos / w) from lt_of_lt_of_le (Nat.add_lt_add_left hSrcQ _) hFitSAddr.le,
                show Fits w (pos % w) from lt_trans hPRemLt Nat.lt_two_pow_self, hFitShS,
                show Fits w (m0 (r0 rSrcBase + pos / w) &&& shS) from lt_of_le_of_lt Nat.and_le_right hFitShS,
                show Fits w bitN from by simpa using fits_shift_bit b hw,
                show Fits w (k % w) from lt_trans hKRemLt Nat.lt_two_pow_self,
                show Fits w (k / w) from lt_of_le_of_lt (Nat.div_le_self k w) (lt_trans hkLt hFitLen),
                show Fits w (r0 rDstBase + k / w) from lt_of_lt_of_le (Nat.add_lt_add_left hDstQ _) hFitDAddr.le])
        have hFr12 : ∀ rg : Fin r, rg ∉ W → c₁₂.data.regs rg = r0 rg :=
          fun rg hrg => (hFr12' rg hrg).trans (hFr rg hrg)
        obtain ⟨c₂₁, hSeg21, hq21, ht21, ⟨hPc21, hIdx21, hDL21, hMem21, hTch21⟩, hFr21'⟩ :=
          hStep (fun pc d tc => pc = basePC + 2 ∧ d.regs rIdx = k + 1 ∧ d.regs rDstLen = k + 1 ∧
              d.mem = writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b])) ∧
              tc = insert (r0 rDstBase + k / w) c₁₂.touched)
            9 c₁₂ hPc12 (by pm_omega) (by
              have hZ12 := (hFr12 rZero (hR.ro_disj rZero (by simp))).trans hZ
              have hO12 := (hFr12 rOne (hR.ro_disj rOne (by simp))).trans hO
              have hUpd : Function.update c₁₂.data.mem (r0 rDstBase + k / w) newW =
                  writeWords m0 (r0 rDstBase) (packBits w (curAcc ++ [b])) := by
                rw [hMem12, hMem, writeWords_packBits_snoc hw, hAccLen]
              have hOr : (if k % w = 0 then 0 else c₁₂.data.mem (r0 rDstBase + k / w)) |||
                  (bitN <<< (k % w)) = newW := by
                split_ifs with hmod0
                · dsimp [newW, bitN]
                  rw [hmod0, Nat.shiftLeft_zero, Nat.zero_or, tailBits_nil (hAccLen.symm ▸ hmod0)]
                  cases b
                  all_goals simp [bitsToNat]
                · dsimp [newW]
                  rw [hMem12, ← hAccLen, hMem,
                    tail_word_writeWords hw m0 (r0 rDstBase) curAcc (hAccLen.symm ▸ hmod0),
                    bitsToNat_append_single, tailBits_length, hAccLen]
              have hFitShD : Fits w (bitN <<< (k % w)) := fits_shift_bit b hKRemLt
              by_cases hmod0 : k % w = 0
              all_goals
                simp only [hmod0, ↓reduceIte] at hOr
                try rw [hmod0] at hFitShD
                seg_simp [bitSlicePackCode, hT1_12, hT2_12, hT3_12, hDL12, hIdx12, hZ12, hO12, hmod0,
                  hDL_I, hDL_1, hDL_2, hDL_3, hI_1, hI_2, hI_3, h1_2, h1_3, h2_3,
                  (Ne.symm hDL_I), (Ne.symm hDL_1), (Ne.symm hDL_2), (Ne.symm hDL_3), (Ne.symm hI_1),
                  (Ne.symm hI_2), (Ne.symm hI_3), (Ne.symm h1_2), (Ne.symm h1_3), (Ne.symm h2_3),
                  nO.1, nO.2.1, nO.2.2.1, nO.2.2.2.1, nO.2.2.2.2, Function.update_self,
                  Function.update_idem, hOr, hUpd, hFitShD,
                  show Fits w newW from tail_word_lt hw curAcc b,
                  show Fits w (k + 1) from lt_of_le_of_lt hkLt hFitLen, Finset.insert_idem])
        have hTc21 := hTch21 ▸ finset_insert_ico_sub (Nat.le_add_right _ _) (Nat.add_lt_add_left hDstQ _)
          (hTch12 ▸ Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hSrcQ _⟩))) hTc)
        obtain ⟨c', hc', hpc', hdl', hmem', hq', htc', ht', hrg'⟩ :=
          ih (k + 1) c₂₁ (by pm_omega) hPc21 hIdx21 hDL21
            (by rw [List.take_succ_eq_append_getElem hSLt, hMem21])
            (fun rg hrg => (hFr21' rg hrg).trans (hFr12 rg hrg)) hTc21 (by pm_omega)
        exact ⟨c', hSeg12.trans (hSeg21.trans hc'), hpc', hdl', hmem',
          hq'.trans (hq21.trans hq12), htc', by pm_omega, hrg'⟩
  obtain ⟨c₂, hs0, hq0, ht0, ⟨hpc2, hidx2, hdl2, hmem2, htc2⟩, hfr2⟩ :=
    hStep (fun pc d tc => pc = basePC + 2 ∧ d.regs rIdx = 0 ∧ d.regs rDstLen = 0 ∧
        d.mem = c.data.mem ∧ tc = c.touched)
      2 c hpc (by pm_omega) (by seg_simp [bitSlicePackCode, Fits, Nat.two_pow_pos w, hDL_I])
  obtain ⟨c', hc', hpc', hdl', hmem', hq', htc', ht', hrg'⟩ :=
    hLoop (r0 rLen) 0 c₂ (Nat.zero_add _) hpc2 hidx2 hdl2
      (by simp [hmem2, m0, packBits_nil, writeWords_nil]) hfr2
      (htc2 ▸ Finset.subset_union_left.trans Finset.subset_union_left) (by
        dsimp only [r0]
        pm_omega)
  exact ⟨c', hs0.trans hc', hpc', hdl', hmem', hq'.trans hq0, htc', by
    dsimp only [r0] at ht'
    pm_omega, hrg'⟩

/-- Distinctness contract for `rdBoundedNatCode` (`28` instructions). -/
structure RdNatRegs {r : ℕ}
    (rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r) : Prop where
  mut_nodup : [rCur, rAcc, rCnt, rT1, rT2, rT3].Nodup
  ro_disj : ∀ x ∈ [rBase, rEnd, rZero, rOne, rW], x ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3]

theorem RdNatRegs.rdBit {r : ℕ}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r}
    (h : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW) :
    RdBitRegs rBase rCur rT1 rT2 rT3 rOne rW := by
  have hnd := h.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  refine ⟨by simp [List.nodup_cons, hnd.1.2.2.1, hnd.1.2.2.2.1, hnd.1.2.2.2.2,
    hnd.2.2.2.1.1, hnd.2.2.2.1.2, hnd.2.2.2.2], ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  have h0 : x ∈ [rBase, rEnd, rZero, rOne, rW] := by
    rcases hx with rfl | rfl | rfl
    all_goals simp
  have hd := h.ro_disj x h0
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd ⊢
  exact ⟨hd.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩

/-- Read a framed `BitCodec.encode (v : ℕ)` starting at bit `rCur` of `(rBase, rEnd)` (`28`
instructions, clamping bit accumulation past `w` bits so `Fits w` holds on arbitrary bitstrings,
and recovering exact `v` whenever `v < 2 ^ w`). -/
@[expose] def rdBoundedNatCode {r : ℕ}
    (rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r) (basePC : ℕ) :
    RAMProgram r :=
  let o := basePC + 2
  [ .const rAcc 0,
    .const rCnt 0,
    .bin .add rT1 rCur rOne,
    .branch (.lt rT1 rEnd) (o + 3),
    .jump (basePC + 28) ] ++
  rdBitCode rBase rCur rT1 rT2 rT3 rOne rW ++
  [ .branch (.eq rT1 rZero) (o + 25) ] ++
  rdBitCode rBase rCur rT1 rT2 rT3 rOne rW ++
  [ .branch (.eq rCnt rW) o,
    .bin .shiftLeft rT2 rT1 rCnt,
    .bin .or rAcc rAcc rT2,
    .bin .add rCnt rCnt rOne,
    .jump o,
    .bin .add rCur rCur rOne ]

@[simp] theorem rdBoundedNatCode_length {r : ℕ}
    (rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r) (basePC : ℕ) :
    (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC).length = 28 :=
  rfl

private def rdNatSpec (w : ℕ) (bs : List Bool) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, cur, acc, _ => (acc, cur)
  | fuel + 1, cur, acc, cnt =>
      if h : cur + 1 < bs.length then
        if bs[cur] then
          let acc' := if cnt = w then acc else acc ||| ((if bs[cur + 1] then 1 else 0) <<< cnt)
          let cnt' := if cnt = w then w else cnt + 1
          rdNatSpec w bs fuel (cur + 2) acc' cnt'
        else (acc, cur + 2)
      else (acc, cur)

private theorem rdNatSpec_encode (w : ℕ) (bs tail : List Bool) :
    ∀ (rem acc : List Bool) (fuel cur : ℕ),
      acc.length + rem.length ≤ w → rem.length < fuel →
      bs.drop cur = ((rem.flatMap fun b => [true, b]) ++ [false, false]) ++ tail →
      rdNatSpec w bs fuel cur (bitsToNat acc) acc.length =
        (bitsToNat (acc ++ rem), cur + (2 * rem.length + 2))
  | [], _, 0, _, _, hFuel, _ | _ :: _, _, 0, _, _, hFuel, _ => absurd hFuel (Nat.not_lt_zero _)
  | [], acc, _ + 1, cur, _, _, hDrop => by
      have hLen := congrArg List.length hDrop
      rw [List.length_drop] at hLen
      simp only [List.flatMap_nil, List.nil_append, List.length_append, List.length_cons,
        List.length_nil] at hLen
      have h0 : bs[cur]'(by pm_omega) = false := Option.some.inj (by
        have hg := congrArg (·[0]?) hDrop
        rwa [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by pm_omega)] at hg)
      simp [rdNatSpec, show cur + 1 < bs.length by pm_omega, h0]
  | b :: rest, acc, fuel + 1, cur, hLenW, hFuel, hDrop => by
      have hLen := congrArg List.length hDrop
      rw [List.length_drop] at hLen
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at hLen
      have hLt : cur + 1 < bs.length := by pm_omega
      have hAt : ∀ k (hk : k < 2), bs[cur + k]'(by pm_omega) = ([true, b] : List Bool)[k] :=
        fun k hk => Option.some.inj (by
          have hg := congrArg (·[k]?) hDrop
          rw [List.getElem?_drop, List.getElem?_eq_getElem (by pm_omega)] at hg
          rcases k with _ | _ | k
          · exact hg
          · exact hg
          · pm_omega)
      have hNeW : acc.length ≠ w := by
        simp only [List.length_cons] at hLenW
        pm_omega
      have hRec := rdNatSpec_encode w bs tail rest (acc ++ [b]) fuel (cur + 2)
        (by
          simp only [List.length_append, List.length_cons, List.length_nil] at hLenW ⊢
          pm_omega)
        (by
          simp only [List.length_cons] at hFuel
          pm_omega)
        (by
          rw [← List.drop_drop, hDrop]
          simp [List.flatMap_cons])
      have hAt0 : bs[cur] = true := by
        have h0 : bs[cur + 0] = true := hAt 0 (by decide)
        simpa only [Nat.add_zero] using h0
      have hAt1 : bs[cur + 1] = b := hAt 1 (by decide)
      simp only [rdNatSpec, hLt, hAt0, hNeW, ↓reduceDIte, ↓reduceIte, hAt1]
      rw [← bitsToNat_append_single acc b, ← List.length_singleton (a := b), ← List.length_append,
        hRec, List.append_assoc, List.singleton_append, List.length_cons]
      exact Prod.ext rfl (by pm_omega)

private theorem rdNat_run {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime basePC : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r}
    (hw : 0 < w) (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (c0 : RAMCfg r) (hpc0 : c0.pc = basePC)
    (hZ : c0.data.regs rZero = 0) (hO : c0.data.regs rOne = 1) (hW : c0.data.regs rW = w)
    (hCurLe0 : c0.data.regs rCur ≤ c0.data.regs rEnd)
    (hFitEnd1 : Fits w (c0.data.regs rEnd + 1))
    (hFitAddr : Fits w (c0.data.regs rBase + wordsFor w (c0.data.regs rEnd)))
    (hTime0 : c0.time + (12 * (c0.data.regs rEnd - c0.data.regs rCur) + 5) ≤ maxTime) :
    let out := rdNatSpec w (unpackWords w c0.data.mem (c0.data.regs rBase) (c0.data.regs rEnd))
      (c0.data.regs rEnd - c0.data.regs rCur) (c0.data.regs rCur) 0 0
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c0 = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 28 ∧ c'.data.mem = c0.data.mem ∧
      c'.data.regs rAcc = out.1 ∧ c'.data.regs rCur = out.2 ∧
      c'.data.regs rAcc < 2 ^ w ∧ c'.data.regs rCur ≤ c0.data.regs rEnd ∧
      c'.queries = c0.queries ∧
      c'.touched ⊆ c0.touched ∪ Finset.Ico (c0.data.regs rBase) (c0.data.regs rBase + wordsFor w (c0.data.regs rEnd)) ∧
      c'.time ≤ c0.time + (12 * (c0.data.regs rEnd - c0.data.regs rCur) + 5) ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = c0.data.regs rg := by
  let m0 := c0.data.mem
  let r0 := c0.data.regs
  let t0 := c0.touched
  let tcB := t0 ∪ Finset.Ico (r0 rBase) (r0 rBase + wordsFor w (r0 rEnd))
  let bs := unpackWords w m0 (r0 rBase) (r0 rEnd)
  have hNoStore : blkNoStore (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3
      rZero rOne rW basePC) = true := by
    simp [rdBoundedNatCode, rdBitCode, blkNoStore, instrIsStore]
  have hNoWr : ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] →
      blkWritesReg rg (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3
        rZero rOne rW basePC) = false := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    simp [rdBoundedNatCode, rdBitCode, blkWritesReg, instrWritesReg, Ne.symm hrg.1, Ne.symm hrg.2.1,
      Ne.symm hrg.2.2.1, Ne.symm hrg.2.2.2.1, Ne.symm hrg.2.2.2.2.1, Ne.symm hrg.2.2.2.2.2]
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hCA, hCCn, hC1, hC2, _⟩, ⟨hACn, hA1, hA2, hA3⟩, ⟨hCn1, hCn2, hCn3⟩, _⟩ := hnd
  have nE := hR.ro_disj rEnd (by simp)
  have nO := hR.ro_disj rOne (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nE nO
  have hRd1 : ProgAt p (basePC + 5) (rdBitCode rBase rCur rT1 rT2 rT3 rOne rW) :=
    progAt_append_right (progAt_append_left (progAt_append_left (progAt_append_left hProg)))
  have hRd2 : ProgAt p (basePC + 14) (rdBitCode rBase rCur rT1 rT2 rT3 rOne rW) := by
    simpa [List.length_append, Nat.add_assoc] using progAt_append_right (progAt_append_left hProg)
  let W : List (Fin r) := [rCur, rAcc, rCnt, rT1, rT2, rT3]
  have hStep := fun (P : ℕ → RAMData r → Finset ℕ → Prop) (k : ℕ) (c1 : RAMCfg r) {pc1 : ℕ}
      (hpc1 : c1.pc = pc1) (ht1 : c1.time + k ≤ maxTime)
      (hR1 : ∃ n ≤ k, runSegSafe w basePC _ n pc1 c1.data ∧
        let res := runSeg basePC _ n pc1 c1.data c1.touched
        P res.1 res.2.1 res.2.2) =>
    runSeg_step_noStore_le (spec := spec) (w := w) (maxTime := maxTime) W P hProg hNoStore hNoWr
      k c1 hpc1 ht1 hR1
  have hbsLen : bs.length = r0 rEnd := unpackWords_length hw m0 (r0 rBase) (r0 rEnd)
  let Post (c : RAMCfg r) (out : ℕ × ℕ) (dt : ℕ) : Prop :=
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 28 ∧ c'.data.mem = m0 ∧ c'.data.regs rAcc = out.1 ∧
      c'.data.regs rCur = out.2 ∧ c'.data.regs rAcc < 2 ^ w ∧ c'.data.regs rCur ≤ r0 rEnd ∧
      c'.queries = c.queries ∧ c'.touched ⊆ tcB ∧ c'.time ≤ c.time + dt ∧
      ∀ rg : Fin r, rg ∉ W → c'.data.regs rg = r0 rg
  have hExit : ∀ (c : RAMCfg r), ¬ (c.data.regs rCur + 1 < r0 rEnd) → c.data.regs rCur ≤ r0 rEnd →
      c.pc = basePC + 2 → c.data.mem = m0 → c.data.regs rAcc < 2 ^ w →
      (∀ rg : Fin r, rg ∉ W → c.data.regs rg = r0 rg) →
      c.touched ⊆ tcB → c.time + 3 ≤ maxTime → Post c (c.data.regs rAcc, c.data.regs rCur) 3 := by
    intro c hNotLt hCurLe hpc hMem hAccLt hFr hTc hTm
    have hE_C := hFr rEnd (hR.ro_disj rEnd (by simp))
    have hO_C := (hFr rOne (hR.ro_disj rOne (by simp))).trans hO
    have hFitCur1 : Fits w (c.data.regs rCur + 1) := lt_of_le_of_lt (Nat.add_le_add_right hCurLe 1) hFitEnd1
    obtain ⟨c', hs, hmem', hq', ht', ⟨hpc', htc', hacc', hcur'⟩, hfr'⟩ :=
      hStep (fun pc d tc => pc = basePC + 28 ∧ tc = c.touched ∧
          d.regs rAcc = c.data.regs rAcc ∧ d.regs rCur = c.data.regs rCur)
        3 c hpc hTm ⟨3, le_rfl, by
          seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
            hO_C, hE_C, nE.2.2.2.1, hNotLt, hFitCur1, hA1, hC1]⟩
    exact ⟨c', hs, hpc', hmem'.trans hMem, hacc', hcur', hacc' ▸ hAccLt, hcur' ▸ hCurLe, hq',
      htc' ▸ hTc, ht', fun rg hrg => (hfr' rg hrg).trans (hFr rg hrg)⟩
  have hRdBit : ∀ {pc0 : ℕ} (hRd : ProgAt p pc0 (rdBitCode rBase rCur rT1 rT2 rT3 rOne rW))
      (c : RAMCfg r), c.pc = pc0 → c.data.mem = m0 →
      (∀ rg, rg ∉ W → c.data.regs rg = r0 rg) →
      c.touched ⊆ tcB → (hLt : c.data.regs rCur < r0 rEnd) → c.time + 8 ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = pc0 + 8 ∧ c'.data.mem = m0 ∧ c'.queries = c.queries ∧ c'.touched ⊆ tcB ∧
        c'.time = c.time + 8 ∧ (∀ rg, rg ∉ W → c'.data.regs rg = r0 rg) ∧
        c'.data.regs rT1 = (if bs[c.data.regs rCur]'(hbsLen.symm ▸ hLt) then 1 else 0) ∧
        c'.data.regs rCur = c.data.regs rCur + 1 ∧
        c'.data.regs rAcc = c.data.regs rAcc ∧ c'.data.regs rCnt = c.data.regs rCnt := by
    intro pc0 hRd c hpc hMem hFr hTc hLt hTm
    have hB_C := hFr rBase (hR.ro_disj rBase (by simp))
    have hQ : c.data.regs rCur / w < wordsFor w (r0 rEnd) := wordsFor_gt_div_of_lt hw hLt
    obtain ⟨c', hs, hpc', hmem', hd', hcur', hq', htc', ht', hfr'⟩ :=
      rdBitCode_exec (spec := spec) (maxTime := maxTime) (totalBits := r0 rEnd) hw hR.rdBit hRd c hpc
        ((hFr rOne (hR.ro_disj rOne (by simp))).trans hO)
        ((hFr rW (hR.ro_disj rW (by simp))).trans hW) hLt
        (lt_of_le_of_lt (Nat.add_le_add_right hLt.le 1) hFitEnd1)
        (hB_C.symm ▸ lt_of_lt_of_le (Nat.add_lt_add_left hQ _) hFitAddr.le) hTm
    refine ⟨c', hs, hpc', hmem'.trans hMem, hq',
      htc'.symm ▸ hB_C.symm ▸ finset_insert_ico_sub (Nat.le_add_right _ _) (Nat.add_lt_add_left hQ _) hTc,
      ht', fun rg hrg => ?_, by simpa [bs, hMem, hB_C] using hd', hcur',
      hfr' rAcc (by simp [Ne.symm hCA, hA1, hA2, hA3]),
      hfr' rCnt (by simp [Ne.symm hCCn, hCn1, hCn2, hCn3])⟩
    have hrg0 := hFr rg hrg
    simp only [W, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hfr' rg (by simp [hrg.1, hrg.2.2.2.1, hrg.2.2.2.2])).trans hrg0
  have hLoop : ∀ (fuel : ℕ) (c : RAMCfg r),
      r0 rEnd - c.data.regs rCur ≤ 2 * fuel → c.data.regs rCur ≤ r0 rEnd →
      c.pc = basePC + 2 → c.data.mem = m0 → c.data.regs rAcc < 2 ^ w → c.data.regs rCnt ≤ w →
      (∀ rg : Fin r, rg ∉ W → c.data.regs rg = r0 rg) →
      c.touched ⊆ tcB → c.time + (12 * (r0 rEnd - c.data.regs rCur) + 3) ≤ maxTime →
      Post c (rdNatSpec w bs fuel (c.data.regs rCur) (c.data.regs rAcc) (c.data.regs rCnt))
        (12 * (r0 rEnd - c.data.regs rCur) + 3) := by
    have hPostWeaken : ∀ {c : RAMCfg r} {out : ℕ × ℕ} {dt₁ dt₂ : ℕ},
        dt₁ ≤ dt₂ → Post c out dt₁ → Post c out dt₂ :=
      fun hdt ⟨c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
        ⟨c', h1, h2, h3, h4, h5, h6, h7, h8, h9, le_trans h10 (Nat.add_le_add_left hdt _), h11⟩
    intro fuel
    induction fuel with
    | zero =>
        intro c hFuel hCurLe hpc hMem hAccLt _ hFr hTc hTm
        exact hPostWeaken (by pm_omega) (hExit c (by pm_omega) hCurLe hpc hMem hAccLt hFr hTc (by pm_omega))
    | succ fuel ih =>
        intro c hFuel hCurLe hpc hMem hAccLt hCntLe hFr hTc hTm
        by_cases hLt2 : c.data.regs rCur + 1 < r0 rEnd
        · have hLt2Bs : c.data.regs rCur + 1 < bs.length := hbsLen.symm ▸ hLt2
          obtain ⟨c₂, hs2, hmem2, hq2, ht2, ⟨hpc2, htc2, hcur2, hacc2, hcnt2⟩, hfr2'⟩ :=
            hStep (fun pc d tc => pc = basePC + 5 ∧ tc = c.touched ∧ d.regs rCur = c.data.regs rCur ∧
                d.regs rAcc = c.data.regs rAcc ∧ d.regs rCnt = c.data.regs rCnt)
              2 c hpc (by pm_omega) ⟨2, le_rfl, by
                seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
                  (hFr rOne (hR.ro_disj rOne (by simp))).trans hO,
                  hFr rEnd (hR.ro_disj rEnd (by simp)), hLt2,
                  show Fits w (c.data.regs rCur + 1) from lt_of_le_of_lt (Nat.add_le_add_right hCurLe 1) hFitEnd1,
                  hC1, hA1, hCn1, nE.2.2.2.1]⟩
          obtain ⟨c₃, hs3, hpc3, hmem3, hq3, htc3, ht3, hfr3, hd3, hcur3, hacc3, hcnt3⟩ :=
            hRdBit hRd1 c₂ hpc2 (hmem2.trans hMem) (fun rg hrg => (hfr2' rg hrg).trans (hFr rg hrg))
              (htc2 ▸ hTc) (hcur2.symm ▸ by pm_omega) (by pm_omega)
          have hCur3 : c₃.data.regs rCur = c.data.regs rCur + 1 := hcur3.trans (congrArg (· + 1) hcur2)
          have hAcc3 : c₃.data.regs rAcc = c.data.regs rAcc := hacc3.trans hacc2
          have hCnt3 : c₃.data.regs rCnt = c.data.regs rCnt := hcnt3.trans hcnt2
          have hZ3 := (hfr3 rZero (hR.ro_disj rZero (by simp))).trans hZ
          have hO3 := (hfr3 rOne (hR.ro_disj rOne (by simp))).trans hO
          cases hTag : bs[c.data.regs rCur]'(by pm_omega) with
          | false =>
              have hd3' : c₃.data.regs rT1 = 0 := by simpa [hcur2, hTag] using hd3
              obtain ⟨c', hs4, hmem4, hq4, ht4, ⟨hpc4, htc4, hacc4, hcur4⟩, hfr4'⟩ :=
                hStep (fun pc d tc => pc = basePC + 28 ∧ tc = c₃.touched ∧
                    d.regs rAcc = c.data.regs rAcc ∧ d.regs rCur = c.data.regs rCur + 2)
                  2 c₃ (by pm_omega) (by pm_omega) ⟨2, le_rfl, by
                    seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
                      hd3', hZ3, hO3, (Ne.symm hCA), hAcc3, hCur3,
                      show Fits w (c.data.regs rCur + 2) from
                        lt_of_le_of_lt hLt2 (lt_trans (Nat.lt_succ_self _) hFitEnd1)]⟩
              exact ⟨c', hs2.trans (hs3.trans hs4), hpc4, hmem4.trans hmem3,
                by simp [rdNatSpec, hLt2Bs, hTag, hacc4], by simp [rdNatSpec, hLt2Bs, hTag, hcur4],
                hacc4 ▸ hAccLt, by pm_omega, hq4.trans (hq3.trans hq2), htc4 ▸ htc3, by pm_omega,
                fun rg hrg => (hfr4' rg hrg).trans (hfr3 rg hrg)⟩
          | true =>
              have hd3' : c₃.data.regs rT1 = 1 := by simpa [hcur2, hTag] using hd3
              obtain ⟨c₄, hsBr, _, hq4, ht4, ⟨hpc4, htc4, hdat4⟩, _⟩ :=
                hStep (fun pc d tc => pc = basePC + 14 ∧ tc = c₃.touched ∧ d = c₃.data)
                  1 c₃ (by pm_omega) (by pm_omega) ⟨1, le_rfl, by
                    seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
                      hd3', hZ3, (by decide : (1 : ℕ) ≠ 0)]⟩
              obtain ⟨c₅, hs5, hpc5, hmem5, hq5, htc5, ht5, hfr5, hd5, hcur5, hacc5, hcnt5⟩ :=
                hRdBit hRd2 c₄ hpc4 (hdat4.symm ▸ hmem3) (hdat4.symm ▸ hfr3) (htc4 ▸ htc3)
                  (hdat4.symm ▸ hCur3.symm ▸ hLt2) (by pm_omega)
              have hCur5 : c₅.data.regs rCur = c.data.regs rCur + 2 :=
                hcur5.trans (congrArg (· + 1) (hdat4.symm ▸ hCur3))
              have hAcc5 : c₅.data.regs rAcc = c.data.regs rAcc := hacc5.trans (hdat4.symm ▸ hAcc3)
              have hCnt5 : c₅.data.regs rCnt = c.data.regs rCnt := hcnt5.trans (hdat4.symm ▸ hCnt3)
              have hW5 := (hfr5 rW (hR.ro_disj rW (by simp))).trans hW
              let bVal := bs[c.data.regs rCur + 1]'hLt2Bs
              have hD5 : c₅.data.regs rT1 = (if bVal then 1 else 0) := by
                simpa [bVal, hdat4, hCur3] using hd5
              let acc' := if c.data.regs rCnt = w then c.data.regs rAcc
                else c.data.regs rAcc ||| ((if bVal then 1 else 0) <<< c.data.regs rCnt)
              let cnt' := if c.data.regs rCnt = w then w else c.data.regs rCnt + 1
              obtain ⟨c₆, hs6, hmem6, hq6, ht6, ⟨hpc6, htc6, hcur6, hacc6, hcnt6, haccLt6, hcntLe6⟩, hfr6'⟩ :=
                hStep (fun pc d tc => pc = basePC + 2 ∧ tc = c₅.touched ∧
                    d.regs rCur = c.data.regs rCur + 2 ∧ d.regs rAcc = acc' ∧ d.regs rCnt = cnt' ∧
                    d.regs rAcc < 2 ^ w ∧ d.regs rCnt ≤ w)
                  5 c₅ (by pm_omega) (by pm_omega) (by
                    by_cases hCntEq : c.data.regs rCnt = w
                    · exact ⟨1, by decide, by
                        seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
                          acc', cnt', hCnt5, hW5, hCntEq, hCur5, hAcc5, hAccLt, hCntLe]⟩
                    · have hFitSh : Fits w ((if bVal then 1 else 0) <<< c.data.regs rCnt) :=
                        fits_shift_bit bVal (by pm_omega)
                      have hFitAcc : Fits w
                          (c.data.regs rAcc ||| ((if bVal then 1 else 0) <<< c.data.regs rCnt)) :=
                        Nat.or_lt_two_pow hAccLt hFitSh
                      refine ⟨5, le_rfl, ?_⟩
                      seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
                        acc', cnt', hCnt5, hW5, (hfr5 rOne (hR.ro_disj rOne (by simp))).trans hO,
                        hAcc5, hD5, hCur5, hCntEq, hCA, hCCn, hC2, hA2, hACn, (Ne.symm hACn),
                        hCn2, nO.2.1, nO.2.2.2.2.1, hFitSh, hFitAcc,
                        show Fits w (c.data.regs rCnt + 1) from
                          lt_of_le_of_lt (by pm_omega : c.data.regs rCnt + 1 ≤ w) Nat.lt_two_pow_self,
                        show c.data.regs rCnt + 1 ≤ w by pm_omega]
                      exact hFitAcc)
              obtain ⟨c', hc', hpc', hmem', hacc', hcur', haccLt', hcurLe', hq', htc', ht', hrg'⟩ :=
                ih c₆ (by pm_omega) (by pm_omega) hpc6 (hmem6.trans hmem5) haccLt6 hcntLe6
                  (fun rg hrg => (hfr6' rg hrg).trans (hfr5 rg hrg)) (htc6 ▸ htc5) (by pm_omega)
              exact ⟨c', hs2.trans (hs3.trans (hsBr.trans (hs5.trans (hs6.trans hc')))), hpc', hmem',
                by simpa [rdNatSpec, hLt2Bs, hTag, hcur6, hacc6, hcnt6, acc', cnt', bVal] using hacc',
                by simpa [rdNatSpec, hLt2Bs, hTag, hcur6, hacc6, hcnt6, acc', cnt', bVal] using hcur',
                haccLt', hcurLe', hq'.trans (hq6.trans (hq5.trans (hq4.trans (hq3.trans hq2)))),
                htc', by pm_omega, hrg'⟩
        · have hNotLtBs : ¬ (c.data.regs rCur + 1 < bs.length) := fun h => hLt2 (hbsLen ▸ h)
          simpa [rdNatSpec, hNotLtBs] using
            hPostWeaken (by pm_omega) (hExit c hLt2 hCurLe hpc hMem hAccLt hFr hTc (by pm_omega))
  obtain ⟨c₂, hs0, hmem2, hq2, ht2, ⟨hpc2, htc2, hcur2, hacc2, hcnt2⟩, hfr2⟩ :=
    hStep (fun pc d tc => pc = basePC + 2 ∧ tc = t0 ∧ d.regs rCur = r0 rCur ∧
        d.regs rAcc = 0 ∧ d.regs rCnt = 0)
      2 c0 hpc0 (by pm_omega) ⟨2, le_rfl, by
        seg_simp [rdBoundedNatCode, rdBitCode, List.cons_append, List.nil_append,
          Fits, Nat.two_pow_pos w, hCA, hCCn, hACn, t0, r0]⟩
  obtain ⟨c', hc', hpc', hmem', hacc', hcur', haccLt', hcurLe', hq', htc', ht', hrg'⟩ :=
    hLoop (r0 rEnd - r0 rCur) c₂ (hcur2.symm ▸ by pm_omega) (hcur2.symm ▸ hCurLe0) hpc2 hmem2
      (hacc2.symm ▸ Nat.two_pow_pos w) (hcnt2.symm ▸ Nat.zero_le _) hfr2
      (htc2 ▸ Finset.subset_union_left) (hcur2.symm ▸ by
        dsimp only [r0]
        pm_omega)
  rw [hcur2, hacc2, hcnt2] at hacc' hcur'
  rw [hcur2] at ht'
  exact ⟨c', hs0.trans hc', hpc', hmem', hacc', hcur', haccLt', hcurLe', hq'.trans hq2, htc',
    by
      dsimp only [r0] at ht'
      pm_omega, hrg'⟩

/-- Worst-case fault-free halting of `rdBoundedNatCode` on any bitstream `(rBase, rEnd)`. -/
theorem rdBoundedNatCode_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC : ℕ}
    (hw : 0 < w)
    (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hZ : c.data.regs rZero = 0) (hO : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hCurLe : c.data.regs rCur ≤ c.data.regs rEnd)
    (hFitEnd1 : Fits w (c.data.regs rEnd + 1))
    (hFitAddr : Fits w (c.data.regs rBase + wordsFor w (c.data.regs rEnd)))
    (hTime : c.time + (12 * (c.data.regs rEnd - c.data.regs rCur) + 5) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 28 ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs rAcc < 2 ^ w ∧ c'.data.regs rCur ≤ c.data.regs rEnd ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico (c.data.regs rBase) (c.data.regs rBase + wordsFor w (c.data.regs rEnd)) ∧
      c'.time ≤ c.time + (12 * (c.data.regs rEnd - c.data.regs rCur) + 5) ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = c.data.regs rg :=
  let ⟨c', hs, hpc', hmem', _, _, haccLt, hcurLe, hq', htc', ht', hrg'⟩ :=
    rdNat_run (spec := spec) (maxTime := maxTime) hw hR hProg c hpc hZ hO hW hCurLe hFitEnd1 hFitAddr hTime
  ⟨c', hs, hpc', hmem', haccLt, hcurLe, hq', htc', ht', hrg'⟩

/-- Exact decoding of `BitCodec.encode v` (`v < 2 ^ w`) by `rdBoundedNatCode`. -/
theorem rdBoundedNatCode_encode {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC v : ℕ} (tail : List Bool)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hZ : c.data.regs rZero = 0) (hO : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hDrop : (unpackWords w c.data.mem (c.data.regs rBase) (c.data.regs rEnd)).drop
      (c.data.regs rCur) = BitCodec.encode v ++ tail)
    (hFitEnd1 : Fits w (c.data.regs rEnd + 1))
    (hFitAddr : Fits w (c.data.regs rBase + wordsFor w (c.data.regs rEnd)))
    (hTime : c.time + (12 * (c.data.regs rEnd - c.data.regs rCur) + 5) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 28 ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs rAcc = v ∧ c'.data.regs rCur = c.data.regs rCur + (BitCodec.encode v).length ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico (c.data.regs rBase) (c.data.regs rBase + wordsFor w (c.data.regs rEnd)) ∧
      c'.time ≤ c.time + (12 * (c.data.regs rEnd - c.data.regs rCur) + 5) ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = c.data.regs rg := by
  have hEncV : BitCodec.encode v = ((natToBits v).flatMap fun b => [true, b]) ++ [false, false] := rfl
  have hEncLen : (BitCodec.encode v).length = 2 * (natToBits v).length + 2 := by
    rw [hEncV, List.length_append]
    have hfl : ∀ xs : List Bool, (xs.flatMap fun b => [true, b]).length = 2 * xs.length := fun xs => by
      induction xs with
      | nil => rfl
      | cons _ _ ih =>
          simp [List.flatMap_cons, ih]
          pm_omega
    rw [hfl]
    rfl
  have hDropLen := congrArg List.length hDrop
  rw [List.length_drop, unpackWords_length hw, List.length_append, hEncLen] at hDropLen
  have hCurLe : c.data.regs rCur ≤ c.data.regs rEnd := by pm_omega
  obtain ⟨c', hs, hpc', hmem', hacc', hcur', _, _, hq', htc', ht', hrg'⟩ :=
    rdNat_run (spec := spec) (maxTime := maxTime) hw hR hProg c hpc hZ hO hW hCurLe hFitEnd1 hFitAddr hTime
  have hSpec := rdNatSpec_encode w (unpackWords w c.data.mem (c.data.regs rBase) (c.data.regs rEnd))
    tail (natToBits v) [] (c.data.regs rEnd - c.data.regs rCur) (c.data.regs rCur)
    (by simpa using natToBits_length_le w v hv) (by pm_omega) (hEncV ▸ hDrop)
  dsimp only [bitsToNat, List.length_nil] at hSpec
  rw [hSpec, List.nil_append, bitsToNat_natToBits, ← hEncLen] at hacc' hcur'
  exact ⟨c', hs, hpc', hmem', hacc', hcur', hq', htc', ht', hrg'⟩

private theorem rdBoundedNatCode_opt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW : Fin r} {basePC v : ℕ} (tail : List Bool)
    (hw : 0 < w) (hR : RdNatRegs rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW)
    (hProg : ProgAt p basePC (rdBoundedNatCode rBase rCur rEnd rAcc rCnt rT1 rT2 rT3 rZero rOne rW basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hZ : c.data.regs rZero = 0) (hO : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hCurLe : c.data.regs rCur ≤ c.data.regs rEnd)
    (hDrop : v < 2 ^ w → (unpackWords w c.data.mem (c.data.regs rBase) (c.data.regs rEnd)).drop
      (c.data.regs rCur) = BitCodec.encode v ++ tail)
    (hFitEnd1 : Fits w (c.data.regs rEnd + 1))
    (hFitAddr : Fits w (c.data.regs rBase + wordsFor w (c.data.regs rEnd)))
    (hTime : c.time + (12 * (c.data.regs rEnd - c.data.regs rCur) + 5) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 28 ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs rAcc < 2 ^ w ∧ c'.data.regs rCur ≤ c.data.regs rEnd ∧
      (v < 2 ^ w → c'.data.regs rAcc = v ∧ c'.data.regs rCur = c.data.regs rCur + (BitCodec.encode v).length) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico (c.data.regs rBase) (c.data.regs rBase + wordsFor w (c.data.regs rEnd)) ∧
      c'.time ≤ c.time + (12 * (c.data.regs rEnd - c.data.regs rCur) + 5) ∧
      ∀ rg : Fin r, rg ∉ [rCur, rAcc, rCnt, rT1, rT2, rT3] → c'.data.regs rg = c.data.regs rg := by
  by_cases hv : v < 2 ^ w
  · obtain ⟨c', hs, hpc', hmem', hacc', hcur', hq', htc', ht', hfr'⟩ :=
      rdBoundedNatCode_encode (spec := spec) (maxTime := maxTime) tail hw hv hR hProg c hpc hZ hO hW
        (hDrop hv) hFitEnd1 hFitAddr hTime
    have hCurEnd : c.data.regs rCur + (BitCodec.encode v).length ≤ c.data.regs rEnd := by
      have hL := congrArg List.length (hDrop hv)
      rw [List.length_drop, unpackWords_length hw, List.length_append] at hL
      pm_omega
    exact ⟨c', hs, hpc', hmem', hacc' ▸ hv, hcur' ▸ hCurEnd, fun _ => ⟨hacc', hcur'⟩, hq', htc', ht', hfr'⟩
  · obtain ⟨c', hs, hpc', hmem', hacc', hcur', hq', htc', ht', hfr'⟩ :=
      rdBoundedNatCode_halts (spec := spec) (maxTime := maxTime) hw hR hProg c hpc hZ hO hW
        hCurLe hFitEnd1 hFitAddr hTime
    exact ⟨c', hs, hpc', hmem', hacc', hcur', fun h => absurd h hv, hq', htc', ht', hfr'⟩

/-- Distinctness contract for `wordsEqCode` (`12` instructions). -/
structure WordsEqRegs {r : ℕ}
    (rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne : Fin r) : Prop where
  mut_nodup : [rRes, rIdx, rT1, rT2].Nodup
  ro_disj : ∀ x ∈ [rPtr1, rPtr2, rWords, rZero, rOne], x ∉ [rRes, rIdx, rT1, rT2]

/-- Compare `rWords` consecutive memory words starting at `rPtr1` and `rPtr2`, setting `rRes := 1`
if equal and `0` otherwise (`12` instructions, `≤ 8 * rWords + 3` steps). -/
@[expose] def wordsEqCode {r : ℕ}
    (rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne : Fin r) (basePC : ℕ) : RAMProgram r :=
  [ .copy rRes rOne,
    .const rIdx 0,
    .branch (.eq rIdx rWords) (basePC + 12),
    .bin .add rT1 rPtr1 rIdx,
    .load rT1 rT1,
    .bin .add rT2 rPtr2 rIdx,
    .load rT2 rT2,
    .branch (.eq rT1 rT2) (basePC + 10),
    .copy rRes rZero,
    .jump (basePC + 12),
    .bin .add rIdx rIdx rOne,
    .jump (basePC + 2) ]

@[simp] theorem wordsEqCode_length {r : ℕ}
    (rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne : Fin r) (basePC : ℕ) :
    (wordsEqCode rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne basePC).length = 12 := rfl

theorem wordsEqCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne : Fin r}
    {basePC : ℕ}
    (hR : WordsEqRegs rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne)
    (hProg : ProgAt p basePC (wordsEqCode rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC)
    (hZ : c.data.regs rZero = 0) (hO : c.data.regs rOne = 1)
    (hFitW : Fits w (c.data.regs rWords))
    (hFit1 : Fits w (c.data.regs rPtr1 + c.data.regs rWords))
    (hFit2 : Fits w (c.data.regs rPtr2 + c.data.regs rWords))
    (hTime : c.time + (8 * c.data.regs rWords + 3) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 12 ∧
      c'.data.mem = c.data.mem ∧
      c'.data.regs rRes = (if ∀ i < c.data.regs rWords,
        c.data.mem (c.data.regs rPtr1 + i) = c.data.mem (c.data.regs rPtr2 + i) then 1 else 0) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs rPtr1) (c.data.regs rPtr1 + c.data.regs rWords) ∪
        Finset.Ico (c.data.regs rPtr2) (c.data.regs rPtr2 + c.data.regs rWords) ∧
      c'.time ≤ c.time + (8 * c.data.regs rWords + 3) ∧
      ∀ rg : Fin r, rg ∉ [rRes, rIdx, rT1, rT2] → c'.data.regs rg = c.data.regs rg := by
  let m0 := c.data.mem
  let r0 := c.data.regs
  let tcB := c.touched ∪ Finset.Ico (r0 rPtr1) (r0 rPtr1 + r0 rWords) ∪
    Finset.Ico (r0 rPtr2) (r0 rPtr2 + r0 rWords)
  have hNoStore : blkNoStore (wordsEqCode rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne basePC) =
      true := by
    simp [wordsEqCode, blkNoStore, instrIsStore]
  have hNoWr : ∀ rg : Fin r, rg ∉ [rRes, rIdx, rT1, rT2] →
      blkWritesReg rg (wordsEqCode rPtr1 rPtr2 rWords rRes rIdx rT1 rT2 rZero rOne basePC) =
        false := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    simp [wordsEqCode, blkWritesReg, instrWritesReg, Ne.symm hrg.1, Ne.symm hrg.2.1,
      Ne.symm hrg.2.2.1, Ne.symm hrg.2.2.2]
  have hnd := hR.mut_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hRI, hR1, hR2⟩, ⟨hI1, hI2⟩, h12, -⟩ := hnd
  have nP2 := hR.ro_disj rPtr2 (by simp)
  have nZ := hR.ro_disj rZero (by simp)
  have nO := hR.ro_disj rOne (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nP2 nZ nO
  have hStep := fun (P : ℕ → RAMData r → Finset ℕ → Prop) (n : ℕ) (c1 : RAMCfg r) {pc1 : ℕ}
      (hpc1 : c1.pc = pc1) (ht1 : c1.time + n ≤ maxTime)
      (hR1 : runSegSafe w basePC _ n pc1 c1.data ∧
        let res := runSeg basePC _ n pc1 c1.data c1.touched
        P res.1 res.2.1 res.2.2) =>
    runSeg_step_noStore_le (spec := spec) (w := w) (maxTime := maxTime) [rRes, rIdx, rT1, rT2]
      P hProg hNoStore hNoWr n c1 hpc1 ht1 ⟨n, le_rfl, hR1⟩
  have hLoop : ∀ (rem k : ℕ) (c : RAMCfg r),
      k + rem = r0 rWords → c.pc = basePC + 2 → c.data.mem = m0 →
      c.data.regs rRes = 1 → c.data.regs rIdx = k →
      (∀ i < k, m0 (r0 rPtr1 + i) = m0 (r0 rPtr2 + i)) →
      (∀ rg : Fin r, rg ∉ [rRes, rIdx, rT1, rT2] → c.data.regs rg = r0 rg) →
      c.touched ⊆ tcB → c.time + (8 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 12 ∧ c'.data.mem = m0 ∧
        c'.data.regs rRes =
          (if ∀ i < r0 rWords, m0 (r0 rPtr1 + i) = m0 (r0 rPtr2 + i) then 1 else 0) ∧
        c'.queries = c.queries ∧ c'.touched ⊆ tcB ∧ c'.time ≤ c.time + (8 * rem + 1) ∧
        ∀ rg : Fin r, rg ∉ [rRes, rIdx, rT1, rT2] → c'.data.regs rg = r0 rg := by
    intro rem
    induction rem with
    | zero =>
        intro k c hsum hpc hMem hRes hIdx hEqPre hFr hTc hTm
        have hk : k = r0 rWords := by pm_omega
        subst hk
        exact ⟨_, exec_branch_eq_true (spec := spec) c (hpc ▸ (hProg 2 (by simp)))
          (hIdx.trans (hFr rWords (hR.ro_disj rWords (by simp))).symm) (by pm_omega), rfl, hMem,
          hRes.trans (ite_eq_left_iff.2 fun h => absurd hEqPre h).symm, rfl, hTc, le_rfl, hFr⟩
    | succ rem' ih =>
        intro k c hsum hpc hMem hRes hIdx hEqPre hFr hTc hTm
        have hkLt : k < r0 rWords := by pm_omega
        have hkNe : k ≠ r0 rWords := by pm_omega
        have hP1_C := hFr rPtr1 (hR.ro_disj rPtr1 (by simp))
        have hP2_C := hFr rPtr2 (hR.ro_disj rPtr2 (by simp))
        have hWd_C := hFr rWords (hR.ro_disj rWords (by simp))
        have hFitA1 : Fits w (r0 rPtr1 + k) := lt_trans (Nat.add_lt_add_left hkLt _) hFit1
        have hFitA2 : Fits w (r0 rPtr2 + k) := lt_trans (Nat.add_lt_add_left hkLt _) hFit2
        have hTcIns := finset_insert_ico_sub (Nat.le_add_right _ _) (Nat.add_lt_add_left hkLt _)
          (Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hkLt _⟩))) hTc)
        by_cases hEqK : m0 (r0 rPtr1 + k) = m0 (r0 rPtr2 + k)
        · obtain ⟨c₈, hs8, hmem8, hq8, ht8, ⟨hpc8, hres8, hidx8, htc8⟩, hfr8⟩ :=
            hStep (fun pc d tc => pc = basePC + 2 ∧ d.regs rRes = 1 ∧ d.regs rIdx = k + 1 ∧
                tc = insert (r0 rPtr2 + k) (insert (r0 rPtr1 + k) c.touched))
              8 c hpc (by pm_omega) (by
                seg_simp [wordsEqCode, hIdx, hWd_C, hP1_C, hP2_C,
                  (hFr rOne (hR.ro_disj rOne (by simp))).trans hO, hMem, hkNe, hEqK, hRI, hR1, hR2,
                  hI1, hI2, h12, (Ne.symm hI1), (Ne.symm hI2), (Ne.symm h12), nP2.2.2.1, nO.2.2.1,
                  nO.2.2.2, hRes, hFitA1, hFitA2,
                  show Fits w (k + 1) from lt_of_le_of_lt hkLt hFitW])
          obtain ⟨c', hc', hpc', hmem', hres', hq', htc', ht', hrg'⟩ :=
            ih k.succ c₈ (by pm_omega) hpc8 (hmem8.trans hMem) hres8 hidx8
              (fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (hEqPre i) (· ▸ hEqK))
              (fun rg hrg => (hfr8 rg hrg).trans (hFr rg hrg)) (htc8 ▸ hTcIns) (by pm_omega)
          exact ⟨c', hs8.trans hc', hpc', hmem', hres', hq'.trans hq8, htc', by pm_omega, hrg'⟩
        · obtain ⟨c', hs8, hmem8, hq8, ht8, ⟨hpc8, hres8, htc8⟩, hfr8⟩ :=
            hStep (fun pc d tc => pc = basePC + 12 ∧ d.regs rRes = 0 ∧
                tc = insert (r0 rPtr2 + k) (insert (r0 rPtr1 + k) c.touched))
              8 c hpc (by pm_omega) (by
                seg_simp [wordsEqCode, hIdx, hWd_C, hP1_C, hP2_C,
                  (hFr rZero (hR.ro_disj rZero (by simp))).trans hZ, hMem, hkNe, hEqK,
                  hI1, h12, nP2.2.2.1, nZ.2.2.1, nZ.2.2.2, hFitA1, hFitA2])
          exact ⟨c', hs8, hpc8, hmem8.trans hMem,
            by simpa [show ¬ ∀ i < r0 rWords, m0 (r0 rPtr1 + i) = m0 (r0 rPtr2 + i) from
              fun hAll => hEqK (hAll k hkLt)] using hres8,
            hq8, htc8 ▸ hTcIns, by pm_omega, fun rg hrg => (hfr8 rg hrg).trans (hFr rg hrg)⟩
  obtain ⟨c₂, hs0, hmem2, hq0, ht0, ⟨hpc2, hres2, hidx2, htc2⟩, hfr2⟩ :=
    hStep (fun pc d tc => pc = basePC + 2 ∧ d.regs rRes = 1 ∧ d.regs rIdx = 0 ∧ tc = c.touched)
      2 c hpc (by pm_omega) (by seg_simp [wordsEqCode, Fits, Nat.two_pow_pos w, hRI, hO])
  obtain ⟨c', hc', hpc', hmem', hres', hq', htc', ht', hrg'⟩ :=
    hLoop (r0 rWords) 0 c₂ (Nat.zero_add _) hpc2 hmem2 hres2 hidx2
      (fun _ h => absurd h (Nat.not_lt_zero _)) hfr2
      (htc2 ▸ Finset.subset_union_left.trans Finset.subset_union_left) (by
        dsimp only [r0]
        pm_omega)
  exact ⟨c', hs0.trans hc', hpc', hmem', hres', hq'.trans hq0, htc', by
    dsimp only [r0] at ht'
    pm_omega, hrg'⟩

theorem exec_halt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ptr len : Fin r} (c : RAMCfg r)
    (hp : p[c.pc]? = some (.halt ptr len))
    (hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hTime : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      pure (some (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len),
        { c with
          time := c.time + 1 + wordsFor w (c.data.regs len)
          touched := c.touched ∪ Finset.Ico (c.data.regs ptr)
            (c.data.regs ptr + wordsFor w (c.data.regs len)) })) :=
  ramExec_det_halt hp (by simp [ramInstrPreCost]; pm_omega)
    (by unfold ramStep; simp [hp, hFit]) (by pm_omega)

theorem exec_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ptr len out outLen : Fin r}
    {q : spec.Domain} {rem : List Bool} (c : RAMCfg r)
    (hp : p[c.pc]? = some (.query ptr len out outLen))
    (hFitQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime)
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    ramExec (spec := spec) w p maxTime c = (do
      let ans ← (query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q))
      let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits w bits
      let o := c.data.regs out
      let nw := wordsFor w (c.data.regs len)
      if (Fits w bits.length ∧ Fits w (o + ws.length)) ∧ c.time + 1 + nw + ws.length ≤ maxTime then
        ramExec (spec := spec) w p maxTime
          { pc := c.pc + 1
            data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem o ws⟩
            time := c.time + 1 + nw + ws.length
            queries := c.queries + 1
            touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
              Finset.Ico o (o + ws.length) }
      else pure none) := by
  rw [ramExec_step w p maxTime c (by pm_omega)]
  unfold ramStepWithin ramStep
  simp only [hp, show c.time + ramInstrPreCost w RAMMacros.none (.query ptr len out outLen) c.data.regs ≤ maxTime by
      dsimp [ramInstrPreCost]
      pm_omega, ↓reduceIte, hFitQ, hDec, bind_assoc]
  refine bind_congr fun ans => ?_
  by_cases h1 : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q : spec.Domain, spec.Range q)).length ∧
      Fits w (c.data.regs out +
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q : spec.Domain, spec.Range q))).length)
  · by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q : spec.Domain, spec.Range q))).length ≤ maxTime
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

theorem wordsFor_pos_eq {w L : ℕ} (hw : 0 < w) (hL : 0 < L) :
    wordsFor w L = (L - 1) / w + 1 := by
  unfold wordsFor
  split_ifs with h0
  · pm_omega
  · rw [show L + w - 1 = (L - 1) + w by pm_omega, Nat.add_div_right _ hw]

theorem wordsFor_le_div_succ (w L : ℕ) : wordsFor w L ≤ L / w + 1 := by
  by_cases hw : w = 0
  · subst hw
    unfold wordsFor
    split_ifs
    all_goals simp
  · by_cases hL : L = 0
    · subst hL
      simp only [wordsFor, hw, ↓reduceIte, Nat.zero_add]
      rw [Nat.div_eq_of_lt (by pm_omega)]
      simp
    · rw [wordsFor_pos_eq (Nat.pos_of_ne_zero hw) (Nat.pos_of_ne_zero hL)]
      exact Nat.add_le_add_right (Nat.div_le_div_right (by pm_omega)) 1

theorem div_add_one_le_wordsFor_add_one {w L cap : ℕ} (hw : 0 < w) (h : L ≤ cap) :
    L / w + 1 ≤ wordsFor w cap + 1 := by
  by_cases hL : L = 0
  · subst hL
    simp
  · rw [wordsFor_pos_eq hw (by pm_omega)]
    have hDiv := Nat.div_le_div_right (c := w) (by pm_omega : L ≤ (cap - 1) + w)
    rw [Nat.add_div_right _ hw] at hDiv
    pm_omega

theorem mem_base_testBit_eq {w a k : ℕ} (hw : 0 < w) (m : ℕ → ℕ) (bs : List Bool)
    (hkLen : k < bs.length) (hkW : k < w) :
    (writeWords m a (packBits w bs) a).testBit k = bs[k] := by
  have h1 := unpackWords_getElem hw (writeWords m a (packBits w bs)) a bs.length k hkLen
  rw [Nat.div_eq_of_lt hkW, Nat.add_zero, Nat.mod_eq_of_lt hkW] at h1
  have h0 := congrArg (·[k]?) (unpackWords_writeWords_packBits hw m a bs)
  rw [List.getElem?_eq_getElem (by rw [unpackWords_length hw]; exact hkLen),
    List.getElem?_eq_getElem hkLen] at h0
  exact h1.symm.trans (Option.some.inj h0)

theorem and_one_eq_testBit_zero (v : ℕ) : v &&& 1 = if v.testBit 0 then 1 else 0 := by
  simpa using and_two_pow_div v 0

theorem and_three_eq_three_iff (v : ℕ) :
    v &&& 3 = 3 ↔ (v.testBit 0 = true ∧ v.testBit 1 = true) := by
  have h3 : v &&& 3 = v % 4 := Nat.and_two_pow_sub_one_eq_mod v 2
  have hb0 : v.testBit 0 = decide (v % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    all_goals simp [h]
  have hb1 : v.testBit 1 = decide ((v / 2) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_one, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (v / 2) with h | h
    all_goals simp [h]
  rw [h3, hb0, hb1, decide_eq_true_eq, decide_eq_true_eq]
  pm_omega

end Gadgets

/-! ## §3. Registers, Memory Layout, State Invariants, and Sub-Blocks of `refuseCorrB0Transducer` -/

section TransducerSubblocks

/-- Fixed register count (`22`) for `refuseCorrB0Transducer`. -/
abbrev rRefuse : ℕ := 22

@[expose] def regZ     : Fin rRefuse := ⟨0,  by decide⟩
@[expose] def regO     : Fin rRefuse := ⟨1,  by decide⟩
@[expose] def regWidth : Fin rRefuse := ⟨2,  by decide⟩
@[expose] def regEpA   : Fin rRefuse := ⟨3,  by decide⟩
@[expose] def regEpB   : Fin rRefuse := ⟨4,  by decide⟩
@[expose] def regIdxA  : Fin rRefuse := ⟨5,  by decide⟩
@[expose] def regIdxB  : Fin rRefuse := ⟨6,  by decide⟩
@[expose] def regCnt   : Fin rRefuse := ⟨7,  by decide⟩
@[expose] def regHeap  : Fin rRefuse := ⟨8,  by decide⟩
@[expose] def regQLen  : Fin rRefuse := ⟨9,  by decide⟩
@[expose] def regTag   : Fin rRefuse := ⟨10, by decide⟩
@[expose] def regParty : Fin rRefuse := ⟨11, by decide⟩
@[expose] def regOutB  : Fin rRefuse := ⟨12, by decide⟩
@[expose] def regAnsL  : Fin rRefuse := ⟨13, by decide⟩
@[expose] def regCurB  : Fin rRefuse := ⟨14, by decide⟩
@[expose] def regP1    : Fin rRefuse := ⟨15, by decide⟩
@[expose] def regP2    : Fin rRefuse := ⟨16, by decide⟩
@[expose] def regL1    : Fin rRefuse := ⟨17, by decide⟩
@[expose] def regLoop  : Fin rRefuse := ⟨18, by decide⟩
@[expose] def regS1    : Fin rRefuse := ⟨19, by decide⟩
@[expose] def regS2    : Fin rRefuse := ⟨20, by decide⟩
@[expose] def regS3    : Fin rRefuse := ⟨21, by decide⟩

/-- Wire specification for `refuseCorrB0Transducer`, parametric in any primitive oracle `Prim`
(`rfl`-equal to `advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()` when `Prim = sessPrimSpec ℓ Pt`). -/
@[expose] def refuseWire {ιP : Type} (Prim : OracleSpec ιP) (ℓ : ℕ) :
    TransducerWireSpec (SessG ℓ) (Prim + SessG ℓ) (unifSpec + (Prim + SessG ℓ))
      Unit Unit Bool Bool where
  cIn := nativeWire ()
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := gameOf (SessG ℓ)
  bridge := unifBridge (Prim + SessG ℓ)

/-- Static buffer and budget parameters for `refuseCorrB0Transducer`. -/
structure RefuseParams where
  ctCap : ℕ
  w : ℕ
  n : ℕ
  nAns : ℕ
  q : ℕ

namespace RefuseParams

@[expose] def inEnd (M : RefuseParams) : ℕ := 1 + wordsFor M.w M.n + 2
@[expose] def qBufBase (M : RefuseParams) : ℕ := M.inEnd
@[expose] def pairBufBase (M : RefuseParams) : ℕ := M.qBufBase + wordsFor M.w (1 + M.n) + 2
@[expose] def outBufBase (M : RefuseParams) : ℕ :=
  M.pairBufBase + wordsFor M.w (1 + M.n + M.nAns) + 2
@[expose] def scratchCBase (M : RefuseParams) : ℕ := M.outBufBase + wordsFor M.w M.nAns + 2
@[expose] def transBase (M : RefuseParams) : ℕ := M.scratchCBase + wordsFor M.w M.ctCap + 2
@[expose] def arenaBase (M : RefuseParams) : ℕ := M.transBase + 6 * M.q + 2
@[expose] def memTop (M : RefuseParams) : ℕ :=
  M.arenaBase + M.q * (wordsFor M.w M.ctCap + 1) + 2

/-- Step budget per `handleP` invocation (`tStep`). -/
@[expose] def stepBudget (M : RefuseParams) : ℕ :=
  64 * (M.n + M.nAns) + 32 * M.ctCap + M.q * (64 + 8 * wordsFor M.w M.ctCap) + 512

/-- Addressability and width side conditions on `M` relative to `bankSize`. -/
structure BoundsOK (M : RefuseParams) (bankSize : ℕ) : Prop where
  w_ge : 64 ≤ M.w
  w_le : M.w ≤ 192
  nAns_pos : 1 ≤ M.nAns
  mem_le : M.memTop ≤ bankSize
  bank_le : bankSize ≤ 2 ^ (M.w - 4)
  bits_fit : 1 + M.n + M.nAns + M.ctCap + 16 < 2 ^ M.w

theorem BoundsOK.hw_pos {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) : 0 < M.w := by
  have := h.w_ge; pm_omega

theorem BoundsOK.bank_lt_pow {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) :
    bankSize < 2 ^ M.w := by
  have hw := h.w_ge
  have hb := h.bank_le
  have hlt : 2 ^ (M.w - 4) < 2 ^ M.w := Nat.pow_lt_pow_right (by decide) (by pm_omega)
  pm_omega

theorem BoundsOK.memTop_fits {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) :
    Fits M.w M.memTop := by
  have := h.mem_le; have := h.bank_lt_pow; unfold Fits; pm_omega

theorem BoundsOK.fit_const {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) {v : ℕ}
    (hv : v ≤ 16) : Fits M.w v :=
  lt_of_le_of_lt hv (lt_of_lt_of_le (by decide : 16 < 2 ^ 64)
    (Nat.pow_le_pow_right (by decide) h.w_ge))

theorem BoundsOK.fit_le_top {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) {v : ℕ}
    (hv : v ≤ M.memTop) : Fits M.w v :=
  lt_of_le_of_lt hv h.memTop_fits

theorem BoundsOK.lt_bank {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) {v : ℕ}
    (hv : v < M.memTop) : v < bankSize :=
  lt_of_lt_of_le hv h.mem_le

theorem BoundsOK.bases_lt {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) :
    M.inEnd < M.memTop ∧ M.qBufBase < M.memTop ∧ M.pairBufBase < M.memTop ∧
    M.outBufBase + wordsFor M.w M.nAns < M.scratchCBase ∧ M.outBufBase + 1 < M.memTop ∧
    M.scratchCBase < M.memTop ∧ M.transBase + 6 * M.q < M.arenaBase ∧
    M.arenaBase ≤ M.memTop := by
  have _ := h.mem_le
  unfold memTop arenaBase transBase scratchCBase outBufBase pairBufBase qBufBase inEnd; pm_omega

private theorem BoundsOK.chain {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize) :
    1 + wordsFor M.w M.n + 2 = M.inEnd ∧ M.inEnd = M.qBufBase ∧
    M.qBufBase + wordsFor M.w (1 + M.n) + 2 = M.pairBufBase ∧
    M.pairBufBase + wordsFor M.w (1 + M.n + M.nAns) + 2 = M.outBufBase ∧
    M.outBufBase + wordsFor M.w M.nAns + 2 = M.scratchCBase ∧
    M.scratchCBase + wordsFor M.w M.ctCap + 2 = M.transBase ∧
    M.transBase + 6 * M.q + 2 = M.arenaBase ∧
    M.arenaBase + M.q * (wordsFor M.w M.ctCap + 1) + 2 = M.memTop ∧
    M.memTop ≤ bankSize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.mem_le⟩

private theorem BoundsOK.fit_bits {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize)
    {v : ℕ} (hv : v ≤ 1 + M.n + M.nAns + M.ctCap + 16) : Fits M.w v :=
  lt_of_le_of_lt hv h.bits_fit

private theorem BoundsOK.fit_partyBit {M : RefuseParams} {bankSize : ℕ} (h : M.BoundsOK bankSize)
    (P : Party) : Fits M.w (partyBit P) :=
  h.fit_const (le_of_lt (lt_trans (partyBit_lt_two P) (by decide)))

end RefuseParams

private abbrev persistRegs : List (Fin rRefuse) :=
  [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap]

local macro "blk_nowr" "(" xs:ident+ ")" : tactic =>
  `(tactic| (
    intro rg hrg
    unfold $xs*
    simp [blkWritesReg, instrWritesReg]
    revert rg hrg
    decide))

local macro "blk_ns" "(" xs:ident+ ")" : tactic =>
  `(tactic| (
    unfold $xs*
    simp [blkNoStore, instrIsStore]))

local macro "rseg" "[" xs:term,* "]" : tactic =>
  `(tactic| seg_simp [List.cons_append, List.nil_append, regZ, regO, regWidth, regEpA, regEpB,
    regIdxA, regIdxB, regCnt, regHeap, regQLen, regTag, regParty, regOutB, regAnsL, regCurB,
    regP1, regP2, regL1, regLoop, regS1, regS2, regS3, $xs,*])

private theorem reg_frame_trans {S₁ S₂ : List (Fin rRefuse)} {r₁ r₂ r₃ : Fin rRefuse → ℕ}
    (hSub : ∀ rg ∈ S₁, rg ∉ S₂ := by decide) (h1 : ∀ rg, rg ∉ S₂ → r₁ rg = r₂ rg)
    (h2 : ∀ rg ∈ S₁, r₂ rg = r₃ rg) : ∀ rg ∈ S₁, r₁ rg = r₃ rg :=
  fun rg hrg => (h1 rg (hSub rg hrg)).trans (h2 rg hrg)

private theorem reg_frame_comp {W₁ W₂ W : List (Fin rRefuse)} {r₁ r₂ r₃ : Fin rRefuse → ℕ}
    (h1 : ∀ rg, rg ∉ W₁ → r₁ rg = r₂ rg) (h2 : ∀ rg, rg ∉ W₂ → r₂ rg = r₃ rg)
    (hSub1 : ∀ x ∈ W₁, x ∈ W := by decide) (hSub2 : ∀ x ∈ W₂, x ∈ W := by decide) :
    ∀ rg, rg ∉ W → r₁ rg = r₃ rg :=
  fun rg hrg => (h1 rg fun h => hrg (hSub1 rg h)).trans (h2 rg fun h => hrg (hSub2 rg h))

private theorem mem_outBuf_and1_eq {M : RefuseParams} {bankSize : ℕ} (hB : M.BoundsOK bankSize)
    {m_mid : ℕ → ℕ} {outBits : List Bool} {b0 : Bool} {rest : List Bool}
    (hOut : outBits = b0 :: rest) :
    writeWords m_mid M.outBufBase (packBits M.w outBits) M.outBufBase &&& 1 =
      if b0 then 1 else 0 := by
  have hw := hB.w_ge
  rw [and_one_eq_testBit_zero, mem_base_testBit_eq hB.hw_pos m_mid outBits
    (hOut ▸ Nat.zero_lt_succ _) (by pm_omega)]
  simp [hOut]

private theorem mem_outBuf_and3_eq_three {M : RefuseParams} {bankSize : ℕ}
    (hB : M.BoundsOK bankSize) {m_mid : ℕ → ℕ} {outBits rest : List Bool}
    (hOut : outBits = true :: true :: rest) :
    writeWords m_mid M.outBufBase (packBits M.w outBits) M.outBufBase &&& 3 = 3 := by
  have hw := hB.w_ge
  rw [and_three_eq_three_iff,
    mem_base_testBit_eq hB.hw_pos m_mid outBits (hOut ▸ Nat.zero_lt_succ _) (by pm_omega),
    mem_base_testBit_eq hB.hw_pos m_mid outBits (hOut ▸ Nat.succ_lt_succ (Nat.zero_lt_succ _))
      (by pm_omega)]
  simp [hOut]

private theorem unpackWords_outBuf_of_lt_trans {M : RefuseParams} {bankSize : ℕ}
    (hB : M.BoundsOK bankSize) {m₁ m₂ : ℕ → ℕ} {outBits : List Bool}
    (hoLen : outBits.length ≤ M.nAns) (hEq : ∀ a < M.transBase, m₁ a = m₂ a) :
    unpackWords M.w m₁ M.outBufBase outBits.length =
      unpackWords M.w m₂ M.outBufBase outBits.length := by
  have hC := hB.chain
  have hWF := wordsFor_mono M.w hoLen
  exact unpackWords_congr M.w M.outBufBase outBits.length fun i hi => hEq _ (by pm_omega)

private theorem packBits_singleton_bool {w : ℕ} (hw : 0 < w) (b : Bool) :
    packBits w [b] = [if b then 1 else 0] := by
  have hLen1 : (packBits w [b]).length = 1 := by
    rw [packBits_length hw, wordsFor_pos_eq hw (by simp)]
    simp
  have h0 := packBits_getElem (w := w) [b] 0 (hLen1.symm ▸ Nat.zero_lt_one)
  rw [Nat.zero_mul, List.drop_zero, List.take_of_length_le (by exact hw)] at h0
  rcases hpk : packBits w [b] with _ | ⟨v, _ | _⟩
  · simp [hpk] at hLen1
  · simp only [hpk, List.getElem_cons_zero] at h0
    refine congrArg (· :: []) ?_
    cases b
    all_goals simpa [bitsToNat] using h0
  · simp [hpk] at hLen1

private theorem writeWords_outBuf_memHi {M : RefuseParams} {bankSize : ℕ} (hB : M.BoundsOK bankSize)
    {outBits : List Bool} (hoLen : outBits.length ≤ M.nAns) {m_mid m_snap : ℕ → ℕ}
    (hMid : ∀ a, M.transBase ≤ a → m_mid a = m_snap a) (a : ℕ) (ha : M.transBase ≤ a) :
    writeWords m_mid M.outBufBase (packBits M.w outBits) a = m_snap a := by
  refine (writeWords_out _ _ _ _ (Or.inr ?_)).trans (hMid a ha)
  rw [packBits_length hB.hw_pos]
  have := wordsFor_mono M.w hoLen
  dsimp [RefuseParams.transBase, RefuseParams.scratchCBase] at ha
  pm_omega

/-- Worst-case snapshot invariant for `refuseCorrB0Transducer` with `qRem` queries remaining. -/
structure LoopInv (M : RefuseParams) (bankSize qRem : ℕ) (snap : RAMSnapshot rRefuse) : Prop where
  z_eq : snap.data.regs regZ = 0
  o_eq : snap.data.regs regO = 1
  w_eq : snap.data.regs regWidth = M.w
  epA_lt : snap.data.regs regEpA < 2 ^ M.w
  epB_lt : snap.data.regs regEpB < 2 ^ M.w
  idxA_le : snap.data.regs regIdxA + qRem ≤ M.q
  idxB_le : snap.data.regs regIdxB + qRem ≤ M.q
  cnt_le : snap.data.regs regCnt + qRem ≤ M.q
  heap_ge : M.arenaBase ≤ snap.data.regs regHeap
  heap_le : snap.data.regs regHeap ≤
    M.arenaBase + (M.q - qRem) * (wordsFor M.w M.ctCap + 1)
  touched_lt : ∀ a ∈ snap.touched, a < bankSize
  live_valid : ∀ j < snap.data.regs regCnt,
    snap.data.mem (M.transBase + 6 * j) = 1 →
      snap.data.mem (M.transBase + 6 * j + 2) < 2 ^ M.w ∧
      snap.data.mem (M.transBase + 6 * j + 4) ≤ M.ctCap ∧
      M.arenaBase ≤ snap.data.mem (M.transBase + 6 * j + 5) ∧
      snap.data.mem (M.transBase + 6 * j + 5) +
        wordsFor M.w (snap.data.mem (M.transBase + 6 * j + 4)) ≤ snap.data.regs regHeap

/-- Honest observational snapshot invariant tying `snap` to `(es, rs)`. -/
structure HonestInv (M : RefuseParams) (bankSize qRem : ℕ)
    (es : List TransRec) (rs : RefuseState Bytes) (snap : RAMSnapshot rRefuse) : Prop extends
    LoopInv M bankSize qRem snap where
  epA_eq : snap.data.regs regEpA = rs.epoch .A
  epB_eq : snap.data.regs regEpB = rs.epoch .B
  epA_half : rs.epoch .A + qRem < 2 ^ (M.w - 1)
  epB_half : rs.epoch .B + qRem < 2 ^ (M.w - 1)
  idxA_eq : snap.data.regs regIdxA = rs.idx .A
  idxB_eq : snap.data.regs regIdxB = rs.idx .B
  cnt_eq : snap.data.regs regCnt = es.length
  trans_eq : recsToTrans es = rs.trans
  table_eq : ∀ j (hj : j < es.length),
    let e := es[j]
    let addr := M.transBase + 6 * j
    e.pos.epoch + qRem < 2 ^ (M.w - 1) ∧
    snap.data.mem addr = (if e.alive then 1 else 0) ∧
    snap.data.mem (addr + 1) = partyBit e.pos.sender ∧
    snap.data.mem (addr + 2) = e.pos.epoch ∧
    snap.data.mem (addr + 3) = e.pos.idx ∧
    (e.alive = true →
      (BitCodec.encode e.ct).length ≤ M.ctCap ∧
      snap.data.mem (addr + 4) = (BitCodec.encode e.ct).length ∧
      M.arenaBase ≤ snap.data.mem (addr + 5) ∧
      snap.data.mem (addr + 5) + wordsFor M.w (BitCodec.encode e.ct).length ≤
        snap.data.regs regHeap ∧
      ∀ (hw : 0 < M.w) i (hi : i < wordsFor M.w (BitCodec.encode e.ct).length),
        snap.data.mem (snap.data.mem (addr + 5) + i) =
          (packBits M.w (BitCodec.encode e.ct))[i]'(by
            rw [packBits_length hw]; exact hi))

private theorem zow_of_persist {M : RefuseParams} {bankSize qRem : ℕ}
    {snap : RAMSnapshot rRefuse} {r : Fin rRefuse → ℕ}
    (hLoop : LoopInv M bankSize qRem snap) (hRegs : ∀ rg ∈ persistRegs, r rg = snap.data.regs rg) :
    r regZ = 0 ∧ r regO = 1 ∧ r regWidth = M.w :=
  ⟨(hRegs regZ (by decide)).trans hLoop.z_eq,
   (hRegs regO (by decide)).trans hLoop.o_eq,
   (hRegs regWidth (by decide)).trans hLoop.w_eq⟩

private abbrev ArmPost {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RefuseParams) (bankSize qRem maxTime exitPC : ℕ) (p : RAMProgram rRefuse)
    (outBits : List Bool) (tcBound : Finset ℕ) (dt : ℕ)
    (honPost : RAMCfg rRefuse → Prop) (c : RAMCfg rRefuse) : Prop :=
  ∃ c' : RAMCfg rRefuse,
    ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
    c'.pc = exitPC ∧ c'.data.regs regOutB = M.outBufBase ∧
    c'.data.regs regAnsL = outBits.length ∧
    unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧
    c'.queries = c.queries ∧ c'.touched ⊆ tcBound ∧ c'.time ≤ c.time + dt ∧
    (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
    honPost c'

private theorem ArmPost.trans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {M : RefuseParams} {bankSize qRem maxTime exitPC dt dt₂ : ℕ} {p : RAMProgram rRefuse}
    {outBits : List Bool} {tc₁ tc₂ : Finset ℕ} {H₁ H₂ : RAMCfg rRefuse → Prop}
    {c c₁ : RAMCfg rRefuse}
    (hs : ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c₁)
    (hq : c₁.queries = c.queries)
    (hArm : ArmPost spec M bankSize qRem maxTime exitPC p outBits tc₁ dt₂ H₁ c₁)
    (hTc : tc₁ ⊆ tc₂) (hTime : c₁.time + dt₂ ≤ c.time + dt) (hH : ∀ c', H₁ c' → H₂ c') :
    ArmPost spec M bankSize qRem maxTime exitPC p outBits tc₂ dt H₂ c :=
  let ⟨c', hs', hpc', hOB', hAL', hUnp', hq', htc', ht', hLp', hH'⟩ := hArm
  ⟨c', hs.trans hs', hpc', hOB', hAL', hUnp', hq'.trans hq, htc'.trans hTc,
    le_trans ht' hTime, hLp', hH c' hH'⟩

/-- `initP` (`10` instructions, `10` steps, `0` queries). -/
@[expose] def initProg (M : RefuseParams) : RAMProgram rRefuse :=
  [ .const regZ 0,
    .const regO 1,
    .const regWidth M.w,
    .const regEpA 0,
    .const regEpB 0,
    .const regIdxA 0,
    .const regIdxB 0,
    .const regCnt 0,
    .const regHeap M.arenaBase,
    .halt regZ regZ ]

@[simp] theorem initProg_length (M : RefuseParams) : (initProg M).length = 10 := rfl

theorem initProg_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize maxTime : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hTime : 11 ≤ maxTime) :
    ∃ (c₀ c' : RAMCfg rRefuse),
      ramLoad M.w (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) = some c₀ ∧
      ramExec (spec := spec) M.w (initProg M) maxTime c₀ = pure (some ([], c')) ∧
      c'.time ≤ 11 ∧
      c'.queries = 0 ∧
      HonestInv M bankSize M.q [] {} ⟨c'.data, c'.touched⟩ := by
  have hC := hB.chain
  have h0Fit : Fits M.w 0 := hB.fit_const (by decide)
  have hw0 : wordsFor M.w 0 = 0 := by
    simp [wordsFor, Nat.ne_of_gt hB.hw_pos, Nat.div_eq_of_lt (Nat.sub_lt hB.hw_pos Nat.zero_lt_one)]
  let c₀ : RAMCfg rRefuse :=
    { pc := 0, data := ⟨(RAMData.zero rRefuse).regs, writeWords (RAMData.zero rRefuse).mem 0 [0]⟩
      time := 0, queries := 0, touched := ∅ ∪ Finset.range 1 }
  have hLoad : ramLoad M.w (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) = some c₀ := by
    change ramLoad M.w (RAMSnapshot.empty rRefuse) [] = some c₀
    simp [ramLoad, packBits_nil, c₀, h0Fit, hB.fit_const (by decide : 1 ≤ 16), RAMSnapshot.empty]
  obtain ⟨c₉, hSeg, hq9, ht9,
      ⟨hPc9, hTch9, hZ9, hO9, hW9, hEpA9, hEpB9, hIdxA9, hIdxB9, hCnt9, hHeap9⟩, _⟩ :=
    runSeg_step_le (spec := spec) (w := M.w) (basePC := 0) (maxTime := maxTime)
      (p := initProg M) (seg := initProg M) persistRegs
      (fun pc d tc => pc = 9 ∧ tc = c₀.touched ∧ d.regs regZ = 0 ∧ d.regs regO = 1 ∧
        d.regs regWidth = M.w ∧ d.regs regEpA = 0 ∧ d.regs regEpB = 0 ∧ d.regs regIdxA = 0 ∧
        d.regs regIdxB = 0 ∧ d.regs regCnt = 0 ∧ d.regs regHeap = M.arenaBase)
      (fun _ hi => by simp [List.getElem?_eq_getElem hi]) (by blk_nowr (initProg)) 9 c₀ rfl
      (by
        dsimp only [c₀]
        pm_omega)
      ⟨9, le_rfl, by
        rseg [c₀, initProg, h0Fit, hB.fit_const (by decide : 1 ≤ 16),
          show Fits M.w M.w from Nat.lt_two_pow_self,
          hB.fit_le_top (by pm_omega : M.arenaBase ≤ M.memTop)]⟩
  dsimp only [c₀] at ht9
  have hs9 := exec_halt (spec := spec) (w := M.w) (maxTime := maxTime) (p := initProg M)
    (ptr := regZ) (len := regZ) c₉ (hPc9.symm ▸ rfl) (by simpa [hZ9, hw0] using h0Fit)
    (by
      rw [hZ9, hw0]
      pm_omega)
  rw [hZ9, unpackWords_zero] at hs9
  have hQHalf : M.q < 2 ^ (M.w - 1) := by
    have := hB.bank_le
    have := hB.w_ge
    have : 2 ^ (M.w - 4) < 2 ^ (M.w - 1) := Nat.pow_lt_pow_right (by decide) (by pm_omega)
    pm_omega
  exact ⟨c₀, _, hLoad, hSeg.trans hs9, by
      dsimp only [c₀] at ht9 ⊢
      rw [hw0]
      pm_omega, hq9,
    { z_eq := hZ9
      o_eq := hO9
      w_eq := hW9
      epA_lt := hEpA9.symm ▸ h0Fit
      epB_lt := hEpB9.symm ▸ h0Fit
      idxA_le := by simp [hIdxA9]
      idxB_le := by simp [hIdxB9]
      cnt_le := by simp [hCnt9]
      heap_ge := hHeap9.symm ▸ le_rfl
      heap_le := by simp [hHeap9]
      touched_lt := fun a ha => by
        simp only [hTch9, c₀, hw0, Nat.add_zero, Finset.Ico_self, Finset.union_empty,
          Finset.empty_union, Finset.mem_range] at ha
        exact hB.lt_bank (by pm_omega)
      live_valid := fun _ hj => absurd (hCnt9 ▸ hj) (Nat.not_lt_zero _)
      epA_eq := hEpA9
      epB_eq := hEpB9
      epA_half := by simpa using hQHalf
      epB_half := by simpa using hQHalf
      idxA_eq := hIdxA9
      idxB_eq := hIdxB9
      cnt_eq := hCnt9
      trans_eq := rfl
      table_eq := fun _ hj => absurd hj (Nat.not_lt_zero _) }⟩

/-- `finishP` (`6` instructions, `7` steps, `0` queries). -/
@[expose] def finProg (M : RefuseParams) : RAMProgram rRefuse :=
  [ .const regP1 1,
    .load regS1 regP1,
    .bin .and regS1 regS1 regO,
    .const regOutB M.outBufBase,
    .store regOutB regS1,
    .halt regOutB regO ]

@[simp] theorem finProg_length (M : RefuseParams) : (finProg M).length = 6 := rfl

theorem finProg_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize qRem maxTime : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hInv : LoopInv M bankSize qRem snap)
    (b : Bool) (hTime : 8 ≤ maxTime) :
    ∃ (c₀ c' : RAMCfg rRefuse),
      ramLoad M.w snap (BitCodec.encode b) = some c₀ ∧
      ramExec (spec := spec) M.w (finProg M) maxTime c₀ = pure (some ([b], c')) ∧
      c'.time ≤ 8 ∧
      c'.queries = 0 ∧
      (∀ a ∈ c'.touched, a < bankSize) := by
  have hC := hB.chain
  let bNat := if b then 1 else 0
  have hPackB : packBits M.w [b] = [bNat] := packBits_singleton_bool hB.hw_pos b
  let c₀ : RAMCfg rRefuse :=
    { pc := 0, data := ⟨snap.data.regs, writeWords snap.data.mem 0 [1, bNat]⟩
      time := 0, queries := 0, touched := snap.touched ∪ Finset.range 2 }
  have hLoad : ramLoad M.w snap (BitCodec.encode b) = some c₀ := by
    change ramLoad M.w snap [b] = some c₀
    simp [ramLoad, hPackB, c₀, hB.fit_const (by decide : 1 ≤ 16), hB.fit_const (by decide : 2 ≤ 16)]
  have hMem1 : c₀.data.mem 1 = bNat := by simp [c₀, writeWords_cons, writeWords_nil, Function.update]
  have hAndB : bNat &&& 1 = bNat := by
    cases b
    all_goals decide
  have hO0 : c₀.data.regs regO = 1 := hInv.o_eq
  obtain ⟨c₅, hSeg, hq5, ht5, ⟨hPc5, hOB5, hO5, hMem5, hTch5⟩, _⟩ :=
    runSeg_step_le (spec := spec) (w := M.w) (basePC := 0) (maxTime := maxTime)
      (p := finProg M) (seg := finProg M) [regP1, regS1, regOutB]
      (fun pc d tc => pc = 5 ∧ d.regs regOutB = M.outBufBase ∧ d.regs regO = 1 ∧
        d.mem = Function.update c₀.data.mem M.outBufBase bNat ∧
        tc = insert M.outBufBase (insert 1 c₀.touched))
      (fun _ hi => by simp [List.getElem?_eq_getElem hi]) (by blk_nowr (finProg)) 5 c₀ rfl
      (by
        dsimp only [c₀]
        pm_omega)
      ⟨5, le_rfl, by
        rseg [c₀, finProg, hB.fit_const (by decide : 1 ≤ 16),
          hB.fit_le_top (by pm_omega : M.outBufBase ≤ M.memTop), hMem1, hO0, hAndB,
          hB.fit_const (by
            cases b
            all_goals decide : bNat ≤ 16)]⟩
  dsimp only [c₀] at ht5
  have hWF1 : wordsFor M.w 1 = 1 := by rw [wordsFor_pos_eq hB.hw_pos (by decide), Nat.sub_self, Nat.zero_div]
  have hs5 := exec_halt (spec := spec) (w := M.w) (maxTime := maxTime) (p := finProg M)
    (ptr := regOutB) (len := regO) c₅ (hPc5.symm ▸ rfl)
    (by
      rw [hOB5, hO5, hWF1]
      exact hB.fit_le_top (by pm_omega))
    (by
      rw [hO5, hWF1]
      pm_omega)
  have hUnp5 : unpackWords M.w c₅.data.mem (c₅.data.regs regOutB) (c₅.data.regs regO) = [b] := by
    rw [hOB5, hO5, hMem5, show Function.update c₀.data.mem M.outBufBase bNat =
        writeWords c₀.data.mem M.outBufBase [bNat] by rw [writeWords_cons, writeWords_nil], ← hPackB]
    exact unpackWords_writeWords_packBits hB.hw_pos c₀.data.mem M.outBufBase [b]
  rw [hUnp5] at hs5
  refine ⟨c₀, _, hLoad, hSeg.trans hs5, by
      dsimp only
      rw [hO5, hWF1]
      pm_omega, hq5, fun a ha => ?_⟩
  rw [hOB5, hO5, hWF1, hTch5] at ha
  simp only [c₀, Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico] at ha
  rcases ha with ((rfl | rfl | (ha0 | haR)) | haI)
  case inl.inr.inr.inl => exact hInv.touched_lt a ha0
  all_goals exact hB.lt_bank (by pm_omega)

/-- Numeric tag classifier for `(SessG ℓ).Domain`:
`3 = corr`, `2 = inject`, `1 = deliver`, `0 = transmit | chall`. -/
@[expose] def sessQueryTag {ℓ : ℕ} : (SessG ℓ).Domain → ℕ
  | .inr _ => 3
  | .inl (.inr _) => 2
  | .inl (.inl (.inr _)) => 1
  | .inl (.inl (.inl _)) => 0

/-- Party projection on `(SessG ℓ).Domain`. -/
@[expose] def sessQueryParty {ℓ : ℕ} : (SessG ℓ).Domain → Party
  | .inr P => P
  | .inl (.inr (P, _)) => P
  | .inl (.inl (.inr (P, _))) => P
  | .inl (.inl (.inl (.inr (P, _, _, _)))) => P
  | .inl (.inl (.inl (.inl (P, _, _)))) => P

/-- Sub-block 1 (`29` instructions): parse `(regQLen, regTag, regParty)` from `mem[0]` and
`mem[1]` (`≤ 16` steps, `0` queries). -/
@[expose] def parseTagCode (basePC : ℕ) : RAMProgram rRefuse :=
  [ .load regQLen regZ,
    .load regL1 regO,
    .bin .and regS1 regL1 regO,
    .branch (.eq regS1 regZ) (basePC + 9),
    .const regTag 3,
    .const regS2 2,
    .bin .and regParty regL1 regS2,
    .bin .div regParty regParty regS2,
    .jump (basePC + 29),
    .const regS2 2,
    .bin .and regS1 regL1 regS2,
    .branch (.eq regS1 regZ) (basePC + 17),
    .const regTag 2,
    .const regS2 4,
    .bin .and regParty regL1 regS2,
    .bin .div regParty regParty regS2,
    .jump (basePC + 29),
    .const regS2 4,
    .bin .and regS1 regL1 regS2,
    .branch (.eq regS1 regZ) (basePC + 25),
    .const regTag 1,
    .const regS2 8,
    .bin .and regParty regL1 regS2,
    .bin .div regParty regParty regS2,
    .jump (basePC + 29),
    .const regTag 0,
    .const regS2 16,
    .bin .and regParty regL1 regS2,
    .bin .div regParty regParty regS2 ]

@[simp] theorem parseTagCode_length (basePC : ℕ) : (parseTagCode basePC).length = 29 := rfl

theorem parseTagCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ w maxTime : ℕ} {p : RAMProgram rRefuse} {basePC : ℕ}
    (hw : 64 ≤ w)
    (hProg : ProgAt p basePC (parseTagCode basePC))
    (m0 : ℕ → ℕ) (gq : (SessG ℓ).Domain) (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZ = 0) (hO : c.data.regs regO = 1)
    (hMem : c.data.mem = writeWords m0 0
      ((BitCodec.encode gq).length :: packBits w (BitCodec.encode gq)))
    (hTime : c.time + 16 ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 29 ∧
      c'.data.mem = c.data.mem ∧
      c'.data.regs regQLen = (BitCodec.encode gq).length ∧
      c'.data.regs regTag = sessQueryTag gq ∧
      c'.data.regs regParty = partyBit (sessQueryParty gq) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ {0, 1} ∧
      c'.time ≤ c.time + 16 ∧
      ∀ rg : Fin rRefuse, rg ∉ [regQLen, regL1, regTag, regParty, regS1, regS2] →
        c'.data.regs rg = c.data.regs rg := by
  have hFitConst : ∀ v ≤ 16, Fits w v := fun v hv =>
    lt_of_le_of_lt hv (lt_of_lt_of_le (by decide : 16 < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw))
  have hFitPB : ∀ P : Party, Fits w (partyBit P) := fun P =>
    hFitConst _ (le_of_lt (lt_trans (partyBit_lt_two P) (by decide)))
  have hMem0 : c.data.mem 0 = (BitCodec.encode gq).length := by
    rw [hMem, writeWords_cons, writeWords_out _ _ _ _ (Or.inl (by decide))]
    simp
  let w1 := c.data.mem 1
  have hAndPow : ∀ {pre rest : List Bool}, BitCodec.encode gq = pre ++ rest →
      ∀ (k : ℕ) (hk : k < pre.length), k < 5 → w1 &&& 2 ^ k = if pre[k] then 2 ^ k else 0 := by
    intro pre rest hEnc k hk _
    have hk' : k < (BitCodec.encode gq).length := by
      rw [hEnc, List.length_append]
      pm_omega
    have htb : w1.testBit k = pre[k] := by
      have h1 : w1 = writeWords (Function.update m0 0 (BitCodec.encode gq).length) 1
          (packBits w (BitCodec.encode gq)) 1 := by
        dsimp [w1]
        rw [hMem, writeWords_cons]
      rw [h1, mem_base_testBit_eq (by pm_omega) _ (BitCodec.encode gq) hk' (by pm_omega)]
      simp only [hEnc, List.getElem_append_left hk]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hjk : j = k
    · subst hjk
      rw [htb, Nat.testBit_two_pow_self, Bool.and_true]
      cases pre[j]
      all_goals simp
    · rw [Nat.testBit_two_pow_of_ne (Ne.symm hjk), Bool.and_false]
      cases pre[k]
      all_goals simp [Nat.testBit_two_pow_of_ne (Ne.symm hjk)]
  have hPBit : ∀ (P : Party) {pre rest : List Bool} (hEnc : BitCodec.encode gq = pre ++ rest)
      (k : ℕ) (hk : k < pre.length) (h5 : k < 5),
      pre[k] = (P == .B) → (w1 &&& 2 ^ k) / 2 ^ k = partyBit P := by
    intro P pre rest hEnc k hk h5 h
    rw [hAndPow hEnc k hk h5, h]
    cases P
    all_goals simp [partyBit, Nat.div_self (Nat.two_pow_pos k)]
  have hAndFits : ∀ k ≤ 16, Fits w (w1 &&& k) := fun k hk => hFitConst _ (le_trans Nat.and_le_right hk)
  obtain ⟨c', hs, hmem, hq, ht, ⟨hpc', hql, htg, hpt, htch⟩, hfr⟩ :=
    runSeg_step_noStore_le (spec := spec) (w := w) (maxTime := maxTime)
      [regQLen, regL1, regTag, regParty, regS1, regS2]
      (fun pc d tc => pc = basePC + 29 ∧ d.regs regQLen = (BitCodec.encode gq).length ∧
        d.regs regTag = sessQueryTag gq ∧ d.regs regParty = partyBit (sessQueryParty gq) ∧
        tc = insert 1 (insert 0 c.touched))
      hProg (by blk_ns (parseTagCode)) (by blk_nowr (parseTagCode))
      16 c hpc hTime (by
        have hF0 := hFitConst 0 (by decide)
        have hF2 := hFitConst 2 (by decide)
        have hF4 := hFitConst 4 (by decide)
        have hMw1 : c.data.mem 1 = w1 := rfl
        have hSend : ∀ (P : Party) {rest : List Bool} {b3 : Bool},
            BitCodec.encode gq = [false, false, false, b3, P == .B] ++ rest →
            sessQueryTag gq = 0 → sessQueryParty gq = P →
            ∃ n ≤ 16, runSegSafe w basePC (parseTagCode basePC) n basePC c.data ∧
              let res := runSeg basePC (parseTagCode basePC) n basePC c.data c.touched
              res.1 = basePC + 29 ∧ res.2.1.regs regQLen = (BitCodec.encode gq).length ∧
              res.2.1.regs regTag = sessQueryTag gq ∧
              res.2.1.regs regParty = partyBit (sessQueryParty gq) ∧
              res.2.2 = insert 1 (insert 0 c.touched) := fun P _ _ hEnc hT0 hP0 =>
          ⟨14, by decide, by
            rseg [parseTagCode, hZ, hO, hMem0, hMw1,
              show w1 &&& 1 = 0 from hAndPow hEnc 0 (by simp) (by decide),
              show w1 &&& 2 = 0 from hAndPow hEnc 1 (by simp) (by decide),
              show w1 &&& 4 = 0 from hAndPow hEnc 2 (by simp) (by decide),
              hPBit P hEnc 4 (by simp) (by decide) rfl, hT0, hP0,
              hF0, hF2, hF4, hFitConst 16 (by decide), hAndFits 16 (by decide), hFitPB P]⟩
        rcases gq with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, ct⟩) | ⟨P, ct⟩) | P
        · exact hSend P (encode_sess_transmit P m r) rfl rfl
        · exact hSend P (encode_sess_chall P m₀ m₁ r) rfl rfl
        · have hEnc := encode_sess_deliver (ℓ := ℓ) P ct
          exact ⟨15, by decide, by
            rseg [parseTagCode, hZ, hO, hMem0, hMw1, sessQueryTag, sessQueryParty,
              show w1 &&& 1 = 0 from hAndPow hEnc 0 (by simp) (by decide),
              show w1 &&& 2 = 0 from hAndPow hEnc 1 (by simp) (by decide),
              show w1 &&& 4 = 4 from hAndPow hEnc 2 (by simp) (by decide),
              hPBit P hEnc 3 (by simp) (by decide) rfl, hF0, hFitConst 1 (by decide),
              hF2, hF4, hFitConst 8 (by decide), hAndFits 8 (by decide), hFitPB P]⟩
        · have hEnc := encode_sess_inject (ℓ := ℓ) P ct
          exact ⟨12, by decide, by
            rseg [parseTagCode, hZ, hO, hMem0, hMw1, sessQueryTag, sessQueryParty,
              show w1 &&& 1 = 0 from hAndPow hEnc 0 (by simp) (by decide),
              show w1 &&& 2 = 2 from hAndPow hEnc 1 (by simp) (by decide),
              hPBit P hEnc 2 (by simp) (by decide) rfl, hF0, hF2, hF4,
              hAndFits 4 (by decide), hFitPB P]⟩
        · have hEnc : BitCodec.encode (Sum.inr P : (SessG ℓ).Domain) = [true, P == .B] ++ [] :=
            (encode_sess_corr P).trans (List.append_nil _).symm
          exact ⟨9, by decide, by
            rseg [parseTagCode, hZ, hO, hMem0, hMw1, sessQueryTag, sessQueryParty,
              show w1 &&& 1 = 1 from hAndPow hEnc 0 (by simp) (by decide),
              hPBit P hEnc 1 (by simp) (by decide) rfl, hFitConst 1 (by decide),
              hFitConst 3 (by decide), hF2, hAndFits 2 (by decide), hFitPB P]⟩)
  refine ⟨c', hs, hpc', hmem, hql, htg, hpt, hq, fun x hx => ?_, ht, hfr⟩
  rw [htch] at hx
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
  tauto

/-- Pure early-Bob-corruption refusal predicate matching `RefuseB0.refuseCorr`. -/
@[expose] def shouldRefuseCorr {ℓ : ℕ} (epA epB : ℕ) : (SessG ℓ).Domain → Bool
  | .inr .B => (epB == 0) || decide (epA < 10)
  | _ => false

/-- Sub-block 2 (`12` instructions): check if `gq = .inr .B` with `epB = 0 ∨ epA < 10`; if so,
write `[false]` (`1` bit `0`) to `M.outBufBase` and jump directly to `exitPC`; otherwise fall
through to `basePC + 12` (`≤ 10` steps, `0` queries). -/
@[expose] def corrCheckCode (M : RefuseParams) (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .const regS2 3,
    .branch (.eq regTag regS2) (basePC + 3),
    .jump (basePC + 12),
    .branch (.eq regParty regZ) (basePC + 12),
    .branch (.eq regEpB regZ) (basePC + 8),
    .const regS2 10,
    .branch (.lt regEpA regS2) (basePC + 8),
    .jump (basePC + 12),
    .const regOutB M.outBufBase,
    .store regOutB regZ,
    .copy regAnsL regO,
    .jump exitPC ]

@[simp] theorem corrCheckCode_length (M : RefuseParams) (basePC exitPC : ℕ) :
    (corrCheckCode M basePC exitPC).length = 12 := rfl

theorem corrCheckCode_refuse {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (corrCheckCode M basePC exitPC))
    (gq : (SessG ℓ).Domain) (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZ = 0) (hO : c.data.regs regO = 1)
    (hTag : c.data.regs regTag = sessQueryTag gq)
    (hPty : c.data.regs regParty = partyBit (sessQueryParty gq))
    (hRef : shouldRefuseCorr (c.data.regs regEpA) (c.data.regs regEpB) gq = true)
    (hTime : c.time + 10 ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = exitPC ∧
      c'.data.regs regOutB = M.outBufBase ∧
      c'.data.regs regAnsL = 1 ∧
      c'.data.mem = writeWords c.data.mem M.outBufBase (packBits M.w [false]) ∧
      c'.queries = c.queries ∧
      c'.touched = insert M.outBufBase c.touched ∧
      c'.time ≤ c.time + 10 ∧
      ∀ rg : Fin rRefuse, rg ∉ [regS2, regOutB, regAnsL] → c'.data.regs rg = c.data.regs rg := by
  have hBts := hB.bases_lt
  have hFit3 := hB.fit_const (by decide : 3 ≤ 16)
  have hFit10 := hB.fit_const (by decide : 10 ≤ 16)
  have hOutFit := hB.fit_le_top (by pm_omega : M.outBufBase ≤ M.memTop)
  obtain ⟨c', hs, hq, ht, ⟨hpc', hob, hal, hmem, htch⟩, hfr⟩ :=
    runSeg_step_le (spec := spec) (w := M.w) (maxTime := maxTime) [regS2, regOutB, regAnsL]
      (fun pc d tc => pc = exitPC ∧ d.regs regOutB = M.outBufBase ∧ d.regs regAnsL = 1 ∧
        d.mem = Function.update c.data.mem M.outBufBase 0 ∧ tc = insert M.outBufBase c.touched)
      hProg (by blk_nowr (corrCheckCode)) 10 c hpc hTime (by
        rcases gq with _ | (_ | _)
        case inr.B =>
          simp only [shouldRefuseCorr, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hRef
          have hTag3 : c.data.regs regTag = 3 := by simpa [sessQueryTag] using hTag
          have hPty1 : c.data.regs regParty = 1 := by simpa [sessQueryParty, partyBit] using hPty
          by_cases hB0 : c.data.regs regEpB = 0
          · exact ⟨8, by decide, by rseg [corrCheckCode, hZ, hO, hTag3, hPty1, hB0, hFit3, hOutFit]⟩
          · have hA10 : c.data.regs regEpA < 10 := hRef.resolve_left hB0
            exact ⟨10, by decide, by
              rseg [corrCheckCode, hZ, hO, hTag3, hPty1, hB0, hA10, hFit3, hFit10, hOutFit]⟩
        all_goals simp [shouldRefuseCorr] at hRef)
  rw [packBits_singleton_bool hB.hw_pos false, writeWords_cons, writeWords_nil]
  exact ⟨c', hs, hpc', hob, hal, hmem, hq, htch, ht, hfr⟩

theorem corrCheckCode_pass {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (corrCheckCode M basePC exitPC))
    (gq : (SessG ℓ).Domain) (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZ = 0)
    (hTag : c.data.regs regTag = sessQueryTag gq)
    (hPty : c.data.regs regParty = partyBit (sessQueryParty gq))
    (hPass : shouldRefuseCorr (c.data.regs regEpA) (c.data.regs regEpB) gq = false)
    (hTime : c.time + 8 ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = basePC + 12 ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + 8 ∧
      ∀ rg : Fin rRefuse, rg ≠ regS2 → c'.data.regs rg = c.data.regs rg := by
  have hFit3 := hB.fit_const (by decide : 3 ≤ 16)
  have hFit10 := hB.fit_const (by decide : 10 ≤ 16)
  let pre8 := (corrCheckCode M basePC exitPC).take 8
  obtain ⟨c', hs, hmem, hq, ht, ⟨hpc', htc⟩, hfr⟩ :=
    runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime) [regS2]
      (fun pc _ tc => pc = basePC + 12 ∧ tc = c.touched) (progAt_take (n := 8) hProg)
      (by simp [blkNoStore, corrCheckCode, instrIsStore])
      (fun rg hrg => by
        simp [blkWritesReg, corrCheckCode, instrWritesReg]
        revert rg hrg
        decide)
      8 c hpc hTime (by
        by_cases hT3 : sessQueryTag gq = 3
        · rcases gq with gqL | P
          · rcases gqL with ((_ | _) | _) | _
            all_goals simp [sessQueryTag] at hT3
          · have hTag3 : c.data.regs regTag = 3 := by simpa [sessQueryTag] using hTag
            cases P with
            | A =>
                have hPty0 : c.data.regs regParty = 0 := by simpa [sessQueryParty, partyBit] using hPty
                exact ⟨3, by decide, by rseg [pre8, corrCheckCode, List.take, hZ, hTag3, hPty0, hFit3]⟩
            | B =>
                simp only [shouldRefuseCorr, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
                  decide_eq_false_iff_not] at hPass
                have hPty1 : c.data.regs regParty = 1 := by simpa [sessQueryParty, partyBit] using hPty
                exact ⟨7, by decide, by
                  rseg [pre8, corrCheckCode, List.take, hZ, hTag3, hPty1, hPass.1, hPass.2, hFit3, hFit10]⟩
        · exact ⟨3, by decide, by rseg [pre8, corrCheckCode, List.take, hTag, hT3, hFit3]⟩)
  exact ⟨c', hs, hpc', hmem, hq, htc, ht, fun rg hne => hfr rg (by simpa using hne)⟩

/-- Sub-block 3 (`53` instructions): prepend `[true]` onto `BitCodec.encode gq` at `M.qBufBase`,
issue `.query` (`.inr gq : (Prim + SessG ℓ).Domain`) into `M.pairBufBase`, and extract the raw
answer bit-slice into `(M.outBufBase, regAnsL)` (`≤ 22 * M.n + 23 * M.nAns + 64` steps, `1` query). -/
@[expose] def forwardAndExtractCode (M : RefuseParams) (basePC : ℕ) : RAMProgram rRefuse :=
  [ .const regP1 M.qBufBase,
    .store regP1 regO,
    .copy regL1 regO ] ++
  streamAppendCode regO regQLen regP1 regL1 regZ regO regWidth regLoop regS1 regS2 regS3
    (basePC + 3) ++
  [ .const regP2 M.pairBufBase,
    .query regP1 regL1 regP2 regS3,
    .bin .sub regCurB regS3 regL1,
    .const regOutB M.outBufBase ] ++
  bitSlicePackCode regP2 regL1 regCurB regOutB regAnsL regZ regO regWidth regLoop regS1 regS2 regS3
    (basePC + 29)

@[simp] theorem forwardAndExtractCode_length (M : RefuseParams) (basePC : ℕ) :
    (forwardAndExtractCode M basePC).length = 53 := rfl

theorem forwardAndExtract_pre {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ∀ k < 26, p[basePC + k]? = (forwardAndExtractCode M basePC)[k]?)
    (m0 : ℕ → ℕ) (gq : (SessG ℓ).Domain)
    (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZ = 0) (hO : c.data.regs regO = 1) (hW : c.data.regs regWidth = M.w)
    (hQL : c.data.regs regQLen = (BitCodec.encode gq).length)
    (hMemIn : c.data.mem = writeWords m0 0
      ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)))
    (hTime : c.time + (21 * M.n + 30) ≤ maxTime) :
    ∃ c_q : RAMCfg rRefuse,
      ramExec (spec := Prim + SessG ℓ) M.w p maxTime c =
        ramExec (spec := Prim + SessG ℓ) M.w p maxTime c_q ∧
      c_q.pc = basePC + 26 ∧
      c_q.data.regs regP1 = M.qBufBase ∧
      c_q.data.regs regL1 = 1 + (BitCodec.encode gq).length ∧
      c_q.data.regs regP2 = M.pairBufBase ∧
      c_q.queries = c.queries ∧
      c_q.time + 1 + wordsFor M.w (c_q.data.regs regL1) ≤ c.time + (21 * M.n + 30) +
        wordsFor M.w (1 + M.n) ∧
      c_q.time ≤ c.time + (21 * M.n + 27) ∧
      Fits M.w (c_q.data.regs regP1 + wordsFor M.w (c_q.data.regs regL1)) ∧
      unpackWords M.w c_q.data.mem (c_q.data.regs regP1) (c_q.data.regs regL1) =
        BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain) ∧
      BitCodec.decode (α := (Prim + SessG ℓ).Domain)
        (unpackWords M.w c_q.data.mem (c_q.data.regs regP1) (c_q.data.regs regL1)) =
        some (.inr gq, []) ∧
      (∀ a, a < M.qBufBase ∨ M.pairBufBase ≤ a → c_q.data.mem a = c.data.mem a) ∧
      c_q.touched ⊆ c.touched ∪ Finset.Ico 1 (1 + wordsFor M.w M.n) ∪
        Finset.Ico M.qBufBase M.pairBufBase ∧
      ∀ rg : Fin rRefuse, rg ∉ [regP1, regP2, regL1, regLoop, regS1, regS2, regS3] →
        c_q.data.regs rg = c.data.regs rg := by
  have hC := hB.chain
  let pre3 : RAMProgram rRefuse := [ .const regP1 M.qBufBase, .store regP1 regO, .copy regL1 regO ]
  have hPre3 : ProgAt p basePC pre3 := fun k hk => by
    match k, hk with
    | 0, _ | 1, _ | 2, _ => exact (hProg _ (by decide)).trans rfl
  have hSubApp : ProgAt p (basePC + 3)
      (streamAppendCode regO regQLen regP1 regL1 regZ regO regWidth regLoop regS1 regS2 regS3
        (basePC + 3)) := fun k hk => by
    have hk22 : k < 22 := by rwa [streamAppendCode_length] at hk
    have h1 := hProg (3 + k) (by pm_omega)
    rw [show basePC + (3 + k) = basePC + 3 + k by pm_omega] at h1
    refine h1.trans (Eq.trans ?_ (List.getElem?_eq_getElem hk))
    dsimp only [forwardAndExtractCode]
    rw [show 3 + k = k + 3 by pm_omega]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by
          simp only [List.length_append, streamAppendCode_length, List.length_cons, List.length_nil]
          pm_omega),
      List.getElem?_append_left hk]
  obtain ⟨c₃, hs03, hq3, ht3, ⟨hPc3, hP1_3, hL1_3, hMem3', hTch3⟩, hFr3⟩ :=
    runSeg_step_le (spec := Prim + SessG ℓ) (w := M.w) (maxTime := maxTime) [regP1, regL1]
      (fun pc d tc => pc = basePC + 3 ∧ d.regs regP1 = M.qBufBase ∧ d.regs regL1 = 1 ∧
        d.mem = Function.update c.data.mem M.qBufBase 1 ∧ tc = insert M.qBufBase c.touched)
      hPre3 (by blk_nowr (pre3)) 3 c hpc (by pm_omega) ⟨3, le_rfl, by
        dsimp [pre3]
        seg_simp [regP1, regL1, regO, hO, hB.fit_le_top (by pm_omega : M.qBufBase ≤ M.memTop)]⟩
  have hMem3 : c₃.data.mem = writeWords c.data.mem M.qBufBase (packBits M.w [true]) := by
    rw [packBits_singleton_bool hB.hw_pos true, writeWords_cons, writeWords_nil]
    exact hMem3'
  have hWFMono1 := wordsFor_mono M.w hqFit
  have hWFMono2 := wordsFor_mono M.w (show 1 + (BitCodec.encode gq).length ≤ 1 + M.n by pm_omega)
  have hO_3 := (hFr3 regO (by decide)).trans hO
  have hQL_3 := (hFr3 regQLen (by decide)).trans hQL
  obtain ⟨c₄, hsApp, hpc4, hL1_4, hMem4, hq4, htc4, ht4, hfr4⟩ :=
    streamAppendCode_exec (spec := Prim + SessG ℓ) (maxTime := maxTime)
      hB.hw_pos ⟨by decide, by decide⟩ hSubApp c.data.mem [true] c₃ hPc3
      ((hFr3 regZ (by decide)).trans hZ) hO_3 ((hFr3 regWidth (by decide)).trans hW) hL1_3
      (hP1_3 ▸ hMem3) (Or.inl (hO_3 ▸ hQL_3 ▸ hP1_3 ▸ by pm_omega))
      (hQL_3 ▸ hB.fit_bits (by pm_omega)) (hO_3 ▸ hQL_3 ▸ hB.fit_le_top (by pm_omega))
      (hQL_3 ▸ List.length_singleton ▸ hB.fit_bits (by pm_omega))
      (hP1_3 ▸ hQL_3 ▸ List.length_singleton ▸ hB.fit_le_top (by pm_omega)) (hQL_3 ▸ by pm_omega)
  have hUnpSrc : unpackWords M.w c₃.data.mem (c₃.data.regs regO) (c₃.data.regs regQLen) =
      BitCodec.encode gq := by
    rw [hO_3, hQL_3]
    refine (unpackWords_congr M.w 1 (BitCodec.encode gq).length fun i hi => ?_).trans
      (unpackWords_writeWords_packBits hB.hw_pos
        (Function.update m0 0 (BitCodec.encode gq).length) 1 (BitCodec.encode gq))
    rw [hMem3, writeWords_out _ _ _ _ (Or.inl (by pm_omega)), hMemIn, writeWords_cons]
  rw [hUnpSrc, hP1_3] at hMem4
  rw [hQL_3] at hL1_4 ht4
  let c_q := RAMCfg.mk (basePC + 26) (c₄.data.set regP2 M.pairBufBase)
    (c₄.time + 1) c₄.queries c₄.touched
  have hs25 : ramExec (spec := Prim + SessG ℓ) M.w p maxTime c₄ =
      ramExec (spec := Prim + SessG ℓ) M.w p maxTime c_q := by
    simpa [c_q, hpc4] using exec_const (spec := Prim + SessG ℓ) c₄
      (hpc4 ▸ (hProg 25 (by pm_omega)).trans rfl) (hB.fit_le_top (by pm_omega)) (by pm_omega)
  have hP1_q : c_q.data.regs regP1 = M.qBufBase := by
    simp only [c_q, RAMData.set, Function.update_of_ne (by decide : regP1 ≠ regP2)]
    exact (hfr4 regP1 (by decide)).trans hP1_3
  have hL1_q : c_q.data.regs regL1 = 1 + (BitCodec.encode gq).length := by
    simp only [c_q, RAMData.set, Function.update_of_ne (by decide : regL1 ≠ regP2)]
    simpa using hL1_4
  have hUnpQ : unpackWords M.w c_q.data.mem (c_q.data.regs regP1) (c_q.data.regs regL1) =
      BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain) := by
    rw [hP1_q, hL1_q]
    change unpackWords M.w c₄.data.mem M.qBufBase (1 + (BitCodec.encode gq).length) =
      true :: BitCodec.encode gq
    rw [hMem4, show 1 + (BitCodec.encode gq).length = ([true] ++ BitCodec.encode gq).length by
      simp [Nat.add_comm], unpackWords_writeWords_packBits hB.hw_pos, List.singleton_append]
  have hDecQ : BitCodec.decode (α := (Prim + SessG ℓ).Domain)
      (unpackWords M.w c_q.data.mem (c_q.data.regs regP1) (c_q.data.regs regL1)) =
      some (.inr gq, []) := by
    rw [hUnpQ]
    change (BitCodec.decode (α := (SessG ℓ).Domain) (BitCodec.encode gq)).map
      (fun qr => (Sum.inr qr.1, qr.2)) = some (.inr gq, [])
    rw [← List.append_nil (BitCodec.encode gq), lawful_sessG_domain gq []]
    rfl
  rw [hO_3, hQL_3, hP1_3, List.length_singleton, hTch3] at htc4
  refine ⟨c_q, hs03.trans (hsApp.trans hs25), rfl, hP1_q, hL1_q, by simp [c_q, RAMData.set],
    hq4.trans hq3, hL1_q ▸ by
      dsimp only [c_q]
      pm_omega,
    by
      dsimp only [c_q]
      pm_omega,
    hP1_q ▸ hL1_q ▸ hB.fit_le_top (by pm_omega), hUnpQ, hDecQ,
    fun a ha => by
      change c₄.data.mem a = c.data.mem a
      rw [hMem4]
      refine writeWords_out _ _ _ _ ?_
      rw [packBits_length hB.hw_pos, List.length_append, List.length_singleton]
      exact ha.imp (fun _ => by pm_omega) (fun _ => by pm_omega),
    htc4.trans (finset_ico_sub_union le_rfl (by pm_omega)
      (Finset.union_subset
        (finset_insert_ico_sub le_rfl (by pm_omega)
          (Finset.subset_union_left.trans Finset.subset_union_left))
        ((Finset.Ico_subset_Ico le_rfl (by pm_omega)).trans
          (Finset.subset_union_right.trans Finset.subset_union_left)))),
    reg_frame_comp (W₁ := [regP2]) (W₂ := [regP1, regL1, regLoop, regS1, regS2, regS3])
      (fun rg hne => Function.update_of_ne (by simpa using hne) _ _)
      (reg_frame_comp (W := [regP1, regL1, regLoop, regS1, regS2, regS3]) hfr4 hFr3)⟩

theorem forwardAndExtract_post {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (forwardAndExtractCode M basePC))
    (m_pre : ℕ → ℕ) (qBits outBits : List Bool)
    (hqLen : qBits.length ≤ 1 + M.n)
    (hoLen : outBits.length ≤ M.nAns)
    (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC + 27)
    (hZ : c.data.regs regZ = 0) (hO : c.data.regs regO = 1) (hW : c.data.regs regWidth = M.w)
    (hP2 : c.data.regs regP2 = M.pairBufBase)
    (hL1 : c.data.regs regL1 = qBits.length)
    (hS3 : c.data.regs regS3 = (qBits ++ outBits).length)
    (hMem : c.data.mem = writeWords m_pre M.pairBufBase (packBits M.w (qBits ++ outBits)))
    (hTime : c.time + (22 * M.nAns + 6) ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = basePC + 53 ∧
      c'.data.regs regOutB = M.outBufBase ∧
      c'.data.regs regAnsL = outBits.length ∧
      c'.data.mem = writeWords c.data.mem M.outBufBase (packBits M.w outBits) ∧
      (∀ a, a < M.pairBufBase ∨ M.scratchCBase ≤ a → c'.data.mem a = m_pre a) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico M.pairBufBase M.scratchCBase ∧
      c'.time ≤ c.time + (22 * M.nAns + 6) ∧
      ∀ rg : Fin rRefuse, rg ∉ [regCurB, regOutB, regAnsL, regLoop, regS1, regS2, regS3] →
        c'.data.regs rg = c.data.regs rg := by
  have hC := hB.chain
  have hSubSl : ProgAt p (basePC + 29)
      (bitSlicePackCode regP2 regL1 regCurB regOutB regAnsL regZ regO regWidth regLoop
        regS1 regS2 regS3 (basePC + 29)) := by
    simpa [List.length_append, streamAppendCode_length,
      show basePC + (3 + 22 + 4) = basePC + 29 by pm_omega] using progAt_append_right hProg
  have hOBFit : Fits M.w M.outBufBase := hB.fit_le_top (by pm_omega)
  have hFitOLen : Fits M.w outBits.length := hB.fit_bits (by pm_omega)
  let post2 : RAMProgram rRefuse := [ .bin .sub regCurB regS3 regL1, .const regOutB M.outBufBase ]
  have hPost2 : ProgAt p (basePC + 27) post2 := fun k hk => by
    rcases k with _ | _ | k
    · exact (hProg 27 (by simp)).trans rfl
    · rw [show basePC + 27 + 1 = basePC + 28 by pm_omega]
      exact (hProg 28 (by simp)).trans rfl
    · simp [post2] at hk
  have hSubLen : (qBits ++ outBits).length - qBits.length = outBits.length := by
    rw [List.length_append]
    pm_omega
  obtain ⟨c₂, hs02, hMem2, hq2, ht2, ⟨hPc2, hCB_2, hOB_2, hTch2⟩, hFr2⟩ :=
    runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime) [regCurB, regOutB]
      (fun pc d tc => pc = basePC + 29 ∧ d.regs regCurB = outBits.length ∧
        d.regs regOutB = M.outBufBase ∧ tc = c.touched)
      hPost2 (by blk_ns (post2)) (by blk_nowr (post2)) 2 c hpc (by pm_omega) ⟨2, le_rfl, by
        dsimp [post2]
        seg_simp [regCurB, regS3, regL1, regOutB, hS3, hL1, hSubLen, hFitOLen, hOBFit]⟩
  have hP2_2 := (hFr2 regP2 (by decide)).trans hP2
  have hL1_2 := (hFr2 regL1 (by decide)).trans hL1
  have hWFM1 := wordsFor_mono M.w (show qBits.length + outBits.length ≤ 1 + M.n + M.nAns by pm_omega)
  have hWFM2 := wordsFor_mono M.w hoLen
  obtain ⟨c₃, hsSl, hpc3, hAL3, hMem3, hq3, htc3, ht3, hfr3⟩ :=
    bitSlicePackCode_exec (spec := spec) (maxTime := maxTime) hB.hw_pos ⟨by decide, by decide⟩ hSubSl c₂ hPc2
      ((hFr2 regZ (by decide)).trans hZ) ((hFr2 regO (by decide)).trans hO)
      ((hFr2 regWidth (by decide)).trans hW) (Or.inl (hP2_2 ▸ hL1_2 ▸ hCB_2 ▸ hOB_2 ▸ by pm_omega))
      (hL1_2 ▸ hCB_2 ▸ hB.fit_bits (by pm_omega)) (hP2_2 ▸ hL1_2 ▸ hCB_2 ▸ hB.fit_le_top (by pm_omega))
      (hCB_2 ▸ hFitOLen) (hOB_2 ▸ hCB_2 ▸ hB.fit_le_top (by pm_omega)) (hCB_2 ▸ by pm_omega)
  have hSliceEq : (unpackWords M.w c₂.data.mem (c₂.data.regs regP2)
      (c₂.data.regs regL1 + c₂.data.regs regCurB)).drop (c₂.data.regs regL1) = outBits := by
    rw [hMem2, hP2_2, hL1_2, hCB_2, hMem, ← List.length_append,
      unpackWords_writeWords_packBits hB.hw_pos, List.drop_left]
  rw [hSliceEq, hOB_2, hMem2] at hMem3
  rw [hCB_2] at hAL3 ht3
  rw [hP2_2, hL1_2, hCB_2, hOB_2, hTch2] at htc3
  refine ⟨c₃, hs02.trans hsSl, hpc3, (hfr3 regOutB (by decide)).trans hOB_2, hAL3, hMem3,
    fun a ha => by
      rw [hMem3, writeWords_out _ _ _ _ (by
        rw [packBits_length hB.hw_pos]
        exact ha.imp (fun _ => by pm_omega) (fun _ => by pm_omega)), hMem]
      exact writeWords_out _ _ _ _ (by
        rw [packBits_length hB.hw_pos, List.length_append]
        exact ha.imp (fun _ => by pm_omega) (fun _ => by pm_omega)),
    hq3.trans hq2,
    htc3.trans (finset_ico_sub_union (by pm_omega) (by pm_omega)
      (finset_ico_sub_union le_rfl (by pm_omega) Finset.subset_union_left)),
    by pm_omega, reg_frame_comp hfr3 hFr2⟩

/-- Sub-block 4 (`29` instructions): shared `RefuseState.onAccept rs P ⟨sender, ep, idx⟩` state
update (`regParty = partyBit P`, `regS1 = partyBit sender`, `regP1 = ep`, `regP2 = idx`), updating
`epoch P := max (epoch P) ep` and setting `alive := 0` on every table entry with matching
`(sender, ep, idx)` while preserving `regOutB` and `regAnsL` (`≤ 19 * regCnt + 10` steps). -/
@[expose] def onAcceptSubCode (M : RefuseParams) (basePC : ℕ) : RAMProgram rRefuse :=
  let o := basePC + 10
  [ .branch (.eq regParty regZ) (basePC + 5),
    .branch (.lt regEpB regP1) (basePC + 3),
    .jump (basePC + 8),
    .copy regEpB regP1,
    .jump (basePC + 8),
    .branch (.lt regEpA regP1) (basePC + 7),
    .jump (basePC + 8),
    .copy regEpA regP1,
    .const regLoop 0,
    .const regCurB M.transBase,
    .branch (.eq regLoop regCnt) (basePC + 29),
    .const regS3 1,
    .bin .add regS3 regCurB regS3,
    .load regS2 regS3,
    .branch (.eq regS2 regS1) (o + 6),
    .jump (o + 15),
    .bin .add regS3 regS3 regO,
    .load regS2 regS3,
    .branch (.eq regS2 regP1) (o + 10),
    .jump (o + 15),
    .bin .add regS3 regS3 regO,
    .load regS2 regS3,
    .branch (.eq regS2 regP2) (o + 14),
    .jump (o + 15),
    .store regCurB regZ,
    .const regS3 6,
    .bin .add regCurB regCurB regS3,
    .bin .add regLoop regLoop regO,
    .jump o ]

@[simp] theorem onAcceptSubCode_length (M : RefuseParams) (basePC : ℕ) :
    (onAcceptSubCode M basePC).length = 29 := rfl

/-- Functional memory effect of `onAcceptSubCode`'s table scan on indices `[0, k)`. -/
@[expose] def killMatching (M : RefuseParams) (sBit ep ix : ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, m => m
  | k + 1, m =>
      let m' := killMatching M sBit ep ix k m
      if m (M.transBase + 6 * k + 1) = sBit ∧
         m (M.transBase + 6 * k + 2) = ep ∧
         m (M.transBase + 6 * k + 3) = ix then
        Function.update m' (M.transBase + 6 * k) 0
      else m'

private theorem killMatching_preserve_nonFlag (M : RefuseParams) (sBit ep ix : ℕ) :
    ∀ (k : ℕ) (m : ℕ → ℕ) (a : ℕ),
      (∀ j < k, a ≠ M.transBase + 6 * j) →
      killMatching M sBit ep ix k m a = m a
  | 0, _, _, _ => rfl
  | k + 1, m, a, hne => by
      unfold killMatching
      have ih := killMatching_preserve_nonFlag M sBit ep ix k m a (fun j hj => hne j (by pm_omega))
      split_ifs
      · rw [Function.update_of_ne (hne k (Nat.lt_succ_self k)), ih]
      · exact ih

theorem killMatching_flag_at (M : RefuseParams) (sBit ep ix : ℕ) :
    ∀ (k : ℕ) (m : ℕ → ℕ) (j : ℕ), j < k →
      killMatching M sBit ep ix k m (M.transBase + 6 * j) =
        if m (M.transBase + 6 * j + 1) = sBit ∧
           m (M.transBase + 6 * j + 2) = ep ∧
           m (M.transBase + 6 * j + 3) = ix then 0
        else m (M.transBase + 6 * j)
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, m, j, hj => by
      by_cases hjk : j = k
      · subst hjk
        unfold killMatching
        split_ifs with hCond
        · simp
        · exact killMatching_preserve_nonFlag M sBit ep ix j m (M.transBase + 6 * j)
            (fun i hi hEq => by pm_omega)
      · have hLt : j < k := by pm_omega
        have ih := killMatching_flag_at M sBit ep ix k m j hLt
        by_cases hCondK : m (M.transBase + 6 * k + 1) = sBit ∧
            m (M.transBase + 6 * k + 2) = ep ∧ m (M.transBase + 6 * k + 3) = ix
        · unfold killMatching
          simp only [hCondK, and_self, ↓reduceIte,
            Function.update_of_ne (by pm_omega : M.transBase + 6 * j ≠ M.transBase + 6 * k)]
          exact ih
        · unfold killMatching
          simp only [hCondK, ↓reduceIte]
          exact ih

theorem onAcceptSubCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize maxTime : ℕ} {p : RAMProgram rRefuse} {basePC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (onAcceptSubCode M basePC))
    (P : Party) (c : RAMCfg rRefuse)
    (hpc : c.pc = basePC)
    (hZ : c.data.regs regZ = 0) (hO : c.data.regs regO = 1)
    (hPty : c.data.regs regParty = partyBit P)
    (hCntLe : c.data.regs regCnt ≤ M.q)
    (hTime : c.time + (19 * c.data.regs regCnt + 9) ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = basePC + 29 ∧
      c'.data.regs regEpA =
        (if P = .A then max (c.data.regs regEpA) (c.data.regs regP1) else c.data.regs regEpA) ∧
      c'.data.regs regEpB =
        (if P = .B then max (c.data.regs regEpB) (c.data.regs regP1) else c.data.regs regEpB) ∧
      c'.data.mem = killMatching M (c.data.regs regS1) (c.data.regs regP1)
        (c.data.regs regP2) (c.data.regs regCnt) c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico M.transBase (M.transBase + 6 * c.data.regs regCnt) ∧
      c'.time ≤ c.time + (19 * c.data.regs regCnt + 9) ∧
      ∀ rg : Fin rRefuse, rg ∉ [regEpA, regEpB, regLoop, regCurB, regS2, regS3] →
        c'.data.regs rg = c.data.regs rg := by
  have hBts := hB.bases_lt
  have hTBFit := hB.fit_le_top (by pm_omega : M.transBase ≤ M.memTop)
  have h0Fit := hB.fit_const (by decide : 0 ≤ 16)
  let pre10 := (onAcceptSubCode M basePC).take 10
  obtain ⟨cMid, hExec, hmem, hqM, htM, ⟨h1, htc, hlp, hcb, hepA, hepB⟩, hfr⟩ :=
    runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime)
      [regEpA, regEpB, regLoop, regCurB]
      (fun pc d tc => pc = basePC + 10 ∧ tc = c.touched ∧
        d.regs regLoop = 0 ∧ d.regs regCurB = M.transBase ∧
        d.regs regEpA =
          (if P = .A then max (c.data.regs regEpA) (c.data.regs regP1) else c.data.regs regEpA) ∧
        d.regs regEpB =
          (if P = .B then max (c.data.regs regEpB) (c.data.regs regP1) else c.data.regs regEpB))
      (progAt_take (n := 10) hProg)
      (by simp [blkNoStore, onAcceptSubCode, instrIsStore])
      (by
        intro rg hrg
        simp [blkWritesReg, onAcceptSubCode, instrWritesReg]
        revert rg hrg
        decide)
      6 c hpc (by pm_omega) (by
        cases P
        · by_cases hLt : c.data.regs regEpA < c.data.regs regP1
          · exact ⟨5, by decide, by
              rseg [pre10, onAcceptSubCode, List.take, hPty, hZ, partyBit, hLt, h0Fit, hTBFit,
                Nat.max_eq_right (le_of_lt hLt)]⟩
          · exact ⟨5, by decide, by
              rseg [pre10, onAcceptSubCode, List.take, hPty, hZ, partyBit, hLt, h0Fit, hTBFit,
                Nat.max_eq_left (Nat.le_of_not_lt hLt)]⟩
        · by_cases hLt : c.data.regs regEpB < c.data.regs regP1
          · exact ⟨6, by decide, by
              rseg [pre10, onAcceptSubCode, List.take, hPty, hZ, partyBit, hLt, h0Fit, hTBFit,
                Nat.max_eq_right (le_of_lt hLt)]⟩
          · exact ⟨5, by decide, by
              rseg [pre10, onAcceptSubCode, List.take, hPty, hZ, partyBit, hLt, h0Fit, hTBFit,
                Nat.max_eq_left (Nat.le_of_not_lt hLt)]⟩)
  let r0 := cMid.data.regs
  have hCnt' : r0 regCnt = c.data.regs regCnt := hfr regCnt (by decide)
  have hZ0 : r0 regZ = 0 := (hfr regZ (by decide)).trans hZ
  have hO0 : r0 regO = 1 := (hfr regO (by decide)).trans hO
  have hFit6 : Fits M.w 6 := hB.fit_const (by decide)
  have hFit1 : Fits M.w 1 := hB.fit_const (by decide)
  let loop19 := (onAcceptSubCode M basePC).drop 10
  have hNoWr19 : ∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regS2, regS3] →
      blkWritesReg rg loop19 = false := fun rg hrg => by
    simp [blkWritesReg, loop19, onAcceptSubCode, instrWritesReg]
    revert rg hrg
    decide
  have hLoop : ∀ (rem k : ℕ) (cL : RAMCfg rRefuse),
      k + rem = r0 regCnt → cL.pc = basePC + 10 →
      cL.data.regs regLoop = k → cL.data.regs regCurB = M.transBase + 6 * k →
      cL.data.mem = killMatching M (r0 regS1) (r0 regP1) (r0 regP2) k c.data.mem →
      (∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regS2, regS3] → cL.data.regs rg = r0 rg) →
      cL.touched ⊆ c.touched ∪ Finset.Ico M.transBase (M.transBase + 6 * r0 regCnt) →
      cL.time + (19 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg rRefuse,
        ramExec (spec := spec) M.w p maxTime cL = ramExec (spec := spec) M.w p maxTime c' ∧
        c'.pc = basePC + 29 ∧
        c'.data.mem = killMatching M (r0 regS1) (r0 regP1) (r0 regP2) (r0 regCnt) c.data.mem ∧
        c'.queries = cL.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.Ico M.transBase (M.transBase + 6 * r0 regCnt) ∧
        c'.time ≤ cL.time + (19 * rem + 1) ∧
        ∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regS2, regS3] → c'.data.regs rg = r0 rg := by
    intro rem
    induction rem with
    | zero =>
        intro k cL hsum hpcL hLp _ hMemL hFrL hTcL hTmL
        have hk : k = r0 regCnt := by pm_omega
        subst hk
        exact ⟨_, exec_branch_eq_true cL (hpcL ▸ (hProg 10 (by simp)).trans rfl)
          (hLp.trans (hFrL regCnt (by decide)).symm) (by pm_omega),
          rfl, hMemL, rfl, hTcL, le_rfl, hFrL⟩
    | succ rem ih =>
        intro k cL hsum hpcL hLp hCB hMemL hFrL hTcL hTmL
        have hkLt : k < r0 regCnt := by pm_omega
        let addr := M.transBase + 6 * k
        have hFitAddr : ∀ d ≤ 6, Fits M.w (addr + d) := fun d hd => hB.fit_le_top (by
          dsimp [addr]
          pm_omega)
        have hFitK1 : Fits M.w (k + 1) := hB.fit_le_top (by pm_omega)
        have hNeCnt : k ≠ r0 regCnt := by pm_omega
        have hCnt_C := hFrL regCnt (by decide)
        have hZ_C := (hFrL regZ (by decide)).trans hZ0
        have hO_C := (hFrL regO (by decide)).trans hO0
        have hS1_C := hFrL regS1 (by decide)
        have hP1_C := hFrL regP1 (by decide)
        have hP2_C := hFrL regP2 (by decide)
        have hReadField : ∀ d ∈ ([1, 2, 3] : List ℕ), cL.data.mem (addr + d) = c.data.mem (addr + d) :=
          fun d hd => by
            rw [hMemL]
            refine killMatching_preserve_nonFlag M _ _ _ k c.data.mem _ fun j _ haj => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            dsimp [addr] at haj
            rcases hd with rfl | rfl | rfl
            all_goals pm_omega
        have hF1 := hReadField 1 (by simp)
        have hF2 := hReadField 2 (by simp)
        have hF3 := hReadField 3 (by simp)
        have hIns := finset_ins_slot (addr := addr) (lo := M.transBase)
          (hi := M.transBase + 6 * r0 regCnt)
          (by
            dsimp only [addr]
            pm_omega)
          (by
            dsimp only [addr]
            pm_omega) hTcL
        have hMemNoMatch : (¬ (c.data.mem (addr + 1) = r0 regS1 ∧ c.data.mem (addr + 2) = r0 regP1 ∧
            c.data.mem (addr + 3) = r0 regP2)) →
            cL.data.mem = killMatching M (r0 regS1) (r0 regP1) (r0 regP2) (k + 1) c.data.mem :=
          fun hNot => by
            unfold killMatching
            simp only [show ¬ (c.data.mem (M.transBase + 6 * k + 1) = r0 regS1 ∧
              c.data.mem (M.transBase + 6 * k + 2) = r0 regP1 ∧
              c.data.mem (M.transBase + 6 * k + 3) = r0 regP2) from hNot, ↓reduceIte, ← hMemL]
        have hCBa : cL.data.regs regCurB = addr := hCB
        obtain ⟨cStep, hExecS, hqS, htS, ⟨h1S, h2S, h3S, h4S, h5S⟩, hfrS⟩ :=
          runSeg_step_le (spec := spec) (w := M.w) (basePC := basePC + 10) (maxTime := maxTime)
            (p := p) (seg := loop19) [regLoop, regCurB, regS2, regS3]
            (fun pc d tc => pc = basePC + 10 ∧ d.regs regLoop = k + 1 ∧ d.regs regCurB = addr + 6 ∧
              d.mem = killMatching M (r0 regS1) (r0 regP1) (r0 regP2) (k + 1) c.data.mem ∧
              tc ⊆ c.touched ∪ Finset.Ico M.transBase (M.transBase + 6 * r0 regCnt))
            (fun k hk => by
              rw [List.length_drop] at hk
              simpa [loop19, Nat.add_assoc, List.getElem_drop] using hProg (10 + k) (by pm_omega))
            hNoWr19 19 cL hpcL (by pm_omega) (by
              by_cases hM1 : c.data.mem (addr + 1) = r0 regS1
              · by_cases hM2 : c.data.mem (addr + 2) = r0 regP1
                · by_cases hM3 : c.data.mem (addr + 3) = r0 regP2
                  · refine ⟨16, by decide, ?_⟩
                    rseg [loop19, onAcceptSubCode, List.drop, hLp, hCnt_C, hNeCnt, hCBa, hZ_C, hO_C,
                      hS1_C, hP1_C, hP2_C, hF1, hF2, hF3, hM1, hM2, hM3, hFit1, hFit6,
                      hFitAddr 1 (by decide), hFitAddr 2 (by decide), hFitAddr 3 (by decide),
                      hFitAddr 6 (by decide), hFitK1]
                    refine ⟨?_, by
                      simpa only [List.map, List.foldr, Nat.add_zero, regCnt] using
                        hIns [0, 3, 2, 1] (by decide)⟩
                    change Function.update cL.data.mem (M.transBase + 6 * k) 0 =
                      killMatching M (r0 regS1) (r0 regP1) (r0 regP2) (k + 1) c.data.mem
                    unfold killMatching
                    simp only [show c.data.mem (M.transBase + 6 * k + 1) = r0 regS1 ∧
                        c.data.mem (M.transBase + 6 * k + 2) = r0 regP1 ∧
                        c.data.mem (M.transBase + 6 * k + 3) = r0 regP2 from ⟨hM1, hM2, hM3⟩,
                      and_self, ↓reduceIte, ← hMemL]
                  · refine ⟨16, by decide, ?_⟩
                    rseg [loop19, onAcceptSubCode, List.drop, hLp, hCnt_C, hNeCnt, hCBa, hZ_C, hO_C,
                      hS1_C, hP1_C, hP2_C, hF1, hF2, hF3, hM1, hM2, hM3, hFit1, hFit6,
                      hFitAddr 1 (by decide), hFitAddr 2 (by decide), hFitAddr 3 (by decide),
                      hFitAddr 6 (by decide), hFitK1]
                    exact ⟨by simpa only [regS1, regP1, regP2] using hMemNoMatch (fun h => hM3 h.2.2),
                      by simpa only [List.map, List.foldr, regCnt] using hIns [3, 2, 1] (by decide)⟩
                · refine ⟨13, by decide, ?_⟩
                  rseg [loop19, onAcceptSubCode, List.drop, hLp, hCnt_C, hNeCnt, hCBa, hZ_C, hO_C,
                    hS1_C, hP1_C, hF1, hF2, hM1, hM2, hFit1, hFit6, hFitAddr 1 (by decide),
                    hFitAddr 2 (by decide), hFitAddr 6 (by decide), hFitK1]
                  exact ⟨by simpa only [regS1, regP1, regP2] using hMemNoMatch (fun h => hM2 h.2.1),
                    by simpa only [List.map, List.foldr, regCnt] using hIns [2, 1] (by decide)⟩
              · refine ⟨10, by decide, ?_⟩
                rseg [loop19, onAcceptSubCode, List.drop, hLp, hCnt_C, hNeCnt, hCBa, hZ_C, hO_C,
                  hS1_C, hF1, hM1, hFit1, hFit6, hFitAddr 1 (by decide), hFitAddr 6 (by decide), hFitK1]
                exact ⟨by simpa only [regS1, regP1, regP2] using hMemNoMatch (fun h => hM1 h.1),
                  by simpa only [List.map, List.foldr, regCnt] using hIns [1] (by decide)⟩)
        obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
          ih (k + 1) cStep (by pm_omega) h1S h2S
            (by
              rw [h3S]
              dsimp [addr]
              pm_omega)
            h4S (fun rg hrg => (hfrS rg hrg).trans (hFrL rg hrg)) h5S (by pm_omega)
        exact ⟨c', hExecS.trans hc', hpc', hmem', hq'.trans hqS, htc', by pm_omega, hrg'⟩
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
    hLoop (r0 regCnt) 0 cMid (Nat.zero_add _) h1 hlp hcb hmem (fun _ _ => rfl)
      (htc ▸ Finset.subset_union_left) (hCnt' ▸ by pm_omega)
  dsimp only [r0] at hmem' htc' ht' hCnt'
  rw [hfr regS1 (by decide), hfr regP1 (by decide), hfr regP2 (by decide), hCnt'] at hmem'
  rw [hCnt'] at htc' ht'
  exact ⟨c', hExec.trans hc', hpc',
    (hrg' regEpA (by decide)).trans hepA, (hrg' regEpB (by decide)).trans hepB,
    hmem', hq'.trans hqM, htc', by pm_omega, reg_frame_comp hrg' hfr⟩

private theorem loopInv_step_sameRegs {M : RefuseParams} {bankSize qRem : ℕ}
    {snap : RAMSnapshot rRefuse} (hInv : LoopInv M bankSize (qRem + 1) snap)
    (d : RAMData rRefuse) (t : Finset ℕ)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regIdxA, regIdxB, regCnt, regHeap],
      d.regs rg = snap.data.regs rg)
    (hEpA : d.regs regEpA < 2 ^ M.w) (hEpB : d.regs regEpB < 2 ^ M.w)
    (hTc : ∀ a ∈ t, a < bankSize)
    (hLive : ∀ j < snap.data.regs regCnt, d.mem (M.transBase + 6 * j) = 1 →
      d.mem (M.transBase + 6 * j + 2) < 2 ^ M.w ∧
      d.mem (M.transBase + 6 * j + 4) ≤ M.ctCap ∧
      M.arenaBase ≤ d.mem (M.transBase + 6 * j + 5) ∧
      d.mem (M.transBase + 6 * j + 5) + wordsFor M.w (d.mem (M.transBase + 6 * j + 4)) ≤
        snap.data.regs regHeap) :
    LoopInv M bankSize qRem ⟨d, t⟩ := by
  have hSubLe : (M.q - (qRem + 1)) * (wordsFor M.w M.ctCap + 1) ≤
      (M.q - qRem) * (wordsFor M.w M.ctCap + 1) := Nat.mul_le_mul_right _ (by pm_omega)
  have hIA := hRegs regIdxA (by decide)
  have hIB := hRegs regIdxB (by decide)
  have hCn := hRegs regCnt (by decide)
  have hHp := hRegs regHeap (by decide)
  have hIA0 := hInv.idxA_le
  have hIB0 := hInv.idxB_le
  have hCn0 := hInv.cnt_le
  exact
    { z_eq := (hRegs regZ (by decide)).trans hInv.z_eq
      o_eq := (hRegs regO (by decide)).trans hInv.o_eq
      w_eq := (hRegs regWidth (by decide)).trans hInv.w_eq
      epA_lt := hEpA
      epB_lt := hEpB
      idxA_le := by
        dsimp only
        rw [hIA]
        pm_omega
      idxB_le := by
        dsimp only
        rw [hIB]
        pm_omega
      cnt_le := by
        dsimp only
        rw [hCn]
        pm_omega
      heap_ge := hHp.symm ▸ hInv.heap_ge
      heap_le := hHp.symm ▸ le_trans hInv.heap_le (Nat.add_le_add_left hSubLe _)
      touched_lt := hTc
      live_valid := fun j hj hA => hHp.symm ▸ hLive j (hCn ▸ hj) hA }

theorem loopInv_step_noop {M : RefuseParams} {bankSize qRem : ℕ}
    {snap : RAMSnapshot rRefuse} (hInv : LoopInv M bankSize (qRem + 1) snap)
    (d : RAMData rRefuse) (t : Finset ℕ)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      d.regs rg = snap.data.regs rg)
    (hMem : ∀ a, M.transBase ≤ a → d.mem a = snap.data.mem a)
    (hTc : ∀ a ∈ t, a < bankSize) :
    LoopInv M bankSize qRem ⟨d, t⟩ :=
  loopInv_step_sameRegs hInv d t
    (fun rg hrg => hRegs rg (by
      revert rg hrg
      decide))
    ((hRegs regEpA (by decide)).symm ▸ hInv.epA_lt)
    ((hRegs regEpB (by decide)).symm ▸ hInv.epB_lt) hTc fun j hj hAlive => by
      rw [hMem _ (by pm_omega)] at hAlive
      rw [hMem (M.transBase + 6 * j + 2) (by pm_omega),
        hMem (M.transBase + 6 * j + 4) (by pm_omega),
        hMem (M.transBase + 6 * j + 5) (by pm_omega)]
      exact hInv.live_valid j hj hAlive

theorem honestInv_step_noop {M : RefuseParams} {bankSize qRem : ℕ}
    {es : List TransRec} {rs : RefuseState Bytes} {snap : RAMSnapshot rRefuse}
    (hHon : HonestInv M bankSize (qRem + 1) es rs snap)
    (d : RAMData rRefuse) (t : Finset ℕ)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      d.regs rg = snap.data.regs rg)
    (hMem : ∀ a, M.transBase ≤ a → d.mem a = snap.data.mem a)
    (hTc : ∀ a ∈ t, a < bankSize) :
    HonestInv M bankSize qRem es rs ⟨d, t⟩ :=
  { toLoopInv := loopInv_step_noop hHon.toLoopInv d t hRegs hMem hTc
    epA_eq := (hRegs regEpA (by decide)).trans hHon.epA_eq
    epB_eq := (hRegs regEpB (by decide)).trans hHon.epB_eq
    epA_half := by
      have := hHon.epA_half
      pm_omega
    epB_half := by
      have := hHon.epB_half
      pm_omega
    idxA_eq := (hRegs regIdxA (by decide)).trans hHon.idxA_eq
    idxB_eq := (hRegs regIdxB (by decide)).trans hHon.idxB_eq
    cnt_eq := (hRegs regCnt (by decide)).trans hHon.cnt_eq
    trans_eq := hHon.trans_eq
    table_eq := fun j hj => by
      have hT := hHon.table_eq j hj
      dsimp only at hT ⊢
      rw [hMem (M.transBase + 6 * j) (Nat.le_add_right _ _),
        hMem (M.transBase + 6 * j + 1) (by pm_omega),
        hMem (M.transBase + 6 * j + 2) (by pm_omega),
        hMem (M.transBase + 6 * j + 3) (by pm_omega),
        hMem (M.transBase + 6 * j + 4) (by pm_omega),
        hMem (M.transBase + 6 * j + 5) (by pm_omega),
        hRegs regHeap (by decide)]
      refine ⟨by pm_omega, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, fun hA => ?_⟩
      obtain ⟨hCap, hL4, hAr, hEnd, hWords⟩ := hT.2.2.2.2.2 hA
      have hTA : M.transBase ≤ M.arenaBase := by
        unfold RefuseParams.arenaBase
        pm_omega
      refine ⟨hCap, hL4, hAr, hEnd, fun hw i hi => ?_⟩
      rw [hMem _ (by pm_omega)]
      exact hWords hw i hi }

theorem onAccept_preserves_loopInv {M : RefuseParams} {bankSize qRem : ℕ}
    {snap : RAMSnapshot rRefuse} (hInv : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (sBit ep ix : ℕ) (hepLt : ep < 2 ^ M.w)
    (m_mid : ℕ → ℕ) (hMid : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (d : RAMData rRefuse) (t : Finset ℕ)
    (hEpA : d.regs regEpA =
      if P = .A then max (snap.data.regs regEpA) ep else snap.data.regs regEpA)
    (hEpB : d.regs regEpB =
      if P = .B then max (snap.data.regs regEpB) ep else snap.data.regs regEpB)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regIdxA, regIdxB, regCnt, regHeap],
      d.regs rg = snap.data.regs rg)
    (hMem : d.mem = killMatching M sBit ep ix (snap.data.regs regCnt) m_mid)
    (hTc : ∀ a ∈ t, a < bankSize) :
    LoopInv M bankSize qRem ⟨d, t⟩ :=
  loopInv_step_sameRegs hInv d t hRegs
    (by
      rw [hEpA]
      split_ifs
      · exact max_lt hInv.epA_lt hepLt
      · exact hInv.epA_lt)
    (by
      rw [hEpB]
      split_ifs
      · exact max_lt hInv.epB_lt hepLt
      · exact hInv.epB_lt)
    hTc fun j hj hAlive => by
      rw [hMem, killMatching_flag_at M sBit ep ix _ m_mid j hj] at hAlive
      have hMid0 : m_mid (M.transBase + 6 * j) = 1 := by
        split_ifs at hAlive
        exact hAlive
      rw [hMid _ (by pm_omega)] at hMid0
      have hKeep : ∀ k ∈ ([2, 4, 5] : List ℕ),
          d.mem (M.transBase + 6 * j + k) = snap.data.mem (M.transBase + 6 * j + k) := fun k hk => by
        rw [hMem, killMatching_preserve_nonFlag M sBit ep ix _ m_mid _ (fun i _ hEq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl
          all_goals pm_omega), hMid _ (by pm_omega)]
      rw [hKeep 2 (by simp), hKeep 4 (by simp), hKeep 5 (by simp)]
      exact hInv.live_valid j hj hMid0

theorem onAccept_preserves_honestInv {M : RefuseParams} {bankSize qRem : ℕ}
    {es : List TransRec} {rs : RefuseState Bytes} {snap : RAMSnapshot rRefuse}
    (hB : M.BoundsOK bankSize)
    (hHon : HonestInv M bankSize (qRem + 1) es rs snap)
    (P : Party) (pos : Pos) (hPosHalf : pos.epoch + qRem < 2 ^ (M.w - 1))
    (m_mid : ℕ → ℕ) (hMid : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (d : RAMData rRefuse) (t : Finset ℕ)
    (hEpA : d.regs regEpA =
      if P = .A then max (snap.data.regs regEpA) pos.epoch else snap.data.regs regEpA)
    (hEpB : d.regs regEpB =
      if P = .B then max (snap.data.regs regEpB) pos.epoch else snap.data.regs regEpB)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regIdxA, regIdxB, regCnt, regHeap],
      d.regs rg = snap.data.regs rg)
    (hMem : d.mem = killMatching M (partyBit pos.sender) pos.epoch pos.idx
      (snap.data.regs regCnt) m_mid)
    (hTc : ∀ a ∈ t, a < bankSize) :
    HonestInv M bankSize qRem
      (es.map fun e => { e with alive := e.alive && (e.pos != pos) })
      (rs.onAccept P pos) ⟨d, t⟩ := by
  have hw := hB.w_ge
  have hPosLt : pos.epoch < 2 ^ M.w := by
    have hlt : 2 ^ (M.w - 1) < 2 ^ M.w := Nat.pow_lt_pow_right (by decide) (by pm_omega)
    pm_omega
  have hHalfMax : ∀ a, a + (qRem + 1) < 2 ^ (M.w - 1) → max a pos.epoch + qRem < 2 ^ (M.w - 1) :=
    fun a ha => by
      by_cases h : a ≤ pos.epoch
      · rwa [max_eq_right h]
      · rw [max_eq_left (by pm_omega)]
        pm_omega
  have hC := hB.chain
  refine
    { toLoopInv := onAccept_preserves_loopInv hHon.toLoopInv P (partyBit pos.sender)
        pos.epoch pos.idx hPosLt m_mid hMid d t hEpA hEpB hRegs hMem hTc
      epA_eq := by
        rw [hEpA, hHon.epA_eq]
        cases P
        all_goals simp [RefuseState.onAccept]
      epB_eq := by
        rw [hEpB, hHon.epB_eq]
        cases P
        all_goals simp [RefuseState.onAccept]
      epA_half := by
        have h0 := hHon.epA_half
        cases P
        · simpa [RefuseState.onAccept] using hHalfMax _ h0
        · simp only [RefuseState.onAccept, Function.update, reduceCtorEq, ↓reduceDIte]
          pm_omega
      epB_half := by
        have h0 := hHon.epB_half
        cases P
        · simp only [RefuseState.onAccept, Function.update, reduceCtorEq, ↓reduceDIte]
          pm_omega
        · simpa [RefuseState.onAccept] using hHalfMax _ h0
      idxA_eq := (hRegs regIdxA (by decide)).trans hHon.idxA_eq
      idxB_eq := (hRegs regIdxB (by decide)).trans hHon.idxB_eq
      cnt_eq := by simp [(hRegs regCnt (by decide)).trans hHon.cnt_eq]
      trans_eq := by
        rw [recsToTrans_killPos, hHon.trans_eq]
        rfl
      table_eq := fun j hj => by
        rw [List.length_map] at hj
        have hT := hHon.table_eq j hj
        dsimp only at hT ⊢
        simp only [List.getElem_map]
        have hKeep : ∀ a, M.transBase ≤ a → (∀ i < es.length, a ≠ M.transBase + 6 * i) →
            d.mem a = snap.data.mem a := fun a ha hne => by
          rw [hMem, hHon.cnt_eq, killMatching_preserve_nonFlag M _ _ _ es.length m_mid a hne, hMid a ha]
        have hKeepOff : ∀ k ∈ ([1, 2, 3, 4, 5] : List ℕ),
            d.mem (M.transBase + 6 * j + k) = snap.data.mem (M.transBase + 6 * j + k) := fun k hk =>
          hKeep _ (by pm_omega) fun _ _ hEq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl | rfl
            all_goals pm_omega
        have hFlag : d.mem (M.transBase + 6 * j) =
            (if (es[j].alive && (es[j].pos != pos)) then 1 else 0) := by
          rw [hMem, hHon.cnt_eq, killMatching_flag_at M _ _ _ es.length m_mid j hj,
            hMid (M.transBase + 6 * j + 1) (by pm_omega),
            hMid (M.transBase + 6 * j + 2) (by pm_omega),
            hMid (M.transBase + 6 * j + 3) (by pm_omega),
            hMid (M.transBase + 6 * j) (by pm_omega),
            hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.1]
          simp only [partyBit_inj]
          by_cases hPEq : es[j].pos = pos
          · simp [hPEq]
          · have hNeCond : ¬ (es[j].pos.sender = pos.sender ∧ es[j].pos.epoch = pos.epoch ∧
                es[j].pos.idx = pos.idx) := fun ⟨hs, he, hi⟩ => hPEq (by
              cases h1 : es[j].pos
              cases h2 : pos
              simp_all)
            simp [hNeCond, bne_iff_ne.2 hPEq]
        refine ⟨by have := hT.1; pm_omega, hFlag,
          (hKeepOff 1 (by simp)).trans hT.2.2.1,
          (hKeepOff 2 (by simp)).trans hT.2.2.2.1,
          (hKeepOff 3 (by simp)).trans hT.2.2.2.2.1,
          fun hAlive' => ?_⟩
        obtain ⟨hCap, hL4, hAr, hEnd, hWords⟩ :=
          hT.2.2.2.2.2 (Bool.and_eq_true_iff.1 hAlive').1
        rw [hKeepOff 4 (by simp), hKeepOff 5 (by simp), hRegs regHeap (by decide)]
        refine ⟨hCap, hL4, hAr, hEnd, fun hw i hi => ?_⟩
        have hCntLe : es.length + (qRem + 1) ≤ M.q := hHon.cnt_eq ▸ hHon.cnt_le
        rw [hKeep _ (by pm_omega) (fun _ _ => by pm_omega)]
        exact hWords hw i hi }

/-- Sub-block 5 (`95` instructions): parse `Option (RecvResult (Plain ℓ))` at `(M.outBufBase, regAnsL)`
on `.inject`, running `onAcceptSubCode` when `some (.accepted t' i' _)` (`≤ 24 * M.nAns + 19 * M.q + 30`
steps, `0` queries). -/
@[expose] def injectParseCode (M : RefuseParams) (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .const regS2 2,
    .branch (.lt regAnsL regS2) exitPC,
    .load regS1 regOutB,
    .const regS2 3,
    .bin .and regS1 regS1 regS2,
    .branch (.eq regS1 regS2) (basePC + 7),
    .jump exitPC,
    .const regCurB 2 ] ++
  rdBoundedNatCode regOutB regCurB regAnsL regP1 regL1 regLoop regS2 regS3
    regZ regO regWidth (basePC + 8) ++
  rdBoundedNatCode regOutB regCurB regAnsL regP2 regL1 regLoop regS2 regS3
    regZ regO regWidth (basePC + 36) ++
  [ .bin .sub regS1 regO regParty ] ++
  onAcceptSubCode M (basePC + 65) ++
  [ .jump exitPC ]

@[simp] theorem injectParseCode_length (M : RefuseParams) (basePC exitPC : ℕ) :
    (injectParseCode M basePC exitPC).length = 95 := rfl

private abbrev recvTagCheck7 (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .const regS2 2, .branch (.lt regAnsL regS2) exitPC, .load regS1 regOutB,
    .const regS2 3, .bin .and regS1 regS1 regS2, .branch (.eq regS1 regS2) (basePC + 7),
    .jump exitPC ]

private theorem armPost_of_noop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {M : RefuseParams} {bankSize qRem maxTime exitPC dt : ℕ} {p : RAMProgram rRefuse}
    {snap : RAMSnapshot rRefuse} (hLoop : LoopInv M bankSize (qRem + 1) snap)
    {outBits : List Bool} {tcBound : Finset ℕ} {c c' : RAMCfg rRefuse}
    (hs : ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c')
    (hpc' : c'.pc = exitPC) (hOB' : c'.data.regs regOutB = M.outBufBase)
    (hAL' : c'.data.regs regAnsL = outBits.length)
    (hUnp' : unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits)
    (hq' : c'.queries = c.queries) (htc' : c'.touched ⊆ tcBound) (ht' : c'.time ≤ c.time + dt)
    (hKeep : ∀ rg ∈ persistRegs, c'.data.regs rg = snap.data.regs rg)
    (hMemHi : ∀ a, M.transBase ≤ a → c'.data.mem a = snap.data.mem a) :
    ArmPost spec M bankSize qRem maxTime exitPC p outBits tcBound dt
      (fun c' => ∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        ∀ t_f, (∀ a ∈ t_f, a < bankSize) → HonestInv M bankSize qRem es rs ⟨c'.data, t_f⟩) c :=
  ⟨c', hs, hpc', hOB', hAL', hUnp', hq', htc', ht',
    fun t_f htf => loopInv_step_noop hLoop c'.data t_f hKeep hMemHi htf,
    fun _ _ hHon t_f htf => honestInv_step_noop hHon c'.data t_f hKeep hMemHi htf⟩

private theorem onAccept_jump_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize qRem maxTime oaPC exitPC : ℕ} {p : RAMProgram rRefuse}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hOA : ProgAt p oaPC (onAcceptSubCode M oaPC)) (hpEnd : p[oaPC + 29]? = some (.jump exitPC))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (outBits : List Bool) (hoLen : outBits.length ≤ M.nAns)
    (m_mid : ℕ → ℕ) (hMidHi : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (hMidUnp : unpackWords M.w m_mid M.outBufBase outBits.length = outBits)
    (ep ix : ℕ) (hEpLt : ep < 2 ^ M.w) (c : RAMCfg rRefuse) (hpc : c.pc = oaPC)
    (hMem : c.data.mem = m_mid) (hS1 : c.data.regs regS1 = partyBit P.other)
    (hP1 : c.data.regs regP1 = ep) (hP2 : c.data.regs regP2 = ix)
    (hPty : c.data.regs regParty = partyBit P) (hOB : c.data.regs regOutB = M.outBufBase)
    (hAL : c.data.regs regAnsL = outBits.length)
    (hKeep : ∀ rg ∈ persistRegs, c.data.regs rg = snap.data.regs rg)
    (hTime : c.time + (19 * M.q + 10) ≤ maxTime) :
    ArmPost spec M bankSize qRem maxTime exitPC p outBits
      (c.touched ∪ Finset.Ico M.transBase M.arenaBase) (19 * M.q + 10)
      (fun c' => ∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        ∀ (pos : Pos), pos.sender = P.other → ep = pos.epoch → ix = pos.idx →
          pos.epoch + qRem < 2 ^ (M.w - 1) →
          ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
            ∃ es', HonestInv M bankSize qRem es' (rs.onAccept P pos) ⟨c'.data, t_f⟩) c := by
  have hC := hB.chain
  have hCntLe : snap.data.regs regCnt ≤ M.q := by
    have := hLoop.cnt_le
    pm_omega
  have hCntC := hKeep regCnt (by decide)
  obtain ⟨cOA, hsOA, hpcOA, hepA, hepB, hmemOA, hqOA, htcOA, htOA, hfrOA⟩ :=
    onAcceptSubCode_exec (spec := spec) (maxTime := maxTime) M hB hOA P c hpc
      ((hKeep regZ (by decide)).trans hLoop.z_eq) ((hKeep regO (by decide)).trans hLoop.o_eq)
      hPty (hCntC ▸ hCntLe) (hCntC ▸ by pm_omega)
  rw [hCntC] at htcOA htOA
  let cEnd := RAMCfg.mk exitPC cOA.data (cOA.time + 1) cOA.queries cOA.touched
  have hsEnd : ramExec (spec := spec) M.w p maxTime cOA = ramExec (spec := spec) M.w p maxTime cEnd := by
    simpa [cEnd, hpcOA] using exec_jump (spec := spec) cOA (hpcOA ▸ hpEnd) (by pm_omega)
  rw [hKeep regEpA (by decide), hP1] at hepA
  rw [hKeep regEpB (by decide), hP1] at hepB
  rw [hS1, hP1, hP2, hCntC, hMem] at hmemOA
  have hKeepEnd : ∀ rg ∈ [regZ, regO, regWidth, regIdxA, regIdxB, regCnt, regHeap],
      cEnd.data.regs rg = snap.data.regs rg :=
    reg_frame_trans (by decide) hfrOA (fun rg hrg => hKeep rg (by
      revert rg hrg
      decide))
  have hUnpEnd : unpackWords M.w cEnd.data.mem M.outBufBase outBits.length = outBits :=
    (unpackWords_outBuf_of_lt_trans hB hoLen fun a ha => by
      change cOA.data.mem a = m_mid a
      rw [hmemOA]
      exact killMatching_preserve_nonFlag M _ _ _ _ m_mid a fun _ _ hEq => by pm_omega).trans hMidUnp
  refine ⟨cEnd, hsOA.trans hsEnd, rfl, (hfrOA regOutB (by decide)).trans hOB,
    (hfrOA regAnsL (by decide)).trans hAL, hUnpEnd, hqOA,
    htcOA.trans (finset_ico_sub_union le_rfl (by pm_omega) Finset.subset_union_left),
    by
      dsimp only [cEnd]
      pm_omega,
    fun t_f htf => onAccept_preserves_loopInv hLoop P (partyBit P.other) ep ix hEpLt m_mid hMidHi
      cEnd.data t_f hepA hepB hKeepEnd hmemOA htf,
    fun es rs hHon pos hSend hEp hIx hHalf t_f htf => ?_⟩
  rw [hEp] at hepA hepB hmemOA
  rw [hIx, ← hSend] at hmemOA
  exact ⟨_, onAccept_preserves_honestInv hB hHon P pos hHalf m_mid hMidHi
    cEnd.data t_f hepA hepB hKeepEnd hmemOA htf⟩

private theorem recvTagCheck7_noop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize qRem maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (recvTagCheck7 basePC exitPC))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (ans : Option (RecvResult (Plain ℓ))) (outBits : List Bool)
    (hEarly : ans = none ∨ ans = some .rejected)
    (hOutAns : outBits = @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ ans)
    (hoLen : outBits.length ≤ M.nAns)
    (m_mid : ℕ → ℕ) (hMid : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (c : RAMCfg rRefuse) (hpc : c.pc = basePC)
    (hOB : c.data.regs regOutB = M.outBufBase) (hAL : c.data.regs regAnsL = outBits.length)
    (hRegs : ∀ rg ∈ persistRegs, c.data.regs rg = snap.data.regs rg)
    (hMem : c.data.mem = writeWords m_mid M.outBufBase (packBits M.w outBits))
    (hTime : c.time + 7 ≤ maxTime) :
    ArmPost spec M bankSize qRem maxTime exitPC p outBits (insert M.outBufBase c.touched) 7
      (fun c' => ∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        ∀ t_f, (∀ a ∈ t_f, a < bankSize) → HonestInv M bankSize qRem es rs ⟨c'.data, t_f⟩) c := by
  have hFit2 := hB.fit_const (by decide : 2 ≤ 16)
  have hFit3 := hB.fit_const (by decide : 3 ≤ 16)
  obtain ⟨c', hs, hmem', hq', ht', ⟨hpc', htc'⟩, hfr'⟩ :=
    runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime) [regS1, regS2]
      (fun pc _ tc => pc = exitPC ∧ tc ⊆ insert M.outBufBase c.touched)
      hProg (by blk_ns (recvTagCheck7)) (by blk_nowr (recvTagCheck7)) 7 c hpc hTime (by
        rcases hEarly with rfl | rfl
        · have hAL1 : c.data.regs regAnsL = 1 := hAL.trans (hOutAns.trans encode_opt_recv_none ▸ rfl)
          exact ⟨2, by decide, by rseg [recvTagCheck7, hAL1, hFit2, Finset.subset_insert]⟩
        · have hOutEq : outBits = [true, false] := hOutAns.trans encode_opt_recv_rejected
          have hAL2 : c.data.regs regAnsL = 2 := hAL.trans (hOutEq ▸ rfl)
          let w0 := c.data.mem M.outBufBase
          have hw0_ne3 : w0 &&& 3 ≠ 3 := fun h => by
            have hb1 := ((and_three_eq_three_iff w0).1 h).2
            have htb1 : w0.testBit 1 = outBits[1]'(hOutEq ▸ by decide) := by
              rw [show w0 = writeWords m_mid M.outBufBase (packBits M.w outBits) M.outBufBase from
                congrFun hMem _]
              exact mem_base_testBit_eq hB.hw_pos m_mid outBits (hOutEq ▸ by decide)
                (by
                  have := hB.w_ge
                  pm_omega)
            rw [htb1] at hb1
            simp [hOutEq] at hb1
          have hFitAnd := hB.fit_const (le_trans (Nat.and_le_right (n := w0) (m := 3)) (by decide : 3 ≤ 16))
          exact ⟨7, by decide, by
            rseg [recvTagCheck7, hAL2, hOB, show c.data.mem M.outBufBase = w0 from rfl,
              hw0_ne3, hFit2, hFit3, hFitAnd]⟩)
  exact armPost_of_noop hLoop hs hpc' ((hfr' regOutB (by decide)).trans hOB)
    ((hfr' regAnsL (by decide)).trans hAL)
    (hmem'.symm ▸ hMem.symm ▸ unpackWords_writeWords_packBits hB.hw_pos m_mid M.outBufBase outBits)
    hq' htc' ht' (reg_frame_trans (by decide) hfr' hRegs)
    (fun a ha => (congrFun hmem' a).trans (hMem ▸ writeWords_outBuf_memHi hB hoLen hMid a ha))

theorem injectParseCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize qRem maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (injectParseCode M basePC exitPC))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (ct : Bytes) (ans : Option (RecvResult (Plain ℓ)))
    (outBits : List Bool)
    (hOutAns : outBits = @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ ans)
    (m_mid : ℕ → ℕ) (hMid : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (c : RAMCfg rRefuse) (hpc : c.pc = basePC)
    (hPty : c.data.regs regParty = partyBit P)
    (hOB : c.data.regs regOutB = M.outBufBase)
    (hAL : c.data.regs regAnsL = outBits.length)
    (hoLen : outBits.length ≤ M.nAns)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      c.data.regs rg = snap.data.regs rg)
    (hMem : c.data.mem = writeWords m_mid M.outBufBase (packBits M.w outBits))
    (hTime : c.time + (24 * M.nAns + 19 * M.q + 30) ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = exitPC ∧
      c'.data.regs regOutB = M.outBufBase ∧
      c'.data.regs regAnsL = outBits.length ∧
      unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico M.outBufBase M.scratchCBase ∪
        Finset.Ico M.transBase M.arenaBase ∧
      c'.time ≤ c.time + (24 * M.nAns + 19 * M.q + 30) ∧
      (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        SessHonestAns M.ctCap M.w (Sum.inl (.inr (P, ct))) ans →
        ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
          ∃ es', HonestInv M bankSize qRem es'
            (match ans with
             | some (.accepted t' i' _) => rs.onAccept P ⟨P.other, t', i'⟩
             | _ => rs)
            ⟨c'.data, t_f⟩) := by
  have hw := hB.w_ge
  have hC := hB.chain
  have hPre65 := progAt_append_left hProg
  have hPre64 := progAt_append_left hPre65
  have hPre64' := progAt_append_left hPre64
  have hPre36 := progAt_append_left hPre64'
  have hPre8 : ProgAt p basePC (recvTagCheck7 basePC exitPC ++ [ .const regCurB 2 ]) :=
    progAt_append_left hPre36
  have hRd1 := progAt_append_right hPre36
  have hRd2 : ProgAt p (basePC + 36)
      (rdBoundedNatCode regOutB regCurB regAnsL regP2 regL1 regLoop regS2 regS3
        regZ regO regWidth (basePC + 36)) := by
    simpa [List.length_append, Nat.add_assoc] using progAt_append_right hPre64'
  have hp64 : p[basePC + 64]? = some (.bin .sub regS1 regO regParty) := by
    simpa [List.length_append, Nat.add_assoc] using (progAt_append_right hPre64) 0 (by simp)
  have hOnAcc : ProgAt p (basePC + 65) (onAcceptSubCode M (basePC + 65)) := by
    simpa [List.length_append, Nat.add_assoc] using progAt_append_right hPre65
  have hp94 : p[basePC + 94]? = some (.jump exitPC) := by
    simpa [List.length_append, Nat.add_assoc] using (progAt_append_right hProg) 0 (by simp)
  obtain ⟨hZ, hO, hW⟩ := zow_of_persist hLoop hRegs
  have hWF_o := wordsFor_mono M.w hoLen
  have hUnpC : unpackWords M.w c.data.mem M.outBufBase outBits.length = outBits :=
    hMem ▸ unpackWords_writeWords_packBits hB.hw_pos m_mid M.outBufBase outBits
  have hMemHiC : ∀ a, M.transBase ≤ a → c.data.mem a = snap.data.mem a := fun a ha =>
    hMem ▸ writeWords_outBuf_memHi hB hoLen hMid a ha
  rcases ans with _ | r
  · exact ArmPost.trans rfl rfl
      (recvTagCheck7_noop (spec := spec) (maxTime := maxTime) M hB (progAt_append_left hPre8)
        snap hLoop none outBits (Or.inl rfl) hOutAns hoLen m_mid hMid c hpc hOB hAL hRegs hMem (by pm_omega))
      ((finset_insert_ico_sub le_rfl (by pm_omega) Finset.subset_union_left).trans Finset.subset_union_left)
      (by pm_omega) (fun _ hHon' es rs hHon _ t_f htf => ⟨es, hHon' es rs hHon t_f htf⟩)
  · cases r with
    | rejected =>
      exact ArmPost.trans rfl rfl
        (recvTagCheck7_noop (spec := spec) (maxTime := maxTime) M hB (progAt_append_left hPre8)
          snap hLoop (some .rejected) outBits (Or.inr rfl) hOutAns hoLen m_mid hMid c hpc hOB hAL
          hRegs hMem (by pm_omega))
        ((finset_insert_ico_sub le_rfl (by pm_omega) Finset.subset_union_left).trans Finset.subset_union_left)
        (by pm_omega) (fun _ hHon' es rs hHon _ t_f htf => ⟨es, hHon' es rs hHon t_f htf⟩)
    | accepted t' i' msg =>
    have hOutEq : outBits =
        true :: true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ BitCodec.encode msg)) :=
      hOutAns.trans (encode_opt_recv_accepted t' i' msg)
    have hGe2 : 2 ≤ outBits.length := by
      rw [hOutEq]
      simp
    have hNotLt2 : ¬ (outBits.length < 2) := by pm_omega
    have hw0_eq3 : c.data.mem M.outBufBase &&& 3 = 3 := hMem ▸ mem_outBuf_and3_eq_three hB hOutEq
    obtain ⟨c₇, hSeg7', hMem7, hq7, ht7, ⟨hpc7, hTch7, hCur7⟩, hFr7⟩ :=
      runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime) [regS1, regS2, regCurB]
        (fun pc d tc => pc = basePC + 8 ∧ tc = insert M.outBufBase c.touched ∧ d.regs regCurB = 2)
        hPre8 (by simp [blkNoStore, instrIsStore])
        (fun rg hrg => by
          simp [blkWritesReg, recvTagCheck7, instrWritesReg]
          revert rg hrg
          decide)
        7 c hpc (by pm_omega) ⟨7, le_rfl, by
          rseg [recvTagCheck7, hAL, hNotLt2, hOB, hw0_eq3,
            hB.fit_const (by decide : 2 ≤ 16), hB.fit_const (by decide : 3 ≤ 16)]⟩
    have hOB7 := (hFr7 regOutB (by decide)).trans hOB
    have hAL7 := (hFr7 regAnsL (by decide)).trans hAL
    have hFitAL1 : Fits M.w (outBits.length + 1) := hB.fit_bits (by pm_omega)
    have hFitOBW : Fits M.w (M.outBufBase + wordsFor M.w outBits.length) := hB.fit_le_top (by pm_omega)
    obtain ⟨c₈, hsR1, hpc8, hmem8, hp1Lt8, hcurLe8, hExact1, hq8, htc8, ht8, hfr8⟩ :=
      rdBoundedNatCode_opt (spec := spec) (maxTime := maxTime) (v := t')
        (BitCodec.encode i' ++ BitCodec.encode msg) hB.hw_pos ⟨by decide, by decide⟩ hRd1 c₇ hpc7
        ((hFr7 regZ (by decide)).trans hZ) ((hFr7 regO (by decide)).trans hO)
        ((hFr7 regWidth (by decide)).trans hW) (hCur7 ▸ hAL7 ▸ hGe2)
        (fun _ => by
          rw [hMem7, hOB7, hAL7, hCur7, hUnpC, hOutEq]
          rfl)
        (hAL7 ▸ hFitAL1) (hOB7 ▸ hAL7 ▸ hFitOBW) (hAL7 ▸ hCur7 ▸ by pm_omega)
    have hOB8 := (hfr8 regOutB (by decide)).trans hOB7
    have hAL8 := (hfr8 regAnsL (by decide)).trans hAL7
    rw [hOB7, hAL7] at htc8
    rw [hAL7, hCur7] at ht8
    rw [hAL7] at hcurLe8
    obtain ⟨c₉, hsR2, hpc9, hmem9, _, _, hExact2, hq9, htc9, ht9, hfr9⟩ :=
      rdBoundedNatCode_opt (spec := spec) (maxTime := maxTime)
        (v := if t' < 2 ^ M.w then i' else 2 ^ M.w) (BitCodec.encode msg)
        hB.hw_pos ⟨by decide, by decide⟩ hRd2 c₈ hpc8
        ((hfr8 regZ (by decide)).trans ((hFr7 regZ (by decide)).trans hZ))
        ((hfr8 regO (by decide)).trans ((hFr7 regO (by decide)).trans hO))
        ((hfr8 regWidth (by decide)).trans ((hFr7 regWidth (by decide)).trans hW))
        (hAL8 ▸ hcurLe8)
        (fun hv => by
          have htLt : t' < 2 ^ M.w := by
            by_contra hnt
            simp [hnt] at hv
          simp only [htLt, ↓reduceIte]
          rw [hmem8, hMem7, hOB8, hAL8, (hExact1 htLt).2, hCur7, hUnpC, hOutEq, ← List.drop_drop]
          exact List.drop_left)
        (hAL8 ▸ hFitAL1) (hOB8 ▸ hAL8 ▸ hFitOBW) (hAL8 ▸ by pm_omega)
    rw [hOB8, hAL8] at htc9
    rw [hAL8] at ht9
    have hFr9 : ∀ rg : Fin rRefuse,
        rg ∉ [regCurB, regP1, regP2, regL1, regLoop, regS1, regS2, regS3] →
        c₉.data.regs rg = c.data.regs rg :=
      reg_frame_comp hfr9 (reg_frame_comp (W := [regCurB, regP1, regL1, regLoop, regS1, regS2, regS3])
        hfr8 hFr7)
    have hPty9 := (hFr9 regParty (by decide)).trans hPty
    have hO9 := (hFr9 regO (by decide)).trans hO
    let c₁₀ := RAMCfg.mk (basePC + 65) (c₉.data.set regS1 (partyBit P.other)) (c₉.time + 1)
      c₉.queries c₉.touched
    have hs64 : ramExec (spec := spec) M.w p maxTime c₉ = ramExec (spec := spec) M.w p maxTime c₁₀ := by
      simpa [c₁₀, hpc9] using exec_bin (spec := spec) c₉ (hpc9 ▸ hp64)
        (by simp [RAMBinOp.eval, hO9, hPty9, partyBit_other]) (hB.fit_partyBit P.other) (by pm_omega)
    have hS1Ne : ∀ rg, rg ≠ regS1 → c₁₀.data.regs rg = c₉.data.regs rg := fun rg hne =>
      Function.update_of_ne hne _ _
    have hArm := onAccept_jump_exec (spec := spec) (maxTime := maxTime) M hB hOnAcc
      (by simpa [Nat.add_assoc] using hp94) snap hLoop P outBits hoLen c.data.mem hMemHiC
      hUnpC (c₈.data.regs regP1) (c₉.data.regs regP2) hp1Lt8 c₁₀ rfl
      (hmem9.trans (hmem8.trans hMem7)) (by simp [c₁₀, RAMData.set])
      ((hS1Ne regP1 (by decide)).trans (hfr9 regP1 (by decide)))
      (hS1Ne regP2 (by decide)) ((hS1Ne regParty (by decide)).trans hPty9)
      ((hS1Ne regOutB (by decide)).trans ((hFr9 regOutB (by decide)).trans hOB))
      ((hS1Ne regAnsL (by decide)).trans ((hFr9 regAnsL (by decide)).trans hAL))
      (reg_frame_trans (S₂ := [regS1]) (by decide) (fun rg hne => hS1Ne rg (by simpa using hne))
        (reg_frame_trans (by decide) hFr9 hRegs))
      (by
        dsimp only [c₁₀]
        pm_omega)
    refine ArmPost.trans (hSeg7'.trans (hsR1.trans (hsR2.trans hs64)))
      (by simp [c₁₀, hq9, hq8, hq7]) hArm
      (finset_ico_sub_union le_rfl le_rfl ((htc9.trans (finset_ico_sub_union le_rfl (by pm_omega)
        (htc8.trans (finset_ico_sub_union le_rfl (by pm_omega)
          (hTch7 ▸ finset_insert_ico_sub le_rfl (by pm_omega) Finset.subset_union_left))))).trans
        Finset.subset_union_left))
      (by
        dsimp only [c₁₀]
        pm_omega) fun _ hHon12 es rs hHon hSHA t_f htf => ?_
    obtain ⟨ht'Lt, hi'Lt⟩ : t' < 2 ^ (M.w - 2) ∧ i' < 2 ^ M.w := hSHA
    have htLtW : t' < 2 ^ M.w := lt_trans ht'Lt (Nat.pow_lt_pow_right (by decide) (by pm_omega))
    have hPosHalf : t' + qRem < 2 ^ (M.w - 1) := by
      have := hHon.cnt_le
      have := hB.bank_le
      have : 2 ^ (M.w - 4) ≤ 2 ^ (M.w - 2) := Nat.pow_le_pow_right (by decide) (by pm_omega)
      have : 2 * 2 ^ (M.w - 2) = 2 ^ (M.w - 1) := by
        rw [← pow_succ', show M.w - 2 + 1 = M.w - 1 by pm_omega]
      pm_omega
    exact hHon12 es rs hHon ⟨P.other, t', i'⟩ rfl (hExact1 htLtW).1
      (by simpa [htLtW] using (hExact2 (by simpa [htLtW] using hi'Lt)).1) hPosHalf t_f htf

abbrev onSendPreA (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .branch (.eq regAnsL regZ) exitPC,
    .load regS1 regOutB,
    .bin .and regS1 regS1 regO,
    .branch (.eq regS1 regZ) exitPC,
    .branch (.eq regParty regZ) (basePC + 8),
    .copy regP1 regEpB,
    .copy regP2 regIdxB,
    .jump (basePC + 10),
    .copy regP1 regEpA,
    .copy regP2 regIdxA,
    .bin .and regS1 regP1 regO,
    .branch (.eq regS1 regParty) (basePC + 14),
    .bin .add regP2 regP2 regO,
    .jump (basePC + 20),
    .copy regP2 regO,
    .bin .sub regS2 regWidth regO,
    .bin .shiftLeft regS2 regO regS2,
    .branch (.lt regP1 regS2) (basePC + 19),
    .jump (basePC + 20),
    .bin .add regP1 regP1 regO,
    .branch (.eq regParty regZ) (basePC + 24),
    .copy regEpB regP1,
    .copy regIdxB regP2,
    .jump (basePC + 26),
    .copy regEpA regP1,
    .copy regIdxA regP2 ]

abbrev onSendPreB (M : RefuseParams) (basePC : ℕ) : RAMProgram rRefuse :=
  [ .const regS2 6,
    .bin .mul regCurB regCnt regS2,
    .const regS2 M.transBase,
    .bin .add regCurB regS2 regCurB,
    .bin .add regS3 regCurB regO,
    .store regS3 regParty,
    .bin .add regS3 regS3 regO,
    .store regS3 regP1,
    .bin .add regS3 regS3 regO,
    .store regS3 regP2,
    .bin .sub regL1 regAnsL regO,
    .const regS2 M.ctCap,
    .branch (.lt regS2 regL1) (basePC + 72),
    .store regCurB regO,
    .bin .add regS3 regS3 regO,
    .store regS3 regL1,
    .bin .add regS3 regS3 regO,
    .store regS3 regHeap ]

abbrev onSendSuf (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .bin .div regS2 regL1 regWidth,
    .bin .add regS2 regS2 regO,
    .bin .add regHeap regHeap regS2,
    .jump (basePC + 73),
    .store regCurB regZ,
    .bin .add regCnt regCnt regO,
    .jump exitPC ]

/-- Sub-block 6 (`75` instructions): update `(epoch, idx)` and append a `TransRec` record on
`.transmit` / `.chall` returning `some ct` (`≤ 22 * M.ctCap + 50` steps, `0` queries). -/
@[expose] def onSendCode (M : RefuseParams) (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  onSendPreA basePC exitPC ++ onSendPreB M basePC ++
  bitSlicePackCode regOutB regO regL1 regHeap regCurB regZ regO regWidth regLoop
    regS1 regS2 regS3 (basePC + 44) ++
  onSendSuf basePC exitPC

@[simp] theorem onSendCode_length (M : RefuseParams) (basePC exitPC : ℕ) :
    (onSendCode M basePC exitPC).length = 75 := rfl

private structure TransSlotFits (M : RefuseParams) (j : ℕ) : Prop where
  fj : Fits M.w j
  f6j : Fits M.w (6 * j)
  fj6 : Fits M.w (j * 6)
  fTB : Fits M.w M.transBase
  fa0 : Fits M.w (M.transBase + 6 * j)
  fa1 : Fits M.w (M.transBase + 6 * j + 1)
  fa2 : Fits M.w (M.transBase + 6 * j + 2)
  fa3 : Fits M.w (M.transBase + 6 * j + 3)
  fa4 : Fits M.w (M.transBase + 6 * j + 4)
  fa5 : Fits M.w (M.transBase + 6 * j + 5)
  fj1 : Fits M.w (j + 1)

private theorem transSlot_fits {bankSize : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    {j : ℕ} (hj : j < M.q) : TransSlotFits M j := by
  have hBts := hB.bases_lt
  exact ⟨hB.fit_le_top (by pm_omega), hB.fit_le_top (by pm_omega), hB.fit_le_top (by pm_omega),
    hB.fit_le_top (by pm_omega), hB.fit_le_top (by pm_omega), hB.fit_le_top (by pm_omega),
    hB.fit_le_top (by pm_omega), hB.fit_le_top (by pm_omega), hB.fit_le_top (by pm_omega),
    hB.fit_le_top (by pm_omega), hB.fit_le_top (by pm_omega)⟩

private abbrev osNext (w : ℕ) (snap : RAMSnapshot rRefuse) (P : Party) : ℕ × ℕ :=
  let ep := if P = .A then snap.data.regs regEpA else snap.data.regs regEpB
  let idx := if P = .A then snap.data.regs regIdxA else snap.data.regs regIdxB
  (if ep % 2 = partyBit P then (if ep < 2 ^ (w - 1) then ep + 1 else ep) else ep,
   if ep % 2 = partyBit P then 1 else idx + 1)

section OnSendHelpers

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {M : RefuseParams} {bankSize qRem maxTime basePC exitPC : ℕ} {p : RAMProgram rRefuse}
  {snap : RAMSnapshot rRefuse} {P : Party} {ct : Bytes} {outBits : List Bool} {m0 : ℕ → ℕ}

private structure OnSendMid38 (M : RefuseParams) (basePC : ℕ)
    (snap : RAMSnapshot rRefuse) (P : Party) (ct : Bytes) (outBits : List Bool)
    (m0 : ℕ → ℕ) (t0 : Finset ℕ) (c₃₈ : RAMCfg rRefuse) : Prop where
  pc : c₃₈.pc = basePC + 26 + 12
  mem : c₃₈.data.mem = Function.update (Function.update
    (Function.update m0 (M.transBase + 6 * snap.data.regs regCnt + 1) (partyBit P))
    (M.transBase + 6 * snap.data.regs regCnt + 2) (osNext M.w snap P).1)
    (M.transBase + 6 * snap.data.regs regCnt + 3) (osNext M.w snap P).2
  touched : c₃₈.touched = insert (M.transBase + 6 * snap.data.regs regCnt + 3)
    (insert (M.transBase + 6 * snap.data.regs regCnt + 2)
      (insert (M.transBase + 6 * snap.data.regs regCnt + 1) (insert M.outBufBase t0)))
  curB : c₃₈.data.regs regCurB = M.transBase + 6 * snap.data.regs regCnt
  s3 : c₃₈.data.regs regS3 = M.transBase + 6 * snap.data.regs regCnt + 3
  l1 : c₃₈.data.regs regL1 = (BitCodec.encode ct).length
  s2 : c₃₈.data.regs regS2 = M.ctCap
  epA : c₃₈.data.regs regEpA = if P = .A then (osNext M.w snap P).1 else snap.data.regs regEpA
  epB : c₃₈.data.regs regEpB = if P = .B then (osNext M.w snap P).1 else snap.data.regs regEpB
  idxA : c₃₈.data.regs regIdxA = if P = .A then (osNext M.w snap P).2 else snap.data.regs regIdxA
  idxB : c₃₈.data.regs regIdxB = if P = .B then (osNext M.w snap P).2 else snap.data.regs regIdxB
  z : c₃₈.data.regs regZ = 0
  o : c₃₈.data.regs regO = 1
  w : c₃₈.data.regs regWidth = M.w
  cnt : c₃₈.data.regs regCnt = snap.data.regs regCnt
  heap : c₃₈.data.regs regHeap = snap.data.regs regHeap
  outB : c₃₈.data.regs regOutB = M.outBufBase
  ansL : c₃₈.data.regs regAnsL = outBits.length

private theorem osNext_bounds (hB : M.BoundsOK bankSize) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) : (osNext M.w snap P).1 < 2 ^ M.w ∧ (osNext M.w snap P).2 + qRem ≤ M.q := by
  have hw := hB.w_ge
  have hlt : 2 ^ (M.w - 1) < 2 ^ M.w := Nat.pow_lt_pow_right (by decide) (by pm_omega)
  have hEpA := hLoop.epA_lt
  have hEpB := hLoop.epB_lt
  have hIdxA := hLoop.idxA_le
  have hIdxB := hLoop.idxB_le
  cases P
  all_goals
    simp only [partyBit, reduceCtorEq, ↓reduceIte]
    refine ⟨?_, ?_⟩
    all_goals
      split_ifs
      all_goals pm_omega

private theorem onSend_mkLoopInv (hB : M.BoundsOK bankSize) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (d : RAMData rRefuse) (hZ : d.regs regZ = 0) (hO : d.regs regO = 1) (hW : d.regs regWidth = M.w)
    (hEpA : d.regs regEpA = if P = .A then (osNext M.w snap P).1 else snap.data.regs regEpA)
    (hEpB : d.regs regEpB = if P = .B then (osNext M.w snap P).1 else snap.data.regs regEpB)
    (hIdxA : d.regs regIdxA = if P = .A then (osNext M.w snap P).2 else snap.data.regs regIdxA)
    (hIdxB : d.regs regIdxB = if P = .B then (osNext M.w snap P).2 else snap.data.regs regIdxB)
    (hCnt : d.regs regCnt = snap.data.regs regCnt + 1) (hHpGe : snap.data.regs regHeap ≤ d.regs regHeap)
    (hHpLe : d.regs regHeap ≤ M.arenaBase + (M.q - qRem) * (wordsFor M.w M.ctCap + 1))
    (hOldTrans : ∀ j < snap.data.regs regCnt, ∀ k < 6,
      d.mem (M.transBase + 6 * j + k) = snap.data.mem (M.transBase + 6 * j + k))
    (hNewLive : d.mem (M.transBase + 6 * snap.data.regs regCnt) = 1 →
      d.mem (M.transBase + 6 * snap.data.regs regCnt + 2) < 2 ^ M.w ∧
      d.mem (M.transBase + 6 * snap.data.regs regCnt + 4) ≤ M.ctCap ∧
      M.arenaBase ≤ d.mem (M.transBase + 6 * snap.data.regs regCnt + 5) ∧
      d.mem (M.transBase + 6 * snap.data.regs regCnt + 5) +
        wordsFor M.w (d.mem (M.transBase + 6 * snap.data.regs regCnt + 4)) ≤ d.regs regHeap)
    (t_f : Finset ℕ) (htf : ∀ a ∈ t_f, a < bankSize) : LoopInv M bankSize qRem ⟨d, t_f⟩ := by
  obtain ⟨hNewEpLt, hNewIdxLe⟩ := osNext_bounds hB hLoop P
  have hIA0 := hLoop.idxA_le
  have hIB0 := hLoop.idxB_le
  have hCn0 := hLoop.cnt_le
  have hIteLt : ∀ {a} (p : Prop) [Decidable p], a < 2 ^ M.w →
      (if p then (osNext M.w snap P).1 else a) < 2 ^ M.w := fun _ _ ha => by
    split_ifs
    · exact hNewEpLt
    · exact ha
  have hIteLe : ∀ {a} (p : Prop) [Decidable p], a + (qRem + 1) ≤ M.q →
      (if p then (osNext M.w snap P).2 else a) + qRem ≤ M.q := fun _ _ ha => by
    split_ifs
    · exact hNewIdxLe
    · pm_omega
  exact
    { z_eq := hZ
      o_eq := hO
      w_eq := hW
      epA_lt := hEpA.symm ▸ hIteLt (P = .A) hLoop.epA_lt
      epB_lt := hEpB.symm ▸ hIteLt (P = .B) hLoop.epB_lt
      idxA_le := hIdxA.symm ▸ hIteLe (P = .A) hIA0
      idxB_le := hIdxB.symm ▸ hIteLe (P = .B) hIB0
      cnt_le := by
        dsimp only
        rw [hCnt]
        pm_omega
      heap_ge := le_trans hLoop.heap_ge hHpGe
      heap_le := hHpLe
      touched_lt := htf
      live_valid := fun j hj hAlive => by
        rw [hCnt] at hj
        by_cases hjc : j = snap.data.regs regCnt
        · exact hjc ▸ hNewLive (hjc ▸ hAlive)
        · have hjLt : j < snap.data.regs regCnt := by pm_omega
          have hA0 : d.mem (M.transBase + 6 * j) = snap.data.mem (M.transBase + 6 * j) := by
            simpa using hOldTrans j hjLt 0 (by decide)
          have hLV := hLoop.live_valid j hjLt (hA0 ▸ hAlive)
          rw [hOldTrans j hjLt 2 (by decide), hOldTrans j hjLt 4 (by decide),
            hOldTrans j hjLt 5 (by decide)]
          exact ⟨hLV.1, hLV.2.1, hLV.2.2.1, le_trans hLV.2.2.2 hHpGe⟩ }

private theorem onSend_to38 (hB : M.BoundsOK bankSize)
    (hPreA : ProgAt p basePC (onSendPreA basePC exitPC))
    (hPreB : ProgAt p (basePC + 26) (onSendPreB M basePC))
    (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (hOutEq : outBits = true :: BitCodec.encode ct) (hoLen : outBits.length ≤ M.nAns)
    (m_mid : ℕ → ℕ) (c : RAMCfg rRefuse) (hpc : c.pc = basePC) (hMem0 : c.data.mem = m0)
    (hMem : c.data.mem = writeWords m_mid M.outBufBase (packBits M.w outBits))
    (hPty : c.data.regs regParty = partyBit P) (hOB : c.data.regs regOutB = M.outBufBase)
    (hAL : c.data.regs regAnsL = outBits.length)
    (hRegs : ∀ rg ∈ persistRegs, c.data.regs rg = snap.data.regs rg)
    (hTime : c.time + 32 ≤ maxTime) :
    ∃ c₃₈ : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c₃₈ ∧
      c₃₈.queries = c.queries ∧ c₃₈.time ≤ c.time + 31 ∧
      OnSendMid38 M basePC snap P ct outBits m0 c.touched c₃₈ := by
  have hw := hB.w_ge
  have hC := hB.chain
  let addr := M.transBase + 6 * snap.data.regs regCnt
  let newEp := (osNext M.w snap P).1
  let newIdx := (osNext M.w snap P).2
  let cBitLen := (BitCodec.encode ct).length
  let cnt := snap.data.regs regCnt
  let epP := if P = .A then snap.data.regs regEpA else snap.data.regs regEpB
  let idxP := if P = .A then snap.data.regs regIdxA else snap.data.regs regIdxB
  have hOutLen : outBits.length = cBitLen + 1 := hOutEq ▸ rfl
  have hCntLt : cnt < M.q := by
    have := hLoop.cnt_le
    pm_omega
  have hSF := transSlot_fits M hB hCntLt
  let WPreA : List (Fin rRefuse) := [regS1, regS2, regP1, regP2, regEpA, regEpB, regIdxA, regIdxB]
  have hStepA := fun (Q : ℕ → RAMData rRefuse → Finset ℕ → Prop) (k : ℕ) (c1 : RAMCfg rRefuse)
      {pc1 : ℕ} (hpc1 : c1.pc = pc1) (ht1 : c1.time + k ≤ maxTime)
      (hR1 : ∃ n ≤ k, runSegSafe M.w basePC (onSendPreA basePC exitPC) n pc1 c1.data ∧
        let res := runSeg basePC (onSendPreA basePC exitPC) n pc1 c1.data c1.touched
        Q res.1 res.2.1 res.2.2) =>
    runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime) WPreA Q
      hPreA (by blk_ns (onSendPreA)) (by blk_nowr (onSendPreA)) k c1 hpc1 ht1 hR1
  let PreAInv (d : RAMData rRefuse) (eVal iVal : ℕ) : Prop :=
    d.regs regP1 = eVal ∧ d.regs regP2 = iVal ∧
    d.regs regEpA = snap.data.regs regEpA ∧ d.regs regEpB = snap.data.regs regEpB ∧
    d.regs regIdxA = snap.data.regs regIdxA ∧ d.regs regIdxB = snap.data.regs regIdxB
  obtain ⟨hZ, hO, hW⟩ := zow_of_persist hLoop hRegs
  have hIdxPLe : idxP + (qRem + 1) ≤ M.q := by
    cases P
    · exact hLoop.idxA_le
    · exact hLoop.idxB_le
  have hFit1 : Fits M.w 1 := hB.fit_const (by decide)
  have hFitP : Fits M.w (partyBit P) := hB.fit_partyBit P
  obtain ⟨c₁₀, hs10, hmem10, hq10, ht10, ⟨hpc10, htc10, hp1_10, hp2_10, hea10, heb10, hia10, hib10⟩,
    hfr10⟩ :=
    hStepA (fun pc d tc => pc = basePC + 10 ∧ tc = insert M.outBufBase c.touched ∧ PreAInv d epP idxP)
      8 c hpc (by pm_omega) (by
        have hAL1 : c.data.regs regAnsL = cBitLen + 1 := hAL.trans hOutLen
        have hALNe0 : cBitLen + 1 ≠ 0 := Nat.succ_ne_zero _
        have hw0_1 : c.data.mem M.outBufBase &&& 1 = 1 := hMem ▸ mem_outBuf_and1_eq hB hOutEq
        have hEpA0 := hRegs regEpA (by decide)
        have hIdxA0 := hRegs regIdxA (by decide)
        have hEpB0 := hRegs regEpB (by decide)
        have hIdxB0 := hRegs regIdxB (by decide)
        refine ⟨if P = .A then 7 else 8, by
          cases P
          all_goals decide, ?_⟩
        cases P
        all_goals
          rseg [onSendPreA, PreAInv, epP, idxP, hZ, hO, hEpA0, hIdxA0, hEpB0,
            hIdxB0, hPty, hOB, hAL1, hALNe0, partyBit, hw0_1, hFit1])
  obtain ⟨c₂₀, hs20, hmem20, hq20, ht20, ⟨hpc20, htc20, hp1_20, hp2_20, hea20, heb20, hia20, hib20⟩,
    hfr20'⟩ :=
    hStepA (fun pc d tc => pc = basePC + 20 ∧ tc = c₁₀.touched ∧ PreAInv d newEp newIdx)
      7 c₁₀ hpc10 (by pm_omega) (by
        have hO10 := (hfr10 regO (by decide)).trans hO
        have hW10 := (hfr10 regWidth (by decide)).trans hW
        have hPty10 := (hfr10 regParty (by decide)).trans hPty
        have hAndMod : epP &&& 1 = epP % 2 := Nat.and_one_is_mod epP
        have hShiftHalf : 1 <<< (M.w - 1) = 2 ^ (M.w - 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        by_cases hPar : epP % 2 = partyBit P
        · have hFitW1 : Fits M.w (M.w - 1) := lt_trans (by pm_omega : M.w - 1 < M.w) Nat.lt_two_pow_self
          have hFitHalf : Fits M.w (2 ^ (M.w - 1)) := Nat.pow_lt_pow_right (by decide) (by pm_omega)
          refine ⟨7, by decide, ?_⟩
          by_cases hHalf : epP < 2 ^ (M.w - 1)
          · have hFitEp1 : Fits M.w (epP + 1) := by
              unfold Fits
              have := Nat.pow_lt_pow_right (a := 2) (by decide) (by pm_omega : M.w - 1 < M.w)
              pm_omega
            rseg [onSendPreA, PreAInv, newEp, newIdx, osNext, epP, idxP, hO10, hW10, hPty10,
              hp1_10, hp2_10, hea10, heb10, hia10, hib10, hAndMod, hPar, hShiftHalf, hHalf,
              hFitP, hFitW1, hFitHalf, hFitEp1]
          · rseg [onSendPreA, PreAInv, newEp, newIdx, osNext, epP, idxP, hO10, hW10, hPty10,
              hp1_10, hp2_10, hea10, heb10, hia10, hib10, hAndMod, hPar, hShiftHalf, hHalf,
              hFitP, hFitW1, hFitHalf]
        · exact ⟨4, by decide, by
            rseg [onSendPreA, PreAInv, newEp, newIdx, osNext, epP, idxP, hO10, hW10, hPty10,
              hp1_10, hp2_10, hea10, heb10, hia10, hib10, hAndMod, hPar,
              hB.fit_const (by pm_omega : epP % 2 ≤ 16), hB.fit_le_top (by pm_omega : idxP + 1 ≤ M.memTop)]⟩)
  have hfr20 := reg_frame_comp (W := WPreA) hfr20' hfr10
  obtain ⟨c₂₆, hs26, hmem26', hq26', ht26, ⟨hpc26, htc26', hp1_26, hp2_26, hea26, heb26, hia26, hib26⟩,
    hfr26'⟩ :=
    hStepA (fun pc d tc => pc = basePC + 26 ∧ tc = c₂₀.touched ∧
        d.regs regP1 = newEp ∧ d.regs regP2 = newIdx ∧
        d.regs regEpA = (if P = .A then newEp else snap.data.regs regEpA) ∧
        d.regs regEpB = (if P = .B then newEp else snap.data.regs regEpB) ∧
        d.regs regIdxA = (if P = .A then newIdx else snap.data.regs regIdxA) ∧
        d.regs regIdxB = (if P = .B then newIdx else snap.data.regs regIdxB))
      4 c₂₀ hpc20 (by pm_omega) (by
        have hZ20 := (hfr20 regZ (by decide)).trans hZ
        have hPty20 := (hfr20 regParty (by decide)).trans hPty
        refine ⟨if P = .A then 3 else 4, by
          cases P
          all_goals decide, ?_⟩
        cases P
        all_goals
          rseg [onSendPreA, hZ20, hPty20, hp1_20, hp2_20, hea20, heb20, hia20, hib20, partyBit])
  have hmem26 : c₂₆.data.mem = m0 := hmem26'.trans (hmem20.trans (hmem10.trans hMem0))
  have hfr26 := reg_frame_comp (W := WPreA) hfr26' hfr20
  have hCnt26 : c₂₆.data.regs regCnt = cnt := (hfr26 regCnt (by decide)).trans (hRegs regCnt (by decide))
  have hO26 := (hfr26 regO (by decide)).trans hO
  have hPty26 := (hfr26 regParty (by decide)).trans hPty
  have hAL26 : c₂₆.data.regs regAnsL = cBitLen + 1 := (hfr26 regAnsL (by decide)).trans (hAL.trans hOutLen)
  have hFit6 : Fits M.w 6 := hB.fit_const (by decide)
  have hFitCBL : Fits M.w cBitLen := hB.fit_bits (by pm_omega)
  have hFitCap : Fits M.w M.ctCap := hB.fit_bits (by pm_omega)
  obtain ⟨c₃₈, hs38, hq38, ht38, ⟨hpc38, hmem38, htc38, hCB38, hS3_38, hL1_38, hS2_38⟩, hfr38⟩ :=
    runSeg_step_le (spec := spec) (w := M.w) (maxTime := maxTime)
      [regS2, regS3, regCurB, regL1]
      (fun pc d tc => pc = basePC + 26 + 12 ∧
        d.mem = Function.update (Function.update (Function.update m0 (addr + 1) (partyBit P))
          (addr + 2) newEp) (addr + 3) newIdx ∧
        tc = insert (addr + 3) (insert (addr + 2) (insert (addr + 1) c₂₆.touched)) ∧
        d.regs regCurB = addr ∧ d.regs regS3 = addr + 3 ∧
        d.regs regL1 = cBitLen ∧ d.regs regS2 = M.ctCap)
      hPreB (by blk_nowr (onSendPreB)) 12 c₂₆ hpc26 (by pm_omega) ⟨12, le_rfl, by
        rw [← hmem26]
        rseg [onSendPreB, hCnt26, hO26, hPty26, hp1_26, hp2_26, hAL26, Nat.mul_comm cnt 6,
          Nat.add_sub_cancel cBitLen 1, show M.transBase + 6 * cnt = addr from rfl,
          hFit6, hSF.f6j, hSF.fTB, hSF.fa0, hSF.fa1, hSF.fa2, hSF.fa3, hFitCBL, hFitCap]
        exact ⟨hSF.fa0, hSF.fa1, hSF.fa2, hSF.fa3⟩⟩
  have hKeep38 : ∀ rg ∈ [regZ, regO, regWidth, regCnt, regHeap, regOutB, regAnsL],
      c₃₈.data.regs rg = c.data.regs rg :=
    reg_frame_trans (by decide) hfr38 (fun rg hrg => hfr26 rg (by
      revert rg hrg
      decide))
  exact ⟨c₃₈, hs10.trans (hs20.trans (hs26.trans hs38)), hq38.trans (hq26'.trans (hq20.trans hq10)),
    by pm_omega,
    { pc := hpc38
      mem := hmem38
      touched := htc38.trans (by rw [htc26', htc20, htc10])
      curB := hCB38
      s3 := hS3_38
      l1 := hL1_38
      s2 := hS2_38
      epA := (hfr38 regEpA (by decide)).trans hea26
      epB := (hfr38 regEpB (by decide)).trans heb26
      idxA := (hfr38 regIdxA (by decide)).trans hia26
      idxB := (hfr38 regIdxB (by decide)).trans hib26
      z := (hKeep38 regZ (by decide)).trans hZ
      o := (hKeep38 regO (by decide)).trans hO
      w := (hKeep38 regWidth (by decide)).trans hW
      cnt := (hKeep38 regCnt (by decide)).trans (hRegs regCnt (by decide))
      heap := (hKeep38 regHeap (by decide)).trans (hRegs regHeap (by decide))
      outB := (hKeep38 regOutB (by decide)).trans hOB
      ansL := (hKeep38 regAnsL (by decide)).trans hAL }⟩

private theorem onSend_okArm (hB : M.BoundsOK bankSize)
    (hPreB : ProgAt p (basePC + 26) (onSendPreB M basePC))
    (hSl : ProgAt p (basePC + 44)
      (bitSlicePackCode regOutB regO regL1 regHeap regCurB regZ regO regWidth regLoop
        regS1 regS2 regS3 (basePC + 44)))
    (hSuf : ProgAt p (basePC + 68) (onSendSuf basePC exitPC))
    (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (hOutEq : outBits = true :: BitCodec.encode ct) (hoLen : outBits.length ≤ M.nAns)
    (hUnp0 : unpackWords M.w m0 M.outBufBase outBits.length = outBits)
    (hMemHi0 : ∀ a, M.transBase ≤ a → m0 a = snap.data.mem a)
    (hCapLe : (BitCodec.encode ct).length ≤ M.ctCap)
    (t0 : Finset ℕ) (c₃₈ : RAMCfg rRefuse)
    (h38 : OnSendMid38 M basePC snap P ct outBits m0 t0 c₃₈)
    (hTime : c₃₈.time + (22 * M.ctCap + 18) ≤ maxTime) :
    ArmPost spec M bankSize qRem maxTime exitPC p outBits
      (t0 ∪ Finset.Ico M.outBufBase M.scratchCBase ∪ Finset.Ico M.transBase M.memTop)
      (22 * M.ctCap + 18)
      (fun c' => ∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
          ∃ es', HonestInv M bankSize qRem es' (rs.onSend P ct) ⟨c'.data, t_f⟩) c₃₈ := by
  have hC := hB.chain
  let cBitLen := (BitCodec.encode ct).length
  let cnt := snap.data.regs regCnt
  let addr := M.transBase + 6 * cnt
  let hp := snap.data.regs regHeap
  let newEp := (osNext M.w snap P).1
  let newIdx := (osNext M.w snap P).2
  let mFull := Function.update (Function.update (Function.update c₃₈.data.mem addr 1)
    (addr + 4) cBitLen) (addr + 5) hp
  have hOutLen : outBits.length = cBitLen + 1 := hOutEq ▸ rfl
  have hCntLt : cnt < M.q := by
    have := hLoop.cnt_le
    pm_omega
  have hSF := transSlot_fits M hB hCntLt
  have hNotOver : ¬ M.ctCap < cBitLen := Nat.not_lt_of_ge hCapLe
  have hFitCBL : Fits M.w cBitLen := hB.fit_bits (by pm_omega)
  have hmFullEq : mFull = Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update m0 (addr + 1) (partyBit P))
        (addr + 2) newEp) (addr + 3) newIdx) addr 1) (addr + 4) cBitLen) (addr + 5) hp := by
    dsimp only [mFull]
    rw [h38.mem]
  have hM6 : (mFull addr = 1 ∧ mFull (addr + 1) = partyBit P ∧ mFull (addr + 2) = newEp ∧
      mFull (addr + 3) = newIdx ∧ mFull (addr + 4) = cBitLen ∧ mFull (addr + 5) = hp) ∧
      (∀ x, x < addr ∨ addr + 5 < x → mFull x = m0 x) := by
    rw [hmFullEq]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun x hx => ?_⟩
    all_goals repeat rw [Function.update_of_ne (by pm_omega)]
    all_goals exact Function.update_self ..
  have hFa4 : Fits M.w (M.transBase + (6 * cnt + 4)) := by
    rw [← Nat.add_assoc]
    exact hSF.fa4
  have hFa5 : Fits M.w (M.transBase + (6 * cnt + 5)) := by
    rw [← Nat.add_assoc]
    exact hSF.fa5
  obtain ⟨c₄₄, hs44, hq44, ht44, ⟨hpc44, hmem44, htc44, hL1_44⟩, hfr44⟩ :=
    runSeg_step_le (spec := spec) (w := M.w) (maxTime := maxTime) [regS2, regS3, regCurB, regL1]
      (fun pc d tc => pc = basePC + 44 ∧ d.mem = mFull ∧
        tc = insert (addr + 5) (insert (addr + 4) (insert addr c₃₈.touched)) ∧
        d.regs regL1 = cBitLen)
      hPreB (by blk_nowr (onSendPreB)) 6 c₃₈ h38.pc (by pm_omega) ⟨6, le_rfl, by
        rseg [onSendPreB, mFull, addr, cnt, cBitLen, hp, h38.o, h38.heap, h38.curB, h38.s3,
          h38.l1, h38.s2, hNotOver, Nat.add_assoc]
        exact ⟨hFa4, hFa5⟩⟩
  have hOB44 := (hfr44 regOutB (by decide)).trans h38.outB
  have hO44 := (hfr44 regO (by decide)).trans h38.o
  have hHp44 : c₄₄.data.regs regHeap = hp := (hfr44 regHeap (by decide)).trans h38.heap
  have hHpGe : M.arenaBase ≤ hp := hLoop.heap_ge
  have hHpStepLe : hp + (cBitLen / M.w + 1) ≤
      M.arenaBase + (M.q - qRem) * (wordsFor M.w M.ctCap + 1) := by
    have h1 := hLoop.heap_le
    have h2 := div_add_one_le_wordsFor_add_one hB.hw_pos hCapLe
    have h3 := hLoop.cnt_le
    rw [show M.q - qRem = (M.q - (qRem + 1)) + 1 by pm_omega, Nat.add_mul, Nat.one_mul]
    dsimp only [hp, cBitLen]
    pm_omega
  have hHpTop : hp + (cBitLen / M.w + 1) ≤ M.memTop :=
    le_trans hHpStepLe (by
      have := Nat.mul_le_mul_right (wordsFor M.w M.ctCap + 1) (Nat.sub_le M.q qRem)
      pm_omega)
  have hWF_le_div := wordsFor_le_div_succ M.w cBitLen
  have hWF_out : wordsFor M.w (1 + cBitLen) ≤ wordsFor M.w M.nAns := wordsFor_mono M.w (by pm_omega)
  obtain ⟨c₆₈, hsSl, hpc68, _, hMem68, hq68, htc68, ht68, hfr68⟩ :=
    bitSlicePackCode_exec (spec := spec) (maxTime := maxTime) hB.hw_pos ⟨by decide, by decide⟩
      hSl c₄₄ hpc44 ((hfr44 regZ (by decide)).trans h38.z) hO44
      ((hfr44 regWidth (by decide)).trans h38.w) (Or.inl (hOB44 ▸ hO44 ▸ hL1_44 ▸ hHp44 ▸ by pm_omega))
      (hO44 ▸ hL1_44 ▸ hB.fit_bits (by pm_omega))
      (hOB44 ▸ hO44 ▸ hL1_44 ▸ hB.fit_le_top (by pm_omega))
      (hL1_44 ▸ hFitCBL) (hHp44 ▸ hL1_44 ▸ hB.fit_le_top (by pm_omega)) (hL1_44 ▸ by pm_omega)
  have hSliceCt : (unpackWords M.w c₄₄.data.mem (c₄₄.data.regs regOutB)
      (c₄₄.data.regs regO + c₄₄.data.regs regL1)).drop (c₄₄.data.regs regO) =
      BitCodec.encode ct := by
    rw [hOB44, hO44, hL1_44, hmem44, show 1 + cBitLen = outBits.length by pm_omega,
      unpackWords_outBuf_of_lt_trans hB hoLen (m₂ := m0)
        (fun a ha => hM6.2 a (Or.inl (by pm_omega))), hUnp0, hOutEq]
    rfl
  rw [hSliceCt, hHp44, hmem44] at hMem68
  rw [hOB44, hO44, hL1_44, hHp44] at htc68
  rw [hL1_44] at ht68
  have hTc44Sub : c₄₄.touched ⊆ t0 ∪ Finset.Ico M.outBufBase M.scratchCBase ∪
      Finset.Ico M.transBase M.memTop := by
    rw [htc44, h38.touched]
    simpa only [List.map, List.foldr, Nat.add_zero] using finset_ins_slot (by pm_omega) (by pm_omega)
      ((finset_insert_ico_sub le_rfl (by pm_omega) Finset.subset_union_left).trans
        Finset.subset_union_left) [5, 4, 0, 3, 2, 1] (by decide)
  have hTc68Sub : c₆₈.touched ⊆ t0 ∪ Finset.Ico M.outBufBase M.scratchCBase ∪
      Finset.Ico M.transBase M.memTop :=
    htc68.trans (finset_ico_sub_union (by pm_omega) (by pm_omega)
      (Finset.union_subset hTc44Sub ((Finset.Ico_subset_Ico le_rfl (by pm_omega)).trans
        (Finset.subset_union_right.trans Finset.subset_union_left))))
  have hKeep68 := reg_frame_comp (W := [regCurB, regLoop, regS1, regS2, regS3, regL1]) hfr68 hfr44
  have hL1_68 : c₆₈.data.regs regL1 = cBitLen := (hfr68 regL1 (by decide)).trans hL1_44
  have hO68 := (hKeep68 regO (by decide)).trans h38.o
  have hW68 := (hKeep68 regWidth (by decide)).trans h38.w
  have hCnt68 : c₆₈.data.regs regCnt = cnt := (hKeep68 regCnt (by decide)).trans h38.cnt
  have hHp68 : c₆₈.data.regs regHeap = hp := (hKeep68 regHeap (by decide)).trans h38.heap
  have hFitDiv : Fits M.w (cBitLen / M.w) := lt_of_le_of_lt (Nat.div_le_self _ _) hFitCBL
  have hFitDiv1 : Fits M.w (cBitLen / M.w + 1) := hB.fit_le_top (by pm_omega)
  have hFitHp1 : Fits M.w (hp + (cBitLen / M.w + 1)) := hB.fit_le_top hHpTop
  obtain ⟨c₇₅, hs75, hq75, ht75, ⟨hpc75, hmem75, htc75, hHp75, hCnt75⟩, hfr75⟩ :=
    runSeg_step_le (spec := spec) (w := M.w) (maxTime := maxTime)
      [regS2, regHeap, regCnt]
      (fun pc d tc => pc = exitPC ∧ d.mem = c₆₈.data.mem ∧ tc = c₆₈.touched ∧
        d.regs regHeap = hp + (cBitLen / M.w + 1) ∧ d.regs regCnt = cnt + 1)
      hSuf (by blk_nowr (onSendSuf)) 6 c₆₈ (by pm_omega) (by pm_omega) ⟨6, le_rfl, by
        rseg [onSendSuf, hL1_68, hO68, hW68, hCnt68, hHp68, hFitDiv, hFitDiv1, hFitHp1, hSF.fj1]⟩
  have hMem75Eq : c₇₅.data.mem = writeWords mFull hp (packBits M.w (BitCodec.encode ct)) :=
    hmem75.trans hMem68
  have hKeep75 := reg_frame_comp
    (W := [regCurB, regLoop, regS1, regS2, regS3, regL1, regHeap, regCnt]) hfr75 hKeep68
  have hEpA75 := (hKeep75 regEpA (by decide)).trans h38.epA
  have hEpB75 := (hKeep75 regEpB (by decide)).trans h38.epB
  have hIdxA75 := (hKeep75 regIdxA (by decide)).trans h38.idxA
  have hIdxB75 := (hKeep75 regIdxB (by decide)).trans h38.idxB
  have hOldTrans : ∀ j < cnt, ∀ k < 6,
      c₇₅.data.mem (M.transBase + 6 * j + k) = snap.data.mem (M.transBase + 6 * j + k) :=
    fun j hj k hk => by
      rw [hMem75Eq, writeWords_out _ _ _ _ (Or.inl (by pm_omega)), hM6.2 _ (Or.inl (by pm_omega))]
      exact hMemHi0 _ (by pm_omega)
  have hNewTrans : c₇₅.data.mem addr = 1 ∧ c₇₅.data.mem (addr + 1) = partyBit P ∧
      c₇₅.data.mem (addr + 2) = newEp ∧ c₇₅.data.mem (addr + 3) = newIdx ∧
      c₇₅.data.mem (addr + 4) = cBitLen ∧ c₇₅.data.mem (addr + 5) = hp := by
    have hOutHp : ∀ k < 6, c₇₅.data.mem (addr + k) = mFull (addr + k) :=
      fun k hk => hMem75Eq ▸ writeWords_out _ _ _ _ (Or.inl (by pm_omega))
    have h0 : c₇₅.data.mem addr = mFull addr := by simpa using hOutHp 0 (by decide)
    rw [h0, hOutHp 1 (by decide), hOutHp 2 (by decide), hOutHp 3 (by decide),
      hOutHp 4 (by decide), hOutHp 5 (by decide)]
    exact hM6.1
  have hLoop75 := onSend_mkLoopInv hB hLoop c₇₅.data
    ((hKeep75 regZ (by decide)).trans h38.z) ((hKeep75 regO (by decide)).trans h38.o)
    ((hKeep75 regWidth (by decide)).trans h38.w) hEpA75 hEpB75 hIdxA75 hIdxB75 hCnt75
    (hHp75 ▸ Nat.le_add_right _ _) (hHp75 ▸ hHpStepLe) hOldTrans fun _ => by
      rw [hNewTrans.2.2.1, hNewTrans.2.2.2.2.1, hNewTrans.2.2.2.2.2, hHp75]
      exact ⟨(osNext_bounds hB hLoop P).1, hCapLe, hHpGe,
        Nat.add_le_add_left (wordsFor_le_div_succ M.w cBitLen) hp⟩
  refine ⟨c₇₅, hs44.trans (hsSl.trans hs75), hpc75,
    (hKeep75 regOutB (by decide)).trans h38.outB, (hKeep75 regAnsL (by decide)).trans h38.ansL,
    (unpackWords_outBuf_of_lt_trans hB hoLen (m₂ := m0) fun a ha => by
      rw [hMem75Eq, writeWords_out _ _ _ _ (Or.inl (by pm_omega))]
      exact hM6.2 a (Or.inl (by pm_omega))).trans hUnp0,
    hq75.trans (hq68.trans hq44), htc75 ▸ hTc68Sub, by pm_omega, hLoop75, fun es rs hHon t_f htf => ?_⟩
  have hEpPEq : (if P = .A then snap.data.regs regEpA else snap.data.regs regEpB) = rs.epoch P := by
    cases P
    · exact hHon.epA_eq
    · exact hHon.epB_eq
  have hIdxPEq : (if P = .A then snap.data.regs regIdxA else snap.data.regs regIdxB) = rs.idx P := by
    cases P
    · exact hHon.idxA_eq
    · exact hHon.idxB_eq
  have hEpPHalf : rs.epoch P + (qRem + 1) < 2 ^ (M.w - 1) := by
    cases P
    · exact hHon.epA_half
    · exact hHon.epB_half
  have hNewEpEq : newEp = if P.sendsIn (rs.epoch P + 1) then rs.epoch P + 1 else rs.epoch P := by
    have hLt : rs.epoch P < 2 ^ (M.w - 1) := by pm_omega
    simp [newEp, hEpPEq, sendsIn_succ_eq, hLt]
  have hNewIdxEq : newIdx = if P.sendsIn (rs.epoch P + 1) then 1 else rs.idx P + 1 := by
    simp [newIdx, hEpPEq, hIdxPEq, sendsIn_succ_eq]
  have hNewEpHalf : newEp + qRem < 2 ^ (M.w - 1) := by
    rw [hNewEpEq]
    split_ifs
    all_goals pm_omega
  have hOnSend : (∀ Q : Party, (rs.onSend P ct).epoch Q = if P = Q then newEp else rs.epoch Q) ∧
      (∀ Q : Party, (rs.onSend P ct).idx Q = if P = Q then newIdx else rs.idx Q) ∧
      (rs.onSend P ct).trans = (⟨P, newEp, newIdx⟩, ct) :: rs.trans := by
    unfold RefuseState.onSend
    rw [hNewEpEq, hNewIdxEq]
    cases P.sendsIn (rs.epoch P + 1)
    · refine ⟨fun Q => by
          by_cases hQ : P = Q
          all_goals simp [hQ],
        fun Q => by simp [Function.update_apply, eq_comm], by simp⟩
    · refine ⟨fun Q => by simp [Function.update_apply, eq_comm], fun Q => ?_, by simp⟩
      by_cases hQ : P = Q
      all_goals simp [hQ, eq_comm]
  have hHalfIte : ∀ {a} (p : Prop) [Decidable p], a + (qRem + 1) < 2 ^ (M.w - 1) →
      (if p then newEp else a) + qRem < 2 ^ (M.w - 1) := fun _ _ ha => by
    split_ifs
    · exact hNewEpHalf
    · pm_omega
  refine ⟨es ++ [⟨true, ⟨P, newEp, newIdx⟩, ct⟩],
    { toLoopInv := hLoop75 t_f htf
      epA_eq := (hHon.epA_eq ▸ hEpA75).trans (hOnSend.1 .A).symm
      epB_eq := (hHon.epB_eq ▸ hEpB75).trans (hOnSend.1 .B).symm
      epA_half := (hOnSend.1 .A).symm ▸ hHalfIte (P = .A) hHon.epA_half
      epB_half := (hOnSend.1 .B).symm ▸ hHalfIte (P = .B) hHon.epB_half
      idxA_eq := (hHon.idxA_eq ▸ hIdxA75).trans (hOnSend.2.1 .A).symm
      idxB_eq := (hHon.idxB_eq ▸ hIdxB75).trans (hOnSend.2.1 .B).symm
      cnt_eq := by
        rw [hCnt75, List.length_append, List.length_singleton]
        dsimp only [cnt]
        rw [hHon.cnt_eq]
      trans_eq := by rw [recsToTrans_append_live, hHon.trans_eq, hOnSend.2.2]
      table_eq := fun j hj => by
        rw [List.length_append, List.length_singleton] at hj
        by_cases hje : j < es.length
        · simp only [List.getElem_append_left hje]
          have hT := hHon.table_eq j hje
          dsimp only at hT ⊢
          have hjc : j < cnt := by
            dsimp only [cnt]
            rwa [hHon.cnt_eq]
          have h0 : c₇₅.data.mem (M.transBase + 6 * j) = snap.data.mem (M.transBase + 6 * j) := by
            simpa using hOldTrans j hjc 0 (by decide)
          rw [h0, hOldTrans j hjc 1 (by decide), hOldTrans j hjc 2 (by decide),
            hOldTrans j hjc 3 (by decide)]
          refine ⟨by
              have := hT.1
              pm_omega,
            hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, fun hAl => ?_⟩
          obtain ⟨hCap, hL4, hAr, hEnd, hWds⟩ := hT.2.2.2.2.2 hAl
          rw [hOldTrans j hjc 4 (by decide), hOldTrans j hjc 5 (by decide), hHp75]
          refine ⟨hCap, hL4, hAr, le_trans hEnd (Nat.le_add_right _ _), fun hw0 i hi => ?_⟩
          rw [hMem75Eq, writeWords_out _ _ _ _ (Or.inl (by pm_omega)),
            hM6.2 _ (Or.inr (by pm_omega)), hMemHi0 _ (by pm_omega)]
          exact hWds hw0 i hi
        · have hjeq : j = es.length := by pm_omega
          subst hjeq
          dsimp only
          simp only [List.getElem_append_right (Nat.le_refl es.length), Nat.sub_self,
            List.getElem_singleton]
          have hAddrEq : M.transBase + 6 * es.length = addr := by
            dsimp only [addr, cnt]
            rw [hHon.cnt_eq]
          rw [hAddrEq, hHp75]
          refine ⟨hNewEpHalf, hNewTrans.1, hNewTrans.2.1, hNewTrans.2.2.1, hNewTrans.2.2.2.1,
            fun _ => ⟨hCapLe, hNewTrans.2.2.2.2.1, hNewTrans.2.2.2.2.2.symm ▸ hHon.heap_ge,
              hNewTrans.2.2.2.2.2.symm ▸ Nat.add_le_add_left (wordsFor_le_div_succ M.w _) _,
              fun hw0 i hi => hNewTrans.2.2.2.2.2.symm ▸ hMem75Eq.symm ▸
                writeWords_in _ _ (packBits M.w (BitCodec.encode ct)) i
                  (by rwa [packBits_length hw0])⟩⟩ }⟩

end OnSendHelpers

theorem onSendCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize qRem maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (onSendCode M basePC exitPC))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (ans : Option Bytes) (outBits : List Bool)
    (hOutAns : outBits = BitCodec.encode ans)
    (m_mid : ℕ → ℕ) (hMid : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (c : RAMCfg rRefuse) (hpc : c.pc = basePC)
    (hPty : c.data.regs regParty = partyBit P)
    (hOB : c.data.regs regOutB = M.outBufBase)
    (hAL : c.data.regs regAnsL = outBits.length)
    (hoLen : outBits.length ≤ M.nAns)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      c.data.regs rg = snap.data.regs rg)
    (hMem : c.data.mem = writeWords m_mid M.outBufBase (packBits M.w outBits))
    (hTime : c.time + (22 * M.ctCap + 50) ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = exitPC ∧
      c'.data.regs regOutB = M.outBufBase ∧
      c'.data.regs regAnsL = outBits.length ∧
      unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico M.outBufBase M.scratchCBase ∪
        Finset.Ico M.transBase M.memTop ∧
      c'.time ≤ c.time + (22 * M.ctCap + 50) ∧
      (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        (∀ ct, ans = some ct → (BitCodec.encode ct).length ≤ M.ctCap) →
        ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
          ∃ es', HonestInv M bankSize qRem es'
            (match ans with | some ct => rs.onSend P ct | none => rs)
            ⟨c'.data, t_f⟩) := by
  have hC := hB.chain
  have hPre68 := progAt_append_left hProg
  have hPre44 := progAt_append_left hPre68
  have hPreA := progAt_append_left hPre44
  have hPreB : ProgAt p (basePC + 26) (onSendPreB M basePC) := by simpa using progAt_append_right hPre44
  have hSl : ProgAt p (basePC + 44)
      (bitSlicePackCode regOutB regO regL1 regHeap regCurB regZ regO regWidth regLoop
        regS1 regS2 regS3 (basePC + 44)) := by
    simpa [List.length_append, Nat.add_assoc] using progAt_append_right hPre68
  have hSuf : ProgAt p (basePC + 68) (onSendSuf basePC exitPC) := by
    simpa [List.length_append, Nat.add_assoc] using progAt_append_right hProg
  have hUnpC : unpackWords M.w c.data.mem M.outBufBase outBits.length = outBits :=
    hMem ▸ unpackWords_writeWords_packBits hB.hw_pos m_mid M.outBufBase outBits
  have hMemHiC : ∀ a, M.transBase ≤ a → c.data.mem a = snap.data.mem a := fun a ha =>
    hMem ▸ writeWords_outBuf_memHi hB hoLen hMid a ha
  rcases ans with _ | ct
  · have hOutEq : outBits = [false] := hOutAns.trans encode_opt_bytes_none
    have hAL1 : c.data.regs regAnsL = 1 := hAL.trans (hOutEq ▸ rfl)
    have hw0_0 : c.data.mem M.outBufBase &&& 1 = 0 := hMem ▸ mem_outBuf_and1_eq hB hOutEq
    obtain ⟨hZ', hO', _⟩ := zow_of_persist hLoop hRegs
    have hFit0 : Fits M.w 0 := hB.fit_const (by decide)
    obtain ⟨c₄, hs4, hmem4, hq4, ht4, ⟨hpc4, htc4, hP4⟩, hfr4⟩ :=
      runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime)
        [regS1, regS2, regP1, regP2, regEpA, regEpB, regIdxA, regIdxB]
        (fun pc d tc => pc = exitPC ∧ tc = insert M.outBufBase c.touched ∧
          ∀ rg ∈ persistRegs, d.regs rg = snap.data.regs rg)
        hPreA (by blk_ns (onSendPreA)) (by blk_nowr (onSendPreA))
        4 c hpc (by pm_omega) ⟨4, le_rfl, by
          rseg [onSendPreA, hZ', hO', hOB, hAL1, hw0_0, hFit0]
          intro rg hrg
          have hnw : rg ≠ regS1 := by
            revert rg hrg
            decide
          have hrg0 := hRegs rg hrg
          dsimp only [regS1] at hnw
          simp [hnw, hrg0]⟩
    refine ArmPost.trans rfl rfl
      (armPost_of_noop hLoop hs4 hpc4 ((hfr4 regOutB (by decide)).trans hOB)
        ((hfr4 regAnsL (by decide)).trans hAL) (hmem4 ▸ hUnpC) hq4
        ((htc4 ▸ finset_insert_ico_sub le_rfl (by pm_omega) Finset.subset_union_left).trans
          Finset.subset_union_left)
        (by pm_omega) hP4 (fun a ha => (congrFun hmem4 a).trans (hMemHiC a ha)))
      (Finset.Subset.refl _) le_rfl
      (fun _ hHon4 es rs hHon _ t_f htf => ⟨es, hHon4 es rs hHon t_f htf⟩)
  · have hOutEq : outBits = true :: BitCodec.encode ct := hOutAns.trans (encode_opt_bytes_some ct)
    obtain ⟨c₃₈, hs38, hq38, ht38, h38⟩ :=
      onSend_to38 (spec := spec) (maxTime := maxTime) hB hPreA hPreB hLoop hOutEq hoLen
        m_mid c hpc rfl hMem hPty hOB hAL hRegs (by pm_omega)
    by_cases hOver : M.ctCap < (BitCodec.encode ct).length
    · let cnt := snap.data.regs regCnt
      let addr := M.transBase + 6 * cnt
      have hCntLt : cnt < M.q := by
        have := hLoop.cnt_le
        pm_omega
      have hSF := transSlot_fits M hB hCntLt
      let c₇₂ := RAMCfg.mk (basePC + 68 + 4) c₃₈.data (c₃₈.time + 1) c₃₈.queries c₃₈.touched
      have y38 : ramExec (spec := spec) M.w p maxTime c₃₈ =
          ramExec (spec := spec) M.w p maxTime c₇₂ := by
        simpa [c₇₂, h38.pc, show basePC + 72 = basePC + 68 + 4 by pm_omega] using
          exec_branch_lt_true (spec := spec) c₃₈ (h38.pc ▸ (hPreB 12 (by simp)).trans rfl)
            (h38.s2 ▸ h38.l1 ▸ hOver) (by pm_omega)
      obtain ⟨c₇₅, hs75, hq75, ht75, ⟨hpc75, hmem75', htc75, hCnt75, hHp75⟩, hfr75⟩ :=
        runSeg_step_le (spec := spec) (w := M.w) (maxTime := maxTime)
          [regS2, regHeap, regCnt]
          (fun pc d tc => pc = exitPC ∧
            d.mem = Function.update c₃₈.data.mem addr 0 ∧
            tc = insert addr c₃₈.touched ∧ d.regs regCnt = cnt + 1 ∧
            d.regs regHeap = c₃₈.data.regs regHeap)
          hSuf (by blk_nowr (onSendSuf)) 3 c₇₂ (pc0 := basePC + 68 + 4) rfl
          (by
            dsimp only [c₇₂]
            pm_omega)
          ⟨3, le_rfl, by
            rseg [c₇₂, onSendSuf, addr, cnt, h38.z, h38.o, h38.cnt, h38.curB, hSF.fa0, hSF.fj1]⟩
      have hMem75 : c₇₅.data.mem = Function.update (Function.update (Function.update
          (Function.update c.data.mem (addr + 1) (partyBit P))
          (addr + 2) (osNext M.w snap P).1) (addr + 3) (osNext M.w snap P).2) addr 0 :=
        hmem75'.trans (congrArg (Function.update · _ 0) h38.mem)
      have hMemOut : ∀ x, x < addr → c₇₅.data.mem x = c.data.mem x := fun x hx => by
        rw [hMem75, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega),
          Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]
      have hTc75 : c₇₅.touched ⊆ c.touched ∪ Finset.Ico M.outBufBase M.scratchCBase ∪
          Finset.Ico M.transBase M.memTop := by
        rw [htc75, h38.touched]
        simpa only [List.map, List.foldr, Nat.add_zero] using finset_ins_slot (by pm_omega) (by pm_omega)
          ((finset_insert_ico_sub le_rfl (by pm_omega) Finset.subset_union_left).trans
            Finset.subset_union_left) [0, 3, 2, 1] (by decide)
      exact ⟨c₇₅, hs38.trans (y38.trans hs75), hpc75,
        (hfr75 regOutB (by decide)).trans h38.outB, (hfr75 regAnsL (by decide)).trans h38.ansL,
        (unpackWords_outBuf_of_lt_trans hB hoLen (m₂ := c.data.mem)
          (fun a ha => hMemOut a (by pm_omega))).trans hUnpC,
        hq75.trans hq38, hTc75,
        by
          dsimp only [c₇₂] at ht75
          pm_omega,
        onSend_mkLoopInv hB hLoop c₇₅.data
          ((hfr75 regZ (by decide)).trans h38.z) ((hfr75 regO (by decide)).trans h38.o)
          ((hfr75 regWidth (by decide)).trans h38.w) ((hfr75 regEpA (by decide)).trans h38.epA)
          ((hfr75 regEpB (by decide)).trans h38.epB) ((hfr75 regIdxA (by decide)).trans h38.idxA)
          ((hfr75 regIdxB (by decide)).trans h38.idxB) hCnt75 (by rw [hHp75, h38.heap])
          (by
            rw [hHp75, h38.heap]
            exact le_trans hLoop.heap_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by pm_omega)) _))
          (fun j hj k hk => (hMemOut _ (by pm_omega)).trans (hMemHiC _ (by pm_omega)))
          (fun hAlive => by
            dsimp only [addr, cnt] at hMem75
            rw [hMem75, Function.update_self] at hAlive
            cases hAlive),
        fun _ _ _ hCap => absurd (hCap ct rfl) (by pm_omega)⟩
    · exact ArmPost.trans hs38 hq38
        (onSend_okArm (spec := spec) (maxTime := maxTime) hB hPreB hSl hSuf hLoop hOutEq hoLen
          hUnpC hMemHiC (Nat.le_of_not_lt hOver) c.touched c₃₈ h38 (by pm_omega))
        (Finset.Subset.refl _) (by pm_omega)
        (fun _ hHon' es rs hHon _ t_f htf => hHon' es rs hHon t_f htf)

/-- Sub-block 7 (`119` instructions): on `.deliver (P, ct)`, if `ans = some (.accepted _ _ _)` and
`ctLen = regQLen - 4 ≤ M.ctCap`, slice `BitCodec.encode ct` into `M.scratchCBase`, reverse-scan
`M.transBase` for the newest live `(P.other, ct)` entry (`revFindPos`), and run `onAcceptSubCode`
on match (`≤ 22 * M.ctCap + M.q * (44 + 8 * wordsFor M.w M.ctCap) + 48` steps, `0` queries). -/
@[expose] def deliverLookupCode (M : RefuseParams) (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  let loopPC := basePC + 46
  [ .const regS2 2,
    .branch (.lt regAnsL regS2) exitPC,
    .load regS1 regOutB,
    .const regS2 3,
    .bin .and regS1 regS1 regS2,
    .branch (.eq regS1 regS2) (basePC + 7),
    .jump exitPC,
    .const regP2 4,
    .branch (.lt regQLen regP2) exitPC,
    .bin .sub regCurB regQLen regP2,
    .const regS2 M.ctCap,
    .branch (.lt regS2 regCurB) exitPC,
    .const regP1 M.scratchCBase ] ++
  bitSlicePackCode regO regP2 regCurB regP1 regL1 regZ regO regWidth regLoop
    regS1 regS2 regS3 (basePC + 13) ++
  [ .copy regQLen regCurB,
    .copy regTag regP1,
    .const regL1 0,
    .branch (.eq regCurB regZ) (basePC + 44),
    .bin .sub regL1 regCurB regO,
    .bin .div regL1 regL1 regWidth,
    .bin .add regL1 regL1 regO,
    .bin .sub regS1 regO regParty,
    .copy regLoop regCnt,
    .branch (.eq regLoop regZ) exitPC,
    .bin .sub regLoop regLoop regO,
    .const regS2 6,
    .bin .mul regCurB regLoop regS2,
    .const regS2 M.transBase,
    .bin .add regCurB regS2 regCurB,
    .load regS2 regCurB,
    .branch (.eq regS2 regO) (loopPC + 9),
    .jump loopPC,
    .bin .add regS3 regCurB regO,
    .load regS2 regS3,
    .branch (.eq regS2 regS1) (loopPC + 13),
    .jump loopPC,
    .const regS2 4,
    .bin .add regS3 regCurB regS2,
    .load regS2 regS3,
    .branch (.eq regS2 regQLen) (loopPC + 18),
    .jump loopPC,
    .bin .add regS3 regS3 regO,
    .load regP2 regS3 ] ++
  wordsEqCode regTag regP2 regL1 regP1 regCurB regS2 regS3 regZ regO (loopPC + 20) ++
  [ .branch (.eq regP1 regO) (loopPC + 34),
    .jump loopPC,
    .const regS2 6,
    .bin .mul regCurB regLoop regS2,
    .const regS2 M.transBase,
    .bin .add regCurB regS2 regCurB,
    .const regS2 2,
    .bin .add regS3 regCurB regS2,
    .load regP1 regS3,
    .bin .add regS3 regS3 regO,
    .load regP2 regS3 ] ++
  onAcceptSubCode M (loopPC + 43) ++
  [ .jump exitPC ]

@[simp] theorem deliverLookupCode_length (M : RefuseParams) (basePC exitPC : ℕ) :
    (deliverLookupCode M basePC exitPC).length = 119 := rfl

private abbrev delivPre13 (M : RefuseParams) (basePC exitPC : ℕ) : RAMProgram rRefuse :=
  recvTagCheck7 basePC exitPC ++
    [ .const regP2 4, .branch (.lt regQLen regP2) exitPC, .bin .sub regCurB regQLen regP2,
      .const regS2 M.ctCap, .branch (.lt regS2 regCurB) exitPC, .const regP1 M.scratchCBase ]

private abbrev delivMid9 (basePC : ℕ) : RAMProgram rRefuse :=
  [ .copy regQLen regCurB, .copy regTag regP1, .const regL1 0,
    .branch (.eq regCurB regZ) (basePC + 44), .bin .sub regL1 regCurB regO,
    .bin .div regL1 regL1 regWidth, .bin .add regL1 regL1 regO,
    .bin .sub regS1 regO regParty, .copy regLoop regCnt ]

private abbrev delivLoopPre (M : RefuseParams) (loopPC exitPC : ℕ) : RAMProgram rRefuse :=
  [ .branch (.eq regLoop regZ) exitPC, .bin .sub regLoop regLoop regO, .const regS2 6,
    .bin .mul regCurB regLoop regS2, .const regS2 M.transBase, .bin .add regCurB regS2 regCurB,
    .load regS2 regCurB, .branch (.eq regS2 regO) (loopPC + 9), .jump loopPC,
    .bin .add regS3 regCurB regO, .load regS2 regS3, .branch (.eq regS2 regS1) (loopPC + 13),
    .jump loopPC, .const regS2 4, .bin .add regS3 regCurB regS2, .load regS2 regS3,
    .branch (.eq regS2 regQLen) (loopPC + 18), .jump loopPC, .bin .add regS3 regS3 regO,
    .load regP2 regS3 ]

private abbrev delivPost (M : RefuseParams) (loopPC : ℕ) : RAMProgram rRefuse :=
  [ .branch (.eq regP1 regO) (loopPC + 34), .jump loopPC, .const regS2 6,
    .bin .mul regCurB regLoop regS2, .const regS2 M.transBase, .bin .add regCurB regS2 regCurB,
    .const regS2 2, .bin .add regS3 regCurB regS2, .load regP1 regS3,
    .bin .add regS3 regS3 regO, .load regP2 regS3 ]

/-- Inductive reverse-scan helper for `deliverLookupCode` (`k` from `regCnt` down to `0`). -/
private theorem deliver_loop_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {M : RefuseParams} {bankSize qRem maxTime basePC exitPC : ℕ} {p : RAMProgram rRefuse}
    {snap : RAMSnapshot rRefuse} {P : Party} {ct : Bytes} {outBits : List Bool} {m_sc : ℕ → ℕ}
    (hB : M.BoundsOK bankSize) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (hoLen : outBits.length ≤ M.nAns) (hCapLe : (BitCodec.encode ct).length ≤ M.ctCap)
    (hScHi : ∀ a, M.transBase ≤ a → m_sc a = snap.data.mem a)
    (hScUnp : unpackWords M.w m_sc M.outBufBase outBits.length = outBits)
    (hScWords : ∀ (hw : 0 < M.w) i (hi : i < wordsFor M.w (BitCodec.encode ct).length),
      m_sc (M.scratchCBase + i) = (packBits M.w (BitCodec.encode ct))[i]'(by
        rw [packBits_length hw]
        exact hi))
    (hLoopPre : ProgAt p (basePC + 46) (delivLoopPre M (basePC + 46) exitPC))
    (hWE : ProgAt p (basePC + 46 + 20)
      (wordsEqCode regTag regP2 regL1 regP1 regCurB regS2 regS3 regZ regO (basePC + 46 + 20)))
    (hPost : ProgAt p (basePC + 46 + 32) (delivPost M (basePC + 46)))
    (hOA : ProgAt p (basePC + 46 + 43) (onAcceptSubCode M (basePC + 46 + 43)))
    (hpEnd : p[basePC + 46 + 72]? = some (.jump exitPC)) :
    ∀ (k : ℕ) (c : RAMCfg rRefuse),
      k ≤ snap.data.regs regCnt →
      c.pc = basePC + 46 →
      c.data.mem = m_sc →
      c.data.regs regLoop = k →
      c.data.regs regQLen = (BitCodec.encode ct).length →
      c.data.regs regTag = M.scratchCBase →
      c.data.regs regL1 = wordsFor M.w (BitCodec.encode ct).length →
      c.data.regs regS1 = partyBit P.other →
      c.data.regs regParty = partyBit P →
      c.data.regs regOutB = M.outBufBase →
      c.data.regs regAnsL = outBits.length →
      (∀ rg ∈ persistRegs, c.data.regs rg = snap.data.regs rg) →
      c.time + (k * (24 + 8 * wordsFor M.w M.ctCap) + 19 * M.q + 20) ≤ maxTime →
      ArmPost spec M bankSize qRem maxTime exitPC p outBits
        (c.touched ∪ Finset.Ico M.scratchCBase M.memTop)
        (k * (24 + 8 * wordsFor M.w M.ctCap) + 19 * M.q + 20)
        (fun c' => ∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
            ∃ es', HonestInv M bankSize qRem es'
              (match revFindPos P (BitCodec.encode ct) (es.take k) with
               | some pos => rs.onAccept P pos
               | none => rs)
              ⟨c'.data, t_f⟩) c := by
  have hC := hB.chain
  let loopPC := basePC + 46
  have hCntLe : snap.data.regs regCnt ≤ M.q := by
    have := hLoop.cnt_le
    pm_omega
  have hFit2 := hB.fit_const (by decide : 2 ≤ 16)
  have hFit4 := hB.fit_const (by decide : 4 ≤ 16)
  have hFit6 := hB.fit_const (by decide : 6 ≤ 16)
  have hWF_ct := wordsFor_mono M.w hCapLe
  have hStepLP := fun (Q : ℕ → RAMData rRefuse → Finset ℕ → Prop) (n : ℕ) (c1 : RAMCfg rRefuse)
      (hpc1 : c1.pc = loopPC) (ht1 : c1.time + n ≤ maxTime)
      (hR1 : runSegSafe M.w loopPC (delivLoopPre M loopPC exitPC) n loopPC c1.data ∧
        let res := runSeg loopPC (delivLoopPre M loopPC exitPC) n loopPC c1.data c1.touched
        Q res.1 res.2.1 res.2.2) =>
    runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime)
      [regLoop, regCurB, regP2, regS2, regS3] Q hLoopPre (by blk_ns (delivLoopPre))
      (by blk_nowr (delivLoopPre)) n c1 hpc1 ht1 ⟨n, le_rfl, hR1⟩
  have hStepP11 := fun (Q : ℕ → RAMData rRefuse → Finset ℕ → Prop) (n : ℕ) (c1 : RAMCfg rRefuse)
      (hpc1 : c1.pc = loopPC + 32) (ht1 : c1.time + n ≤ maxTime)
      (hR1 : runSegSafe M.w (loopPC + 32) (delivPost M loopPC) n (loopPC + 32) c1.data ∧
        let res := runSeg (loopPC + 32) (delivPost M loopPC) n (loopPC + 32) c1.data c1.touched
        Q res.1 res.2.1 res.2.2) =>
    runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime)
      [regCurB, regP1, regP2, regS2, regS3] Q hPost (by blk_ns (delivPost))
      (by blk_nowr (delivPost)) n c1 hpc1 ht1 ⟨n, le_rfl, hR1⟩
  intro k
  induction k with
  | zero =>
      intro c _ hpc hMem hLp _ _ _ _ _ hOB hAL hPer hTime
      have hZ : c.data.regs regZ = 0 := (hPer regZ (by decide)).trans hLoop.z_eq
      let c₁ := RAMCfg.mk exitPC c.data (c.time + 1) c.queries c.touched
      have hs0 : ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_branch_eq_true (spec := spec) c
          (hpc ▸ (hLoopPre 0 (by simp)).trans rfl) (hLp.trans hZ.symm) (by pm_omega)
      exact ArmPost.trans rfl rfl
        (armPost_of_noop hLoop hs0 rfl hOB hAL (hMem ▸ hScUnp) rfl Finset.subset_union_left
          (by
            dsimp only [c₁]
            pm_omega)
          hPer (hMem ▸ hScHi))
        (Finset.Subset.refl _) le_rfl fun _ hHonN es rs hHon t_f htf =>
          ⟨es, hHonN es rs hHon t_f htf⟩
  | succ j ih =>
      intro c hkLe hpc hMem hLp hQL hTg hL1 hS1 hPty hOB hAL hPer hTime
      let addr := M.transBase + 6 * j
      have hjLtCnt : j < snap.data.regs regCnt := by pm_omega
      have hjLtQ : j < M.q := by pm_omega
      obtain ⟨hZ, hO, _⟩ := zow_of_persist hLoop hPer
      have hSF := transSlot_fits M hB hjLtQ
      have hJ6Eq : M.transBase + j * 6 = addr := by
        dsimp only [addr]
        pm_omega
      have hNe0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have hStepBd : (j + 1) * (24 + 8 * wordsFor M.w M.ctCap) =
          (24 + 8 * wordsFor M.w M.ctCap) + j * (24 + 8 * wordsFor M.w M.ctCap) := by
        rw [Nat.add_comm j 1, Nat.add_mul, Nat.one_mul]
      have hScSlot : ∀ d, m_sc (addr + d) = snap.data.mem (addr + d) := fun d =>
        hScHi (addr + d) (by
          dsimp only [addr]
          pm_omega)
      have hInsDs : ∀ {s : Finset ℕ} (ds : List ℕ), (∀ d ∈ ds, d < 6) →
          s ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop →
          (ds.map (addr + ·)).foldr insert s ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop :=
        fun ds hds hs => finset_ins_slot (by pm_omega) (by pm_omega) hs ds hds
      let LoopGoal : Prop :=
        ArmPost spec M bankSize qRem maxTime exitPC p outBits
          (c.touched ∪ Finset.Ico M.scratchCBase M.memTop)
          ((j + 1) * (24 + 8 * wordsFor M.w M.ctCap) + 19 * M.q + 20)
          (fun c' => ∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
            ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
              ∃ es', HonestInv M bankSize qRem es'
                (match revFindPos P (BitCodec.encode ct) (es.take (j + 1)) with
                 | some pos => rs.onAccept P pos
                 | none => rs)
                ⟨c'.data, t_f⟩) c
      have hStepMiss : ∀ (cM : RAMCfg rRefuse),
          ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime cM →
          cM.pc = loopPC → cM.data.mem = m_sc → cM.queries = c.queries →
          cM.touched ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop →
          cM.time ≤ c.time + (24 + 8 * wordsFor M.w M.ctCap) → cM.data.regs regLoop = j →
          (∀ rg : Fin rRefuse, rg ∉ [regLoop, regCurB, regP1, regP2, regS2, regS3] →
            cM.data.regs rg = c.data.regs rg) →
          (∀ es rs (hHon : HonestInv M bankSize (qRem + 1) es rs snap) (hjEs : j < es.length),
            ¬ ((es[j].alive && (es[j].pos.sender == P.other) &&
              decide (BitCodec.encode es[j].ct = BitCodec.encode ct)) = true)) →
          LoopGoal := by
        intro cM hsM hpcM hmemM hqM htcM htM hlpM hfrM hNoMatch
        have hRec := ih cM (by pm_omega) hpcM hmemM hlpM
          ((hfrM regQLen (by decide)).trans hQL) ((hfrM regTag (by decide)).trans hTg)
          ((hfrM regL1 (by decide)).trans hL1) ((hfrM regS1 (by decide)).trans hS1)
          ((hfrM regParty (by decide)).trans hPty) ((hfrM regOutB (by decide)).trans hOB)
          ((hfrM regAnsL (by decide)).trans hAL) (reg_frame_trans (by decide) hfrM hPer)
          (by omega)
        refine ArmPost.trans hsM hqM hRec (Finset.union_subset htcM Finset.subset_union_right)
          (by omega) fun _ hhon' es rs hHon t_f htf => ?_
        have hjEs : j < es.length := hHon.cnt_eq ▸ hjLtCnt
        rw [revFindPos_take_succ P (BitCodec.encode ct) es hjEs]
        have hNM := hNoMatch es rs hHon hjEs
        cases hCond : (es[j].alive && (es[j].pos.sender == P.other) &&
            decide (BitCodec.encode es[j].ct = BitCodec.encode ct))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hhon' es rs hHon t_f htf
        · exact absurd hCond hNM
      have finishMiss : ∀ (n : ℕ), n ≤ 16 →
          (runSegSafe M.w loopPC (delivLoopPre M loopPC exitPC) n loopPC c.data ∧
            let res := runSeg loopPC (delivLoopPre M loopPC exitPC) n loopPC c.data c.touched
            res.1 = loopPC ∧ res.2.1.regs regLoop = j ∧
            res.2.2 ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop) →
          (∀ es rs (hHon : HonestInv M bankSize (qRem + 1) es rs snap) (hjEs : j < es.length),
            ¬ ((es[j].alive && (es[j].pos.sender == P.other) &&
              decide (BitCodec.encode es[j].ct = BitCodec.encode ct)) = true)) →
          LoopGoal := fun n hn hRun hNM => by
        obtain ⟨cM, hExec, hMemE, hqM, htM, ⟨h1, h2, h3⟩, hFrE⟩ :=
          hStepLP (fun pc d tc => pc = loopPC ∧ d.regs regLoop = j ∧
            tc ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop) n c hpc (by pm_omega) hRun
        exact hStepMiss cM hExec h1 (hMemE.trans hMem) hqM h3 (by pm_omega) h2
          (fun rg hrg => hFrE rg (by
            revert rg hrg
            decide)) hNM
      by_cases hAlive : m_sc addr = 1
      · have hSnapAlive : snap.data.mem addr = 1 := (hScSlot 0).symm.trans hAlive
        have hLV_j := hLoop.live_valid j hjLtCnt hSnapAlive
        by_cases hSend : m_sc (addr + 1) = partyBit P.other
        · by_cases hLenEq : m_sc (addr + 4) = (BitCodec.encode ct).length
          · obtain ⟨c₂₀, hs17, hMem20, hq20, ht20, ⟨hpc20, htc20, hLp20, hP2_20⟩, hKeep20⟩ :=
              hStepLP (fun pc d tc => pc = loopPC + 20 ∧
                  tc = insert (addr + 5) (insert (addr + 4)
                    (insert (addr + 1) (insert addr c.touched))) ∧
                  d.regs regLoop = j ∧ d.regs regP2 = m_sc (addr + 5))
                17 c hpc (by pm_omega) (by
                  rseg [delivLoopPre, hLp, hZ, hO, hS1, hQL, hMem, hNe0, hJ6Eq, hAlive, hSend, hLenEq,
                    hSF.fj, hFit6, hSF.fj6, hSF.fTB, hSF.fa0, hSF.fa1, hFit4, hSF.fa4, hSF.fa5]
                  exact ⟨hSF.fa0, hSF.fa1, hSF.fa4, hSF.fa5⟩)
            have hMem20Eq : c₂₀.data.mem = m_sc := hMem20.trans hMem
            have hTg20 := (hKeep20 regTag (by decide)).trans hTg
            have hL1_20 := (hKeep20 regL1 (by decide)).trans hL1
            have hPtrSnap : m_sc (addr + 5) = snap.data.mem (addr + 5) := hScSlot 5
            have hLenSnap : snap.data.mem (addr + 4) = (BitCodec.encode ct).length :=
              (hScSlot 4).symm.trans hLenEq
            have hPtrEnd : m_sc (addr + 5) + wordsFor M.w (BitCodec.encode ct).length ≤ M.memTop := by
              rw [hPtrSnap, ← hLenSnap]
              have hHp := hLoop.heap_le
              have hSub := Nat.mul_le_mul_right (wordsFor M.w M.ctCap + 1) (Nat.sub_le M.q (qRem + 1))
              have hLV5 := hLV_j.2.2.2
              dsimp only [addr] at hLV5 ⊢
              pm_omega
            obtain ⟨c₃₂, hsWE, hpc32, hmem32, hres32, hq32, htc32, ht32, hfr32⟩ :=
              wordsEqCode_exec (spec := spec) (w := M.w) (maxTime := maxTime)
                ⟨by decide, by decide⟩ hWE c₂₀ hpc20
                ((hKeep20 regZ (by decide)).trans hZ) ((hKeep20 regO (by decide)).trans hO)
                (hL1_20 ▸ hB.fit_le_top (by pm_omega)) (hTg20 ▸ hL1_20 ▸ hB.fit_le_top (by pm_omega))
                (hP2_20 ▸ hL1_20 ▸ hB.fit_le_top hPtrEnd) (hL1_20 ▸ by pm_omega)
            rw [hMem20Eq] at hres32 hmem32
            rw [hTg20, hP2_20, hL1_20] at hres32 htc32
            rw [hL1_20] at ht32
            have hsTo32 := hs17.trans hsWE
            have hGeAr : M.arenaBase ≤ m_sc (addr + 5) := hPtrSnap ▸ hLV_j.2.2.1
            have hTc20Sub : c₂₀.touched ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop := by
              rw [htc20]
              simpa [Nat.add_zero] using hInsDs [5, 4, 1, 0] (by decide) Finset.subset_union_left
            have hTc32Sub : c₃₂.touched ⊆ c.touched ∪ Finset.Ico M.scratchCBase M.memTop :=
              htc32.trans (finset_ico_sub_union (by pm_omega) hPtrEnd
                (finset_ico_sub_union le_rfl (by pm_omega) hTc20Sub))
            have hKeep32 : ∀ rg : Fin rRefuse,
                rg ∉ [regLoop, regCurB, regP1, regP2, regS2, regS3] →
                c₃₂.data.regs rg = c.data.regs rg := reg_frame_comp hfr32 hKeep20
            have hO32 := (hKeep32 regO (by decide)).trans hO
            have hLp32 := (hfr32 regLoop (by decide)).trans hLp20
            by_cases hWordsEq : ∀ i < wordsFor M.w (BitCodec.encode ct).length,
                m_sc (M.scratchCBase + i) = m_sc (m_sc (addr + 5) + i)
            · have hRes1 : c₃₂.data.regs regP1 = 1 := by
                rw [hres32]
                exact ite_eq_left_iff.2 fun h => absurd hWordsEq h
              obtain ⟨c₄₃, hs10, hMem43, hq43, ht43, ⟨hpc43', htc43, hP1_43, hP2_43⟩, hFr43⟩ :=
                hStepP11 (fun pc d tc => pc = loopPC + 32 + 11 ∧
                    tc = insert (addr + 3) (insert (addr + 2) c₃₂.touched) ∧
                    d.regs regP1 = m_sc (addr + 2) ∧ d.regs regP2 = m_sc (addr + 3))
                  10 c₃₂ (by pm_omega : c₃₂.pc = loopPC + 32) (by pm_omega) (by
                    rseg [delivPost, loopPC, hRes1, hO32, hLp32, hJ6Eq, hmem32, hFit6, hSF.fj6,
                      hSF.fTB, hSF.fa0, hFit2, hSF.fa2, hSF.fa3,
                      show basePC + 46 + 32 ≤ basePC + 46 + 34 by pm_omega,
                      show basePC + 46 + 34 - (basePC + 46 + 32) = 2 by pm_omega]
                    exact ⟨hSF.fa0, hSF.fa2, hSF.fa3⟩)
              have hKeep43 : ∀ rg : Fin rRefuse,
                  rg ∉ [regLoop, regCurB, regP1, regP2, regS2, regS3] →
                  c₄₃.data.regs rg = c.data.regs rg := reg_frame_comp hFr43 hKeep32
              have hOAarm := onAccept_jump_exec (spec := spec) (maxTime := maxTime) M hB hOA
                (by simpa [Nat.add_assoc] using hpEnd) snap hLoop P outBits hoLen
                m_sc hScHi hScUnp (m_sc (addr + 2)) (m_sc (addr + 3)) ((hScSlot 2) ▸ hLV_j.1) c₄₃
                (by pm_omega) (hMem43.trans hmem32) ((hKeep43 regS1 (by decide)).trans hS1)
                hP1_43 hP2_43 ((hKeep43 regParty (by decide)).trans hPty)
                ((hKeep43 regOutB (by decide)).trans hOB) ((hKeep43 regAnsL (by decide)).trans hAL)
                (reg_frame_trans (by decide) hKeep43 hPer) (by pm_omega)
              refine ArmPost.trans (hsTo32.trans hs10) (hq43.trans (hq32.trans hq20)) hOAarm
                (finset_ico_sub_union (by pm_omega) (by pm_omega)
                  (htc43 ▸ hInsDs [3, 2] (by decide) hTc32Sub))
                (by pm_omega) fun _ hHonEnd es rs hHon t_f htf => ?_
              have hjEs : j < es.length := hHon.cnt_eq ▸ hjLtCnt
              have hTj := hHon.table_eq j hjEs
              dsimp only at hTj
              have hAlTrue : es[j].alive = true := by
                have hA := hTj.2.1
                rw [← (show m_sc addr = snap.data.mem addr by simpa using hScSlot 0), hAlive] at hA
                by_contra hF
                simp [Bool.eq_false_iff.2 hF] at hA
              have hSendEq : es[j].pos.sender = P.other :=
                partyBit_inj.1 (((hScSlot 1).symm.trans hSend).symm.trans hTj.2.2.1).symm
              obtain ⟨_, hL4, hArJ, _, hWdsJ⟩ := hTj.2.2.2.2.2 hAlTrue
              have hLenCtJ := hL4.symm.trans hLenSnap
              have hCtBitsEq : BitCodec.encode es[j].ct = BitCodec.encode ct :=
                (packBits_eq_iff hB.hw_pos hLenCtJ).1 (List.ext_getElem
                  (by rw [packBits_length hB.hw_pos, packBits_length hB.hw_pos, hLenCtJ])
                  fun i _ h2 => by
                    have hiW : i < wordsFor M.w (BitCodec.encode ct).length := by
                      rwa [packBits_length hB.hw_pos] at h2
                    have hEqM := hWordsEq i hiW
                    rw [hPtrSnap, hScHi (snap.data.mem (addr + 5) + i) (by
                      dsimp only [addr] at hArJ ⊢
                      pm_omega)] at hEqM
                    exact (hWdsJ hB.hw_pos i (by rwa [hLenCtJ])).symm.trans
                      (hEqM.symm.trans (hScWords hB.hw_pos i hiW)))
              rw [revFindPos_take_succ P (BitCodec.encode ct) es hjEs]
              simp only [show (es[j].alive && (es[j].pos.sender == P.other) &&
                decide (BitCodec.encode es[j].ct = BitCodec.encode ct)) = true by
                  simp [hAlTrue, hSendEq, hCtBitsEq], ↓reduceIte]
              exact hHonEnd es rs hHon es[j].pos hSendEq ((hScSlot 2).trans hTj.2.2.2.1)
                ((hScSlot 3).trans hTj.2.2.2.2.1)
                (by
                  have := hTj.1
                  pm_omega) t_f htf
            · have hRes0 : c₃₂.data.regs regP1 = 0 := by
                rw [hres32]
                exact ite_eq_right_iff.2 fun h => absurd h hWordsEq
              obtain ⟨cM, hs2, hMem2, hq2, ht2, ⟨hpcM, htcM⟩, hFr2⟩ :=
                hStepP11 (fun pc _ tc => pc = loopPC ∧ tc = c₃₂.touched)
                  2 c₃₂ (by pm_omega : c₃₂.pc = loopPC + 32) (by pm_omega)
                  (by rseg [delivPost, loopPC, hRes0, hO32])
              refine hStepMiss cM (hsTo32.trans hs2) hpcM (hMem2.trans hmem32)
                (hq2.trans (hq32.trans hq20)) (htcM ▸ hTc32Sub) (by pm_omega)
                ((hFr2 regLoop (by decide)).trans hLp32) (reg_frame_comp hFr2 hKeep32)
                fun es rs hHon hjEs hCond => ?_
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
              have hTj := hHon.table_eq j hjEs
              dsimp only at hTj
              obtain ⟨_, _, hAr, _, hWdsJ⟩ := hTj.2.2.2.2.2 hCond.1.1
              refine hWordsEq fun i hi => ?_
              rw [hScWords hB.hw_pos i hi, hPtrSnap, hScHi _ (by
                dsimp only [addr] at hAr ⊢
                pm_omega)]
              simpa [hCond.2] using (hWdsJ hB.hw_pos i (by rwa [hCond.2])).symm
          · refine finishMiss 16 (by decide) ?_ fun es rs hHon hjEs hCond => by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
              exact hLenEq ((hScSlot 4).trans (((hHon.table_eq j hjEs).2.2.2.2.2 hCond.1.1).2.1.trans
                (congrArg List.length hCond.2)))
            rseg [delivLoopPre, hLp, hZ, hO, hS1, hQL, hMem, hNe0, hJ6Eq, hAlive, hSend, hLenEq,
              hSF.fj, hFit6, hSF.fj6, hSF.fTB, hSF.fa0, hSF.fa1, hFit4, hSF.fa4]
            exact ⟨⟨hSF.fa0, hSF.fa1, hSF.fa4⟩, by
              simpa [Nat.add_zero] using hInsDs [4, 1, 0] (by decide) Finset.subset_union_left⟩
        · refine finishMiss 12 (by decide) ?_ fun es rs hHon hjEs hCond => by
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            exact hSend ((hScSlot 1).trans ((hHon.table_eq j hjEs).2.2.1.trans
              (congrArg partyBit hCond.1.2)))
          rseg [delivLoopPre, hLp, hZ, hO, hS1, hMem, hNe0, hJ6Eq, hAlive, hSend,
            hSF.fj, hFit6, hSF.fj6, hSF.fTB, hSF.fa0, hSF.fa1]
          exact ⟨⟨hSF.fa0, hSF.fa1⟩, by
            simpa [Nat.add_zero] using hInsDs [1, 0] (by decide) Finset.subset_union_left⟩
      · refine finishMiss 9 (by decide) ?_ fun es rs hHon hjEs hCond => by
          simp only [Bool.and_eq_true] at hCond
          have hS0 : m_sc addr = snap.data.mem addr := by simpa using hScSlot 0
          exact hAlive (hS0.trans ((hHon.table_eq j hjEs).2.1.trans (by simp [hCond.1.1])))
        rseg [delivLoopPre, hLp, hZ, hO, hMem, hNe0, hJ6Eq, hAlive, hSF.fj, hFit6, hSF.fj6, hSF.fTB, hSF.fa0]
        exact ⟨hSF.fa0, by simpa [Nat.add_zero] using hInsDs [0] (by decide) Finset.subset_union_left⟩

theorem deliverLookupCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize qRem maxTime : ℕ} {p : RAMProgram rRefuse} {basePC exitPC : ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hProg : ProgAt p basePC (deliverLookupCode M basePC exitPC))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (P : Party) (ct : Bytes) (ans : Option (RecvResult (Plain ℓ)))
    (outBits : List Bool)
    (hOutAns : outBits = @BitCodec.encode (Option (RecvResult (Plain ℓ))) _ ans)
    (hqFit : (BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain)).length ≤ M.n)
    (m_mid : ℕ → ℕ)
    (hMidIn : unpackWords M.w m_mid 1
        (BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain)).length =
      BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain))
    (hMidHi : ∀ a, M.transBase ≤ a → m_mid a = snap.data.mem a)
    (c : RAMCfg rRefuse) (hpc : c.pc = basePC)
    (hQL : c.data.regs regQLen =
      (BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain)).length)
    (hPty : c.data.regs regParty = partyBit P)
    (hOB : c.data.regs regOutB = M.outBufBase)
    (hAL : c.data.regs regAnsL = outBits.length)
    (hoLen : outBits.length ≤ M.nAns)
    (hRegs : ∀ rg ∈ [regZ, regO, regWidth, regEpA, regEpB, regIdxA, regIdxB, regCnt, regHeap],
      c.data.regs rg = snap.data.regs rg)
    (hMem : c.data.mem = writeWords m_mid M.outBufBase (packBits M.w outBits))
    (hTime : c.time + (22 * M.ctCap + M.q * (44 + 8 * wordsFor M.w M.ctCap) + 48) ≤ maxTime) :
    ∃ c' : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = ramExec (spec := spec) M.w p maxTime c' ∧
      c'.pc = exitPC ∧
      c'.data.regs regOutB = M.outBufBase ∧
      c'.data.regs regAnsL = outBits.length ∧
      unpackWords M.w c'.data.mem M.outBufBase outBits.length = outBits ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 1 (1 + wordsFor M.w M.n) ∪
        Finset.Ico M.outBufBase M.memTop ∧
      c'.time ≤ c.time + (22 * M.ctCap + M.q * (44 + 8 * wordsFor M.w M.ctCap) + 48) ∧
      (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c'.data, t_f⟩) ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
          ∃ es', HonestInv M bankSize qRem es'
            (match ans with
             | some (.accepted _ _ _) => rs.onDeliver P ct
             | _ => rs)
            ⟨c'.data, t_f⟩) := by
  have hC := hB.chain
  have hBitsFit := hB.bits_fit
  let loopPC := basePC + 46
  have hPre118 := progAt_append_left hProg
  have hPre89 := progAt_append_left hPre118
  have hPre78 := progAt_append_left hPre89
  have hPre66 := progAt_append_left hPre78
  have hPre37 := progAt_append_left hPre66
  have hPre13 : ProgAt p basePC (delivPre13 M basePC exitPC) := progAt_append_left hPre37
  have hSl : ProgAt p (basePC + 13)
      (bitSlicePackCode regO regP2 regCurB regP1 regL1 regZ regO regWidth regLoop
        regS1 regS2 regS3 (basePC + 13)) := by simpa using progAt_append_right hPre37
  have hMidAll : ProgAt p (basePC + 37) (delivMid9 basePC ++ delivLoopPre M loopPC exitPC) := by
    simpa [List.length_append, Nat.add_assoc, delivMid9, delivLoopPre] using progAt_append_right hPre66
  have hMid9 := progAt_append_left hMidAll
  have hLoopPre : ProgAt p loopPC (delivLoopPre M loopPC exitPC) := by
    simpa [delivMid9, loopPC, Nat.add_assoc] using progAt_append_right hMidAll
  have hWE : ProgAt p (loopPC + 20)
      (wordsEqCode regTag regP2 regL1 regP1 regCurB regS2 regS3 regZ regO (loopPC + 20)) := by
    simpa [List.length_append, Nat.add_assoc, loopPC] using progAt_append_right hPre78
  have hPost : ProgAt p (loopPC + 32) (delivPost M loopPC) := by
    simpa [List.length_append, Nat.add_assoc, loopPC] using progAt_append_right hPre89
  have hOA : ProgAt p (loopPC + 43) (onAcceptSubCode M (loopPC + 43)) := by
    simpa [List.length_append, Nat.add_assoc, loopPC] using progAt_append_right hPre118
  have hpEnd : p[loopPC + 72]? = some (.jump exitPC) := by
    simpa [List.length_append, Nat.add_assoc, loopPC] using (progAt_append_right hProg) 0 (by simp)
  obtain ⟨hZ, hO, hW⟩ := zow_of_persist hLoop hRegs
  have hCntLe : snap.data.regs regCnt ≤ M.q := by
    have := hLoop.cnt_le
    pm_omega
  have hUnpC : unpackWords M.w c.data.mem M.outBufBase outBits.length = outBits :=
    hMem ▸ unpackWords_writeWords_packBits hB.hw_pos m_mid M.outBufBase outBits
  have hMemHiC : ∀ a, M.transBase ≤ a → c.data.mem a = snap.data.mem a := fun a ha =>
    hMem ▸ writeWords_outBuf_memHi hB hoLen hMidHi a ha
  have hEncQ := encode_sess_deliver (ℓ := ℓ) P ct
  have hQLLen : (BitCodec.encode (Sum.inl (.inl (.inr (P, ct))) : (SessG ℓ).Domain)).length =
      4 + (BitCodec.encode ct).length := by
    rw [hEncQ]
    simp
    pm_omega
  have hOutSub : insert M.outBufBase c.touched ⊆
      c.touched ∪ Finset.Ico 1 (1 + wordsFor M.w M.n) ∪ Finset.Ico M.outBufBase M.memTop :=
    finset_insert_ico_sub le_rfl (by pm_omega)
      (Finset.subset_union_left.trans Finset.subset_union_left)
  have hEarlyArm : ∀ (hE : ans = none ∨ ans = some .rejected),
      ArmPost spec M bankSize qRem maxTime exitPC p outBits
        (c.touched ∪ Finset.Ico 1 (1 + wordsFor M.w M.n) ∪ Finset.Ico M.outBufBase M.memTop)
        (22 * M.ctCap + M.q * (44 + 8 * wordsFor M.w M.ctCap) + 48)
        (fun c' => ∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          ∀ t_f, (∀ a ∈ t_f, a < bankSize) → ∃ es', HonestInv M bankSize qRem es' rs ⟨c'.data, t_f⟩) c :=
    fun hE => ArmPost.trans rfl rfl
      (recvTagCheck7_noop (spec := spec) (maxTime := maxTime) M hB (progAt_append_left hPre13)
        snap hLoop ans outBits hE hOutAns hoLen m_mid hMidHi c hpc hOB hAL hRegs hMem (by pm_omega))
      hOutSub (by pm_omega) (fun _ hHon' es rs hHon t_f htf => ⟨es, hHon' es rs hHon t_f htf⟩)
  rcases ans with _ | ⟨_ | ⟨t', i', msg⟩⟩
  · exact hEarlyArm (Or.inl rfl)
  · exact hEarlyArm (Or.inr rfl)
  · have hOutEq := hOutAns.trans (encode_opt_recv_accepted t' i' msg)
    have hNotLt2 : ¬ (outBits.length < 2) := by
      have : 2 ≤ outBits.length := by
        rw [hOutEq]
        simp
      pm_omega
    let ctLen := (BitCodec.encode ct).length
    have hQL4 : c.data.regs regQLen = 4 + ctLen := hQL.trans hQLLen
    have hNotLt4 : ¬ (4 + ctLen < 4) := by pm_omega
    have hSub4 : 4 + ctLen - 4 = ctLen := by pm_omega
    have hw0_eq3 : c.data.mem M.outBufBase &&& 3 = 3 := hMem ▸ mem_outBuf_and3_eq_three hB hOutEq
    have hFit2 := hB.fit_const (by decide : 2 ≤ 16)
    have hFit3 := hB.fit_const (by decide : 3 ≤ 16)
    have hFit4 := hB.fit_const (by decide : 4 ≤ 16)
    have hCtFit : 4 + ctLen ≤ M.n := by
      rw [hQLLen] at hqFit
      exact hqFit
    have hFitCap : Fits M.w M.ctCap := hB.fit_bits (by pm_omega)
    have hFitSC : Fits M.w M.scratchCBase := hB.fit_le_top (by pm_omega)
    have hFitCBL : Fits M.w ctLen := hB.fit_bits (by pm_omega)
    have hNoStore13 : blkNoStore (delivPre13 M basePC exitPC) = true := by blk_ns (delivPre13)
    have hNoWr13 : ∀ rg : Fin rRefuse, rg ∉ [regP1, regP2, regCurB, regS1, regS2] →
        blkWritesReg rg (delivPre13 M basePC exitPC) = false := by
      blk_nowr (delivPre13)
    have hOnDelEq : ∀ {es : List TransRec} {rs : RefuseState Bytes}, recsToTrans es = rs.trans →
        (match revFindPos P (BitCodec.encode ct) es with
         | some pos => rs.onAccept P pos
         | none => rs) = rs.onDeliver P ct := fun hTrans => by
      unfold RefuseState.onDeliver
      rw [← hTrans, revFindPos_eq_find]
      cases (recsToTrans _).find? (fun pc => pc.1.sender == P.other && decide (pc.2 = ct))
      all_goals rfl
    by_cases hOver : M.ctCap < ctLen
    · obtain ⟨c₁₁, hs11, hMem11, hq11, ht11, ⟨hpc11, htc11⟩, hFr11⟩ :=
        runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime)
          [regP1, regP2, regCurB, regS1, regS2]
          (fun pc _ tc => pc = exitPC ∧ tc = insert M.outBufBase c.touched)
          hPre13 hNoStore13 hNoWr13 11 c hpc (by pm_omega) ⟨11, le_rfl, by
            rseg [delivPre13, recvTagCheck7, hAL, hNotLt2, hOB, hQL4, hNotLt4, hSub4,
              hw0_eq3, hOver, hFit2, hFit3, hFit4, hFitCBL, hFitCap]⟩
      refine ArmPost.trans rfl rfl
        (armPost_of_noop hLoop hs11 hpc11 ((hFr11 regOutB (by decide)).trans hOB)
          ((hFr11 regAnsL (by decide)).trans hAL) (hMem11 ▸ hUnpC) hq11 (htc11 ▸ hOutSub)
          (by pm_omega) (reg_frame_trans (by decide) hFr11 hRegs)
          (fun a ha => (congrFun hMem11 a).trans (hMemHiC a ha)))
        (Finset.Subset.refl _) le_rfl fun _ hHon11 es rs hHon t_f htf => ?_
      have hFindNone : revFindPos P (BitCodec.encode ct) es = none := by
        suffices ∀ k ≤ es.length, revFindPos P (BitCodec.encode ct) (es.take k) = none by
          simpa [List.take_length] using this es.length le_rfl
        intro k hk
        induction k with
        | zero => rfl
        | succ k' ih =>
            rw [revFindPos_take_succ P (BitCodec.encode ct) es (by pm_omega), ih (by pm_omega)]
            cases hAl : es[k'].alive
            · simp
            · have hNe : BitCodec.encode es[k'].ct ≠ BitCodec.encode ct := fun hEqB => by
                have hCp := ((hHon.table_eq k' (by pm_omega)).2.2.2.2.2 hAl).1
                rw [hEqB] at hCp
                pm_omega
              simp [hNe]
      have hOnDel := hOnDelEq hHon.trans_eq
      rw [hFindNone] at hOnDel
      rw [← hOnDel]
      exact ⟨es, hHon11 es rs hHon t_f htf⟩
    · have hCapLe : ctLen ≤ M.ctCap := Nat.le_of_not_lt hOver
      obtain ⟨c₁₃, hs12, hMem13, hq13, ht13, ⟨hpc13, hTch13, hP2_13, hCB13, hP1_13⟩, hKeep13⟩ :=
        runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime)
          [regP1, regP2, regCurB, regS1, regS2]
          (fun pc d tc => pc = basePC + 13 ∧ tc = insert M.outBufBase c.touched ∧
            d.regs regP2 = 4 ∧ d.regs regCurB = ctLen ∧ d.regs regP1 = M.scratchCBase)
          hPre13 hNoStore13 hNoWr13 12 c hpc (by pm_omega) ⟨12, le_rfl, by
            rseg [delivPre13, recvTagCheck7, hAL, hNotLt2, hOB, hQL4, hNotLt4, hSub4,
              hw0_eq3, hOver, hFit2, hFit3, hFit4, hFitCBL, hFitCap, hFitSC]⟩
      have hO13 := (hKeep13 regO (by decide)).trans hO
      have hWF_in : wordsFor M.w (4 + ctLen) ≤ wordsFor M.w M.n := hQLLen ▸ wordsFor_mono M.w hqFit
      have hWF_ct : wordsFor M.w ctLen ≤ wordsFor M.w M.ctCap := wordsFor_mono M.w hCapLe
      obtain ⟨c₃₇, hsSl, hpc37, _, hMem37, hq37, htc37, ht37, hfr37⟩ :=
        bitSlicePackCode_exec (spec := spec) (maxTime := maxTime) hB.hw_pos ⟨by decide, by decide⟩
          hSl c₁₃ hpc13 ((hKeep13 regZ (by decide)).trans hZ) hO13 ((hKeep13 regWidth (by decide)).trans hW)
          (Or.inl (hO13 ▸ hP2_13 ▸ hCB13 ▸ hP1_13 ▸ by pm_omega))
          (hP2_13 ▸ hCB13 ▸ hB.fit_bits (by pm_omega))
          (hO13 ▸ hP2_13 ▸ hCB13 ▸ hB.fit_le_top (by pm_omega)) (hCB13 ▸ hFitCBL)
          (hP1_13 ▸ hCB13 ▸ hB.fit_le_top (by pm_omega)) (hCB13 ▸ by pm_omega)
      have hSliceCt : (unpackWords M.w c₁₃.data.mem (c₁₃.data.regs regO)
          (c₁₃.data.regs regP2 + c₁₃.data.regs regCurB)).drop (c₁₃.data.regs regP2) =
          BitCodec.encode ct := by
        rw [hMem13, hO13, hP2_13, hCB13, ← hQLLen]
        have hCon : unpackWords M.w c.data.mem 1 _ = unpackWords M.w m_mid 1 _ :=
          unpackWords_congr M.w 1 _ fun i hi => by
            have hiN : i < wordsFor M.w M.n := lt_of_lt_of_le hi (wordsFor_mono M.w hqFit)
            exact hMem ▸ writeWords_out _ _ _ _ (Or.inl (by pm_omega))
        rw [hCon, hMidIn, hEncQ]
        rfl
      rw [hSliceCt, hP1_13, hMem13] at hMem37
      rw [hO13, hP2_13, hCB13, hP1_13] at htc37
      rw [hCB13] at ht37
      let m_sc := writeWords c.data.mem M.scratchCBase (packBits M.w (BitCodec.encode ct))
      have hScHi : ∀ a, M.transBase ≤ a → m_sc a = snap.data.mem a := fun a ha => by
        dsimp only [m_sc]
        rw [writeWords_out _ _ _ _ (Or.inr (by
          rw [packBits_length hB.hw_pos]
          dsimp only [ctLen] at hWF_ct
          pm_omega))]
        exact hMemHiC a ha
      have hScUnp : unpackWords M.w m_sc M.outBufBase outBits.length = outBits :=
        (unpackWords_congr M.w M.outBufBase outBits.length fun i hi => by
          have := wordsFor_mono M.w hoLen
          exact writeWords_out _ _ _ _ (Or.inl (by pm_omega))).trans hUnpC
      have hScWords : ∀ (hw0 : 0 < M.w) i (hi : i < wordsFor M.w (BitCodec.encode ct).length),
          m_sc (M.scratchCBase + i) = (packBits M.w (BitCodec.encode ct))[i]'(by
            rw [packBits_length hw0]
            exact hi) :=
        fun hw0 i hi => writeWords_in c.data.mem M.scratchCBase (packBits M.w (BitCodec.encode ct))
          i (by rwa [packBits_length hw0])
      have hKeep37 : ∀ rg : Fin rRefuse,
          rg ∉ [regP1, regP2, regCurB, regL1, regLoop, regS1, regS2, regS3] →
          c₃₇.data.regs rg = c.data.regs rg := reg_frame_comp hfr37 hKeep13
      have hCB37 := (hfr37 regCurB (by decide)).trans hCB13
      have hP1_37 := (hfr37 regP1 (by decide)).trans hP1_13
      have hZ37 := (hKeep37 regZ (by decide)).trans hZ
      have hO37 := (hKeep37 regO (by decide)).trans hO
      have hW37 := (hKeep37 regWidth (by decide)).trans hW
      have hPty37 := (hKeep37 regParty (by decide)).trans hPty
      have hCnt37 := (hKeep37 regCnt (by decide)).trans (hRegs regCnt (by decide))
      have hFit0 := hB.fit_const (by decide : 0 ≤ 16)
      have hFitPO : Fits M.w (partyBit P.other) := hB.fit_partyBit P.other
      have hPartySub : 1 - partyBit P = partyBit P.other := (partyBit_other P).symm
      obtain ⟨c₄₆, hs37_46, hmem46', hq46, ht46,
          ⟨hpc46, htc46, hLp46, hQL46, hTg46, hL1_46, hS1_46⟩, hfr46⟩ :=
        runSeg_step_noStore_le (spec := spec) (w := M.w) (maxTime := maxTime)
          [regQLen, regTag, regL1, regS1, regLoop]
          (fun pc d tc => pc = basePC + 37 + 9 ∧ tc = c₃₇.touched ∧
            d.regs regLoop = snap.data.regs regCnt ∧ d.regs regQLen = ctLen ∧
            d.regs regTag = M.scratchCBase ∧ d.regs regL1 = wordsFor M.w ctLen ∧
            d.regs regS1 = partyBit P.other)
          hMid9 (by blk_ns (delivMid9)) (by blk_nowr (delivMid9))
          9 c₃₇ hpc37 (by pm_omega) (by
            by_cases hCt0 : ctLen = 0
            · have hw0 : wordsFor M.w 0 = 0 := by
                unfold wordsFor
                have := hB.hw_pos
                simp [Nat.div_eq_of_lt (by pm_omega : M.w - 1 < M.w)]
              exact ⟨6, by decide, by
                rseg [delivMid9, hCB37, hP1_37, hZ37, hO37, hPty37, hCnt37, hCt0, hw0,
                  hFit0, hFitPO, hPartySub,
                  show basePC + 37 ≤ basePC + 44 by pm_omega,
                  show basePC + 44 - (basePC + 37) = 7 by pm_omega]⟩
            · have hwPosEq := wordsFor_pos_eq hB.hw_pos (Nat.pos_of_ne_zero hCt0)
              have hFitCm1 : Fits M.w (ctLen - 1) := hB.fit_bits (by pm_omega)
              have hFitDiv : Fits M.w ((ctLen - 1) / M.w) :=
                lt_of_le_of_lt (Nat.div_le_self _ _) hFitCm1
              have hFitWF : Fits M.w ((ctLen - 1) / M.w + 1) := by
                have := Nat.div_le_self (ctLen - 1) M.w
                exact hB.fit_bits (by pm_omega)
              exact ⟨9, by decide, by
                rseg [delivMid9, hCB37, hP1_37, hZ37, hO37, hW37, hPty37, hCnt37, hCt0,
                  hwPosEq, hFit0, hFitCm1, hFitDiv, hFitWF, hFitPO, hPartySub]⟩)
      have hLoopTimeLe := Nat.mul_le_mul_right (24 + 8 * wordsFor M.w M.ctCap) hCntLe
      have hQM44 : M.q * (24 + 8 * wordsFor M.w M.ctCap) + 19 * M.q ≤
          M.q * (44 + 8 * wordsFor M.w M.ctCap) := by
        rw [Nat.mul_comm 19 M.q, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by pm_omega)
      have hLoopArm := deliver_loop_exec (spec := spec) (maxTime := maxTime)
        hB hLoop hoLen hCapLe hScHi hScUnp hScWords hLoopPre hWE hPost hOA hpEnd
        (snap.data.regs regCnt) c₄₆ le_rfl (by pm_omega) (hmem46'.trans hMem37) hLp46 hQL46 hTg46
        hL1_46 hS1_46 ((hfr46 regParty (by decide)).trans hPty37)
        ((hfr46 regOutB (by decide)).trans ((hKeep37 regOutB (by decide)).trans hOB))
        ((hfr46 regAnsL (by decide)).trans ((hKeep37 regAnsL (by decide)).trans hAL))
        (reg_frame_trans (by decide) hfr46 (reg_frame_trans (by decide) hKeep37 hRegs))
        (by pm_omega)
      have hTc37Sub : c₃₇.touched ⊆ c.touched ∪ Finset.Ico 1 (1 + wordsFor M.w M.n) ∪
          Finset.Ico M.outBufBase M.memTop :=
        htc37.trans (finset_ico_sub_union (by pm_omega) (by pm_omega)
          (Finset.union_subset (hTch13 ▸ hOutSub)
            ((Finset.Ico_subset_Ico le_rfl (by pm_omega)).trans
              (Finset.subset_union_right.trans Finset.subset_union_left))))
      refine ArmPost.trans (hs12.trans (hsSl.trans hs37_46)) (hq46.trans (hq37.trans hq13)) hLoopArm
        (finset_ico_sub_union (by pm_omega) le_rfl (htc46 ▸ hTc37Sub)) (by pm_omega)
        fun _ hhon' es rs hHon t_f htf => ?_
      obtain ⟨es', hHon'⟩ := hhon' es rs hHon t_f htf
      rw [hHon.cnt_eq, List.take_length, hOnDelEq hHon.trans_eq] at hHon'
      exact ⟨es', hHon'⟩

end TransducerSubblocks

/-! ## §4. Full `handleProg` assembly, `RAMPhaseHaltsStepAt`, and `RAMPhaseCanonQueriesWhere` -/

section HandlePhase

/-- Pure state transition of `RefuseB0.refuseCorrB0Impl` on a forwarded `SessG ℓ` query/answer. -/
@[expose] def refuseStepState {ℓ : ℕ} :
    (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → RefuseState Bytes → RefuseState Bytes
  | .inl (.inl (.inl (.inl (P, _, _)))), some ct, rs => rs.onSend P ct
  | .inl (.inl (.inl (.inr (P, _, _, _)))), some ct, rs => rs.onSend P ct
  | .inl (.inl (.inr (P, ct))), some (.accepted _ _ _), rs => rs.onDeliver P ct
  | .inl (.inr (P, _)), some (.accepted t' i' _), rs => rs.onAccept P ⟨P.other, t', i'⟩
  | _, _, rs => rs

theorem decR_gameOf_sessG_encode {ℓ : ℕ} (gq : (SessG ℓ).Domain) (ans : (SessG ℓ).Range gq) :
    (gameOf (SessG ℓ)).decR gq (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans) =
      ans := by
  have hDec := lawful_sessG_range gq ans []
  rw [List.append_nil] at hDec
  unfold gameOf nativeGameCodecR nativeGameCodec WireCodec.decodeOut nativeWire
  dsimp only
  rw [hDec]

theorem decR_gameOf_sessG_corr_false {ℓ : ℕ} (P : Party) :
    (gameOf (SessG ℓ)).decR (.inr P) [false] = (none : Option (GhostState Bytes)) :=
  decR_gameOf_sessG_encode (ℓ := ℓ) (.inr P) none

theorem shortAns_inr_sessG_len {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ : ℕ} {bPrim : Prim.Domain → ℕ} {nAns : ℕ}
    {gq : (SessG ℓ).Domain} {ans : (SessG ℓ).Range gq}
    (h : ShortAnsAt (Prim + SessG ℓ) (ansBudgetSum bPrim (fun _ => nAns)) (.inr gq) ans) :
    (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans).length ≤ nAns := by
  unfold ShortAnsAt ansBudgetSum at h
  dsimp only at h
  rw [encode_prim_sessG_inr, List.length_append, List.length_cons] at h
  have hDom : (BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain)).length =
      (BitCodec.encode gq).length + 1 := by
    change (true :: BitCodec.encode gq).length = _
    simp
  pm_omega

theorem shortAnsNonemptyAt_prim_sessG {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ nAns : ℕ} {bPrim : Prim.Domain → ℕ}
    (hPrim : ShortAnsNonemptyAt Prim bPrim) (hnAns : 1 ≤ nAns) :
    ShortAnsNonemptyAt (Prim + SessG ℓ) (ansBudgetSum bPrim (fun _ => nAns))
  | .inl pq => by
      obtain ⟨a, ha⟩ := hPrim pq
      refine ⟨a, ?_⟩
      unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt at ha ⊢
      unfold ansBudgetSum
      dsimp only at ha ⊢
      change (false :: BitCodec.encode (⟨pq, a⟩ : Σ q', Prim.Range q')).length ≤
        (false :: BitCodec.encode pq).length + bPrim pq
      simp only [List.length_cons]
      pm_omega
  | .inr gq => by
      have hNone : ∃ a0 : (SessG ℓ).Range gq,
          (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) a0).length = 1 := by
        rcases gq with (((_ | _) | _) | _) | _
        all_goals exact ⟨none, rfl⟩
      obtain ⟨a0, ha0⟩ := hNone
      refine ⟨a0, ?_⟩
      unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt ansBudgetSum
      dsimp only
      rw [encode_prim_sessG_inr, List.length_append, ha0]
      have hDom : (BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain)).length =
          (true :: BitCodec.encode gq).length := rfl
      rw [hDom, List.length_cons]
      pm_omega

/-- Complete `handleP` (`389` instructions):
`0..28` `parseTagCode`, `29..40` `corrCheckCode`, `41..93` `forwardAndExtractCode` (`.query` at `67`),
`94..98` tag dispatch, `99..173` `onSendCode`, `174..292` `deliverLookupCode`,
`293..387` `injectParseCode`, `388` `.halt regOutB regAnsL`. -/
@[expose] def handleProg (M : RefuseParams) : RAMProgram rRefuse :=
  parseTagCode 0 ++
  corrCheckCode M 29 388 ++
  forwardAndExtractCode M 41 ++
  [ .branch (.eq regTag regZ) 99,
    .branch (.eq regTag regO) 174,
    .const regS2 2,
    .branch (.eq regTag regS2) 293,
    .jump 388 ] ++
  onSendCode M 99 388 ++
  deliverLookupCode M 174 388 ++
  injectParseCode M 293 388 ++
  [ .halt regOutB regAnsL ]

@[simp] theorem handleProg_length (M : RefuseParams) : (handleProg M).length = 389 := by
  simp [handleProg]

private theorem handleProg_subprogs (M : RefuseParams) :
    ProgAt (handleProg M) 0 (parseTagCode 0) ∧
    ProgAt (handleProg M) 29 (corrCheckCode M 29 388) ∧
    ProgAt (handleProg M) 41 (forwardAndExtractCode M 41) ∧
    ProgAt (handleProg M) 94
      [ .branch (.eq regTag regZ) 99,
        .branch (.eq regTag regO) 174,
        .const regS2 2,
        .branch (.eq regTag regS2) 293,
        .jump 388 ] ∧
    ProgAt (handleProg M) 99 (onSendCode M 99 388) ∧
    ProgAt (handleProg M) 174 (deliverLookupCode M 174 388) ∧
    ProgAt (handleProg M) 293 (injectParseCode M 293 388) ∧
    (handleProg M)[388]? = some (.halt regOutB regAnsL) := by
  have hAll : ProgAt (handleProg M) 0 (handleProg M) := fun _ hi => by
    simp [List.getElem?_eq_getElem hi]
  have h388 := progAt_append_left (b := [ .halt regOutB regAnsL ]) hAll
  have h293 := progAt_append_left h388
  have h174 := progAt_append_left h293
  have h99 := progAt_append_left h174
  have h94 := progAt_append_left h99
  have h41 := progAt_append_left h94
  exact ⟨progAt_append_left h41,
    by simpa using progAt_append_right h41,
    by simpa [List.length_append] using progAt_append_right h94,
    by simpa [List.length_append] using progAt_append_right h99,
    by simpa [List.length_append] using progAt_append_right h174,
    by simpa [List.length_append] using progAt_append_right h293,
    by simpa [List.length_append] using progAt_append_right h388,
    by simpa [List.length_append] using
      (progAt_append_right (b := [ .halt regOutB regAnsL ]) hAll) 0 (by simp)⟩

theorem ramLoad_gq_eq {ℓ bankSize qRem : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize qRem snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n) :
    ramLoad M.w snap (BitCodec.encode gq) =
      some
        { pc := 0
          data := ⟨snap.data.regs,
            writeWords snap.data.mem 0
              ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq))⟩
          time := 0
          queries := 0
          touched := snap.touched ∪
            Finset.range ((packBits M.w (BitCodec.encode gq)).length + 1) } ∧
    unpackWords M.w
      (writeWords snap.data.mem 0
        ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)))
      1 (BitCodec.encode gq).length = BitCodec.encode gq ∧
    (∀ a, M.inEnd ≤ a →
      writeWords snap.data.mem 0
        ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)) a =
      snap.data.mem a) ∧
    (∀ a ∈ snap.touched ∪ Finset.range ((packBits M.w (BitCodec.encode gq)).length + 1),
      a < bankSize) := by
  have hC := hB.chain
  have hBitsFit := hB.bits_fit
  have hWsLen : (packBits M.w (BitCodec.encode gq)).length ≤ wordsFor M.w M.n :=
    (packBits_length hB.hw_pos _).symm ▸ wordsFor_mono M.w hqFit
  have hFitBs : Fits M.w (BitCodec.encode gq).length := by
    unfold Fits
    pm_omega
  have hFitWs1 : Fits M.w ((packBits M.w (BitCodec.encode gq)).length + 1) :=
    hB.fit_le_top (by pm_omega)
  refine ⟨by
      unfold ramLoad
      simp [hFitBs, hFitWs1],
    by
      rw [writeWords_cons]
      exact unpackWords_writeWords_packBits hB.hw_pos _ 1 (BitCodec.encode gq),
    fun a ha => writeWords_out _ _ _ _ (Or.inr (by
      simp only [List.length_cons]
      pm_omega)),
    fun a ha => ?_⟩
  rcases Finset.mem_union.1 ha with ha | ha
  · exact hLoop.touched_lt a ha
  · rw [Finset.mem_range] at ha
    pm_omega

private theorem ramLoad_parseTag_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize qRem maxTime : ℕ} {p : RAMProgram rRefuse}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hP0 : ProgAt p 0 (parseTagCode 0))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (c₀ : RAMCfg rRefuse) (hLoad : ramLoad M.w snap (BitCodec.encode gq) = some c₀)
    (hTime : 16 ≤ maxTime) :
    ∃ c₁ : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c₀ = ramExec (spec := spec) M.w p maxTime c₁ ∧
      c₁.pc = 29 ∧ c₁.time ≤ 16 ∧ c₁.queries = 0 ∧
      c₁.data.regs regQLen = (BitCodec.encode gq).length ∧
      c₁.data.regs regTag = sessQueryTag gq ∧
      c₁.data.regs regParty = partyBit (sessQueryParty gq) ∧
      c₁.data.mem = writeWords snap.data.mem 0
        ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq)) ∧
      unpackWords M.w c₁.data.mem 1 (BitCodec.encode gq).length = BitCodec.encode gq ∧
      (∀ a, M.inEnd ≤ a → c₁.data.mem a = snap.data.mem a) ∧
      (∀ a ∈ c₁.touched, a < bankSize) ∧
      ∀ rg : Fin rRefuse, rg ∉ [regQLen, regL1, regTag, regParty, regS1, regS2] →
        c₁.data.regs rg = snap.data.regs rg := by
  obtain ⟨hLoadEq, hC0In, hC0Hi, hC0Tc⟩ := ramLoad_gq_eq M hB snap hLoop gq hqFit
  rw [hLoad] at hLoadEq
  injection hLoadEq with hC0
  subst hC0
  obtain ⟨c₁, hs1, hpc1, hmem1, hql1, htag1, hpty1, hq1, htc1, ht1, hfr1⟩ :=
    parseTagCode_exec (spec := spec) (maxTime := maxTime) hB.w_ge hP0 snap.data.mem gq
      { pc := 0
        data := ⟨snap.data.regs,
          writeWords snap.data.mem 0 ((BitCodec.encode gq).length :: packBits M.w (BitCodec.encode gq))⟩
        time := 0
        queries := 0
        touched := snap.touched ∪ Finset.range ((packBits M.w (BitCodec.encode gq)).length + 1) }
      rfl hLoop.z_eq hLoop.o_eq rfl (by simpa using hTime)
  refine ⟨c₁, hs1, hpc1, by simpa using ht1, hq1, hql1, htag1, hpty1, hmem1,
    hmem1 ▸ hC0In, fun a ha => hmem1 ▸ hC0Hi a ha, fun a ha => ?_, hfr1⟩
  rcases Finset.mem_union.1 (htc1 ha) with ha0 | ha01
  · exact hC0Tc a ha0
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha01
    have hC := hB.chain
    rcases ha01 with rfl | rfl
    all_goals pm_omega

private theorem exec_halt_outBuf {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bankSize maxTime : ℕ} {p : RAMProgram rRefuse}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hp388 : p[388]? = some (.halt regOutB regAnsL))
    (outBits : List Bool) (hoLen : outBits.length ≤ M.nAns) (c : RAMCfg rRefuse)
    (hpc : c.pc = 388) (hOB : c.data.regs regOutB = M.outBufBase)
    (hAL : c.data.regs regAnsL = outBits.length)
    (hUnp : unpackWords M.w c.data.mem M.outBufBase outBits.length = outBits)
    (hTc : ∀ a ∈ c.touched, a < bankSize)
    (hTime : c.time + 1 + wordsFor M.w outBits.length ≤ maxTime) :
    ∃ c_end : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c = pure (some (outBits, c_end)) ∧
      c_end.pc = 388 ∧ c_end.data = c.data ∧
      c_end.time = c.time + 1 + wordsFor M.w outBits.length ∧
      c_end.queries = c.queries ∧ (∀ a ∈ c_end.touched, a < bankSize) := by
  have hC := hB.chain
  have hWF := wordsFor_mono M.w hoLen
  have hsH := exec_halt (spec := spec) (w := M.w) (maxTime := maxTime) (p := p)
    (ptr := regOutB) (len := regAnsL) c (hpc ▸ hp388)
    (hOB ▸ hAL ▸ hB.fit_le_top (by pm_omega)) (hAL ▸ hTime)
  rw [hOB, hAL, hUnp] at hsH
  refine ⟨_, hsH, hpc, rfl, rfl, rfl, fun a ha => ?_⟩
  rcases Finset.mem_union.1 ha with ha1 | ha2
  · exact hTc a ha1
  · rw [Finset.mem_Ico] at ha2
    pm_omega

private theorem handleProg_run_refuse {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize qRem maxTime : ℕ} {p : RAMProgram rRefuse}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hP0 : ProgAt p 0 (parseTagCode 0))
    (hP29 : ProgAt p 29 (corrCheckCode M 29 388))
    (hp388 : p[388]? = some (.halt regOutB regAnsL))
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true)
    (c₀ : RAMCfg rRefuse) (hLoad : ramLoad M.w snap (BitCodec.encode gq) = some c₀)
    (hTime : 30 ≤ maxTime) :
    ∃ c_end : RAMCfg rRefuse,
      ramExec (spec := spec) M.w p maxTime c₀ = pure (some ([false], c_end)) ∧
      c_end.pc = 388 ∧ c_end.time ≤ 30 ∧ c_end.queries = 0 ∧
      (∀ a ∈ c_end.touched, a < bankSize) ∧
      LoopInv M bankSize qRem ⟨c_end.data, c_end.touched⟩ ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        HonestInv M bankSize qRem es rs ⟨c_end.data, c_end.touched⟩) := by
  have hC := hB.chain
  obtain ⟨c₁, hs1, hpc1, ht1, hq1, _, htag1, hpty1, _, _, hC1Hi, hC1Tc, hfr1⟩ :=
    ramLoad_parseTag_exec (spec := spec) (maxTime := maxTime) M hB hP0 snap hLoop gq hqFit
      c₀ hLoad (by pm_omega)
  obtain ⟨c₂, hs2, hpc2, hOB2, hAL2, hmem2, hq2, htc2, ht2, hfr2⟩ :=
    corrCheckCode_refuse (spec := spec) (maxTime := maxTime) M hB hP29 gq c₁ hpc1
      ((hfr1 regZ (by decide)).trans hLoop.z_eq) ((hfr1 regO (by decide)).trans hLoop.o_eq)
      htag1 hpty1 (by rwa [hfr1 regEpA (by decide), hfr1 regEpB (by decide)]) (by pm_omega)
  have hw1 : wordsFor M.w 1 = 1 := by rw [wordsFor_pos_eq hB.hw_pos (by decide), Nat.sub_self, Nat.zero_div]
  have hTc2 : ∀ a ∈ c₂.touched, a < bankSize := fun a ha => by
    rw [htc2] at ha
    rcases Finset.mem_insert.1 ha with rfl | ha0
    · pm_omega
    · exact hC1Tc a ha0
  obtain ⟨c_end, hsH, hpcE, hDataE, htE, hqE, hTcEnd⟩ :=
    exec_halt_outBuf (spec := spec) M hB hp388 [false] hB.nAns_pos c₂ hpc2 hOB2 hAL2
      (hmem2.symm ▸ unpackWords_writeWords_packBits hB.hw_pos c₁.data.mem M.outBufBase [false])
      hTc2 (by
        change c₂.time + 1 + wordsFor M.w 1 ≤ maxTime
        rw [hw1]
        pm_omega)
  have hKeepRegs : ∀ rg ∈ persistRegs, c_end.data.regs rg = snap.data.regs rg :=
    hDataE.symm ▸ reg_frame_trans (by decide)
      (reg_frame_comp (W := [regS2, regOutB, regAnsL, regQLen, regL1, regTag, regParty, regS1]) hfr2 hfr1)
      (fun _ _ => rfl)
  have hKeepMem : ∀ a, M.transBase ≤ a → c_end.data.mem a = snap.data.mem a := fun a ha => by
    rw [hDataE, hmem2, writeWords_out _ _ _ _ (Or.inr (by
      rw [packBits_length hB.hw_pos]
      change M.outBufBase + wordsFor M.w 1 ≤ a
      rw [hw1]
      pm_omega))]
    exact hC1Hi a (by pm_omega)
  exact ⟨c_end, hs1.trans (hs2.trans hsH), hpcE, by
      rw [htE]
      change c₂.time + 1 + wordsFor M.w 1 ≤ 30
      rw [hw1]
      pm_omega,
    hqE.trans (hq2.trans hq1), hTcEnd, loopInv_step_noop hLoop c_end.data c_end.touched hKeepRegs hKeepMem hTcEnd,
    fun es rs hH => honestInv_step_noop hH c_end.data c_end.touched hKeepRegs hKeepMem hTcEnd⟩

theorem handleProg_refuse_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ bankSize qRem maxTime : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true)
    (c₀ : RAMCfg rRefuse) (hLoad : ramLoad M.w snap (BitCodec.encode gq) = some c₀)
    (hTime : 30 ≤ maxTime) :
    ∃ c_end : RAMCfg rRefuse,
      ramExec (spec := spec) M.w (handleProg M) maxTime c₀ = pure (some ([false], c_end)) ∧
      c_end.pc = 388 ∧
      c_end.time ≤ 30 ∧
      c_end.queries = 0 ∧
      (∀ a ∈ c_end.touched, a < bankSize) ∧
      LoopInv M bankSize qRem ⟨c_end.data, c_end.touched⟩ ∧
      (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
        HonestInv M bankSize qRem es rs ⟨c_end.data, c_end.touched⟩) :=
  let ⟨hP0, hP29, _, _, _, _, _, hp388⟩ := handleProg_subprogs M
  handleProg_run_refuse M hB hP0 hP29 hp388 snap hLoop gq hqFit hRef c₀ hLoad hTime

private structure PreQueryRes {ιP : Type} (Prim : OracleSpec ιP) [BitCodec Prim.Domain]
    {ℓ : ℕ} (M : RefuseParams) (bankSize : ℕ) (snap : RAMSnapshot rRefuse)
    (gq : (SessG ℓ).Domain) (c_q : RAMCfg rRefuse) : Prop where
  pc : c_q.pc = 67
  p1 : c_q.data.regs regP1 = M.qBufBase
  l1 : c_q.data.regs regL1 = 1 + (BitCodec.encode gq).length
  p2 : c_q.data.regs regP2 = M.pairBufBase
  qlen : c_q.data.regs regQLen = (BitCodec.encode gq).length
  tag : c_q.data.regs regTag = sessQueryTag gq
  pty : c_q.data.regs regParty = partyBit (sessQueryParty gq)
  regs : ∀ rg ∈ persistRegs, c_q.data.regs rg = snap.data.regs rg
  queries : c_q.queries = 0
  timePre : c_q.time + 1 + wordsFor M.w (c_q.data.regs regL1) ≤
    21 * M.n + 54 + wordsFor M.w (1 + M.n)
  time : c_q.time ≤ 21 * M.n + 51
  fitQ : Fits M.w (c_q.data.regs regP1 + wordsFor M.w (c_q.data.regs regL1))
  unpQ : unpackWords M.w c_q.data.mem (c_q.data.regs regP1) (c_q.data.regs regL1) =
    BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain)
  decQ : BitCodec.decode (α := (Prim + SessG ℓ).Domain)
    (unpackWords M.w c_q.data.mem (c_q.data.regs regP1) (c_q.data.regs regL1)) =
    some (.inr gq, [])
  qIn : unpackWords M.w c_q.data.mem 1 (BitCodec.encode gq).length = BitCodec.encode gq
  qHi : ∀ a, M.transBase ≤ a → c_q.data.mem a = snap.data.mem a
  touched : ∀ a ∈ c_q.touched, a < bankSize

private theorem handleProg_run_preQuery {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {p : RAMProgram rRefuse}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (hP0 : ProgAt p 0 (parseTagCode 0))
    (hP29 : ProgAt p 29 (corrCheckCode M 29 388))
    (hP41 : ∀ k < 26, p[41 + k]? = (forwardAndExtractCode M 41)[k]?)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (hPass : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = false)
    (c₀ : RAMCfg rRefuse) (hLoad : ramLoad M.w snap (BitCodec.encode gq) = some c₀) :
    ∃ c_q : RAMCfg rRefuse,
      ramExec (spec := Prim + SessG ℓ) M.w p M.stepBudget c₀ =
        ramExec (spec := Prim + SessG ℓ) M.w p M.stepBudget c_q ∧
      PreQueryRes Prim M bankSize snap gq c_q := by
  have hC := hB.chain
  have hBudgetPre : 23 * M.n + M.nAns + 80 ≤ M.stepBudget := by
    unfold RefuseParams.stepBudget
    pm_omega
  obtain ⟨c₁, hs1, hpc1, ht1, hq1, hql1, htag1, hpty1, hmem1, hC1In, hC1Hi, hC1Tc, hfr1⟩ :=
    ramLoad_parseTag_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP0 snap hLoop
      gq hqFit c₀ hLoad (by pm_omega)
  obtain ⟨c₂, hs2, hpc2, hmem2, hq2, htc2, ht2, hfr2⟩ :=
    corrCheckCode_pass (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP29 gq c₁ hpc1
      ((hfr1 regZ (by decide)).trans hLoop.z_eq) htag1 hpty1
      (by rwa [hfr1 regEpA (by decide), hfr1 regEpB (by decide)]) (by pm_omega)
  obtain ⟨c_q, hs3, hpcQ, hP1Q, hL1Q, hP2Q, hqQ, hTimePreQ, htQ, hFitQ, hUnpQ, hDecQ, hMemQ,
    htcQ, hfrQ⟩ :=
    forwardAndExtract_pre (Prim := Prim) (maxTime := M.stepBudget) (p := p) (basePC := 41) M hB
      hP41 snap.data.mem gq hqFit c₂ hpc2
      ((hfr2 regZ (by decide)).trans ((hfr1 regZ (by decide)).trans hLoop.z_eq))
      ((hfr2 regO (by decide)).trans ((hfr1 regO (by decide)).trans hLoop.o_eq))
      ((hfr2 regWidth (by decide)).trans ((hfr1 regWidth (by decide)).trans hLoop.w_eq))
      ((hfr2 regQLen (by decide)).trans hql1) (hmem2.trans hmem1) (by pm_omega)
  exact ⟨c_q, hs1.trans (hs2.trans hs3),
    { pc := hpcQ
      p1 := hP1Q
      l1 := hL1Q
      p2 := hP2Q
      qlen := (hfrQ regQLen (by decide)).trans ((hfr2 regQLen (by decide)).trans hql1)
      tag := (hfrQ regTag (by decide)).trans ((hfr2 regTag (by decide)).trans htag1)
      pty := (hfrQ regParty (by decide)).trans ((hfr2 regParty (by decide)).trans hpty1)
      regs := reg_frame_trans (by decide)
        (reg_frame_comp (W := [regP1, regP2, regL1, regLoop, regS1, regS2, regS3, regQLen, regTag, regParty])
          hfrQ (reg_frame_comp (W₁ := [regS2]) (W := [regS2, regQLen, regL1, regTag, regParty, regS1])
            (fun rg hne => hfr2 rg (by simpa using hne)) hfr1))
        (fun _ _ => rfl)
      queries := hqQ.trans (hq2.trans hq1)
      timePre := by pm_omega
      time := by pm_omega
      fitQ := hFitQ
      unpQ := hUnpQ
      decQ := hDecQ
      qIn := (unpackWords_congr M.w 1 (BitCodec.encode gq).length fun i hi => by
        have := wordsFor_mono M.w hqFit
        rw [hMemQ (1 + i) (Or.inl (by pm_omega)), hmem2]).trans hC1In
      qHi := fun a ha => (hMemQ a (Or.inr (by pm_omega))).trans (hmem2 ▸ hC1Hi a (by pm_omega))
      touched := fun a ha => by
        have hMemTc := htcQ ha
        simp only [Finset.mem_union, Finset.mem_Ico] at hMemTc
        rcases hMemTc with (ha2 | haIn) | haQB
        · exact hC1Tc a (htc2 ▸ ha2)
        · pm_omega
        · pm_omega }⟩

theorem handleProg_pass_exec {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (hPass : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = false)
    (c₀ : RAMCfg rRefuse) (hLoad : ramLoad M.w snap (BitCodec.encode gq) = some c₀) :
    let ansB := ansBudgetSum bPrim (fun _ => M.nAns)
    ∃ f_end : { a : (SessG ℓ).Range gq // ShortAnsAt (Prim + SessG ℓ) ansB (.inr gq) a } →
        RAMCfg rRefuse,
      simulateQ (restrictAnsAt (spec := Prim + SessG ℓ) ansB)
          (ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c₀) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + SessG ℓ) ansB)
            (.inr (.inr gq)) :
            OracleComp (unifSpec + specAnsAt (Prim + SessG ℓ) ansB)
              { a : (SessG ℓ).Range gq // ShortAnsAt (Prim + SessG ℓ) ansB (.inr gq) a }) >>=
          fun sub =>
            pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) sub.1,
              f_end sub))) ∧
      ∀ sub,
        (f_end sub).time ≤ M.stepBudget ∧
        (f_end sub).queries = 1 ∧
        (∀ a ∈ (f_end sub).touched, a < bankSize) ∧
        LoopInv M bankSize qRem ⟨(f_end sub).data, (f_end sub).touched⟩ ∧
        (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          SessHonestAns M.ctCap M.w gq sub.1 →
          ∃ es', HonestInv M bankSize qRem es' (refuseStepState gq sub.1 rs)
            ⟨(f_end sub).data, (f_end sub).touched⟩) := by
  intro ansB
  have hC := hB.chain
  have hBitsFit := hB.bits_fit
  obtain ⟨hP0, hP29, hP41, hP94, hP99, hP174, hP293, hp388⟩ := handleProg_subprogs M
  obtain ⟨c_q, hsPre, hPre⟩ :=
    handleProg_run_preQuery (Prim := Prim) M hB hP0 hP29
      (fun k hk => by
        have hkL : k < (forwardAndExtractCode M 41).length := by
          rw [forwardAndExtractCode_length]
          pm_omega
        rw [List.getElem?_eq_getElem hkL]
        exact hP41 k hkL)
      snap hLoop gq hqFit hPass c₀ hLoad
  have hp67 : (handleProg M)[c_q.pc]? = some (.query regP1 regL1 regP2 regS3) :=
    hPre.pc.symm ▸ (hP41 26 (by simp)).trans rfl
  have hNWQ : wordsFor M.w (c_q.data.regs regL1) ≤ M.n + 2 :=
    hPre.l1.symm ▸ le_trans (wordsFor_le_self M.w _) (by pm_omega)
  have hTimeQ := hPre.time
  have hBudgetGe : 23 * M.n + 48 * M.nAns + 22 * M.ctCap +
      M.q * (44 + 8 * wordsFor M.w M.ctCap) + 300 ≤ M.stepBudget := by
    have : M.q * (44 + 8 * wordsFor M.w M.ctCap) ≤ M.q * (64 + 8 * wordsFor M.w M.ctCap) :=
      Nat.mul_le_mul_left M.q (by pm_omega)
    unfold RefuseParams.stepBudget
    pm_omega
  have hsQ := exec_query (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget)
    (p := handleProg M) c_q hp67 hPre.fitQ (by pm_omega) hPre.decQ
  have hPost : ∀ sub : { a : (SessG ℓ).Range gq // ShortAnsAt (Prim + SessG ℓ) ansB (.inr gq) a },
      let outBits := @BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) sub.1
      let bits := BitCodec.encode
        (⟨.inr gq, sub.1⟩ : Σ q' : (Prim + SessG ℓ).Domain, (Prim + SessG ℓ).Range q')
      let ws := packBits M.w bits
      let o := c_q.data.regs regP2
      let nw := wordsFor M.w (c_q.data.regs regL1)
      ∃ c_end : RAMCfg rRefuse,
        (if (Fits M.w bits.length ∧ Fits M.w (o + ws.length)) ∧
            c_q.time + 1 + nw + ws.length ≤ M.stepBudget then
          ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget
            { pc := c_q.pc + 1
              data := ⟨Function.update c_q.data.regs regS3 bits.length, writeWords c_q.data.mem o ws⟩
              time := c_q.time + 1 + nw + ws.length
              queries := c_q.queries + 1
              touched := c_q.touched ∪ Finset.Ico (c_q.data.regs regP1)
                (c_q.data.regs regP1 + nw) ∪ Finset.Ico o (o + ws.length) }
        else pure none) = pure (some (outBits, c_end)) ∧
        c_end.time ≤ M.stepBudget ∧ c_end.queries = 1 ∧ (∀ a ∈ c_end.touched, a < bankSize) ∧
        LoopInv M bankSize qRem ⟨c_end.data, c_end.touched⟩ ∧
        (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          SessHonestAns M.ctCap M.w gq sub.1 →
          ∃ es', HonestInv M bankSize qRem es' (refuseStepState gq sub.1 rs)
            ⟨c_end.data, c_end.touched⟩) := by
    intro ⟨ans, hShort⟩ outBits bits ws o nw
    have hoLen : outBits.length ≤ M.nAns := shortAns_inr_sessG_len hShort
    have hBitsEq : bits = (true :: BitCodec.encode gq) ++ outBits := encode_prim_sessG_inr gq ans
    have hBitsLen : bits.length ≤ 1 + M.n + M.nAns := by
      rw [hBitsEq, List.length_append, List.length_cons]
      pm_omega
    have hWsLen : ws.length ≤ wordsFor M.w (1 + M.n + M.nAns) :=
      (packBits_length hB.hw_pos bits).symm ▸ wordsFor_mono M.w hBitsLen
    have hWsSelf : ws.length ≤ 1 + M.n + M.nAns :=
      (packBits_length hB.hw_pos bits).symm ▸ (wordsFor_le_self M.w _).trans hBitsLen
    have hG1 : Fits M.w bits.length := hB.fit_bits (by pm_omega)
    have hG2 : Fits M.w (o + ws.length) := by
      dsimp only [o]
      rw [hPre.p2]
      exact hB.fit_le_top (by pm_omega)
    have hG3 : c_q.time + 1 + nw + ws.length ≤ M.stepBudget := by pm_omega
    simp only [hG1, hG2, hG3, and_self, ↓reduceIte]
    let c_q1 : RAMCfg rRefuse :=
      { pc := c_q.pc + 1
        data := ⟨Function.update c_q.data.regs regS3 bits.length, writeWords c_q.data.mem o ws⟩
        time := c_q.time + 1 + nw + ws.length
        queries := c_q.queries + 1
        touched := c_q.touched ∪ Finset.Ico (c_q.data.regs regP1) (c_q.data.regs regP1 + nw) ∪
          Finset.Ico o (o + ws.length) }
    have hS3Ne : ∀ rg, rg ≠ regS3 → c_q1.data.regs rg = c_q.data.regs rg := fun rg hne =>
      Function.update_of_ne hne _ _
    have hRegs_1 : ∀ rg ∈ persistRegs, c_q1.data.regs rg = snap.data.regs rg :=
      reg_frame_trans (S₂ := [regS3]) (by decide) (fun rg hne => hS3Ne rg (by simpa using hne)) hPre.regs
    have hMem_1 : c_q1.data.mem = writeWords c_q.data.mem M.pairBufBase
        (packBits M.w ((true :: BitCodec.encode gq) ++ outBits)) := by
      simp [c_q1, o, ws, hPre.p2, hBitsEq]
    have hTc_1 : ∀ a ∈ c_q1.touched, a < bankSize := fun a ha => by
      simp only [c_q1, Finset.mem_union] at ha
      rcases ha with (ha0 | ha1) | ha2
      · exact hPre.touched a ha0
      · rw [Finset.mem_Ico, hPre.p1] at ha1
        have : nw ≤ wordsFor M.w (1 + M.n) := by
          dsimp only [nw]
          rw [hPre.l1]
          exact wordsFor_mono M.w (by pm_omega)
        pm_omega
      · rw [Finset.mem_Ico] at ha2
        have : o = M.pairBufBase := hPre.p2
        pm_omega
    let qBits := true :: BitCodec.encode gq
    have hqLen : qBits.length ≤ 1 + M.n := by
      simp only [qBits, List.length_cons]
      pm_omega
    have hOutWordsLe : wordsFor M.w outBits.length ≤ M.nAns + 1 :=
      le_trans (wordsFor_le_self M.w outBits.length) (by pm_omega)
    obtain ⟨c₉₄, hsPost, hpc94, hOB94, hAL94, hMem94, _, hq94, htc94, ht94, hfr94⟩ :=
      forwardAndExtract_post (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP41
        c_q.data.mem qBits outBits hqLen hoLen c_q1 (by simp [c_q1, hPre.pc])
        ((hRegs_1 regZ (by decide)).trans hLoop.z_eq)
        ((hRegs_1 regO (by decide)).trans hLoop.o_eq)
        ((hRegs_1 regWidth (by decide)).trans hLoop.w_eq)
        ((hS3Ne regP2 (by decide)).trans hPre.p2)
        ((hS3Ne regL1 (by decide)).trans (by
          rw [hPre.l1]
          simp [qBits]
          pm_omega))
        (by simp [c_q1, qBits, hBitsEq]) hMem_1 (by
          dsimp only [c_q1]
          pm_omega)
    have hMidHi : ∀ a, M.transBase ≤ a → c_q1.data.mem a = snap.data.mem a := fun a ha => by
      rw [hMem_1, writeWords_out _ _ _ _ (Or.inr (by
        rw [packBits_length hB.hw_pos, List.length_append]
        have := wordsFor_mono M.w (show (true :: BitCodec.encode gq).length + outBits.length ≤
          1 + M.n + M.nAns by
            rw [List.length_cons]
            pm_omega)
        pm_omega))]
      exact hPre.qHi a ha
    have hMidIn : unpackWords M.w c_q1.data.mem 1 (BitCodec.encode gq).length = BitCodec.encode gq :=
      (unpackWords_congr M.w 1 (BitCodec.encode gq).length fun i hi => by
        have := wordsFor_mono M.w hqFit
        exact hMem_1 ▸ writeWords_out _ _ _ _ (Or.inl (by pm_omega))).trans hPre.qIn
    have hRegs94 : ∀ rg ∈ persistRegs, c₉₄.data.regs rg = snap.data.regs rg :=
      reg_frame_trans (by decide) hfr94 hRegs_1
    have hZ94 : c₉₄.data.regs regZ = 0 := (hRegs94 regZ (by decide)).trans hLoop.z_eq
    have hO94 : c₉₄.data.regs regO = 1 := (hRegs94 regO (by decide)).trans hLoop.o_eq
    have hTag94 : c₉₄.data.regs regTag = sessQueryTag gq :=
      (hfr94 regTag (by decide)).trans ((hS3Ne regTag (by decide)).trans hPre.tag)
    have hPty94 : c₉₄.data.regs regParty = partyBit (sessQueryParty gq) :=
      (hfr94 regParty (by decide)).trans ((hS3Ne regParty (by decide)).trans hPre.pty)
    have hQL94 : c₉₄.data.regs regQLen = (BitCodec.encode gq).length :=
      (hfr94 regQLen (by decide)).trans ((hS3Ne regQLen (by decide)).trans hPre.qlen)
    have hq_1 : c_q1.queries = 1 := by simp [c_q1, hPre.queries]
    have ht94Le : c₉₄.time ≤ 23 * M.n + 23 * M.nAns + 80 := by
      dsimp only [c_q1] at ht94
      pm_omega
    have hTc94 : ∀ a ∈ c₉₄.touched, a < bankSize := fun a ha => by
      rcases Finset.mem_union.1 (htc94 ha) with ha1 | ha2
      · exact hTc_1 a ha1
      · rw [Finset.mem_Ico] at ha2
        pm_omega
    have hMulQ19 : 19 * M.q ≤ M.q * (44 + 8 * wordsFor M.w M.ctCap) := by
      rw [Nat.mul_comm 19]
      exact Nat.mul_le_mul_left M.q (by pm_omega)
    let At388Goal : Prop :=
      ∃ c₃₈₈ : RAMCfg rRefuse,
        ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c₉₄ =
          ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c₃₈₈ ∧
        c₃₈₈.pc = 388 ∧ c₃₈₈.data.regs regOutB = M.outBufBase ∧
        c₃₈₈.data.regs regAnsL = outBits.length ∧
        unpackWords M.w c₃₈₈.data.mem M.outBufBase outBits.length = outBits ∧
        c₃₈₈.queries = 1 ∧ (∀ a ∈ c₃₈₈.touched, a < bankSize) ∧
        c₃₈₈.time + 1 + wordsFor M.w outBits.length ≤ M.stepBudget ∧
        (∀ t_f, (∀ a ∈ t_f, a < bankSize) → LoopInv M bankSize qRem ⟨c₃₈₈.data, t_f⟩) ∧
        (∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          SessHonestAns M.ctCap M.w gq ans →
          ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
            ∃ es', HonestInv M bankSize qRem es' (refuseStepState gq ans rs) ⟨c₃₈₈.data, t_f⟩)
    suffices hAt388 : At388Goal by
      obtain ⟨c₃₈₈, hsMid, hpc388, hOB388, hAL388, hUnp388, hq388, hTc388, ht388, hLp388, hHon388⟩ :=
        hAt388
      obtain ⟨c_end, hsH, _, hDataE, htE, hqE, hTcEnd⟩ :=
        exec_halt_outBuf (spec := Prim + SessG ℓ) M hB hp388 outBits hoLen c₃₈₈ hpc388 hOB388 hAL388
          hUnp388 hTc388 ht388
      exact ⟨c_end, hsPost.trans (hsMid.trans hsH), htE.symm ▸ ht388, hqE.trans hq388, hTcEnd,
        hDataE.symm ▸ hLp388 c_end.touched hTcEnd,
        fun es rs hHon hSHA => hDataE.symm ▸ hHon388 es rs hHon hSHA c_end.touched hTcEnd⟩
    let disp5 : RAMProgram rRefuse :=
      [ .branch (.eq regTag regZ) 99, .branch (.eq regTag regO) 174,
        .const regS2 2, .branch (.eq regTag regS2) 293, .jump 388 ]
    have hFit2 : Fits M.w 2 := hB.fit_const (by decide)
    have hDispStep : ∀ (n dst : ℕ), n ≤ 5 →
        (runSegSafe M.w 94 disp5 n 94 c₉₄.data ∧
          (runSeg 94 disp5 n 94 c₉₄.data c₉₄.touched).1 = dst ∧
          (runSeg 94 disp5 n 94 c₉₄.data c₉₄.touched).2.2 = c₉₄.touched) →
        ∃ cD : RAMCfg rRefuse,
          ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c₉₄ =
            ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget cD ∧
          cD.pc = dst ∧ cD.data.mem = writeWords c_q1.data.mem M.outBufBase (packBits M.w outBits) ∧
          cD.queries = 1 ∧ cD.touched = c₉₄.touched ∧ cD.time ≤ c₉₄.time + n ∧
          cD.data.regs regQLen = (BitCodec.encode gq).length ∧
          cD.data.regs regParty = partyBit (sessQueryParty gq) ∧
          cD.data.regs regOutB = M.outBufBase ∧ cD.data.regs regAnsL = outBits.length ∧
          (∀ rg ∈ persistRegs, cD.data.regs rg = snap.data.regs rg) := fun n dst hn hR => by
      obtain ⟨cD, hSeg, hmem, hq, ht, ⟨hpc, htc⟩, hfr⟩ :=
        runSeg_step_noStore_le (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget) [regS2]
          (fun pc _ tc => pc = dst ∧ tc = c₉₄.touched) hP94 (by simp [blkNoStore, instrIsStore])
          (fun rg hrg => by
            simp [blkWritesReg, instrWritesReg]
            revert rg hrg
            decide)
          n c₉₄ hpc94 (by pm_omega) ⟨n, le_rfl, hR⟩
      exact ⟨cD, hSeg, hpc, hmem.trans hMem94, hq.trans (hq94.trans hq_1), htc, ht,
        (hfr regQLen (by decide)).trans hQL94, (hfr regParty (by decide)).trans hPty94,
        (hfr regOutB (by decide)).trans hOB94, (hfr regAnsL (by decide)).trans hAL94,
        reg_frame_trans (by decide) hfr hRegs94⟩
    have hTcBound : ∀ {s : Finset ℕ} {a b c d : ℕ},
        s ⊆ c₉₄.touched ∪ Finset.Ico a b ∪ Finset.Ico c d → b ≤ bankSize → d ≤ bankSize →
        ∀ x ∈ s, x < bankSize := fun hs hb hd x hx => by
      have hm := hs hx
      simp only [Finset.mem_union, Finset.mem_Ico] at hm
      rcases hm with (h0 | h1) | h2
      · exact hTc94 x h0
      · pm_omega
      · pm_omega
    have hFromArm : ∀ {cD : RAMCfg rRefuse} {tcB : Finset ℕ} {dt : ℕ} {H : RAMCfg rRefuse → Prop},
        ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget c₉₄ =
          ramExec (spec := Prim + SessG ℓ) M.w (handleProg M) M.stepBudget cD →
        cD.queries = 1 →
        ArmPost (Prim + SessG ℓ) M bankSize qRem M.stepBudget 388 (handleProg M) outBits tcB dt H cD →
        (∀ x ∈ tcB, x < bankSize) →
        cD.time + dt + 1 + wordsFor M.w outBits.length ≤ M.stepBudget →
        (∀ c', H c' → ∀ es rs, HonestInv M bankSize (qRem + 1) es rs snap →
          SessHonestAns M.ctCap M.w gq ans →
          ∀ t_f, (∀ a ∈ t_f, a < bankSize) →
            ∃ es', HonestInv M bankSize qRem es' (refuseStepState gq ans rs) ⟨c'.data, t_f⟩) →
        At388Goal := fun hsD hqD ⟨c', hs', hpc', hOB', hAL', hUnp', hq', htc', ht', hLp', hH'⟩
        hTcB hDtB hH =>
      ⟨c', hsD.trans hs', hpc', hOB', hAL', hUnp', hq'.trans hqD,
        fun x hx => hTcB x (htc' hx), by pm_omega, hLp', hH c' hH'⟩
    have hSendArm : ∀ (P : Party) (hT0 : sessQueryTag gq = 0) (hP0 : sessQueryParty gq = P)
        (ans' : Option Bytes)
        (hStep : ∀ rs, refuseStepState gq ans rs =
          match ans' with
          | some ct => rs.onSend P ct
          | none => rs)
        (hOut' : outBits = BitCodec.encode ans')
        (hCap : SessHonestAns M.ctCap M.w gq ans →
          ∀ ct, ans' = some ct → (BitCodec.encode ct).length ≤ M.ctCap), At388Goal := by
      intro P hT0 hP0 ans' hStep hOut' hCap
      obtain ⟨c1, hs1, hpc1, hmem1, hq1, htc1, ht1, _, hpty1, hOB1, hAL1, hRegs1⟩ :=
        hDispStep 1 99 (by decide) (by seg_simp [disp5, regTag, regZ, hTag94, hZ94, hT0])
      exact hFromArm hs1 hq1
        (onSendCode_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP99
          snap hLoop P ans' outBits hOut' c_q1.data.mem hMidHi c1 hpc1
          (hpty1.trans (congrArg partyBit hP0)) hOB1 hAL1 hoLen hRegs1 hmem1 (by pm_omega))
        (hTcBound (by rw [htc1]) (by pm_omega) (by pm_omega)) (by pm_omega)
        (fun _ hHon' es rs hHon hSHA t_f htf => by
          rw [hStep rs]
          exact hHon' es rs hHon (hCap hSHA) t_f htf)
    rcases gq with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, ct⟩) | ⟨P, ct⟩) | P
    · exact hSendArm P rfl rfl ans (fun _ => by
        cases ans
        all_goals rfl) rfl (fun hSHA ct h => by simpa [SessHonestAns, h] using hSHA)
    · exact hSendArm P rfl rfl ans (fun _ => by
        cases ans
        all_goals rfl) rfl (fun hSHA ct h => by simpa [SessHonestAns, h] using hSHA)
    · obtain ⟨c2, hs2, hpc2, hmem2, hq2, htc2, ht2, hQL2, hpty2, hOB2, hAL2, hRegs2⟩ :=
        hDispStep 2 174 (by decide)
          (by seg_simp [disp5, regTag, regZ, regO, hTag94, hZ94, hO94, sessQueryTag])
      exact hFromArm hs2 hq2
        (deliverLookupCode_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP174
          snap hLoop P ct ans outBits rfl hqFit c_q1.data.mem hMidIn hMidHi c2 hpc2
          hQL2 hpty2 hOB2 hAL2 hoLen hRegs2 hmem2 (by pm_omega))
        (hTcBound (by rw [htc2]) (by pm_omega) (by pm_omega)) (by pm_omega)
        (fun _ hHon' es rs hHon _ t_f htf => by
          obtain ⟨es', hH⟩ := hHon' es rs hHon t_f htf
          rcases ans with _ | ⟨_ | ⟨_, _, _⟩⟩
          all_goals exact ⟨es', hH⟩)
    · obtain ⟨c4, hs4, hpc4, hmem4, hq4, htc4, ht4, _, hpty4, hOB4, hAL4, hRegs4⟩ :=
        hDispStep 4 293 (by decide)
          (by seg_simp [disp5, regTag, regZ, regO, regS2, hTag94, hZ94, hO94, sessQueryTag, hFit2])
      exact hFromArm hs4 hq4
        (injectParseCode_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB hP293
          snap hLoop P ct ans outBits rfl c_q1.data.mem hMidHi c4 hpc4
          hpty4 hOB4 hAL4 hoLen hRegs4 hmem4 (by pm_omega))
        (hTcBound (by rw [htc4]) (by pm_omega) (by pm_omega)) (by pm_omega)
        (fun _ hHon' es rs hHon hSHA t_f htf => by
          obtain ⟨es', hH⟩ := hHon' es rs hHon hSHA t_f htf
          rcases ans with _ | ⟨_ | ⟨_, _, _⟩⟩
          all_goals exact ⟨es', hH⟩)
    · obtain ⟨c5, hs5, hpc5, hmem5, hq5, htc5, ht5, _, _, hOB5, hAL5, hRegs5⟩ :=
        hDispStep 5 388 (by decide)
          (by seg_simp [disp5, regTag, regZ, regO, regS2, hTag94, hZ94, hO94, sessQueryTag, hFit2])
      have hMemHi5 : ∀ a, M.transBase ≤ a → c5.data.mem a = snap.data.mem a := fun a ha =>
        hmem5 ▸ writeWords_outBuf_memHi hB hoLen hMidHi a ha
      exact ⟨c5, hs5, hpc5, hOB5, hAL5,
        hmem5 ▸ unpackWords_writeWords_packBits hB.hw_pos c_q1.data.mem M.outBufBase outBits,
        hq5, htc5 ▸ hTc94, by pm_omega,
        fun t_f htf => loopInv_step_noop hLoop c5.data t_f hRegs5 hMemHi5 htf,
        fun es rs hHon _ t_f htf => ⟨es, honestInv_step_noop hHon c5.data t_f hRegs5 hMemHi5 htf⟩⟩
  choose f_end hf_end using hPost
  refine ⟨f_end, ?_, fun sub => (hf_end sub).2⟩
  rw [hsPre, hsQ, simulateQ_bind, simulateQ_HasQuery_query]
  dsimp only [restrictAnsAt]
  rw [bind_map_left]
  refine bind_congr fun sub => ?_
  rw [(hf_end sub).1, simulateQ_pure]

private theorem haltsStep_of_support {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize maxTime Q : ℕ} {bPrim : Prim.Domain → ℕ} {p : RAMProgram rRefuse}
    {snap : RAMSnapshot rRefuse} {inp : List Bool} {c₀ : RAMCfg rRefuse}
    {post : List Bool → RAMSnapshot rRefuse → Prop}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hNE : ShortAnsNonemptyAt Prim bPrim)
    (hLoad : ramLoad M.w snap inp = some c₀)
    (hSupp : ∀ o ∈ supportAnsAt (spec := Prim + SessG ℓ) (ansBudgetSum bPrim (fun _ => M.nAns))
        (ramExec (spec := Prim + SessG ℓ) M.w p maxTime c₀),
      ∃ out c', o = some (out, c') ∧ c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧
        (∀ a ∈ c'.touched, a < bankSize) ∧ post out ⟨c'.data, c'.touched⟩) :
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) M.w p maxTime Q bankSize
      (ansBudgetSum bPrim (fun _ => M.nAns)) (fun s => ∀ a ∈ s, a < bankSize) post snap inp := by
  have hc0t : c₀.time = 0 := by
    unfold ramLoad at hLoad
    dsimp only at hLoad
    split_ifs at hLoad
    cases hLoad
    rfl
  have hToMain : ∀ {fuel : ℕ} {c : RAMCfg rRefuse},
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt (Prim + SessG ℓ) M.w p
        maxTime Q bankSize (ansBudgetSum bPrim (fun _ => M.nAns))
        (fun s => ∀ a ∈ s, a < bankSize) post fuel c →
      ramRunHaltsAt (Prim + SessG ℓ) M.w p maxTime Q bankSize
        (ansBudgetSum bPrim (fun _ => M.nAns)) (fun s => ∀ a ∈ s, a < bankSize) post fuel c := by
    intro fuel
    induction fuel with
    | zero => exact fun h => h
    | succ _ ih =>
        intro _ ⟨h1, h2, h3, h4, h5, h6⟩
        refine ⟨h1, h2, h3, h4, h5, fun st hst => ?_⟩
        cases st with
        | fault => exact h6 .fault hst
        | next c' => exact ih (h6 (.next c') hst)
        | halt o c' => exact h6 (.halt o c') hst
  refine ⟨c₀, hLoad, hToMain (ramRunHaltsAt_of_supportAnsAt (Prim + SessG ℓ)
    (memOK := fun s => ∀ a ∈ s, a < bankSize)
    (shortAnsNonemptyAt_prim_sessG hNE hB.nAns_pos)
    (fun hSub hOK a ha => hOK a (hSub ha)) fun o ho => ?_)⟩
  rw [ramRunWithin_eq_ramExec M.w p maxTime maxTime c₀ (by pm_omega)] at ho
  obtain ⟨out, c', hoEq, ht', hq', hTc', hPost⟩ := hSupp o ho
  exact ⟨out, c', hoEq, ht', hq',
    (Finset.card_le_card fun a ha => Finset.mem_range.2 (hTc' a ha)).trans_eq (Finset.card_range _),
    hPost, hTc'⟩

theorem initProg_haltsStep {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hNE : ShortAnsNonemptyAt Prim bPrim) :
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) M.w (initProg M) 16 0 bankSize
      (ansBudgetSum bPrim (fun _ => M.nAns))
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out σ => out = [] ∧ LoopInv M bankSize M.q σ)
      (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) :=
  let ⟨_, c', hLoad, hExec, ht', hq', hHon'⟩ :=
    initProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB (by decide)
  haltsStep_of_support M hB hNE hLoad fun _ ho => by
    rw [hExec] at ho
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
    exact ⟨[], c', ho, le_trans ht' (by decide), hq'.le, hHon'.touched_lt, rfl, hHon'.toLoopInv⟩

theorem finProg_haltsStep {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hNE : ShortAnsNonemptyAt Prim bPrim)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize qRem snap) (b : Bool) :
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) M.w (finProg M) 16 0 bankSize
      (ansBudgetSum bPrim (fun _ => M.nAns))
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out _ => out = [b])
      snap (BitCodec.encode b) :=
  let ⟨_, c', hLoad, hExec, ht', hq', hTc'⟩ :=
    finProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB snap hLoop b (by decide)
  haltsStep_of_support M hB hNE hLoad fun _ ho => by
    rw [hExec] at ho
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
    exact ⟨[b], c', ho, le_trans ht' (by decide), hq'.le, hTc', rfl⟩

private theorem handleProg_haltsStep_core {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    {post : List Bool → RAMSnapshot rRefuse → Prop}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hNE : ShortAnsNonemptyAt Prim bPrim)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n)
    (hRefPost : ∀ σ, LoopInv M bankSize qRem σ → post [false] σ)
    (hPassPost : ∀ (ans : (SessG ℓ).Range gq) σ,
      ShortAnsAt (Prim + SessG ℓ) (ansBudgetSum bPrim (fun _ => M.nAns)) (.inr gq) ans →
      LoopInv M bankSize qRem σ →
      post (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) ans) σ) :
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) M.w (handleProg M) M.stepBudget 1 bankSize
      (ansBudgetSum bPrim (fun _ => M.nAns)) (fun s => ∀ a ∈ s, a < bankSize) post
      snap (BitCodec.encode gq) := by
  obtain ⟨hLoad, _, _, _⟩ := ramLoad_gq_eq M hB snap hLoop gq hqFit
  refine haltsStep_of_support M hB hNE hLoad fun o ho => ?_
  have hB30 : 30 ≤ M.stepBudget := by
    unfold RefuseParams.stepBudget
    pm_omega
  by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
  · obtain ⟨c_end, hExec, _, ht, hq, hTc, hLp, _⟩ :=
      handleProg_refuse_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget)
        M hB snap hLoop gq hqFit hRef _ hLoad hB30
    rw [hExec] at ho
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
    exact ⟨[false], c_end, ho, le_trans ht hB30, by pm_omega, hTc, hRefPost _ hLp⟩
  · obtain ⟨f_end, hSim, hPost⟩ :=
      handleProg_pass_exec (bPrim := bPrim) M hB snap hLoop gq hqFit (Bool.eq_false_iff.2 hRef) _ hLoad
    rw [supportAnsAt, hSim, mem_support_bind_iff] at ho
    obtain ⟨sub, _, hoSub⟩ := ho
    rw [support_pure, Set.mem_singleton_iff] at hoSub
    obtain ⟨ht, hq, hTc, hLp, _⟩ := hPost sub
    exact ⟨_, f_end sub, hoSub, ht, by pm_omega, hTc, hPassPost sub.1 _ sub.2 hLp⟩

theorem handleProg_haltsStep {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hNE : ShortAnsNonemptyAt Prim bPrim)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n) :
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) M.w (handleProg M) M.stepBudget 1 bankSize
      (ansBudgetSum bPrim (fun _ => M.nAns))
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun _ σ => LoopInv M bankSize qRem σ)
      snap (BitCodec.encode gq) :=
  handleProg_haltsStep_core M hB hNE snap hLoop gq hqFit (fun _ h => h) (fun _ _ _ h => h)

private theorem ramStepWithin_next_mem_support {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (h : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMStep.next c' ∈ support (ramStep (spec := spec) w RAMMacros.none p c) := by
  unfold ramStepWithin at h
  rcases hp : p[c.pc]? with _ | ins
  · simp [hp] at h
  · rw [hp] at h
    dsimp only at h
    split_ifs at h
    · rw [mem_support_bind_iff] at h
      obtain ⟨s0, hs0, hAfter⟩ := h
      cases s0 with
      | fault => simp at hAfter
      | halt _ _ =>
          dsimp only at hAfter
          split_ifs at hAfter
          all_goals simp at hAfter
      | next c0 =>
          dsimp only at hAfter
          split_ifs at hAfter
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hAfter
            exact hAfter ▸ hs0
          · simp at hAfter
    · simp at h

private def instrStaysGe {r : ℕ} (lo : ℕ) : RAMInstr r → Bool
  | .jump t => decide (lo ≤ t)
  | .branch _ t => decide (lo ≤ t)
  | .query _ _ _ _ => false
  | _ => true

private theorem ramCanonQueriesWhere_of_staysGe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime lo : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ}
    (hGe : ∀ (pc : ℕ), lo ≤ pc → ∀ (ins : RAMInstr r), p[pc]? = some ins →
      instrStaysGe lo ins = true) :
    ∀ fuel c, lo ≤ c.pc → ramCanonQueriesWhere spec w qBufOK p maxTime ansB fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, hpc => by
      refine ⟨?_, fun st hst => ?_⟩
      · rcases hp : p[c.pc]? with _ | ins
        · trivial
        · have h := hGe c.pc hpc ins hp
          match ins with
          | .query _ _ _ _ => cases h
          | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _
          | .jump _ | .branch _ _ | .rand _ _ | .macro _ _ _ _ _ | .halt _ _ => trivial
      · cases st with
        | halt _ _ => trivial
        | fault => trivial
        | next c' =>
            have hs0 := ramStepWithin_next_mem_support (supportAnsAt_subset_support ansB _ hst)
            refine ramCanonQueriesWhere_of_staysGe hGe fuel c' ?_
            unfold ramStep at hs0
            rcases hp : p[c.pc]? with _ | ins
            · simp [hp] at hs0
            · have hIns := hGe c.pc hpc ins hp
              rw [hp] at hs0
              match ins with
              | .query _ _ _ _ => cases hIns
              | .jump _ =>
                  simp only [instrStaysGe, decide_eq_true_eq] at hIns
                  simp at hs0
                  exact hs0 ▸ hIns
              | .branch _ _ =>
                  simp only [instrStaysGe, decide_eq_true_eq] at hIns
                  simp at hs0
                  subst hs0
                  dsimp only
                  split_ifs
                  · exact hIns
                  · pm_omega
              | .halt _ _ =>
                  dsimp only at hs0
                  split_ifs at hs0 <;> simp at hs0
              | .macro _ _ _ _ _ =>
                  simp [RAMMacros.none] at hs0
              | .copy _ _ | .load _ _ | .store _ _ =>
                  simp at hs0
                  subst hs0
                  dsimp only
                  pm_omega
              | .const _ _ | .bin _ _ _ _ =>
                  dsimp only at hs0
                  split_ifs at hs0 <;> simp at hs0
                  subst hs0
                  dsimp only
                  pm_omega
              | .rand _ _ =>
                  rw [mem_support_bind_iff] at hs0
                  obtain ⟨_, _, hs0⟩ := hs0
                  dsimp only at hs0
                  split_ifs at hs0
                  all_goals simp at hs0
                  subst hs0
                  dsimp only
                  pm_omega

theorem initProg_canonQueries {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ : ℕ} {qBufOK : ℕ → List Bool → Prop} {bPrim : Prim.Domain → ℕ} (M : RefuseParams) :
    RAMPhaseCanonQueriesWhere (Prim + SessG ℓ) M.w qBufOK (initProg M) 16
      (ansBudgetSum bPrim (fun _ => M.nAns)) (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) :=
  fun c₀ _ => ramCanonQueriesWhere_of_staysGe (lo := 0) (fun _ _ ins hp =>
    List.all_eq_true.1 (rfl : (initProg M).all (instrStaysGe 0) = true) ins (List.mem_of_getElem? hp))
    16 c₀ (Nat.zero_le _)

theorem finProg_canonQueries {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ : ℕ} {qBufOK : ℕ → List Bool → Prop} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (snap : RAMSnapshot rRefuse) (bs : List Bool) :
    RAMPhaseCanonQueriesWhere (Prim + SessG ℓ) M.w qBufOK (finProg M) 16
      (ansBudgetSum bPrim (fun _ => M.nAns)) snap bs :=
  fun c₀ _ => ramCanonQueriesWhere_of_staysGe (lo := 0) (fun _ _ ins hp =>
    List.all_eq_true.1 (rfl : (finProg M).all (instrStaysGe 0) = true) ins (List.mem_of_getElem? hp))
    16 c₀ (Nat.zero_le _)

private def instrIsDet {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ | .rand _ _ | .macro _ _ _ _ _ => false
  | _ => true

theorem handleProg_canonQueries {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n) :
    RAMPhaseCanonQueriesWhere (Prim + SessG ℓ) M.w
      (fun rawLen bs => rawLen ≤ 1 + M.n ∧
        ∃ gq' : (SessG ℓ).Domain, bs = BitCodec.encode (.inr gq' : (Prim + SessG ℓ).Domain))
      (handleProg M) M.stepBudget (ansBudgetSum bPrim (fun _ => M.nAns))
      snap (BitCodec.encode gq) := by
  let ansB : (Prim + SessG ℓ).Domain → ℕ := ansBudgetSum bPrim (fun _ => M.nAns)
  let qBufOK : ℕ → List Bool → Prop := fun rawLen bs =>
    rawLen ≤ 1 + M.n ∧
      ∃ gq' : (SessG ℓ).Domain, bs = BitCodec.encode (.inr gq' : (Prim + SessG ℓ).Domain)
  let pre67 : RAMProgram rRefuse :=
    parseTagCode 0 ++ corrCheckCode M 29 388 ++
    [ .const regP1 M.qBufBase, .store regP1 regO, .copy regL1 regO ] ++
    streamAppendCode regO regQLen regP1 regL1 regZ regO regWidth regLoop regS1 regS2 regS3 44 ++
    [ .const regP2 M.pairBufBase ]
  let tail68 : RAMProgram rRefuse :=
    [ .bin .sub regCurB regS3 regL1, .const regOutB M.outBufBase ] ++
    bitSlicePackCode regP2 regL1 regCurB regOutB regAnsL regZ regO regWidth regLoop
      regS1 regS2 regS3 70 ++
    [ .branch (.eq regTag regZ) 99, .branch (.eq regTag regO) 174, .const regS2 2,
      .branch (.eq regTag regS2) 293, .jump 388 ] ++
    onSendCode M 99 388 ++ deliverLookupCode M 174 388 ++ injectParseCode M 293 388 ++
    [ .halt regOutB regAnsL ]
  have hSplit : handleProg M = pre67 ++ (([ .query regP1 regL1 regP2 regS3 ] : RAMProgram rRefuse) ++ tail68) := by
    simp [handleProg, forwardAndExtractCode, pre67, tail68, List.append_assoc]
  have hPreLen : pre67.length = 67 := by simp [pre67]
  have hTailStays : tail68.all (instrStaysGe 68) = true := by
    simp only [tail68, onSendCode, deliverLookupCode, injectParseCode, rdBoundedNatCode,
      List.all_append, Bool.and_eq_true]
    repeat' constructor
  have hPreDet : pre67.all instrIsDet = true := by
    simp only [pre67, List.all_append, Bool.and_eq_true]
    repeat' constructor
  have hTailDet : tail68.all instrIsDet = true := by
    simp only [tail68, onSendCode, deliverLookupCode, injectParseCode, rdBoundedNatCode,
      List.all_append, Bool.and_eq_true]
    repeat' constructor
  have hTailGe : ∀ fuel c, 68 ≤ c.pc →
      ramCanonQueriesWhere (Prim + SessG ℓ) M.w qBufOK (handleProg M) M.stepBudget ansB fuel c :=
    ramCanonQueriesWhere_of_staysGe fun pc hpc ins hp => by
      have h68 : (pre67 ++ ([ .query regP1 regL1 regP2 regS3 ] : RAMProgram rRefuse)).length = 68 := by
        simp [hPreLen]
      rw [hSplit, ← List.append_assoc, List.getElem?_append_right (h68.symm ▸ hpc), h68] at hp
      exact List.all_eq_true.1 hTailStays ins (List.mem_of_getElem? hp)
  let p_probe : RAMProgram rRefuse := (handleProg M).set 67 (.halt regP1 regL1)
  have hp67_probe : p_probe[67]? = some (.halt regP1 regL1) := by
    dsimp [p_probe]
    rw [List.getElem?_set_self (by
      rw [handleProg_length]
      decide)]
  obtain ⟨hP0, hP29, hP41, _, _, _, _, hp388⟩ := handleProg_subprogs M
  have hp67_real : (handleProg M)[67]? = some (.query regP1 regL1 regP2 regS3) :=
    (hP41 26 (by simp)).trans rfl
  have hp_ne67 : ∀ pc, pc ≠ 67 → (handleProg M)[pc]? = p_probe[pc]? := fun pc hne =>
    (List.getElem?_set_ne (Ne.symm hne)).symm
  have hDetProbe : ∀ (pc : ℕ) (ins : RAMInstr rRefuse),
      p_probe[pc]? = some ins → instrIsDet ins = true := fun pc ins hp => by
    by_cases h67 : pc = 67
    · subst h67
      rw [hp67_probe] at hp
      cases Option.some.inj hp
      rfl
    · rw [← hp_ne67 pc h67, hSplit] at hp
      by_cases hlt : pc < 67
      · rw [List.getElem?_append_left (hPreLen.symm ▸ hlt)] at hp
        exact List.all_eq_true.1 hPreDet ins (List.mem_of_getElem? hp)
      · rw [List.getElem?_append_right (by
            rw [hPreLen]
            pm_omega), hPreLen, show pc - 67 = (pc - 68) + 1 by pm_omega, List.singleton_append,
          List.getElem?_cons_succ] at hp
        exact List.all_eq_true.1 hTailDet ins (List.mem_of_getElem? hp)
  have hStepPure : ∀ c : RAMCfg rRefuse,
      ∃ s : RAMStep rRefuse,
        ramStepWithin (spec := Prim + SessG ℓ) M.w RAMMacros.none M.stepBudget p_probe c = pure s := fun c => by
    unfold ramStepWithin
    rcases hp : p_probe[c.pc]? with _ | ins
    · exact ⟨.fault, rfl⟩
    · have hd := hDetProbe c.pc ins hp
      dsimp only
      split_ifs
      · unfold ramStep
        rw [hp]
        match ins with
        | .query _ _ _ _ | .rand _ _ | .macro _ _ _ _ _ => cases hd
        | .const _ _ | .bin _ _ _ _ | .copy _ _ | .load _ _ | .store _ _
        | .jump _ | .branch _ _ | .halt _ _ =>
            simp only [pure_bind]
            split_ifs
            all_goals
              try simp only [pure_bind]
              try split_ifs
              all_goals exact ⟨_, rfl⟩
      · exact ⟨.fault, rfl⟩
  have hStepProbe : ∀ (fuel : ℕ) (c c_halt : RAMCfg rRefuse) (out : List Bool),
      ramExec (spec := Prim + SessG ℓ) M.w p_probe M.stepBudget c = pure (some (out, c_halt)) →
      (c_halt.pc = 388 ∨
        (c_halt.pc = 67 ∧ c_halt.data.regs regL1 ≤ 1 + M.n ∧
          out = BitCodec.encode (.inr gq : (Prim + SessG ℓ).Domain))) →
      ramCanonQueriesWhere (Prim + SessG ℓ) M.w qBufOK (handleProg M) M.stepBudget ansB fuel c := by
    intro fuel
    induction fuel with
    | zero => exact fun _ _ _ _ _ => trivial
    | succ fuel ih =>
        intro c c_halt out hExP hCases
        have hTimeLt : c.time < M.stepBudget := by
          by_contra hGe
          unfold ramExec at hExP
          rw [show M.stepBudget - c.time = 0 by pm_omega] at hExP
          simp [ramRunWithin] at hExP
        by_cases hpc67 : c.pc = 67
        · refine ⟨?_, fun st hst => ?_⟩
          · rw [hpc67, hp67_real]
            intro _
            rw [ramExec_step M.w p_probe M.stepBudget c hTimeLt] at hExP
            unfold ramStepWithin ramStep at hExP
            rw [hpc67, hp67_probe] at hExP
            dsimp only [ramInstrPreCost] at hExP
            by_cases hT : c.time + (1 + wordsFor M.w (c.data.regs regL1)) ≤ M.stepBudget
            · simp only [hT, ↓reduceIte] at hExP
              by_cases hF : Fits M.w (c.data.regs regP1 + wordsFor M.w (c.data.regs regL1))
              · have hT' : c.time + 1 + wordsFor M.w (c.data.regs regL1) ≤ M.stepBudget := by pm_omega
                simp only [hF, hT', ↓reduceIte, pure_bind] at hExP
                have hEqS := congrArg support hExP
                simp only [support_pure, Set.singleton_eq_singleton_iff, Option.some.injEq,
                  Prod.mk.injEq] at hEqS
                obtain ⟨hOutEq, hCHaltEq⟩ := hEqS
                rcases hCases with h388 | ⟨_, hL1Le, hOutEnc⟩
                · have : c_halt.pc = 67 := hCHaltEq ▸ rfl
                  pm_omega
                · have : c_halt.data.regs regL1 = c.data.regs regL1 := hCHaltEq ▸ rfl
                  exact ⟨by pm_omega, gq, hOutEq.trans hOutEnc⟩
              · simp only [hF, ↓reduceIte, pure_bind] at hExP
                simp at hExP
            · simp only [hT, ↓reduceIte, pure_bind] at hExP
              simp at hExP
          · cases st with
            | halt _ _ => trivial
            | fault => trivial
            | next c' =>
                have hSupp := ramStepWithin_next_mem_support (supportAnsAt_subset_support ansB _ hst)
                unfold ramStep at hSupp
                rw [hpc67, hp67_real] at hSupp
                by_cases hF : Fits M.w (c.data.regs regP1 + wordsFor M.w (c.data.regs regL1))
                · simp only [hF, ↓reduceIte] at hSupp
                  rcases hDec : BitCodec.decode (α := (Prim + SessG ℓ).Domain)
                      (unpackWords M.w c.data.mem (c.data.regs regP1) (c.data.regs regL1)) with
                    _ | ⟨q, _⟩
                  · simp [hDec] at hSupp
                  · rw [hDec, mem_support_bind_iff] at hSupp
                    obtain ⟨ans, _, hSupp⟩ := hSupp
                    split_ifs at hSupp
                    · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hSupp
                      subst hSupp
                      exact hTailGe fuel _ (by
                        dsimp only
                        pm_omega)
                    · simp at hSupp
                · simp [hF] at hSupp
        · refine ⟨?_, fun st hst => ?_⟩
          · rw [hp_ne67 c.pc hpc67]
            rcases hp : p_probe[c.pc]? with _ | ins
            · trivial
            · have hd := hDetProbe c.pc ins hp
              match ins with
              | .query _ _ _ _ => cases hd
              | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _
              | .jump _ | .branch _ _ | .rand _ _ | .macro _ _ _ _ _ | .halt _ _ => trivial
          · have hStepEq : ramStepWithin (spec := Prim + SessG ℓ) M.w RAMMacros.none M.stepBudget
                (handleProg M) c =
                ramStepWithin (spec := Prim + SessG ℓ) M.w RAMMacros.none M.stepBudget p_probe c := by
              unfold ramStepWithin ramStep
              rw [hp_ne67 c.pc hpc67]
            obtain ⟨s, hs⟩ := hStepPure c
            rw [hStepEq, hs] at hst
            simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
            rcases hst with rfl
            rw [ramExec_step M.w p_probe M.stepBudget c hTimeLt, hs, pure_bind] at hExP
            cases st with
            | fault => simp at hExP
            | halt _ _ => trivial
            | next c' => exact ih c' c_halt out hExP hCases
  intro c₀ hLoad
  have hP0_probe : ProgAt p_probe 0 (parseTagCode 0) := fun k hk =>
    (hp_ne67 _ (by
      rw [parseTagCode_length] at hk
      pm_omega)).symm.trans (hP0 k hk)
  have hP29_probe : ProgAt p_probe 29 (corrCheckCode M 29 388) := fun k hk =>
    (hp_ne67 _ (by
      rw [corrCheckCode_length] at hk
      pm_omega)).symm.trans (hP29 k hk)
  by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
  · obtain ⟨c_end, hExec, hpcEnd, _, _, _, _, _⟩ :=
      handleProg_run_refuse (spec := Prim + SessG ℓ) (maxTime := M.stepBudget) M hB
        hP0_probe hP29_probe ((hp_ne67 388 (by decide)).symm.trans hp388)
        snap hLoop gq hqFit hRef c₀ hLoad (by
          unfold RefuseParams.stepBudget
          pm_omega)
    exact hStepProbe M.stepBudget c₀ c_end [false] hExec (Or.inl hpcEnd)
  · obtain ⟨c_q, hsPre, hPre⟩ :=
      handleProg_run_preQuery (Prim := Prim) M hB hP0_probe hP29_probe
        (fun k hk => by
          have hkL : k < (forwardAndExtractCode M 41).length := by
            rw [forwardAndExtractCode_length]
            pm_omega
          rw [← hp_ne67 (41 + k) (by pm_omega), List.getElem?_eq_getElem hkL]
          exact hP41 k hkL)
        snap hLoop gq hqFit (Bool.eq_false_iff.2 hRef) c₀ hLoad
    have hNW1 : wordsFor M.w (1 + M.n) ≤ M.n + 1 :=
      le_trans (wordsFor_le_self M.w (1 + M.n)) (by pm_omega)
    have hTimePreQ := hPre.timePre
    have hBudgetPre : 23 * M.n + 60 ≤ M.stepBudget := by
      unfold RefuseParams.stepBudget
      pm_omega
    have hsH := exec_halt (spec := Prim + SessG ℓ) (w := M.w) (maxTime := M.stepBudget)
      (p := p_probe) (ptr := regP1) (len := regL1) c_q (hPre.pc ▸ hp67_probe) hPre.fitQ (by pm_omega)
    rw [hPre.unpQ] at hsH
    exact hStepProbe M.stepBudget c₀ _ _ (hsPre.trans hsH)
      (Or.inr ⟨hPre.pc, by
        dsimp only
        rw [hPre.l1]
        pm_omega, rfl⟩)

end HandlePhase

/-! ## §5. Complete `refuseCorrB0Transducer`, `descBits` bound, and `evalKernel` equivalence -/

section TransducerEquiv

/-- Standalone DSL-free native `OracleRAMTransducer` implementing `RefuseB0.refuseCorrB0`. -/
@[expose] def refuseCorrB0Transducer (M : RefuseParams) : OracleRAMTransducer where
  r := rRefuse
  initP := initProg M
  handleP := handleProg M
  finishP := finProg M
  tInit := 16
  tStep := M.stepBudget
  tFin := 16
  tStepK := []

private def instrImm {r : ℕ} : RAMInstr r → ℕ
  | .const _ v => v
  | .jump t => t
  | .branch _ t => t
  | .macro m _ _ _ _ => m
  | _ => 0

private theorem sum_ramInstrBits_le_500 :
    ∀ (ps : RAMProgram rRefuse),
      (∀ ins ∈ ps, instrImm ins < 2 ^ 192) →
      (ps.map ramInstrBits).sum ≤ 500 * ps.length
  | [], _ => by simp
  | ins :: rest, h => by
      have hReg : ∀ rg : Fin rRefuse, natFieldBits rg.val ≤ 12 := fun rg =>
        natFieldBits_le_of_lt_pow (k := 5) (lt_trans rg.isLt (by decide))
      have hImmB : natFieldBits (instrImm ins) ≤ 386 :=
        natFieldBits_le_of_lt_pow (k := 192) (h ins List.mem_cons_self)
      have hHead : ramInstrBits ins ≤ 500 := by
        cases ins with
        | const d _ =>
            have := hReg d
            dsimp [instrImm, ramInstrBits] at hImmB ⊢
            pm_omega
        | copy d s | load d s | store d s | rand d s | halt d s =>
            have := hReg d
            have := hReg s
            dsimp [ramInstrBits]
            pm_omega
        | bin _ d i j =>
            have := hReg d
            have := hReg i
            have := hReg j
            dsimp [ramInstrBits]
            pm_omega
        | jump _ =>
            dsimp [instrImm, ramInstrBits] at hImmB ⊢
            pm_omega
        | branch cnd _ =>
            cases cnd with
            | eq i j | lt i j =>
                have := hReg i
                have := hReg j
                dsimp [instrImm, ramInstrBits] at hImmB ⊢
                pm_omega
        | query p l o n | «macro» _ p l o n =>
            have := hReg p
            have := hReg l
            have := hReg o
            have := hReg n
            dsimp [instrImm, ramInstrBits] at hImmB ⊢
            pm_omega
      have hTail := sum_ramInstrBits_le_500 rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      pm_omega

theorem refuseCorrB0Transducer_descBits_lt {bankSize : ℕ} (M : RefuseParams)
    (hB : M.BoundsOK bankSize) :
    (refuseCorrB0Transducer M).descBits < 2 ^ 20 := by
  have hwLe := hB.w_le
  have hPowLe : 2 ^ M.w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hwLe
  have hTop192 : M.memTop < 2 ^ 192 := lt_of_lt_of_le hB.memTop_fits hPowLe
  have hBits192 : 1 + M.n + M.nAns + M.ctCap + 16 < 2 ^ 192 := lt_of_lt_of_le hB.bits_fit hPowLe
  have hSubTop : M.qBufBase < M.memTop ∧ M.pairBufBase < M.memTop ∧ M.outBufBase < M.memTop ∧
      M.scratchCBase < M.memTop ∧ M.transBase < M.memTop ∧ M.arenaBase < M.memTop := by
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase
      RefuseParams.qBufBase RefuseParams.inEnd
    pm_omega
  have hS1 := sum_ramInstrBits_le_500 (initProg M) (by
    simp only [initProg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, instrImm]
    repeat' apply And.intro
    all_goals pm_omega)
  have hS3 := sum_ramInstrBits_le_500 (finProg M) (by
    simp only [finProg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, instrImm]
    repeat' apply And.intro
    all_goals pm_omega)
  have hS2 := sum_ramInstrBits_le_500 (handleProg M) (by
    simp only [handleProg, parseTagCode, corrCheckCode, forwardAndExtractCode, streamAppendCode,
      bitSlicePackCode, onSendCode, onSendPreA, onSendPreB, onSendSuf, deliverLookupCode,
      wordsEqCode, onAcceptSubCode, injectParseCode, rdBoundedNatCode, rdBitCode,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and,
      forall_eq, instrImm]
    repeat' apply And.intro
    all_goals pm_omega)
  rw [initProg_length] at hS1
  rw [handleProg_length] at hS2
  rw [finProg_length] at hS3
  have hR : natFieldBits rRefuse ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  have hL1 : natFieldBits 10 ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  have hL2 : natFieldBits 389 ≤ 20 := natFieldBits_le_of_lt_pow (k := 9) (by decide)
  have hL3 : natFieldBits 6 ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  unfold OracleRAMTransducer.descBits refuseCorrB0Transducer ramProgramBits
  dsimp only
  rw [initProg_length, handleProg_length, finProg_length]
  pm_omega

/-- Lift a `SessG ℓ` adversary computation into `unifSpec + (Prim + SessG ℓ)` by routing game
queries into `.inr (.inr ·)`. -/
@[expose] def liftSessToPrim {ιP : Type} (Prim : OracleSpec ιP) (ℓ : ℕ) :
    QueryImpl (unifSpec + SessG ℓ) (OracleComp (unifSpec + (Prim + SessG ℓ))) where
  toFun
  | .inl u => (OracleSpec.query (spec := unifSpec + (Prim + SessG ℓ)) (.inl u) :
      OracleComp (unifSpec + (Prim + SessG ℓ)) (unifSpec.Range u))
  | .inr gq => (OracleSpec.query (spec := unifSpec + (Prim + SessG ℓ)) (.inr (.inr gq)) :
      OracleComp (unifSpec + (Prim + SessG ℓ)) ((SessG ℓ).Range gq))

/-- Honest-answer side condition on `Prim + SessG ℓ` for `refuseCorrB0Transducer M`. -/
@[expose] def refuseHonestOnly {ιP : Type} (Prim : OracleSpec ιP) {ℓ : ℕ} (M : RefuseParams) :
    (q : (Prim + SessG ℓ).Domain) → (Prim + SessG ℓ).Range q → Prop
  | .inl _, _ => True
  | .inr gq, ans => SessHonestAns M.ctCap M.w gq ans

private theorem evalRAMPhase_eq_ramExec_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w fuel : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs =
      (ramExec (spec := W) w p fuel c₀ >>= fun o =>
        match o with
        | some (out, c) => pure (out, ⟨c.data, c.touched⟩)
        | none => pure ([], RAMSnapshot.empty r)) := by
  unfold evalRAMPhase
  rw [ramRunPhase_eq_ramExec, hLoad]
  rfl

theorem runRAMHandleLoop_eq_refuseCorrB0 {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) :
    let ansB := ansBudgetSum bPrim (fun _ => M.nAns)
    let honestW' := fun (q : (Prim + SessG ℓ).Domain) a =>
      refuseHonestOnly Prim M q a ∧ ShortAnsAt (Prim + SessG ℓ) ansB q a
    ∀ (oa : OracleComp (unifSpec + SessG ℓ) Bool) (qRem : ℕ),
      MakesAtMostQueries oa qRem →
      AllGameQueriesFit M.n oa →
      ∀ (es : List TransRec) (rs : RefuseState Bytes) (snap : RAMSnapshot rRefuse)
        (K : Bool → RAMSnapshot rRefuse →
          OracleComp (unifSpec + specHonest (Prim + SessG ℓ) honestW') Bool)
        (g : Bool → OracleComp (unifSpec + specHonest (Prim + SessG ℓ) honestW') Bool),
        HonestInv M bankSize qRem es rs snap →
        (∀ b es' rs' snap', HonestInv M bankSize 0 es' rs' snap' ∨
            (∃ q', HonestInv M bankSize q' es' rs' snap') →
          K b snap' = g b) →
        (simulateQ (restrictHonest honestW')
          (runRAMHandleLoop (W_chal := Prim + SessG ℓ) M.w RAMMacros.none (handleProg M)
            (fun _ => M.stepBudget) (gameOf (SessG ℓ)) (nativeWire false) oa qRem snap) >>=
          fun bs => K bs.1 bs.2) =
        (simulateQ (restrictHonest honestW')
          (simulateQ (liftSessToPrim Prim ℓ)
            ((simulateQ refuseCorrB0Impl oa).run rs)) >>=
          fun br => g br.1) := by
  intro ansB honestW' oa
  have hInrRun : ∀ (gq : (SessG ℓ).Domain) (rs : RefuseState Bytes),
      ((refuseCorrB0Impl (St := GhostState Bytes) (Msg := Plain ℓ) (Coins := BitVec 512)
          (C := Bytes) (.inr gq)).run rs) =
        if shouldRefuseCorr (rs.epoch .A) (rs.epoch .B) gq then
          match gq with
          | .inr _ => pure (none, rs)
          | .inl q' =>
              (OracleSpec.query (spec := unifSpec + SessG ℓ) (.inr (.inl q')) :
                OracleComp (unifSpec + SessG ℓ) ((SessG ℓ).Range (.inl q'))) >>=
                fun res => pure (res, refuseStepState (.inl q') res rs)
        else
          (OracleSpec.query (spec := unifSpec + SessG ℓ) (.inr gq) :
            OracleComp (unifSpec + SessG ℓ) ((SessG ℓ).Range gq)) >>=
            fun res => pure (res, refuseStepState gq res rs) := fun gq rs => by
    have hLift : ∀ {α : Type} (mx : OracleComp (unifSpec + SessG ℓ) α),
        (StateT.lift mx).run rs = mx >>= fun a => pure (a, rs) := fun _ => rfl
    rcases gq with gqL | P
    · rcases gqL with ((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩
      all_goals
        simp only [refuseCorrB0Impl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
          shouldRefuseCorr, Bool.false_eq_true, ↓reduceIte]
        dsimp only [refuseTransmit, refuseChall, refuseDeliver, refuseInject,
          transmitQuery, challQuery, deliverQuery, injectQuery]
        simp only [StateT.run_bind, hLift, bind_assoc, pure_bind]
        refine bind_congr fun res => ?_
        rcases res with _ | r
        · rfl
        · cases r
          all_goals rfl
    · change (refuseCorr P).run rs = _
      unfold refuseCorr corrQuery shouldRefuseCorr
      cases P with
      | A => simp [refuseStepState]
      | B =>
          simp only [StateT.run_bind, StateT.run_get, pure_bind, beq_self_eq_true, Bool.true_and]
          by_cases hC : ((rs.epoch .B == 0) || decide (rs.epoch .A < 10)) = true
          · simp [hC]
          · simp [hC, refuseStepState]
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro qRem _ _ es rs snap K g hHon hKg
      simp only [runRAMHandleLoop, OracleComp.construct_pure, simulateQ_pure, StateT.run_pure,
        pure_bind]
      exact hKg b es rs snap (Or.inr ⟨qRem, hHon⟩)
  | query_bind t mx ih =>
      intro qRem hQB hFit es rs snap K g hHon hKg
      rcases t with u | gq
      · simp only [MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hQB
        simp only [runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [StateT.run_bind]
        change _ = simulateQ (restrictHonest honestW') (simulateQ (liftSessToPrim Prim ℓ)
          (((OracleSpec.query (spec := unifSpec + SessG ℓ) (.inl u) :
            OracleComp (unifSpec + SessG ℓ) (unifSpec.Range u)) >>= fun v => pure (v, rs)) >>= _)) >>= _
        simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, id_map, liftSessToPrim, restrictHonest]
        exact bind_congr fun v => ih v qRem (by simpa [MakesAtMostQueries] using hQB.2 v)
          (hFit v) es rs snap K g hHon hKg
      · simp only [MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hQB
        have hqPos : 0 < qRem := hQB.1.resolve_left (by simp)
        obtain ⟨qRem', rfl⟩ : ∃ qRem', qRem = qRem' + 1 := ⟨qRem - 1, by pm_omega⟩
        have hQB' : ∀ ans, MakesAtMostQueries (mx ans) qRem' :=
          fun ans => by simpa [MakesAtMostQueries] using hQB.2 ans
        obtain ⟨hqFit, hFit'⟩ :
            (BitCodec.encode gq).length ≤ M.n ∧ ∀ ans, AllGameQueriesFit M.n (mx ans) := hFit
        obtain ⟨hLoad, _, _, _⟩ := ramLoad_gq_eq M hB snap hHon.toLoopInv gq hqFit
        simp only [runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [StateT.run_bind, hInrRun]
        have hEpEq : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq =
            shouldRefuseCorr (rs.epoch .A) (rs.epoch .B) gq := by
          rw [hHon.epA_eq, hHon.epB_eq]
        by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
        · have hRefRS : shouldRefuseCorr (rs.epoch .A) (rs.epoch .B) gq = true :=
            hEpEq ▸ hRef
          rcases gq with _ | P
          · simp [shouldRefuseCorr] at hRef
          · obtain ⟨c_end, hExec, _, _, _, _, _, hHonStep⟩ :=
              handleProg_refuse_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget)
                M hB snap hHon.toLoopInv (.inr P) hqFit hRef _ hLoad (by
                  unfold RefuseParams.stepBudget
                  pm_omega)
            have hPhase : evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none
                (handleProg M) M.stepBudget snap ((gameOf (SessG ℓ)).encQ (.inr P)) =
                pure ([false], ⟨c_end.data, c_end.touched⟩) := by
              rw [show (gameOf (SessG ℓ)).encQ (.inr P) = BitCodec.encode (.inr P : (SessG ℓ).Domain) from rfl,
                evalRAMPhase_eq_ramExec_bind hLoad, hExec, pure_bind]
            rw [hPhase, hRefRS]
            simp only [↓reduceIte, pure_bind, simulateQ_pure,
              decR_gameOf_sessG_corr_false]
            exact ih none qRem' (hQB' none) (hFit' none) es rs ⟨c_end.data, c_end.touched⟩ K g
              (hHonStep es rs hHon) hKg
        · have hPass := Bool.eq_false_iff.2 hRef
          have hPassRS : shouldRefuseCorr (rs.epoch .A) (rs.epoch .B) gq = false :=
            hEpEq ▸ hPass
          obtain ⟨f_end, hSimAns, hPost⟩ :=
            handleProg_pass_exec (bPrim := bPrim) M hB snap hHon.toLoopInv gq hqFit hPass _ hLoad
          have hPhaseH : simulateQ (restrictHonest honestW')
              (evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (handleProg M)
                M.stepBudget snap ((gameOf (SessG ℓ)).encQ gq)) =
              ((OracleSpec.query (spec := unifSpec + specHonest (Prim + SessG ℓ) honestW')
                  (.inr (.inr gq)) :
                  OracleComp (unifSpec + specHonest (Prim + SessG ℓ) honestW')
                    { a : (SessG ℓ).Range gq // honestW' (.inr gq) a }) >>= fun s =>
                pure (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) s.1,
                  ⟨(f_end ⟨s.1, s.2.2⟩).data, (f_end ⟨s.1, s.2.2⟩).touched⟩)) := by
            rw [show (gameOf (SessG ℓ)).encQ gq = BitCodec.encode gq from rfl,
              ← simulateQ_narrowHonest ansB (refuseHonestOnly Prim M),
              evalRAMPhase_eq_ramExec_bind hLoad, simulateQ_bind, hSimAns, bind_assoc,
              simulateQ_bind]
            simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
              narrowHonest, bind_map_left]
            refine bind_congr fun s => ?_
            simp
          rw [hPhaseH, hPassRS]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, simulateQ_bind, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, id_map, liftSessToPrim, restrictHonest,
            bind_map_left, pure_bind]
          refine bind_congr fun s => ?_
          rw [decR_gameOf_sessG_encode]
          obtain ⟨es', hHon'⟩ := (hPost ⟨s.1, s.2.2⟩).2.2.2.2 es rs hHon s.2.1
          exact ih s.1 qRem' (hQB' s.1) (hFit' s.1) es' (refuseStepState gq s.1 rs)
            ⟨(f_end ⟨s.1, s.2.2⟩).data, (f_end ⟨s.1, s.2.2⟩).touched⟩ K g hHon' hKg

/-- **Main observational equivalence of `refuseCorrB0Transducer`:**
along all execution paths whose `(Prim + SessG ℓ)` answers satisfy `SessHonestAns M.ctCap M.w` and
`ShortAnsAt … (ansBudgetSum bPrim (fun _ => M.nAns))`, running `refuseCorrB0Transducer M` on any
`oa` with `MakesAtMostQueries oa M.q` and `AllGameQueriesFit M.n oa` produces the exact same
computation tree as `simulateQ (liftSessToPrim Prim ℓ) (refuseCorrB0 oa)`. -/
theorem evalKernel_eq_lift_refuseCorrB0 {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (oa : OracleComp (unifSpec + SessG ℓ) Bool)
    (hQB : MakesAtMostQueries oa M.q)
    (hFit : AllGameQueriesFit M.n oa) :
    let ansB := ansBudgetSum bPrim (fun _ => M.nAns)
    let honestW' := fun (q : (Prim + SessG ℓ).Domain) a =>
      refuseHonestOnly Prim M q a ∧ ShortAnsAt (Prim + SessG ℓ) ansB q a
    simulateQ (restrictHonest honestW')
      ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none (refuseWire Prim ℓ)
        (fun _ => oa) () M.q) =
    simulateQ (restrictHonest honestW')
      (simulateQ (liftSessToPrim Prim ℓ) (refuseCorrB0 oa)) := by
  intro ansB honestW'
  obtain ⟨_, c_init, hLoad0, hExec0, _, _, hHon0⟩ :=
    initProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB (by decide)
  have hInitPhase : evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (initProg M) 16
      (RAMSnapshot.empty rRefuse) ((refuseWire Prim ℓ).cIn.encode ()) =
      pure ([], ⟨c_init.data, c_init.touched⟩) := by
    rw [show (refuseWire Prim ℓ).cIn.encode () = BitCodec.encode () from rfl,
      evalRAMPhase_eq_ramExec_bind hLoad0, hExec0, pure_bind]
  unfold OracleRAMTransducer.evalKernel refuseCorrB0Transducer refuseCorrB0
  dsimp only [stepFuel]
  change simulateQ (restrictHonest honestW')
      (evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (initProg M) 16
        (RAMSnapshot.empty rRefuse) ((refuseWire Prim ℓ).cIn.encode ()) >>= fun p₀ =>
        runRAMHandleLoop (W_chal := Prim + SessG ℓ) M.w RAMMacros.none (handleProg M)
          (fun _ => M.stepBudget) (gameOf (SessG ℓ)) (nativeWire false) oa M.q p₀.2 >>= fun bs =>
        evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (finProg M) 16 bs.2
          ((refuseWire Prim ℓ).cAOut.encode bs.1) >>= fun outP =>
        pure ((refuseWire Prim ℓ).cOut.decodeOut outP.1)) =
    simulateQ (restrictHonest honestW')
      (simulateQ (liftSessToPrim Prim ℓ) (Prod.fst <$> (simulateQ refuseCorrB0Impl oa).run {}))
  rw [hInitPhase, pure_bind, simulateQ_bind, map_eq_bind_pure_comp,
    simulateQ_bind, simulateQ_bind]
  dsimp only [Function.comp_apply]
  simp only [simulateQ_pure]
  refine runRAMHandleLoop_eq_refuseCorrB0 (Prim := Prim) (bPrim := bPrim) M hB oa M.q hQB hFit []
    {} ⟨c_init.data, c_init.touched⟩
    (fun b snap' =>
      simulateQ (restrictHonest honestW')
        (evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (finProg M) 16 snap'
            ((refuseWire Prim ℓ).cAOut.encode b) >>= fun outP =>
          pure ((refuseWire Prim ℓ).cOut.decodeOut outP.1)))
    (fun b => pure b) hHon0 fun b _ _ snap' hH => ?_
  have ⟨qRem', hLp⟩ : ∃ qRem', LoopInv M bankSize qRem' snap' :=
    hH.elim (fun h0 => ⟨0, h0.toLoopInv⟩) (fun ⟨q', hq'⟩ => ⟨q', hq'.toLoopInv⟩)
  obtain ⟨_, c_f1, hLoadF, hExecF, _, _, _⟩ :=
    finProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB snap' hLp b (by decide)
  have hFinPhase : evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (finProg M) 16
      snap' ((refuseWire Prim ℓ).cAOut.encode b) = pure ([b], ⟨c_f1.data, c_f1.touched⟩) := by
    rw [show (refuseWire Prim ℓ).cAOut.encode b = BitCodec.encode b from rfl,
      evalRAMPhase_eq_ramExec_bind hLoadF, hExecF, pure_bind]
  rw [hFinPhase, pure_bind, simulateQ_pure]
  cases b
  all_goals rfl

/-- Pure evaluation shape of `initProg M` (`0` queries). -/
theorem initProg_eval_pure {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize) :
    ∃ snap₀ : RAMSnapshot rRefuse,
      evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (initProg M) 16
        (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) = pure ([], snap₀) := by
  obtain ⟨_, c_init, hLoad0, hExec0, _, _, _⟩ :=
    initProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB (by decide)
  exact ⟨⟨c_init.data, c_init.touched⟩,
    by rw [evalRAMPhase_eq_ramExec_bind hLoad0, hExec0, pure_bind]⟩

/-- Pure evaluation shape of `finProg M` (`0` queries). -/
theorem finProg_eval_pure {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} (M : RefuseParams) (hB : M.BoundsOK bankSize)
    (snap : RAMSnapshot rRefuse) (hLp : LoopInv M bankSize qRem snap) (b : Bool) :
    ∃ snap₁ : RAMSnapshot rRefuse,
      evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (finProg M) 16
        snap [b] = pure ([b], snap₁) :=
  let ⟨_, c_f1, hLoadF, hExecF, _, _, _⟩ :=
    finProg_exec (spec := Prim + SessG ℓ) (maxTime := 16) M hB snap hLp b (by decide)
  ⟨⟨c_f1.data, c_f1.touched⟩, by
    change evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (finProg M) 16 snap
      (BitCodec.encode b) = _
    rw [evalRAMPhase_eq_ramExec_bind hLoadF, hExecF, pure_bind]⟩

/-- Full `Step1Spec`-ready halting + answer-round-trip + `restrictAnsAt` evaluation shape for
`handleProg M`. -/
theorem handleProg_haltsStep_and_eval {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ bankSize qRem : ℕ} {bPrim : Prim.Domain → ℕ}
    (M : RefuseParams) (hB : M.BoundsOK bankSize) (hNE : ShortAnsNonemptyAt Prim bPrim)
    (snap : RAMSnapshot rRefuse) (hLoop : LoopInv M bankSize (qRem + 1) snap)
    (gq : (SessG ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n) :
    let ansB := ansBudgetSum bPrim (fun _ => M.nAns)
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) M.w (handleProg M) M.stepBudget 1 bankSize
      ansB (fun s => ∀ a ∈ s, a < bankSize)
      (fun outBits σ =>
        outBits.length ≤ M.nAns ∧
        BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ : Σ q', (SessG ℓ).Range q') =
          BitCodec.encode gq ++ outBits ∧
        LoopInv M bankSize qRem σ)
      snap (BitCodec.encode gq) ∧
    ((∃ snap',
        simulateQ (restrictAnsAt (spec := Prim + SessG ℓ) ansB)
          (evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (handleProg M) M.stepBudget
            snap (BitCodec.encode gq)) = pure ([false], snap')) ∨
     (∃ k_end : { a : (Prim + SessG ℓ).Range (.inr gq) //
          ShortAnsAt (Prim + SessG ℓ) ansB (.inr gq) a } → List Bool × RAMSnapshot rRefuse,
        simulateQ (restrictAnsAt (spec := Prim + SessG ℓ) ansB)
          (evalRAMPhase (spec := Prim + SessG ℓ) M.w RAMMacros.none (handleProg M) M.stepBudget
            snap (BitCodec.encode gq)) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + SessG ℓ) ansB)
            (.inr (.inr gq)) :
            OracleComp (unifSpec + specAnsAt (Prim + SessG ℓ) ansB) _) >>=
          fun sub => pure (k_end sub)))) := by
  intro ansB
  obtain ⟨hLoad, _, _, _⟩ := ramLoad_gq_eq M hB snap hLoop gq hqFit
  refine ⟨handleProg_haltsStep_core M hB hNE snap hLoop gq hqFit
    (fun _ hLp => ⟨hB.nAns_pos, by
      rcases gq with (((_ | _) | _) | _) | _
      all_goals rfl, hLp⟩)
    (fun a _ hShort hLp => by
      have hInrSig := encode_prim_sessG_inr (Prim := Prim) gq a
      injection hInrSig with _ hTail
      exact ⟨shortAns_inr_sessG_len hShort, by
        rw [decR_gameOf_sessG_encode]
        exact hTail, hLp⟩), ?_⟩
  by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
  · obtain ⟨c_end, hExec, _, _, _, _, _, _⟩ :=
      handleProg_refuse_exec (spec := Prim + SessG ℓ) (maxTime := M.stepBudget)
        M hB snap hLoop gq hqFit hRef _ hLoad (by
          unfold RefuseParams.stepBudget
          pm_omega)
    exact Or.inl ⟨⟨c_end.data, c_end.touched⟩, by
      rw [evalRAMPhase_eq_ramExec_bind hLoad, hExec, pure_bind, simulateQ_pure]⟩
  · obtain ⟨f_end, hSim, _⟩ :=
      handleProg_pass_exec (bPrim := bPrim) M hB snap hLoop gq hqFit (Bool.eq_false_iff.2 hRef) _ hLoad
    exact Or.inr ⟨fun sub =>
      (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) sub.1,
        ⟨(f_end sub).data, (f_end sub).touched⟩), by
      rw [evalRAMPhase_eq_ramExec_bind hLoad, simulateQ_bind, hSim, bind_assoc]
      exact bind_congr fun sub => by simp⟩

end TransducerEquiv

end Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile
