/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AllGameQueriesShortWhere appears in exported equivalence theorems
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec, sessSlotAnsCap, sessQueryMaxSlot, sessQueryMaxWire, sessSlotQPred, sessPhaseTimeSlot appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import red1Bits and red1Len appear in exported static-cap theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile

/-!
# Standalone Native Word-RAM Compiler for `prependIdsSlot` (`PrependIdsSlotCompile`)

**Not trusted** (`0` `ReductionDsl` imports). Compiles the multi-slot identity-key prepending
wrapper `LibsignalInst.prependIdsSlot` directly to a 117-instruction, macro-free
(`RAMMacros.none`), zero-primitive-query `OracleRAMTransducer` from `SlotG Pt ℓ` to
`MultiSlotWireGA Pt ℓ`:

* **Codec alignment:** For every `gq : (SlotG Pt ℓ).Domain` and `ids : IdentityKey × IdentityKey`,
  `BitCodec.encode (prependIdsSlotQ ids gq) = BitCodec.encode gq ++ BitCodec.encode ids`
  uniformly across both `.inl` (encrypt) and `.inr` (decrypt) arms — zero tag branching!
* **Phases (`r = 14`, `117` total instructions, `0` prim queries, `1` game query per `handleP`):**
  - `initProg` (`30` instrs): copies the 512-bit `(idA, idB)` pair from input `mem[1..]` to
    `M.idsBase` via `streamAppendCode`, halts with `[]` (`paMode = .unitAIn`).
  - `handleProg` (`84` instrs): writes the outer `.inr` tag bit `true` at `M.outBase`, appends
    `BitCodec.encode gq` and `BitCodec.encode ids` via `streamAppendCode`, issues a single
    `.query` into `M.ansBase`, slices out the `BitCodec.encode ans` suffix via `bitSlicePackCode`
    into `M.retBase`, and halts.
  - `finProg` (`3` instrs): echoes the 1-bit adversary output `[b]`.
* **Exports:**
  - `lawful_multiSlotWireGA_domain`, `shortAnsNonemptyAt_multiSlotWireGA`,
    `sigmaAppend_multiSlotWireGA`, `multiSlotWireAnsBudget_le_maxWire`.
  - `prependIdsSlotTransducer_len_eq` (`= 117 ≤ 405`), `prependIdsSlotTransducer_bits_lt`
    (`< 1048576`), `prependIdsSlotTransducer_relocTight_le` (`≤ 1000000`).
  - `prependIdsSlot_sessAdv1Spec`: unconditional `SessAdv1Spec` at depth `6` (`N6T → N7MultiWire`).
  - `runAdv_prependIdsSlot_eqOnAnsAt`: exact `eqOnAnsAt (multiSlotWireAnsBudget ℓ)` equivalence
    with `LibsignalInst.prependIdsSlot (idA, idB)`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  prependIdsSlot)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E.Abstract (MultiSlotWireGA multiSlotWireAnsBudget sessionCostSum
  sessionIOBound sessionTimeH)
open CryptoVerification.E2E.RAM (SessPrimArgs SlotG advWire gameOf runAdv)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMBinOp
  RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec WireCodec
  ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt evalRAMPhase linkOverhead natFieldBits natToBits
  nativeWire packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt runRAMHandleLoop
  specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_list
  lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_sum
  lawfulBitCodec_vector)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_option_none_len
  encode_prod_len encode_publicKey_len encode_unit_len)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_identityKey
  lawful_libsignalMsgPublicPart lawful_party)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere PhaseQSpec
  SplitQWithin StagePhaseQBound stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt StreamAppendRegs
  exec_bin exec_const exec_copy exec_load exec_store packBits_length packBits_nil
  ramRunHaltsAt_of_supportAnsAt streamAppendCode streamAppendCode_exec streamAppendCode_length
  supportAnsAt_subset_support unpackWords_congr unpackWords_length wordsFor_le_self wordsFor_mono
  writeWords_cons writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt natFieldBits_le_of_lt_pow ramExec
  ramExec_det_halt ramExec_step ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec sessAdv1Spec_hQOutSem_of_qGame_le
  sessPhaseTimeSlot sessQueryMaxSlot sessQueryMaxWire sessSendMaxSlot sessSlotAnsCap sessSlotQPred
  slotQueryFit)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (BitSliceRegs bitSlicePackCode
  bitSlicePackCode_exec bitSlicePackCode_length)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (red1Bits red1Len)

namespace Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile

/-! ## §1. `MultiSlotWireGA` Codec Laws, `prependIdsSlotQ`, & Budget Inequalities -/

/-- Query-level counterpart of `prependIdsSlot`: appends `ids` to a `SlotG` query. -/
@[expose] def prependIdsSlotQ {Pt : Type} {ℓ : ℕ} (ids : IdentityKey × IdentityKey) :
    (SlotG Pt ℓ).Domain → (MultiSlotWireGA Pt ℓ).Domain
  | .inl qEnc => .inl (qEnc, ids)
  | .inr qDec => .inr (qDec, ids)

theorem encode_identityKey_len (id : IdentityKey) : (BitCodec.encode id).length = 256 :=
  encode_publicKey_len id.publicKey

theorem encode_ids_len (ids : IdentityKey × IdentityKey) : (BitCodec.encode ids).length = 512 := by
  rw [encode_prod_len, encode_identityKey_len, encode_identityKey_len]

theorem encode_idsUnit_eq (ids : IdentityKey × IdentityKey) :
    BitCodec.encode (ids, ()) = BitCodec.encode ids := by
  change BitCodec.encode ids ++ [] = BitCodec.encode ids
  exact List.append_nil _

theorem encode_idsUnit_len (x : (IdentityKey × IdentityKey) × Unit) :
    (BitCodec.encode x).length = 512 := by
  rw [encode_prod_len, encode_ids_len, encode_unit_len]

/-- Uniform wire-format alignment: appending `ids` to any `SlotG` query simply concatenates
`BitCodec.encode ids` to `BitCodec.encode gq`, with zero tag branching. -/
theorem encode_prependIdsSlotQ {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (ids : IdentityKey × IdentityKey) (gq : (SlotG Pt ℓ).Domain) :
    BitCodec.encode (prependIdsSlotQ ids gq) = BitCodec.encode gq ++ BitCodec.encode ids := by
  rcases gq with qEnc | qDec <;> rfl

/-- Answer-type identity transport between `MultiSlotWireGA` at `prependIdsSlotQ ids gq` and
`SlotG` at `gq`. -/
@[expose] def multiWireToSlotAns {Pt : Type} {ℓ : ℕ} {ids : IdentityKey × IdentityKey} :
    ∀ {gq : (SlotG Pt ℓ).Domain},
      (MultiSlotWireGA Pt ℓ).Range (prependIdsSlotQ ids gq) → (SlotG Pt ℓ).Range gq
  | .inl _, a => a
  | .inr _, a => a

/-- Outer `(sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ)` sigma encoding of an `.inr` query/answer
pair equals `true :: (BitCodec.encode gq ++ BitCodec.encode ids) ++ encode ans`. -/
theorem encode_sigma_inr_prependIdsSlotQ {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (ids : IdentityKey × IdentityKey) (gq : (SlotG Pt ℓ).Domain)
    (a : (MultiSlotWireGA Pt ℓ).Range (prependIdsSlotQ ids gq)) :
    BitCodec.encode
        (⟨.inr (prependIdsSlotQ ids gq), a⟩ :
          Σ q' : (sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ).Domain,
            (sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ).Range q') =
      (true :: (BitCodec.encode gq ++ BitCodec.encode ids)) ++
        @BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq)
          (multiWireToSlotAns a) := by
  rcases gq with qEnc | qDec <;>
    (change true :: _ = _; simp [BitCodec.encode, prependIdsSlotQ, multiWireToSlotAns,
      List.append_assoc])

theorem encode_sigma_slotG {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (gq : (SlotG Pt ℓ).Domain) (a : (SlotG Pt ℓ).Range gq) :
    BitCodec.encode (⟨gq, a⟩ : Σ q' : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range q') =
      BitCodec.encode gq ++ @BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq) a := by
  rcases gq with qEnc | qDec <;>
    simp [BitCodec.encode]

theorem lawful_multiSlotWireGA_domain (Pt : Type) [BitCodec Pt] (ℓ : ℕ)
    (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (MultiSlotWireGA Pt ℓ).Domain := by
  have hHdr : LawfulBitCodec (Header Pt) :=
    lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_option hPt)
  have hAd : LawfulBitCodec (ℕ × (Header Pt × LibsignalMsgPublicPart)) :=
    lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_prod hHdr lawful_libsignalMsgPublicPart)
  have hPlain : LawfulBitCodec (Plain ℓ) :=
    lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)
  have hCt : LawfulBitCodec LibsignalCiphertextWithSalt32 :=
    lawfulBitCodec_prod
      (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_bitVec 8)) (lawfulBitCodec_bitVec 64))
      (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8))
  have hIds : LawfulBitCodec (IdentityKey × IdentityKey) :=
    lawfulBitCodec_prod lawful_identityKey lawful_identityKey
  exact lawfulBitCodec_sum
    (lawfulBitCodec_prod (lawfulBitCodec_prod hAd hPlain) hIds)
    (lawfulBitCodec_prod (lawfulBitCodec_prod hAd hCt) hIds)

theorem decR_gameOf_slotG_encode {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (gq : (SlotG Pt ℓ).Domain) (a : (SlotG Pt ℓ).Range gq) :
    (gameOf (SlotG Pt ℓ)).decR gq
      (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq) a) = a := by
  rcases gq with qEnc | qDec
  · have hLaw : LawfulBitCodec (Option LibsignalCiphertextWithSalt32) :=
      lawfulBitCodec_option (lawfulBitCodec_prod
        (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_bitVec 8)) (lawfulBitCodec_bitVec 64))
        (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8)))
    have h := hLaw a []
    rw [List.append_nil] at h
    unfold gameOf MainSecurity.nativeGameCodecR MainSecurity.nativeGameCodec nativeWire
      WireCodec.decodeOut
    dsimp only [OracleRangeCodec.codec]
    rw [h]
  · have hLaw : LawfulBitCodec (Option (Plain ℓ)) :=
      lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8))
    have h := hLaw a []
    rw [List.append_nil] at h
    unfold gameOf MainSecurity.nativeGameCodecR MainSecurity.nativeGameCodec nativeWire
      WireCodec.decodeOut
    dsimp only [OracleRangeCodec.codec]
    rw [h]

theorem sigmaAppend_multiSlotWireGA (Pt : Type) [BitCodec Pt] (ℓ : ℕ)
    (q : (MultiSlotWireGA Pt ℓ).Domain) (a : (MultiSlotWireGA Pt ℓ).Range q) :
    ∃ ab : List Bool,
      BitCodec.encode (⟨q, a⟩ : Σ q' : (MultiSlotWireGA Pt ℓ).Domain,
        (MultiSlotWireGA Pt ℓ).Range q') =
      BitCodec.encode q ++ ab := by
  rcases q with qEnc | qDec
  · exact ⟨BitCodec.encode (α := Option LibsignalCiphertextWithSalt32) a, rfl⟩
  · exact ⟨BitCodec.encode (α := Option (Plain ℓ)) a, rfl⟩

theorem shortAnsNonemptyAt_multiSlotWireGA (Pt : Type) [BitCodec Pt] (ℓ : ℕ) :
    ShortAnsNonemptyAt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) := by
  intro q
  rcases q with qEnc | qDec
  · refine ⟨(none : Option LibsignalCiphertextWithSalt32), ?_⟩
    change (false :: (BitCodec.encode qEnc ++ [false])).length ≤
      (false :: BitCodec.encode qEnc).length + ((false :: BitCodec.encode qEnc).length + 9 * ℓ + 2 ^ 18)
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · refine ⟨(none : Option (Plain ℓ)), ?_⟩
    change (true :: (BitCodec.encode qDec ++ [false])).length ≤
      (true :: BitCodec.encode qDec).length + (8 * ℓ + 1)
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

theorem multiSlotWireAnsBudget_le_maxWire {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    (gq : (MultiSlotWireGA Pt ℓ).Domain)
    (hq : (BitCodec.encode gq).length ≤ sessQueryMaxWire ℓ n_red) :
    multiSlotWireAnsBudget ℓ gq ≤ sessQueryMaxWire ℓ n_red + 9 * ℓ + 2 ^ 18 := by
  rcases gq with qEnc | qDec
  · dsimp only [multiSlotWireAnsBudget]; omega
  · dsimp only [multiSlotWireAnsBudget]; omega

theorem multiSlotWireAnsBudget_le_sessSlotAnsCap {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    (ids : IdentityKey × IdentityKey) {gq : (SlotG Pt ℓ).Domain}
    (hq : sessSlotQPred ℓ n_red gq) :
    multiSlotWireAnsBudget ℓ (prependIdsSlotQ ids gq) ≤ sessSlotAnsCap ℓ gq := by
  have hFit := hq.1
  rcases gq with qEnc | qDec
  · dsimp only [multiSlotWireAnsBudget, prependIdsSlotQ, sessSlotAnsCap]
    change (false :: (BitCodec.encode qEnc ++ BitCodec.encode ids)).length + 9 * ℓ + 2 ^ 18 ≤ _
    rw [List.length_cons, List.length_append, encode_ids_len]
    dsimp only [slotQueryFit, sessSendMaxSlot] at hFit
    change (false :: BitCodec.encode qEnc).length ≤ _ at hFit
    rw [List.length_cons] at hFit
    omega
  · dsimp only [multiSlotWireAnsBudget, prependIdsSlotQ, sessSlotAnsCap]
    omega

theorem multiSlotWireAnsBudget_le_48_23 {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    (ids : IdentityKey × IdentityKey) {gq : (SlotG Pt ℓ).Domain}
    (hq : sessSlotQPred ℓ n_red gq) :
    multiSlotWireAnsBudget ℓ (prependIdsSlotQ ids gq) ≤ 48 * ℓ + 2 ^ 23 := by
  have h1 := multiSlotWireAnsBudget_le_sessSlotAnsCap ids hq
  rcases gq with _ | _ <;> (dsimp only [sessSlotAnsCap] at h1; omega)

theorem shortAns_inr_multiSlotWire_len {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (ids : IdentityKey × IdentityKey) (gq : (SlotG Pt ℓ).Domain)
    (a : (MultiSlotWireGA Pt ℓ).Range (prependIdsSlotQ ids gq))
    (hS : ShortAnsAt (sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ)
      (ansBudgetSum bPrim (multiSlotWireAnsBudget ℓ)) (.inr (prependIdsSlotQ ids gq)) a) :
    (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq)
        (multiWireToSlotAns a)).length ≤
      multiSlotWireAnsBudget ℓ (prependIdsSlotQ ids gq) := by
  unfold ShortAnsAt ansBudgetSum at hS
  rw [encode_sigma_inr_prependIdsSlotQ ids gq a] at hS
  have hDom : (BitCodec.encode (.inr (prependIdsSlotQ ids gq) :
      (sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ).Domain)).length =
      (true :: (BitCodec.encode gq ++ BitCodec.encode ids)).length := by
    change (true :: BitCodec.encode (prependIdsSlotQ ids gq)).length = _
    rw [encode_prependIdsSlotQ]
  rw [hDom, List.length_append] at hS
  dsimp only at hS
  omega

/-! ## §2. Parameters, Memory Layout, Registers, and Programs (`117` instructions total) -/

/-- Register count (`6 ≤ 14 ≤ 256`). -/
@[expose] def rPrepend : ℕ := 14

abbrev rZero : Fin rPrepend := ⟨0, by decide⟩
abbrev rOne : Fin rPrepend := ⟨1, by decide⟩
abbrev rW : Fin rPrepend := ⟨2, by decide⟩
abbrev rSrcBase : Fin rPrepend := ⟨3, by decide⟩
abbrev rSrcLen : Fin rPrepend := ⟨4, by decide⟩
abbrev rDstBase : Fin rPrepend := ⟨5, by decide⟩
abbrev rSrcOff : Fin rPrepend := ⟨6, by decide⟩
abbrev rAnsBase : Fin rPrepend := ⟨7, by decide⟩
abbrev rAnsLen : Fin rPrepend := ⟨8, by decide⟩
abbrev rDstLen : Fin rPrepend := ⟨9, by decide⟩
abbrev rIdx : Fin rPrepend := ⟨10, by decide⟩
abbrev rT1 : Fin rPrepend := ⟨11, by decide⟩
abbrev rT2 : Fin rPrepend := ⟨12, by decide⟩
abbrev rT3 : Fin rPrepend := ⟨13, by decide⟩

private theorem prepend_streamAppendRegs :
    StreamAppendRegs rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 :=
  ⟨by decide, by decide⟩

private theorem prepend_bitSliceRegs :
    BitSliceRegs rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 :=
  ⟨by decide, by decide⟩

/-- Memory layout & fuel parameters for `prependIdsSlotTransducer`. -/
structure PrependIdsParams where
  ℓ : ℕ
  w : ℕ
  n_in : ℕ
  tStep : ℕ

/-- Concrete parameters at Session wire bound `n_red`. -/
@[expose] def prependIdsSlotParams (ℓ w n_red : ℕ) : PrependIdsParams where
  ℓ := ℓ
  w := w
  n_in := sessQueryMaxSlot ℓ n_red
  tStep := 24 * (sessQueryMaxSlot ℓ n_red + (48 * ℓ + 2 ^ 23)) + 2 ^ 15

@[expose] def PrependIdsParams.maxAns (M : PrependIdsParams) : ℕ := 48 * M.ℓ + 2 ^ 23
@[expose] def PrependIdsParams.inEnd (M : PrependIdsParams) : ℕ := 1 + wordsFor M.w M.n_in + 2
@[expose] def PrependIdsParams.idsBase (M : PrependIdsParams) : ℕ := M.inEnd
@[expose] def PrependIdsParams.outBase (M : PrependIdsParams) : ℕ := M.idsBase + wordsFor M.w 512 + 2
@[expose] def PrependIdsParams.ansBase (M : PrependIdsParams) : ℕ :=
  M.outBase + wordsFor M.w (M.n_in + 513) + 2
@[expose] def PrependIdsParams.retBase (M : PrependIdsParams) : ℕ :=
  M.ansBase + wordsFor M.w (M.n_in + 513 + M.maxAns) + 2
@[expose] def PrependIdsParams.memEnd (M : PrependIdsParams) : ℕ :=
  M.retBase + wordsFor M.w M.maxAns

/-- Sufficient side conditions for `prependIdsSlotTransducer M` to run fault-free inside `bankSz M.w`. -/
structure PrependIdsParams.BoundsOK (M : PrependIdsParams) : Prop where
  w_ge : 64 ≤ M.w
  w_le : M.w ≤ 192
  n_ge : 4096 ≤ M.n_in
  mem_lt : M.memEnd < bankSz M.w
  bits_lt : M.n_in + 513 + M.maxAns < bankSz M.w
  step_ge : 24 * (M.n_in + M.maxAns) + 2 ^ 15 ≤ M.tStep

/-- `initProg` (`30` instrs): save the 512-bit `(idA, idB)` pair from input `mem[1..]` to
`M.idsBase`, then halt with `[]`. -/
@[expose] def initProg (M : PrependIdsParams) : RAMProgram rPrepend :=
  [ .const rZero 0,
    .const rOne 1,
    .const rW M.w,
    .const rSrcBase 1,
    .load rSrcLen rZero,
    .const rDstBase M.idsBase,
    .const rDstLen 0 ] ++
  streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 7 ++
  [ .halt rZero rZero ]

/-- `handleProg` (`84` instrs): pack `true :: (BitCodec.encode gq ++ BitCodec.encode ids)` at
`M.outBase`, issue `.query` into `M.ansBase`, slice the answer suffix into `M.retBase`, and halt. -/
@[expose] def handleProg (M : PrependIdsParams) : RAMProgram rPrepend :=
  [ .const rZero 0,
    .const rOne 1,
    .const rW M.w,
    .const rSrcBase 1,
    .load rSrcLen rZero,
    .const rDstBase M.outBase,
    .store rDstBase rOne,
    .const rDstLen 1 ] ++
  streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
  [ .const rSrcBase M.idsBase,
    .const rSrcLen 512 ] ++
  streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32 ++
  [ .const rAnsBase M.ansBase,
    .query rDstBase rDstLen rAnsBase rAnsLen,
    .copy rSrcOff rDstLen,
    .bin .sub rSrcLen rAnsLen rSrcOff,
    .const rDstBase M.retBase ] ++
  bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59 ++
  [ .halt rDstBase rDstLen ]

/-- `finProg` (`3` instrs): echo `[b]` from `mem[1]`. -/
@[expose] def finProg : RAMProgram rPrepend :=
  [ .const rZero 0,
    .const rOne 1,
    .halt rOne rOne ]

@[simp] theorem initProg_length (M : PrependIdsParams) : (initProg M).length = 30 := by
  simp [initProg, streamAppendCode_length]

@[simp] theorem handleProg_length (M : PrependIdsParams) : (handleProg M).length = 84 := by
  simp [handleProg, streamAppendCode_length, bitSlicePackCode_length]

@[simp] theorem finProg_length : finProg.length = 3 := rfl

/-- Standalone native `OracleRAMTransducer` for `prependIdsSlot`. -/
@[expose] def prependIdsSlotTransducerOf (M : PrependIdsParams) : OracleRAMTransducer where
  r := rPrepend
  initP := initProg M
  handleP := handleProg M
  finishP := finProg
  tInit := 12000
  tStep := M.tStep
  tFin := 16
  tStepK := []

/-- Concrete `prependIdsSlot` transducer at `(ℓ, w, n_red)`. -/
@[expose] def prependIdsSlotTransducer (ℓ w n_red : ℕ) : OracleRAMTransducer :=
  prependIdsSlotTransducerOf (prependIdsSlotParams ℓ w n_red)

/-! ## §3. Static Size & Tight Relocation Bounds (`red1Len = 117`, `red1Bits < 1048576`) -/

theorem prependIdsSlotTransducerOf_len_eq (M : PrependIdsParams) :
    red1Len (prependIdsSlotTransducerOf M) = 117 := by
  dsimp only [red1Len, prependIdsSlotTransducerOf]
  rw [initProg_length, handleProg_length, finProg_length]

theorem prependIdsSlotTransducer_len_eq (ℓ w n_red : ℕ) :
    red1Len (prependIdsSlotTransducer ℓ w n_red) = 117 :=
  prependIdsSlotTransducerOf_len_eq _

private theorem natFieldBits_lt_2pow192 {v : ℕ} (hv : v < 2 ^ 192) :
    natFieldBits v ≤ 386 :=
  le_trans (natFieldBits_le_of_lt_pow hv) (by decide)

private theorem instrBits_le_500_of_small {p : RAMProgram rPrepend}
    (h : ∀ ins ∈ p, match ins with
      | .const _ v => v < 2 ^ 192
      | .jump t => t < 2 ^ 192
      | .branch _ t => t < 2 ^ 192
      | .macro m _ _ _ _ => m < 2 ^ 192
      | _ => True) :
    (p.map ramInstrBits).sum ≤ 500 * p.length := by
  induction p with
  | nil => simp
  | cons ins rest ih =>
      have hHead := h ins List.mem_cons_self
      have hTail := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hReg : ∀ rg : Fin rPrepend, natFieldBits rg.val ≤ 12 := fun rg => by
        have hlt : rg.val < 2 ^ 4 := lt_of_lt_of_le rg.isLt (by decide)
        exact le_trans (natFieldBits_le_of_lt_pow hlt) (by decide)
      have hIns : ramInstrBits ins ≤ 500 := by
        cases ins with
        | const d v =>
            have hd := hReg d; have hv := natFieldBits_lt_2pow192 hHead
            dsimp only [ramInstrBits]; omega
        | copy d s =>
            have hd := hReg d; have hs := hReg s; dsimp only [ramInstrBits]; omega
        | bin _ d i j =>
            have hd := hReg d; have hi := hReg i; have hj := hReg j
            dsimp only [ramInstrBits]; omega
        | load d a =>
            have hd := hReg d; have ha := hReg a; dsimp only [ramInstrBits]; omega
        | store a s =>
            have ha := hReg a; have hs := hReg s; dsimp only [ramInstrBits]; omega
        | jump t =>
            have ht := natFieldBits_lt_2pow192 hHead; dsimp only [ramInstrBits]; omega
        | branch c t =>
            have ht := natFieldBits_lt_2pow192 hHead
            cases c with
            | eq i j => have hi := hReg i; have hj := hReg j; dsimp only [ramInstrBits]; omega
            | lt i j => have hi := hReg i; have hj := hReg j; dsimp only [ramInstrBits]; omega
        | rand d s =>
            have hd := hReg d; have hs := hReg s; dsimp only [ramInstrBits]; omega
        | query p l o n =>
            have hp := hReg p; have hl := hReg l; have ho := hReg o; have hn := hReg n
            dsimp only [ramInstrBits]; omega
        | «macro» m p l o n =>
            have hm := natFieldBits_lt_2pow192 hHead
            have hp := hReg p; have hl := hReg l; have ho := hReg o; have hn := hReg n
            dsimp only [ramInstrBits]; omega
        | halt p l =>
            have hp := hReg p; have hl := hReg l; dsimp only [ramInstrBits]; omega
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

private theorem instrBits_append_le {p₁ p₂ : RAMProgram rPrepend}
    (h₁ : (p₁.map ramInstrBits).sum ≤ 500 * p₁.length)
    (h₂ : (p₂.map ramInstrBits).sum ≤ 500 * p₂.length) :
    ((p₁ ++ p₂).map ramInstrBits).sum ≤ 500 * (p₁ ++ p₂).length := by
  rw [List.map_append, List.sum_append, List.length_append]
  omega

private theorem streamAppendCode_instrBits_le (basePC : ℕ) (hPC : basePC + 100 < 2 ^ 192) :
    ((streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 basePC).map
      ramInstrBits).sum ≤
      500 * (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 basePC).length := by
  refine instrBits_le_500_of_small fun ins hins => ?_
  simp only [streamAppendCode, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | trivial | omega

private theorem bitSlicePackCode_instrBits_le (basePC : ℕ) (hPC : basePC + 100 < 2 ^ 192) :
    ((bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 basePC).map
      ramInstrBits).sum ≤
      500 * (bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 basePC).length := by
  refine instrBits_le_500_of_small fun ins hins => ?_
  simp only [bitSlicePackCode, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | trivial | omega

theorem prependIdsSlotTransducerOf_bits_lt {M : PrependIdsParams} (hB : M.BoundsOK) :
    red1Bits (prependIdsSlotTransducerOf M) < 1048576 := by
  have hBank192 : bankSz M.w < 2 ^ 192 := by
    unfold bankSz
    exact Nat.pow_lt_pow_right (by decide) (by have := hB.w_le; omega)
  have hMem : M.memEnd < 2 ^ 192 := lt_trans hB.mem_lt hBank192
  have hRet : M.retBase < 2 ^ 192 := by
    unfold PrependIdsParams.memEnd at hMem; omega
  have hAns : M.ansBase < 2 ^ 192 := by
    unfold PrependIdsParams.retBase at hRet; omega
  have hOut : M.outBase < 2 ^ 192 := by
    unfold PrependIdsParams.ansBase at hAns; omega
  have hIds : M.idsBase < 2 ^ 192 := by
    unfold PrependIdsParams.outBase at hOut; omega
  have hW : M.w < 2 ^ 192 := lt_of_le_of_lt hB.w_le (by norm_num)
  have hSmall : ∀ k : ℕ, k ≤ 1000 → k < 2 ^ 192 := fun k hk => lt_of_le_of_lt hk (by norm_num)
  have hInit : ((initProg M).map ramInstrBits).sum ≤ 500 * (initProg M).length := by
    unfold initProg
    refine instrBits_append_le (instrBits_append_le ?_ (streamAppendCode_instrBits_le 7 (by norm_num))) ?_
    · refine instrBits_le_500_of_small fun ins hins => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hSmall 0 (by decide)
      · exact hSmall 1 (by decide)
      · exact hW
      · exact hSmall 1 (by decide)
      · trivial
      · exact hIds
      · exact hSmall 0 (by decide)
    · refine instrBits_le_500_of_small fun ins hins => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      subst hins; trivial
  have hHandle : ((handleProg M).map ramInstrBits).sum ≤ 500 * (handleProg M).length := by
    unfold handleProg
    refine instrBits_append_le (instrBits_append_le (instrBits_append_le (instrBits_append_le
      (instrBits_append_le (instrBits_append_le ?_ (streamAppendCode_instrBits_le 8 (by norm_num))) ?_)
      (streamAppendCode_instrBits_le 32 (by norm_num))) ?_)
      (bitSlicePackCode_instrBits_le 59 (by norm_num))) ?_
    · refine instrBits_le_500_of_small fun ins hins => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hSmall 0 (by decide)
      · exact hSmall 1 (by decide)
      · exact hW
      · exact hSmall 1 (by decide)
      · trivial
      · exact hOut
      · trivial
      · exact hSmall 1 (by decide)
    · refine instrBits_le_500_of_small fun ins hins => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl
      · exact hIds
      · exact hSmall 512 (by decide)
    · refine instrBits_le_500_of_small fun ins hins => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl
      · exact hAns
      · trivial
      · trivial
      · trivial
      · exact hRet
    · refine instrBits_le_500_of_small fun ins hins => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      subst hins; trivial
  have hFin : (finProg.map ramInstrBits).sum ≤ 500 * finProg.length := by
    refine instrBits_le_500_of_small fun ins hins => ?_
    simp only [finProg, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl
    · exact hSmall 0 (by decide)
    · exact hSmall 1 (by decide)
    · trivial
  have hR : natFieldBits rPrepend ≤ 20 :=
    le_trans (natFieldBits_le_of_lt_pow (by decide : rPrepend < 2 ^ 4)) (by decide)
  have hL1 : natFieldBits (initProg M).length ≤ 20 := by
    rw [initProg_length]
    exact le_trans (natFieldBits_le_of_lt_pow (by decide : 30 < 2 ^ 5)) (by decide)
  have hL2 : natFieldBits (handleProg M).length ≤ 20 := by
    rw [handleProg_length]
    exact le_trans (natFieldBits_le_of_lt_pow (by decide : 84 < 2 ^ 7)) (by decide)
  have hL3 : natFieldBits finProg.length ≤ 20 :=
    le_trans (natFieldBits_le_of_lt_pow (by decide : finProg.length < 2 ^ 4)) (by decide)
  rw [initProg_length] at hInit
  rw [handleProg_length] at hHandle
  rw [finProg_length] at hFin
  dsimp only [red1Bits, prependIdsSlotTransducerOf, ramProgramBits]
  omega

/-! ## §4. Concrete `BoundsOK` from Session `RAMWidthOK` -/

theorem prependIdsSlotParams_boundsOK {ℓ w n qep q qInst T_base n_red : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n))
    (hnRed : n_red ≤ sessionIOBound ℓ qep n) :
    (prependIdsSlotParams ℓ w n_red).BoundsOK := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hPow : (16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1) * (w + 1) <
      2 ^ w := by
    have hLog := hW
    unfold RAMWidthOK at hLog
    have hNe : (16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1) * (w + 1) ≠ 0 :=
      by positivity
    exact (Nat.log_lt_iff_lt_pow (by decide) hNe).1 (by omega)
  have hTwoW : 2 ^ w = 16 * bankSz w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]
    congr 1; omega
  have hBankGe : 2 ^ 60 ≤ bankSz w := by
    unfold bankSz
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hTH_bank : sessionTimeH ℓ qep qInst T_base n < bankSz w := by
    have h1 : 16 * sessionTimeH ℓ qep qInst T_base n < 16 * bankSz w := by
      have : 16 * sessionTimeH ℓ qep qInst T_base n ≤
          (16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1) * (w + 1) := by
        calc 16 * sessionTimeH ℓ qep qInst T_base n
            ≤ 16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1 := by omega
          _ = (16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1) * 1 :=
              (Nat.mul_one _).symm
          _ ≤ (16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1) * (w + 1) :=
              Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  have hLinkGe : 24576 * (sessionIOBound ℓ qep n + 1) ≤ sessionTimeH ℓ qep qInst T_base n := by
    unfold sessionTimeH linkOverhead
    dsimp only
    have h3 : 3 * (sessionIOBound ℓ qep n + 1) ≤
        (qInst + 2 + 1) * (sessionIOBound ℓ qep n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hIO_lt : 24576 * (sessionIOBound ℓ qep n + 1) < bankSz w :=
    lt_of_le_of_lt hLinkGe hTH_bank
  have hwf : ∀ k, wordsFor w k ≤ k := fun k => wordsFor_le_self w k
  have _ := hqInst
  clear hPow hTwoW hTH_bank hLinkGe hW hqInst
  refine
    { w_ge := hw64
      w_le := hw192
      n_ge := by
        dsimp only [prependIdsSlotParams, sessQueryMaxSlot]
        omega
      mem_lt := by
        dsimp only [PrependIdsParams.memEnd, PrependIdsParams.retBase, PrependIdsParams.ansBase,
          PrependIdsParams.outBase, PrependIdsParams.idsBase, PrependIdsParams.inEnd,
          PrependIdsParams.maxAns, prependIdsSlotParams, sessQueryMaxSlot]
        have w1 := hwf (4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16)
        have w2 := hwf 512
        have w3 := hwf (4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16 + 513)
        have w4 := hwf (4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16 + 513 + (48 * ℓ + 2 ^ 23))
        have w5 := hwf (48 * ℓ + 2 ^ 23)
        omega
      bits_lt := by
        dsimp only [PrependIdsParams.maxAns, prependIdsSlotParams, sessQueryMaxSlot]
        have h1 : 8 * n_red < bankSz w := by linarith
        have h2 : 2 * (72 * ℓ + 2 ^ 24 + 2 ^ 16 + 513 + (48 * ℓ + 2 ^ 23)) < bankSz w := by
          have hℓ' : ℓ < 1000000 := hℓ
          have hB' : 1152921504606846976 ≤ bankSz w := hBankGe
          linarith
        linarith
      step_ge := by
        dsimp only [PrependIdsParams.maxAns, prependIdsSlotParams]
        exact le_rfl }

/-! ## §5. Phase Execution Semantics (`initProg`, `handleProg`, `finProg`) -/

private theorem two_pow_eq_16_bankSz {w : ℕ} (hw : 64 ≤ w) : 2 ^ w = 16 * bankSz w := by
  unfold bankSz
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]
  congr 1; omega

private theorem fits_of_lt_bankSz {w v : ℕ} (hw : 64 ≤ w) (h : v < bankSz w) : Fits w v := by
  have h2 := two_pow_eq_16_bankSz hw
  unfold Fits; omega

private theorem progAt_of_append {r : ℕ} {p₁ p₂ p₃ : RAMProgram r} {off : ℕ}
    (hOff : off = p₁.length) :
    ProgAt (p₁ ++ p₂ ++ p₃) off p₂ := by
  intro i hi
  subst hOff
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private theorem packBits_singleton_true {w : ℕ} (hw : 0 < w) : packBits w [true] = [1] := by
  have hwf : wordsFor w 1 = 1 := by
    unfold wordsFor
    simp only [Nat.ne_of_gt hw, ↓reduceIte]
    have : 1 + w - 1 = w := by omega
    rw [this, Nat.div_self hw]
  unfold packBits
  change MainSecurity.packBitsAux w (wordsFor w 1) [true] = [1]
  rw [hwf]
  simp only [MainSecurity.packBitsAux]
  have htake : ([true] : List Bool).take w = [true] := List.take_of_length_le (by simp; omega)
  rw [htake]
  rfl

private theorem writeWords_singleton_eq_update (m : ℕ → ℕ) (a v : ℕ) :
    writeWords m a [v] = Function.update m a v := by
  funext i
  by_cases hi : i = a
  · subst hi; simp [writeWords, Function.update]
  · simp [writeWords, Function.update, hi]; intro h1 h2; omega

private theorem writeWords_cons_ne0 (m : ℕ → ℕ) (a : ℕ) (l : List ℕ) {i : ℕ} (hi : i ≠ 0) :
    writeWords m 0 (a :: l) i = writeWords m 1 l i := by
  rw [writeWords_cons]
  by_cases hlt : i < 1 + l.length
  · obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
    rw [writeWords_in _ 1 l j (by omega), writeWords_in _ 1 l j (by omega)]
  · rw [writeWords_out _ 1 l i (Or.inr (by omega)), writeWords_out _ 1 l i (Or.inr (by omega)),
      Function.update_of_ne hi]

/-- Persistent snapshot invariant between phases of `prependIdsSlotTransducerOf M`:
`mem[M.idsBase ..]` holds `packBits M.w (BitCodec.encode ids)` and all touched cells lie strictly
below `bankSz M.w`. -/
@[expose] def LoopInv (M : PrependIdsParams) (ids : IdentityKey × IdentityKey)
    (snap : RAMSnapshot rPrepend) : Prop :=
  unpackWords M.w snap.data.mem M.idsBase 512 = BitCodec.encode ids ∧
  ∀ a ∈ snap.touched, a < bankSz M.w

private theorem initProg_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : PrependIdsParams) (hB : M.BoundsOK) (ids : IdentityKey × IdentityKey) :
    ∃ c₀ c' : RAMCfg rPrepend,
      ramLoad M.w (RAMSnapshot.empty rPrepend) (BitCodec.encode (ids, ())) = some c₀ ∧
      ramExec (spec := spec) M.w (initProg M) 12000 c₀ = pure (some ([], c')) ∧
      c'.time ≤ 12000 ∧
      c'.queries = 0 ∧
      LoopInv M ids ⟨c'.data, c'.touched⟩ := by
  have hw0 : 0 < M.w := by have := hB.w_ge; omega
  have hLen : (BitCodec.encode (ids, ())).length = 512 := encode_idsUnit_len (ids, ())
  have hPBL : (packBits M.w (BitCodec.encode (ids, ()))).length = wordsFor M.w 512 := by
    rw [packBits_length hw0, hLen]
  have hW512_le : wordsFor M.w 512 ≤ 512 := wordsFor_le_self M.w 512
  have hIds_lt : M.idsBase < bankSz M.w := by
    have := hB.mem_lt
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase
      PrependIdsParams.outBase at this
    omega
  have hOut_lt : M.idsBase + wordsFor M.w 512 < bankSz M.w := by
    have := hB.mem_lt
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase
      PrependIdsParams.outBase at this
    omega
  have hFit512 : Fits M.w 512 := fits_of_lt_bankSz hB.w_ge (by
    have := hB.bits_lt; omega)
  have hFitLoad : Fits M.w ((packBits M.w (BitCodec.encode (ids, ()))).length + 1) := by
    rw [hPBL]; exact fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
  have hFitW : Fits M.w M.w := fits_of_lt_bankSz hB.w_ge (by
    have := hB.w_le; have := hB.bits_lt; omega)
  have hFit0 : Fits M.w 0 := Nat.two_pow_pos M.w
  have hFit1 : Fits M.w 1 := fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
  have hFitIds : Fits M.w M.idsBase := fits_of_lt_bankSz hB.w_ge hIds_lt
  let c₀ : RAMCfg rPrepend :=
    { pc := 0
      data := ⟨(RAMData.zero rPrepend).regs,
        writeWords (RAMData.zero rPrepend).mem 0
          ((BitCodec.encode (ids, ())).length :: packBits M.w (BitCodec.encode (ids, ())))⟩
      time := 0
      queries := 0
      touched := ∅ ∪ Finset.range ((packBits M.w (BitCodec.encode (ids, ()))).length + 1) }
  have hLoad : ramLoad M.w (RAMSnapshot.empty rPrepend) (BitCodec.encode (ids, ())) = some c₀ := by
    unfold ramLoad RAMSnapshot.empty
    simp only [hLen, hFit512, hFitLoad, and_self, ↓reduceIte, c₀]
  have hP : ∀ i (hi : i < 7), (initProg M)[i]? = some ([
      .const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
      .load rSrcLen rZero, .const rDstBase M.idsBase, .const rDstLen 0 ][i]) := fun i hi => by
    unfold initProg
    rw [List.append_assoc, List.getElem?_append_left (by simpa using hi), List.getElem?_eq_getElem]
  let c1 : RAMCfg rPrepend := ⟨1, c₀.data.set rZero 0, 1, 0, c₀.touched⟩
  let c2 : RAMCfg rPrepend := ⟨2, c1.data.set rOne 1, 2, 0, c₀.touched⟩
  let c3 : RAMCfg rPrepend := ⟨3, c2.data.set rW M.w, 3, 0, c₀.touched⟩
  let c4 : RAMCfg rPrepend := ⟨4, c3.data.set rSrcBase 1, 4, 0, c₀.touched⟩
  have hMem0 : c4.data.mem 0 = 512 := by
    dsimp only [c4, c3, c2, c1, c₀, RAMData.set]
    rw [hLen, writeWords_cons, writeWords_out _ 1 _ 0 (Or.inl (by omega))]
    simp
  let c5 : RAMCfg rPrepend := ⟨5, c4.data.set rSrcLen 512, 5, 0, insert 0 c₀.touched⟩
  let c6 : RAMCfg rPrepend := ⟨6, c5.data.set rDstBase M.idsBase, 6, 0, insert 0 c₀.touched⟩
  let c7 : RAMCfg rPrepend := ⟨7, c6.data.set rDstLen 0, 7, 0, insert 0 c₀.touched⟩
  have hs0 : ramExec (spec := spec) M.w (initProg M) 12000 c₀ =
      ramExec (spec := spec) M.w (initProg M) 12000 c1 :=
    exec_const c₀ (hP 0 (by decide)) hFit0 (by dsimp [c₀]; omega)
  have hs1 : ramExec (spec := spec) M.w (initProg M) 12000 c1 =
      ramExec (spec := spec) M.w (initProg M) 12000 c2 :=
    exec_const c1 (hP 1 (by decide)) hFit1 (by dsimp [c1]; omega)
  have hs2 : ramExec (spec := spec) M.w (initProg M) 12000 c2 =
      ramExec (spec := spec) M.w (initProg M) 12000 c3 :=
    exec_const c2 (hP 2 (by decide)) hFitW (by dsimp [c2]; omega)
  have hs3 : ramExec (spec := spec) M.w (initProg M) 12000 c3 =
      ramExec (spec := spec) M.w (initProg M) 12000 c4 :=
    exec_const c3 (hP 3 (by decide)) hFit1 (by dsimp [c3]; omega)
  have hs4 : ramExec (spec := spec) M.w (initProg M) 12000 c4 =
      ramExec (spec := spec) M.w (initProg M) 12000 c5 := by
    have h0 : c4.data.regs rZero = 0 := by simp [c4, c3, c2, c1, RAMData.set]
    exact exec_load (spec := spec) c4 (hP 4 (by decide)) h0 hMem0 (by dsimp [c4]; omega)
  have hs5 : ramExec (spec := spec) M.w (initProg M) 12000 c5 =
      ramExec (spec := spec) M.w (initProg M) 12000 c6 :=
    exec_const c5 (hP 5 (by decide)) hFitIds (by dsimp [c5]; omega)
  have hs6 : ramExec (spec := spec) M.w (initProg M) 12000 c6 =
      ramExec (spec := spec) M.w (initProg M) 12000 c7 :=
    exec_const c6 (hP 6 (by decide)) hFit0 (by dsimp [c6]; omega)
  have hDisj : 1 + wordsFor M.w 512 ≤ M.idsBase := by
    unfold PrependIdsParams.idsBase PrependIdsParams.inEnd
    have hMo := wordsFor_mono M.w (show 512 ≤ M.n_in by have := hB.n_ge; omega)
    omega
  have hProgApp : ProgAt (initProg M) 7
      (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 7) :=
    progAt_of_append rfl
  have hR_Z : c7.data.regs rZero = 0 := by simp [c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR_O : c7.data.regs rOne = 1 := by simp [c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR_W : c7.data.regs rW = M.w := by simp [c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR_SB : c7.data.regs rSrcBase = 1 := by simp [c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR_SL : c7.data.regs rSrcLen = 512 := by simp [c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR_DB : c7.data.regs rDstBase = M.idsBase := by simp [c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR_DL : c7.data.regs rDstLen = 0 := by simp [c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  obtain ⟨c29, hc29, hpc29, _, hmem29, hq29, htc29, ht29, hrg29⟩ :=
    streamAppendCode_exec (spec := spec) (w := M.w) (maxTime := 12000)
      hw0 prepend_streamAppendRegs hProgApp c7.data.mem [] c7 rfl hR_Z hR_O hR_W hR_DL
      (by simp [packBits_nil, writeWords_nil])
      (Or.inl (by rw [hR_SB, hR_SL, hR_DB]; exact hDisj))
      (by rw [hR_SL]; exact hFit512)
      (by rw [hR_SB, hR_SL]; exact fits_of_lt_bankSz hB.w_ge (by omega))
      (by rw [hR_SL]; exact hFit512)
      (by rw [hR_DB, hR_SL]; simpa using fits_of_lt_bankSz hB.w_ge hOut_lt)
      (by dsimp [c7]; rw [hR_SL]; omega)
  have hUnpSrc : unpackWords M.w c7.data.mem 1 512 = BitCodec.encode ids := by
    have hMem7 : c7.data.mem = writeWords (RAMData.zero rPrepend).mem 0
        ((BitCodec.encode (ids, ())).length :: packBits M.w (BitCodec.encode (ids, ()))) := rfl
    rw [hMem7]
    have hEq1 : unpackWords M.w
        (writeWords (RAMData.zero rPrepend).mem 0
          ((BitCodec.encode (ids, ())).length :: packBits M.w (BitCodec.encode (ids, ())))) 1 512 =
        unpackWords M.w
          (writeWords (RAMData.zero rPrepend).mem 1 (packBits M.w (BitCodec.encode (ids, ())))) 1 512 :=
      unpackWords_congr M.w 1 512 fun j _ => writeWords_cons_ne0 _ _ _ (by omega)
    rw [hEq1, ← hLen, unpackWords_writeWords_packBits hw0, encode_idsUnit_eq]
  have hp29 : (initProg M)[29]? = some (.halt rZero rZero) := by
    unfold initProg
    rw [List.getElem?_append_right (by simp [streamAppendCode_length])]
    simp [streamAppendCode_length]
  have h29Z : c29.data.regs rZero = 0 := by
    rw [hrg29 rZero (by decide), hR_Z]
  let cEnd : RAMCfg rPrepend :=
    { c29 with time := c29.time + 1 + wordsFor M.w 0, touched := c29.touched ∪ Finset.Ico 0 0 }
  have hWF0 : wordsFor M.w 0 = 0 := by
    unfold wordsFor
    simp only [Nat.ne_of_gt hw0, ↓reduceIte, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  have hUnp0 : unpackWords M.w c29.data.mem 0 0 = [] := by
    simp [unpackWords, hWF0]
  have hHalt : ramExec (spec := spec) M.w (initProg M) 12000 c29 = pure (some ([], cEnd)) := by
    have hT29 : c29.time + 1 ≤ 12000 := by dsimp [c7] at ht29; rw [hR_SL] at ht29; omega
    have hStep : ramStep (spec := spec) M.w RAMMacros.none (initProg M) c29 =
        pure (.halt [] cEnd) := by
      unfold ramStep
      rw [hpc29, hp29]
      dsimp only
      rw [h29Z]
      simp only [hWF0, hUnp0, Nat.add_zero, hFit0, ↓reduceIte, cEnd, hpc29]
    exact ramExec_det_halt (spec := spec) (by rw [hpc29]; exact hp29)
      (by dsimp only [ramInstrPreCost]; rw [h29Z, hWF0]; omega) hStep
      (by dsimp [cEnd]; rw [hWF0]; omega)
  have hAll : ramExec (spec := spec) M.w (initProg M) 12000 c₀ = pure (some ([], cEnd)) :=
    hs0.trans (hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans
      (hc29.trans hHalt)))))))
  refine ⟨c₀, cEnd, hLoad, hAll, ?_, ?_, ?_, ?_⟩
  · dsimp [cEnd]; rw [hWF0]; dsimp [c7] at ht29; rw [hR_SL] at ht29; omega
  · dsimp [cEnd]; exact hq29
  · dsimp [cEnd]
    rw [hmem29, hR_DB, hR_SB, hR_SL, hUnpSrc, List.nil_append, ← encode_ids_len ids,
      unpackWords_writeWords_packBits hw0]
  · intro a ha
    dsimp [cEnd] at ha
    simp only [Finset.Ico_self, Finset.union_empty] at ha
    have ha1 := htc29 ha
    rw [hR_SB, hR_SL, hR_DB] at ha1
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.empty_union,
      Finset.mem_range, c7, c₀, List.length_nil, Nat.zero_add, hPBL] at ha1
    rcases ha1 with ((rfl | ha0) | ⟨_, ha2⟩) | ⟨_, ha3⟩ <;> omega

private theorem finProg_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : PrependIdsParams) (hB : M.BoundsOK) (ids : IdentityKey × IdentityKey)
    (snap : RAMSnapshot rPrepend) (hInv : LoopInv M ids snap) (b : Bool) :
    ∃ c₀ c' : RAMCfg rPrepend,
      ramLoad M.w snap [b] = some c₀ ∧
      ramExec (spec := spec) M.w finProg 16 c₀ = pure (some ([b], c')) ∧
      c'.time ≤ 16 ∧
      c'.queries = 0 ∧
      ∀ a ∈ c'.touched, a < bankSz M.w := by
  have hw0 : 0 < M.w := by have := hB.w_ge; omega
  have hWF1 : wordsFor M.w 1 = 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    have : 1 + M.w - 1 = M.w := by omega
    rw [this, Nat.div_self hw0]
  have hPBL : (packBits M.w [b]).length = 1 := by rw [packBits_length hw0]; exact hWF1
  have hFit0 : Fits M.w 0 := Nat.two_pow_pos M.w
  have hFit1 : Fits M.w 1 := fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
  have hFit2 : Fits M.w 2 := fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
  let c₀ : RAMCfg rPrepend :=
    { pc := 0
      data := ⟨snap.data.regs, writeWords snap.data.mem 0 (1 :: packBits M.w [b])⟩
      time := 0
      queries := 0
      touched := snap.touched ∪ Finset.range 2 }
  have hLoad : ramLoad M.w snap [b] = some c₀ := by
    unfold ramLoad
    simp only [List.length_singleton, hPBL, hFit1, hFit2, and_self, ↓reduceIte, c₀]
  let c1 : RAMCfg rPrepend := ⟨1, c₀.data.set rZero 0, 1, 0, c₀.touched⟩
  let c2 : RAMCfg rPrepend := ⟨2, c1.data.set rOne 1, 2, 0, c₀.touched⟩
  have hs0 : ramExec (spec := spec) M.w finProg 16 c₀ =
      ramExec (spec := spec) M.w finProg 16 c1 :=
    exec_const c₀ rfl hFit0 (by dsimp [c₀]; omega)
  have hs1 : ramExec (spec := spec) M.w finProg 16 c1 =
      ramExec (spec := spec) M.w finProg 16 c2 :=
    exec_const c1 rfl hFit1 (by dsimp [c1]; omega)
  have h2O : c2.data.regs rOne = 1 := by simp [c2, c1, RAMData.set]
  have hUnp : unpackWords M.w c2.data.mem 1 1 = [b] := by
    have hEq : unpackWords M.w (writeWords snap.data.mem 0 (1 :: packBits M.w [b])) 1 1 =
        unpackWords M.w (writeWords snap.data.mem 1 (packBits M.w [b])) 1 1 :=
      unpackWords_congr M.w 1 1 fun j _ => writeWords_cons_ne0 _ _ _ (by omega)
    simpa [c2, c1, c₀, RAMData.set] using
      hEq.trans (unpackWords_writeWords_packBits hw0 snap.data.mem 1 [b])
  let cEnd : RAMCfg rPrepend :=
    { c2 with time := 4, touched := c2.touched ∪ Finset.Ico 1 2 }
  have hHalt : ramExec (spec := spec) M.w finProg 16 c2 = pure (some ([b], cEnd)) := by
    have hp2 : finProg[c2.pc]? = some (.halt rOne rOne) := rfl
    have hStep : ramStep (spec := spec) M.w RAMMacros.none finProg c2 =
        pure (.halt [b] cEnd) := by
      unfold ramStep
      rw [hp2]
      dsimp only
      rw [h2O, hWF1]
      simp only [hFit2, hUnp, ↓reduceIte, cEnd, c2]
    exact ramExec_det_halt (spec := spec) hp2
      (by dsimp only [ramInstrPreCost, c2]; rw [h2O, hWF1]; omega) hStep
      (by dsimp [cEnd]; omega)
  refine ⟨c₀, cEnd, hLoad, hs0.trans (hs1.trans hHalt), by dsimp [cEnd]; omega, rfl, fun a ha => ?_⟩
  dsimp [cEnd, c2, c₀] at ha
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at ha
  rcases ha with (haS | haR) | ⟨_, haI⟩
  · exact hInv.2 a haS
  · have := hB.bits_lt; omega
  · have := hB.bits_lt; omega

/-- Helper: execute `handleProg M` from `c₀` up to PC `55` (right before `.query`) for ANY
program `p` that agrees with `handleProg M` on PCs `0..54`. -/
private theorem handleProg_preQuery_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Pt : Type} [BitCodec Pt]
    (M : PrependIdsParams) (hB : M.BoundsOK) (ids : IdentityKey × IdentityKey)
    (snap : RAMSnapshot rPrepend) (hInv : LoopInv M ids snap)
    (gq : (SlotG Pt M.ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n_in)
    (p : RAMProgram rPrepend) (hpPre : ∀ i < 55, p[i]? = (handleProg M)[i]?) :
    ∃ c₀ c55 : RAMCfg rPrepend,
      ramLoad M.w snap (BitCodec.encode gq) = some c₀ ∧
      ramExec (spec := spec) M.w p M.tStep c₀ = ramExec (spec := spec) M.w p M.tStep c55 ∧
      c55.pc = 55 ∧
      c55.data.regs rZero = 0 ∧
      c55.data.regs rOne = 1 ∧
      c55.data.regs rW = M.w ∧
      c55.data.regs rDstBase = M.outBase ∧
      c55.data.regs rDstLen = 1 + (BitCodec.encode gq).length + 512 ∧
      c55.data.regs rAnsBase = M.ansBase ∧
      unpackWords M.w c55.data.mem M.outBase (1 + (BitCodec.encode gq).length + 512) =
        true :: (BitCodec.encode gq ++ BitCodec.encode ids) ∧
      unpackWords M.w c55.data.mem M.idsBase 512 = BitCodec.encode ids ∧
      c55.queries = 0 ∧
      c55.time ≤ 21 * (BitCodec.encode gq).length + 10800 ∧
      ∀ a ∈ c55.touched, a < bankSz M.w := by
  have hw0 : 0 < M.w := by have := hB.w_ge; omega
  let qLen := (BitCodec.encode gq).length
  have hqLen : qLen ≤ M.n_in := hqFit
  have hPBL : (packBits M.w (BitCodec.encode gq)).length = wordsFor M.w qLen :=
    packBits_length hw0 _
  have hWF_q : wordsFor M.w qLen ≤ wordsFor M.w M.n_in := wordsFor_mono M.w hqFit
  have hIds_lt : M.idsBase < bankSz M.w := by
    have := hB.mem_lt
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase
      PrependIdsParams.outBase at this; omega
  have hOut_lt : M.outBase < bankSz M.w := by
    have := hB.mem_lt
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase at this; omega
  have hAns_lt : M.ansBase < bankSz M.w := by
    have := hB.mem_lt
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase at this; omega
  have hOutEnd_lt : M.outBase + wordsFor M.w (1 + qLen + 512) < bankSz M.w := by
    have hMo := wordsFor_mono M.w (show 1 + qLen + 512 ≤ M.n_in + 513 by omega)
    have := hB.mem_lt
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase at this
    omega
  have hFit0 : Fits M.w 0 := Nat.two_pow_pos M.w
  have hFit1 : Fits M.w 1 := fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
  have hFitW : Fits M.w M.w := fits_of_lt_bankSz hB.w_ge (by have := hB.w_le; have := hB.bits_lt; omega)
  have hFit512 : Fits M.w 512 := fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
  have hFitQ : Fits M.w qLen := fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
  have hFitLoad : Fits M.w ((packBits M.w (BitCodec.encode gq)).length + 1) := by
    rw [hPBL]; exact fits_of_lt_bankSz hB.w_ge (by
      have := hB.mem_lt
      unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase
        PrependIdsParams.outBase PrependIdsParams.idsBase PrependIdsParams.inEnd at this
      omega)
  have hStepGe : 24 * (M.n_in + M.maxAns) + 2 ^ 15 ≤ M.tStep := hB.step_ge
  let c₀ : RAMCfg rPrepend :=
    { pc := 0
      data := ⟨snap.data.regs, writeWords snap.data.mem 0 (qLen :: packBits M.w (BitCodec.encode gq))⟩
      time := 0
      queries := 0
      touched := snap.touched ∪ Finset.range (wordsFor M.w qLen + 1) }
  have hLoad : ramLoad M.w snap (BitCodec.encode gq) = some c₀ := by
    have hFitQ' : Fits M.w (BitCodec.encode gq).length := hFitQ
    have hFitLoad' : Fits M.w (wordsFor M.w (BitCodec.encode gq).length + 1) := by
      simpa only [hPBL, qLen] using hFitLoad
    unfold ramLoad
    simp only [hPBL, qLen, hFitQ', hFitLoad', and_self, ↓reduceIte, c₀]
  have hP07 : ∀ i (hi : i < 8), p[i]? = some ([
      .const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
      .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne,
      .const rDstLen 1 ][i]) := fun i hi => by
    rw [hpPre i (by omega)]
    unfold handleProg
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_eq_getElem]
  let c1 : RAMCfg rPrepend := ⟨1, c₀.data.set rZero 0, 1, 0, c₀.touched⟩
  let c2 : RAMCfg rPrepend := ⟨2, c1.data.set rOne 1, 2, 0, c₀.touched⟩
  let c3 : RAMCfg rPrepend := ⟨3, c2.data.set rW M.w, 3, 0, c₀.touched⟩
  let c4 : RAMCfg rPrepend := ⟨4, c3.data.set rSrcBase 1, 4, 0, c₀.touched⟩
  have hMem0 : c4.data.mem 0 = qLen := by
    change writeWords snap.data.mem 0 (qLen :: packBits M.w (BitCodec.encode gq)) 0 = qLen
    rw [writeWords_cons, writeWords_out _ 1 _ 0 (Or.inl (by omega))]; simp
  let c5 : RAMCfg rPrepend := ⟨5, c4.data.set rSrcLen qLen, 5, 0, insert 0 c₀.touched⟩
  let c6 : RAMCfg rPrepend := ⟨6, c5.data.set rDstBase M.outBase, 6, 0, insert 0 c₀.touched⟩
  let c7 : RAMCfg rPrepend :=
    ⟨7, ⟨c6.data.regs, Function.update c6.data.mem M.outBase 1⟩, 7, 0,
      insert M.outBase (insert 0 c₀.touched)⟩
  let c8 : RAMCfg rPrepend := ⟨8, c7.data.set rDstLen 1, 8, 0, c7.touched⟩
  have hs0 : ramExec (spec := spec) M.w p M.tStep c₀ = ramExec (spec := spec) M.w p M.tStep c1 :=
    exec_const c₀ (hP07 0 (by decide)) hFit0 (by dsimp [c₀]; omega)
  have hs1 : ramExec (spec := spec) M.w p M.tStep c1 = ramExec (spec := spec) M.w p M.tStep c2 :=
    exec_const c1 (hP07 1 (by decide)) hFit1 (by dsimp [c1]; omega)
  have hs2 : ramExec (spec := spec) M.w p M.tStep c2 = ramExec (spec := spec) M.w p M.tStep c3 :=
    exec_const c2 (hP07 2 (by decide)) hFitW (by dsimp [c2]; omega)
  have hs3 : ramExec (spec := spec) M.w p M.tStep c3 = ramExec (spec := spec) M.w p M.tStep c4 :=
    exec_const c3 (hP07 3 (by decide)) hFit1 (by dsimp [c3]; omega)
  have hs4 : ramExec (spec := spec) M.w p M.tStep c4 = ramExec (spec := spec) M.w p M.tStep c5 := by
    have h0 : c4.data.regs rZero = 0 := by simp [c4, c3, c2, c1, RAMData.set]
    exact exec_load (spec := spec) c4 (hP07 4 (by decide)) h0 hMem0 (by dsimp [c4]; omega)
  have hs5 : ramExec (spec := spec) M.w p M.tStep c5 = ramExec (spec := spec) M.w p M.tStep c6 :=
    exec_const c5 (hP07 5 (by decide)) (fits_of_lt_bankSz hB.w_ge hOut_lt) (by dsimp [c5]; omega)
  have hs6 : ramExec (spec := spec) M.w p M.tStep c6 = ramExec (spec := spec) M.w p M.tStep c7 := by
    have hD : c6.data.regs rDstBase = M.outBase := by simp [c6, RAMData.set]
    have hO : c6.data.regs rOne = 1 := by simp [c6, c5, c4, c3, c2, c1, RAMData.set]
    exact exec_store (spec := spec) c6 (hP07 6 (by decide)) hD hO (by dsimp [c6]; omega)
  have hs7 : ramExec (spec := spec) M.w p M.tStep c7 = ramExec (spec := spec) M.w p M.tStep c8 :=
    exec_const c7 (hP07 7 (by decide)) hFit1 (by dsimp [c7]; omega)
  have hProg8 : ProgAt p 8
      (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8) := by
    intro i hi
    rw [hpPre (8 + i) (by rw [streamAppendCode_length] at hi; omega)]
    have hA : ProgAt (handleProg M) 8
        (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8) := by
      unfold handleProg
      have hEq : ([.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
          .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne,
          .const rDstLen 1] : RAMProgram rPrepend).length = 8 := rfl
      simpa only [List.append_assoc] using progAt_of_append (p₁ := [.const rZero 0, .const rOne 1,
        .const rW M.w, .const rSrcBase 1, .load rSrcLen rZero, .const rDstBase M.outBase,
        .store rDstBase rOne, .const rDstLen 1])
        (p₂ := streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8)
        hEq.symm
    exact hA i hi
  have hR8_Z : c8.data.regs rZero = 0 := by simp [c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR8_O : c8.data.regs rOne = 1 := by simp [c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR8_W : c8.data.regs rW = M.w := by simp [c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR8_SB : c8.data.regs rSrcBase = 1 := by simp [c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR8_SL : c8.data.regs rSrcLen = qLen := by simp [c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR8_DB : c8.data.regs rDstBase = M.outBase := by
    simp [c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hR8_DL : c8.data.regs rDstLen = 1 := by simp [c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set]
  have hMem8 : c8.data.mem = writeWords c₀.data.mem M.outBase (packBits M.w [true]) := by
    rw [packBits_singleton_true hw0, writeWords_singleton_eq_update]; rfl
  have hDisj1 : 1 + wordsFor M.w qLen ≤ M.outBase := by
    unfold PrependIdsParams.outBase PrependIdsParams.idsBase PrependIdsParams.inEnd; omega
  obtain ⟨c30, hc30, hpc30, hdl30, hmem30, hq30, htc30, ht30, hrg30⟩ :=
    streamAppendCode_exec (spec := spec) (w := M.w) (maxTime := M.tStep)
      hw0 prepend_streamAppendRegs hProg8 c₀.data.mem [true] c8 rfl hR8_Z hR8_O hR8_W hR8_DL
      (by rw [hR8_DB]; exact hMem8)
      (Or.inl (by rw [hR8_SB, hR8_SL, hR8_DB]; exact hDisj1))
      (by rw [hR8_SL]; exact hFitQ)
      (by rw [hR8_SB, hR8_SL]; exact fits_of_lt_bankSz hB.w_ge (by omega))
      (by rw [hR8_SL]; exact fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; dsimp [qLen] at *; omega))
      (by
        rw [hR8_DB, hR8_SL]
        simp only [List.length_singleton]
        have hMo := wordsFor_mono M.w (show 1 + qLen ≤ 1 + qLen + 512 by omega)
        exact fits_of_lt_bankSz hB.w_ge (by omega))
      (by dsimp [c8]; rw [hR8_SL]; have := hB.step_ge; omega)
  have hUnpQ : unpackWords M.w c8.data.mem 1 qLen = BitCodec.encode gq := by
    rw [hMem8]
    have hOutQ : unpackWords M.w (writeWords c₀.data.mem M.outBase (packBits M.w [true])) 1 qLen =
        unpackWords M.w c₀.data.mem 1 qLen := by
      refine unpackWords_congr M.w 1 qLen fun j hj => ?_
      apply writeWords_out
      rw [packBits_singleton_true hw0, List.length_singleton]
      omega
    rw [hOutQ]
    have hEq1 : unpackWords M.w c₀.data.mem 1 qLen =
        unpackWords M.w (writeWords snap.data.mem 1 (packBits M.w (BitCodec.encode gq))) 1 qLen :=
      unpackWords_congr M.w 1 qLen fun j _ => writeWords_cons_ne0 _ _ _ (by omega)
    rw [hEq1]
    exact unpackWords_writeWords_packBits hw0 snap.data.mem 1 (BitCodec.encode gq)
  have hLenPre8 : (([.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
      .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne,
      .const rDstLen 1] : RAMProgram rPrepend)).length = 8 := rfl
  have hp30 : p[30]? = some (.const rSrcBase M.idsBase) := by
    rw [hpPre 30 (by decide)]
    unfold handleProg
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [hLenPre8]; omega), hLenPre8,
      List.getElem?_append_right (by simp [streamAppendCode_length])]
    simp [streamAppendCode_length]
  have hp31 : p[31]? = some (.const rSrcLen 512) := by
    rw [hpPre 31 (by decide)]
    unfold handleProg
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [hLenPre8]; omega), hLenPre8,
      List.getElem?_append_right (by simp [streamAppendCode_length])]
    simp [streamAppendCode_length]
  let c31 : RAMCfg rPrepend := ⟨31, c30.data.set rSrcBase M.idsBase, c30.time + 1, 0, c30.touched⟩
  let c32 : RAMCfg rPrepend := ⟨32, c31.data.set rSrcLen 512, c30.time + 2, 0, c30.touched⟩
  have hT30 : c30.time ≤ 21 * qLen + 10 := by
    dsimp [c8] at ht30; rw [hR8_SL] at ht30; omega
  have hs30 : ramExec (spec := spec) M.w p M.tStep c30 = ramExec (spec := spec) M.w p M.tStep c31 := by
    have h := exec_const (spec := spec) (maxTime := M.tStep) c30 (by rw [hpc30]; exact hp30)
      (fits_of_lt_bankSz hB.w_ge hIds_lt) (by have := hB.step_ge; omega)
    simpa [c31, hpc30, hq30] using h
  have hs31 : ramExec (spec := spec) M.w p M.tStep c31 = ramExec (spec := spec) M.w p M.tStep c32 := by
    have h := exec_const (spec := spec) (maxTime := M.tStep) c31 hp31 hFit512
      (by dsimp [c31]; have := hB.step_ge; omega)
    simpa [c32, c31] using h
  have hProg32 : ProgAt p 32
      (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32) := by
    intro i hi
    rw [hpPre (32 + i) (by rw [streamAppendCode_length] at hi; omega)]
    have hPreLen : (([.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
        .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne,
        .const rDstLen 1] : RAMProgram rPrepend) ++
      streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
      ([.const rSrcBase M.idsBase, .const rSrcLen 512] : RAMProgram rPrepend)).length = 32 := by
      simp [streamAppendCode_length]
    have hA : ProgAt (handleProg M) 32
        (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32) := by
      have hRearr :
          (([.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
              .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne,
              .const rDstLen 1] : RAMProgram rPrepend) ++
            streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
            ([.const rSrcBase M.idsBase, .const rSrcLen 512] : RAMProgram rPrepend)) ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32 ++
          ([.const rAnsBase M.ansBase, .query rDstBase rDstLen rAnsBase rAnsLen,
              .copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff,
              .const rDstBase M.retBase] ++
            bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59 ++
            [.halt rDstBase rDstLen]) =
          handleProg M := by
        unfold handleProg; simp [List.append_assoc]
      rw [← hRearr]
      exact progAt_of_append hPreLen.symm
    exact hA i hi
  have hR32_Z : c32.data.regs rZero = 0 := by
    simp [c32, c31, RAMData.set, hrg30 rZero (by decide), hR8_Z]
  have hR32_O : c32.data.regs rOne = 1 := by
    simp [c32, c31, RAMData.set, hrg30 rOne (by decide), hR8_O]
  have hR32_W : c32.data.regs rW = M.w := by
    simp [c32, c31, RAMData.set, hrg30 rW (by decide), hR8_W]
  have hR32_SB : c32.data.regs rSrcBase = M.idsBase := by simp [c32, c31, RAMData.set]
  have hR32_SL : c32.data.regs rSrcLen = 512 := by simp [c32, c31, RAMData.set]
  have hR32_DB : c32.data.regs rDstBase = M.outBase := by
    simp [c32, c31, RAMData.set, hrg30 rDstBase (by decide), hR8_DB]
  have hR32_DL : c32.data.regs rDstLen = (true :: BitCodec.encode gq).length := by
    have h1 : c32.data.regs rDstLen = c30.data.regs rDstLen := by simp [c32, c31, RAMData.set]
    rw [h1, hdl30, hR8_SL]
    change 1 + (BitCodec.encode gq).length = (BitCodec.encode gq).length + 1
    omega
  have hMem32 : c32.data.mem =
      writeWords c₀.data.mem M.outBase (packBits M.w (true :: BitCodec.encode gq)) := by
    change c30.data.mem = _
    rw [hmem30, hR8_DB, hR8_SB, hR8_SL, hUnpQ]
    rfl
  have hDisj2 : M.idsBase + wordsFor M.w 512 ≤ M.outBase := by
    unfold PrependIdsParams.outBase; omega
  obtain ⟨c54, hc54, hpc54, hdl54, hmem54, hq54, htc54, ht54, hrg54⟩ :=
    streamAppendCode_exec (spec := spec) (w := M.w) (maxTime := M.tStep)
      hw0 prepend_streamAppendRegs hProg32 c₀.data.mem (true :: BitCodec.encode gq) c32 rfl
      hR32_Z hR32_O hR32_W hR32_DL
      (by rw [hR32_DB]; exact hMem32)
      (Or.inl (by rw [hR32_SB, hR32_SL, hR32_DB]; exact hDisj2))
      (by rw [hR32_SL]; exact hFit512)
      (by rw [hR32_SB, hR32_SL]; exact fits_of_lt_bankSz hB.w_ge (by omega))
      (by rw [hR32_SL]; exact fits_of_lt_bankSz hB.w_ge (by
        simp only [List.length_cons]; have := hB.bits_lt; omega))
      (by
        rw [hR32_DB, hR32_SL]
        simp only [List.length_cons]
        have hEq : qLen + 1 + 512 = 1 + qLen + 512 := by omega
        rw [hEq]
        exact fits_of_lt_bankSz hB.w_ge hOutEnd_lt)
      (by dsimp [c32]; rw [hR32_SL]; omega)
  have hUnpIds : unpackWords M.w c32.data.mem M.idsBase 512 = BitCodec.encode ids := by
    rw [hMem32]
    have hOutIds : unpackWords M.w
        (writeWords c₀.data.mem M.outBase (packBits M.w (true :: BitCodec.encode gq))) M.idsBase 512 =
        unpackWords M.w c₀.data.mem M.idsBase 512 := by
      refine unpackWords_congr M.w M.idsBase 512 fun j hj => ?_
      apply writeWords_out; omega
    rw [hOutIds]
    have hInIds : unpackWords M.w c₀.data.mem M.idsBase 512 =
        unpackWords M.w snap.data.mem M.idsBase 512 := by
      refine unpackWords_congr M.w M.idsBase 512 fun j hj => ?_
      apply writeWords_out
      simp only [List.length_cons, hPBL]
      unfold PrependIdsParams.idsBase PrependIdsParams.inEnd
      omega
    rw [hInIds, hInv.1]
  have hp54 : p[54]? = some (.const rAnsBase M.ansBase) := by
    rw [hpPre 54 (by decide)]
    have hRearr :
        (([.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
            .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne,
            .const rDstLen 1] : RAMProgram rPrepend) ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
          [.const rSrcBase M.idsBase, .const rSrcLen 512] ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32) ++
        [.const rAnsBase M.ansBase, .query rDstBase rDstLen rAnsBase rAnsLen,
          .copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff,
          .const rDstBase M.retBase] ++
        (bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59 ++
          [.halt rDstBase rDstLen]) = handleProg M := by
      unfold handleProg; simp [List.append_assoc]
    rw [← hRearr, List.append_assoc, List.getElem?_append_right (by simp [streamAppendCode_length])]
    simp [streamAppendCode_length]
  let c55 : RAMCfg rPrepend := ⟨55, c54.data.set rAnsBase M.ansBase, c54.time + 1, 0, c54.touched⟩
  have hT54 : c54.time ≤ 21 * qLen + 10766 := by
    dsimp [c32] at ht54; rw [hR32_SL] at ht54; omega
  have hs54 : ramExec (spec := spec) M.w p M.tStep c54 = ramExec (spec := spec) M.w p M.tStep c55 := by
    have h := exec_const (spec := spec) (maxTime := M.tStep) c54 (by rw [hpc54]; exact hp54)
      (fits_of_lt_bankSz hB.w_ge hAns_lt) (by have := hB.step_ge; omega)
    simpa [c55, hpc54, hq54] using h
  have hMem55 : c55.data.mem =
      writeWords c₀.data.mem M.outBase
        (packBits M.w (true :: (BitCodec.encode gq ++ BitCodec.encode ids))) := by
    change c54.data.mem = _
    rw [hmem54, hR32_DB, hR32_SB, hR32_SL, hUnpIds]
    rfl
  refine ⟨c₀, c55, hLoad,
    hs0.trans (hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans (hs7.trans
      (hc30.trans (hs30.trans (hs31.trans (hc54.trans hs54))))))))))),
    rfl,
    by simp [c55, RAMData.set, hrg54 rZero (by decide), hR32_Z],
    by simp [c55, RAMData.set, hrg54 rOne (by decide), hR32_O],
    by simp [c55, RAMData.set, hrg54 rW (by decide), hR32_W],
    by simp [c55, RAMData.set, hrg54 rDstBase (by decide), hR32_DB],
    by
      simp only [c55, RAMData.set, Function.update_of_ne (show rDstLen ≠ rAnsBase by decide),
        hdl54, hR32_SL, List.length_cons]
      omega,
    by simp [c55, RAMData.set],
    ?_, ?_, rfl, by dsimp [c55]; omega, ?_⟩
  · rw [hMem55]
    have hL : 1 + (BitCodec.encode gq).length + 512 =
        (true :: (BitCodec.encode gq ++ BitCodec.encode ids)).length := by
      simp only [List.length_cons, List.length_append, encode_ids_len]; omega
    rw [hL]
    exact unpackWords_writeWords_packBits hw0 c₀.data.mem M.outBase _
  · rw [hMem55]
    have hOutIds : unpackWords M.w
        (writeWords c₀.data.mem M.outBase
          (packBits M.w (true :: (BitCodec.encode gq ++ BitCodec.encode ids)))) M.idsBase 512 =
        unpackWords M.w c₀.data.mem M.idsBase 512 := by
      refine unpackWords_congr M.w M.idsBase 512 fun j hj => ?_
      apply writeWords_out; omega
    rw [hOutIds]
    have hInIds : unpackWords M.w c₀.data.mem M.idsBase 512 =
        unpackWords M.w snap.data.mem M.idsBase 512 := by
      refine unpackWords_congr M.w M.idsBase 512 fun j hj => ?_
      apply writeWords_out
      simp only [List.length_cons, hPBL]
      unfold PrependIdsParams.idsBase PrependIdsParams.inEnd; omega
    rw [hInIds, hInv.1]
  · intro a ha
    have ha54 := htc54 ha
    rw [hR32_SB, hR32_SL, hR32_DB] at ha54
    simp only [Finset.mem_union, Finset.mem_Ico, List.length_cons] at ha54
    rcases ha54 with (ha32 | ⟨_, haIds⟩) | ⟨_, haOut⟩
    · have ha30 := htc30 ha32
      rw [hR8_SB, hR8_SL, hR8_DB] at ha30
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_range,
        c8, c7, c₀, List.length_singleton] at ha30
      rcases ha30 with (((rfl | rfl | (haS | haR)) | ⟨_, haSrc⟩) | ⟨_, haO1⟩)
      · exact hOut_lt
      · omega
      · exact hInv.2 a haS
      · have := hB.mem_lt
        unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase
          PrependIdsParams.outBase PrependIdsParams.idsBase PrependIdsParams.inEnd at this
        omega
      · omega
      · have hMo := wordsFor_mono M.w (show 1 + qLen ≤ 1 + qLen + 512 by omega)
        omega
    · omega
    · have hEq : qLen + 1 + 512 = 1 + qLen + 512 := by omega
      rw [hEq] at haOut; omega

private theorem shortAns_lift_inr {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (q : (MultiSlotWireGA Pt ℓ).Domain) (a : (MultiSlotWireGA Pt ℓ).Range q)
    (h : ShortAnsAt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) q a) :
    ShortAnsAt (sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ)
      (ansBudgetSum bPrim (multiSlotWireAnsBudget ℓ)) (.inr q) a := by
  dsimp only [ShortAnsAt, ansBudgetSum] at h ⊢
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q', (MultiSlotWireGA Pt ℓ).Range q')).length ≤
    (true :: BitCodec.encode q).length + multiSlotWireAnsBudget ℓ q
  simp only [List.length_cons]
  omega

/-- Full `handleProg M` execution under `restrictAnsAt` (both directly and after `simPrimAdv`):
executes one `.inr (prependIdsSlotQ ids gq)` query and halts with `BitCodec.encode ans` while
preserving `LoopInv M ids`. -/
private theorem handleProg_exec_restricted {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hLawPt : LawfulBitCodec Pt)
    (M : PrependIdsParams) {bPrim : (sessPrimSpec M.ℓ Pt).Domain → ℕ}
    {n_red : ℕ} (hB : M.BoundsOK) (ids : IdentityKey × IdentityKey)
    (snap : RAMSnapshot rPrepend) (hInv : LoopInv M ids snap)
    (gq : (SlotG Pt M.ℓ).Domain) (_hqPred : sessSlotQPred M.ℓ n_red gq)
    (hqFit : (BitCodec.encode gq).length ≤ M.n_in)
    (hAnsCap : multiSlotWireAnsBudget M.ℓ (prependIdsSlotQ ids gq) ≤ M.maxAns) :
    let spec := sessPrimSpec M.ℓ Pt + MultiSlotWireGA Pt M.ℓ
    let ansB := ansBudgetSum bPrim (multiSlotWireAnsBudget M.ℓ)
    ∃ c₀ : RAMCfg rPrepend,
      ramLoad M.w snap (BitCodec.encode gq) = some c₀ ∧
      ∃ f_end : { a : spec.Range (.inr (prependIdsSlotQ ids gq)) //
            ShortAnsAt spec ansB (.inr (prependIdsSlotQ ids gq)) a } → RAMCfg rPrepend,
        (simulateQ (restrictAnsAt (spec := spec) ansB)
          (ramExec (spec := spec) M.w (handleProg M) M.tStep c₀) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB)
            (.inr (.inr (prependIdsSlotQ ids gq))) :
            OracleComp (unifSpec + specAnsAt spec ansB) _) >>= fun sub =>
          pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
            (multiWireToSlotAns sub.1), f_end sub)))) ∧
        (∀ (primImpl : QueryImpl (sessPrimSpec M.ℓ Pt) ProbComp) (qRem' : ℕ),
          simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
            (simulateQ (simPrimAdv primImpl (MultiSlotWireGA Pt M.ℓ))
              ((simulateQ (MainSecurity.capImpl
                  (CryptoVerification.E2E.RAM.advCls M.ℓ Pt (MultiSlotWireGA Pt M.ℓ).Domain)
                  (CryptoVerification.E2E.RAM.advDflt M.ℓ Pt (MultiSlotWireGA Pt M.ℓ)))
                (ramExec (spec := spec) M.w (handleProg M) M.tStep c₀)).run ![qRem' + 1, 0])) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
              (multiSlotWireAnsBudget M.ℓ)) (.inr (prependIdsSlotQ ids gq)) :
            OracleComp (unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
              (multiSlotWireAnsBudget M.ℓ)) _) >>= fun sub =>
            pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
              (multiWireToSlotAns sub.1),
              f_end ⟨sub.1, shortAns_lift_inr (prependIdsSlotQ ids gq) sub.1 sub.2⟩), ![qRem', 0]))) ∧
        ∀ sub,
          (f_end sub).time ≤ M.tStep ∧
          (f_end sub).queries = 1 ∧
          LoopInv M ids ⟨(f_end sub).data, (f_end sub).touched⟩ := by
  intro spec ansB
  have hw0 : 0 < M.w := by have := hB.w_ge; omega
  obtain ⟨c₀, c55, hLoad, hPre, hpc55, hZ55, hO55, hW55, hDB55, hDL55, hAB55, hUnpOut,
    hUnpIds55, hq55, ht55, htc55⟩ :=
    handleProg_preQuery_exec (spec := spec) M hB ids snap hInv gq hqFit (handleProg M)
      (fun _ _ => rfl)
  let qLen := (BitCodec.encode gq).length
  let qOutLen := 1 + qLen + 512
  have hWF_qOut : wordsFor M.w qOutLen ≤ M.n_in + 513 := by
    have := wordsFor_le_self M.w qOutLen; omega
  have hOutEnd_lt : M.outBase + wordsFor M.w qOutLen < bankSz M.w := by
    have hMo := wordsFor_mono M.w (show qOutLen ≤ M.n_in + 513 by omega)
    have := hB.mem_lt
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase at this
    omega
  have hRet_lt : M.retBase < bankSz M.w := by
    have := hB.mem_lt; unfold PrependIdsParams.memEnd at this; omega
  have hTailProg : ∀ i (hi : i < 5), (handleProg M)[54 + i]? = some ([
      .const rAnsBase M.ansBase, .query rDstBase rDstLen rAnsBase rAnsLen,
      .copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff,
      .const rDstBase M.retBase ][i]) := fun i hi => by
    have hRearr :
        ([.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
            .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne,
            .const rDstLen 1] ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
          [.const rSrcBase M.idsBase, .const rSrcLen 512] ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32) ++
        [.const rAnsBase M.ansBase, .query rDstBase rDstLen rAnsBase rAnsLen,
          .copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff,
          .const rDstBase M.retBase] ++
        (bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59 ++
          [.halt rDstBase rDstLen]) = handleProg M := by
      unfold handleProg; simp [List.append_assoc]
    rw [← hRearr, List.append_assoc,
      List.getElem?_append_right (by simp [streamAppendCode_length])]
    have hSub : 54 + i - 54 = i := by omega
    simp only [List.length_append, List.length_cons, List.length_nil, streamAppendCode_length]
    rw [show 8 + 22 + 2 + 22 = 54 by decide, hSub, List.getElem?_append_left (by simpa using hi),
      List.getElem?_eq_getElem]
  have hp55 : (handleProg M)[55]? = some (.query rDstBase rDstLen rAnsBase rAnsLen) :=
    hTailProg 1 (by decide)
  have hp56 : (handleProg M)[56]? = some (.copy rSrcOff rDstLen) := hTailProg 2 (by decide)
  have hp57 : (handleProg M)[57]? = some (.bin .sub rSrcLen rAnsLen rSrcOff) :=
    hTailProg 3 (by decide)
  have hp58 : (handleProg M)[58]? = some (.const rDstBase M.retBase) := hTailProg 4 (by decide)
  have hProg59 : ProgAt (handleProg M) 59
      (bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59) := by
    have hRearr :
        ([.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
            .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne,
            .const rDstLen 1] ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
          [.const rSrcBase M.idsBase, .const rSrcLen 512] ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32 ++
          [.const rAnsBase M.ansBase, .query rDstBase rDstLen rAnsBase rAnsLen,
            .copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff,
            .const rDstBase M.retBase]) ++
        bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59 ++
        [.halt rDstBase rDstLen] = handleProg M := by
      unfold handleProg; simp [List.append_assoc]
    rw [← hRearr]
    exact progAt_of_append (by simp [streamAppendCode_length])
  have hp83 : (handleProg M)[83]? = some (.halt rDstBase rDstLen) := by
    have hRearr :
        ([.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
            .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne,
            .const rDstLen 1] ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
          [.const rSrcBase M.idsBase, .const rSrcLen 512] ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32 ++
          [.const rAnsBase M.ansBase, .query rDstBase rDstLen rAnsBase rAnsLen,
            .copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff,
            .const rDstBase M.retBase] ++
          bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59) ++
        [.halt rDstBase rDstLen] = handleProg M := by
      unfold handleProg; simp [List.append_assoc]
    rw [← hRearr, List.getElem?_append_right (by simp [streamAppendCode_length, bitSlicePackCode_length])]
    simp [streamAppendCode_length, bitSlicePackCode_length]
  have hDec : BitCodec.decode (α := spec.Domain)
      (true :: (BitCodec.encode gq ++ BitCodec.encode ids)) =
      some (.inr (prependIdsSlotQ ids gq), []) := by
    have hLawG := lawful_multiSlotWireGA_domain Pt M.ℓ hLawPt (prependIdsSlotQ ids gq) []
    rw [List.append_nil, encode_prependIdsSlotQ] at hLawG
    change Option.map (fun p => (Sum.inr p.1, p.2))
      (BitCodec.decode (α := (MultiSlotWireGA Pt M.ℓ).Domain)
        (BitCodec.encode gq ++ BitCodec.encode ids)) = _
    rw [hLawG]; rfl
  have hStepGe := hB.step_ge
  have hPost : ∀ sub : { a : spec.Range (.inr (prependIdsSlotQ ids gq)) //
      ShortAnsAt spec ansB (.inr (prependIdsSlotQ ids gq)) a },
      let bits := BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), sub.1⟩ :
        Σ q' : spec.Domain, spec.Range q')
      let ws := packBits M.w bits
      let c56 : RAMCfg rPrepend :=
        { pc := 56
          data := ⟨Function.update c55.data.regs rAnsLen bits.length,
            writeWords c55.data.mem M.ansBase ws⟩
          time := c55.time + 1 + wordsFor M.w qOutLen + ws.length
          queries := 1
          touched := c55.touched ∪ Finset.Ico M.outBase (M.outBase + wordsFor M.w qOutLen) ∪
            Finset.Ico M.ansBase (M.ansBase + ws.length) }
      ∃ cEnd : RAMCfg rPrepend,
        ramExec (spec := spec) M.w (handleProg M) M.tStep c56 =
          pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
            (multiWireToSlotAns sub.1), cEnd)) ∧
        cEnd.time ≤ M.tStep ∧
        cEnd.queries = 1 ∧
        LoopInv M ids ⟨cEnd.data, cEnd.touched⟩ := by
    intro sub bits ws c56
    let ansBits := @BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
      (multiWireToSlotAns sub.1)
    have hBitsEq : bits = (true :: (BitCodec.encode gq ++ BitCodec.encode ids)) ++ ansBits :=
      encode_sigma_inr_prependIdsSlotQ ids gq sub.1
    have hAnsLe : ansBits.length ≤ M.maxAns :=
      (shortAns_inr_multiSlotWire_len ids gq sub.1 sub.2).trans hAnsCap
    have hBitsLen : bits.length = qOutLen + ansBits.length := by
      rw [hBitsEq, List.length_append, List.length_cons, List.length_append, encode_ids_len]
      dsimp [qOutLen, qLen]; omega
    have hWsLen : ws.length = wordsFor M.w (qOutLen + ansBits.length) := by
      dsimp [ws]; rw [packBits_length hw0, hBitsLen]
    have hAnsEnd_lt : M.ansBase + ws.length < bankSz M.w := by
      rw [hWsLen]
      have hMo := wordsFor_mono M.w (show qOutLen + ansBits.length ≤ M.n_in + 513 + M.maxAns by omega)
      have := hB.mem_lt; unfold PrependIdsParams.memEnd PrependIdsParams.retBase at this; omega
    have hRetEnd_lt : M.retBase + wordsFor M.w ansBits.length < bankSz M.w := by
      have hMo := wordsFor_mono M.w hAnsLe
      have := hB.mem_lt; unfold PrependIdsParams.memEnd at this; omega
    have hWF_qOut64 : wordsFor M.w qOutLen ≤ M.n_in / 64 + 10 := by
      unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      have h1 : (qOutLen + M.w - 1) / M.w ≤ (qOutLen + 63) / 64 + 1 := by
        have : (qOutLen + M.w - 1) / M.w ≤ qOutLen / M.w + 1 := by
          rw [show qOutLen + M.w - 1 = qOutLen + (M.w - 1) by omega]
          have : qOutLen + (M.w - 1) < (qOutLen / M.w + 2) * M.w := by
            have := Nat.lt_div_mul_add (a := qOutLen) (b := M.w) hw0
            rw [Nat.add_mul]
            omega
          exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw0).2 this)
        have h2 := Nat.div_le_div_left (a := qOutLen) hB.w_ge (by decide)
        omega
      omega
    have hWF_ans64 : wordsFor M.w (qOutLen + ansBits.length) ≤ (M.n_in + M.maxAns) / 64 + 12 := by
      unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      have h1 : (qOutLen + ansBits.length + M.w - 1) / M.w ≤
          (qOutLen + ansBits.length) / M.w + 1 := by
        have : qOutLen + ansBits.length + M.w - 1 <
            ((qOutLen + ansBits.length) / M.w + 2) * M.w := by
          have := Nat.lt_div_mul_add (a := qOutLen + ansBits.length) (b := M.w) hw0
          rw [Nat.add_mul]; omega
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw0).2 this)
      have h2 := Nat.div_le_div_left (a := qOutLen + ansBits.length) hB.w_ge (by decide)
      omega
    have hWF_ret64 : wordsFor M.w ansBits.length ≤ M.maxAns / 64 + 2 := by
      unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      have h1 : (ansBits.length + M.w - 1) / M.w ≤ ansBits.length / M.w + 1 := by
        have : ansBits.length + M.w - 1 < (ansBits.length / M.w + 2) * M.w := by
          have := Nat.lt_div_mul_add (a := ansBits.length) (b := M.w) hw0
          rw [Nat.add_mul]; omega
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw0).2 this)
      have h2 := Nat.div_le_div_left (a := ansBits.length) hB.w_ge (by decide)
      omega
    have hT56 : c56.time ≤ 21 * M.n_in + M.n_in / 32 + M.maxAns / 64 + 10900 := by
      dsimp [c56]; rw [hWsLen]; omega
    let c57 : RAMCfg rPrepend := ⟨57, c56.data.set rSrcOff qOutLen, c56.time + 1, 1, c56.touched⟩
    let c58 : RAMCfg rPrepend := ⟨58, c57.data.set rSrcLen ansBits.length, c56.time + 2, 1, c56.touched⟩
    let c59 : RAMCfg rPrepend := ⟨59, c58.data.set rDstBase M.retBase, c56.time + 3, 1, c56.touched⟩
    have hs56 : ramExec (spec := spec) M.w (handleProg M) M.tStep c56 =
        ramExec (spec := spec) M.w (handleProg M) M.tStep c57 := by
      have hDL56 : c56.data.regs rDstLen = qOutLen := by
        simp [c56, hDL55, qOutLen, qLen]
      exact exec_copy (spec := spec) c56 hp56 hDL56 (by dsimp [c56]; omega)
    have hs57 : ramExec (spec := spec) M.w (handleProg M) M.tStep c57 =
        ramExec (spec := spec) M.w (handleProg M) M.tStep c58 := by
      have hAL57 : c57.data.regs rAnsLen = qOutLen + ansBits.length := by
        simp [c57, c56, RAMData.set, hBitsLen]
      have hSO57 : c57.data.regs rSrcOff = qOutLen := by simp [c57, RAMData.set]
      have hSub : qOutLen + ansBits.length - qOutLen = ansBits.length := by omega
      have hFitA : Fits M.w ansBits.length := fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
      exact exec_bin (spec := spec) c57 hp57 (by dsimp [RAMBinOp.eval]; rw [hAL57, hSO57, hSub])
        hFitA (by dsimp [c57, c56]; omega)
    have hs58 : ramExec (spec := spec) M.w (handleProg M) M.tStep c58 =
        ramExec (spec := spec) M.w (handleProg M) M.tStep c59 := by
      exact exec_const (spec := spec) c58 hp58
        (fits_of_lt_bankSz hB.w_ge hRet_lt) (by dsimp [c58, c56]; omega)
    have hR59_Z : c59.data.regs rZero = 0 := by simp [c59, c58, c57, c56, RAMData.set, hZ55]
    have hR59_O : c59.data.regs rOne = 1 := by simp [c59, c58, c57, c56, RAMData.set, hO55]
    have hR59_W : c59.data.regs rW = M.w := by simp [c59, c58, c57, c56, RAMData.set, hW55]
    have hR59_AB : c59.data.regs rAnsBase = M.ansBase := by
      simp [c59, c58, c57, c56, RAMData.set, hAB55]
    have hR59_SO : c59.data.regs rSrcOff = qOutLen := by simp [c59, c58, c57, RAMData.set]
    have hR59_SL : c59.data.regs rSrcLen = ansBits.length := by simp [c59, c58, RAMData.set]
    have hR59_DB : c59.data.regs rDstBase = M.retBase := by simp [c59, RAMData.set]
    have hDisj3 : M.ansBase + wordsFor M.w (qOutLen + ansBits.length) ≤ M.retBase := by
      unfold PrependIdsParams.retBase
      have hMo := wordsFor_mono M.w (show qOutLen + ansBits.length ≤ M.n_in + 513 + M.maxAns by omega)
      omega
    obtain ⟨c83, hc83, hpc83, hdl83, hmem83, hq83, htc83, ht83, hrg83⟩ :=
      bitSlicePackCode_exec (spec := spec) (w := M.w) (maxTime := M.tStep)
        hw0 prepend_bitSliceRegs hProg59 c59 rfl hR59_Z hR59_O hR59_W
        (Or.inl (by rw [hR59_AB, hR59_SO, hR59_SL, hR59_DB]; exact hDisj3))
        (by rw [hR59_SO, hR59_SL]; exact fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega))
        (by rw [hR59_AB, hR59_SO, hR59_SL]; rw [← hWsLen]; exact fits_of_lt_bankSz hB.w_ge hAnsEnd_lt)
        (by rw [hR59_SL]; exact fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega))
        (by rw [hR59_DB, hR59_SL]; exact fits_of_lt_bankSz hB.w_ge hRetEnd_lt)
        (by dsimp [c59]; rw [hR59_SL]; omega)
    have hSliceEq : (unpackWords M.w c59.data.mem M.ansBase (qOutLen + ansBits.length)).drop qOutLen =
        ansBits := by
      have hM59 : c59.data.mem = writeWords c55.data.mem M.ansBase (packBits M.w bits) := rfl
      rw [hM59, ← hBitsLen, unpackWords_writeWords_packBits hw0, hBitsEq]
      have hPreL : (true :: (BitCodec.encode gq ++ BitCodec.encode ids)).length = qOutLen := by
        simp only [List.length_cons, List.length_append, encode_ids_len, qOutLen, qLen]; omega
      rw [List.drop_append, ← hPreL, List.drop_length, Nat.sub_self, List.drop_zero,
        List.nil_append]
    have hDB83 : c83.data.regs rDstBase = M.retBase := by
      rw [hrg83 rDstBase (by decide), hR59_DB]
    have hDL83 : c83.data.regs rDstLen = ansBits.length := by rw [hdl83, hR59_SL]
    have hUnpRet : unpackWords M.w c83.data.mem M.retBase ansBits.length = ansBits := by
      rw [hmem83, hR59_DB, hR59_AB, hR59_SO, hR59_SL, hSliceEq]
      exact unpackWords_writeWords_packBits hw0 c59.data.mem M.retBase ansBits
    let cEnd : RAMCfg rPrepend :=
      { c83 with
        time := c83.time + 1 + wordsFor M.w ansBits.length
        touched := c83.touched ∪ Finset.Ico M.retBase (M.retBase + wordsFor M.w ansBits.length) }
    have hTEnd : cEnd.time ≤ M.tStep := by
      dsimp [cEnd]; dsimp [c59] at ht83; rw [hR59_SL] at ht83; omega
    have hHalt : ramExec (spec := spec) M.w (handleProg M) M.tStep c83 =
        pure (some (ansBits, cEnd)) := by
      have hStep : ramStep (spec := spec) M.w RAMMacros.none (handleProg M) c83 =
          pure (.halt ansBits cEnd) := by
        unfold ramStep
        rw [hpc83, hp83]
        dsimp only
        rw [hDB83, hDL83]
        simp only [fits_of_lt_bankSz hB.w_ge hRetEnd_lt, hUnpRet, ↓reduceIte, cEnd, hpc83]
      exact ramExec_det_halt (spec := spec) (by rw [hpc83]; exact hp83)
        (by dsimp only [ramInstrPreCost]; rw [hDL83]; dsimp [cEnd] at hTEnd; omega) hStep hTEnd
    refine ⟨cEnd, hs56.trans (hs57.trans (hs58.trans (hc83.trans hHalt))), hTEnd,
      by dsimp [cEnd]; exact hq83, ?_, ?_⟩
    · dsimp [cEnd]
      rw [hmem83, hR59_DB, hR59_AB, hR59_SO, hR59_SL]
      have h1 : unpackWords M.w (writeWords c59.data.mem M.retBase
            (packBits M.w ((unpackWords M.w c59.data.mem M.ansBase (qOutLen + ansBits.length)).drop qOutLen)))
            M.idsBase 512 =
          unpackWords M.w c59.data.mem M.idsBase 512 := by
        refine unpackWords_congr M.w M.idsBase 512 fun j hj => ?_
        apply writeWords_out
        unfold PrependIdsParams.retBase PrependIdsParams.ansBase PrependIdsParams.outBase; omega
      rw [h1]
      have h2 : unpackWords M.w (writeWords c55.data.mem M.ansBase ws) M.idsBase 512 =
          unpackWords M.w c55.data.mem M.idsBase 512 := by
        refine unpackWords_congr M.w M.idsBase 512 fun j hj => ?_
        apply writeWords_out
        unfold PrependIdsParams.ansBase PrependIdsParams.outBase; omega
      exact h2.trans hUnpIds55
    · intro a ha
      dsimp [cEnd] at ha
      simp only [Finset.mem_union, Finset.mem_Ico] at ha
      rcases ha with ha83 | ⟨_, haR⟩
      · have ha59 := htc83 ha83
        rw [hR59_AB, hR59_SO, hR59_SL, hR59_DB] at ha59
        simp only [Finset.mem_union, Finset.mem_Ico, c59, c56] at ha59
        rcases ha59 with (((ha55 | ⟨_, haO⟩) | ⟨_, haA⟩) | ⟨_, haA2⟩) | ⟨_, haR2⟩
        · exact htc55 a ha55
        · omega
        · omega
        · rw [← hWsLen] at haA2; omega
        · omega
      · omega
  let f_end : { a : spec.Range (.inr (prependIdsSlotQ ids gq)) //
        ShortAnsAt spec ansB (.inr (prependIdsSlotQ ids gq)) a } → RAMCfg rPrepend :=
    fun sub => (hPost sub).choose
  have hT55_lt : c55.time < M.tStep := by omega
  have hPre55 : c55.time + (1 + wordsFor M.w qOutLen) ≤ M.tStep := by
    have := wordsFor_le_self M.w qOutLen; omega
  have hExecBody :
      ramExec (spec := spec) M.w (handleProg M) M.tStep c₀ =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr (.inr (prependIdsSlotQ ids gq))) :
          OracleComp (unifSpec + spec) _) >>= fun ans =>
        let bits := BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), ans⟩ :
          Σ q' : spec.Domain, spec.Range q')
        let ws := packBits M.w bits
        if Fits M.w bits.length ∧ Fits M.w (M.ansBase + ws.length) then
          if c55.time + 1 + wordsFor M.w qOutLen + ws.length ≤ M.tStep then
            ramExec (spec := spec) M.w (handleProg M) M.tStep
              { pc := 56
                data := ⟨Function.update c55.data.regs rAnsLen bits.length,
                  writeWords c55.data.mem M.ansBase ws⟩
                time := c55.time + 1 + wordsFor M.w qOutLen + ws.length
                queries := 1
                touched := c55.touched ∪ Finset.Ico M.outBase (M.outBase + wordsFor M.w qOutLen) ∪
                  Finset.Ico M.ansBase (M.ansBase + ws.length) }
          else pure none
        else pure none) := by
    rw [hPre, ramExec_step M.w (handleProg M) M.tStep c55 hT55_lt]
    unfold ramStepWithin ramStep
    rw [hpc55, hp55]
    dsimp only [ramInstrPreCost]
    have hPre55' : c55.time + (1 + wordsFor M.w (1 + (BitCodec.encode gq).length + 512)) ≤ M.tStep := hPre55
    have hOutEnd_lt' : M.outBase + wordsFor M.w (1 + (BitCodec.encode gq).length + 512) < bankSz M.w := hOutEnd_lt
    simp only [hDB55, hDL55, hAB55, hUnpOut, hDec, hPre55', ↓reduceIte,
      fits_of_lt_bankSz hB.w_ge hOutEnd_lt', bind_assoc]
    refine bind_congr fun ans => ?_
    dsimp only [qOutLen, qLen]
    by_cases hF : Fits M.w (BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), ans⟩ :
        Σ q' : spec.Domain, spec.Range q')).length ∧
      Fits M.w (M.ansBase + (packBits M.w (BitCodec.encode
        (⟨.inr (prependIdsSlotQ ids gq), ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length)
    · simp only [hF.1, hF.2, and_self, ↓reduceIte, pure_bind]
      by_cases hT : c55.time + 1 + wordsFor M.w (1 + (BitCodec.encode gq).length + 512) +
          (packBits M.w (BitCodec.encode
            (⟨.inr (prependIdsSlotQ ids gq), ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length ≤
          M.tStep
      · simp only [hT, ↓reduceIte, pure_bind, hq55]
      · simp only [hT, ↓reduceIte, pure_bind]
    · simp only [hF, ↓reduceIte, pure_bind]
  have hSubTail : ∀ sub : { a : spec.Range (.inr (prependIdsSlotQ ids gq)) //
        ShortAnsAt spec ansB (.inr (prependIdsSlotQ ids gq)) a },
      (let bits := BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), sub.1⟩ :
          Σ q' : spec.Domain, spec.Range q')
       let ws := packBits M.w bits
       if Fits M.w bits.length ∧ Fits M.w (M.ansBase + ws.length) then
         if c55.time + 1 + wordsFor M.w qOutLen + ws.length ≤ M.tStep then
           ramExec (spec := spec) M.w (handleProg M) M.tStep
             { pc := 56
               data := ⟨Function.update c55.data.regs rAnsLen bits.length,
                 writeWords c55.data.mem M.ansBase ws⟩
               time := c55.time + 1 + wordsFor M.w qOutLen + ws.length
               queries := 1
               touched := c55.touched ∪ Finset.Ico M.outBase (M.outBase + wordsFor M.w qOutLen) ∪
                 Finset.Ico M.ansBase (M.ansBase + ws.length) }
         else pure none
       else pure none) =
      pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
        (multiWireToSlotAns sub.1), f_end sub)) := by
    intro sub
    let bits := BitCodec.encode (⟨.inr (prependIdsSlotQ ids gq), sub.1⟩ :
      Σ q' : spec.Domain, spec.Range q')
    let ws := packBits M.w bits
    have hAnsLe : (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
        (multiWireToSlotAns sub.1)).length ≤
        M.maxAns := (shortAns_inr_multiSlotWire_len ids gq sub.1 sub.2).trans hAnsCap
    have hBitsLen : bits.length = qOutLen +
        (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
          (multiWireToSlotAns sub.1)).length := by
      dsimp [bits]
      rw [encode_sigma_inr_prependIdsSlotQ ids gq sub.1, List.length_append, List.length_cons,
        List.length_append, encode_ids_len]
      dsimp [qOutLen, qLen]; omega
    have hWsLen : ws.length = wordsFor M.w bits.length := packBits_length hw0 bits
    have hFitBits : Fits M.w bits.length := fits_of_lt_bankSz hB.w_ge (by have := hB.bits_lt; omega)
    have hAnsEnd_lt : M.ansBase + ws.length < bankSz M.w := by
      rw [hWsLen, hBitsLen]
      have hMo := wordsFor_mono M.w (show qOutLen +
        (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
          (multiWireToSlotAns sub.1)).length ≤
        M.n_in + 513 + M.maxAns by omega)
      have := hB.mem_lt; unfold PrependIdsParams.memEnd PrependIdsParams.retBase at this; omega
    have hT56 : c55.time + 1 + wordsFor M.w qOutLen + ws.length ≤ M.tStep := by
      have w1 := wordsFor_le_self M.w qOutLen
      have w2 := wordsFor_le_self M.w bits.length
      rw [hWsLen]; omega
    dsimp only
    dsimp only [bits, ws] at hFitBits hAnsEnd_lt hT56
    simp only [hFitBits, fits_of_lt_bankSz hB.w_ge hAnsEnd_lt, and_self, ↓reduceIte, hT56]
    exact (hPost sub).choose_spec.1
  refine ⟨c₀, hLoad, f_end, ?_, ?_, fun sub => (hPost sub).choose_spec.2⟩
  · rw [hExecBody, simulateQ_bind, simulateQ_spec_query]
    dsimp only [restrictAnsAt]
    rw [bind_map_left]
    refine bind_congr fun sub => ?_
    rw [hSubTail sub, simulateQ_pure]
  · intro primImpl qRem'
    have hNotEx : ¬ ∃ j : Fin 2,
        CryptoVerification.E2E.RAM.advCls M.ℓ Pt (MultiSlotWireGA Pt M.ℓ).Domain j
          (.inr (.inr (prependIdsSlotQ ids gq))) = true ∧ ![qRem' + 1, 0] j = 0 := by
      rintro ⟨j, hj1, hj2⟩
      fin_cases j <;> simp [CryptoVerification.E2E.RAM.advCls] at hj1 hj2
    have hDecCap : MainSecurity.capDec
        (CryptoVerification.E2E.RAM.advCls M.ℓ Pt (MultiSlotWireGA Pt M.ℓ).Domain)
        (.inr (.inr (prependIdsSlotQ ids gq))) ![qRem' + 1, 0] = ![qRem', 0] := by
      funext j
      fin_cases j <;> simp [MainSecurity.capDec, CryptoVerification.E2E.RAM.advCls]
    rw [hExecBody, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    dsimp only [MainSecurity.capImpl, StateT.run]
    simp only [hNotEx, ↓reduceIte, hDecCap, bind_map_left, simulateQ_bind, simulateQ_spec_query]
    dsimp only [simPrimAdv]
    rw [simulateQ_spec_query]
    dsimp only [restrictAnsAt]
    rw [bind_map_left]
    refine bind_congr fun sub => ?_
    rw [hSubTail ⟨sub.1, shortAns_lift_inr (prependIdsSlotQ ids gq) sub.1 sub.2⟩, simulateQ_pure]
    change simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
      (simulateQ (simPrimAdv primImpl (MultiSlotWireGA Pt M.ℓ))
        (StateT.run (pure _) ![qRem', 0])) = _
    rw [StateT.run_pure, simulateQ_pure, simulateQ_pure]

/-! ## §6. `RAMPhaseHaltsStepAt`, `RAMPhaseCanonQueriesWhere`, `StagePhaseQBound`, & `SessAdv1Spec` -/

private theorem card_le_of_forall_lt {s : Finset ℕ} {B : ℕ} (h : ∀ a ∈ s, a < B) :
    s.card ≤ B := by
  calc s.card ≤ (Finset.range B).card :=
        Finset.card_le_card fun a ha => Finset.mem_range.2 (h a ha)
    _ = B := Finset.card_range B

private theorem np_ramRunHaltsAt_to_main {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt
        spec w p maxTime Q S ansBudget memOK post fuel c →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c
  | 0, _, h => h
  | fuel + 1, c, h => by
      have hSupp : Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt
          (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) =
        supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := rfl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨h1, h2, h3, h4, h5, fun st hst => ?_⟩
      have hst' := h6 st (hSupp ▸ hst)
      cases st with
      | fault => exact hst'
      | next c' => exact np_ramRunHaltsAt_to_main spec hst'
      | halt _ _ => exact hst'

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

private def instrNoQuery {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ => false
  | _ => true

private theorem ramCanonQueriesWhere_of_noQuery {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ}
    (hNoQ : ∀ (pc : ℕ) (ins : RAMInstr r), p[pc]? = some ins → instrNoQuery ins = true) :
    ∀ fuel c, ramCanonQueriesWhere spec w qBufOK p maxTime ansB fuel c
  | 0, _ => trivial
  | fuel + 1, c => by
      refine ⟨?_, fun st _ => ?_⟩
      · rcases hp : p[c.pc]? with _ | ins
        · trivial
        · have h := hNoQ c.pc ins hp
          match ins with
          | .query _ _ _ _ => cases h
          | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _
          | .jump _ | .branch _ _ | .rand _ _ | .macro _ _ _ _ _ | .halt _ _ => trivial
      · cases st with
        | next c' => exact ramCanonQueriesWhere_of_noQuery hNoQ fuel c'
        | halt _ _ => trivial
        | fault => trivial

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
            have hSupp : RAMStep.next c' ∈
                support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) :=
              supportAnsAt_subset_support ansB _ hst
            unfold ramStepWithin ramStep at hSupp
            rcases hp : p[c.pc]? with _ | ins
            · rw [hp] at hSupp; simp at hSupp
            · have h := hGe c.pc hpc ins hp
              rw [hp] at hSupp
              by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime
              · simp only [hPre, ↓reduceIte] at hSupp
                match ins with
                | .query _ _ _ _ => cases h
                | .const _ v =>
                    by_cases hF : Fits w v <;> simp only [hF, ↓reduceIte, pure_bind] at hSupp
                    · by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT] at hSupp
                      rcases hSupp with rfl
                      exact ramCanonQueriesWhere_of_staysGe hGe fuel _ (by dsimp; omega)
                    · simp at hSupp
                | .copy _ _ | .load _ _ | .store _ _ =>
                    simp only [pure_bind] at hSupp
                    by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT] at hSupp
                    rcases hSupp with rfl
                    exact ramCanonQueriesWhere_of_staysGe hGe fuel _ (by dsimp; omega)
                | .bin f _ i j =>
                    by_cases hF : Fits w (f.eval (c.data.regs i) (c.data.regs j)) <;>
                      simp only [hF, ↓reduceIte, pure_bind] at hSupp
                    · by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT] at hSupp
                      rcases hSupp with rfl
                      exact ramCanonQueriesWhere_of_staysGe hGe fuel _ (by dsimp; omega)
                    · simp at hSupp
                | .jump t =>
                    simp only [instrStaysGe, decide_eq_true_eq] at h
                    simp only [pure_bind] at hSupp
                    by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT] at hSupp
                    rcases hSupp with rfl
                    exact ramCanonQueriesWhere_of_staysGe hGe fuel _ h
                | .branch cnd t =>
                    simp only [instrStaysGe, decide_eq_true_eq] at h
                    simp only [pure_bind] at hSupp
                    by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT] at hSupp
                    rcases hSupp with rfl
                    refine ramCanonQueriesWhere_of_staysGe hGe fuel _ ?_
                    dsimp only; split_ifs <;> omega
                | .rand _ _ =>
                    simp only [bind_assoc, mem_support_bind_iff] at hSupp
                    obtain ⟨v, _, hv⟩ := hSupp
                    by_cases hF : Fits w v.val
                    · simp only [hF, ↓reduceIte] at hv
                      by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT] at hv
                      rcases hv with rfl
                      exact ramCanonQueriesWhere_of_staysGe hGe fuel _ (by dsimp; omega)
                    · simp [hF] at hv
                | .macro _ ptr len _ _ =>
                    by_cases hF : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) <;>
                      simp [hF, RAMMacros.none] at hSupp
                | .halt ptr len =>
                    by_cases hF : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) <;>
                      simp only [hF, ↓reduceIte, pure_bind] at hSupp
                    · by_cases hT : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime <;>
                        simp [hT] at hSupp
                    · simp at hSupp
              · simp [hPre] at hSupp

private def instrIsDet {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ => false
  | .rand _ _ => false
  | .macro _ _ _ _ _ => false
  | _ => true

private theorem ramStepWithin_eq_pure_of_det {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    (hDet : ∀ (pc : ℕ) (ins : RAMInstr r), p[pc]? = some ins → instrIsDet ins = true)
    (c : RAMCfg r) :
    ∃ s : RAMStep r, ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure s := by
  unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | ins
  · exact ⟨.fault, rfl⟩
  · have hd := hDet c.pc ins hp
    by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime
    · simp only [hPre, ↓reduceIte]
      unfold ramStep; rw [hp]
      match ins with
      | .query _ _ _ _ => cases hd
      | .rand _ _ => cases hd
      | .macro _ _ _ _ _ => cases hd
      | .const d v =>
          by_cases hF : Fits w v <;> simp only [hF, ↓reduceIte, pure_bind]
          · by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT]
          · exact ⟨.fault, rfl⟩
      | .copy _ _ | .load _ _ | .store _ _ | .jump _ | .branch _ _ =>
          simp only [pure_bind]
          by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT]
      | .bin f d i j =>
          by_cases hF : Fits w (f.eval (c.data.regs i) (c.data.regs j)) <;>
            simp only [hF, ↓reduceIte, pure_bind]
          · by_cases hT : c.time + 1 ≤ maxTime <;> simp [hT]
          · exact ⟨.fault, rfl⟩
      | .halt ptr len =>
          by_cases hF : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) <;>
            simp only [hF, ↓reduceIte, pure_bind]
          · by_cases hT : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime <;> simp [hT]
          · exact ⟨.fault, rfl⟩
    · simp [hPre]

private theorem ramStepWithin_congr_instr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p₁ p₂ : RAMProgram r} {c : RAMCfg r}
    (hEq : p₁[c.pc]? = p₂[c.pc]?) :
    ramStepWithin (spec := spec) w RAMMacros.none maxTime p₁ c =
      ramStepWithin (spec := spec) w RAMMacros.none maxTime p₂ c := by
  unfold ramStepWithin ramStep
  rw [hEq]

private theorem handleProg_staysGe_56 (M : PrependIdsParams) :
    ∀ (pc : ℕ), 56 ≤ pc → ∀ (ins : RAMInstr rPrepend),
      (handleProg M)[pc]? = some ins → instrStaysGe 56 ins = true := by
  let pre56 : RAMProgram rPrepend :=
    [.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
      .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne, .const rDstLen 1] ++
    streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
    [.const rSrcBase M.idsBase, .const rSrcLen 512] ++
    streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32 ++
    [.const rAnsBase M.ansBase, .query rDstBase rDstLen rAnsBase rAnsLen]
  let post56 : RAMProgram rPrepend :=
    [.copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff, .const rDstBase M.retBase] ++
    bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59 ++
    [.halt rDstBase rDstLen]
  have hSplit : handleProg M = pre56 ++ post56 := by
    unfold handleProg; dsimp [pre56, post56]; simp [List.append_assoc]
  have hPreLen : pre56.length = 56 := by dsimp [pre56]; simp [streamAppendCode_length]
  have hAll : post56.all (instrStaysGe 56) = true := by
    dsimp [post56, bitSlicePackCode]; rfl
  intro pc hpc ins hp
  rw [hSplit, List.getElem?_append_right (by omega)] at hp
  exact List.all_eq_true.1 hAll ins (List.mem_of_getElem? hp)

private theorem handleProg_det_ne55 (M : PrependIdsParams) :
    ∀ (pc : ℕ) (ins : RAMInstr rPrepend),
      (handleProg M)[pc]? = some ins → pc ≠ 55 → instrIsDet ins = true := by
  let pre55 : RAMProgram rPrepend :=
    [.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
      .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne, .const rDstLen 1] ++
    streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
    [.const rSrcBase M.idsBase, .const rSrcLen 512] ++
    streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32 ++
    [.const rAnsBase M.ansBase]
  let post56 : RAMProgram rPrepend :=
    [.copy rSrcOff rDstLen, .bin .sub rSrcLen rAnsLen rSrcOff, .const rDstBase M.retBase] ++
    bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59 ++
    [.halt rDstBase rDstLen]
  have hSplit : handleProg M = pre55 ++ [.query rDstBase rDstLen rAnsBase rAnsLen] ++ post56 := by
    unfold handleProg; dsimp [pre55, post56]; simp [List.append_assoc]
  have hPreLen : pre55.length = 55 := by dsimp [pre55]; simp [streamAppendCode_length]
  have hAllPre : pre55.all instrIsDet = true := by dsimp [pre55, streamAppendCode]; rfl
  have hAllPost : post56.all instrIsDet = true := by dsimp [post56, bitSlicePackCode]; rfl
  intro pc ins hp hne
  rw [hSplit] at hp
  by_cases hlt : pc < 55
  · rw [List.append_assoc, List.getElem?_append_left (by omega)] at hp
    exact List.all_eq_true.1 hAllPre ins (List.mem_of_getElem? hp)
  · have hge : 56 ≤ pc := by omega
    rw [List.getElem?_append_right (by simp [hPreLen]; omega)] at hp
    exact List.all_eq_true.1 hAllPost ins (List.mem_of_getElem? hp)

private theorem handleProg_canonQueries {Pt : Type} [BitCodec Pt]
    (M : PrependIdsParams) {bPrim : (sessPrimSpec M.ℓ Pt).Domain → ℕ}
    (hB : M.BoundsOK) (ids : IdentityKey × IdentityKey)
    (snap : RAMSnapshot rPrepend) (hInv : LoopInv M ids snap)
    (gq : (SlotG Pt M.ℓ).Domain) (hqFit : (BitCodec.encode gq).length ≤ M.n_in)
    {n_out : ℕ} (hNOut : M.n_in + 512 ≤ n_out) :
    RAMPhaseCanonQueriesWhere (sessPrimSpec M.ℓ Pt + MultiSlotWireGA Pt M.ℓ) M.w
      (stageQBufOKWhere (sessPrimSpec M.ℓ Pt) (MultiSlotWireGA Pt M.ℓ) n_out (fun _ => True))
      (handleProg M) M.tStep (ansBudgetSum bPrim (multiSlotWireAnsBudget M.ℓ))
      snap (BitCodec.encode gq) := by
  let spec := sessPrimSpec M.ℓ Pt + MultiSlotWireGA Pt M.ℓ
  let ansB : spec.Domain → ℕ := ansBudgetSum bPrim (multiSlotWireAnsBudget M.ℓ)
  let qBufOK := stageQBufOKWhere (sessPrimSpec M.ℓ Pt) (MultiSlotWireGA Pt M.ℓ) n_out (fun _ => True)
  have hTailGe : ∀ fuel c, 56 ≤ c.pc →
      ramCanonQueriesWhere spec M.w qBufOK (handleProg M) M.tStep ansB fuel c :=
    ramCanonQueriesWhere_of_staysGe (handleProg_staysGe_56 M)
  let p_probe : RAMProgram rPrepend := (handleProg M).set 55 (.halt rDstBase rDstLen)
  have hp55_probe : p_probe[55]? = some (.halt rDstBase rDstLen) := by
    dsimp [p_probe]; rw [List.getElem?_set_self (by rw [handleProg_length]; decide)]
  have hp_ne55 : ∀ pc, pc ≠ 55 → (handleProg M)[pc]? = p_probe[pc]? := fun pc hne => by
    dsimp [p_probe]; rw [List.getElem?_set_ne (Ne.symm hne)]
  have hp55_real : (handleProg M)[55]? = some (.query rDstBase rDstLen rAnsBase rAnsLen) := by
    have hRearr :
        (([.const rZero 0, .const rOne 1, .const rW M.w, .const rSrcBase 1,
            .load rSrcLen rZero, .const rDstBase M.outBase, .store rDstBase rOne,
            .const rDstLen 1] : RAMProgram rPrepend) ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 8 ++
          [.const rSrcBase M.idsBase, .const rSrcLen 512] ++
          streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 32 ++
          [.const rAnsBase M.ansBase]) ++
        [.query rDstBase rDstLen rAnsBase rAnsLen, .copy rSrcOff rDstLen,
          .bin .sub rSrcLen rAnsLen rSrcOff, .const rDstBase M.retBase] ++
        (bitSlicePackCode rAnsBase rSrcOff rSrcLen rDstBase rDstLen rZero rOne rW rIdx rT1 rT2 rT3 59 ++
          [.halt rDstBase rDstLen]) = handleProg M := by
      unfold handleProg; simp [List.append_assoc]
    rw [← hRearr, List.append_assoc, List.getElem?_append_right (by simp [streamAppendCode_length])]
    simp [streamAppendCode_length]
  have hDetProbe : ∀ (pc : ℕ) (ins : RAMInstr rPrepend),
      p_probe[pc]? = some ins → instrIsDet ins = true := by
    intro pc ins hp
    by_cases h55 : pc = 55
    · subst h55; rw [hp55_probe] at hp; injection hp with hEq; subst hEq; rfl
    · rw [← hp_ne55 pc h55] at hp
      exact handleProg_det_ne55 M pc ins hp h55
  have hStepProbe : ∀ (fuel : ℕ) (c c_halt : RAMCfg rPrepend) (out : List Bool),
      ramExec (spec := spec) M.w p_probe M.tStep c = pure (some (out, c_halt)) →
      c_halt.pc = 55 →
      c_halt.data.regs rDstLen ≤ n_out + 1 →
      out = true :: BitCodec.encode (prependIdsSlotQ ids gq) →
      ramCanonQueriesWhere spec M.w qBufOK (handleProg M) M.tStep ansB fuel c := by
    intro fuel
    induction fuel with
    | zero => intros; trivial
    | succ fuel ih =>
        intro c c_halt out hExP hPC55 hLenLe hOutEq
        have hTimeLt : c.time < M.tStep := by
          by_contra hGe
          unfold ramExec at hExP
          rw [show M.tStep - c.time = 0 by omega] at hExP
          simp [ramRunWithin] at hExP
        by_cases hpc55 : c.pc = 55
        · refine ⟨?_, fun st hst => ?_⟩
          · rw [hpc55, hp55_real]
            intro _
            rw [ramExec_step M.w p_probe M.tStep c hTimeLt] at hExP
            unfold ramStepWithin ramStep at hExP
            rw [hpc55, hp55_probe] at hExP
            dsimp only [ramInstrPreCost] at hExP
            by_cases hPre : c.time + (1 + wordsFor M.w (c.data.regs rDstLen)) ≤ M.tStep
            · simp only [hPre, ↓reduceIte] at hExP
              by_cases hFit : Fits M.w (c.data.regs rDstBase + wordsFor M.w (c.data.regs rDstLen))
              · simp only [hFit, ↓reduceIte, pure_bind] at hExP
                by_cases hPostT : c.time + 1 + wordsFor M.w (c.data.regs rDstLen) ≤ M.tStep
                · simp only [hPostT, ↓reduceIte, pure_bind] at hExP
                  have hEqS := congrArg support hExP
                  simp only [support_pure, Set.singleton_eq_singleton_iff, Option.some.injEq,
                    Prod.mk.injEq] at hEqS
                  obtain ⟨hOutC, hCHaltEq⟩ := hEqS
                  have hL : c.data.regs rDstLen = c_halt.data.regs rDstLen := by
                    rw [← hCHaltEq]
                  have hBs : unpackWords M.w c.data.mem (c.data.regs rDstBase) (c.data.regs rDstLen) =
                      true :: BitCodec.encode (prependIdsSlotQ ids gq) := hOutC.trans hOutEq
                  rw [hBs]
                  exact ⟨by omega, prependIdsSlotQ ids gq, trivial, rfl⟩
                · simp [hPostT] at hExP
              · simp [hFit] at hExP
            · simp [hPre] at hExP
          · cases st with
            | halt _ _ => trivial
            | fault => trivial
            | next c' =>
                have hSupp : RAMStep.next c' ∈
                    support (ramStepWithin (spec := spec) M.w RAMMacros.none M.tStep (handleProg M) c) :=
                  supportAnsAt_subset_support ansB _ hst
                unfold ramStepWithin ramStep at hSupp
                rw [hpc55, hp55_real] at hSupp
                dsimp only [ramInstrPreCost] at hSupp
                by_cases hPre : c.time + (1 + wordsFor M.w (c.data.regs rDstLen)) ≤ M.tStep
                · simp only [hPre, ↓reduceIte] at hSupp
                  by_cases hFit : Fits M.w (c.data.regs rDstBase + wordsFor M.w (c.data.regs rDstLen))
                  · simp only [hFit, ↓reduceIte] at hSupp
                    rcases hDec : BitCodec.decode (α := spec.Domain) _ with _ | qr
                    · rw [hDec] at hSupp; simp at hSupp
                    · rw [hDec, bind_assoc, mem_support_bind_iff] at hSupp
                      obtain ⟨ans, _, hSupp⟩ := hSupp
                      by_cases hF2 :
                          Fits M.w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q' : spec.Domain, spec.Range q')).length ∧
                          Fits M.w (c.data.regs rAnsBase +
                            (packBits M.w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length)
                      · simp [hF2] at hSupp
                        by_cases hT2 : c.time + 1 + wordsFor M.w (c.data.regs rDstLen) +
                            (packBits M.w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length ≤ M.tStep <;>
                          simp [hT2] at hSupp
                        rcases hSupp with rfl
                        exact hTailGe fuel _ (by dsimp; omega)
                      · simp [hF2] at hSupp
                  · simp [hFit] at hSupp
                · simp [hPre] at hSupp
        · refine ⟨?_, fun st hst => ?_⟩
          · rw [hp_ne55 c.pc hpc55]
            rcases hp : p_probe[c.pc]? with _ | ins
            · trivial
            · have hd := hDetProbe c.pc ins hp
              match ins with
              | .query _ _ _ _ => cases hd
              | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _
              | .jump _ | .branch _ _ | .rand _ _ | .macro _ _ _ _ _ | .halt _ _ => trivial
          · rw [ramStepWithin_congr_instr (hp_ne55 c.pc hpc55)] at hst
            obtain ⟨s, hs⟩ := ramStepWithin_eq_pure_of_det (spec := spec) (w := M.w) (maxTime := M.tStep)
              hDetProbe c
            rw [hs] at hst
            simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
            rcases hst with rfl
            rw [ramExec_step M.w p_probe M.tStep c hTimeLt, hs, pure_bind] at hExP
            cases st with
            | fault => simp at hExP
            | halt _ _ => trivial
            | next c' => exact ih c' c_halt out hExP hPC55 hLenLe hOutEq
  intro c₀ hLoad
  obtain ⟨c₀', c55, hLoad', hPre, hpc55, _, _, _, hDB55, hDL55, _, hUnp55, _, _, ht55, _⟩ :=
    handleProg_preQuery_exec (spec := spec) M hB ids snap hInv gq hqFit p_probe
      (fun i hi => (hp_ne55 i (by omega)).symm)
  rw [hLoad] at hLoad'; injection hLoad' with hC0; subst hC0
  have hStepGe := hB.step_ge
  have hOutEnd_lt : M.outBase + wordsFor M.w (1 + (BitCodec.encode gq).length + 512) < bankSz M.w := by
    have hMo := wordsFor_mono M.w (show 1 + (BitCodec.encode gq).length + 512 ≤ M.n_in + 513 by omega)
    have := hB.mem_lt
    unfold PrependIdsParams.memEnd PrependIdsParams.retBase PrependIdsParams.ansBase at this; omega
  have hWF : wordsFor M.w (1 + (BitCodec.encode gq).length + 512) ≤ M.n_in + 513 := by
    have := wordsFor_le_self M.w (1 + (BitCodec.encode gq).length + 512); omega
  let cHalt : RAMCfg rPrepend :=
    { c55 with
      time := c55.time + 1 + wordsFor M.w (1 + (BitCodec.encode gq).length + 512)
      touched := c55.touched ∪
        Finset.Ico M.outBase (M.outBase + wordsFor M.w (1 + (BitCodec.encode gq).length + 512)) }
  have hExHalt : ramExec (spec := spec) M.w p_probe M.tStep c55 =
      pure (some (true :: (BitCodec.encode gq ++ BitCodec.encode ids), cHalt)) := by
    have hStep : ramStep (spec := spec) M.w RAMMacros.none p_probe c55 =
        pure (.halt (true :: (BitCodec.encode gq ++ BitCodec.encode ids)) cHalt) := by
      unfold ramStep
      rw [hpc55, hp55_probe]
      dsimp only
      rw [hDB55, hDL55, hUnp55]
      simp only [fits_of_lt_bankSz hB.w_ge hOutEnd_lt, ↓reduceIte, cHalt, hpc55]
    exact ramExec_det_halt (spec := spec) (by rw [hpc55]; exact hp55_probe)
      (by dsimp only [ramInstrPreCost]; rw [hDL55]; have := hB.step_ge; omega) hStep
      (by dsimp [cHalt]; have := hB.step_ge; omega)
  have hFull : ramExec (spec := spec) M.w p_probe M.tStep c₀ =
      pure (some (true :: (BitCodec.encode gq ++ BitCodec.encode ids), cHalt)) :=
    hPre.trans hExHalt
  exact hStepProbe M.tStep c₀ cHalt (true :: (BitCodec.encode gq ++ BitCodec.encode ids)) hFull
    (by dsimp [cHalt]; exact hpc55)
    (by dsimp [cHalt]; rw [hDL55]; omega)
    (by rw [encode_prependIdsSlotQ])

private theorem ramLoad_time_eq_zero {r : ℕ} {w : ℕ} {snap : RAMSnapshot r} {bits : List Bool}
    {c₀ : RAMCfg r} (h : ramLoad w snap bits = some c₀) : c₀.time = 0 := by
  unfold ramLoad at h
  dsimp only at h
  split_ifs at h
  · injection h with hEq; rw [← hEq]

private theorem ramRunHaltsAt_mono_post {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hP : ∀ out snap, post₁ out snap → post₂ out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₁ fuel c →
      MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₂ fuel c
  | 0, _, h => h
  | fuel + 1, _, ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have h := h6 st hst
        cases st with
        | fault => exact h
        | next c' => exact ramRunHaltsAt_mono_post spec hP h
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hP out _ h.2.2.2.2⟩⟩

/-- **Full `SessAdv1Spec` certificate for `prependIdsSlotTransducer ℓ w n_red`** (`c_map = 0`,
`qOut = qF`, `Q_init = Q_fin = 0`, `Q_step = { qPrim := 0, qGame := 1 }`). -/
theorem prependIdsSlot_sessAdv1Spec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hLawPt : LawfulBitCodec Pt)
    {w n qep q qInst T_base n_red qF c_map : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n))
    (hnRed : n_red ≤ sessionIOBound ℓ qep n)
    (hqF : qF ≤ q + 2)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (MultiSlotWireGA Pt ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (multiSlotWireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red qF qF 0 (sessPhaseTimeSlot ℓ q qF c_map n_red)
      primImpl (prependIdsSlotTransducer ℓ w n_red)
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim := by
  let M := prependIdsSlotParams ℓ w n_red
  have hB : M.BoundsOK := prependIdsSlotParams_boundsOK hWin hℓ hqInst hW hnRed
  have hwEq : w = M.w := rfl
  let spec := sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ
  let ansB : spec.Domain → ℕ := ansBudgetSum bPrim (multiSlotWireAnsBudget ℓ)
  have hNESpec : ShortAnsNonemptyAt spec ansB := by
    intro q
    rcases q with pq | gq
    · obtain ⟨a, ha⟩ := hNEPrim pq
      exact ⟨a, by
        dsimp only [ShortAnsAt, ansB, ansBudgetSum] at ha ⊢
        change (false :: BitCodec.encode (⟨pq, a⟩ : Σ q', (sessPrimSpec ℓ Pt).Range q')).length ≤
          (false :: BitCodec.encode pq).length + bPrim pq
        simp only [List.length_cons]
        omega⟩
    · obtain ⟨a, ha⟩ := shortAnsNonemptyAt_multiSlotWireGA Pt ℓ gq
      exact ⟨a, by
        dsimp only [ShortAnsAt, ansB, ansBudgetSum] at ha ⊢
        change (true :: BitCodec.encode (⟨gq, a⟩ : Σ q', (MultiSlotWireGA Pt ℓ).Range q')).length ≤
          (true :: BitCodec.encode gq).length + multiSlotWireAnsBudget ℓ gq
        simp only [List.length_cons]
        omega⟩
  let Q0 : PhaseQSpec := ⟨0, 0, 0, 0⟩
  let Q1 : PhaseQSpec := ⟨0, 1, 0, 0⟩
  let Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot rPrepend → Prop :=
    fun x _ snap => LoopInv M x.1 snap
  have hTimeLe : 12000 + qF * M.tStep + 16 ≤ sessPhaseTimeSlot ℓ q qF c_map n_red := by
    unfold sessPhaseTimeSlot
    have hM : M.tStep = 24 * (4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16 + (48 * ℓ + 2 ^ 23)) + 2 ^ 15 := rfl
    rw [hM]
    have h1 : qF * (96 * n_red) ≤ 1030 * (qF + 1) * (n_red + 1) := by
      calc qF * (96 * n_red) = 96 * (qF * n_red) := by ring
        _ ≤ 1030 * ((qF + 1) * (n_red + 1)) := by
            have : qF * n_red ≤ (qF + 1) * (n_red + 1) :=
              Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
            omega
        _ = 1030 * (qF + 1) * (n_red + 1) := by ring
    have h2 : qF * (2880 * ℓ) ≤ 2 ^ 24 * (q + 2) * (ℓ + 1) := by
      calc qF * (2880 * ℓ) = 2880 * (qF * ℓ) := by ring
        _ ≤ 2 ^ 24 * ((q + 2) * (ℓ + 1)) := by
            have : qF * ℓ ≤ (q + 2) * (ℓ + 1) := Nat.mul_le_mul hqF (Nat.le_succ _)
            omega
        _ = 2 ^ 24 * (q + 2) * (ℓ + 1) := by ring
    have h3 : 12016 + qF * 605585408 ≤ 2 * 2 ^ 40 * (q + 3) ^ 2 := by
      have hqS : qF ≤ (q + 3) ^ 2 := by
        calc qF ≤ q + 3 := by omega
          _ ≤ (q + 3) * (q + 3) := Nat.le_mul_self _
          _ = (q + 3) ^ 2 := (sq (q + 3)).symm
      have h9 : 1 ≤ (q + 3) ^ 2 := by
        calc 1 = 1 ^ 2 := by norm_num
          _ ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    have hExp : 12000 + qF * (24 * (4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16 + (48 * ℓ + 2 ^ 23)) + 2 ^ 15) + 16 =
        qF * (96 * n_red) + qF * (2880 * ℓ) + (12016 + qF * 605585408) := by ring
    omega
  have hInitPhase : ∀ x : (IdentityKey × IdentityKey) × Unit,
      RAMPhaseHaltsStepAt spec w (initProg M) 12000 0 (bankSz w) ansB
        (fun s => ∀ a ∈ s, a < bankSz w)
        (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv x qF snap₀)
        (RAMSnapshot.empty rPrepend) (BitCodec.encode x) ∧
      RAMPhaseCanonQueriesWhere spec w
        (stageQBufOKWhere (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) (sessQueryMaxWire ℓ n_red) (fun _ => True))
        (initProg M) 12000 ansB (RAMSnapshot.empty rPrepend) (BitCodec.encode x) ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) w bPrim (multiSlotWireAnsBudget ℓ)
        (initProg M) 12000 Q0 (RAMSnapshot.empty rPrepend) (BitCodec.encode x) := by
    rintro ⟨ids, ⟨⟩⟩
    obtain ⟨c₀, c', hLoad, hExec, ht', hq', hInv'⟩ := initProg_exec (spec := spec) M hB ids
    have hT0 : c₀.time = 0 := ramLoad_time_eq_zero hLoad
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨c₀, hLoad, np_ramRunHaltsAt_to_main spec
        (ramRunHaltsAt_of_supportAnsAt spec (memOK := fun s => ∀ a ∈ s, a < bankSz w)
          hNESpec (fun hSub hOK a ha => hOK a (hSub ha)) fun o ho => ?_)⟩
      have hSuppEq : Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt
            (spec := spec) ansB (ramRunWithin (spec := spec) w RAMMacros.none (initProg M) 12000 12000 c₀) =
          supportAnsAt (spec := spec) ansB (ramRunWithin (spec := spec) w RAMMacros.none (initProg M) 12000 12000 c₀) := rfl
      rw [hSuppEq, ramRunWithin_eq_ramExec w (initProg M) 12000 12000 c₀ (by omega), hwEq, hExec] at ho
      simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
      exact ⟨[], c', ho, ht', by omega, card_le_of_forall_lt hInv'.2, ⟨rfl, hInv'⟩, hInv'.2⟩
    · intro c₀' _
      refine ramCanonQueriesWhere_of_noQuery (fun pc ins hp => ?_) 12000 c₀'
      have hAll : (initProg M).all instrNoQuery = true := by
        unfold initProg streamAppendCode; rfl
      exact List.all_eq_true.1 hAll ins (List.mem_of_getElem? hp)
    · unfold StagePhaseQBound
      rw [hwEq, evalRAMPhase_eq_ramExec_bind hLoad, hExec, pure_bind, simulateQ_pure]
      trivial
  have hHandlePhase : ∀ (x : (IdentityKey × IdentityKey) × Unit) (fuel : ℕ)
      (snap : RAMSnapshot rPrepend), Inv x (fuel + 1) snap →
      ∀ gq : (SlotG Pt ℓ).Domain, sessSlotQPred ℓ n_red gq →
        (BitCodec.encode gq).length ≤ sessQueryMaxSlot ℓ n_red →
        RAMPhaseHaltsStepAt spec w (handleProg M) M.tStep 1 (bankSz w) ansB
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ sessSlotAnsCap ℓ gq ∧
            BitCodec.encode (⟨gq, (gameOf (SlotG Pt ℓ)).decR gq outBits⟩ :
              Σ q', (SlotG Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
            True ∧ Inv x fuel snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere spec w
          (stageQBufOKWhere (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) (sessQueryMaxWire ℓ n_red) (fun _ => True))
          (handleProg M) M.tStep ansB snap (BitCodec.encode gq) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) w bPrim (multiSlotWireAnsBudget ℓ)
          (handleProg M) M.tStep Q1 snap (BitCodec.encode gq) := by
    rintro ⟨ids, ⟨⟩⟩ fuel snap hInv gq hqPred hqFit
    have hCapMax : multiSlotWireAnsBudget ℓ (prependIdsSlotQ ids gq) ≤ M.maxAns :=
      multiSlotWireAnsBudget_le_48_23 ids hqPred
    obtain ⟨c₀, hLoad, f_end, hSim, _, hPost⟩ :=
      handleProg_exec_restricted (n_red := n_red) hLawPt (bPrim := bPrim) M hB ids snap hInv
        gq hqPred hqFit hCapMax
    have hT0 : c₀.time = 0 := ramLoad_time_eq_zero hLoad
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨c₀, hLoad, np_ramRunHaltsAt_to_main spec
        (ramRunHaltsAt_of_supportAnsAt spec (memOK := fun s => ∀ a ∈ s, a < bankSz w)
          hNESpec (fun hSub hOK a ha => hOK a (hSub ha)) fun o ho => ?_)⟩
      have hSuppEq : Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt
            (spec := spec) ansB (ramRunWithin (spec := spec) w RAMMacros.none (handleProg M) M.tStep M.tStep c₀) =
          supportAnsAt (spec := spec) ansB (ramRunWithin (spec := spec) w RAMMacros.none (handleProg M) M.tStep M.tStep c₀) := rfl
      have hSim' : simulateQ (restrictAnsAt (spec := spec) ansB)
            (ramExec (spec := spec) w (handleProg M) M.tStep c₀) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB)
              (.inr (.inr (prependIdsSlotQ ids gq))) :
            OracleComp (unifSpec + specAnsAt spec ansB) _) >>= fun sub =>
            pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq)
              (multiWireToSlotAns sub.1), f_end sub))) := hSim
      rw [hSuppEq, ramRunWithin_eq_ramExec w (handleProg M) M.tStep M.tStep c₀ (by omega),
        supportAnsAt, hSim'] at ho
      rw [mem_support_bind_iff] at ho
      obtain ⟨sub, _, hoSub⟩ := ho
      rw [support_pure, Set.mem_singleton_iff] at hoSub
      obtain ⟨ht', hq', hInv'⟩ := hPost sub
      have hLenCap : (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq)
          (multiWireToSlotAns sub.1)).length ≤
          sessSlotAnsCap ℓ gq :=
        (shortAns_inr_multiSlotWire_len ids gq sub.1 sub.2).trans
          (multiSlotWireAnsBudget_le_sessSlotAnsCap ids hqPred)
      refine ⟨_, f_end sub, hoSub, ht', by omega, card_le_of_forall_lt hInv'.2,
        ⟨hLenCap, ?_, trivial, hInv'⟩, hInv'.2⟩
      rw [decR_gameOf_slotG_encode gq (multiWireToSlotAns sub.1), encode_sigma_slotG]
    · exact handleProg_canonQueries (bPrim := bPrim) M hB ids snap hInv gq hqFit
        (by dsimp [M, prependIdsSlotParams]; unfold sessQueryMaxSlot sessQueryMaxWire; omega)
    · unfold StagePhaseQBound evalRAMPhase
      have hSim' : simulateQ (restrictAnsAt (spec := spec) ansB)
            (ramExec (spec := spec) w (handleProg M) M.tStep c₀) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB)
              (.inr (.inr (prependIdsSlotQ ids gq))) :
            OracleComp (unifSpec + specAnsAt spec ansB) _) >>= fun sub =>
            pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) gq)
              (multiWireToSlotAns sub.1), f_end sub))) := hSim
      rw [ramRunPhase_eq_ramExec, show ramLoad w snap (BitCodec.encode gq) = some c₀ from hLoad]
      dsimp only
      rw [simulateQ_bind]
      change SplitQWithin w bPrim (multiSlotWireAnsBudget ℓ) Q1.bPrimWords
        (simulateQ (restrictAnsAt (spec := spec) ansB)
          (ramExec (spec := spec) w (handleProg M) M.tStep c₀) >>= _) _ _ _
      rw [hSim', bind_assoc]
      simp only [SplitQWithin, OracleComp.construct_query_bind, pure_bind]
      exact ⟨le_rfl, fun _ => trivial⟩
  have hFinPhase : ∀ (x : (IdentityKey × IdentityKey) × Unit) (fuel : ℕ)
      (snap : RAMSnapshot rPrepend), Inv x fuel snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt spec w finProg 16 0 (bankSz w) ansB
        (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
      RAMPhaseCanonQueriesWhere spec w
        (stageQBufOKWhere (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) (sessQueryMaxWire ℓ n_red) (fun _ => True))
        finProg 16 ansB snap [b] ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (MultiSlotWireGA Pt ℓ) w bPrim (multiSlotWireAnsBudget ℓ)
        finProg 16 Q0 snap [b] := by
    rintro ⟨ids, ⟨⟩⟩ fuel snap hInv b
    obtain ⟨c₀, c', hLoad, hExec, ht', hq', hTc'⟩ := finProg_exec (spec := spec) M hB ids snap hInv b
    have hT0 : c₀.time = 0 := ramLoad_time_eq_zero hLoad
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨c₀, hLoad, np_ramRunHaltsAt_to_main spec
        (ramRunHaltsAt_of_supportAnsAt spec (memOK := fun s => ∀ a ∈ s, a < bankSz w)
          hNESpec (fun hSub hOK a ha => hOK a (hSub ha)) fun o ho => ?_)⟩
      have hSuppEq : Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt
            (spec := spec) ansB (ramRunWithin (spec := spec) w RAMMacros.none finProg 16 16 c₀) =
          supportAnsAt (spec := spec) ansB (ramRunWithin (spec := spec) w RAMMacros.none finProg 16 16 c₀) := rfl
      rw [hSuppEq, ramRunWithin_eq_ramExec w finProg 16 16 c₀ (by omega), hwEq, hExec] at ho
      simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
      exact ⟨[b], c', ho, ht', by omega, card_le_of_forall_lt hTc', trivial, hTc'⟩
    · intro c₀' _
      refine ramCanonQueriesWhere_of_noQuery (fun pc ins hp => ?_) 16 c₀'
      have hAll : finProg.all instrNoQuery = true := rfl
      exact List.all_eq_true.1 hAll ins (List.mem_of_getElem? hp)
    · unfold StagePhaseQBound
      rw [hwEq, evalRAMPhase_eq_ramExec_bind hLoad, hExec, pure_bind, simulateQ_pure]
      trivial
  refine
    { hr_lo := by change 6 ≤ rPrepend; decide
      hr_hi := by change rPrepend ≤ 256; decide
      hProgBits := le_trans (Nat.le_of_lt (prependIdsSlotTransducerOf_bits_lt hB)) (by norm_num)
      hProgLen := by
        change red1Len (prependIdsSlotTransducerOf M) ≤ 2 ^ 42
        rw [prependIdsSlotTransducerOf_len_eq]; norm_num
      hQOutSem := sessAdv1Spec_hQOutSem_of_qGame_le
        (ansPredIn := fun _ _ => True)
        (Q_init := Q0) (Q_step := Q1) (Q_fin := Q0) (Inv := Inv)
        le_rfl (fun _ _ _ => le_rfl) le_rfl (by dsimp [Q0, Q1]; omega)
        (fun x _ =>
          ⟨⟨by
              have h := (hInitPhase x).1
              refine ⟨h.choose, h.choose_spec.1, ?_⟩
              exact ramRunHaltsAt_mono_post spec (fun _ _ hp => hp.2) h.choose_spec.2,
            (hInitPhase x).2.2⟩,
           fun fuel snap hI gq hqP hqF =>
            ⟨by
              have h := (hHandlePhase x fuel snap hI gq hqP hqF).1
              refine ⟨h.choose, h.choose_spec.1, ?_⟩
              exact ramRunHaltsAt_mono_post spec
                (fun _ _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩) h.choose_spec.2,
             (hHandlePhase x fuel snap hI gq hqP hqF).2.2⟩,
           fun fuel snap hI b => ⟨(hFinPhase x fuel snap hI b).1, (hFinPhase x fuel snap hI b).2.2⟩⟩)
      hPhases := ⟨12000, M.tStep, 16, Q0, Q1, Q0, Inv,
        le_rfl, fun _ _ _ => le_rfl, le_rfl, hTimeLe,
        by dsimp [Q0, Q1]; omega,
        by decide, by decide, by decide,
        by decide, by decide, by decide,
        by dsimp [Q0, Q1]; omega,
        fun x _ => ⟨hInitPhase x, fun fuel snap hI gq hqP hqF => hHandlePhase x fuel snap hI gq hqP hqF,
          fun fuel snap hI b => hFinPhase x fuel snap hI b⟩⟩ }

/-! ## §7. Semantic `eqOnAnsAt` Equivalence with `LibsignalInst.prependIdsSlot` -/

/-- Every game query emitted along `restrictAnsAt ansG` paths satisfies `qPred` and encodes in `≤ n_G` bits. -/
@[expose] def AllGameQueriesShortOn {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop) {α : Type}
    (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr gq => qPred gq ∧ (BitCodec.encode gq).length ≤ n_G ∧
          ∀ a, ShortAnsAt G ansG gq a → r a)
    oa

/-- Transfer `AllGameQueriesShortWhere` from a compiled `(Prim + G)` subroutine through
`simPrimAdv` and `eqOnAnsAt` to `AllGameQueriesShortOn` on a semantic `G`-adversary. -/
theorem allGameQueriesShortOn_of_sub_eq {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {primImpl : QueryImpl Prim ProbComp}
    (hPrimShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a)
    {sub : OracleComp (unifSpec + (Prim + G)) Bool}
    {sem : OracleComp (unifSpec + G) Bool}
    (hShort : AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred sub)
    (hEq : eqOnAnsAt (spec := G) ansG (simulateQ (simPrimAdv primImpl G) sub) sem) :
    AllGameQueriesShortOn G ansG n_G qPred sem := by
  have h1 : ∀ {α : Type} (t : OracleComp (unifSpec + (Prim + G)) α),
      AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred t →
      AllGameQueriesShortOn G ansG n_G qPred (simulateQ (simPrimAdv primImpl G) t) := by
    intro α t ht
    induction t using OracleComp.inductionOn with
    | pure _ => simp [AllGameQueriesShortOn]
    | query_bind q mx ih =>
        simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at ht
        rcases q with u | (pq | gq)
        · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, AllGameQueriesShortOn,
            OracleComp.construct_query_bind]
          exact fun v => ih v (ht v)
        · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
          have hLift : ∀ {β : Type} (p : ProbComp β) (k : β → OracleComp (unifSpec + G) α),
              (∀ b ∈ support p, AllGameQueriesShortOn G ansG n_G qPred (k b)) →
              AllGameQueriesShortOn G ansG n_G qPred
                (simulateQ (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + G))) p >>= k) := by
            intro β p k hk
            induction p using OracleComp.inductionOn with
            | pure b =>
                simp only [simulateQ_pure, pure_bind]
                exact hk b (by simp)
            | query_bind u' my ihy =>
                simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc, AllGameQueriesShortOn]
                intro v
                exact ihy v fun b hb => hk b (by
                  rw [mem_support_bind_iff]
                  exact ⟨v, by change v ∈ support (OracleSpec.query u' : ProbComp _); rw [support_query]; exact Set.mem_univ _, hb⟩)
          exact hLift (primImpl pq) _ fun a ha => ih a (ht a (hPrimShort pq a ha))
        · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, AllGameQueriesShortOn,
            OracleComp.construct_query_bind]
          exact ⟨ht.1, ht.2.1, fun a ha => ih a (ht.2.2 a ha)⟩
  have h2 : ∀ {α : Type} (t : OracleComp (unifSpec + G) α),
      AllGameQueriesShortOn G ansG n_G qPred t ↔
      OracleComp.construct (C := fun _ => Prop) (fun _ => True)
        (fun q _ r => match q with
          | .inl _ => ∀ u, r u
          | .inr gq => qPred gq ∧ (BitCodec.encode gq).length ≤ n_G ∧ ∀ a, r a)
        (simulateQ (restrictAnsAt (spec := G) ansG) t) := by
    intro α t
    induction t using OracleComp.inductionOn with
    | pure _ => simp [AllGameQueriesShortOn]
    | query_bind q mx ih =>
        rcases q with u | gq
        · simp only [AllGameQueriesShortOn, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            OracleComp.construct_query_bind]
          exact ⟨fun h v => (ih v).1 (h v), fun h v => (ih v).2 (h v)⟩
        · simp only [AllGameQueriesShortOn, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            OracleComp.construct_query_bind]
          constructor
          · intro ⟨hp, hl, hcont⟩
            exact ⟨hp, hl, fun sub => (ih sub.1).1 (hcont sub.1 sub.2)⟩
          · intro ⟨hp, hl, hcont⟩
            exact ⟨hp, hl, fun a ha => (ih a).2 (hcont ⟨a, ha⟩)⟩
  exact (h2 sem).2 (hEq ▸ (h2 (simulateQ (simPrimAdv primImpl G) sub)).1 (h1 sub hShort))

private theorem runRAMHandleLoop_query_inl {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : ℕ} {aOut : Type} (w : ℕ) (M : RAMMacros) (pH : RAMProgram r)
    (tStep : G.Domain → ℕ) (gc : MainSecurity.GameWireCodec G) (cAOut : WireCodec aOut)
    (u : unifSpec.Domain) (mx : unifSpec.Range u → OracleComp (unifSpec + G) aOut)
    (qRem : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (G := G) (W_chal := W_chal) w M pH tStep gc cAOut
      ((OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) _) >>= mx)
      qRem snap =
    ((OracleSpec.query (spec := unifSpec + W_chal) (.inl u) :
        OracleComp (unifSpec + W_chal) _) >>= fun v =>
      runRAMHandleLoop (G := G) (W_chal := W_chal) w M pH tStep gc cAOut (mx v) qRem snap) := by
  unfold runRAMHandleLoop
  rw [OracleComp.construct_query_bind]
  rfl

private theorem runRAMHandleLoop_query_inr_succ {ιG ιW : Type} {G : OracleSpec ιG}
    {W_chal : OracleSpec ιW}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : ℕ} {aOut : Type} (w : ℕ) (M : RAMMacros) (pH : RAMProgram r)
    (tStep : G.Domain → ℕ) (gc : MainSecurity.GameWireCodec G) (cAOut : WireCodec aOut)
    (gq : G.Domain) (mx : G.Range gq → OracleComp (unifSpec + G) aOut)
    (qRem' : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (G := G) (W_chal := W_chal) w M pH tStep gc cAOut
      ((OracleSpec.query (spec := unifSpec + G) (.inr gq) : OracleComp (unifSpec + G) _) >>= mx)
      (qRem' + 1) snap =
    (evalRAMPhase (spec := W_chal) w M pH (tStep gq) snap (gc.encQ gq) >>= fun x =>
      runRAMHandleLoop (G := G) (W_chal := W_chal) w M pH tStep gc cAOut (mx (gc.decR gq x.1)) qRem' x.2) := by
  unfold runRAMHandleLoop
  rw [OracleComp.construct_query_bind]

private theorem runRAMHandleLoop_prependIdsSlot_eq {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawPt : LawfulBitCodec Pt)
    (M : PrependIdsParams) {bPrim : (sessPrimSpec M.ℓ Pt).Domain → ℕ}
    (hB : M.BoundsOK)
    (P_args : SessPrimArgs M.ℓ Pt) (ids : IdentityKey × IdentityKey)
    (n_red : ℕ) (_hM_nin : M.n_in = sessQueryMaxSlot M.ℓ n_red) :
    let spec := sessPrimSpec M.ℓ Pt + MultiSlotWireGA Pt M.ℓ
    let _ansB : spec.Domain → ℕ := ansBudgetSum bPrim (multiSlotWireAnsBudget M.ℓ)
    ∀ (oa : OracleComp (unifSpec + SlotG Pt M.ℓ) Bool) (qRem : ℕ),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ)) oa)
        (fun q => q.isRight = true) qRem →
      AllGameQueriesShortOn (SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ) M.n_in (sessSlotQPred M.ℓ n_red) oa →
      ∀ (snap : RAMSnapshot rPrepend), LoopInv M ids snap →
        simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
          (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
            (MainSecurity.capQ
              (CryptoVerification.E2E.RAM.advCls M.ℓ Pt (MultiSlotWireGA Pt M.ℓ).Domain)
              ![qRem, 0]
              (CryptoVerification.E2E.RAM.advDflt M.ℓ Pt (MultiSlotWireGA Pt M.ℓ))
              (runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
                (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false) oa qRem snap >>=
              fun bs =>
                evalRAMPhase (spec := spec) M.w RAMMacros.none finProg 16 bs.2
                  (BitCodec.encode bs.1) >>= fun outP =>
                pure ((nativeWire false).decodeOut outP.1)))) =
        simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
          (prependIdsSlot ids oa) := by
  intro spec ansB oa
  let ps := CryptoVerification.E2E.RAM.advCls M.ℓ Pt (MultiSlotWireGA Pt M.ℓ).Domain
  let dflt := CryptoVerification.E2E.RAM.advDflt M.ℓ Pt (MultiSlotWireGA Pt M.ℓ)
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro qRem _ _ snap hInv
      obtain ⟨c₀, c', hLoad, hExec, _, _, _⟩ := finProg_exec (spec := spec) M hB ids snap hInv b
      have hDec : (nativeWire false).decodeOut [b] = b := by
        unfold WireCodec.decodeOut nativeWire; cases b <;> rfl
      have hRun : runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
          (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false) (pure b) qRem snap =
          pure (b, snap) := rfl
      rw [hRun, pure_bind]
      have hEval : evalRAMPhase (spec := spec) M.w RAMMacros.none finProg 16 snap
          (BitCodec.encode b) = pure ([b], ⟨c'.data, c'.touched⟩) := by
        change evalRAMPhase (spec := spec) M.w RAMMacros.none finProg 16 snap [b] = _
        rw [evalRAMPhase_eq_ramExec_bind hLoad, hExec, pure_bind]
      rw [hEval, pure_bind, hDec]
      unfold MainSecurity.capQ
      change simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
        (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
          (Prod.fst <$> (simulateQ (MainSecurity.capImpl ps dflt) (pure b)).run ![qRem, 0])) = _
      rw [simulateQ_pure, StateT.run_pure, map_pure, simulateQ_pure, simulateQ_pure]
      simp only [prependIdsSlot, simulateQ_pure]
  | query_bind q mx ih =>
      intro qRem hQB hShort snap hInv
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
        simp only [AllGameQueriesShortOn, OracleComp.construct_query_bind] at hShort
        have hQBu : ∀ v, IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ)) (mx v))
            (fun q => q.isRight = true) qRem := by
          intro v
          change IsQueryBoundP (liftM (OracleSpec.query (Sum.inl u)) >>= _) _ _ at hQB
          rw [isQueryBoundP_query_bind_iff] at hQB
          simpa using hQB.2 v
        have hStepInl : runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
            (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false)
            ((OracleSpec.query (spec := unifSpec + SlotG Pt M.ℓ) (.inl u) :
              OracleComp (unifSpec + SlotG Pt M.ℓ) _) >>= mx) qRem snap =
          (OracleSpec.query (spec := unifSpec + spec) (.inl u) :
            OracleComp (unifSpec + spec) _) >>= fun v =>
            runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
              (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false) (mx v) qRem snap :=
          runRAMHandleLoop_query_inl (W_chal := spec) M.w RAMMacros.none (handleProg M)
            (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false) u mx qRem snap
        have hNotExU : ¬ ∃ j : Fin 2, ps j (.inl u) = true ∧ ![qRem, 0] j = 0 := by
          rintro ⟨j, hj1, _⟩; simp [ps, CryptoVerification.E2E.RAM.advCls] at hj1
        have hDecU : MainSecurity.capDec ps (.inl u) ![qRem, 0] = ![qRem, 0] := by
          funext j; simp [MainSecurity.capDec, ps, CryptoVerification.E2E.RAM.advCls]
        rw [hStepInl, bind_assoc]
        unfold MainSecurity.capQ
        change simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
          (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
            (Prod.fst <$> (simulateQ (MainSecurity.capImpl ps dflt)
              ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
                OracleComp (unifSpec + spec) _) >>= _)).run ![qRem, 0])) = _
        rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        dsimp only [MainSecurity.capImpl, StateT.run]
        rw [ite_eq_right_iff.2 fun h => absurd h hNotExU, hDecU, bind_map_left, map_bind,
          simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
        dsimp only [simPrimAdv]
        rw [simulateQ_spec_query]
        dsimp only [restrictAnsAt]
        change ((OracleSpec.query (spec := unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
            (multiSlotWireAnsBudget M.ℓ)) (.inl u) :
          OracleComp (unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
            (multiSlotWireAnsBudget M.ℓ)) _) >>= _) = _
        let oaU : OracleComp (unifSpec + SlotG Pt M.ℓ) Bool :=
          (OracleSpec.query (spec := unifSpec + SlotG Pt M.ℓ) (.inl u) :
            OracleComp (unifSpec + SlotG Pt M.ℓ) _) >>= mx
        have hRhsU : simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ)
            (multiSlotWireAnsBudget M.ℓ))
            (prependIdsSlot ids oaU) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
              (multiSlotWireAnsBudget M.ℓ)) (.inl u) :
            OracleComp (unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
              (multiSlotWireAnsBudget M.ℓ)) _) >>= fun v =>
            simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ)
              (multiSlotWireAnsBudget M.ℓ)) (prependIdsSlot ids (mx v))) := by
          simp [oaU, prependIdsSlot, restrictAnsAt]
        change _ = simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ)
          (multiSlotWireAnsBudget M.ℓ)) (prependIdsSlot ids oaU)
        rw [hRhsU]
        exact bind_congr fun v => ih v qRem (hQBu v) (hShort v) snap hInv
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
        simp only [AllGameQueriesShortOn, OracleComp.construct_query_bind] at hShort
        obtain ⟨hqPred, hqFit, hContShort⟩ := hShort
        cases qRem with
        | zero =>
            rw [bind_map_left] at hQB
            change IsQueryBoundP (liftM (OracleSpec.query (Sum.inr gq)) >>= _) _ _ at hQB
            rw [isQueryBoundP_query_bind_iff] at hQB
            simp at hQB
        | succ qRem' =>
            have hQB' : ∀ a (ha : ShortAnsAt (SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ) gq a),
                IsQueryBoundP
                  (simulateQ (restrictAnsAt (spec := SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ)) (mx a))
                  (fun q => q.isRight = true) qRem' := by
              intro a ha
              rw [bind_map_left] at hQB
              change IsQueryBoundP (liftM (OracleSpec.query (Sum.inr gq)) >>= _) _ _ at hQB
              rw [isQueryBoundP_query_bind_iff] at hQB
              simpa using hQB.2 ⟨a, ha⟩
            have hCapMax : multiSlotWireAnsBudget M.ℓ (prependIdsSlotQ ids gq) ≤ M.maxAns :=
              multiSlotWireAnsBudget_le_48_23 ids hqPred
            obtain ⟨c₀, hLoad, f_end, _, hSimPrim, hPost⟩ :=
              handleProg_exec_restricted (n_red := n_red) hLawPt M (bPrim := bPrim) hB ids snap
                hInv gq hqPred hqFit hCapMax
            have hPhaseEq :
                simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
                  (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
                    ((simulateQ (MainSecurity.capImpl ps dflt)
                      (evalRAMPhase (spec := spec) M.w RAMMacros.none (handleProg M) M.tStep
                        snap (BitCodec.encode gq))).run ![qRem' + 1, 0])) =
                (OracleSpec.query (spec := unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
                    (multiSlotWireAnsBudget M.ℓ)) (.inr (prependIdsSlotQ ids gq)) :
                  OracleComp (unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
                    (multiSlotWireAnsBudget M.ℓ)) _) >>= fun sub =>
                  pure ((@BitCodec.encode _ (OracleRangeCodec.codec (G := SlotG Pt M.ℓ) gq)
                      (multiWireToSlotAns sub.1),
                    ⟨(f_end ⟨sub.1, shortAns_lift_inr (prependIdsSlotQ ids gq) sub.1 sub.2⟩).data,
                     (f_end ⟨sub.1, shortAns_lift_inr (prependIdsSlotQ ids gq) sub.1 sub.2⟩).touched⟩),
                    ![qRem', 0]) := by
              rw [evalRAMPhase_eq_ramExec_bind hLoad, simulateQ_bind, StateT.run_bind,
                simulateQ_bind, simulateQ_bind, hSimPrim P_args.impl qRem', bind_assoc]
              exact bind_congr fun sub => by
                simp only [pure_bind, simulateQ_pure, StateT.run_pure]
            have hStepInr : runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
                (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false)
                ((OracleSpec.query (spec := unifSpec + SlotG Pt M.ℓ) (.inr gq) :
                  OracleComp (unifSpec + SlotG Pt M.ℓ) _) >>= mx) (qRem' + 1) snap =
              (evalRAMPhase (spec := spec) M.w RAMMacros.none (handleProg M) M.tStep snap
                  (BitCodec.encode gq) >>= fun x =>
                runRAMHandleLoop (W_chal := spec) M.w RAMMacros.none (handleProg M)
                  (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false)
                  (mx ((gameOf (SlotG Pt M.ℓ)).decR gq x.1)) qRem' x.2) :=
              runRAMHandleLoop_query_inr_succ (W_chal := spec) M.w RAMMacros.none (handleProg M)
                (fun _ => M.tStep) (gameOf (SlotG Pt M.ℓ)) (nativeWire false) gq mx qRem' snap
            rw [hStepInr, bind_assoc]
            unfold MainSecurity.capQ
            change simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ) (multiSlotWireAnsBudget M.ℓ))
              (simulateQ (simPrimAdv P_args.impl (MultiSlotWireGA Pt M.ℓ))
                (Prod.fst <$> (simulateQ (MainSecurity.capImpl ps dflt)
                  (evalRAMPhase (spec := spec) M.w RAMMacros.none (handleProg M) M.tStep snap
                    (BitCodec.encode gq) >>= _)).run ![qRem' + 1, 0])) = _
            rw [simulateQ_bind, StateT.run_bind, map_bind, simulateQ_bind, simulateQ_bind,
              hPhaseEq, bind_assoc]
            let oa' : OracleComp (unifSpec + SlotG Pt M.ℓ) Bool :=
              (OracleSpec.query (spec := unifSpec + SlotG Pt M.ℓ) (.inr gq) :
                OracleComp (unifSpec + SlotG Pt M.ℓ) _) >>= mx
            have hPreRHS : simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ)
                (multiSlotWireAnsBudget M.ℓ))
                (prependIdsSlot ids oa') =
              ((OracleSpec.query (spec := unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
                  (multiSlotWireAnsBudget M.ℓ)) (.inr (prependIdsSlotQ ids gq)) :
                OracleComp (unifSpec + specAnsAt (MultiSlotWireGA Pt M.ℓ)
                  (multiSlotWireAnsBudget M.ℓ)) _) >>= fun sub =>
                simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ)
                  (multiSlotWireAnsBudget M.ℓ))
                  (prependIdsSlot ids (mx (multiWireToSlotAns sub.1)))) := by
              rcases gq with qEnc | qDec <;>
                · simp [oa', prependIdsSlot, prependIdsSlotQ, multiWireToSlotAns, restrictAnsAt,
                    bind_map_left]
                  rfl
            change _ = simulateQ (restrictAnsAt (spec := MultiSlotWireGA Pt M.ℓ)
              (multiSlotWireAnsBudget M.ℓ)) (prependIdsSlot ids oa')
            rw [hPreRHS]
            refine bind_congr fun sub => ?_
            simp only [pure_bind, decR_gameOf_slotG_encode]
            let hS : ShortAnsAt spec ansB (.inr (prependIdsSlotQ ids gq)) sub.1 :=
              shortAns_lift_inr (prependIdsSlotQ ids gq) sub.1 sub.2
            have hSlotShort : ShortAnsAt (SlotG Pt M.ℓ) (sessSlotAnsCap M.ℓ) gq
                (multiWireToSlotAns sub.1) := by
              unfold ShortAnsAt
              rw [encode_sigma_slotG, List.length_append]
              have hLen := shortAns_inr_multiSlotWire_len (bPrim := bPrim) ids gq sub.1 hS
              have hCap := multiSlotWireAnsBudget_le_sessSlotAnsCap ids hqPred
              omega
            exact ih (multiWireToSlotAns sub.1) qRem'
              (hQB' (multiWireToSlotAns sub.1) hSlotShort)
              (hContShort (multiWireToSlotAns sub.1) hSlotShort)
              ⟨(f_end ⟨sub.1, hS⟩).data, (f_end ⟨sub.1, hS⟩).touched⟩ (hPost ⟨sub.1, hS⟩).2.2

/-- **Main semantic `eqOnAnsAt` equivalence of `prependIdsSlotTransducer`:**
on every `SlotG` adversary `A` making `≤ qF` game queries and satisfying `sessSlotQPred ℓ n_red`
along `restrictAnsAt (sessSlotAnsCap ℓ)` paths, `runAdv ... (prependIdsSlotTransducer ℓ w n_red)`
matches `LibsignalInst.prependIdsSlot (idA, idB) A` identically along `multiSlotWireAnsBudget ℓ`. -/
theorem runAdv_prependIdsSlot_eqOnAnsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawPt : LawfulBitCodec Pt)
    {w n qep q qInst T_base n_red qF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n))
    (hnRed : n_red ≤ sessionIOBound ℓ qep n)
    (P_args : SessPrimArgs ℓ Pt)
    (dIds : IdentityKey × IdentityKey)
    (idA idB : IdentityKey)
    (A : OracleComp (unifSpec + SlotG Pt ℓ) Bool)
    (hQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := SlotG Pt ℓ) (sessSlotAnsCap ℓ)) A)
      (fun q => q.isRight = true) qF)
    (hShort : AllGameQueriesShortOn (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotQPred ℓ n_red) A) :
    eqOnAnsAt (spec := MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ)
      (runAdv P_args (MultiSlotWireGA Pt ℓ) (gameOf (SlotG Pt ℓ)) (dIds, ()) () w qF qF 0
        (prependIdsSlotTransducer ℓ w n_red) (fun () => A) ((idA, idB), ()))
      (prependIdsSlot (idA, idB) A) := by
  let M := prependIdsSlotParams ℓ w n_red
  have hB : M.BoundsOK := prependIdsSlotParams_boundsOK hWin hℓ hqInst hW hnRed
  let spec := sessPrimSpec ℓ Pt + MultiSlotWireGA Pt ℓ
  obtain ⟨c₀, c_init, hLoad0, hExec0, _, _, hInv0⟩ := initProg_exec (spec := spec) M hB (idA, idB)
  have hBridge : ∀ {α : Type} (t : OracleComp (unifSpec + spec) α),
      simulateQ (advWire ℓ Pt (MultiSlotWireGA Pt ℓ) (gameOf (SlotG Pt ℓ)) (dIds, ()) ()).bridge.toQueryImpl t =
        t := fun t => by
    induction t using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q mx ih =>
        rcases q with u | (pq | gq) <;>
          exact (by simp only [simulateQ_bind, simulateQ_spec_query]; exact bind_congr fun v => ih v)
  unfold eqOnAnsAt runAdv OracleRAMTransducer.eval
  rw [hBridge]
  unfold OracleRAMTransducer.evalKernel prependIdsSlotTransducer prependIdsSlotTransducerOf
  dsimp only [stepFuel]
  have hEncIn : (advWire ℓ Pt (MultiSlotWireGA Pt ℓ) (gameOf (SlotG Pt ℓ)) (dIds, ()) ()).cIn.encode
      ((idA, idB), ()) = BitCodec.encode ((idA, idB), ()) := rfl
  have hInit : evalRAMPhase (spec := spec) w RAMMacros.none (initProg M) 12000
      (RAMSnapshot.empty rPrepend) (BitCodec.encode ((idA, idB), ())) =
      pure ([], ⟨c_init.data, c_init.touched⟩) := by
    rw [show w = M.w from rfl, evalRAMPhase_eq_ramExec_bind hLoad0, hExec0, pure_bind]
  have hStepF : stepFuel w M.tStep []
      (advWire ℓ Pt (MultiSlotWireGA Pt ℓ) (gameOf (SlotG Pt ℓ)) (dIds, ()) ()).game =
      fun _ => M.tStep := funext fun _ => rfl
  have hSimAdv : P_args.simAdv (MultiSlotWireGA Pt ℓ) =
      simPrimAdv P_args.impl (MultiSlotWireGA Pt ℓ) := by
    funext x; rcases x with _ | (_ | _) <;> rfl
  rw [hEncIn, hInit, pure_bind, hStepF, hSimAdv]
  dsimp only [advWire]
  exact runRAMHandleLoop_prependIdsSlot_eq hLawPt M (bPrim := fun _ => 0) hB P_args (idA, idB)
    n_red rfl A qF hQB hShort ⟨c_init.data, c_init.touched⟩ hInv0

end Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile
