/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import ProofLib.Core.IPM.Engine
public meta import ProofLib.Core.V5.CorePureEval
public import ProofLib.Arm64
public import ProofLib.Arm64.IPM
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Arm64.V4.Arm64V4Arch
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64ShallowBridges
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbOk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbPack -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.V4.Arm64ErasedSteps
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil

/-!
# SPQR v1.6.0 `States::from_pb` ProofLib V5 Bridge, Auto-Stepper, & Shared Epilogues

Live-veneer ProofLib V5 soundness bridge (dead-marking the 6 unreachable `handle_error` panic
blocks `B512..B517`), O(1) `V4CallSpec` callee adapters for all 14 live callees, O(1) V5
`v5_auto_steps` / `v5_enter` engine, stack-alloca & `V2SretWritten` layout helpers, shared
entry/error/ok epilogues, generic drop-loop induction, and pure byte/staging/packing helpers.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk AbiFlavor SepProp SepPersistent Dfrac Entails MachineRegs SimdRegs
  CalleeSavedPreserved CalleeSavedPreservedFor
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj sepConj_left_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  sepForall_intro sepImp_intro sepOr_intro_left sepOr_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
  pers_eq_self pers_dup_box affine_elim
  bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ABI.V2 (FnSpecAt)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (
  AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_extract_slice
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error Poly PolyEncoder PolyDecoder PolynomialError
  ProtoAuthenticator ProtoPolynomialEncoder ProtoPolynomialDecoder
  PolynomialEncoder pbToProtoPolyEncoder PolynomialDecoder pbToProtoPolyDecoder
  V1State States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSent EkSentCt1Received)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Generated.Spqr (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentEBIAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek6EkSentEBIAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtomId
  rNvMs0_NtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct9serializeNtB7_7Ct1Sent7from_pbAtomId
  rNvMs1_NtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek9serializeNtB7_17EkSentCt1Received7from_pbAtomId
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7from_pbAtomId
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7from_pbAtomId
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtomId
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn PolySliceOwn PolyEncoderOwn ProtoPolyEncoderOwn
  ProtoPolyDecoderOwn SpqrErrorOwn SpqrErrorBytesMatch AuthenticatorOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word V1StatePBOwn OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn UnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptPolyEncoderPBOwn PolynomialEncoderPBOwn
  OptPolyDecoderPBOwn PolynomialDecoderPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  statesFromPbSpec StatesResultOwn polyErrTagByte
  UnchunkedCt1SentOwn UnchunkedEkSentOwn
  Ct1SentResultOwn EkSentCt1ReceivedResultOwn
  PolyEncoderFromPbOutOwn PolyDecoderFromPbOutOwn
  dropGlueSpec polyEncoderFromPbCallSpec polyDecoderFromPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom statesFromPbJtAtom statesFromPbCallOffsets
  ct1SentFromPbAtom ekSentCt1RecvFromPbAtom
  polyEncoderFromPbAtom polyDecoderFromPbAtom
  dropGluePoly16Atom dropGluePolyEncoderAtom dropGlueProtoPolyEncoderAtom
  dropGlueCt1SentAtom dropGlueEkSentAtom dropGluePbCt1SentEkRecvAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx SpqrStatesFromPbDeps
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost OptAuthMaxOk V1StateAuthMaxOk
  req_le_max_of_phys_avail
  dealloc_no_refund_ok freeBlockNoRefundSpec add_ofNat_bound ofNat64_ne_nicheMinus1
  leBytes64_length ptsTo_leBytes64_pair
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  optInlineAuthPhys optCallAuthPhys
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed statesFromPbStackNeed
  SpqrErrWitness spqrErrWitness_stateDecode pack_spqrErr_3u64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (
  ekSentCt1RecvFromPbSpec ekSentCt1RecvFromPbPhysNeed ekSentCt1RecvFromPbSlotsNeed
  ekSentCt1RecvFromPbStackNeed ek_sent_ct1_received_from_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt (
  ct1SentFromPbSpec ct1SentFromPbPhysNeed ct1SentFromPbSlotsNeed ct1SentFromPbStackNeed
  ct1_sent_from_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  readSlice_adj_append leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
  truncate8_word32_exact4 x28_bytes7_eq
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_polyEncoder_at_008 pack_polyEncoderTag64_at_000
  sretBytes010_190 sretBytes040_190 sretBytes048_190 sretBytes060_190 sretBytes090_190
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  polyEncTag64 polyEncTag32 NestedVecHeap ProtoPolyEncHeap ProtoPolyDecHeap PolyEncCoreHeap PolyDecCoreHeap
  repack_polyEncoderOwn unpack_polyDecoderOwn
  unpack_protoPolyEncoderOwn repack_protoPolyEncoderOwn
  unpack_protoPolyDecoderOwn repack_protoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (forget_u64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty reclaim_clonedVecBuf
)
open ProofLib.V4 (V4Fn V4Block Op Term Val Ty W MemW CorePureOp BinOp UnOp CmpPred
  VarId BlockId SymId CallConvId AllocaId AllocaSlot V4CallSpec CallConv CallConvTable
  wpFnTerm wpBlockTerm wpOps wpTerm envGet envGetList evalCorePureOp)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch
  AtomLiveVeneersLoaded Arm64AtomHints Arm64AtomBlockHint Arm64AtomCalleeDesc
  Arm64DataRefDesc Arm64AtomSymDesc FrameChunk FrameChunksAbLayout
  Arm64AbiLowerSoundTermNoTpidrWith allocaRes readCallConvArgs readCallConvRets
  callConvToCallSig? checkArm64Atom checkAtomNoTpidr
  wpBlockTerm_step_erased wpOps_cons_pure_erased wpOps_cons_pure_val_erased
  wpOps_cons_load_erased wpOps_cons_store_full_erased wpOps_cons_store_uninit_erased
  wpOps_cons_call_erased wpOps_cons_isaRaw_det1_erased
  wpTerm_ret_erased wpTerm_br_erased wpTerm_condBr_erased wpTerm_condBr_true_erased
  wpTerm_condBr_false_erased wpTerm_switch_arm_erased)

/-! ## 1. Dead-Block Marking & Fast Live-Veneer V5 Soundness Bridge -/

@[expose] def spqrStatesFromPbDeadIds : List Nat := [512, 513, 514, 515, 516, 517]

@[expose] def spqrStatesFromPbChunks : List FrameChunk :=
  [.localAlloca 0 2320, .saved, .localAlloca 1 8,
   .saved, .saved, .saved, .saved, .saved, .saved,
   .saved, .saved, .saved, .saved, .saved, .saved]

@[expose] def spqrStatesFromPbAllocas : List AllocaSlot :=
  [{ size := 2320, align := 16 }, { size := 8, align := 8 }]

@[expose] def spqrStatesFromPbPreserved : List Arm64Loc :=
  [.x 19, .x 20, .x 21, .x 22, .x 23, .x 24, .x 25, .x 26, .x 27, .x 28, .x 29,
   .v 8, .v 9, .v 10, .v 11, .v 12, .v 13, .v 14, .v 15, .sp]

@[expose] def spqrStatesFromPbCc0 : CallConv Arm64Loc :=
  { argLocs := [.x 8, .x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6,
                .v 0, .v 1, .v 2, .v 3, .v 4],
    retLocs := [],
    preservedLocs := spqrStatesFromPbPreserved,
    argTys := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64,
               .v128, .v128, .v128, .v128, .v128],
    retTys := [],
    stackAlign := 16,
    callerReturnSlot := false }

@[expose] def mapIdxFast {α β : Type} (f : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | i, x :: xs => f i x :: mapIdxFast f (i + 1) xs

theorem mapIdxFast_length {α β : Type} (f : Nat → α → β) :
    ∀ (i : Nat) (l : List α), (mapIdxFast f i l).length = l.length
  | _, [] => rfl
  | i, _ :: xs => congrArg Nat.succ (mapIdxFast_length f (i + 1) xs)

theorem mapIdxFast_getElem? {α β : Type} (f : Nat → α → β) :
    ∀ (i : Nat) (l : List α) (k : Nat), (mapIdxFast f i l)[k]? = l[k]?.map (f (i + k))
  | _, [], _ => rfl
  | i, _ :: _, 0 => by simp [mapIdxFast]
  | i, _ :: xs, k + 1 => by
    simp only [mapIdxFast, List.getElem?_cons_succ, mapIdxFast_getElem?]
    congr 1; funext y; congr 1; omega

private theorem mem_mapIdxFast {α β : Type} {f : Nat → α → β} {i : Nat} {l : List α} {y : β} :
    y ∈ mapIdxFast f i l → ∃ k, ∃ (hk : k < l.length), y = f (i + k) l[k] := by
  induction l generalizing i with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
    · rcases ih hmem with ⟨k, hk, rfl⟩
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
      simp [Nat.add_assoc, Nat.add_comm 1]

@[expose] def markDeadBlockHint (deadIds : List Nat) (i : Nat) (bh : Arm64AtomBlockHint) : Arm64AtomBlockHint :=
  if deadIds.contains i then { bh with dead := true } else bh

@[expose] def markDeadBlock (deadIds : List Nat) (i : Nat) (b : V4Block) : V4Block :=
  if deadIds.contains i then { b with ops := [], term := .unreachable } else b

abbrev markDeadHints (hints : Arm64AtomHints) (deadIds : List Nat) : Arm64AtomHints :=
  { hints with blocks := mapIdxFast (markDeadBlockHint deadIds) 0 hints.blocks }

abbrev markDeadFn (fn : V4Fn) (deadIds : List Nat) : V4Fn :=
  { fn with blocks := mapIdxFast (markDeadBlock deadIds) 0 fn.blocks }

private theorem markDeadBlockHint_fields (deadIds : List Nat) (i : Nat) (bh : Arm64AtomBlockHint) :
    (markDeadBlockHint deadIds i bh).off = bh.off ∧
    (markDeadBlockHint deadIds i bh).entryLocs = bh.entryLocs ∧
    (markDeadBlockHint deadIds i bh).spOff = bh.spOff ∧
    (markDeadBlockHint deadIds i bh).saved = bh.saved ∧
    (markDeadBlockHint deadIds i bh).retState = bh.retState ∧
    (markDeadBlockHint deadIds i bh).freeSlots = bh.freeSlots ∧
    (markDeadBlockHint deadIds i bh).d64Spills = bh.d64Spills ∧
    (markDeadBlockHint deadIds i bh).stop = bh.stop ∧
    (markDeadBlockHint deadIds i bh).insnsLen = bh.insnsLen ∧
    (markDeadBlockHint deadIds i bh).undefLocs = bh.undefLocs := by
  dsimp only [markDeadBlockHint]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem checkTermFreeSlots_markDead (bs : List Arm64AtomBlockHint) (deadIds : List Nat)
    (initFreeSlots freeSlots : List Int) (term : Term) :
    ProofLib.Arm64.V4.checkTermFreeSlots (mapIdxFast (markDeadBlockHint deadIds) 0 bs) initFreeSlots freeSlots term =
      ProofLib.Arm64.V4.checkTermFreeSlots bs initFreeSlots freeSlots term := by
  have hElem : ∀ (k : Nat), (match (mapIdxFast (markDeadBlockHint deadIds) 0 bs)[k]? with
      | some (h : Arm64AtomBlockHint) => ProofLib.Arm64.V4.permSlots freeSlots h.freeSlots | none => false) =
      (match bs[k]? with | some (h : Arm64AtomBlockHint) => ProofLib.Arm64.V4.permSlots freeSlots h.freeSlots | none => false) := by
    intro k; rw [mapIdxFast_getElem?]
    cases bs[k]? with
    | none => rfl
    | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.2.2.2.2.1]
  cases term with
  | br t _ => exact hElem t
  | condBr _ t _ e _ =>
    simp only [ProofLib.Arm64.V4.checkTermFreeSlots, mapIdxFast_getElem?]
    cases ht : bs[t]? <;> cases he : bs[e]? <;> simp only [Option.map_none, Option.map_some]
    simp only [(markDeadBlockHint_fields deadIds _ _).2.2.2.2.2.1]
  | switch _ arms defT =>
    simp only [ProofLib.Arm64.V4.checkTermFreeSlots]
    congr 1
    · induction arms with
      | nil => rfl
      | cons a rest ih => simp only [List.all_cons, ih]; congr 1; exact hElem a.1
    · cases defT with
      | none => rfl
      | some p => exact hElem p.1
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl

private theorem checkTermD64Spills_markDead (bs : List Arm64AtomBlockHint) (deadIds : List Nat)
    (d64Spills : List (Arm64Loc × Int)) (term : Term) :
    ProofLib.Arm64.V4.checkTermD64Spills (mapIdxFast (markDeadBlockHint deadIds) 0 bs) d64Spills term =
      ProofLib.Arm64.V4.checkTermD64Spills bs d64Spills term := by
  have hElem : ∀ (k : Nat), (match (mapIdxFast (markDeadBlockHint deadIds) 0 bs)[k]? with
      | some (h : Arm64AtomBlockHint) => ProofLib.Arm64.V4.permD64Spills d64Spills h.d64Spills | none => false) =
      (match bs[k]? with | some (h : Arm64AtomBlockHint) => ProofLib.Arm64.V4.permD64Spills d64Spills h.d64Spills | none => false) := by
    intro k; rw [mapIdxFast_getElem?]
    cases bs[k]? with
    | none => rfl
    | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.2.2.2.2.2.1]
  cases term with
  | br t _ => exact hElem t
  | condBr _ t _ e _ =>
    simp only [ProofLib.Arm64.V4.checkTermD64Spills, mapIdxFast_getElem?]
    cases ht : bs[t]? <;> cases he : bs[e]? <;> simp only [Option.map_none, Option.map_some]
    simp only [(markDeadBlockHint_fields deadIds _ _).2.2.2.2.2.2.1]
  | switch _ arms defT =>
    simp only [ProofLib.Arm64.V4.checkTermD64Spills]
    congr 1
    · induction arms with
      | nil => rfl
      | cons a rest ih => simp only [List.all_cons, ih]; congr 1; exact hElem a.1
    · cases defT with
      | none => rfl
      | some p => exact hElem p.1
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl

private theorem any_d64Spills_markDead (bs : List Arm64AtomBlockHint) (deadIds : List Nat) :
    ((mapIdxFast (markDeadBlockHint deadIds) 0 bs).any fun b => !b.d64Spills.isEmpty) =
      (bs.any fun b => !b.d64Spills.isEmpty) := by
  have aux : ∀ (i : Nat) (l : List Arm64AtomBlockHint),
      ((mapIdxFast (markDeadBlockHint deadIds) i l).any fun b => !b.d64Spills.isEmpty) =
      (l.any fun b => !b.d64Spills.isEmpty) := by
    intro i l; induction l generalizing i with
    | nil => rfl
    | cons x xs ih =>
      simp only [mapIdxFast, List.any_cons, (markDeadBlockHint_fields deadIds _ x).2.2.2.2.2.2.1, ih]
  exact aux 0 bs

private theorem mcfgOfBase_markDead (base : BitVec 64) (entry : BlockId)
    (bs : List Arm64AtomBlockHint) (deadIds : List Nat) :
    ProofLib.Arm64.V4.mcfgOfBase base entry (mapIdxFast (markDeadBlockHint deadIds) 0 bs) =
      ProofLib.Arm64.V4.mcfgOfBase base entry bs := by
  unfold ProofLib.Arm64.V4.mcfgOfBase; congr 1
  have aux : ∀ (i : Nat) (l : List Arm64AtomBlockHint),
      (mapIdxFast (markDeadBlockHint deadIds) i l).map
        (fun h => { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] : ProofLib.V4.MachBlock Arm64.Instr }) =
      l.map (fun h => { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] }) := by
    intro i l; induction l generalizing i with
    | nil => rfl
    | cons x xs ih =>
      simp only [mapIdxFast, List.map_cons, (markDeadBlockHint_fields deadIds _ x).1, ih]
  exact aux 0 bs

private theorem checkArm64AtomBlockInsnsFastLoop_markDead
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (deadIds : List Nat) (mcfg0 : ProofLib.V4.MachCFG Arm64.Instr)
    (initFreeSlots : List Int)
    (entryLocs : BlockId → ProofLib.V4.L1.LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → ProofLib.V4.L1.PreservedMap Arm64Loc)
    (blkRetState : BlockId → ProofLib.V4.L1.SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (forbidTpidr : Bool) (term : Term)
    (count curOff : Nat) (prevWord : Option (BitVec 32)) (remBytes : List (BitVec 8))
    (st : ProofLib.Arm64.V4.Arm64StepState) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int))
    (remOps : List Op) :
    ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc (markDeadHints hints deadIds) mcfg0 initFreeSlots
      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
      count curOff prevWord remBytes st freeSlots d64Spills remOps =
    ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
      count curOff prevWord remBytes st freeSlots d64Spills remOps := by
  rcases hints with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21⟩
  let H0 : Arm64AtomHints := ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21⟩
  let H1 : Arm64AtomHints := markDeadHints H0 deadIds
  have hTailJump26 : ∀ a b c d e f g h i j, ProofLib.Arm64.V4.checkArm64AtomTailJump26Rem a b H1 c d e f g h i j = ProofLib.Arm64.V4.checkArm64AtomTailJump26Rem a b H0 c d e f g h i j := by
    intros; unfold ProofLib.Arm64.V4.checkArm64AtomTailJump26Rem ProofLib.Arm64.V4.checkArm64AtomTailJump26AllocRem; simp only [H1, H0, checkTermFreeSlots_markDead]
  have hJumpTable : ∀ a b c d e f g h i j k l m, ProofLib.Arm64.V4.checkArm64AtomJumpTableRem a b H1 c d e f g h i j k l m = ProofLib.Arm64.V4.checkArm64AtomJumpTableRem a b H0 c d e f g h i j k l m := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have hSingleAdrp : ∀ a b c d e f g h i, ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem a b H1 c d e f g h i = ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem a b H0 c d e f g h i := fun _ _ _ _ _ _ _ _ _ => rfl
  have hAdrpAdd : ∀ a b c d e f g h i, ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem a b H1 c d e f g h i = ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem a b H0 c d e f g h i := fun _ _ _ _ _ _ _ _ _ => rfl
  have hSingleAddLo12 : ∀ a b c d e f g h i, ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem a b H1 c d e f g h i = ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem a b H0 c d e f g h i := fun _ _ _ _ _ _ _ _ _ => rfl
  have hStandalone : ∀ a b c d e f g h i, ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem a b H1 c d e f g h i = ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem a b H0 c d e f g h i := fun _ _ _ _ _ _ _ _ _ => rfl
  have hLdstLo12 : ∀ a b c d e f g h i, ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem a b H1 c d e f g h i = ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem a b H0 c d e f g h i := fun _ _ _ _ _ _ _ _ _ => rfl
  have hLdstLo12Ext : ∀ a b c d e f g h i, ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem a b H1 c d e f g h i = ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem a b H0 c d e f g h i := fun _ _ _ _ _ _ _ _ _ => rfl
  have hAdrpGot : ∀ a b c d e f g h i, ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem a b H1 c d e f g h i = ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem a b H0 c d e f g h i := fun _ _ _ _ _ _ _ _ _ => rfl
  have hGotPair : ∀ a b c d e f g, ProofLib.Arm64.V4.checkArm64AtomGotPairRem a b H1 c d e f g = ProofLib.Arm64.V4.checkArm64AtomGotPairRem a b H0 c d e f g := fun _ _ _ _ _ _ _ => rfl
  have hGotLdr : ∀ a b c d e f g h i, ProofLib.Arm64.V4.checkArm64AtomGotLdrRem a b H1 c d e f g h i = ProofLib.Arm64.V4.checkArm64AtomGotLdrRem a b H0 c d e f g h i := fun _ _ _ _ _ _ _ _ _ => rfl
  have hTlsDesc : ∀ a b c d e, ProofLib.Arm64.V4.checkArm64AtomTlsDesc a b H1 c d e = ProofLib.Arm64.V4.checkArm64AtomTlsDesc a b H0 c d e := fun _ _ _ _ _ => rfl
  have hCall26Ops : ∀ a b c d e f g, ProofLib.Arm64.V4.checkArm64AtomCall26OpsRem a b H1 c d e f g = ProofLib.Arm64.V4.checkArm64AtomCall26OpsRem a b H0 c d e f g := fun _ _ _ _ _ _ _ => rfl
  have hTailBrFast : ∀ a b c d e f g, ProofLib.Arm64.V4.checkArm64AtomTailBrFast a b H1 c d e f g = ProofLib.Arm64.V4.checkArm64AtomTailBrFast a b H0 c d e f g := fun _ _ _ _ _ _ _ => rfl
  have hSwitchFast : ∀ a b c d e f g h i j k, ProofLib.Arm64.V4.checkArm64AtomSwitchFast a H1 b c d e f g h i j k = ProofLib.Arm64.V4.checkArm64AtomSwitchFast a H0 b c d e f g h i j k := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
  have hNonRelocFast : ∀ a b c d e f g h i j k l m n o, ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast a b c H1 d e f g h i j k l m n o = ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast a b c H0 d e f g h i j k l m n o := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have hFree : ∀ a b c, ProofLib.Arm64.V4.checkTermFreeSlots H1.blocks a b c = ProofLib.Arm64.V4.checkTermFreeSlots H0.blocks a b c := fun _ _ _ => checkTermFreeSlots_markDead ..
  have hD64 : ∀ a b, ProofLib.Arm64.V4.checkTermD64Spills H1.blocks a b = ProofLib.Arm64.V4.checkTermD64Spills H0.blocks a b := fun _ _ => checkTermD64Spills_markDead ..
  change ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc H1 mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term count curOff prevWord remBytes st freeSlots d64Spills remOps =
    ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc H0 mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term count curOff prevWord remBytes st freeSlots d64Spills remOps
  induction count using Nat.strong_induction_on generalizing curOff prevWord remBytes st freeSlots d64Spills remOps with
  | _ count ih =>
    match count with
    | 0 =>
      unfold ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop
      simp only [hFree, hD64]
    | n + 1 =>
      have ih_n := ih n (by omega)
      unfold ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop
      dsimp only
      have rwStep : ∀ (m : Nat), m < n + 1 → ∀ a b c d e f g,
          ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc H1 mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term m a b c d e f g =
          ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc H0 mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term m a b c d e f g := fun m hm => ih m hm
      simp only [hTailJump26, hJumpTable, hSingleAdrp, hAdrpAdd, hSingleAddLo12, hStandalone,
        hLdstLo12, hLdstLo12Ext, hAdrpGot, hGotPair, hGotLdr, hTlsDesc, hCall26Ops,
        hTailBrFast, hSwitchFast, hNonRelocFast, hFree, hD64]
      cases AtomSep.ObjLink.relocSiteAt atom.relocs curOff with
      | some r =>
        dsimp only
        cases remOps with
        | nil =>
          cases n with
          | zero => dsimp only; simp only [ih_n]
          | succ n1 =>
            have ih_n1 := rwStep n1 (by omega)
            dsimp only; simp only [ih_n, ih_n1]
        | cons _ _ =>
          cases n with
          | zero => dsimp only; simp only [ih_n]
          | succ n1 =>
            have ih_n1 := rwStep n1 (by omega)
            cases n1 with
            | zero => dsimp only; simp only [ih_n, ih_n1]
            | succ n2 =>
              cases n2 with
              | zero => dsimp only; simp only [ih_n, ih_n1]
              | succ n3 =>
                have ih_n3 := rwStep n3 (by omega)
                dsimp only; simp only [ih_n, ih_n1, ih_n3]
      | none =>
        rcases remBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, remRest⟩⟩⟩⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · dsimp only
          cases _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
          | none => rfl
          | some insn =>
            dsimp only
            cases n with
            | zero => dsimp only; simp only [ih_n]
            | succ m =>
              dsimp only
              cases ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast atom ccTable cc H0 localBaseOff anyBlkD64 forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn st freeSlots d64Spills remOps with
              | step1 st' fs' d64' opsRest => exact ih (m + 1) (by omega) ..
              | probe5 remRest20 st' opsRest =>
                dsimp only
                split
                · exact ih _ (by omega) ..
                · rfl
              | goMulti extra remAfter st' fs' =>
                dsimp only
                split <;> first | rfl | exact ih _ (by omega) ..
              | fail => rfl

private theorem checkArm64AtomBlockInsns_markDead
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (deadIds : List Nat) (mcfg0 : ProofLib.V4.MachCFG Arm64.Instr)
    (initFreeSlots : List Int) (term : Term) (count curOff : Nat)
    (st : ProofLib.Arm64.V4.Arm64StepState) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int))
    (remOps : List Op) :
    ProofLib.Arm64.V4.checkArm64AtomBlockInsns atom ccTable cc (markDeadHints hints deadIds) mcfg0 initFreeSlots
      term count curOff st freeSlots d64Spills remOps =
    ProofLib.Arm64.V4.checkArm64AtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots
      term count curOff st freeSlots d64Spills remOps := by
  have h1 : (fun (b : BlockId) => ((mapIdxFast (markDeadBlockHint deadIds) 0 hints.blocks)[b]?.map Arm64AtomBlockHint.entryLocs).getD []) =
      (fun (b : BlockId) => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []) := by
    funext b; rw [mapIdxFast_getElem?]; cases hints.blocks[b]? with
    | none => rfl | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.1]
  have h2 : (fun (b : BlockId) => ((mapIdxFast (markDeadBlockHint deadIds) 0 hints.blocks)[b]?.map Arm64AtomBlockHint.spOff).getD 0) =
      (fun (b : BlockId) => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0) := by
    funext b; rw [mapIdxFast_getElem?]; cases hints.blocks[b]? with
    | none => rfl | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.2.1]
  have h3 : (fun (b : BlockId) => ((mapIdxFast (markDeadBlockHint deadIds) 0 hints.blocks)[b]?.map Arm64AtomBlockHint.saved).getD []) =
      (fun (b : BlockId) => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []) := by
    funext b; rw [mapIdxFast_getElem?]; cases hints.blocks[b]? with
    | none => rfl | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.2.2.1]
  have h4 : (fun (b : BlockId) => ((mapIdxFast (markDeadBlockHint deadIds) 0 hints.blocks)[b]?.map Arm64AtomBlockHint.retState).getD .inReg) =
      (fun (b : BlockId) => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg) := by
    funext b; rw [mapIdxFast_getElem?]; cases hints.blocks[b]? with
    | none => rfl | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.2.2.2.1]
  unfold ProofLib.Arm64.V4.checkArm64AtomBlockInsns
  rw [h1, h2, h3, h4, any_d64Spills_markDead]
  split
  · exact checkArm64AtomBlockInsnsFastLoop_markDead ..
  · split
    · rfl
    · split <;> exact checkArm64AtomBlockInsnsFastLoop_markDead ..

theorem checkArm64Atom_markDead (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (deadIds : List Nat)
    (hEntry : deadIds.contains fn.entry = false)
    (hOk : checkArm64Atom atom ccTable hints fn = true) :
    checkArm64Atom atom ccTable (markDeadHints hints deadIds) (markDeadFn fn deadIds) = true := by
  unfold checkArm64Atom at hOk ⊢
  change (match ccTable.lookup fn.cc with | none => false | some cc => _) = true
  cases hcc : ccTable.lookup fn.cc with
  | none => simp [hcc] at hOk
  | some cc =>
    simp only [hcc, Bool.and_eq_true] at hOk ⊢
    rcases hOk with ⟨hHdr, hBlks⟩
    constructor
    · unfold ProofLib.Arm64.V4.checkArm64AtomHeaderFor at hHdr ⊢
      rw [mapIdxFast_length, mapIdxFast_length, mapIdxFast_getElem?, mapIdxFast_getElem?]
      simp only [Nat.zero_add]
      cases hhe : hints.blocks[fn.entry]? <;> cases hbe : fn.blocks[fn.entry]? <;>
        simp only [hhe, hbe, Option.map_none, Option.map_some] at hHdr ⊢
      · exact hHdr
      · exact hHdr
      · exact hHdr
      · simp only [markDeadBlockHint, markDeadBlock, hEntry, Bool.false_eq_true, ↓reduceIte]
        exact hHdr
    · rw [mcfgOfBase_markDead]
      have aux : ∀ (i : Nat) (hs : List Arm64AtomBlockHint) (bs : List V4Block),
          ProofLib.Arm64.V4.checkArm64AtomBlocksAux atom ccTable cc hints
            (ProofLib.Arm64.V4.mcfgOfBase 0#64 fn.entry hints.blocks)
            (ProofLib.Arm64.V4.frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) hs bs = true →
          ProofLib.Arm64.V4.checkArm64AtomBlocksAux atom ccTable cc (markDeadHints hints deadIds)
            (ProofLib.Arm64.V4.mcfgOfBase 0#64 fn.entry hints.blocks)
            (ProofLib.Arm64.V4.frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
            (mapIdxFast (markDeadBlockHint deadIds) i hs)
            (mapIdxFast (markDeadBlock deadIds) i bs) = true := by
        intro i hs bs
        induction hs generalizing i bs with
        | nil => cases bs with | nil => intro _; rfl | cons _ _ => intro h; simp [ProofLib.Arm64.V4.checkArm64AtomBlocksAux] at h
        | cons h hs ih =>
          cases bs with
          | nil => intro h; simp [ProofLib.Arm64.V4.checkArm64AtomBlocksAux] at h
          | cons b bs =>
            intro hAll
            simp only [mapIdxFast, ProofLib.Arm64.V4.checkArm64AtomBlocksAux, Bool.and_eq_true] at hAll ⊢
            refine ⟨?_, ih (i + 1) bs hAll.2⟩
            have hb := hAll.1
            dsimp only [markDeadBlockHint, markDeadBlock]
            by_cases hd : deadIds.contains i
            · simp only [hd, ↓reduceIte, ProofLib.Arm64.V4.checkArm64AtomBlock, List.isEmpty_nil, Bool.and_true]
              unfold ProofLib.Arm64.V4.checkArm64AtomBlock at hb
              by_cases hhd : h.dead
              · simp only [hhd, ↓reduceIte, Bool.and_eq_true] at hb; exact hb.1.1
              · simp only [hhd, Bool.false_eq_true, ↓reduceIte] at hb
                by_cases hst : h.stop
                · simp [hst] at hb
                · simp [hst]
            · simp only [hd, Bool.false_eq_true, ↓reduceIte]
              unfold ProofLib.Arm64.V4.checkArm64AtomBlock at hb ⊢
              by_cases hhd : h.dead
              · simp only [hhd, ↓reduceIte] at hb ⊢; exact hb
              · simp only [hhd, Bool.false_eq_true, ↓reduceIte] at hb ⊢
                by_cases hst : h.stop
                · simp [hst] at hb
                · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hb ⊢
                  cases hu : ProofLib.Arm64.V4.checkArm64AtomUndefLocs cc h.undefLocs
                      { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
                        retState := h.retState, spills := hints.spills } b.ops with
                  | none => simp [hu] at hb
                  | some p =>
                    simp only [hu] at hb ⊢
                    rw [checkArm64AtomBlockInsns_markDead]
                    exact hb
      exact aux 0 hints.blocks fn.blocks hBlks

theorem checkAtomNoTpidr_markDead (atom : CodeAtom) (hints : Arm64AtomHints)
    (deadIds : List Nat) (hOk : checkAtomNoTpidr atom hints = true) :
    checkAtomNoTpidr atom (markDeadHints hints deadIds) = true := by
  unfold checkAtomNoTpidr at hOk ⊢
  simp only [List.all_eq_true] at hOk ⊢
  intro bh' hmem
  rcases mem_mapIdxFast hmem with ⟨k, hk, rfl⟩
  have hbh := hOk hints.blocks[k] (List.getElem_mem hk)
  dsimp only [markDeadBlockHint]
  split
  · simp
  · exact hbh

private theorem statesFromPb_relocs_covered :
    statesFromPbAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      statesFromPbCallOffsets.contains r.offset ||
      ([11480, 11492, 11504, 11516, 11528, 11540] : List Nat).contains r.offset) = true := by
  decide +kernel

theorem spqrStatesFromPb_liveVeneers {pl : LinkPlacement} (hpl : SpqrStatesFromPbPlacement pl)
    (hints : Arm64AtomHints)
    (hDead : (markDeadHints hints spqrStatesFromPbDeadIds).blocks.all
      (fun b => b.dead || b.off + b.insnsLen * 4 <= 11480 || 11540 < b.off) = true) :
    emp ⊢ AtomLiveVeneersLoaded statesFromPbAtom (markDeadHints hints spqrStatesFromPbDeadIds) pl := by
  refine ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_relocs fun r hmem hkind hlive => ?_
  have hr := (List.all_eq_true.mp statesFromPb_relocs_covered) r hmem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcall | hdeadOff
  · exact hpl.ven_states_from_pb r.offset (List.contains_iff_mem.mp hcall)
  · exfalso
    rcases hlive with ⟨b, hbMem, hbd0, hle, hlt⟩
    have hbd := (List.all_eq_true.mp hDead) b hbMem
    have hrange : 11480 ≤ r.offset ∧ r.offset ≤ 11540 := by
      have hmemOff := List.contains_iff_mem.mp hdeadOff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemOff
      omega
    simp only [hbd0, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hbd
    omega

theorem fnUsesTlsBase_markDead (fn : V4Fn) (deadIds : List Nat)
    (h : ProofLib.Arm64.V4.fnUsesTlsBase fn = false) :
    ProofLib.Arm64.V4.fnUsesTlsBase (markDeadFn fn deadIds) = false := by
  unfold ProofLib.Arm64.V4.fnUsesTlsBase at h ⊢
  rw [Bool.eq_false_iff] at h ⊢
  intro hany
  apply h
  rw [List.any_eq_true] at hany ⊢
  rcases hany with ⟨b', hb'Mem, hb'Any⟩
  obtain ⟨k, hlt, rfl⟩ := List.getElem_of_mem hb'Mem
  have hk : k < fn.blocks.length := by
    have hlen : (markDeadFn fn deadIds).blocks.length = fn.blocks.length :=
      mapIdxFast_length (markDeadBlock deadIds) 0 fn.blocks
    omega
  have hget := mapIdxFast_getElem? (markDeadBlock deadIds) 0 fn.blocks k
  rw [List.getElem?_eq_getElem (by simpa [markDeadFn, mapIdxFast_length] using hk),
    List.getElem?_eq_getElem hk, Nat.zero_add] at hget
  simp only [Option.map_some, Option.some.injEq] at hget
  rw [hget] at hb'Any
  unfold markDeadBlock at hb'Any
  split at hb'Any
  · simp at hb'Any
  · exact ⟨fn.blocks[k], List.getElem_mem hk, hb'Any⟩

theorem frameChunksAb_spqrStatesFromPb {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout 2432 spqrStatesFromPbChunks ab) :
    ab 0 + 2328#64 = ab 1 := by
  rcases h with ⟨sp0, _, rfl⟩
  change sp0 + BitVec.ofInt 64 (-2432) + 2328#64 = sp0 + BitVec.ofInt 64 (-104)
  bv_omega

theorem raiseFn_markDead_getElem? (fn1 : V4Fn) (deadIds : List Nat) (bid : BlockId)
    {b1 b2 : V4Block}
    (hLive : deadIds.contains bid = false)
    (h1 : fn1.blocks[bid]? = some b1)
    (h2 : ProofLib.V4.L2.raiseBlock .erased {} b1 = b2) :
    (ProofLib.V4.L2.raiseFn .erased (markDeadFn fn1 deadIds) {}).blocks[bid]? = some b2 := by
  refine ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased (markDeadFn fn1 deadIds) {} bid
    (Or.inl rfl) ?_ h2
  change (mapIdxFast (markDeadBlock deadIds) 0 fn1.blocks)[bid]? = some b1
  rw [mapIdxFast_getElem?, Nat.zero_add, h1]
  simp only [Option.map_some, markDeadBlock, hLive, Bool.false_eq_true, ↓reduceIte]

/-! ## 2. V5 Callee `V4CallSpec`s, `Arm64EnvCtx`, & Top-Level Soundness Wrapper -/

@[expose] def v5A64 (args : List Val) (i : Nat) : BitVec 64 := (args.getD i (.int .w64 0#64)).as64

@[expose] def shimV5Spec : V4CallSpec SepProp :=
  { cc := 1, pre := fun _ => emp, post := fun _ rets => ⌜rets = []⌝ }

@[expose] def allocV5Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  { cc := 2,
    pre := fun args =>
      let req := (v5A64 args 0).toNat; let align := (v5A64 args 1).toNat
      ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
        mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail,
    post := fun args rets =>
      let req := (v5A64 args 0).toNat
      ∃ₛ ret : BitVec 64, ⌜rets = [.int .w64 ret] ∧ ret ≠ 0#64 ∧ ret.toNat % 16 = 0 ∧
          ret.toNat + req ≤ USER_VA_LIMIT ∧ ret.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ret req ∗ m.Block ret req ∗
        m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req) }

@[expose] def deallocV5Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  { cc := 4,
    pre := fun args =>
      |==> (⌜v5A64 args 0 = ptr ∧ ptr ≠ 0#64⌝ ∗
        ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap physAvail slotsAvail),
    post := fun _ rets => ⌜rets = []⌝ ∗ m.Heap physAvail slotsAvail }

@[expose] def memcpyV5Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  { cc := 3,
    pre := fun args =>
      let dst := v5A64 args 0; let src := v5A64 args 1; let n := v5A64 args 2
      ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs,
    post := fun args rets =>
      let dst := v5A64 args 0; let src := v5A64 args 1
      ⌜rets = [.int .w64 dst]⌝ ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs }

@[expose] def dropGlueV5Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (sz : Nat) (ownP : SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  { cc := 5,
    pre := fun args =>
      ⌜v5A64 args 0 = ptr ∧ ptr.toNat + sz ≤ 2 ^ 64⌝ ∗ ownP ∗ m.Heap physAvail slotsAvail,
    post := fun _ rets => ⌜rets = []⌝ ∗
      (∃ₛ physAfter : Nat, ⌜physAvail ≤ physAfter⌝ ∗ ptsToUninit ptr sz ∗ m.Heap physAfter slotsAvail) }

@[expose] def ct1SentFromPbV5Spec {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : V1State.Unchunked.Ct1Sent) (physAvail slotsAvail physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  { cc := 6,
    pre := fun args =>
      ⌜v5A64 args 0 = outPtr ∧ v5A64 args 1 = pbPtr ∧
        outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 0x80 ∗ UnchunkedCt1SentPBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail,
    post := fun _ rets =>
      ⌜rets = []⌝ ∗
        (∃ₛ pa' sa' : Nat, ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
          ptsToUninit pbPtr 0x80 ∗ m.Heap pa' sa') }

@[expose] def ekSentCt1RecvFromPbV5Spec {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : V1State.Unchunked.EkSentCt1Received) (physAvail slotsAvail physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  { cc := 6,
    pre := fun args =>
      ⌜v5A64 args 0 = outPtr ∧ v5A64 args 1 = pbPtr ∧
        outPtr.toNat + 0x68 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x68 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 0x68 ∗ UnchunkedEkSentCt1ReceivedPBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail,
    post := fun _ rets =>
      ⌜rets = []⌝ ∗
        (∃ₛ pa' sa' : Nat, ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
            (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
          ptsToUninit pbPtr 0x68 ∗ m.Heap pa' sa') }

@[expose] def polyEncFromPbV5Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64) (epb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder) (physAvail slotsAvail physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  { cc := 6,
    pre := fun args =>
      |==> (⌜v5A64 args 0 = outPtr ∧ v5A64 args 1 = pbPtr ∧
        PolyEncoder.fromPb epb = .ok res ∧
        outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 0x190 ∗ ProtoPolyEncoderOwn m.Block pbPtr .full epb ∗ m.Heap physAvail slotsAvail),
    post := fun _ rets =>
      ⌜rets = []⌝ ∗
        (∃ₛ pa' sa' : Nat, ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          PolyEncoderFromPbOutOwn m.Block outPtr res ∗
          ptsToUninit pbPtr 0x38 ∗ m.Heap pa' sa') }

@[expose] def polyDecFromPbV5Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64) (dpb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder) (physAvail slotsAvail physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  { cc := 7,
    pre := fun args =>
      |==> (⌜v5A64 args 0 = outPtr ∧ v5A64 args 1 = pbPtr ∧
        PolyDecoder.fromPb dpb = .ok res ∧
        outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 0x190 ∗ ProtoPolyDecoderOwn m.Block pbPtr .full dpb ∗ m.Heap physAvail slotsAvail),
    post := fun _ rets =>
      ∃ₛ v0 v1 v2 v3 v4 : BitVec 128,
        ⌜rets = [.v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4]⌝ ∗
        (∃ₛ pa' sa' : Nat, ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          PolyDecoderFromPbOutOwn m.Block outPtr res ∗
          ptsToUninit pbPtr 0x28 ∗ m.Heap pa' sa') }

@[expose] def statesFromPbV5Calls {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) :
    SymId → CallConvId → V4CallSpec SepProp → Prop
  | 2, 1, s => s = shimV5Spec
  | 3, 2, s => ∃ pa sa, s = allocV5Spec m pa sa
  | 4, 3, s => ∃ dq srcBs, s = memcpyV5Spec dq srcBs
  | 5, 4, s => ∃ ptr req pa sa, s = deallocV5Spec m ptr req pa sa
  | 6, 5, s => ∃ ptr u pa sa, s = dropGlueV5Spec m ptr 0x80 (UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u) pa sa
  | 7, 6, s => ∃ outPtr pbPtr pb pa sa,
      (StatesFromPbBase.OptAuthMaxOk pb.auth ∨ pa ≤ MAX_MALLOC_REQ) ∧
      s = ekSentCt1RecvFromPbV5Spec (F := F) m outPtr pbPtr pb pa sa
            (ekSentCt1RecvFromPbPhysNeed deps pb) (ekSentCt1RecvFromPbSlotsNeed deps pb)
  | 8, 6, s => ∃ outPtr pbPtr epb res pa sa,
      s = polyEncFromPbV5Spec m outPtr pbPtr epb res pa sa (deps.encPhysNeed epb) (deps.encSlotsNeed epb)
  | 9, 5, s => ∃ ptr epb pa sa, s = dropGlueV5Spec m ptr 0x38 (ProtoPolyEncoderOwn m.Block ptr .full epb) pa sa
  | 10, 7, s => ∃ outPtr pbPtr dpb res pa sa,
      s = polyDecFromPbV5Spec m outPtr pbPtr dpb res pa sa (deps.decPhysNeed dpb) (deps.decSlotsNeed dpb)
  | 11, 6, s => ∃ outPtr pbPtr pb pa sa,
      (StatesFromPbBase.OptAuthMaxOk pb.auth ∨ pa ≤ MAX_MALLOC_REQ) ∧
      s = ct1SentFromPbV5Spec (F := F) m outPtr pbPtr pb pa sa
            (ct1SentFromPbPhysNeed deps pb) (ct1SentFromPbSlotsNeed deps pb)
  | 12, 5, s => ∃ ptr polys pa sa, polys.length = 16 ∧
      s = dropGlueV5Spec m ptr 0x180 (PolySliceOwn m.Block ptr .full polys) pa sa
  | 13, 5, s => ∃ ptr enc pa sa, s = dropGlueV5Spec m ptr 0x190 (PolyEncoderOwn m.Block ptr .full enc) pa sa
  | 14, 5, s => ∃ ptr uc pa sa, s = dropGlueV5Spec m ptr 0x80 (UnchunkedCt1SentOwn (F := F) m.Block ptr .full uc) pa sa
  | 15, 5, s => ∃ ptr uc pa sa, s = dropGlueV5Spec m ptr 0x50 (UnchunkedEkSentOwn (F := F) m.Block ptr .full uc) pa sa
  | _, _, _ => False

@[expose] def statesFromPbV5EnvCtx {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Arm64EnvCtx :=
  { symAddr := fun
      | 0 => pl.atomAddr statesFromPbJtAtom.id
      | 1 => pl.atomAddr statesFromPbAtom.id
      | _ => 0#64,
    calls := statesFromPbV5Calls deps,
    callsInd := fun _ _ _ => False }

@[expose] def sretInitOwn {F : ShaCompress} (sretPtr : BitVec 64) (pb : V1State) : SepProp :=
  match States.from_pb spqrPolyApi (spqrAuthApi F) pb with
  | .ok _ => ptsToUninit sretPtr 0x3a0
  | .error _ => ptsToUninit sretPtr 0x20 ∗
      (∃ₛ tail : List (BitVec 8), ⌜tail.length = 0x380⌝ ∗ ptsTo (sretPtr + 0x20#64) .full tail)

@[expose] def statesFromPbV5Pre {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (args : List Val) : SepProp :=
  ⌜v5A64 args 1 = pbPtr ∧ v5A64 args 0 = sretPtr ∧
    pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ pbPtr.toNat % 8 = 0 ∧
    sretPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
    physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    sretInitOwn (F := F) sretPtr pb ∗ V1StatePBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail

@[expose] def statesFromPbV5Post {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : AllocaId → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat) (_ : List Val) : SepProp :=
  |==> (allocaRes spqrStatesFromPbAllocas allocaBase ∗
    (∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - statesFromPbPhysNeed deps pb ≤ physAfter ∧
        slotsAvail - statesFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
      StatesResultOwn (F := F) m.Block sretPtr .full (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0xe0 ∗ m.Heap physAfter slotsAfter))

@[expose] def statesFromPbV5TailPost {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : AllocaId → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat) (rets : List Val) : SepProp :=
  statesFromPbV5Post deps allocaBase pbPtr sretPtr pb physAvail slotsAvail rets

private theorem resolveTarget_atom0 (pl : LinkPlacement) (id : AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [LinkPlacement.resolveTarget]

private theorem resolveTarget_sym0 (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp [LinkPlacement.resolveTarget]

private theorem bv64_add_add {x a b c : BitVec 64} (h : a + b = c := by rfl) :
    x + a + b = x + c := by
  rw [BitVec.add_assoc, h]

private theorem bv64_sub_add {x a b c : BitVec 64} (h : b - a = c := by rfl) :
    (x - a) + b = x + c := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← h, BitVec.sub_eq_add_neg, BitVec.add_comm b (-a)]

private theorem bv64_add_bnd {x : BitVec 64} {n k m : Nat}
    (hx : x.toNat + n ≤ 2 ^ 64) (hk : k + m ≤ n := by decide) :
    (x + BitVec.ofNat 64 k).toNat + m ≤ 2 ^ 64 := by
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_trunc_trunc (x : BitVec 64) {m k : Nat} (h : k ≤ m := by decide) :
    (x.truncate m).truncate k = x.truncate k :=
  BitVec.setWidth_setWidth_of_le x h

theorem spqrStatesFromPb_v5_sound {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode_main : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hcode_ek : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn1 : V4Fn)
    (hChk : checkArm64Atom statesFromPbAtom ccTable hints fn1 = true)
    (hNoTls : ProofLib.Arm64.V4.fnUsesTlsBase fn1 = false)
    (hDead : (markDeadHints hints spqrStatesFromPbDeadIds).blocks.all
      (fun b => b.dead || b.off + b.insnsLen * 4 <= 11480 || 11540 < b.off) = true)
    (hEntry : fn1.entry = 0)
    (hCcId : fn1.cc = 0)
    (hCc0 : ccTable.lookup 0 = some spqrStatesFromPbCc0)
    (hCc1 : ccTable.lookup 1 = some { argLocs := [], retLocs := [], preservedLocs := spqrStatesFromPbPreserved, argTys := [], retTys := [], stackAlign := 16, callerReturnSlot := false })
    (hCc2 : ccTable.lookup 2 = some { argLocs := [.x 0, .x 1], retLocs := [.x 0], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64, .int .w64], retTys := [.int .w64], stackAlign := 16, callerReturnSlot := false })
    (hCc3 : ccTable.lookup 3 = some { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64, .int .w64, .int .w64], retTys := [.int .w64], stackAlign := 16, callerReturnSlot := false })
    (hCc4 : ccTable.lookup 4 = some { argLocs := [.x 0, .x 1, .x 2], retLocs := [], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64, .int .w64, .int .w64], retTys := [], stackAlign := 16, callerReturnSlot := false })
    (hCc5 : ccTable.lookup 5 = some { argLocs := [.x 0], retLocs := [], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64], retTys := [], stackAlign := 16, callerReturnSlot := false })
    (hCc6 : ccTable.lookup 6 = some { argLocs := [.x 0, .x 1], retLocs := [], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64, .int .w64], retTys := [], stackAlign := 16, callerReturnSlot := false })
    (hCc7 : ccTable.lookup 7 = some { argLocs := [.x 0, .x 1], retLocs := [.v 0, .v 1, .v 2, .v 3, .v 4], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64, .int .w64], retTys := [.v128, .v128, .v128, .v128, .v128], stackAlign := 16, callerReturnSlot := false })
    (hFrame : hints.frameSize = 2432)
    (hChunks : hints.chunks = spqrStatesFromPbChunks)
    (hAllocas : fn1.allocas = spqrStatesFromPbAllocas)
    (hDataRefs : hints.dataRefs = [{ sym := 1, target := .atom statesFromPbAtom.id 0, addend := 0, symAddend := 0 }])
    (hSyms : hints.syms = [{ sym := 0, target := .atom statesFromPbJtAtom.id 0, addend := 0 }])
    (hCallees : hints.callees.all (fun d =>
      (d.sym == 2 && d.ccId == 1 && d.target == .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 3 && d.ccId == 2 && d.target == .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 4 && d.ccId == 3 && d.target == .sym "memcpy" false && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 5 && d.ccId == 4 && d.target == .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 6 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 7 && d.ccId == 6 && d.target == .atom ekSentCt1RecvFromPbAtom.id 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 8 && d.ccId == 6 && d.target == .atom rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7from_pbAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 9 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 10 && d.ccId == 7 && d.target == .atom rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7from_pbAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 11 && d.ccId == 6 && d.target == .atom ct1SentFromPbAtom.id 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 12 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 13 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 14 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentEBIAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 15 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek6EkSentEBIAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 16 && d.ccId == 8)) = true)
    (hGotRefs : hints.gotRefs = []) (hIndCalls : hints.indCalls = [])
    (hIndCallees : hints.indCallees = []) (hGotPairs : hints.gotPairs = [])
    (hTlsDesc : hints.tlsDescRefs = []) (hTailAlloc : hints.tailAllocCallees = [])
    (hIndExt : hints.indCalleesExt = []) (hNoTailInd : hints.tailAllocIndCallees = [])
    (hJtExt : hints.jumpTablesExt = [])
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (physAvail slotsAvail : Nat)
    (hWp : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      FrameChunksAbLayout 2432 spqrStatesFromPbChunks ab →
      (ctx ∗ statesFromPbV5Pre (F := F) m pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
          (readCallConvArgs spqrStatesFromPbCc0 rb) ∗
        allocaRes spqrStatesFromPbAllocas ab) ⊢
        wpBlockTerm arm64V4Arch .erased (statesFromPbV5EnvCtx deps) { tlsBase := 0#64 }
          (ProofLib.V4.L2.raiseFn .erased (markDeadFn fn1 spqrStatesFromPbDeadIds) {}) ab
          (statesFromPbV5Post deps ab pbPtr sretPtr pb physAvail slotsAvail)
          (statesFromPbV5TailPost deps ab pbPtr sretPtr pb physAvail slotsAvail)
          (fun out _ => onExit out) 0 (readCallConvArgs spqrStatesFromPbCc0 rb))
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl (markDeadFn fn1 spqrStatesFromPbDeadIds) = true := by decide +kernel) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) .sysv := by
  let hintsLive := markDeadHints hints spqrStatesFromPbDeadIds
  let fn1Live := markDeadFn fn1 spqrStatesFromPbDeadIds
  let fn2Live := ProofLib.V4.L2.raiseFn .erased fn1Live {}
  have hChkLive : checkArm64Atom statesFromPbAtom ccTable hintsLive fn1Live = true :=
    checkArm64Atom_markDead statesFromPbAtom ccTable hints fn1 spqrStatesFromPbDeadIds
      (by rw [hEntry]; decide) hChk
  have hNoTlsLive : ProofLib.Arm64.V4.fnUsesTlsBase fn1Live = false :=
    fnUsesTlsBase_markDead fn1 spqrStatesFromPbDeadIds hNoTls
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded statesFromPbAtom hintsLive pl :=
    Entails.trans (AtomSep.affine_elim ctx) (spqrStatesFromPb_liveVeneers hpl hints hDead)
  have hLower1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbV5EnvCtx deps) spqrStatesFromPbCc0
      (hintsLive.frameSize + statesSubStackNeed deps) .sysv
      (FrameChunksAbLayout hintsLive.frameSize hintsLive.chunks) fn1Live := by
    refine ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit statesFromPbAtom pl ctx
      ccTable spqrStatesFromPbCc0 hintsLive fn1Live (statesFromPbV5EnvCtx deps)
      (statesSubStackNeed deps) (fun _ => statesSubStackNeed deps)
      (by change ccTable.lookup fn1.cc = some spqrStatesFromPbCc0; rw [hCcId]; exact hCc0)
      (by intro l hl; simp only [Arm64Loc.aapcs64Preserved, spqrStatesFromPbCc0, spqrStatesFromPbPreserved, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; tauto)
      hNoTlsLive hcode_main hVenLive hChkLive (fun _ _ => Nat.le_refl _)
      ?_ ?_
      (indCalleeStack := fun d => d.stackNeed)
      (hIndStackLe := fun d hd => by rw [hIndCallees] at hd; cases hd)
      (hCallsInd := fun d _ _ _ _ hd => by rw [hIndCallees] at hd; cases hd)
      (hGotPairs := fun d hd => by rw [hGotPairs] at hd; cases hd)
      (hTlsDescRefs := fun d hd => by rw [hTlsDesc] at hd; cases hd)
      (hTailTop := Or.inr (Or.inl (by decide)))
      (hIndCalls := fun d _ _ _ hd => by rw [hIndCalls] at hd; cases hd)
      (hGotRefs := fun d hd => by rw [hGotRefs] at hd; cases hd)
      (hSyms := ?_)
      (hNoTailAlloc := fun d hd => by rw [hTailAlloc] at hd; cases hd)
      (hNoIndExt := fun d hd => by rw [hIndExt] at hd; cases hd)
      (hNoTailInd := hNoTailInd)
      (hJumpTablesExt := fun d hd => by rw [hJtExt] at hd; cases hd)
      (hNoStxr := hNoStxr)
    · intro desc calleeCc sig spec hmem hcc_d hsig hcall
      have hd := (List.all_eq_true.mp hCallees) desc hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
      rcases hd with (((((((((((((⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩ | ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) |
        ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) | ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) |
        ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) | ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) |
        ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) | ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) |
        ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) | ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) |
        ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) | ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) |
        ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) | ⟨⟨⟨⟨hsym, hcid⟩, htgt⟩, hadd⟩, hflav⟩) | ⟨hsym, hcid⟩
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc1] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall; subst hcall
        refine ⟨rfl, ?_⟩; rw [resolveTarget_sym0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig (Nat.zero_le _)
          (fun _ => Entails.rfl)
          (fun _ _ => by dsimp only [shimV5Spec, readCallConvRets]; ipm enter as _; ipm goal pure; rfl)
          deps.shim_ok
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc2] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall; rcases hcall with ⟨pa, sa, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_sym0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
          (fun _ => Entails.rfl)
          (fun rb rb' => by
            dsimp only [allocV5Spec, rdlAllocSpec, readCallConvArgs, readCallConvRets, v5A64,
              List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
              Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64]
            ipm enter as [pure hp, [hu, [hblk, hheap]]]
            ipm goal exists rb'.x0; ipm goal split left []
            · ipm goal pure; exact ⟨rfl, hp⟩
            · ipm frame!)
          (deps.alloc_ok pa sa)
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc3] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall; rcases hcall with ⟨dq, srcBs, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_sym0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig (Nat.zero_le _)
          (fun _ => Entails.rfl)
          (fun rb rb' => by
            dsimp only [memcpyV5Spec, memcpyUninitSpec, readCallConvArgs, readCallConvRets, v5A64,
              List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
              Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64]
            ipm enter as [hd, [hs, pure hr]]; ipm goal split left []
            · ipm goal pure; change [Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0]; rw [hr]
            · ipm frame!)
          (deps.memcpy_ok dq srcBs)
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc4] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall; rcases hcall with ⟨ptr, req, pa, sa, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_sym0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
          (fun _ => Entails.rfl)
          (fun _ _ => by
            dsimp only [deallocV5Spec, freeBlockNoRefundSpec, readCallConvRets]
            ipm enter as h; ipm goal split left []; · ipm goal pure; rfl
            · ipm goal exact h)
          (ProofLib.Arm64.V5.abiCallOk_bupd_pre (dealloc_no_refund_ok deps ptr req pa sa))
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc5] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall; rcases hcall with ⟨ptr, u, pa, sa, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_atom0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          (fun _ => Entails.rfl)
          (fun _ _ => by dsimp only [dropGlueV5Spec, dropGlueSpec, readCallConvRets]; ipm enter as h; ipm goal split left []; · ipm goal pure; rfl
                         · ipm goal exact h)
          (deps.drop_pb_ct1_ek_ok ptr u pa sa)
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc6] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall
        rcases hcall with ⟨outPtr, pbPtr', pb', pa, sa, hmax, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_atom0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
          (fun _ => Entails.rfl)
          (fun _ _ => by dsimp only [ekSentCt1RecvFromPbV5Spec, ekSentCt1RecvFromPbSpec, readCallConvRets]; ipm enter as h; ipm goal split left []; · ipm goal pure; rfl
                         · ipm goal exact h)
          (ek_sent_ct1_received_from_pb_atom_ok m deps outPtr pbPtr' pb' pa sa
            (ekSentCt1RecvFromPbPhysNeed deps pb') (ekSentCt1RecvFromPbSlotsNeed deps pb')
            (ekSentCt1RecvFromPbStackNeed deps) hpl hcode_ek hmax (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc6] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall
        rcases hcall with ⟨outPtr, pbPtr', epb, res, pa, sa, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_atom0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
          (fun _ => Entails.rfl)
          (fun _ _ => by dsimp only [polyEncFromPbV5Spec, polyEncoderFromPbCallSpec, readCallConvRets]; ipm enter as h; ipm goal split left []; · ipm goal pure; rfl
                         · ipm goal exact h)
          (ProofLib.Arm64.V5.abiCallOk_bupd_pre (deps.poly_enc_from_pb_ok outPtr pbPtr' epb res pa sa))
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc5] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall; rcases hcall with ⟨ptr, epb, pa, sa, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_atom0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
          (fun _ => Entails.rfl)
          (fun _ _ => by dsimp only [dropGlueV5Spec, dropGlueSpec, readCallConvRets]; ipm enter as h; ipm goal split left []; · ipm goal pure; rfl
                         · ipm goal exact h)
          (deps.drop_proto_poly_enc_ok ptr epb pa sa)
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc7] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall
        rcases hcall with ⟨outPtr, pbPtr', dpb, res, pa, sa, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_atom0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
          (fun _ => Entails.rfl)
          (fun _ rb' => by
            dsimp only [polyDecFromPbV5Spec, polyDecoderFromPbCallSpec, readCallConvRets]
            ipm enter as h
            ipm goal exists rb'.simd.v0; ipm goal exists rb'.simd.v1; ipm goal exists rb'.simd.v2; ipm goal exists rb'.simd.v3; ipm goal exists rb'.simd.v4
            ipm goal split left []; · ipm goal pure; rfl
            · ipm goal exact h)
          (ProofLib.Arm64.V5.abiCallOk_bupd_pre (deps.poly_dec_from_pb_ok outPtr pbPtr' dpb res pa sa))
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc6] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall
        rcases hcall with ⟨outPtr, pbPtr', pb', pa, sa, hmax, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_atom0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
          (fun _ => Entails.rfl)
          (fun _ _ => by dsimp only [ct1SentFromPbV5Spec, ct1SentFromPbSpec, readCallConvRets]; ipm enter as h; ipm goal split left []; · ipm goal pure; rfl
                         · ipm goal exact h)
          (ct1_sent_from_pb_atom_ok m deps outPtr pbPtr' pb' pa sa
            (ct1SentFromPbPhysNeed deps pb') (ct1SentFromPbSlotsNeed deps pb')
            (ct1SentFromPbStackNeed deps) hpl hcode_ct1 hmax (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc5] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall
        rcases hcall with ⟨ptr, polys, pa, sa, hlen, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_atom0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
          (fun _ => Entails.rfl)
          (fun _ _ => by dsimp only [dropGlueV5Spec, dropGlueSpec, readCallConvRets]; ipm enter as h; ipm goal split left []; · ipm goal pure; rfl
                         · ipm goal exact h)
          (deps.drop_poly16_polys_ok ptr polys pa sa hlen)
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc5] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall; rcases hcall with ⟨ptr, enc, pa, sa, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_atom0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
          (fun _ => Entails.rfl)
          (fun _ _ => by dsimp only [dropGlueV5Spec, dropGlueSpec, readCallConvRets]; ipm enter as h; ipm goal split left []; · ipm goal pure; rfl
                         · ipm goal exact h)
          (deps.drop_poly_enc_ok ptr enc pa sa)
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc5] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall; rcases hcall with ⟨ptr, uc, pa, sa, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_atom0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          (fun _ => Entails.rfl)
          (fun _ _ => by dsimp only [dropGlueV5Spec, dropGlueSpec, readCallConvRets]; ipm enter as h; ipm goal split left []; · ipm goal pure; rfl
                         · ipm goal exact h)
          (deps.drop_ct1_sent_ok ptr uc pa sa)
      · simp only [hsym, hcid, htgt, hadd, hflav] at hcc_d hsig hcall ⊢; rw [hCc5] at hcc_d; injection hcc_d with hcc_d; subst hcc_d
        dsimp only [statesFromPbV5EnvCtx, statesFromPbV5Calls] at hcall; rcases hcall with ⟨ptr, uc, pa, sa, rfl⟩
        refine ⟨rfl, ?_⟩; rw [resolveTarget_atom0]
        exact ProofLib.Arm64.V4.ErasedSteps.fnSpecAt_of_abiCallOk_v4 hsig
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          (fun _ => Entails.rfl)
          (fun _ _ => by dsimp only [dropGlueV5Spec, dropGlueSpec, readCallConvRets]; ipm enter as h; ipm goal split left []; · ipm goal pure; rfl
                         · ipm goal exact h)
          (deps.drop_ek_sent_ok ptr uc pa sa)
      · rw [hsym, hcid] at hcall; cases hcall
    · intro desc hmem
      change desc ∈ hints.dataRefs at hmem; rw [hDataRefs] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem
      simp [statesFromPbV5EnvCtx, LinkPlacement.resolveTarget]
    · intro desc hmem
      change desc ∈ hints.syms at hmem; rw [hSyms] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem
      simp [statesFromPbV5EnvCtx, LinkPlacement.resolveTarget]
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased ctx ‹SepPersistent ctx› fn2Live fn1Live :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx ‹SepPersistent ctx›
      fn1Live ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
  have hLower2 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbV5EnvCtx deps) spqrStatesFromPbCc0
      (hintsLive.frameSize + statesSubStackNeed deps) .sysv
      (FrameChunksAbLayout hintsLive.frameSize hintsLive.chunks) fn2Live :=
    hLower1.of_refines (ProofLib.V4.L2.raiseFn_meta .erased fn1Live {}).2.2 Entails.rfl hRef
  have hAlloc2 : fn2Live.allocas = spqrStatesFromPbAllocas := by
    rw [(ProofLib.V4.L2.raiseFn_meta .erased fn1Live {}).2.2]; exact hAllocas
  have hEntry2 : fn2Live.entry = 0 := by
    rw [(ProofLib.V4.L2.raiseFn_meta .erased fn1Live {}).2.1]; exact hEntry
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [statesFromPbSpec] at hcap ⊢
  have hcap' : hintsLive.frameSize + statesSubStackNeed deps ≤ cap := by
    change hints.frameSize + statesSubStackNeed deps ≤ cap
    rw [hFrame]; change 0x980 + statesSubStackNeed deps ≤ cap at hcap; omega
  let postRes : List Val → SepProp := fun _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - statesFromPbPhysNeed deps pb ≤ physAfter ∧
        slotsAvail - statesFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
      StatesResultOwn (F := F) m.Block sretPtr .full (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0xe0 ∗ m.Heap physAfter slotsAfter
  obtain ⟨ab, hLay, hReach⟩ := hLower2 0#64 rb cap postRes postRes hsp hcap'
  have hLay' : FrameChunksAbLayout 2432 spqrStatesFromPbChunks ab := by
    change FrameChunksAbLayout hints.frameSize hints.chunks ab at hLay
    simpa only [hFrame, hChunks] using hLay
  have hCurried :
      (ctx ∗ statesFromPbV5Pre (F := F) m pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
          (readCallConvArgs spqrStatesFromPbCc0 rb)) ⊢
      (allocaRes fn2Live.allocas ab -∗
        ProofLib.V4.uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (statesFromPbV5EnvCtx deps) { tlsBase := 0#64 } fn2Live ab
            (fun rets => |==> (allocaRes fn2Live.allocas ab ∗ postRes rets))
            (fun rets => |==> (allocaRes fn2Live.allocas ab ∗ postRes rets))
            (fun out _ => onExit out) (readCallConvArgs spqrStatesFromPbCc0 rb))) := by
    rw [hAlloc2]; refine sepImp_intro ?_
    dsimp only [wpFnTerm]; rw [hEntry2]
    exact Entails.trans (by sep_perm)
      (Entails.trans (hWp rb ab hLay') (ProofLib.V4.uninitBupd_intro arm64V4Arch.logic _))
  have hPreCurried :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          statesFromPbV5Pre (F := F) m pbPtr sretPtr pb physAvail slotsAvail
            (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
            (readCallConvArgs spqrStatesFromPbCc0 rb)) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (allocaRes fn2Live.allocas ab -∗
          ProofLib.V4.uninitBupd arm64V4Arch.logic
            (wpFnTerm arm64V4Arch .erased (statesFromPbV5EnvCtx deps) { tlsBase := 0#64 } fn2Live ab
              (fun rets => |==> (allocaRes fn2Live.allocas ab ∗ postRes rets))
              (fun rets => |==> (allocaRes fn2Live.allocas ab ∗ postRes rets))
              (fun out _ => onExit out) (readCallConvArgs spqrStatesFromPbCc0 rb)))) := by
    ipm enter as [pers hctx, [hregs, [hstk, hpre]]]
    ipm frame [hregs, hstk]
    ipm goal split left []
    · ipm goal exact hctx
    · ipm goal apply by hCurried; ipm frame!
  have hReach' :=
    Reaches.conseq hPreCurried
      (fun _ => sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
        sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepOr_elim Entails.rfl Entails.rfl)))))
      hReach
  cases hresPb : States.from_pb spqrPolyApi (spqrAuthApi F) pb with
  | ok st =>
    refine Reaches.conseq ?_ (fun _ => by dsimp only [postRes]; rw [hresPb]; exact Entails.rfl) hReach'
    have hpreEq :
        (⌜rb.x0 = pbPtr ∧ rb.x8 = sretPtr ∧
          pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ pbPtr.toNat % 8 = 0 ∧
          sretPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
          statesFromPbPhysNeed deps pb ≤ physAvail ∧ statesFromPbSlotsNeed deps pb ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 0x3a0 ∗ V1StatePBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail) =
        statesFromPbV5Pre (F := F) m pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
          (readCallConvArgs spqrStatesFromPbCc0 rb) := by
      dsimp only [statesFromPbV5Pre, sretInitOwn, readCallConvArgs, v5A64,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
        Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64, spqrStatesFromPbCc0]
      rw [hresPb]; rfl
    rw [hpreEq]; exact Entails.rfl
  | error e =>
    have hsp : ptsToUninit sretPtr 0x3a0 =
        (ptsToUninit sretPtr 0x20 ∗ ptsToUninit (sretPtr + 0x20#64) 0x380) :=
      ptsToUninit_add (addr := sretPtr) (m := 0x20) (n := 0x380) (by decide)
    refine Reaches.conseq (P' := ptsToUninit (sretPtr + 0x20#64) 0x380 ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ⌜rb.x0 = pbPtr ∧ rb.x8 = sretPtr ∧
            pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ pbPtr.toNat % 8 = 0 ∧
            sretPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
            statesFromPbPhysNeed deps pb ≤ physAvail ∧ statesFromPbSlotsNeed deps pb ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 0x20 ∗ V1StatePBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail))
      (by rw [hsp]; sep_perm) (fun _ => Entails.rfl) ?_
    refine AtomSep.Reaches.materialize_uninit (sretPtr + 0x20#64) 0x380 fun tail htail => ?_
    refine Reaches.conseq ?_ (fun _ => by dsimp only [postRes]; rw [hresPb]; exact Entails.rfl) hReach'
    dsimp only [statesFromPbV5Pre, sretInitOwn, readCallConvArgs, v5A64,
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64, spqrStatesFromPbCc0]
    rw [hresPb]
    ipm enter as [htP, [pers hctx, [hregs, [hstk, [pure hp, [hs20, [hpb, hheap]]]]]]]
    ipm frame [hregs, hstk, hpb, hheap]
    ipm goal split left []
    · ipm goal exact hctx
    · ipm goal split left []
      · ipm goal pure; exact hp
      · ipm goal split left [hs20]
        · ipm goal exact hs20
        · ipm goal exists tail; ipm goal split left []
          · ipm goal pure; exact htail
          · ipm goal exact htP

/-! ## 3. Uninit-List Helpers, `StatesV5Ctx`, `SWP`, & Epilogue Blocks (`B442`, `B441`) -/

@[expose] def ptsToUninitList (base : BitVec 64) (off : Nat) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit (base + BitVec.ofNat 64 off) n
  | n :: rest => ptsToUninit (base + BitVec.ofNat 64 off) n ∗ ptsToUninitList base (off + n) rest

@[expose] def listSum : List Nat → Nat
  | [] => 0
  | n :: rest => n + listSum rest

theorem ptsToUninit_eq_list (base : BitVec 64) (off : Nat) (ns : List Nat) (h : ns ≠ [])
    (h64 : listSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit (base + BitVec.ofNat 64 off) (listSum ns) = ptsToUninitList base off ns := by
  induction ns generalizing off with
  | nil => exact absurd rfl h
  | cons n rest ih =>
    cases rest with
    | nil => simp [listSum, ptsToUninitList]
    | cons m rest' =>
      dsimp only [listSum, ptsToUninitList] at h64 ⊢
      rw [ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg _ (ih (off + n) (List.cons_ne_nil m rest') (by dsimp only [listSum]; omega))

theorem ptsToUninit_0_eq_list (base : BitVec 64) (ns : List Nat) (h : ns ≠ [])
    (h64 : listSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit base (listSum ns) = ptsToUninitList base 0 ns := by
  have h0 := ptsToUninit_eq_list base 0 ns h h64
  simpa only [BitVec.add_zero] using h0

macro "v2_unfold_list " h:ident : tactic =>
  `(tactic| (
    dsimp only [listSum, ptsToUninitList] at $h:ident
    simp only [Nat.add_zero, Nat.reduceAdd, BitVec.add_zero] at $h:ident))

@[expose] def entry0Blk : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .v128, .v128, .v128, .v128, .v128],
    ops := [.pure (.allocaAddr 0 (2336)) [],
    .pure (.allocaAddr 0 (0)) [],
    .pure (.const .w64 0x0000000000000000#64) [],
    .store .w64 1 0,
    .pure (.const .w64 0x0000000000000000#64) [],
    .pure (.bin .or .w64) [0, 16],
    .load .w64 16,
    .pure (.const .w64 0x0000000000000002#64) [],
    .pure (.bin .add .w64) [1, 0],
    .pure (.const .w64 0x0000000000000000#64) [],
    .pure (.cmp .ne .w64) [1, 0]],
    term := .condBr 0 2 [21, 20, 19, 18, 17, 16, 15, 11, 10, 4, 5, 9] 1 [5] }

@[expose] def entry1Blk : V4Block :=
  { params := [.int .w64],
    ops := [.pure (.const .w64 0xffffffffffffffff#64) [],
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [2, 0],
    .pure (.const .w8 0x00#8) [],
    .store .w8 1 0],
    term := .br 441 [3, 4] }

@[expose] def entry2Blk : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .v128, .v128, .int .w64, .int .w64, .int .w64],
    ops := [.pure (.const .w64 0x8000000000000000#64) [],
    .pure (.bin .xor .w64) [3, 0],
    .pure (.const .w64 0x0000000000000007#64) [],
    .pure (.allocaAddr 0 (1408)) [],
    .pure (.const .w64 0x000000000000000b#64) [],
    .pure (.allocaAddr 0 (1280)) [],
    .pure (.allocaAddr 0 (864)) [],
    .pure (.cmp .ult .w64) [5, 2],
    .pure (.select (.int .w64)) [0, 6, 5],
    .pure (.symAddr 0 (0)) [],
    .pure (.symAddr 1 (128)) [],
    .pure (.const .w64 0x0000000000000001#64) [],
    .pure (.bin .shl .w64) [3, 0],
    .pure (.bin .add .w64) [3, 0],
    .load .w16 0,
    .pure (.zext .w16 .w64) [0],
    .pure (.const .w64 0x0000000000000002#64) [],
    .pure (.bin .shl .w64) [1, 0],
    .pure (.bin .add .w64) [7, 0],
    .pure (.allocaAddr 0 (592)) [],
    .pure (.const .w64 0x0000000000000000#64) [],
    .pure (.bin .or .w64) [0, 32],
    .pure (.symAddr 1 (128)) [],
    .pure (.const .w64 0x0000000000000001#64) [],
    .pure (.cmp .eq .w64) [15, 0],
    .pure (.symAddr 1 (1076)) [],
    .pure (.select (.int .w64)) [1, 0, 3],
    .pure (.const .w64 0x0000000000000002#64) [],
    .pure (.cmp .eq .w64) [19, 0],
    .pure (.symAddr 1 (476)) [],
    .pure (.select (.int .w64)) [1, 0, 3],
    .pure (.const .w64 0x0000000000000003#64) [],
    .pure (.cmp .eq .w64) [23, 0],
    .pure (.symAddr 1 (660)) [],
    .pure (.select (.int .w64)) [1, 0, 3],
    .pure (.const .w64 0x0000000000000004#64) [],
    .pure (.cmp .eq .w64) [27, 0],
    .pure (.symAddr 1 (232)) [],
    .pure (.select (.int .w64)) [1, 0, 3],
    .pure (.const .w64 0x0000000000000005#64) [],
    .pure (.cmp .eq .w64) [31, 0],
    .pure (.symAddr 1 (1312)) [],
    .pure (.select (.int .w64)) [1, 0, 3],
    .pure (.const .w64 0x0000000000000006#64) [],
    .pure (.cmp .eq .w64) [35, 0],
    .pure (.symAddr 1 (1428)) [],
    .pure (.select (.int .w64)) [1, 0, 3],
    .pure (.const .w64 0x0000000000000007#64) [],
    .pure (.cmp .eq .w64) [39, 0],
    .pure (.symAddr 1 (1028)) [],
    .pure (.select (.int .w64)) [1, 0, 3],
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.cmp .eq .w64) [43, 0],
    .pure (.symAddr 1 (1724)) [],
    .pure (.select (.int .w64)) [1, 0, 3],
    .pure (.const .w64 0x0000000000000009#64) [],
    .pure (.cmp .eq .w64) [47, 0],
    .pure (.symAddr 1 (412)) [],
    .pure (.select (.int .w64)) [1, 0, 3],
    .pure (.const .w64 0x000000000000000a#64) [],
    .pure (.cmp .eq .w64) [51, 0],
    .pure (.symAddr 1 (1592)) [],
    .pure (.select (.int .w64)) [1, 0, 3],
    .pure (.cmp .eq .w64) [44, 0],
    .assert 0],
    term := .switch 55 [(3, [75, 74, 73, 72, 71, 70, 69, 68, 67, 65, 64, 54, 45, 57, 44, 42]), (49, [65, 64, 42]), (25, [65, 64, 44, 42, 60]), (36, [65, 64, 57, 44, 42]), (8, [65, 64, 42, 58]), (56, [65, 64, 42]), (63, [65, 64, 42]), (44, [66, 65, 64, 57, 42, 60]), (78, [65, 64, 57, 42, 60]), (21, [65, 64, 44, 42, 58]), (73, [65, 64, 42])] none }

@[expose] def ok301Blk : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .v128, .v128, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
    ops := [.pure (.allocaAddr 0 (232)) [],
    .load .w64 0,
    .pure (.allocaAddr 0 (208)) [],
    .load .w64 0,
    .pure (.allocaAddr 0 (120)) [],
    .load .w64 0],
    term := .br 429 [34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 2, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 4, 9, 8, 7, 0, 6] }

@[expose] def ok429Blk : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .v128, .v128, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
    ops := [.pure (.allocaAddr 0 (816)) [],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [2, 0],
    .load .w128 0,
    .pure (.const .w64 0x00000000000000a8#64) [],
    .pure (.bin .add .w64) [27, 0],
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [29, 0],
    .store .w64 0 31,
    .pure (.const .w64 0x0000000000000020#64) [],
    .pure (.bin .lshr .w64) [25, 0],
    .pure (.const .w64 0x0000000000000048#64) [],
    .pure (.bin .add .w64) [33, 0],
    .store .w64 0 43,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 46,
    .pure (.const .w64 0x0000000000000230#64) [],
    .pure (.bin .add .w64) [37, 0],
    .pure (.allocaAddr 0 (256)) [],
    .pure (.const .w64 0x00000000000000c0#64) [],
    .pure (.bin .add .w64) [12, 0],
    .store .w128 0 18,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w128 0 17,
    .pure (.allocaAddr 0 (752)) [],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [2, 0],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000065#64) [],
    .pure (.bin .add .w64) [49, 0],
    .pure (.trunc .w64 .w16) [18],
    .store .w16 1 0,
    .pure (.allocaAddr 0 (896)) [],
    .load .w64 0,
    .pure (.const .w64 0x00000000000001d8#64) [],
    .pure (.bin .add .w64) [54, 0],
    .store .w64 0 63,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 45,
    .pure (.const .w64 0x0000000000000148#64) [],
    .pure (.const .w64 0x0000000000000080#64) [],
    .pure (.bin .add .w64) [31, 0],
    .store .w128 0 15,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w128 0 14,
    .pure (.allocaAddr 0 (784)) [],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [2, 0],
    .load .w128 0,
    .store .w64 67 57,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [68, 0],
    .store .w64 0 54,
    .pure (.const .w64 0x0000000000000068#64) [],
    .pure (.bin .add .w64) [70, 0],
    .store .w128 0 74,
    .pure (.const .w64 0x00000000000000a0#64) [],
    .pure (.bin .add .w64) [44, 0],
    .store .w128 0 9,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w128 0 8,
    .pure (.allocaAddr 0 (720)) [],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [2, 0],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000018#64) [],
    .pure (.bin .add .w64) [81, 0],
    .store .w64 0 68,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 63,
    .pure (.const .w64 0x0000000000000028#64) [],
    .pure (.bin .add .w64) [85, 0],
    .store .w64 0 68,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 69,
    .pure (.const .w64 0x0000000000000060#64) [],
    .pure (.bin .add .w64) [61, 0],
    .store .w128 0 13,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w128 0 12,
    .pure (.const .w64 0x0000000000000030#64) [],
    .pure (.bin .lshr .w64) [87, 0],
    .pure (.allocaAddr 0 (864)) [],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000038#64) [],
    .pure (.bin .add .w64) [97, 0],
    .store .w64 0 90,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 83,
    .pure (.const .w64 0x0000000000000067#64) [],
    .pure (.bin .add .w64) [101, 0],
    .pure (.trunc .w64 .w8) [8],
    .store .w8 1 0,
    .pure (.const .w64 0x0000000000000027#64) [],
    .pure (.bin .add .w64) [100, 0],
    .load .w64 0,
    .pure (.const .w64 0x0000000000000091#64) [],
    .pure (.bin .add .w64) [107, 0],
    .store .w128 0 12,
    .pure (.allocaAddr 0 (672)) [],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [2, 0],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000080#64) [],
    .pure (.bin .add .w64) [114, 0],
    .store .w64 0 9,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 123,
    .pure (.const .w64 0x000000000000000f#64) [],
    .pure (.bin .add .w64) [114, 0],
    .load .w64 0,
    .pure (.const .w64 0x0000000000000079#64) [],
    .pure (.bin .add .w64) [121, 0],
    .store .w64 0 69,
    .pure (.allocaAddr 0 (188)) [],
    .load .w32 0,
    .pure (.const .w64 0x00000000000000a0#64) [],
    .pure (.bin .add .w64) [125, 0],
    .store .w64 0 6,
    .pure (.allocaAddr 0 (848)) [],
    .load .w64 0,
    .pure (.const .w64 0x00000000000000d8#64) [],
    .pure (.bin .add .w64) [129, 0],
    .store .w128 0 20,
    .pure (.allocaAddr 0 (704)) [],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000188#64) [],
    .pure (.bin .add .w64) [133, 0],
    .store .w64 0 6,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 141,
    .pure (.allocaAddr 0 (240)) [],
    .load .w64 0,
    .pure (.const .w64 0x00000000000000e8#64) [],
    .pure (.bin .add .w64) [139, 0],
    .store .w128 0 27,
    .pure (.allocaAddr 0 (624)) [],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000198#64) [],
    .pure (.bin .add .w64) [143, 0],
    .store .w64 0 141,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 8,
    .pure (.const .w64 0xfffffffffffffff8#64) [],
    .pure (.bin .add .w64) [146, 0],
    .load .w64 0,
    .pure (.const .w64 0x00000000000000f8#64) [],
    .pure (.bin .add .w64) [150, 0],
    .store .w128 0 19,
    .pure (.allocaAddr 0 (640)) [],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [2, 0],
    .load .w128 0,
    .pure (.const .w64 0x00000000000001a8#64) [],
    .pure (.bin .add .w64) [157, 0],
    .store .w64 0 147,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 11,
    .pure (.allocaAddr 0 (192)) [],
    .load .w64 0,
    .pure (.const .w64 0x0000000000000090#64) [],
    .pure (.bin .add .w64) [163, 0],
    .pure (.trunc .w32 .w8) [40],
    .store .w8 1 0,
    .pure (.allocaAddr 0 (148)) [],
    .load .w32 0,
    .pure (.const .w64 0x00000000000001b8#64) [],
    .pure (.bin .add .w64) [168, 0],
    .store .w64 0 167,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 9,
    .pure (.allocaAddr 0 (216)) [],
    .load .w64 0,
    .pure (.const .w64 0x00000000000000a8#64) [],
    .pure (.bin .add .w64) [174, 0],
    .store .w128 0 33,
    .pure (.allocaAddr 0 (592)) [],
    .load .w128 0,
    .pure (.const .w64 0x00000000000001e8#64) [],
    .pure (.bin .add .w64) [178, 0],
    .store .w64 0 163,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 8,
    .pure (.allocaAddr 0 (168)) [],
    .load .w64 0,
    .pure (.const .w64 0x0000000000000218#64) [],
    .pure (.bin .add .w64) [184, 0],
    .pure (.trunc .w32 .w8) [18],
    .store .w8 1 0,
    .pure (.const .w64 0x0000000000000219#64) [],
    .pure (.bin .add .w64) [187, 0],
    .pure (.const .w64 0x0000000000000210#64) [],
    .pure (.bin .add .w64) [189, 0],
    .store .w64 0 7,
    .pure (.const .w64 0x000000000000000f#64) [],
    .pure (.bin .add .w64) [186, 0],
    .load .w64 0,
    .pure (.const .w64 0x00000000000000b8#64) [],
    .pure (.bin .add .w64) [194, 0],
    .store .w128 0 42,
    .pure (.const .w64 0x0000000000000058#64) [],
    .pure (.bin .add .w64) [196, 0],
    .store .w64 0 204,
    .pure (.const .w64 0x0000000000000060#64) [],
    .pure (.bin .add .w64) [198, 0],
    .pure (.trunc .w64 .w8) [203],
    .store .w8 1 0,
    .pure (.const .w64 0x0000000000000061#64) [],
    .pure (.bin .add .w64) [201, 0],
    .pure (.trunc .w64 .w32) [196],
    .store .w32 1 0,
    .pure (.const .w64 0x0000000000000078#64) [],
    .pure (.bin .add .w64) [204, 0],
    .pure (.trunc .w64 .w8) [198],
    .store .w8 1 0],
    term := .br 430 [13, 168, 167, 148, 29, 50, 208, 18, 206, 197, 193, 186] }

@[expose] def ok430Blk : V4Block :=
  { params := [.int .w64, .int .w64, .int .w64, .int .w64, .v128, .v128, .v128, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
    ops := [.pure (.const .w64 0x00000000000000c8#64) [],
    .pure (.bin .add .w64) [4, 0],
    .store .w128 0 8,
    .pure (.const .w64 0x00000000000001c8#64) [],
    .pure (.bin .add .w64) [6, 0],
    .store .w64 0 5,
    .pure (.const .w64 0x0000000000000008#64) [],
    .pure (.bin .add .w64) [1, 0],
    .store .w64 0 8,
    .pure (.const .w64 0x00000000000001f8#64) [],
    .pure (.bin .add .w64) [10, 0],
    .store .w64 0 8,
    .pure (.const .w64 0x0000000000000200#64) [],
    .pure (.bin .add .w64) [12, 0],
    .store .w128 0 15,
    .pure (.const .w64 0x0000000000000228#64) [],
    .pure (.bin .add .w64) [14, 0],
    .store .w64 0 23,
    .store .w128 16 19,
    .call 4 3 [22, 21, 20],
    .pure (.allocaAddr 0 (1904)) [],
    .load .w128 0,
    .pure (.allocaAddr 0 (1920)) [],
    .load .w128 0,
    .pure (.const .w64 0x0000000000000378#64) [],
    .pure (.bin .add .w64) [21, 0],
    .pure (.allocaAddr 0 (1936)) [],
    .load .w64 0,
    .store .w128 2 6,
    .pure (.const .w64 0x0000000000000010#64) [],
    .pure (.bin .add .w64) [3, 0],
    .store .w128 0 6,
    .pure (.const .w64 0x0000000000000398#64) [],
    .pure (.bin .add .w64) [27, 0],
    .store .w64 0 4],
    term := .br 442 [] }

@[expose] def err441Blk : V4Block :=
  { params := [.int .w64, .int .w64],
    ops := [.store .w64 0 1],
    term := .br 442 [] }

@[expose] def ret442Blk : V4Block :=
  { params := [],
    ops := [],
    term := .ret [] }


structure StatesV5EpBlocks (fn : V4Fn) : Prop where
  h0 : fn.blocks[0]? = some entry0Blk
  h1 : fn.blocks[1]? = some entry1Blk
  h2 : fn.blocks[2]? = some entry2Blk
  h301 : fn.blocks[301]? = some ok301Blk
  h429 : fn.blocks[429]? = some ok429Blk
  h430 : fn.blocks[430]? = some ok430Blk
  h441 : fn.blocks[441]? = some err441Blk
  h442 : fn.blocks[442]? = some ret442Blk

structure StatesV5Ctx {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (fn : V4Fn) where
  deps : SpqrStatesFromPbDeps F onExit pl ctx m
  hpl : SpqrStatesFromPbPlacement pl
  hEp : StatesV5EpBlocks fn
  allocaBase : AllocaId → BitVec 64
  pbPtr : BitVec 64
  sretPtr : BitVec 64
  pb : V1State
  physAvail : Nat
  slotsAvail : Nat
  ha0Full : (allocaBase 0).toNat + 2320 ≤ 2 ^ 64 ∧ (allocaBase 0).toNat % 16 = 0
  ha1Bnd : (allocaBase 1).toNat + 8 ≤ 2 ^ 64 ∧ (allocaBase 1).toNat % 8 = 0
  ha1Eq : allocaBase 0 + 2328#64 = allocaBase 1
  hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64
  hpbBnd : pbPtr.toNat + 0xe0 ≤ 2 ^ 64
  hphys : statesFromPbPhysNeed deps pb ≤ physAvail
  hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail
  hmax : V1StateAuthMaxOk pb

@[expose] def StatesV5Ctx.a0 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn) : BitVec 64 :=
  c.allocaBase 0 + 8#64

@[expose] def StatesV5Ctx.a1 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn) : BitVec 64 :=
  c.allocaBase 1

theorem StatesV5Ctx.hab {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn) :
    c.a0.toNat + 2312 ≤ 2 ^ 64 := by
  have := c.ha0Full.1; dsimp only [StatesV5Ctx.a0]; bv_omega

@[expose] def SWP {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased (statesFromPbV5EnvCtx c.deps) { tlsBase := 0#64 } fn c.allocaBase
    (statesFromPbV5Post c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
    (statesFromPbV5TailPost c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
    (fun out _ => onExit out) bid args

instance instElimBupdV5Post {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {ab pbPtr sretPtr pb pa sa rets} :
    AtomSep.IPM.ElimBupd (statesFromPbV5Post deps ab pbPtr sretPtr pb pa sa rets) where
  elim_bupd := Entails.of_eq (bupd_trans _)

instance instElimBupdV5TailPost {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {ab pbPtr sretPtr pb pa sa rets} :
    AtomSep.IPM.ElimBupd (statesFromPbV5TailPost deps ab pbPtr sretPtr pb pa sa rets) where
  elim_bupd := Entails.of_eq (bupd_trans _)

instance instElimBupdSWP442 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn) :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm arm64V4Arch .erased (statesFromPbV5EnvCtx c.deps) { tlsBase := 0#64 } fn c.allocaBase
        (statesFromPbV5Post c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
        (statesFromPbV5TailPost c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
        (fun out _ => onExit out) 442 []) where
  elim_bupd := by
    refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
    refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
    dsimp only [ProofLib.V4.wpBlockStep]; rw [c.hEp.h442, arm64V4Arch.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [emp_sepConj]
    dsimp only [ret442Blk, wpOps, wpTerm, statesFromPbV5Post]
    exact Entails.of_eq (bupd_trans _)

instance instElimBupdSWP429 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn) (args : List Val) :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm arm64V4Arch .erased (statesFromPbV5EnvCtx c.deps) { tlsBase := 0#64 } fn c.allocaBase
        (statesFromPbV5Post c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
        (statesFromPbV5TailPost c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
        (fun out _ => onExit out) 429 args) where
  elim_bupd := by
    refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
    refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
    dsimp only [ProofLib.V4.wpBlockStep]; rw [c.hEp.h429, arm64V4Arch.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [emp_sepConj]
    dsimp only [ok429Blk]
    exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _).elim_bupd

instance instElimBupdSWP441 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn) (args : List Val) :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm arm64V4Arch .erased (statesFromPbV5EnvCtx c.deps) { tlsBase := 0#64 } fn c.allocaBase
        (statesFromPbV5Post c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
        (statesFromPbV5TailPost c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
        (fun out _ => onExit out) 441 args) where
  elim_bupd := by
    refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
    refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
    dsimp only [ProofLib.V4.wpBlockStep]; rw [c.hEp.h441, arm64V4Arch.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [emp_sepConj]
    dsimp only [err441Blk]
    exact (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _).elim_bupd

private theorem allocaRes_spqr_eq (ab : AllocaId → BitVec 64)
    (h0 : (ab 0).toNat + 2320 ≤ 2 ^ 64 ∧ (ab 0).toNat % 16 = 0)
    (h1 : (ab 1).toNat + 8 ≤ 2 ^ 64 ∧ (ab 1).toNat % 8 = 0) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 2312 ∗ ptsToUninit (ab 1) 8) ⊢
      allocaRes spqrStatesFromPbAllocas ab := by
  have hm : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 2312) = ptsToUninit (ab 0) 2320 :=
    (ptsToUninit_add (addr := ab 0) (m := 8) (n := 2312) (by decide)).symm
  dsimp only [allocaRes, spqrStatesFromPbAllocas, ProofLib.Arm64.V4.allocaResAux]
  ipm enter as [h8, [h2312, ha1]]
  have h2320Eq : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 2312) ⊢ ptsToUninit (ab 0) 2320 :=
    Entails.of_eq hm
  ipm have h2320 consuming [h8, h2312] by h2320Eq
  ipm goal split left []
  · ipm goal pure; exact h0.1
  · ipm goal split left [h2320]
    · ipm goal exact h2320
    · ipm goal split left []
      · ipm goal pure; exact h1.1
      · ipm goal split left [ha1]
        · ipm goal exact ha1
        · ipm goal pure

theorem wp_ret_442 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (pa sa : Nat)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      StatesResultOwn (F := F) m.Block c.sretPtr .full (States.from_pb spqrPolyApi (spqrAuthApi F) c.pb) ∗
      ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa) ⊢ SWP c 442 [] := by
  dsimp only [SWP]
  refine wpBlockTerm_step_erased c.hEp.h442 ?_
  dsimp only [ret442Blk, wpOps]
  refine wpTerm_ret_erased ?_
  dsimp only [statesFromPbV5Post]
  ipm enter as [h8, [ha0, [ha1, [hres, [hpb, hheap]]]]]
  ipm update intro
  ipm goal split left [h8, ha0, ha1]
  · ipm goal apply by (allocaRes_spqr_eq c.allocaBase c.ha0Full c.ha1Bnd); ipm frame!
  · ipm goal exists pa; ipm goal exists sa; ipm goal split left []
    · ipm goal pure; exact ⟨hpa, hsa⟩
    · ipm frame!

theorem wp_err_441 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (err : Error) (tail : List (BitVec 8)) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err))
    (htail : tail.length = 0x380)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      ptsToUninit c.sretPtr 8 ∗ SpqrErrorOwn (c.sretPtr + 8#64) .full err ∗
      ptsTo (c.sretPtr + 0x20#64) .full tail ∗
      ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa) ⊢
      SWP c 441 [.int .w64 0xffffffffffffffff#64, .int .w64 c.sretPtr] := by
  dsimp only [SWP]
  refine wpBlockTerm_step_erased c.hEp.h441 ?_
  dsimp only [err441Blk, List.reverse, List.reverseAux]
  refine Entails.trans (by sep_perm) (wpOps_cons_store_uninit_erased (w := .w64) (addrVar := 0) (valVar := 1)
    (env := [.int .w64 c.sretPtr, .int .w64 0xffffffffffffffff#64]) (addr := c.sretPtr) rfl ?_)
  dsimp only [wpOps, ProofLib.V4.Val.encodeLE]
  refine wpTerm_br_erased ?_
  ipm enter as [[h8, [ha0, [ha1, [herrO, [hsRestP, [hpb, hheap]]]]]], hs0]
  ipm goal apply by (wp_ret_442 c pa sa hpa hsa)
  ipm frame [h8, ha0, ha1, hpb, hheap]
  rw [herr]
  dsimp only [StatesResultOwn]
  ipm goal exists tail
  ipm goal split left []
  · ipm goal pure; exact ⟨c.hsret, htail⟩
  · ipm frame!

/-! ## 4. Fast O(1) V5 Stepper (`wpOps_fast_*`, `v5StepOneFast`, `v5_auto_steps`, `v5_enter`) -/

section FastV5Ops

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}

theorem v5_ipm_step_spatial {name : String} {Δp Δs rem : AtomSep.IPM.Env SepProp}
    {p newP nextQ Q : SepProp}
    (hpull : Δs.interp = (p ∗ rem.interp))
    (hstep : (p ∗ (newP -∗ nextQ)) ⊢ Q)
    (hnext : AtomSep.IPM.EnvsEntails Δp (.node rem (.leaf name newP)) nextQ) :
    AtomSep.IPM.EnvsEntails Δp Δs Q := by
  unfold AtomSep.IPM.EnvsEntails at hnext ⊢
  change (□ Δp.interp ∗ Δs.interp) ⊢ Q
  change (□ Δp.interp ∗ (AtomSep.IPM.Env.node rem (.leaf name newP)).interp) ⊢ nextQ at hnext
  have h1 : (□ Δp.interp ∗ Δs.interp) ⊢ (p ∗ (□ Δp.interp ∗ rem.interp)) := by
    rw [hpull]; sep_perm
  refine Entails.trans h1 (Entails.trans (sepConj_mono Entails.rfl (sepImp_intro ?_)) hstep)
  have h2 : ((□ Δp.interp ∗ rem.interp) ∗ newP) ⊢ (□ Δp.interp ∗ (AtomSep.IPM.Env.node rem (.leaf name newP)).interp) := by
    dsimp only [AtomSep.IPM.Env.interp]
    change ((□ Δp.interp ∗ rem.interp) ∗ newP) ⊢ (□ Δp.interp ∗ (rem.interp ∗ newP))
    sep_perm
  exact Entails.trans h2 hnext

theorem v5_ipm_step_pers {Δp Δs rem : AtomSep.IPM.Env SepProp}
    {p nextQ Q : SepProp}
    (hpull : Δp.interp = (p ∗ rem.interp))
    (hstep : (p ∗ (p -∗ nextQ)) ⊢ Q)
    (hnext : AtomSep.IPM.EnvsEntails Δp Δs nextQ) :
    AtomSep.IPM.EnvsEntails Δp Δs Q := by
  unfold AtomSep.IPM.EnvsEntails at hnext ⊢
  change (□ Δp.interp ∗ Δs.interp) ⊢ Q
  change (□ Δp.interp ∗ Δs.interp) ⊢ nextQ at hnext
  have hdup : □ Δp.interp ⊢ (□ p ∗ □ Δp.interp) := AtomSep.IPM.Env.pers_dup_of_pull hpull
  have h1 : (□ Δp.interp ∗ Δs.interp) ⊢ (p ∗ (□ Δp.interp ∗ Δs.interp)) := by
    refine Entails.trans (sepConj_mono hdup Entails.rfl) ?_
    refine Entails.trans (sepConj_mono (sepConj_mono (AtomSep.pers_elim p) Entails.rfl) Entails.rfl) (by sep_perm)
  refine Entails.trans h1 (Entails.trans (sepConj_mono Entails.rfl (sepImp_intro ?_)) hstep)
  refine Entails.trans (sepConj_mono Entails.rfl (AtomSep.affine_elim p)) ?_
  rw [sepConj_emp]; exact hnext

theorem v5_ipm_step_spatial_pair {n1 n2 : String} {Δp Δs rem1 : AtomSep.IPM.Env SepProp}
    {p1 r1 r2 nextQ Q : SepProp}
    (hpull : Δs.interp = (p1 ∗ rem1.interp))
    (hstep : (p1 ∗ ((r1 ∗ r2) -∗ nextQ)) ⊢ Q)
    (hnext : AtomSep.IPM.EnvsEntails Δp (.node (.node rem1 (.leaf n1 r1)) (.leaf n2 r2)) nextQ) :
    AtomSep.IPM.EnvsEntails Δp Δs Q := by
  unfold AtomSep.IPM.EnvsEntails at hnext ⊢
  change (□ Δp.interp ∗ Δs.interp) ⊢ Q
  change (□ Δp.interp ∗ (AtomSep.IPM.Env.node (.node rem1 (.leaf n1 r1)) (.leaf n2 r2)).interp) ⊢ nextQ at hnext
  have h1 : (□ Δp.interp ∗ Δs.interp) ⊢ (p1 ∗ (□ Δp.interp ∗ rem1.interp)) := by
    rw [hpull]; sep_perm
  refine Entails.trans h1 (Entails.trans (sepConj_mono Entails.rfl (sepImp_intro ?_)) hstep)
  have h2 : ((□ Δp.interp ∗ rem1.interp) ∗ (r1 ∗ r2)) ⊢
      (□ Δp.interp ∗ (AtomSep.IPM.Env.node (.node rem1 (.leaf n1 r1)) (.leaf n2 r2)).interp) := by
    dsimp only [AtomSep.IPM.Env.interp]
    change ((□ Δp.interp ∗ rem1.interp) ∗ (r1 ∗ r2)) ⊢ (□ Δp.interp ∗ ((rem1.interp ∗ r1) ∗ r2))
    sep_perm
  exact Entails.trans h2 hnext

theorem v5_enter_envs {Δp Δs : AtomSep.IPM.Env SepProp} {fn : V4Fn} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args env0 : List Val} {blk : V4Block}
    (hBlk : fn.blocks[blkId]? = some blk) (hRev : args.reverse = env0)
    (hBody : AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops env0
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit) post tailPost blk.term env'))) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args) := by
  refine wpBlockTerm_step_erased hBlk ?_
  rw [hRev]; exact hBody

theorem v5_br_envs {Δp Δs : AtomSep.IPM.Env SepProp} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {tgt : BlockId} {argVars : List VarId} {env vals : List Val}
    (hArgs : envGetList env argVars = vals)
    (hBody : AtomSep.IPM.EnvsEntails Δp Δs (jump tgt vals)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.br tgt argVars) env) := by
  refine wpTerm_br_erased ?_
  rw [hArgs]; exact hBody

theorem v5_condBr_envs {Δp Δs : AtomSep.IPM.Env SepProp} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId fId : BlockId} {tArgs fArgs : List VarId} {env tVals fVals : List Val} {b : Bool}
    (hCond : (envGet env cVar).asBool = b)
    (hTArgs : envGetList env tArgs = tVals)
    (hFArgs : envGetList env fArgs = fVals)
    (hT : b = true → AtomSep.IPM.EnvsEntails Δp Δs (jump tId tVals))
    (hF : b = false → AtomSep.IPM.EnvsEntails Δp Δs (jump fId fVals)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (.condBr cVar tId tArgs fId fArgs) env) := by
  cases hb : b
  · refine wpTerm_condBr_false_erased (hCond.trans hb) ?_
    rw [hFArgs]; exact hF hb
  · refine wpTerm_condBr_true_erased (hCond.trans hb) ?_
    rw [hTArgs]; exact hT hb

theorem wpOps_fast_nil {Δp Δs : AtomSep.IPM.Env SepProp} {env K}
    (h : AtomSep.IPM.EnvsEntails Δp Δs (K env)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env K) := h

theorem wpOps_fast_pure {Δp Δs : AtomSep.IPM.Env SepProp} {op argVars rest env val' K}
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) = val')
    (h : AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (val' :: env) K)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure op argVars :: rest) env K) :=
  wpOps_cons_pure_val_erased hv h

theorem wpOps_fast_load {w addrVar rest env K} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {v : Val}
    (ha : (envGet env addrVar).as64 = addr) (hlen : bs.length = w.bytes) (hv : Val.decodeLE w bs = v) :
    (ptsTo addr dq bs ∗ (ptsTo addr dq bs -∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) K)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env K := by
  refine wpOps_cons_load_erased ha hlen ?_
  rw [hv]; exact AtomSep.sepImp_elim Entails.rfl

theorem wpOps_fast_load_slice {w addrVar rest env K} {base : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {off : Nat} {v : Val}
    (ha : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + w.bytes ≤ bs.length) (hv : Val.decodeLE w (readSlice bs off w.bytes) = v) :
    (ptsTo base dq bs ∗ (ptsTo base dq bs -∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) K)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env K := by
  have hlen : (readSlice bs off w.bytes).length = w.bytes := readSlice_length hbnd
  have hsp : ptsTo base dq bs ⊢
      (ptsTo (base + BitVec.ofNat 64 off) dq (readSlice bs off w.bytes) ∗
        (ptsTo (base + BitVec.ofNat 64 off) dq (readSlice bs off w.bytes) -∗ ptsTo base dq bs)) :=
    AtomSep.IPM.ptsTo_slice_ro (Prop_ := SepProp) off w.bytes hbnd
  ipm enter as [hp, hk]
  ipm have [hs, hback] consuming [hp] by hsp
  ipm goal apply by (wpOps_fast_load (addr := base + BitVec.ofNat 64 off) (dq := dq) ha hlen hv)
  ipm goal split left [hs]; · ipm goal exact hs
  ipm intro hs'
  ipm have hp' from hyp hback with [hyp hs']
  ipm goal apply hyp hk; ipm goal exact hp'

theorem wpOps_fast_store_uninit {w addrVar valVar rest env K} {addr : BitVec 64} {vbs : List (BitVec 8)}
    (ha : (envGet env addrVar).as64 = addr) (hv : Val.encodeLE w (envGet env valVar) = vbs) :
    (ptsToUninit addr w.bytes ∗ (ptsTo addr .full vbs -∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env K)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env K := by
  refine wpOps_cons_store_uninit_erased ha ?_
  rw [hv]; exact AtomSep.sepImp_elim Entails.rfl

theorem wpOps_fast_store_uninit_prefix {w addrVar valVar rest env K} {addr : BitVec 64}
    {n m : Nat} {vbs : List (BitVec 8)}
    (ha : (envGet env addrVar).as64 = addr) (hnm : w.bytes + m = n) (h64 : n ≤ 2 ^ 64)
    (hv : Val.encodeLE w (envGet env valVar) = vbs) :
    (ptsToUninit addr n ∗
      ((ptsTo addr .full vbs ∗ ptsToUninit (addr + BitVec.ofNat 64 w.bytes) m) -∗
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env K)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env K := by
  have hsp : ptsToUninit addr n = (ptsToUninit addr w.bytes ∗ ptsToUninit (addr + BitVec.ofNat 64 w.bytes) m) := by
    rw [← hnm, ptsToUninit_add (by omega)]
  rw [hsp]
  ipm enter as [[hu, hrem], hk]
  ipm goal apply by (wpOps_fast_store_uninit ha hv)
  ipm goal split left [hu]; · ipm goal exact hu
  ipm intro hp
  ipm goal apply hyp hk; ipm frame!

theorem wpOps_fast_store_full {w addrVar valVar rest env K} {addr : BitVec 64} {oldBs vbs : List (BitVec 8)}
    (ha : (envGet env addrVar).as64 = addr) (hlen : oldBs.length = w.bytes)
    (hv : Val.encodeLE w (envGet env valVar) = vbs) :
    (ptsTo addr .full oldBs ∗ (ptsTo addr .full vbs -∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env K)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env K := by
  refine wpOps_cons_store_full_erased ha hlen ?_
  rw [hv]; exact AtomSep.sepImp_elim Entails.rfl

theorem wpOps_fast_store_slice {w addrVar valVar rest env K} {base : BitVec 64}
    {bs vbs : List (BitVec 8)} {off : Nat}
    (ha : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + w.bytes ≤ bs.length)
    (hv : Val.encodeLE w (envGet env valVar) = vbs) :
    (ptsTo base .full bs ∗
      (ptsTo base .full (writeSlice bs off vbs) -∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env K)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env K := by
  have hvlen : vbs.length = w.bytes := by rw [← hv]; exact ProofLib.V4.Val.encodeLE_length w _
  have hws : bs.take off ++ vbs ++ bs.drop (off + w.bytes) = writeSlice bs off vbs := by
    unfold writeSlice; rw [hvlen]
  have hsp : ptsTo base .full bs ⊢
      (ptsTo (base + BitVec.ofNat 64 off) .full (readSlice bs off w.bytes) ∗
        (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = w.bytes⌝ -∗
          ptsTo (base + BitVec.ofNat 64 off) .full bs' -∗
          ptsTo base .full (bs.take off ++ bs' ++ bs.drop (off + w.bytes)))) :=
    AtomSep.IPM.ptsTo_slice (Prop_ := SepProp) off w.bytes hbnd
  ipm enter as [hp, hk]
  ipm have [hs, hback] consuming [hp] by hsp
  ipm goal apply by (wpOps_fast_store_full (addr := base + BitVec.ofNat 64 off) ha (readSlice_length hbnd) hv)
  ipm goal split left [hs]; · ipm goal exact hs
  ipm intro hs'
  ipm have hp' from hyp hback with [val vbs, proof hvlen, hyp hs']
  rw [hws] at *
  ipm goal apply hyp hk; ipm goal exact hp'

theorem wpOps_fast_undef {Δp Δs : AtomSep.IPM.Env SepProp} {ty rest env K}
    (h : ∀ v : Val, v.ty = ty →
      AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) K)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.undef ty :: rest) env K) :=
  ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_undef_erased envCtx cfg ab onExit ty rest env K _ h

theorem wpOps_fast_isaRaw_scalarToV128_w64 {Δp Δs : AtomSep.IPM.Env SepProp} {argVars rest env K} {x : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 x])
    (h : AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) K)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x103 argVars :: rest) env K) :=
  ProofLib.Arm64.V5.wpOps_isaRaw_scalarToV128_w64 hIns h

theorem wpOps_fast_isaRaw_v128ToScalar_w64 {Δp Δs : AtomSep.IPM.Env SepProp} {argVars rest env K} {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (h : AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 (vn.truncate 64) :: env) K)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x107 argVars :: rest) env K) :=
  ProofLib.Arm64.V5.wpOps_isaRaw_v128ToScalar_w64 hIns h

theorem wpOps_fast_isaRaw_fmovDFromX {Δp Δs : AtomSep.IPM.Env SepProp} {argVars rest env K} {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (h : AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 (xn.zeroExtend 128) :: env) K)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x114 argVars :: rest) env K) :=
  ProofLib.Arm64.V5.wpOps_isaRaw_fmovDFromX hIns h

theorem wpOps_fast_isaRaw_preserveLow64 {Δp Δs : AtomSep.IPM.Env SepProp} {argVars rest env K} {v : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v])
    (h : ∀ v' : BitVec 128, v'.truncate 64 = v.truncate 64 →
      AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 v' :: env) K)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x118 argVars :: rest) env K) :=
  ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 hIns h

private theorem bv128_mask64_getLsbD (k : Nat) (hk : k < 128) :
    (0xffffffffffffffff#128 : BitVec 128).getLsbD k = decide (k < 64) := by
  have h : (0xffffffffffffffff#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) := rfl
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hk]

theorem wpOps_fast_isaRaw_dup64 {Δp Δs : AtomSep.IPM.Env SepProp} {argVars rest env K} {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (h : AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (xn.zeroExtend 128 ||| (xn.zeroExtend 128 <<< 64)) :: env) K)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x1481 argVars :: rest) env K) := by
  refine wpOps_cons_isaRaw_det1_erased (id := 0x1481) (eff := .pureDet) (timing := .ditSafe) (retTy := .v128) rfl ?_ h
  intro outs hRel
  have hS := (ProofLib.Arm64.V4.arm64RawRel_of_ge_0x100 cfg (by decide) _ outs).mp hRel
  rw [hIns] at hS
  have hK := (ProofLib.Arm64.V4.arm64RawSimdRel_insDup_dupGpr_iff (q := true) (op := false) (imm5 := 0x08#5) (imm4 := 0x1#4) rfl xn outs).mp hS
  rw [hK]; apply congrArg (fun x => [Val.v128 x])
  rw [show ProofLib.Arm64.V4.simdInsDupEsize 0x08#5 = 64 by decide,
      show (1#128 <<< 64 - 1#128 : BitVec 128) = 0xffffffffffffffff#128 by apply BitVec.eq_of_toNat_eq; rfl]
  dsimp only [Arm64.mapSimdLanes]
  rw [show ([:(if true = true then 128 else 64) / 64] : Std.Legacy.Range) = [:2] by rfl]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    show List.range' 0 ([:2] : Std.Legacy.Range).size = [0, 1] from rfl]
  change ((0#128 |||
    (xn.zeroExtend 128 &&& 0xffffffffffffffff#128 &&& 0xffffffffffffffff#128) <<< (0 * 64)) |||
    (xn.zeroExtend 128 &&& 0xffffffffffffffff#128 &&& 0xffffffffffffffff#128) <<< (1 * 64)) = _
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  by_cases h64 : i < 64
  · simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hlt, h64, decide_true,
      bv128_mask64_getLsbD i hlt, Nat.zero_mul, Nat.sub_zero]
    simp
  · simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hlt, h64, decide_true, decide_false,
      bv128_mask64_getLsbD i hlt, bv128_mask64_getLsbD (i - 64) (by omega),
      show i - 64 < 64 by omega, Nat.zero_mul, Nat.one_mul, Nat.sub_zero,
      BitVec.getLsbD_of_ge xn i (by omega)]
    simp

theorem wpOps_fast_isaRaw_ins64_lo {Δp Δs : AtomSep.IPM.Env SepProp} {argVars rest env K} {vd : BitVec 128} {xn : BitVec 64}
    (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn])
    (h : AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((vd &&& ~~~0xffffffffffffffff#128) ||| xn.zeroExtend 128) :: env) K)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x1483 argVars :: rest) env K) := by
  refine wpOps_cons_isaRaw_det1_erased (id := 0x1483) (eff := .pureDet) (timing := .ditSafe) (retTy := .v128) rfl ?_ h
  intro outs hRel
  have hS := (ProofLib.Arm64.V4.arm64RawRel_of_ge_0x100 cfg (by decide) _ outs).mp hRel
  rw [hIns] at hS
  have hK := (ProofLib.Arm64.V4.arm64RawSimdRel_insDup_insGpr_iff (q := true) (op := false) (imm5 := 0x08#5) (imm4 := 0x3#4) rfl vd xn outs).mp hS
  rw [hK]; congr 1; congr 1
  rw [show ProofLib.Arm64.V4.simdInsDupEsize 0x08#5 = 64 by decide,
      show ProofLib.Arm64.V4.simdInsDupDstIdx 0x08#5 = 0 by decide]
  dsimp only
  rw [show (1#128 <<< 64 - 1#128 : BitVec 128) = 0xffffffffffffffff#128 by apply BitVec.eq_of_toNat_eq; rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hlt, decide_true, Bool.true_and, Nat.zero_mul, Nat.sub_zero,
    bv128_mask64_getLsbD i hlt]
  by_cases h64 : i < 64
  · simp [h64]
  · simp [h64, BitVec.getLsbD_of_ge xn i (by omega)]

theorem wpOps_fast_isaRaw_ins64_hi {Δp Δs : AtomSep.IPM.Env SepProp} {argVars rest env K} {vd : BitVec 128} {xn : BitVec 64}
    (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn])
    (h : AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((vd &&& 0xffffffffffffffff#128) ||| (xn.zeroExtend 128 <<< 64)) :: env) K)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x1583 argVars :: rest) env K) := by
  refine wpOps_cons_isaRaw_det1_erased (id := 0x1583) (eff := .pureDet) (timing := .ditSafe) (retTy := .v128) rfl ?_ h
  intro outs hRel
  have hS := (ProofLib.Arm64.V4.arm64RawRel_of_ge_0x100 cfg (by decide) _ outs).mp hRel
  rw [hIns] at hS
  have hK := (ProofLib.Arm64.V4.arm64RawSimdRel_insDup_insGpr_iff (q := true) (op := false) (imm5 := 0x18#5) (imm4 := 0x3#4) rfl vd xn outs).mp hS
  rw [hK]; apply congrArg (fun x => [Val.v128 x])
  rw [show ProofLib.Arm64.V4.simdInsDupEsize 0x18#5 = 64 by decide,
      show ProofLib.Arm64.V4.simdInsDupDstIdx 0x18#5 = 1 by decide]
  dsimp only
  rw [show (1#128 <<< 64 - 1#128 : BitVec 128) = 0xffffffffffffffff#128 by apply BitVec.eq_of_toNat_eq; rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hlt, decide_true, Bool.true_and,
    Nat.one_mul, bv128_mask64_getLsbD i hlt]
  by_cases h64 : i < 64
  · simp [h64]
  · simp [h64, show i - 64 < 64 by omega, bv128_mask64_getLsbD (i - 64) (by omega)]

theorem wpOps_fast_assert {Δp Δs : AtomSep.IPM.Env SepProp} {condVar rest env K}
    (hCond : (envGet env condVar).asBool = true)
    (h : AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env K)) :
    AtomSep.IPM.EnvsEntails Δp Δs (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.assert condVar :: rest) env K) :=
  ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_assert_erased envCtx cfg ab onExit condVar rest env K _ hCond h

theorem wpOps_call_ipm {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env args : List Val} {k : List Val → SepProp}
    {spec : V4CallSpec SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hArgs : envGetList env argVars = args := by rfl) :
    (spec.pre args ∗
      ∀ₛ rets : List Val, spec.post args rets -∗
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  rw [← hArgs]
  refine ProofLib.Arm64.V4.wpOps_cons_call_erased hCall (fun rets => ?_)
  ipm enter as [hF, hP]
  ipm have hI from hyp hF with [val rets]
  ipm goal apply hyp hI
  ipm goal exact hP

end FastV5Ops

theorem v5_decodeLE_w8 (bs : List (BitVec 8)) :
    ProofLib.V4.Val.decodeLE .w8 bs = .int .w8 (bs.headD 0#8) := by cases bs <;> rfl
theorem v5_decodeLE_w16 (bs : List (BitVec 8)) :
    ProofLib.V4.Val.decodeLE .w16 bs = .int .w16 (word16OfBytesLE bs 0) := rfl
theorem v5_decodeLE_w32 (bs : List (BitVec 8)) :
    ProofLib.V4.Val.decodeLE .w32 bs = .int .w32 (word32OfBytesLE bs 0) := rfl
theorem v5_decodeLE_w64 (bs : List (BitVec 8)) :
    ProofLib.V4.Val.decodeLE .w64 bs = .int .w64 (word64OfBytesLE bs 0) := rfl
theorem v5_decodeLE_w64_leBytes64 (w : BitVec 64) :
    ProofLib.V4.Val.decodeLE .w64 (leBytes64 w) = .int .w64 w := by
  change ProofLib.V4.Val.int .w64 (word64OfBytesLE (leBytes64 w) 0) = ProofLib.V4.Val.int .w64 w
  rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
theorem v5_decodeLE_w32_leBytes32 (w : BitVec 32) :
    ProofLib.V4.Val.decodeLE .w32 (leBytes32 w) = .int .w32 w := by
  change ProofLib.V4.Val.int .w32 (word32OfBytesLE (leBytes32 w) 0) = ProofLib.V4.Val.int .w32 w
  rw [AtomSep.Pure.word32OfBytesLE_leBytes32]
theorem v5_decodeLE_w128_leBytes128 (w : BitVec 128) :
    ProofLib.V4.Val.decodeLE .w128 (leBytes128 w) = .v128 w := by
  change ProofLib.V4.Val.v128 (word128OfBytesLE (leBytes128 w) 0) = ProofLib.V4.Val.v128 w
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
theorem v5_zeroFin_or (x : BitVec 64) :
    (BitVec.ofFin (Fin.mk 0 (by decide)) ||| x) = x := by
  change (0#64 ||| x) = x; exact BitVec.zero_or

theorem v5_val_zero_or_eq (a b : BitVec 64) (ha : a = 0#64) :
    ProofLib.V4.Val.int .w64 (a ||| b) = ProofLib.V4.Val.int .w64 b := by
  subst ha; exact congrArg (ProofLib.V4.Val.int .w64) BitVec.zero_or

instance instElimBupdArm64BaseWpOpsStore (ext : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId) (rest : List ProofLib.V4.Op)
    (env : List ProofLib.V4.Val) (k : List ProofLib.V4.Val → SepProp) :
    AtomSep.IPM.ElimBupd (wpOps arm64V4Arch .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :=
  ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased ext cfg ab onExit w addrVar valVar rest env k
theorem v5_decodeLE_w128 (bs : List (BitVec 8)) :
    ProofLib.V4.Val.decodeLE .w128 bs = .v128 (word128OfBytesLE bs 0) := rfl

theorem v5_encodeLE_w8 (x : BitVec 8) : ProofLib.V4.Val.encodeLE .w8 (.int .w8 x) = [x] := rfl
theorem v5_encodeLE_w16 (x : BitVec 16) : ProofLib.V4.Val.encodeLE .w16 (.int .w16 x) = leBytes16 x := rfl
theorem v5_encodeLE_w32 (x : BitVec 32) : ProofLib.V4.Val.encodeLE .w32 (.int .w32 x) = leBytes32 x := rfl
theorem v5_encodeLE_w64 (x : BitVec 64) : ProofLib.V4.Val.encodeLE .w64 (.int .w64 x) = leBytes64 x := rfl
theorem v5_encodeLE_w128 (x : BitVec 128) : ProofLib.V4.Val.encodeLE .w128 (.v128 x) = leBytes128 x := rfl

theorem v5_bv_eq_add_zero (x : BitVec 64) : x = x + BitVec.ofNat 64 0 := (BitVec.add_zero x).symm
theorem v5_bv_a0_eq {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl} {fn : V4Fn}
    (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn) :
    c.a0 = c.allocaBase 0 + BitVec.ofNat 64 8 := rfl
theorem v5_bv_a1_eq {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl} {fn : V4Fn}
    (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn) :
    c.a1 = c.allocaBase 0 + BitVec.ofNat 64 2328 := c.ha1Eq.symm
theorem v5_bv_lit_eq_ofNat (n : Nat) : BitVec.ofNat 64 n = BitVec.ofNat 64 (n % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq; simp
theorem v5_bv_ofInt_eq_ofNat (n : Nat) : BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 (n % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq; simp
theorem v5_bv_ofInt_lit_eq_ofNat (n : Nat) : BitVec.ofInt 64 (OfNat.ofNat n) = BitVec.ofNat 64 (n % 2 ^ 64) := by
  change BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 (n % 2 ^ 64)
  apply BitVec.eq_of_toNat_eq; simp
theorem v5_bv_ofInt_negSucc_eq_ofNat (k n : Nat) (h : (2 ^ 64 - (k + 1) % 2 ^ 64) % 2 ^ 64 = n) :
    BitVec.ofInt 64 (Int.negSucc k) = BitVec.ofNat 64 n := by
  rw [← h]; apply BitVec.eq_of_toNat_eq; simp [Int.negSucc_eq]; omega
theorem v5_bv_ofInt_negLit_eq_ofNat (k n : Nat) (h : (2 ^ 64 - k % 2 ^ 64) % 2 ^ 64 = n) :
    BitVec.ofInt 64 (-(OfNat.ofNat k : Int)) = BitVec.ofNat 64 n := by
  change BitVec.ofInt 64 (-(k : Int)) = BitVec.ofNat 64 n
  rw [← h, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_neg]
theorem v5_bv_norm_step (a base c : BitVec 64) (m n k : Nat)
    (ha : a = base + BitVec.ofNat 64 m) (hc : c = BitVec.ofNat 64 n) (hk : (m + n) % 2 ^ 64 = k) :
    a + c = base + BitVec.ofNat 64 k := by
  rw [ha, hc, BitVec.add_assoc, ← BitVec.ofNat_add, ← hk]
  congr 1; apply BitVec.eq_of_toNat_eq; simp
theorem v5_bv_eq_of_norm (lhs rhs base : BitVec 64) (off : Nat)
    (h1 : lhs = base + BitVec.ofNat 64 off) (h2 : rhs = base + BitVec.ofNat 64 off) : lhs = rhs :=
  h1.trans h2.symm
theorem v5_bv_slice_of_norm (addr base root : BitVec 64) (aOff bOff off : Nat)
    (h1 : addr = root + BitVec.ofNat 64 aOff) (h2 : base = root + BitVec.ofNat 64 bOff)
    (hsum : (bOff + off) % 2 ^ 64 = aOff) : addr = base + BitVec.ofNat 64 off := by
  rw [h1, h2, BitVec.add_assoc, ← BitVec.ofNat_add, ← hsum]
  congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem v5_leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := by simp
theorem v5_leBytes128_len (w : BitVec 128) : (leBytes128 w).length = 16 := by simp
theorem v5_leBytes32_len (w : BitVec 32) : (leBytes32 w).length = 4 := by simp
theorem v5_leBytes16_len (w : BitVec 16) : (leBytes16 w).length = 2 := by simp
theorem v5_singleton_len {α : Type} (x : α) : ([x] : List α).length = 1 := rfl
theorem v5_writeSlice_len (bs v : List (BitVec 8)) (off n m : Nat)
    (hb : bs.length = n) (hv : v.length = m) (hle : off + m ≤ n) :
    (writeSlice bs off v).length = n := by
  unfold writeSlice; simp [List.length_append, List.length_take, List.length_drop, hb, hv]; omega
theorem v5_readSlice_len (bs : List (BitVec 8)) (off len n : Nat)
    (hb : bs.length = n) (hle : off + len ≤ n) : (readSlice bs off len).length = len :=
  readSlice_length (by omega)
theorem v5_list_append_len {α : Type} (a b : List α) (na nb : Nat)
    (ha : a.length = na) (hb : b.length = nb) : (a ++ b).length = na + nb := by
  simp [ha, hb]
theorem v5_le_of_eq_len {α : Type} (bs : List α) (need n : Nat) (h : bs.length = n) (hle : need ≤ n) :
    need ≤ bs.length := by omega

theorem v5_val_as64_of_env {env : List Val} {i : VarId} {x a : BitVec 64}
    (he : envGet env i = .int .w64 x) (h : x = a) : (envGet env i).as64 = a := by
  rw [he]; exact h
theorem v5_encode_of_env {env : List Val} {i : VarId} {w : MemW} {v : Val} {bs : List (BitVec 8)}
    (he : envGet env i = v) (hb : Val.encodeLE w v = bs) : Val.encodeLE w (envGet env i) = bs := by
  rw [he]; exact hb
theorem v5_envGet_eq_of_cons_zero (v : Val) (env : List Val) : envGet (v :: env) 0 = v := rfl
theorem v5_envGet_eq_of_cons_succ (v : Val) (env : List Val) (n : Nat) {res : Val}
    (h : envGet env n = res) : envGet (v :: env) (n + 1) = res := h

/-! ## 5. O(1) MetaM V5 Stepper & Block Entry Tactics -/

section V5Meta

open Lean Meta Elab Tactic

private meta def v5M64 : Nat := 2 ^ 64

private meta def v5ParseNatLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | _ =>
    match e.consumeMData.getAppFnArgs with
    | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
    | (``Nat.zero, #[]) => some 0
    | _ => none

private meta def v5ParseBv64Const? (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, nE, _]) =>
    return (v5ParseNatLit? nE).map fun n => (n % v5M64, mkApp (mkConst ``v5_bv_lit_eq_ofNat) (mkNatLit n))
  | (``BitVec.ofNat, #[_, nE]) =>
    return (v5ParseNatLit? nE).map fun n => (n % v5M64, mkApp (mkConst ``v5_bv_lit_eq_ofNat) (mkNatLit n))
  | (``BitVec.ofFin, #[_, finE]) =>
    match finE.consumeMData.getAppFnArgs with
    | (``Fin.mk, #[_, nE, _]) =>
      match v5ParseNatLit? nE with
      | some n =>
        let k := n % v5M64
        return some (k, ← mkEqRefl (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit k)))
      | none => return none
    | _ => return none
  | (``BitVec.ofInt, #[_, iE]) =>
    let iE := iE.consumeMData
    match iE.getAppFnArgs with
    | (``Int.ofNat, #[nE]) =>
      return (v5ParseNatLit? nE).map fun n => (n % v5M64, mkApp (mkConst ``v5_bv_ofInt_eq_ofNat) (mkNatLit n))
    | (``OfNat.ofNat, #[_, nE, _]) =>
      return (v5ParseNatLit? nE).map fun n => (n % v5M64, mkApp (mkConst ``v5_bv_ofInt_lit_eq_ofNat) (mkNatLit n))
    | (``Int.negSucc, #[kE]) =>
      match v5ParseNatLit? kE with
      | some k =>
        let n := (v5M64 - (k + 1) % v5M64) % v5M64
        return some (n, mkApp3 (mkConst ``v5_bv_ofInt_negSucc_eq_ofNat) (mkNatLit k) (mkNatLit n) (← mkEqRefl (mkNatLit n)))
      | none => return none
    | (``Neg.neg, #[_, _, inner]) =>
      match v5ParseNatLit? inner with
      | some k =>
        let n := (v5M64 - k % v5M64) % v5M64
        return some (n, mkApp3 (mkConst ``v5_bv_ofInt_negLit_eq_ofNat) (mkNatLit k) (mkNatLit n) (← mkEqRefl (mkNatLit n)))
      | none => return none
    | _ => return none
  | _ => return none

private meta partial def v5NormBv64 (e : Expr) : MetaM (Expr × Nat × Expr) := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``StatesV5Ctx.a0, args) =>
    if args.size == 8 then
      let ab0 := mkApp (mkAppN (mkConst ``StatesV5Ctx.allocaBase) args) (mkNatLit 0)
      let pf := mkAppN (mkConst ``v5_bv_a0_eq) args
      return (ab0, 8, pf)
  | (``StatesV5Ctx.a1, args) =>
    if args.size == 8 then
      let ab0 := mkApp (mkAppN (mkConst ``StatesV5Ctx.allocaBase) args) (mkNatLit 0)
      let pf := mkAppN (mkConst ``v5_bv_a1_eq) args
      return (ab0, 2328, pf)
  | (``HAdd.hAdd, #[_, _, _, _, a, c]) =>
    if let some (n, hc) ← v5ParseBv64Const? c then
      let (base, m, ha) ← v5NormBv64 a
      let k := (m + n) % v5M64
      return (base, k, mkAppN (mkConst ``v5_bv_norm_step) #[a, base, c, mkNatLit m, mkNatLit n, mkNatLit k, ha, hc, ← mkEqRefl (mkNatLit k)])
  | _ => pure ()
  return (e, 0, mkApp (mkConst ``v5_bv_eq_add_zero) e)

private meta def v5SameBase (a b : Expr) : MetaM Bool := do
  let a' := a.consumeMData; let b' := b.consumeMData
  if a' == b' then return true
  if a'.getAppFn == b'.getAppFn then return ← isDefEq a' b'
  return false

private meta def v5ProveAddrEq (lhs rhs : Expr) : MetaM (Option Expr) := do
  let (b1, o1, h1) ← v5NormBv64 lhs
  let (b2, o2, h2) ← v5NormBv64 rhs
  if o1 != o2 then return none
  if !(← v5SameBase b1 b2) then return none
  return some (mkAppN (mkConst ``v5_bv_eq_of_norm) #[lhs, rhs, b2, mkNatLit o1, h1, h2])

private meta def v5ProveSliceAddr (addr base : Expr) : MetaM (Option (Nat × Expr)) := do
  let (b1, aOff, h1) ← v5NormBv64 addr
  let (b2, bOff, h2) ← v5NormBv64 base
  if !(← v5SameBase b1 b2) then return none
  let off := (aOff + v5M64 - bOff) % v5M64
  if off ≥ 1000000 then return none
  return some (off, mkAppN (mkConst ``v5_bv_slice_of_norm)
    #[addr, base, b2, mkNatLit aOff, mkNatLit bOff, mkNatLit off, h1, h2, ← mkEqRefl (mkNatLit aOff)])

private meta partial def v5ProveListLen (bs : Expr) : MetaM (Option (Nat × Expr)) := do
  let bs := bs.consumeMData
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  match bs.getAppFnArgs with
  | (``Arm64.leBytes64, #[w]) => return some (8, mkApp (mkConst ``v5_leBytes64_len) w)
  | (``Arm64.leBytes128, #[w]) => return some (16, mkApp (mkConst ``v5_leBytes128_len) w)
  | (``Arm64.leBytes32, #[w]) => return some (4, mkApp (mkConst ``v5_leBytes32_len) w)
  | (``Arm64.leBytes16, #[w]) => return some (2, mkApp (mkConst ``v5_leBytes16_len) w)
  | (``List.cons, #[_, x, tail]) =>
    if tail.consumeMData.isAppOf ``List.nil then
      return some (1, mkApp2 (mkConst ``v5_singleton_len) bv8 x)
    else return none
  | (``AtomSep.Pure.writeSlice, #[inner, offE, val]) =>
    let some off := v5ParseNatLit? offE | return none
    let some (n, hInner) ← v5ProveListLen inner | return none
    let some (m, hVal) ← v5ProveListLen val | return none
    if off + m > n then return none
    let hle ← mkDecideProof (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (mkNatLit (off + m)) (mkNatLit n))
    return some (n, mkAppN (mkConst ``v5_writeSlice_len) #[inner, val, offE, mkNatLit n, mkNatLit m, hInner, hVal, hle])
  | (``AtomSep.Pure.readSlice, #[inner, offE, lenE]) =>
    let some off := v5ParseNatLit? offE | return none
    let some len := v5ParseNatLit? lenE | return none
    let some (n, hInner) ← v5ProveListLen inner | return none
    if off + len > n then return none
    let hle ← mkDecideProof (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (mkNatLit (off + len)) (mkNatLit n))
    return some (len, mkAppN (mkConst ``v5_readSlice_len) #[inner, offE, lenE, mkNatLit n, hInner, hle])
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    let some (na, ha) ← v5ProveListLen a | return none
    let some (nb, hb) ← v5ProveListLen b | return none
    return some (na + nb, mkAppN (mkConst ``v5_list_append_len) #[bv8, a, b, mkNatLit na, mkNatLit nb, ha, hb])
  | _ =>
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      match decl.type.consumeMData.getAppFnArgs with
      | (``Eq, #[_, lhs, rhs]) =>
        match lhs.consumeMData.getAppFnArgs with
        | (``List.length, #[_, target]) =>
          if target.consumeMData == bs then
            if let some n := v5ParseNatLit? rhs then
              return some (n, decl.toExpr)
        | _ => pure ()
      | _ => pure ()
    return none

private meta def v5ProveLenBound (bs : Expr) (need : Nat) : MetaM (Option Expr) := do
  let some (n, hlen) ← v5ProveListLen bs | return none
  if need > n then return none
  let hle ← mkDecideProof (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (mkNatLit need) (mkNatLit n))
  return some (mkAppN (mkConst ``v5_le_of_eq_len) #[mkApp (mkConst ``BitVec) (mkNatLit 8), bs, mkNatLit need, mkNatLit n, hlen, hle])

private meta partial def v5EnvGetProof (env : Expr) (idx : Nat) : MetaM (Option (Expr × Expr)) := do
  match env.consumeMData.getAppFnArgs with
  | (``List.cons, #[_, hd, tl]) =>
    if idx == 0 then
      return some (hd, mkApp2 (mkConst ``v5_envGet_eq_of_cons_zero) hd tl)
    else
      let some (val, htl) ← v5EnvGetProof tl (idx - 1) | return none
      return some (val, mkAppN (mkConst ``v5_envGet_eq_of_cons_succ) #[hd, tl, mkNatLit (idx - 1), val, htl])
  | _ => return none

private meta partial def v5EnvGetListProof (env argVars : Expr) : MetaM (Option (List Expr × Expr)) := do
  match argVars.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return some ([], mkApp (mkConst ``ProofLib.Core.V5.envGetList_nil) env)
  | (``List.cons, #[_, vE, rest]) =>
    let some idx := v5ParseNatLit? vE | return none
    let some (val, hv) ← v5EnvGetProof env idx | return none
    let some (vals, hvs) ← v5EnvGetListProof env rest | return none
    let valsExpr := vals.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``ProofLib.V4.Val) x acc)
      (mkApp (mkConst ``List.nil [0]) (mkConst ``ProofLib.V4.Val))
    let pf := mkAppN (mkConst ``ProofLib.Core.V5.envGetList_cons_eq) #[env, vE, rest, val, valsExpr, hv, hvs]
    return some (val :: vals, pf)
  | _ => return none

private meta def v5ParseMemW (w : Expr) : Option Nat :=
  match w.consumeMData.constName? with
  | some ``ProofLib.V4.MemW.w8 => some 1
  | some ``ProofLib.V4.MemW.w16 => some 2
  | some ``ProofLib.V4.MemW.w32 => some 4
  | some ``ProofLib.V4.MemW.w64 => some 8
  | some ``ProofLib.V4.MemW.w128 => some 16
  | _ => none

private meta def v5DecodeVal (w bs : Expr) : Option (Expr × Expr) :=
  match w.consumeMData.constName? with
  | some ``ProofLib.V4.MemW.w8 =>
    let b := mkApp3 (mkConst ``List.headD [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bs (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0))
    some (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w8) b, mkApp (mkConst ``v5_decodeLE_w8) bs)
  | some ``ProofLib.V4.MemW.w16 =>
    let x := mkApp2 (mkConst ``Arm64.word16OfBytesLE) bs (mkNatLit 0)
    some (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w16) x, mkApp (mkConst ``v5_decodeLE_w16) bs)
  | some ``ProofLib.V4.MemW.w32 =>
    match bs.consumeMData.getAppFnArgs with
    | (``Arm64.leBytes32, #[w]) =>
      some (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w32) w,
        mkApp (mkConst ``v5_decodeLE_w32_leBytes32) w)
    | _ =>
      let x := mkApp2 (mkConst ``Arm64.word32OfBytesLE) bs (mkNatLit 0)
      some (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w32) x, mkApp (mkConst ``v5_decodeLE_w32) bs)
  | some ``ProofLib.V4.MemW.w64 =>
    match bs.consumeMData.getAppFnArgs with
    | (``Arm64.leBytes64, #[w]) =>
      some (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64) w,
        mkApp (mkConst ``v5_decodeLE_w64_leBytes64) w)
    | _ =>
      let x := mkApp2 (mkConst ``Arm64.word64OfBytesLE) bs (mkNatLit 0)
      some (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64) x, mkApp (mkConst ``v5_decodeLE_w64) bs)
  | some ``ProofLib.V4.MemW.w128 =>
    match bs.consumeMData.getAppFnArgs with
    | (``Arm64.leBytes128, #[w]) =>
      some (mkApp (mkConst ``ProofLib.V4.Val.v128) w, mkApp (mkConst ``v5_decodeLE_w128_leBytes128) w)
    | _ =>
      let x := mkApp2 (mkConst ``Arm64.word128OfBytesLE) bs (mkNatLit 0)
      some (mkApp (mkConst ``ProofLib.V4.Val.v128) x, mkApp (mkConst ``v5_decodeLE_w128) bs)
  | _ => none

private meta def v5EncodeVal (w val : Expr) : MetaM (Expr × Expr) := do
  let wc := w.consumeMData.constName?
  match wc, val.consumeMData.getAppFnArgs with
  | some ``ProofLib.V4.MemW.w8, (``ProofLib.V4.Val.int, #[w', x]) =>
    if w'.consumeMData.isConstOf ``ProofLib.V4.W.w8 then
      let bs := mkApp3 (mkConst ``List.cons [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) x
        (mkApp (mkConst ``List.nil [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)))
      return (bs, mkApp (mkConst ``v5_encodeLE_w8) x)
  | some ``ProofLib.V4.MemW.w16, (``ProofLib.V4.Val.int, #[w', x]) =>
    if w'.consumeMData.isConstOf ``ProofLib.V4.W.w16 then
      return (mkApp (mkConst ``Arm64.leBytes16) x, mkApp (mkConst ``v5_encodeLE_w16) x)
  | some ``ProofLib.V4.MemW.w32, (``ProofLib.V4.Val.int, #[w', x]) =>
    if w'.consumeMData.isConstOf ``ProofLib.V4.W.w32 then
      return (mkApp (mkConst ``Arm64.leBytes32) x, mkApp (mkConst ``v5_encodeLE_w32) x)
  | some ``ProofLib.V4.MemW.w64, (``ProofLib.V4.Val.int, #[w', x]) =>
    if w'.consumeMData.isConstOf ``ProofLib.V4.W.w64 then
      return (mkApp (mkConst ``Arm64.leBytes64) x, mkApp (mkConst ``v5_encodeLE_w64) x)
  | some ``ProofLib.V4.MemW.w128, (``ProofLib.V4.Val.v128, #[x]) =>
    return (mkApp (mkConst ``Arm64.leBytes128) x, mkApp (mkConst ``v5_encodeLE_w128) x)
  | _, _ => pure ()
  let raw := mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) w val
  return (raw, ← mkEqRefl raw)

private meta def v5ExtractInt64? (v : Expr) : Option Expr :=
  match v.consumeMData.getAppFnArgs with
  | (``ProofLib.V4.Val.int, #[w, x]) =>
    if w.consumeMData.isConstOf ``ProofLib.V4.W.w64 then some x else none
  | _ => none

private meta def v5ExtractV128? (v : Expr) : Option Expr :=
  match v.consumeMData.getAppFnArgs with
  | (``ProofLib.V4.Val.v128, #[x]) => some x
  | _ => none

private meta def v5ParseGoal? (ty : Expr) : MetaM (Option (AtomSep.IPM.Engine.IpmCtx × Expr × Expr × Expr)) := do
  match ty.consumeMData.getAppFnArgs with
  | (``AtomSep.IPM.EnvsEntails, #[propTy, inst, Δp, Δs, Q]) =>
    let ops ← AtomSep.IPM.Engine.findIpmOpsForProp? propTy
    return some ({ propTy, inst, ops }, Δp, Δs, Q)
  | _ => return none

private meta def v5StepOneFast (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (ctx, Δp, Δs, Q) ← v5ParseGoal? ty | return none
  let Q := Q.consumeMData
  let (``ProofLib.V4.wpOps, #[_, arch, lm, envCtx, cfg, ab, onExit, ops, env, K]) := Q.getAppFnArgs | return none
  if !arch.consumeMData.isAppOf ``ProofLib.Arm64.V4.arm64V4Arch then return none
  if !lm.consumeMData.isConstOf ``ProofLib.V4.LeakModel.erased then return none
  let mut ops := ops.consumeMData
  while ops.isLet do
    ops := (ops.letBody!.instantiate1 ops.letValue!).consumeMData
  let baseHdr := #[envCtx, cfg, ab, onExit]
  if ops.isAppOf ``List.nil then
    let nextQ := (mkApp K env).headBeta
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs nextQ)
    g.assign (mkAppN (mkConst ``wpOps_fast_nil) (baseHdr ++ #[Δp, Δs, env, K, nextMv]))
    return some nextMv.mvarId!
  let (``List.cons, #[_, op, rest]) := ops.getAppFnArgs | return none
  let op := op.consumeMData
  let valTy := mkConst ``ProofLib.V4.Val
  let consVal (v tail : Expr) := mkApp3 (mkConst ``List.cons [0]) valTy v tail
  let mkNextWp (newEnv : Expr) :=
    mkAppN (mkConst ``ProofLib.V4.wpOps) #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, ab, onExit, rest, newEnv, K]
  let applySpatial1 (hName : String) (p newP nextQ hstep : Expr) : MetaM MVarId := do
    let some (_, rem, hpull) ← AtomSep.IPM.Engine.pullEnvNameCtx? ctx Δs hName | throwError "v5: pull {hName} failed"
    let nextΔs := ctx.mkEnvNode rem (ctx.mkEnvLeaf (mkStrLit hName) newP)
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp nextΔs nextQ)
    g.assign (mkAppN (mkConst ``v5_ipm_step_spatial) #[mkStrLit hName, Δp, Δs, rem, p, newP, nextQ, Q, hpull, hstep, nextMv])
    return nextMv.mvarId!
  let applySpatial2 (n1 n2 : String) (p r1 r2 nextQ hstep : Expr) : MetaM MVarId := do
    let some (_, rem, hpull) ← AtomSep.IPM.Engine.pullEnvNameCtx? ctx Δs n1 | throwError "v5: pull {n1} failed"
    let nextΔs := ctx.mkEnvNode (ctx.mkEnvNode rem (ctx.mkEnvLeaf (mkStrLit n1) r1)) (ctx.mkEnvLeaf (mkStrLit n2) r2)
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp nextΔs nextQ)
    g.assign (mkAppN (mkConst ``v5_ipm_step_spatial_pair) #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem, p, r1, r2, nextQ, Q, hpull, hstep, nextMv])
    return nextMv.mvarId!
  match op.getAppFnArgs with
  | (``ProofLib.V4.Op.pure, #[pOp, argVars]) =>
    let some (argVals, hArgs) ← v5EnvGetListProof env argVars | return none
    let symAddr := mkApp (mkConst ``ProofLib.Arm64.V4.Arm64EnvCtx.symAddr) envCtx
    let tlsBase := mkApp (mkConst ``ProofLib.Arm64.V4.Arm64CallCfg.tlsBase) cfg
    let (val', hvRaw) ← ProofLib.Core.V5.evalCorePureOpSafe symAddr ab tlsBase pOp argVals
    let mut hv ← mkEqTrans (← mkCongrArg (mkApp4 (mkConst ``ProofLib.V4.evalCorePureOp) symAddr ab tlsBase pOp) hArgs) hvRaw
    let mut valFin := val'
    if let (``ProofLib.V4.Val.int, #[wE, xE]) := val'.consumeMData.getAppFnArgs then
      if wE.consumeMData.isConstOf ``ProofLib.V4.W.w64 then
        if let (``HOr.hOr, #[_, _, _, _, aE, bE]) := xE.consumeMData.getAppFnArgs then
          if let some (0, ha0) ← v5ParseBv64Const? aE then
            valFin := mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64) bE
            hv ← mkEqTrans hv (mkAppN (mkConst ``v5_val_zero_or_eq) #[aE, bE, ha0])
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs (mkNextWp (consVal valFin env)))
    g.assign (mkAppN (mkConst ``wpOps_fast_pure) (baseHdr ++ #[Δp, Δs, pOp, argVars, rest, env, valFin, K, hv, nextMv]))
    return some nextMv.mvarId!
  | (``ProofLib.V4.Op.load, #[w, addrVar]) =>
    let some wBytes := v5ParseMemW w | return none
    let some addrIdx := v5ParseNatLit? addrVar | return none
    let some (addrVal, hEnv) ← v5EnvGetProof env addrIdx | return none
    let some addrExpr := v5ExtractInt64? addrVal | return none
    let hyps ← AtomSep.IPM.Engine.envLeaves Δs
    for (hName, hProp) in hyps do
      match hProp.consumeMData.getAppFnArgs with
      | (``AtomSep.ptsTo, #[base, dq, bs]) =>
        if let some ha0 ← v5ProveAddrEq addrExpr base then
          if let some (n, hlen) ← v5ProveListLen bs then
            if n == wBytes then
              let some (decV, hDec) := v5DecodeVal w bs | continue
              let ha := mkAppN (mkConst ``v5_val_as64_of_env) #[env, addrVar, addrExpr, base, hEnv, ha0]
              let hstep := mkAppN (mkConst ``wpOps_fast_load)
                (baseHdr ++ #[w, addrVar, rest, env, K, base, dq, bs, decV, ha, hlen, hDec])
              return some (← applySpatial1 hName hProp hProp (mkNextWp (consVal decV env)) hstep)
      | _ => pure ()
    for (hName, hProp) in hyps do
      match hProp.consumeMData.getAppFnArgs with
      | (``AtomSep.ptsTo, #[base, dq, bs]) =>
        if let some (off, ha0) ← v5ProveSliceAddr addrExpr base then
          if let some hbound ← v5ProveLenBound bs (off + wBytes) then
            let sliceBs := mkApp3 (mkConst ``AtomSep.Pure.readSlice) bs (mkNatLit off) (mkNatLit wBytes)
            let some (decV, hDec) := v5DecodeVal w sliceBs | continue
            let baseOff ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
            let ha := mkAppN (mkConst ``v5_val_as64_of_env) #[env, addrVar, addrExpr, baseOff, hEnv, ha0]
            let hstep := mkAppN (mkConst ``wpOps_fast_load_slice)
              (baseHdr ++ #[w, addrVar, rest, env, K, base, dq, bs, mkNatLit off, decV, ha, hbound, hDec])
            return some (← applySpatial1 hName hProp hProp (mkNextWp (consVal decV env)) hstep)
      | _ => pure ()
    let pHyps ← AtomSep.IPM.Engine.envLeaves Δp
    for (hName, hProp) in pHyps do
      match hProp.consumeMData.getAppFnArgs with
      | (``AtomSep.ptsTo, #[base, dq, bs]) =>
        if !dq.consumeMData.isConstOf ``AtomSep.Dfrac.discarded then continue
        if let some ha0 ← v5ProveAddrEq addrExpr base then
          if let some (n, hlen) ← v5ProveListLen bs then
            if n == wBytes then
              let some (decV, hDec) := v5DecodeVal w bs | continue
              let some (_, rem, hpull) ← AtomSep.IPM.Engine.pullEnvNameCtx? ctx Δp hName | continue
              let ha := mkAppN (mkConst ``v5_val_as64_of_env) #[env, addrVar, addrExpr, base, hEnv, ha0]
              let hstep := mkAppN (mkConst ``wpOps_fast_load)
                (baseHdr ++ #[w, addrVar, rest, env, K, base, dq, bs, decV, ha, hlen, hDec])
              let nextQ := mkNextWp (consVal decV env)
              let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs nextQ)
              g.assign (mkAppN (mkConst ``v5_ipm_step_pers)
                #[Δp, Δs, rem, hProp, nextQ, Q, hpull, hstep, nextMv])
              return some nextMv.mvarId!
      | _ => pure ()
    return none
  | (``ProofLib.V4.Op.store, #[w, addrVar, valVar]) =>
    let some wBytes := v5ParseMemW w | return none
    let some addrIdx := v5ParseNatLit? addrVar | return none
    let some valIdx := v5ParseNatLit? valVar | return none
    let some (addrVal, hAddrEnv) ← v5EnvGetProof env addrIdx | return none
    let some addrExpr := v5ExtractInt64? addrVal | return none
    let some (valVal, hValEnv) ← v5EnvGetProof env valIdx | return none
    let (vbs, hvRaw) ← v5EncodeVal w valVal
    let hv := mkAppN (mkConst ``v5_encode_of_env) #[env, valVar, w, valVal, vbs, hValEnv, hvRaw]
    let hyps ← AtomSep.IPM.Engine.envLeaves Δs
    let mkPtsFull (a b : Expr) := mkApp3 (mkConst ``AtomSep.ptsTo) a (mkConst ``AtomSep.Dfrac.full) b
    let nextQ := mkNextWp env
    for (hName, hProp) in hyps do
      match hProp.consumeMData.getAppFnArgs with
      | (``AtomSep.ptsToUninit, #[base, szE]) =>
        if v5ParseNatLit? szE == some wBytes then
          if let some ha0 ← v5ProveAddrEq addrExpr base then
            let ha := mkAppN (mkConst ``v5_val_as64_of_env) #[env, addrVar, addrExpr, base, hAddrEnv, ha0]
            let hstep := mkAppN (mkConst ``wpOps_fast_store_uninit)
              (baseHdr ++ #[w, addrVar, valVar, rest, env, K, base, vbs, ha, hv])
            return some (← applySpatial1 hName hProp (mkPtsFull base vbs) nextQ hstep)
      | _ => pure ()
    for (hName, hProp) in hyps do
      match hProp.consumeMData.getAppFnArgs with
      | (``AtomSep.ptsToUninit, #[base, szE]) =>
        if let some n := v5ParseNatLit? szE then
          if n > wBytes && n ≤ v5M64 then
            if let some ha0 ← v5ProveAddrEq addrExpr base then
              let m := n - wBytes
              let ha := mkAppN (mkConst ``v5_val_as64_of_env) #[env, addrVar, addrExpr, base, hAddrEnv, ha0]
              let hnm ← mkEqRefl (mkNatLit n)
              let h64 ← mkDecideProof (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (mkNatLit n) (mkNatLit v5M64))
              let hstep := mkAppN (mkConst ``wpOps_fast_store_uninit_prefix)
                (baseHdr ++ #[w, addrVar, valVar, rest, env, K, base, mkNatLit n, mkNatLit m, vbs, ha, hnm, h64, hv])
              let remAddr ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit wBytes)]
              let r2 := mkApp2 (mkConst ``AtomSep.ptsToUninit) remAddr (mkNatLit m)
              return some (← applySpatial2 hName (hName ++ "_rem") hProp (mkPtsFull base vbs) r2 nextQ hstep)
      | _ => pure ()
    for (hName, hProp) in hyps do
      match hProp.consumeMData.getAppFnArgs with
      | (``AtomSep.ptsTo, #[base, dq, oldBs]) =>
        if !dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then continue
        if let some ha0 ← v5ProveAddrEq addrExpr base then
          if let some (n, hlen) ← v5ProveListLen oldBs then
            if n == wBytes then
              let ha := mkAppN (mkConst ``v5_val_as64_of_env) #[env, addrVar, addrExpr, base, hAddrEnv, ha0]
              let hstep := mkAppN (mkConst ``wpOps_fast_store_full)
                (baseHdr ++ #[w, addrVar, valVar, rest, env, K, base, oldBs, vbs, ha, hlen, hv])
              return some (← applySpatial1 hName hProp (mkPtsFull base vbs) nextQ hstep)
      | _ => pure ()
    for (hName, hProp) in hyps do
      match hProp.consumeMData.getAppFnArgs with
      | (``AtomSep.ptsTo, #[base, dq, bs]) =>
        if !dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then continue
        if let some (off, ha0) ← v5ProveSliceAddr addrExpr base then
          if let some hbound ← v5ProveLenBound bs (off + wBytes) then
            let baseOff ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
            let ha := mkAppN (mkConst ``v5_val_as64_of_env) #[env, addrVar, addrExpr, baseOff, hAddrEnv, ha0]
            let hstep := mkAppN (mkConst ``wpOps_fast_store_slice)
              (baseHdr ++ #[w, addrVar, valVar, rest, env, K, base, bs, vbs, mkNatLit off, ha, hbound, hv])
            let newBs := mkApp3 (mkConst ``AtomSep.Pure.writeSlice) bs (mkNatLit off) vbs
            return some (← applySpatial1 hName hProp (mkPtsFull base newBs) nextQ hstep)
      | _ => pure ()
    return none
  | (``ProofLib.V4.Op.undef, #[tyE]) =>
    let pfTy := Expr.forallE `_v valTy
      (Expr.forallE `_ (mkApp3 (mkConst ``Eq [1]) (mkConst ``ProofLib.V4.Ty)
          (mkApp (mkConst ``ProofLib.V4.Val.ty) (Expr.bvar 0)) tyE)
        (ctx.mkEnvsEntails Δp Δs (mkNextWp (consVal (Expr.bvar 1) env))) .default) .default
    let nextMv ← mkFreshExprMVar pfTy
    g.assign (mkAppN (mkConst ``wpOps_fast_undef) (baseHdr ++ #[Δp, Δs, tyE, rest, env, K, nextMv]))
    let (_, g') ← nextMv.mvarId!.intro1P
    let (_, g'') ← g'.intro1P
    return some g''
  | (``ProofLib.V4.Op.isaRaw, #[idE, argVars]) =>
    let some rawId := v5ParseNatLit? idE | return none
    let some (argVals, hIns) ← v5EnvGetListProof env argVars | return none
    match rawId, argVals with
    | 0x103, [v0] =>
      let some x := v5ExtractInt64? v0 | return none
      let outV := mkApp (mkConst ``ProofLib.V4.Val.v128) (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128) x)
      let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs (mkNextWp (consVal outV env)))
      g.assign (mkAppN (mkConst ``wpOps_fast_isaRaw_scalarToV128_w64) (baseHdr ++ #[Δp, Δs, argVars, rest, env, K, x, hIns, nextMv]))
      return some nextMv.mvarId!
    | 0x107, [v0] =>
      let some vn := v5ExtractV128? v0 | return none
      let outV := mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64)
        (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 64) vn)
      let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs (mkNextWp (consVal outV env)))
      g.assign (mkAppN (mkConst ``wpOps_fast_isaRaw_v128ToScalar_w64) (baseHdr ++ #[Δp, Δs, argVars, rest, env, K, vn, hIns, nextMv]))
      return some nextMv.mvarId!
    | 0x114, [v0] =>
      let some xn := v5ExtractInt64? v0 | return none
      let outV := mkApp (mkConst ``ProofLib.V4.Val.v128) (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128) xn)
      let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs (mkNextWp (consVal outV env)))
      g.assign (mkAppN (mkConst ``wpOps_fast_isaRaw_fmovDFromX) (baseHdr ++ #[Δp, Δs, argVars, rest, env, K, xn, hIns, nextMv]))
      return some nextMv.mvarId!
    | 0x118, [v0] =>
      let some vn := v5ExtractV128? v0 | return none
      let bv128 := mkApp (mkConst ``BitVec) (mkNatLit 128)
      let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let eqTy := mkApp3 (mkConst ``Eq [1]) bv64
        (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 64) (Expr.bvar 0))
        (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 64) vn)
      let outV := mkApp (mkConst ``ProofLib.V4.Val.v128) (Expr.bvar 1)
      let pfTy := Expr.forallE `v_pres bv128
        (Expr.forallE `hv_pres eqTy (ctx.mkEnvsEntails Δp Δs (mkNextWp (consVal outV env))) .default) .default
      let nextMv ← mkFreshExprMVar pfTy
      g.assign (mkAppN (mkConst ``wpOps_fast_isaRaw_preserveLow64) (baseHdr ++ #[Δp, Δs, argVars, rest, env, K, vn, hIns, nextMv]))
      let (_, g') ← nextMv.mvarId!.intro1P
      let (_, g'') ← g'.intro1P
      return some g''
    | 0x1481, [v0] =>
      let some xn := v5ExtractInt64? v0 | return none
      let zext := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128) xn
      let shl ← mkAppM ``HShiftLeft.hShiftLeft #[zext, mkNatLit 64]
      let res ← mkAppM ``HOr.hOr #[zext, shl]
      let outV := mkApp (mkConst ``ProofLib.V4.Val.v128) res
      let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs (mkNextWp (consVal outV env)))
      g.assign (mkAppN (mkConst ``wpOps_fast_isaRaw_dup64) (baseHdr ++ #[Δp, Δs, argVars, rest, env, K, xn, hIns, nextMv]))
      return some nextMv.mvarId!
    | 0x1483, [v0, v1] =>
      let some vd := v5ExtractV128? v0 | return none
      let some xn := v5ExtractInt64? v1 | return none
      let mask128 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) (mkNatLit 0xffffffffffffffff)
      let notMask ← mkAppM ``Complement.complement #[mask128]
      let masked ← mkAppM ``HAnd.hAnd #[vd, notMask]
      let zext := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128) xn
      let res ← mkAppM ``HOr.hOr #[masked, zext]
      let outV := mkApp (mkConst ``ProofLib.V4.Val.v128) res
      let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs (mkNextWp (consVal outV env)))
      g.assign (mkAppN (mkConst ``wpOps_fast_isaRaw_ins64_lo) (baseHdr ++ #[Δp, Δs, argVars, rest, env, K, vd, xn, hIns, nextMv]))
      return some nextMv.mvarId!
    | 0x1583, [v0, v1] =>
      let some vd := v5ExtractV128? v0 | return none
      let some xn := v5ExtractInt64? v1 | return none
      let mask128 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) (mkNatLit 0xffffffffffffffff)
      let masked ← mkAppM ``HAnd.hAnd #[vd, mask128]
      let zext := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128) xn
      let shl ← mkAppM ``HShiftLeft.hShiftLeft #[zext, mkNatLit 64]
      let res ← mkAppM ``HOr.hOr #[masked, shl]
      let outV := mkApp (mkConst ``ProofLib.V4.Val.v128) res
      let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs (mkNextWp (consVal outV env)))
      g.assign (mkAppN (mkConst ``wpOps_fast_isaRaw_ins64_hi) (baseHdr ++ #[Δp, Δs, argVars, rest, env, K, vd, xn, hIns, nextMv]))
      return some nextMv.mvarId!
    | _, _ => return none
  | _ => return none

private meta partial def v5ValListToList (e : Expr) : Option (List Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``List.nil, _) => some []
  | (``List.cons, #[_, hd, tl]) => (v5ValListToList tl).map (hd :: ·)
  | _ => none

private meta def v5ReduceValListRev (args : Expr) : MetaM Expr := do
  let valTy := mkConst ``ProofLib.V4.Val
  match v5ValListToList args with
  | some xs =>
    return xs.reverse.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) valTy x acc)
      (mkApp (mkConst ``List.nil [0]) valTy)
  | none => return mkApp2 (mkConst ``List.reverse [0]) valTy args

elab "v5_auto_steps" : tactic => do
  let mut g ← getMainGoal
  for _ in [:500] do
    let some g' ← v5StepOneFast g | break
    g := g'
  replaceMainGoal [g]

elab "v5_step_one" : tactic => do
  let g ← getMainGoal
  let some g' ← v5StepOneFast g | throwError "v5_step_one: cannot step current wpOps head"
  replaceMainGoal [g']

private meta def v5UnfoldSWP (Q0 : Expr) : MetaM Expr := do
  let q := Q0.consumeMData
  if q.isAppOf ``SWP then
    if let some q' ← unfoldDefinition? q then return q'
  whnfR q

elab "v5_enter" : tactic => do
  let g ← getMainGoal
  let g' ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q0) ← v5ParseGoal? ty
      | throwError "v5_enter: goal is not an IPM EnvsEntails"
    let Q ← v5UnfoldSWP Q0
    let (``ProofLib.V4.wpBlockTerm, #[_, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, blkArgs]) := Q.getAppFnArgs
      | throwError "v5_enter: target is not wpBlockTerm / SWP"
    let fnW ← whnfR fnExpr.consumeMData
    let (``ProofLib.V4.L2.raiseFn, #[_, fn1Live, _]) := fnW.getAppFnArgs
      | throwError "v5_enter: fn is not raiseFn (use v5_enter_blk hBlk)"
    let fn1LiveW ← whnfR fn1Live.consumeMData
    let (``ProofLib.V4.V4Fn.mk, #[_, _, _, blocksLive]) := fn1LiveW.getAppFnArgs
      | throwError "v5_enter: expected markDeadFn"
    let (``mapIdxFast, #[_, _, fDead, _, blocks1]) := blocksLive.consumeMData.getAppFnArgs
      | throwError "v5_enter: expected mapIdxFast inside markDeadFn"
    let (``markDeadBlock, #[deadIds]) := fDead.consumeMData.getAppFnArgs
      | throwError "v5_enter: expected markDeadBlock"
    let (``ProofLib.V4.V4Fn.blocks, #[fn1]) := blocks1.consumeMData.getAppFnArgs
      | throwError "v5_enter: expected fn1.blocks"
    let lookup1 ← mkAppM ``GetElem?.getElem? #[blocks1, blkId]
    let lookup1W ← withTransparency .default <| whnf lookup1
    let (``Option.some, #[_, b1Raw]) := lookup1W.consumeMData.getAppFnArgs
      | throwError "v5_enter: fn1.blocks[blkId]? did not reduce to some b1"
    let b1 ← reduce b1Raw (skipTypes := true) (skipProofs := true)
    let raiseCall := mkApp3 (mkConst ``ProofLib.V4.L2.raiseBlock)
      (mkConst ``ProofLib.V4.LeakModel.erased) (mkConst ``ProofLib.V4.L2.L2Hints.default) b1
    let b2 ← reduce raiseCall (skipTypes := true) (skipProofs := true)
    let b2W ← whnfR b2
    let (``ProofLib.V4.V4Block.mk, #[_, ops2, term2]) := b2W.getAppFnArgs
      | throwError "v5_enter: raiseBlock did not reduce to V4Block.mk"
    let hLive ← mkEqRefl (mkConst ``Bool.false)
    let h1 ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``ProofLib.V4.V4Block) b1)
    let h2 ← mkEqRefl b2
    let hBlk := mkAppN (mkConst ``raiseFn_markDead_getElem?) #[fn1, deadIds, blkId, b1, b2, hLive, h1, h2]
    let env0 ← v5ReduceValListRev blkArgs
    let hRev ← mkEqRefl env0
    let valTy := mkConst ``ProofLib.V4.Val
    let listValTy := mkApp (mkConst ``List [0]) valTy
    let jumpFn := mkAppN (mkConst ``ProofLib.V4.wpBlockTerm)
      #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
    let kExpr := Expr.lam `env' listValTy
      (mkAppN (mkConst ``ProofLib.V4.wpTerm)
        #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, blkId, jumpFn, post, tailPost, term2, Expr.bvar 0]) .default
    let bodyWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
      #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, ab, onExit, ops2, env0, kExpr]
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs bodyWp)
    let pf := mkAppN (mkConst ``v5_enter_envs)
      #[envCtx, cfg, ab, onExit, Δp, Δs, fnExpr, post, tailPost, blkId, blkArgs, env0, b2, hBlk, hRev, nextMv]
    g.assign pf
    return nextMv.mvarId!
  replaceMainGoal [g']

elab "v5_enter_blk " hBlk:term : tactic => do
  let g ← getMainGoal
  let hBlkExpr ← elabTerm hBlk none
  let g' ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q0) ← v5ParseGoal? ty
      | throwError "v5_enter_blk: goal is not an IPM EnvsEntails"
    let Q ← v5UnfoldSWP Q0
    let (``ProofLib.V4.wpBlockTerm, #[_, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, blkArgs]) := Q.getAppFnArgs
      | throwError "v5_enter_blk: target is not wpBlockTerm / SWP"
    let hTy ← inferType hBlkExpr
    let (``Eq, #[_, _, rhs]) := hTy.consumeMData.getAppFnArgs
      | throwError "v5_enter_blk: hBlk is not an equality"
    let (``Option.some, #[_, blkExpr]) := rhs.consumeMData.getAppFnArgs
      | throwError "v5_enter_blk: hBlk RHS is not Option.some"
    let blkW ← whnf blkExpr
    let (``ProofLib.V4.V4Block.mk, #[_, ops2, term2]) := blkW.getAppFnArgs
      | throwError "v5_enter_blk: block did not reduce to V4Block.mk"
    let env0 ← v5ReduceValListRev blkArgs
    let hRev ← mkEqRefl env0
    let valTy := mkConst ``ProofLib.V4.Val
    let listValTy := mkApp (mkConst ``List [0]) valTy
    let jumpFn := mkAppN (mkConst ``ProofLib.V4.wpBlockTerm)
      #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
    let kExpr := Expr.lam `env' listValTy
      (mkAppN (mkConst ``ProofLib.V4.wpTerm)
        #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, blkId, jumpFn, post, tailPost, term2, Expr.bvar 0]) .default
    let bodyWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
      #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, ab, onExit, ops2, env0, kExpr]
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs bodyWp)
    let pf := mkAppN (mkConst ``v5_enter_envs)
      #[envCtx, cfg, ab, onExit, Δp, Δs, fnExpr, post, tailPost, blkId, blkArgs, env0, blkExpr, hBlkExpr, hRev, nextMv]
    g.assign pf
    return nextMv.mvarId!
  replaceMainGoal [g']

elab "v5_jump_fast" : tactic => do
  let g ← getMainGoal
  let g' ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q) ← v5ParseGoal? ty
      | throwError "v5_jump_fast: goal is not an IPM EnvsEntails"
    let (``ProofLib.V4.wpTerm, #[_, _, _, envCtx, bid, jump, post, tailPost, term, env]) := Q.consumeMData.getAppFnArgs
      | throwError "v5_jump_fast: target is not wpTerm"
    let (``ProofLib.V4.Term.br, #[tgt, argVars]) := term.consumeMData.getAppFnArgs
      | throwError "v5_jump_fast: term is not Term.br"
    let some (vals, hArgs) ← v5EnvGetListProof env argVars
      | throwError "v5_jump_fast: could not evaluate br argVars"
    let valTy := mkConst ``ProofLib.V4.Val
    let valsExpr := vals.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) valTy x acc)
      (mkApp (mkConst ``List.nil [0]) valTy)
    let nextQ := mkApp2 jump tgt valsExpr
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs nextQ)
    let pf := mkAppN (mkConst ``v5_br_envs)
      #[envCtx, Δp, Δs, bid, jump, post, tailPost, tgt, argVars, env, valsExpr, hArgs, nextMv]
    g.assign pf
    return nextMv.mvarId!
  replaceMainGoal [g']

private meta def v5EvalCondAt (env cVar : Expr) : MetaM (Option (Expr × Expr)) := do
  let some idx := v5ParseNatLit? cVar | return none
  let some (val, hEnv) ← v5EnvGetProof env idx | return none
  match val.consumeMData.getAppFnArgs with
  | (``ProofLib.V4.Val.bool, #[b]) =>
    let pf ← mkCongrArg (mkConst ``ProofLib.V4.Val.asBool) hEnv
    return some (b, pf)
  | _ => return none

elab "v5_branch " hbr:ident : tactic => do
  let g ← getMainGoal
  let (gT, gF) ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q) ← v5ParseGoal? ty
      | throwError "v5_branch: goal is not an IPM EnvsEntails"
    let (``ProofLib.V4.wpTerm, #[_, _, _, envCtx, bid, jump, post, tailPost, term, env]) := Q.consumeMData.getAppFnArgs
      | throwError "v5_branch: target is not wpTerm"
    let (``ProofLib.V4.Term.condBr, #[cVar, tId, tArgs, fId, fArgs]) := term.consumeMData.getAppFnArgs
      | throwError "v5_branch: term is not Term.condBr"
    let some (bExpr, hCond) ← v5EvalCondAt env cVar
      | throwError "v5_branch: could not extract bool condition"
    let some (tVals, hTArgs) ← v5EnvGetListProof env tArgs
      | throwError "v5_branch: could not evaluate true args"
    let some (fVals, hFArgs) ← v5EnvGetListProof env fArgs
      | throwError "v5_branch: could not evaluate false args"
    let valTy := mkConst ``ProofLib.V4.Val
    let mkList (xs : List Expr) := xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) valTy x acc)
      (mkApp (mkConst ``List.nil [0]) valTy)
    let tExpr := mkList tVals
    let fExpr := mkList fVals
    let eqTrue := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) bExpr (mkConst ``Bool.true)
    let eqFalse := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) bExpr (mkConst ``Bool.false)
    let mvT ← mkFreshExprMVar (Expr.forallE hbr.getId eqTrue (ctx.mkEnvsEntails Δp Δs (mkApp2 jump tId tExpr)) .default)
    let mvF ← mkFreshExprMVar (Expr.forallE hbr.getId eqFalse (ctx.mkEnvsEntails Δp Δs (mkApp2 jump fId fExpr)) .default)
    let pf := mkAppN (mkConst ``v5_condBr_envs)
      #[envCtx, Δp, Δs, bid, jump, post, tailPost, cVar, tId, fId, tArgs, fArgs, env, tExpr, fExpr, bExpr,
        hCond, hTArgs, hFArgs, mvT, mvF]
    g.assign pf
    let (_, gT') ← mvT.mvarId!.intro1P
    let (_, gF') ← mvF.mvarId!.intro1P
    return (gT', gF')
  replaceMainGoal [gT, gF]

elab "v5_step_one" : tactic => do
  let g ← getMainGoal
  let some g' ← v5StepOneFast g | throwError "v5_step_one: could not step"
  replaceMainGoal [g']

end V5Meta

macro "v5_auto_ops" : tactic => `(tactic| (v5_enter; v5_auto_steps))
macro "v5_auto_ops_blk " hBlk:term : tactic => `(tactic| (v5_enter_blk $hBlk; v5_auto_steps))
macro "v5_step_jmp" : tactic => `(tactic| (v5_enter; v5_auto_steps; v5_jump_fast))
macro "v5_step_jmp_blk " hBlk:term : tactic => `(tactic| (v5_enter_blk $hBlk; v5_auto_steps; v5_jump_fast))

macro "v5_br_t" : tactic =>
  `(tactic| (v5_branch hbr; swap; (focus (exact absurd hbr (by decide))); clear hbr))

macro "v5_br_f" : tactic =>
  `(tactic| (v5_branch hbr; (focus (exact absurd hbr (by decide))); clear hbr))

macro "v5_br_true " h:term : tactic =>
  `(tactic| (v5_branch hbr; swap; (focus (exact absurd (($h:term).symm.trans hbr) (by decide))); clear hbr))

macro "v5_br_false " h:term : tactic =>
  `(tactic| (v5_branch hbr; (focus (exact absurd (($h:term).symm.trans hbr) (by decide))); clear hbr))

macro "v5_split_u " h:ident "," base:term "," ns:term " => " pat:ipmPat : tactic =>
  `(tactic| (
    have _hsp := Entails.of_eq (ptsToUninit_0_eq_list ($base) ($ns) (by decide))
    v2_unfold_list _hsp
    ipm have $pat:ipmPat consuming [$h:ident] by _hsp; clear _hsp))

macro "v5_split_uo " h:ident "," base:term "," off:term "," ns:term " => " pat:ipmPat : tactic =>
  `(tactic| (
    have _hsp := Entails.of_eq (ptsToUninit_eq_list ($base) ($off) ($ns) (by decide))
    v2_unfold_list _hsp
    ipm have $pat:ipmPat consuming [$h:ident] by _hsp; clear _hsp))

/-! ## 6. Byte-Slice Helpers, `V2SretWritten`, & Shared Epilogues (`B429/B430`, `B301`) -/

/-! ## 6. Pure Byte-Slice Engine & Shared `Ok` Epilogue (`B429..B432`, `B301`) -/

/-! ## 1. Separation-Logic & `bupd` Combinators -/

theorem bupd_sep {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))

theorem bupd_uninit_pts (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact ptsTo_uninit_of_full addr bs

theorem bupd_uninit_u8 (addr : BitVec 64) (b : BitVec 8) :
    ptsToU8 addr .full b ⊢ |==> ptsToUninit addr 1 :=
  bupd_uninit_pts addr [b] 1 rfl

theorem bupd_uninit_pair (addr : BitVec 64) {P Q : SepProp} (m n k : Nat)
    (hp : P ⊢ |==> ptsToUninit addr m) (hq : Q ⊢ |==> ptsToUninit (addr + BitVec.ofNat 64 m) n)
    (hk : m + n = k := by decide) (h64 : k ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit addr k := by
  subst hk
  exact Entails.trans (bupd_sep hp hq) (bupd_mono (Entails.of_eq (ptsToUninit_add h64).symm))

theorem merge_pts_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} (b1 b2 : List (BitVec 8))
    (hb1 : b1.length = n1) (hb2 : b2.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsTo_append (by omega), hb1, ha]

theorem merge_uninit_off {base : BitVec 64} (o1 o2 n1 n2 : Nat)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 o1) n1 ∗ ptsToUninit (base + BitVec.ofNat 64 o2) n2) =
      ptsToUninit (base + BitVec.ofNat 64 o1) (n1 + n2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [← ha, ← ptsToUninit_add h64]


theorem writeSlice_length_eq {xs ys : List (BitVec 8)} {off : Nat} (hb : off + ys.length ≤ xs.length) :
    (writeSlice xs off ys).length = xs.length := by
  unfold writeSlice; simp [List.length_append, List.length_take, List.length_drop]; omega

theorem bv64_add_eq_of_eq {a b c : BitVec 64} (h : b = c) : a + b = a + c :=
  congrArg (a + ·) h

theorem list_headD_eq_getD0 {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

theorem zext64_zext32_8 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b) = BitVec.zeroExtend 64 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8 <;> simp [BitVec.zeroExtend, hi, h8]

theorem zext64_1_32 : BitVec.zeroExtend 64 1#32 = 1#64 := by decide

theorem trunc8_word64_1byte (b : BitVec 8) : (word64OfBytesLE [b] 0).truncate 8 = b := by
  revert b; decide

theorem headD_readSlice1_eq_trunc8 (src : List (BitVec 8)) (h : 1 ≤ src.length) :
    (readSlice src 0 1).headD 0#8 = (word64OfBytesLE (readSlice src 0 1) 0).truncate 8 := by
  cases src with
  | nil => simp at h
  | cons b _ => exact (trunc8_word64_1byte b).symm

theorem readSlice_append_left {xs ys : List (BitVec 8)} {off len : Nat}
    (h : off + len ≤ xs.length) : readSlice (xs ++ ys) off len = readSlice xs off len := by
  unfold readSlice
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem readSlice_append_right {xs ys : List (BitVec 8)} {off len : Nat}
    (h : xs.length ≤ off) : readSlice (xs ++ ys) off len = readSlice ys (off - xs.length) len := by
  unfold readSlice; rw [List.drop_append, List.drop_of_length_le h, List.nil_append]

theorem leBytes64_word64_exact (bs : List (BitVec 8)) (h : bs.length = 8) :
    bs = leBytes64 (word64OfBytesLE bs 0) := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem leBytes128_word128_exact (bs : List (BitVec 8)) (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem ptsTo_bytes8_eq_u64 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo addr .full bs ⊢ ptsTo addr .full (leBytes64 (word64OfBytesLE bs 0)) := by
  rw [← leBytes64_word64_exact bs h]; exact Entails.rfl

theorem byte0_append_drop1_u64 (w : BitVec 64) :
    [w.truncate 8] ++ (leBytes64 w).drop 1 = leBytes64 w := by
  have h0 : w.truncate 8 = w.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  unfold leBytes64; simp only [List.drop, h0, List.singleton_append]

theorem writeSlice_take_exact (xs ys : List (BitVec 8)) (off : Nat)
    (h : off + ys.length ≤ xs.length) :
    (writeSlice xs off ys).take (off + ys.length) = xs.take off ++ ys := by
  unfold writeSlice
  rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp)]

private theorem getElem_readSlice {bs : List (BitVec 8)} {off len i : Nat}
    (hb : off + len ≤ bs.length) (hi : i < (readSlice bs off len).length) :
    (readSlice bs off len)[i]'hi = bs[off + i]'(by rw [readSlice_length hb] at hi; omega) := by
  simp [readSlice]

private theorem getElem_writeSlice {xs ys : List (BitVec 8)} {off i : Nat}
    (hb : off + ys.length ≤ xs.length) (hi : i < (writeSlice xs off ys).length) :
    (writeSlice xs off ys)[i]'hi =
      if h1 : i < off then xs[i]'(by rw [writeSlice_length_eq hb] at hi; omega)
      else if h2 : i < off + ys.length then ys[i - off]'(by omega)
      else xs[i]'(by rw [writeSlice_length_eq hb] at hi; omega) := by
  have hx : i < xs.length := by rwa [writeSlice_length_eq hb] at hi
  have ht : (xs.take off).length = off := by rw [List.length_take]; omega
  unfold writeSlice at hi ⊢
  by_cases h1 : i < off
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by rw [List.length_append, ht]; omega),
      List.getElem_append_left (by omega), List.getElem_take]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i < off + ys.length
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [List.length_append, ht]; omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [List.length_append, ht]; omega), List.getElem_drop]
      congr 1; rw [List.length_append, ht]; omega

private theorem x28_bytes7_eq (w : BitVec 64) :
    leBytes32 (w.truncate 32) ++ leBytes16 (((w >>> 32).truncate 32).truncate 16) ++
      [(((w >>> 48).truncate 32).truncate 8)] = (leBytes64 w).take 7 := by
  simp only [leBytes32, leBytes16, leBytes64, List.take, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i
     by_cases hi : i < 8
     · simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight, hi,
         show i < 16 by omega, show i < 32 by omega, show 8 + i < 16 by omega,
         show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
         show 32 + (8 + i) = 40 + i by omega]
     · simp [BitVec.truncate_eq_setWidth, hi])

private theorem ws_sret78 (bs8 s360 : List (BitVec 8)) (x21 : BitVec 64)
    (hbs8 : bs8.length = 8) (hs360 : s360.length = 48) :
    writeSlice (writeSlice (bs8 ++ readSlice s360 39 8) 1 (readSlice s360 32 8)) 0 [x21.truncate 8] =
      [x21.truncate 8] ++ readSlice s360 32 15 := by
  have h16 : (bs8 ++ readSlice s360 39 8).length = 16 := by
    simp [hbs8, readSlice_length (by omega : 39 + 8 ≤ s360.length)]
  have hl1 : (writeSlice (bs8 ++ readSlice s360 39 8) 1 (readSlice s360 32 8)).length = 16 :=
    (writeSlice_length_eq (by rw [h16, readSlice_length (by omega)]; omega)).trans h16
  have hl2 : (writeSlice (writeSlice (bs8 ++ readSlice s360 39 8) 1 (readSlice s360 32 8)) 0 [x21.truncate 8]).length = 16 :=
    (writeSlice_length_eq (by rw [hl1]; simp)).trans hl1
  apply List.ext_getElem
  · rw [hl2, List.length_append, List.length_singleton, readSlice_length (by omega)]
  · intro i hL hR
    rw [getElem_writeSlice (by rw [hl1]; simp) hL]
    rcases i with _ | j
    · simp
    · simp only [Nat.not_lt_zero, ↓reduceDIte, List.length_singleton, show ¬ j + 1 < 0 + 1 by omega]
      rw [getElem_writeSlice (by rw [h16, readSlice_length (by omega)]; omega)]
      simp only [show ¬ j + 1 < 1 by omega, ↓reduceDIte, readSlice_length (by omega : 32 + 8 ≤ s360.length)]
      by_cases h9 : j + 1 < 9
      · simp only [show j + 1 < 1 + 8 by omega, ↓reduceDIte]
        rw [getElem_readSlice (by omega), List.getElem_append_right (by simp), getElem_readSlice (by omega)]
        simp
      · simp only [show ¬ j + 1 < 1 + 8 by omega, ↓reduceDIte]
        rw [List.getElem_append_right (by omega), getElem_readSlice (by omega),
          List.getElem_append_right (by simp), getElem_readSlice (by omega)]
        congr 1; simp [hbs8]; omega

private theorem ws_sret90 (bs24 s360 : List (BitVec 8)) (b0 : BitVec 8)
    (hbs24 : bs24.length = 24) (hs360 : s360.length = 48) :
    writeSlice (writeSlice (writeSlice bs24 1 (readSlice s360 0 16)) 16 (readSlice s360 15 8)) 0 [b0] =
      [b0] ++ s360.take 23 := by
  have hl1 : (writeSlice bs24 1 (readSlice s360 0 16)).length = 24 :=
    (writeSlice_length_eq (by rw [hbs24, readSlice_length (by omega)]; omega)).trans hbs24
  have hl2 : (writeSlice (writeSlice bs24 1 (readSlice s360 0 16)) 16 (readSlice s360 15 8)).length = 24 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)])).trans hl1
  have hl3 : (writeSlice (writeSlice (writeSlice bs24 1 (readSlice s360 0 16)) 16 (readSlice s360 15 8)) 0 [b0]).length = 24 :=
    (writeSlice_length_eq (by rw [hl2]; simp)).trans hl2
  apply List.ext_getElem
  · rw [hl3, List.length_append, List.length_singleton, List.length_take, hs360]; decide
  · intro i hL hR
    rw [getElem_writeSlice (by rw [hl2]; simp) hL]
    rcases i with _ | j
    · simp
    · simp only [Nat.not_lt_zero, ↓reduceDIte, List.length_singleton, show ¬ j + 1 < 0 + 1 by omega]
      rw [getElem_writeSlice (by rw [hl1, readSlice_length (by omega)])]
      by_cases h16 : j + 1 < 16
      · simp only [h16, ↓reduceDIte]
        rw [getElem_writeSlice (by rw [hbs24, readSlice_length (by omega)]; omega)]
        simp only [show ¬ j + 1 < 1 by omega, ↓reduceDIte, readSlice_length (by omega : 0 + 16 ≤ s360.length),
          show j + 1 < 1 + 16 by omega]
        rw [getElem_readSlice (by omega), List.getElem_append_right (by simp), List.getElem_take]
        simp
      · simp only [h16, ↓reduceDIte, readSlice_length (by omega : 15 + 8 ≤ s360.length),
          show j + 1 < 16 + 8 by rw [hl3] at hL; omega]
        rw [getElem_readSlice (by omega), List.getElem_append_right (by simp), List.getElem_take]
        congr 1; simp; omega

private theorem ws_sret218 (bs24 s250 : List (BitVec 8)) (b0 : BitVec 8)
    (hbs24 : bs24.length = 24) (hs250 : s250.length = 264) :
    writeSlice (writeSlice (writeSlice bs24 0 [b0]) 16 (readSlice s250 15 8)) 1 (readSlice s250 0 16) =
      [b0] ++ s250.take 23 := by
  have hl1 : (writeSlice bs24 0 [b0]).length = 24 :=
    (writeSlice_length_eq (by rw [hbs24]; simp)).trans hbs24
  have hl2 : (writeSlice (writeSlice bs24 0 [b0]) 16 (readSlice s250 15 8)).length = 24 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)])).trans hl1
  have hl3 : (writeSlice (writeSlice (writeSlice bs24 0 [b0]) 16 (readSlice s250 15 8)) 1 (readSlice s250 0 16)).length = 24 :=
    (writeSlice_length_eq (by rw [hl2, readSlice_length (by omega)]; omega)).trans hl2
  apply List.ext_getElem
  · rw [hl3, List.length_append, List.length_singleton, List.length_take, hs250]; decide
  · intro i hL hR
    rw [getElem_writeSlice (by rw [hl2, readSlice_length (by omega)]; omega) hL]
    rcases i with _ | j
    · simp only [Nat.zero_lt_one, ↓reduceDIte]
      rw [getElem_writeSlice (by rw [hl1, readSlice_length (by omega)])]
      simp only [show (0 : Nat) < 16 by decide, ↓reduceDIte]
      rw [getElem_writeSlice (by rw [hbs24]; simp)]
      simp
    · simp only [show ¬ j + 1 < 1 by omega, ↓reduceDIte, readSlice_length (by omega : 0 + 16 ≤ s250.length)]
      by_cases h17 : j + 1 < 17
      · simp only [show j + 1 < 1 + 16 by omega, ↓reduceDIte]
        rw [getElem_readSlice (by omega), List.getElem_append_right (by simp), List.getElem_take]
        simp
      · simp only [show ¬ j + 1 < 1 + 16 by omega, ↓reduceDIte]
        rw [getElem_writeSlice (by rw [hl1, readSlice_length (by omega)])]
        simp only [show ¬ j + 1 < 16 by omega, ↓reduceDIte, readSlice_length (by omega : 15 + 8 ≤ s250.length),
          show j + 1 < 16 + 8 by rw [hl3] at hL; omega]
        rw [getElem_readSlice (by omega), List.getElem_append_right (by simp), List.getElem_take]
        congr 1; simp; omega

theorem ws_copy24_overlap (u24 s : List (BitVec 8)) (hu : u24.length = 24) (hs : 24 ≤ s.length) :
    writeSlice (writeSlice (writeSlice u24 0 [s.getD 0 0#8]) 1 (readSlice s 1 16)) 16 (readSlice s 16 8) =
      readSlice s 0 24 := by
  have hl1 : (writeSlice u24 0 [s.getD 0 0#8]).length = 24 :=
    (writeSlice_length_eq (by rw [hu]; simp)).trans hu
  have hl2 : (writeSlice (writeSlice u24 0 [s.getD 0 0#8]) 1 (readSlice s 1 16)).length = 24 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)]; omega)).trans hl1
  have hl3 : (writeSlice (writeSlice (writeSlice u24 0 [s.getD 0 0#8]) 1 (readSlice s 1 16)) 16 (readSlice s 16 8)).length = 24 :=
    (writeSlice_length_eq (by rw [hl2, readSlice_length (by omega)])).trans hl2
  apply List.ext_getElem
  · rw [hl3, readSlice_length (by omega)]
  · intro i hL hR
    rw [getElem_writeSlice (by rw [hl2, readSlice_length (by omega)]) hL,
      getElem_readSlice (by omega) hR]
    by_cases h16 : i < 16
    · simp only [h16, ↓reduceDIte]
      rw [getElem_writeSlice (by rw [hl1, readSlice_length (by omega)]; omega)]
      rcases i with _ | j
      · simp only [Nat.zero_lt_one, ↓reduceDIte]
        rw [getElem_writeSlice (by rw [hu]; simp)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < s.length)]
      · simp only [show ¬ j + 1 < 1 by omega, ↓reduceDIte, readSlice_length (by omega : 1 + 16 ≤ s.length),
          show j + 1 < 1 + 16 by omega]
        rw [getElem_readSlice (by omega)]; congr 1; omega
    · simp only [h16, ↓reduceDIte, readSlice_length (by omega : 16 + 8 ≤ s.length),
        show i < 16 + 8 by rw [hl3] at hL; omega]
      rw [getElem_readSlice (by omega)]; congr 1; omega

theorem copy24_b1_q16_u8 (dst24 src : List (BitVec 8))
    (hdst : dst24.length = 24) (hsrc : 24 ≤ src.length) :
    writeSlice
      (writeSlice
        (writeSlice dst24 0 [(word64OfBytesLE (readSlice src 0 1) 0).truncate 8])
        1 (leBytes128 (word128OfBytesLE (readSlice src 1 16) 0)))
      16 (leBytes64 (word64OfBytesLE (readSlice src 16 8) 0)) = src.take 24 := by
  have hb0 : (word64OfBytesLE (readSlice src 0 1) 0).truncate 8 = src.getD 0 0#8 := by
    cases src with | nil => simp at hsrc | cons b _ => exact trunc8_word64_1byte b
  rw [hb0, leBytes128_word128_readSlice16 src 1 (by omega), leBytes64_word64_readSlice8 src 16 (by omega)]
  exact ws_copy24_overlap dst24 src hdst hsrc

theorem ws_s360_lo_take23 (u24 s : List (BitVec 8)) (off : Nat)
    (hu : u24.length = 24) (hs : off + 23 ≤ s.length) :
    (writeSlice (writeSlice u24 0 (readSlice s off 16)) 15 (readSlice s (off + 15) 8)).length = 24 ∧
    (writeSlice (writeSlice u24 0 (readSlice s off 16)) 15 (readSlice s (off + 15) 8)).take 23 =
      readSlice s off 23 := by
  have hl1 : (writeSlice u24 0 (readSlice s off 16)).length = 24 :=
    (writeSlice_length_eq (by rw [hu, readSlice_length (by omega)]; decide)).trans hu
  have hl2 : (writeSlice (writeSlice u24 0 (readSlice s off 16)) 15 (readSlice s (off + 15) 8)).length = 24 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)]; decide)).trans hl1
  refine ⟨hl2, List.ext_getElem (by simp [hl2, readSlice_length hs]) fun i hL hR => ?_⟩
  rw [List.getElem_take, getElem_writeSlice (by rw [hl1, readSlice_length (by omega)]; decide),
    getElem_readSlice hs hR]
  by_cases h15 : i < 15
  · simp only [h15, ↓reduceDIte]
    rw [getElem_writeSlice (by rw [hu, readSlice_length (by omega)]; omega)]
    simp only [Nat.not_lt_zero, ↓reduceDIte, readSlice_length (by omega : off + 16 ≤ s.length),
      show i < 0 + 16 by omega]
    rw [getElem_readSlice (by omega)]; simp
  · simp only [h15, ↓reduceDIte, readSlice_length (by omega : off + 15 + 8 ≤ s.length),
      show i < 15 + 8 by rw [readSlice_length hs] at hR; omega]
    rw [getElem_readSlice (by omega)]; congr 1; omega

theorem ws_s360_hi_take15 (u16 s : List (BitVec 8)) (off : Nat)
    (hu : u16.length = 16) (hs : off + 15 ≤ s.length) :
    (writeSlice (writeSlice u16 0 (readSlice s off 8)) 7 (readSlice s (off + 7) 8)).length = 16 ∧
    (writeSlice (writeSlice u16 0 (readSlice s off 8)) 7 (readSlice s (off + 7) 8)).take 15 =
      readSlice s off 15 := by
  have hl1 : (writeSlice u16 0 (readSlice s off 8)).length = 16 :=
    (writeSlice_length_eq (by rw [hu, readSlice_length (by omega)]; omega)).trans hu
  have hl2 : (writeSlice (writeSlice u16 0 (readSlice s off 8)) 7 (readSlice s (off + 7) 8)).length = 16 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)]; omega)).trans hl1
  refine ⟨hl2, List.ext_getElem (by simp [hl2, readSlice_length hs]) fun i hL hR => ?_⟩
  rw [List.getElem_take, getElem_writeSlice (by rw [hl1, readSlice_length (by omega)]; omega),
    getElem_readSlice hs hR]
  by_cases h7 : i < 7
  · simp only [h7, ↓reduceDIte]
    rw [getElem_writeSlice (by rw [hu, readSlice_length (by omega)]; omega)]
    simp only [Nat.not_lt_zero, ↓reduceDIte, readSlice_length (by omega : off + 8 ≤ s.length),
      show i < 0 + 8 by omega]
    rw [getElem_readSlice (by omega)]; simp
  · simp only [h7, ↓reduceDIte, readSlice_length (by omega : off + 7 + 8 ≤ s.length),
      show i < 7 + 8 by rw [readSlice_length hs] at hR; omega]
    rw [getElem_readSlice (by omega)]; congr 1; omega

theorem ws_s360_hi_take15_rev (u16 s : List (BitVec 8)) (off : Nat)
    (hu : u16.length = 16) (hs : off + 15 ≤ s.length) :
    (writeSlice (writeSlice u16 7 (readSlice s (off + 7) 8)) 0 (readSlice s off 8)).length = 16 ∧
    (writeSlice (writeSlice u16 7 (readSlice s (off + 7) 8)) 0 (readSlice s off 8)).take 15 =
      readSlice s off 15 := by
  have hl1 : (writeSlice u16 7 (readSlice s (off + 7) 8)).length = 16 :=
    (writeSlice_length_eq (by rw [hu, readSlice_length (by omega)]; omega)).trans hu
  have hl2 : (writeSlice (writeSlice u16 7 (readSlice s (off + 7) 8)) 0 (readSlice s off 8)).length = 16 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)]; omega)).trans hl1
  refine ⟨hl2, List.ext_getElem (by simp [hl2, readSlice_length hs]) fun i hL hR => ?_⟩
  rw [List.getElem_take, getElem_writeSlice (by rw [hl1, readSlice_length (by omega)]; omega),
    getElem_readSlice hs hR]
  simp only [Nat.not_lt_zero, ↓reduceDIte, readSlice_length (by omega : off + 8 ≤ s.length)]
  by_cases h8 : i < 8
  · simp only [show i < 0 + 8 by omega, ↓reduceDIte]
    rw [getElem_readSlice (by omega)]; simp
  · simp only [show ¬ i < 0 + 8 by omega, ↓reduceDIte]
    rw [getElem_writeSlice (by rw [hu, readSlice_length (by omega)]; omega)]
    simp only [show ¬ i < 7 by omega, ↓reduceDIte, readSlice_length (by omega : off + 7 + 8 ≤ s.length),
      show i < 7 + 8 by rw [readSlice_length hs] at hR; omega]
    rw [getElem_readSlice (by omega)]; congr 1; omega

theorem ws_s360_lo_rev_take23 (u24 : List (BitVec 8)) (bs : List (BitVec 8)) (off : Nat)
    (hu : u24.length = 24) (hbnd : off + 23 ≤ bs.length) :
    (writeSlice (writeSlice u24 15 (leBytes64 (word64OfBytesLE (readSlice bs (off + 15) 8) 0)))
      0 (leBytes128 (word128OfBytesLE (readSlice bs off 16) 0))).take 23 =
      readSlice bs off 23 := by
  rw [leBytes64_word64_readSlice8 bs (off + 15) (by omega),
    leBytes128_word128_readSlice16 bs off (by omega)]
  have hl1 : (writeSlice u24 15 (readSlice bs (off + 15) 8)).length = 24 :=
    (writeSlice_length_eq (by rw [hu, readSlice_length (by omega)]; omega)).trans hu
  have hl2 : (writeSlice (writeSlice u24 15 (readSlice bs (off + 15) 8)) 0 (readSlice bs off 16)).length = 24 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)]; omega)).trans hl1
  apply List.ext_getElem (by simp [hl2, readSlice_length hbnd])
  intro i hL hR
  rw [List.getElem_take, getElem_writeSlice (by rw [hl1, readSlice_length (by omega)]; omega),
    getElem_readSlice hbnd hR]
  simp only [Nat.not_lt_zero, ↓reduceDIte, readSlice_length (by omega : off + 16 ≤ bs.length)]
  by_cases h16 : i < 16
  · simp only [show i < 0 + 16 by omega, ↓reduceDIte]
    rw [getElem_readSlice (by omega)]; simp
  · simp only [show ¬ i < 0 + 16 by omega, ↓reduceDIte]
    rw [getElem_writeSlice (by rw [hu, readSlice_length (by omega)]; decide)]
    simp only [show ¬ i < 15 by omega, ↓reduceDIte, readSlice_length (by omega : off + 15 + 8 ≤ bs.length),
      show i < 15 + 8 by rw [readSlice_length hbnd] at hR; omega]
    rw [getElem_readSlice (by omega)]; congr 1; omega

theorem v2_copy23_take23 (u24 bs : List (BitVec 8)) (off : Nat) (hu24 : u24.length = 24)
    (hbnd : off + 23 ≤ bs.length) :
    let b := writeSlice (writeSlice u24 0 (leBytes128 (word128OfBytesLE (readSlice bs off 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice bs (off + 15) 8) 0))
    b.length = 24 ∧ b.take 23 = readSlice bs off 23 := by
  dsimp only
  rw [leBytes128_word128_readSlice16 bs off (by omega), leBytes64_word64_readSlice8 bs (off + 15) (by omega)]
  exact ws_s360_lo_take23 u24 bs off hu24 hbnd

theorem v2_copy15_rev (u16 bs : List (BitVec 8)) (off : Nat) (hu16 : u16.length = 16)
    (hbnd : off + 15 ≤ bs.length) :
    let b := writeSlice (writeSlice u16 7 (leBytes64 (word64OfBytesLE (readSlice bs (off + 7) 8) 0)))
      0 (leBytes64 (word64OfBytesLE (readSlice bs off 8) 0))
    b.length = 16 ∧ b.take 15 = readSlice bs off 15 := by
  dsimp only
  rw [leBytes64_word64_readSlice8 bs (off + 7) (by omega), leBytes64_word64_readSlice8 bs off (by omega)]
  exact ws_s360_hi_take15_rev u16 bs off hu16 hbnd

theorem copy23_q16_u8_ov15 (u24 xs : List (BitVec 8)) (hu24 : u24.length = 24) (hxs : 24 ≤ xs.length) :
    let b := writeSlice (writeSlice u24 0 (leBytes128 (word128OfBytesLE (readSlice xs 1 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice xs 16 8) 0))
    b.length = 24 ∧ readSlice b 0 16 = readSlice xs 1 16 ∧ readSlice b 15 8 = readSlice xs 16 8 := by
  intro b
  obtain ⟨hl, ht⟩ := v2_copy23_take23 u24 xs 1 hu24 (by omega)
  refine ⟨hl, ?_, ?_⟩
  · unfold readSlice at ht ⊢; rw [List.drop_zero]
    have h := congrArg (List.take 16) ht
    rw [List.take_take, List.take_take] at h; exact h
  · unfold readSlice at ht ⊢
    have h := congrArg (List.drop 15) ht
    rw [List.drop_take, List.drop_take, List.drop_drop] at h; exact h

@[expose] def mkOk429Regs
    (x9 x28 x1 x0 x2 x27 x20 x18 : BitVec 64) (v3 : BitVec 128)
    (x12 x30 x16 x7 x13 x15 x4 x5 x11 x24 x10 x14 x3 x6 x21 x26 x22 x17 : BitVec 64)
    (v4 : BitVec 128) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
    x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14, x15 := x15,
    x16 := x16, x17 := x17, x18 := x18, x20 := x20, x21 := x21, x22 := x22, x24 := x24,
    x26 := x26, x27 := x27, x28 := x28, x30 := x30,
    simd := { (default : SimdRegs) with v3 := v3, v4 := v4 } }

@[expose] def V2SretWritten (sretPtr : BitVec 64) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) : SepProp :=
  ptsToU64 sretPtr .full rb.x20 ∗
  ptsToU64 (sretPtr + 0x08#64) .full rb.x18 ∗
  ptsToU64 (sretPtr + 0x10#64) .full rb.x9 ∗
  ptsToU64 (sretPtr + 0x18#64) .full rb.x12 ∗
  ptsToU64 (sretPtr + 0x20#64) .full rb.x30 ∗
  ptsToU64 (sretPtr + 0x28#64) .full rb.x16 ∗
  ptsToU64 (sretPtr + 0x30#64) .full rb.x7 ∗
  ptsToU64 (sretPtr + 0x38#64) .full rb.x13 ∗
  ptsToU64 (sretPtr + 0x40#64) .full rb.x15 ∗
  ptsToU64 (sretPtr + 0x48#64) .full rb.x1 ∗
  ptsToU64 (sretPtr + 0x50#64) .full rb.x0 ∗
  ptsToU64 (sretPtr + 0x58#64) .full rb.x3 ∗
  ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ∗
  ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) ∗
  ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
  ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗
  ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
  ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20) ∗
  ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗
  ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
  ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗
  ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
  ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗
  ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗
  ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗
  ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗
  ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗
  ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗
  ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗
  ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14 ∗
  ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗
  ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗
  ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) ∗
  ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
  ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
  ptsTo (sretPtr + 0x230#64) .full s100 ∗
  ptsTo (sretPtr + 0x378#64) .full s770

theorem v2_sret_pack_enc008 (blk : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4) :
    (V2SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      PolyEncCoreHeap blk enc core388) ⊢
      (ptsToU64 sretPtr .full rb.x20 ∗ PolyEncoderOwn blk (sretPtr + 0x08#64) .full enc ∗
        ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗ ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗
        ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗ ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗
        ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗ ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗
        ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗ ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗
        ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗ ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗
        ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14 ∗ ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗
        ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗ ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) ∗
        ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
        ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
        ptsTo (sretPtr + 0x230#64) .full s100 ∗ ptsTo (sretPtr + 0x378#64) .full s770) := by
  have henc := pack_polyEncoder_at_008 blk sretPtr rb bbc s250 s360 enc core388 pad4 hsret hs250 hs360 hcore hpad4 htag hbytes
  dsimp only [V2SretWritten]
  ipm enter as [[h00, [h08, [h10, [h18, [h20, [h28, [h30, [h38, [h40, [h48, [h50, [h58, [h60, [h68, [h78, [h88, [h90, [ha8, [h190, rest]]]]]]]]]]]]]]]]]]], hcoreE]
  ipm frame [h00, rest]
  ipm goal apply by (henc); ipm frame!

theorem v2_sret_pack_enc000 (blk : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hx20 : rb.x20 = polyEncTag64 enc)
    (hbytes : leBytes64 rb.x18 ++ sretBytes010_190 rb bbc s250 s360 = core388 ++ pad4) :
    (V2SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      PolyEncCoreHeap blk enc core388) ⊢
      (StatesDefs.PolyEncoderTag64Own blk sretPtr .full enc ∗
        ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗ ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
        ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗ ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
        ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗ ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗
        ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗ ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗
        ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗ ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗
        ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗ ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14 ∗
        ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗ ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗
        ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) ∗ ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
        ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
        ptsTo (sretPtr + 0x230#64) .full s100 ∗ ptsTo (sretPtr + 0x378#64) .full s770) := by
  have henc := pack_polyEncoderTag64_at_000 blk sretPtr rb bbc s250 s360 enc core388 pad4 hsret hs250 hs360 hcore hpad4 hx20 hbytes
  dsimp only [V2SretWritten]
  ipm enter as [[h00, [h08, [h10, [h18, [h20, [h28, [h30, [h38, [h40, [h48, [h50, [h58, [h60, [h68, [h78, [h88, [h90, [ha8, rest]]]]]]]]]]]]]]]]]], hcoreE]
  ipm frame [rest]
  ipm goal apply by (henc); ipm frame!

@[expose] def ptsToQChunks (dst : BitVec 64) (bs : List (BitVec 8)) (off : Nat) : Nat → SepProp
  | 0 => emp
  | 1 => ptsTo (dst + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (readSlice bs off 16) 0))
  | n + 1 =>
      ptsTo (dst + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (readSlice bs off 16) 0)) ∗
      ptsToQChunks dst bs (off + 16) n

theorem ptsToQChunks_entails (dst : BitVec 64) (bs : List (BitVec 8)) (off n : Nat)
    (hn : 0 < n) (hb : off + 16 * n ≤ bs.length) (h64 : 16 * n ≤ 2 ^ 64 := by omega) :
    ptsToQChunks dst bs off n ⊢ ptsTo (dst + BitVec.ofNat 64 off) .full (readSlice bs off (16 * n)) := by
  induction n generalizing off with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      unfold ptsToQChunks; rw [leBytes128_word128_readSlice16 bs off (by omega)]; exact Entails.rfl
    | succ m =>
      change (ptsTo (dst + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (readSlice bs off 16) 0)) ∗
        ptsToQChunks dst bs (off + 16) (m + 1)) ⊢ _
      refine (sepConj_mono Entails.rfl (ih (off + 16) (by omega) (by omega) (by omega))).trans ?_
      rw [leBytes128_word128_readSlice16 bs off (by omega)]
      apply Entails.of_eq
      rw [merge_pts_off (base := dst) (o1 := off) (o2 := off + 16) (n1 := 16) (n2 := 16 * (m + 1)) _ _
        (readSlice_length (by omega)) (readSlice_length (by omega)) rfl (by omega),
        readSlice_adj_append bs off 16 (16 * (m + 1)) (by omega)]
      congr 2; omega


@[expose] def V2OkStageOwn (a0 a1 : BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) : SepProp :=
  ptsTo (a0 + 140#64) .full b94 ∗
  ptsTo (a0 + 160#64) .full (leBytes64 wa8) ∗
  ptsTo (a0 + 180#64) .full bbc ∗
  ptsTo (a0 + 184#64) .full (leBytes64 wc0) ∗
  ptsTo (a0 + 208#64) .full (leBytes64 wd8) ∗
  ptsTo (a0 + 232#64) .full (leBytes64 wf0) ∗
  ptsTo (a0 + 248#64) .full s100 ∗
  ptsTo (a0 + 584#64) .full s250 ∗
  ptsTo (a0 + 856#64) .full s360 ∗
  ptsTo (a0 + 1896#64) .full s770 ∗
  ptsTo a1 .full (leBytes64 w918)

@[expose] def V2OkStageGaps (a0 : BitVec 64) : SepProp :=
  ptsToUninit a0 140 ∗ ptsToUninit (a0 + 144#64) 16 ∗ ptsToUninit (a0 + 168#64) 12 ∗
  ptsToUninit (a0 + 192#64) 16 ∗ ptsToUninit (a0 + 216#64) 16 ∗ ptsToUninit (a0 + 240#64) 8 ∗
  ptsToUninit (a0 + 576#64) 8 ∗ ptsToUninit (a0 + 848#64) 8 ∗
  ptsToUninit (a0 + 904#64) 992 ∗ ptsToUninit (a0 + 1936#64) 376

theorem split_alloca0_okStage (a0 : BitVec 64) :
    ptsToUninit a0 2312 =
      (V2OkStageGaps a0 ∗
        ptsToUninit (a0 + 140#64) 4 ∗ ptsToUninit (a0 + 160#64) 8 ∗
        ptsToUninit (a0 + 180#64) 4 ∗ ptsToUninit (a0 + 184#64) 8 ∗
        ptsToUninit (a0 + 208#64) 8 ∗ ptsToUninit (a0 + 232#64) 8 ∗
        ptsToUninit (a0 + 248#64) 328 ∗ ptsToUninit (a0 + 584#64) 264 ∗
        ptsToUninit (a0 + 856#64) 48 ∗ ptsToUninit (a0 + 1896#64) 40) := by
  have h1 := ptsToUninit_0_eq_list a0
    [140, 4, 16, 8, 12, 4, 8, 16, 8, 16, 8, 8, 328, 8, 264, 8, 48, 992, 40, 376] (by decide)
  v2_unfold_list h1; rw [h1]; dsimp only [V2OkStageGaps]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem v2OkStage_reclaim (a0 a1 : BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 328) (hs250 : s250.length = 264)
    (hs360 : s360.length = 48) (hs770 : s770.length = 40) :
    (V2OkStageGaps a0 ∗
      V2OkStageOwn a0 a1 b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918) ⊢
      |==> (ptsToUninit a0 2312 ∗ ptsToUninit a1 8) := by
  dsimp only [V2OkStageOwn]
  ipm enter as [hgaps, [h94, [ha8, [hbc, [hc0, [hd8, [hf0, [h100, [h250, [h360, [h770, h918]]]]]]]]]]]
  ipm update h94 consuming [h94] by (ptsTo_uninit_of_full (a0 + 140#64) b94)
  ipm update ha8 consuming [ha8] by (ptsTo_uninit_of_full (a0 + 160#64) (leBytes64 wa8))
  ipm update hbc consuming [hbc] by (ptsTo_uninit_of_full (a0 + 180#64) bbc)
  ipm update hc0 consuming [hc0] by (ptsTo_uninit_of_full (a0 + 184#64) (leBytes64 wc0))
  ipm update hd8 consuming [hd8] by (ptsTo_uninit_of_full (a0 + 208#64) (leBytes64 wd8))
  ipm update hf0 consuming [hf0] by (ptsTo_uninit_of_full (a0 + 232#64) (leBytes64 wf0))
  ipm update h100 consuming [h100] by (ptsTo_uninit_of_full (a0 + 248#64) s100)
  ipm update h250 consuming [h250] by (ptsTo_uninit_of_full (a0 + 584#64) s250)
  ipm update h360 consuming [h360] by (ptsTo_uninit_of_full (a0 + 856#64) s360)
  ipm update h770 consuming [h770] by (ptsTo_uninit_of_full (a0 + 1896#64) s770)
  ipm update h918 consuming [h918] by (ptsTo_uninit_of_full a1 (leBytes64 w918))
  rw [hb94, hbbc, hs100, hs250, hs360, hs770, leBytes64_length] at *
  ipm update intro; ipm goal split right [h918]
  · rw [split_alloca0_okStage]; ipm frame!
  · ipm frame!

private theorem merge_s250_drop20 (base : BitVec 64) (s250 : List (BitVec 8))
    (hs250 : s250.length = 264) :
    (ptsTo base .full (readSlice s250 32 16) ∗ ptsTo (base + 16#64) .full (readSlice s250 48 16) ∗
      ptsTo (base + 32#64) .full (readSlice s250 64 16) ∗ ptsTo (base + 48#64) .full (readSlice s250 80 16) ∗
      ptsTo (base + 64#64) .full (readSlice s250 96 16) ∗ ptsTo (base + 80#64) .full (readSlice s250 112 16) ∗
      ptsTo (base + 96#64) .full (readSlice s250 128 16) ∗ ptsTo (base + 112#64) .full (readSlice s250 144 16) ∗
      ptsTo (base + 128#64) .full (readSlice s250 160 16) ∗ ptsTo (base + 144#64) .full (readSlice s250 176 16) ∗
      ptsTo (base + 160#64) .full (readSlice s250 192 16) ∗ ptsTo (base + 176#64) .full (readSlice s250 208 16) ∗
      ptsTo (base + 192#64) .full (readSlice s250 224 16) ∗ ptsTo (base + 208#64) .full (readSlice s250 240 16) ∗
      ptsTo (base + 224#64) .full (readSlice s250 256 8)) ⊢
      ptsTo base .full (s250.drop 0x20) := by
  have m16 (o n : Nat) (ho : o + 16 + n ≤ 232 := by decide) :
      (ptsTo (base + BitVec.ofNat 64 o) .full (readSlice s250 (32 + o) 16) ∗
       ptsTo (base + BitVec.ofNat 64 (o + 16)) .full (readSlice s250 (32 + o + 16) n)) =
        ptsTo (base + BitVec.ofNat 64 o) .full (readSlice s250 (32 + o) (16 + n)) := by
    rw [← readSlice_adj_append s250 (32 + o) 16 n (by omega),
      ptsTo_append (by rw [readSlice_length (by omega), readSlice_length (by omega)]; omega),
      readSlice_length (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  apply Entails.of_eq
  rw [m16 208 8, m16 192 24, m16 176 40, m16 160 56, m16 144 72, m16 128 88, m16 112 104,
    m16 96 120, m16 80 136, m16 64 152, m16 48 168, m16 32 184, m16 16 200]
  have h0 := m16 0 216
  simp only [BitVec.add_zero] at h0; rw [h0]
  unfold readSlice; rw [List.take_of_length_le (by simp [List.length_drop, hs250])]

private theorem split_s770_chunks (base : BitVec 64) (s770 : List (BitVec 8))
    (hs770 : s770.length = 40) :
    ptsTo base .full s770 =
      (ptsTo base .full (readSlice s770 0 16) ∗
       ptsTo (base + 16#64) .full (readSlice s770 16 16) ∗
       ptsTo (base + 32#64) .full (readSlice s770 32 8)) := by
  have heq : s770 = readSlice s770 0 16 ++ (readSlice s770 16 16 ++ readSlice s770 32 8) := by
    rw [← List.append_assoc, readSlice_adj_append s770 0 16 16 (by omega),
      readSlice_adj_append s770 0 32 8 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hs770)]
  have h1 : (readSlice s770 0 16).length = 16 := readSlice_length (by omega)
  have h2 : (readSlice s770 16 16).length = 16 := readSlice_length (by omega)
  have h3 : (readSlice s770 32 8).length = 8 := readSlice_length (by omega)
  conv_lhs => rw [heq]
  rw [ptsTo_append (by simp [h1, h2, h3]), h1, ptsTo_append (by simp [h2, h3]), h2,
    show (base + 16#64) + 16#64 = base + 32#64 from bv64_add_add]


/-- Shared V5 `Ok` epilogue `B429 -> B430 -> B442`. -/
theorem wp_ok_429 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (x9 x28 x1 x0 x2 x27 x20 x18 : BitVec 64) (v3 : BitVec 128)
    (x12 x30 x16 x7 x13 x15 x4 x5 x11 x24 x10 x14 x3 x6 x21 x26 x22 x17 : BitVec 64)
    (v4 : BitVec 128)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (R_extra : SepProp) (pa sa : Nat)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hpack : (V2SretWritten c.sretPtr
        (mkOk429Regs x9 x28 x1 x0 x2 x27 x20 x18 v3 x12 x30 x16 x7 x13 x15 x4 x5 x11 x24
          x10 x14 x3 x6 x21 x26 x22 x17 v4)
        b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ R_extra) ⊢
      StatesResultOwn (F := F) m.Block c.sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) c.pb)) :
    (ptsToUninit (c.allocaBase 0) 8 ∗
      ptsToUninit c.sretPtr 0x3a0 ∗
      V2OkStageGaps c.a0 ∗
      V2OkStageOwn c.a0 c.a1 b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      R_extra ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa) ⊢
      SWP c 429
        [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6,
         .v128 v3, .v128 v4, .int .w64 x9, .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
         .int .w64 x10, .int .w64 x11, .int .w64 (c.a0 + 856#64), .int .w64 (c.a0 + 584#64), .int .w64 x28, .int .w64 x21,
         .int .w64 x13, .int .w64 x22, .int .w64 x20, .int .w64 x24, .int .w64 x27, .int .w64 x26,
         .int .w64 x12, .int .w64 x18, .int .w64 x14, .int .w64 x15, .int .w64 x16, .int .w64 x7,
         .int .w64 x17, .int .w64 x30] := by
  have hsret230 : (c.sretPtr + 0x230#64).toNat + 0x148 ≤ 2 ^ 64 := bv64_add_bnd c.hsret
  have ha0248 : (c.allocaBase 0 + 256#64).toNat + 0x148 ≤ 2 ^ 64 := bv64_add_bnd c.ha0Full.1
  have hsSp := Entails.of_eq (ptsToUninit_0_eq_list c.sretPtr
    [16, 8, 16, 16, 16, 16, 8, 1, 4, 2, 1, 16, 16, 8, 24,
     16, 16, 16, 16, 16, 16, 32, 32, 32, 32,
     8, 8, 16, 16, 16, 16, 16, 16, 8, 16, 8, 24, 0x148, 32, 8] (by decide))
  v2_unfold_list hsSp
  dsimp only [V2OkStageOwn]
  ipm enter as [h8, hsU, hgaps, [h94, [ha8, [hbc, [hc0, [hd8, [hf0, [h100, [h250, [h360, [h770, h918]]]]]]]]]], hR, hpb, hheap]
  ipm have [hs00, [hs10, [hs18, [hs28, [hs38, [hs48, [hs58, [hs60, [hs61, [hs65, [hs67, [hs68, [hs78, [hs88, [hs90, [hsa8, [hsb8, [hsc8, [hsd8, [hse8, [hsf8, [hs108, [hs128, [hs148, [hs168, [hs188, [hs190, [hs198, [hs1a8, [hs1b8, [hs1c8, [hs1d8, [hs1e8, [hs1f8, [hs200, [hs210, [hs218, [hs230, [hs378, hs398]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] consuming [hsU] by (hsSp)
  ipm_balance
  v5_enter_blk c.hEp.h429
  ipm update exists bs16, [pure hbs16, hs78] from hyp hs78
  ipm update exists bs24, [pure hbs24, hs90] from hyp hs90
  ipm update exists bs218, [pure hbs218, hs218] from hyp hs218
  v5_auto_steps
  v5_jump_fast
  v5_auto_ops_blk c.hEp.h430
  ipm goal apply by (wpOps_call_ipm (sym := 4) (cc := 3) (spec := memcpyV5Spec .full s100)
    (args := [.int .w64 (c.sretPtr + 560#64), .int .w64 (c.allocaBase 0 + 256#64), .int .w64 328#64])
    ⟨.full, s100, rfl⟩ rfl)
  ipm goal split left [hs230, h100]
  · dsimp only [memcpyV5Spec, v5A64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ProofLib.V4.Val.as64]
    have hmcSrc : c.allocaBase 0 + 256#64 = c.a0 + 248#64 := (bv64_add_add (x := c.allocaBase 0) (a := 8#64) (b := 248#64) (c := 256#64)).symm
    ipm goal split left []
    · ipm goal pure; exact ⟨by simp [hs100], by simpa using hsret230, by simpa using ha0248⟩
    · rw [show (328#64 : BitVec 64).toNat = 328 from rfl, hmcSrc]; ipm frame!
  ipm intro pure rets, hPost
  dsimp only [memcpyV5Spec, v5A64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ProofLib.V4.Val.as64]
  ipm have [pure hrets, [hs230, h100]] from hyp hPost
  subst hrets; dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  have hmcSrc' : c.allocaBase 0 + 256#64 = c.a0 + 248#64 := (bv64_add_add (x := c.allocaBase 0) (a := 8#64) (b := 248#64) (c := 256#64)).symm
  rw [hmcSrc']
  v5_auto_steps
  v5_jump_fast
  ipm_balance
  ipm update [ha0, ha1] consuming [hgaps, h94, ha8, hbc, hc0, hd8, hf0, h100, h250, h360, h770, h918] by (v2OkStage_reclaim c.a0 c.a1 b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
    hb94 hbbc hs100 hs250 hs360 hs770)
  ipm goal apply by (wp_ret_442 c pa sa hpa hsa)
  ipm frame [h8, ha0, ha1, hpb, hheap]
  ipm goal apply by (hpack)
  ipm frame [hR]
  have hbbc8 : (word32OfBytesLE bbc 0).truncate 8 = bbc.getD 0 0#8 := truncate8_word32_exact4 bbc hbbc
  have hb948 : (word32OfBytesLE b94 0).truncate 8 = b94.getD 0 0#8 := truncate8_word32_exact4 b94 hb94
  have h60 : (ptsTo (c.sretPtr + 0x60#64) .full [x6.truncate 8] ∗
      ptsTo (c.sretPtr + 0x61#64) .full (leBytes32 (x28.truncate 32)) ∗
      ptsTo (c.sretPtr + 0x65#64) .full (leBytes16 ((x28 >>> 32).truncate 16)) ∗
      ptsTo (c.sretPtr + 0x67#64) .full [(x28 >>> 48).truncate 8]) ⊢
      ptsTo (c.sretPtr + 0x60#64) .full ([x6.truncate 8] ++ (leBytes64 x28).take 7) := by
    apply Entails.of_eq
    have ht16 : ((x28 >>> 32).truncate 32).truncate 16 = (x28 >>> 32).truncate 16 := bv64_trunc_trunc _
    have ht8 : ((x28 >>> 48).truncate 32).truncate 8 = (x28 >>> 48).truncate 8 := bv64_trunc_trunc _
    rw [← x28_bytes7_eq x28, ht16, ht8, List.append_assoc,
      ptsTo_append (by simp), show ([x6.truncate 8]).length = 1 from rfl,
      show (c.sretPtr + 0x60#64) + 1#64 = c.sretPtr + 0x61#64 from bv64_add_add,
      ptsTo_append (by simp), show (leBytes32 (x28.truncate 32)).length = 4 from rfl,
      show (c.sretPtr + 0x61#64) + 4#64 = c.sretPtr + 0x65#64 from bv64_add_add,
      ptsTo_append (by simp), show (leBytes16 ((x28 >>> 32).truncate 16)).length = 2 from rfl,
      show (c.sretPtr + 0x65#64) + 2#64 = c.sretPtr + 0x67#64 from bv64_add_add]
  have ha8M := merge_s250_drop20 (c.sretPtr + 0xa8#64) s250 hs250
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at ha8M
  have hs770M := Entails.of_eq (split_s770_chunks (c.sretPtr + 0x378#64) s770 hs770).symm
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hs770M
  have hws78 : writeSlice (writeSlice (writeSlice bs16 8 (readSlice s360 39 8)) 1 (readSlice s360 32 8)) 0 [x21.truncate 8] =
      [x21.truncate 8] ++ readSlice s360 32 15 := by
    have heq : writeSlice bs16 8 (readSlice s360 39 8) = bs16.take 8 ++ readSlice s360 39 8 := by
      unfold writeSlice; rw [List.drop_of_length_le (by rw [readSlice_length (by rw [hs360]; decide), hbs16]), List.append_nil]
    rw [heq]; exact ws_sret78 (bs16.take 8) s360 x21 (by simp [hbs16]) hs360
  simp only [
    leBytes128_word128_readSlice16 s360 0 (by rw [hs360]; decide), leBytes64_word64_readSlice8 s360 15 (by rw [hs360]; decide),
    leBytes64_word64_readSlice8 s360 32 (by rw [hs360]; decide), leBytes64_word64_readSlice8 s360 39 (by rw [hs360]; decide),
    leBytes128_word128_readSlice16 s250 0 (by rw [hs250]; decide), leBytes64_word64_readSlice8 s250 15 (by rw [hs250]; decide),
    leBytes128_word128_readSlice16 s250 32 (by rw [hs250]; decide), leBytes128_word128_readSlice16 s250 48 (by rw [hs250]; decide),
    leBytes128_word128_readSlice16 s250 64 (by rw [hs250]; decide), leBytes128_word128_readSlice16 s250 80 (by rw [hs250]; decide),
    leBytes128_word128_readSlice16 s250 96 (by rw [hs250]; decide), leBytes128_word128_readSlice16 s250 112 (by rw [hs250]; decide),
    leBytes128_word128_readSlice16 s250 128 (by rw [hs250]; decide), leBytes128_word128_readSlice16 s250 144 (by rw [hs250]; decide),
    leBytes128_word128_readSlice16 s250 160 (by rw [hs250]; decide), leBytes128_word128_readSlice16 s250 176 (by rw [hs250]; decide),
    leBytes128_word128_readSlice16 s250 192 (by rw [hs250]; decide), leBytes128_word128_readSlice16 s250 208 (by rw [hs250]; decide),
    leBytes128_word128_readSlice16 s250 224 (by rw [hs250]; decide), leBytes128_word128_readSlice16 s250 240 (by rw [hs250]; decide),
    leBytes64_word64_readSlice8 s250 256 (by rw [hs250]),
    leBytes128_word128_readSlice16 s770 0 (by rw [hs770]; decide), leBytes128_word128_readSlice16 s770 16 (by rw [hs770]; decide),
    leBytes64_word64_readSlice8 s770 32 (by rw [hs770]), hbbc8, hb948]
  rw [ws_sret90 bs24 s360 (bbc.getD 0 0#8) hbs24 hs360,
    hws78,
    ws_sret218 bs218 s250 (b94.getD 0 0#8) hbs218 hs250]
  dsimp only [V2SretWritten, mkOk429Regs, ptsToU64]
  simp only [BitVec.add_assoc,
    show (264#64 + 16#64 : BitVec 64) = 280#64 by decide,
    show (296#64 + 16#64 : BitVec 64) = 312#64 by decide,
    show (328#64 + 16#64 : BitVec 64) = 344#64 by decide,
    show (360#64 + 16#64 : BitVec 64) = 376#64 by decide,
    show (888#64 + 16#64 : BitVec 64) = 904#64 by decide]
  ipm have hs60 consuming [hs60, hs61, hs65, hs67] by (h60)
  ipm have hsa8 consuming [hsa8, hsb8, hsc8, hsd8, hse8, hsf8, hs108, hs108_rem, hs128, hs128_rem, hs148, hs148_rem, hs168, hs168_rem, hs188] by (ha8M)
  ipm have hs378 consuming [hs378, hs378_rem, hs398] by (hs770M)
  ipm frame!

/-- Shared 3-load adapter `B301 -> B429`. -/
theorem wp_ok_301 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (x9 x28 x1 x0 x2 x27 x20 x18 : BitVec 64) (v3 : BitVec 128)
    (x12 x30 x16 x7 x13 x15 x4 x5 x11 x24 x3 x6 x21 x26 x22 : BitVec 64)
    (v4 : BitVec 128)
    (w78 wd0 we8 : BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (R_extra : SepProp) (pa sa : Nat)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hpack : (V2SretWritten c.sretPtr
        (mkOk429Regs x9 x28 x1 x0 x2 x27 x20 x18 v3 x12 x30 x16 x7 x13 x15 x4 x5 x11 x24
          wd0 we8 x3 x6 x21 x26 x22 w78 v4)
        b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ R_extra) ⊢
      StatesResultOwn (F := F) m.Block c.sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) c.pb)) :
    (ptsToUninit (c.allocaBase 0) 8 ∗
      ptsToUninit c.sretPtr 0x3a0 ∗
      ptsToUninit c.a0 112 ∗ ptsTo (c.a0 + 112#64) .full (leBytes64 w78) ∗
      ptsToUninit (c.a0 + 120#64) 20 ∗ ptsToUninit (c.a0 + 144#64) 16 ∗
      ptsToUninit (c.a0 + 168#64) 12 ∗ ptsToUninit (c.a0 + 192#64) 8 ∗
      ptsTo (c.a0 + 200#64) .full (leBytes64 wd0) ∗ ptsToUninit (c.a0 + 216#64) 8 ∗
      ptsTo (c.a0 + 224#64) .full (leBytes64 we8) ∗ ptsToUninit (c.a0 + 240#64) 8 ∗
      ptsToUninit (c.a0 + 576#64) 8 ∗ ptsToUninit (c.a0 + 848#64) 8 ∗
      ptsToUninit (c.a0 + 904#64) 992 ∗ ptsToUninit (c.a0 + 1936#64) 376 ∗
      V2OkStageOwn c.a0 c.a1 b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      R_extra ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa) ⊢
      SWP c 301
        [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6,
         .v128 v3, .v128 v4, .int .w64 x9, .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
         .int .w64 x11, .int .w64 (c.a0 + 856#64), .int .w64 (c.a0 + 584#64), .int .w64 x28, .int .w64 x21,
         .int .w64 x13, .int .w64 x22, .int .w64 x20, .int .w64 x24, .int .w64 x27, .int .w64 x26,
         .int .w64 x12, .int .w64 x18, .int .w64 x15, .int .w64 x16, .int .w64 x7, .int .w64 x30] := by
  ipm enter as [h8, hsretU, hg0, hw78, hg120, hg144, hg168, hg192, hwd0, hg216, hwe8, hg240, hg576, hg848, hg904, hg1936, hstage, hR, hpb, hheap]
  v5_step_jmp_blk c.hEp.h301
  ipm update hu78 consuming [hw78] by (ptsTo_uninit_of_full (c.a0 + 112#64) _)
  ipm update hud0 consuming [hwd0] by (ptsTo_uninit_of_full (c.a0 + 200#64) _)
  ipm update hue8 consuming [hwe8] by (ptsTo_uninit_of_full (c.a0 + 224#64) _)
  have h140 := ptsToUninit_0_eq_list c.a0 [112, 8, 20] (by decide)
  have h192 := ptsToUninit_eq_list c.a0 192 [8, 8] (by decide)
  have h216 := ptsToUninit_eq_list c.a0 216 [8, 8] (by decide)
  v2_unfold_list h140; v2_unfold_list h192; v2_unfold_list h216
  ipm goal apply by (wp_ok_429 c x9 x28 x1 x0 x2 x27 x20 x18 v3
    x12 x30 x16 x7 x13 x15 x4 x5 x11 x24 wd0 we8 x3 x6 x21 x26 x22 w78 v4
    b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 R_extra pa sa
    hb94 hbbc hs100 hs250 hs360 hs770 hpa hsa hpack)
  dsimp only [V2OkStageGaps]; rw [h140, h192, h216]; simp only [leBytes64_length]; ipm frame!


/-! ## 6A. Inlined Shared Relocation & BitVec Helpers (formerly AutoStatesFromEngine/DecEngine) -/

/-! ## 2. Shared Pure BitVec, Byte, & Slice Reassembly Lemmas -/

theorem polyEncTag64_ne_two (enc : PolyEncoder) : (polyEncTag64 enc != 2#64) = true := by
  unfold polyEncTag64; cases enc.s <;> rfl

theorem polyEncTag64_trunc32 (enc : PolyEncoder) :
    (polyEncTag64 enc).truncate 32 = polyEncTag32 enc := by
  unfold polyEncTag64 polyEncTag32; cases enc.s <;> rfl

theorem zext64_trunc8 (b : BitVec 8) : (BitVec.zeroExtend 64 b).truncate 8 = b := by bv_omega

theorem leBytes32_zext32_getD0 (b : BitVec 8) :
    (leBytes32 (b.zeroExtend 32)).getD 0 0#8 = b := by
  have htr : (b.zeroExtend 32).extractLsb' 0 8 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi, show i < 32 by omega]
  dsimp only [leBytes32, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, htr]

theorem x28_word_eq (a0 : BitVec 32) (a1 : BitVec 16) (a2 : BitVec 8) :
    BitVec.zeroExtend 64 a0 |||
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 a1 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 a2 <<< 16))) <<< 32 =
    a0.zeroExtend 64 ||| ((a1.zeroExtend 32 ||| (a2.zeroExtend 32 <<< 16)).zeroExtend 64 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi64, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega]

theorem byte_getD_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(readSlice bs off 1).getD 0 0#8] = readSlice bs off 1 := by
  have hl : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases hr : readSlice bs off 1 with _ | ⟨b0, _ | _⟩ <;> simp [hr] at hl ⊢

theorem zext_trunc8_slice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [BitVec.truncate 8 (BitVec.zeroExtend 64 ((readSlice bs off 1).getD 0 0#8))] = readSlice bs off 1 := by
  rw [zext64_trunc8]; exact byte_getD_readSlice1 bs off h

theorem leBytes32_zext8_slice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(leBytes32 (BitVec.zeroExtend 32 ((readSlice bs off 1).getD 0 0#8))).getD 0 0#8] = readSlice bs off 1 := by
  rw [leBytes32_zext32_getD0]; exact byte_getD_readSlice1 bs off h

theorem u64_reassemble_0680 (w : BitVec 64) :
    BitVec.zeroExtend 64 ((readSlice (leBytes64 w) 0 1).getD 0 0#8) |||
      ((BitVec.zeroExtend 64 (word32OfBytesLE (readSlice (leBytes64 w) 1 4) 0) |||
        (BitVec.zeroExtend 64
          ((word16OfBytesLE (readSlice (leBytes64 w) 5 2) 0).zeroExtend 32 |||
            (((readSlice (leBytes64 w) 7 1).getD 0 0#8).zeroExtend 32 <<< 16)) <<< 32)) <<< 8) = w := by
  dsimp only [leBytes64, readSlice, List.drop, List.take, List.getD, Option.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, word16OfBytesLE, word32OfBytesLE]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and]
  have h8 : i / 8 < 8 := by omega
  interval_cases hq : i / 8 <;> (
    repeat (first
      | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and]
      | rw [Bool.false_or] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    (try split_ifs) <;> repeat (rw [Bool.false_or])
    all_goals first | omega | (apply congrArg; omega))

theorem pack_u64_7_parts (w32 : BitVec 32) (w16 : BitVec 16) (b6 : BitVec 8) :
    let w := BitVec.zeroExtend 64 w32 |||
      (BitVec.zeroExtend 64 (w16.zeroExtend 32 ||| (b6.zeroExtend 32 <<< 16)) <<< 32)
    w.truncate 32 = w32 ∧ (w >>> 32).truncate 16 = w16 ∧ (w >>> 48).truncate 8 = b6 := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.zeroExtend, BitVec.truncate, hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.zeroExtend, BitVec.truncate, hi, show 32 + i < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.zeroExtend, BitVec.truncate, hi, show 48 + i < 64 by omega,
      show 32 ≤ 48 + i by omega, show 16 + i < 32 by omega, show 48 + i - 32 = 16 + i by omega]

theorem pack_x28_bytes7 (bs : List (BitVec 8)) (off : Nat) (h : off + 7 ≤ bs.length) :
    (leBytes64
      (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs off 4) 0) |||
        (BitVec.zeroExtend 64
          ((word16OfBytesLE (readSlice bs (off + 4) 2) 0).zeroExtend 32 |||
            (((readSlice bs (off + 6) 1).getD 0 0#8).zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      readSlice bs off 7 := by
  rw [← x28_bytes7_eq]
  simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32),
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
  obtain ⟨ht32, ht16, ht8⟩ := pack_u64_7_parts
    (word32OfBytesLE (readSlice bs off 4) 0)
    (word16OfBytesLE (readSlice bs (off + 4) 2) 0)
    ((readSlice bs (off + 6) 1).getD 0 0#8)
  have hr4 : leBytes32 (word32OfBytesLE (readSlice bs off 4) 0) = readSlice bs off 4 := by
    have hl : (readSlice bs off 4).length = 4 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  have hr2 : leBytes16 (word16OfBytesLE (readSlice bs (off + 4) 2) 0) = readSlice bs (off + 4) 2 := by
    have hl : (readSlice bs (off + 4) 2).length = 2 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  simp only [BitVec.truncate_eq_setWidth] at ht32 ht16 ht8
  rw [ht32, ht16, ht8, hr4, hr2, byte_getD_readSlice1 bs (off + 6) (by omega),
    readSlice_adj_append bs off 4 2 (by omega), readSlice_adj_append bs off 6 1 (by omega)]

theorem pack_x28_bytes7_slices (b4 b2 : List (BitVec 8)) (b1 : BitVec 8)
    (hb4 : b4.length = 4) (hb2 : b2.length = 2) :
    (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE b4 0) |||
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word16OfBytesLE b2 0) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 <<< 16))) <<< 32))).take 7 = b4 ++ b2 ++ [b1] := by
  rw [x28_word_eq, ← x28_bytes7_eq]
  simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32),
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
  obtain ⟨ht32, ht16, ht8⟩ := pack_u64_7_parts (word32OfBytesLE b4 0) (word16OfBytesLE b2 0) b1
  simp only [BitVec.truncate_eq_setWidth] at ht32 ht16 ht8
  rw [ht32, ht16, ht8, AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
    AtomSep.Pure.leBytes16_word16OfBytesLE (by omega)]
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hb4), List.take_of_length_le (Nat.le_of_eq hb2)]

/-! ## 3. Shared `VecProps`, `IteBuf`, `OptEncHeap`, `OptAuthHeap`, & Relocation Helpers -/

structure VecProps (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : Prop where
  hle  : bs.length ≤ cap
  hc63 : cap < 2 ^ 63
  hne  : ptr ≠ 0#64
  hbnd : ptr.toNat + cap ≤ 2 ^ 64

abbrev IteBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap

@[expose] def OptEncHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) (w22 : BitVec 64) (src48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w22 = vecNoneNicheWord⌝
  | some epb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)

theorem unpack_optPolyEncPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialEncoder) :
    OptPolyEncoderPBOwn block ptr .full opt ⊢
      ∃ₛ w22 : BitVec 64, ∃ₛ src48 : List (BitVec 8),
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗
        ptsToU64 ptr .full w22 ∗ ptsTo (ptr + 8#64) .full src48 ∗ OptEncHeap block opt w22 src48 := by
  cases opt with
  | none =>
    dsimp only [OptPolyEncoderPBOwn, OptEncHeap]
    ipm enter as ⟨pure tail, pure hp, h0, ht⟩
    ipm goal exists vecNoneNicheWord; ipm goal exists tail
    ipm goal split left []; · ipm goal pure; exact hp
    ipm goal split left [h0]; · ipm goal exact h0
    ipm goal split left [ht]; · ipm goal exact ht
    ipm goal pure; rfl
  | some epb =>
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, OptEncHeap]
    ipm enter as h
    ipm have ⟨pure cap0, pure mid44, pure pad4, pure hp, hc0, hmid, hpad, hheap⟩ consuming [h] by (unpack_protoPolyEncoderOwn block ptr (pbToProtoPolyEncoder epb))
    rcases hp with ⟨hbnd, hc0_63, hmid_len, hpad_len⟩
    have hm : ptsTo (ptr + 8#64) .full (mid44 ++ pad4) =
        (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) := by
      rw [ptsTo_append (by simp [hmid_len, hpad_len]), hmid_len,
        show (ptr + 8#64) + BitVec.ofNat 64 44 = ptr + 0x34#64 by rw [BitVec.add_assoc]; rfl]
    ipm goal exists (BitVec.ofNat 64 cap0); ipm goal exists (mid44 ++ pad4)
    ipm goal split left []; · ipm goal pure; exact ⟨hbnd, by simp [hmid_len, hpad_len]⟩
    ipm goal split left [hc0]; · ipm goal exact hc0
    ipm goal split left [hmid, hpad]; · rw [hm]; ipm frame!
    ipm goal exists cap0
    rw [List.take_append_of_le_length (Nat.le_of_eq hmid_len.symm),
      List.take_of_length_le (Nat.le_of_eq hmid_len)]
    ipm goal split left []; · ipm goal pure; exact ⟨hc0_63, rfl⟩
    ipm goal exact hheap

theorem repack_optPolyEnc_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (epb : PolynomialEncoder) (w22 : BitVec 64) (src48 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (h48 : src48.length = 48) :
    (ptsToU64 dst .full w22 ∗ ptsTo (dst + 8#64) .full src48 ∗
      OptEncHeap block (some epb) w22 src48) ⊢
      ProtoPolyEncoderOwn block dst .full (pbToProtoPolyEncoder epb) := by
  dsimp only [OptEncHeap]
  ipm enter as [hw, [hsrc, ⟨pure cap0, pure hp, hheap⟩]]
  rcases hp with ⟨_, rfl⟩
  have ht44 : (src48.take 44).length = 44 := by simp [List.length_take, h48]
  have hd4 : (src48.drop 44).length = 4 := by simp [List.length_drop, h48]
  have hsp : ptsTo (dst + 8#64) .full src48 =
      (ptsTo (dst + 8#64) .full (src48.take 44) ∗ ptsTo (dst + 0x34#64) .full (src48.drop 44)) := by
    conv_lhs => rw [← List.take_append_drop 44 src48]
    rw [ptsTo_append (by simp [ht44, hd4]), ht44,
      show (dst + 8#64) + BitVec.ofNat 64 44 = dst + 0x34#64 by rw [BitVec.add_assoc]; rfl]
  ipm have [ht, hp4] consuming [hsrc] by (Entails.of_eq hsp)
  ipm goal apply by (repack_protoPolyEncoderOwn block dst (pbToProtoPolyEncoder epb) cap0
    (src48.take 44) (src48.drop 44) hdst hd4); ipm frame!

@[expose] def OptAuthHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (opt : Option ProtoAuthenticator)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some a =>
    ∃ₛ capRk : Nat, ∃ₛ capMk : Nat,
      ⌜VecProps w1 a.rootKey capRk ∧ VecProps w4 a.macKey capMk ∧
        w0 = BitVec.ofNat 64 capRk ∧ w2 = BitVec.ofNat 64 a.rootKey.length ∧
        w3 = BitVec.ofNat 64 capMk ∧ w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗
      IteBuf m w1 a.rootKey capRk ∗ IteBuf m w4 a.macKey capMk

@[expose] def ByteVecHeap (block : BitVec 64 → Nat → SepProp)
    (bs hdr24 : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdr24 = leBytes64 (BitVec.ofNat 64 cap) ++
        (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∧
      bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
       block bufPtr cap)

theorem unpack_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ hdr16 : List (BitVec 8),
        ⌜cap < 2 ^ 63 ∧ hdr16.length = 16⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsTo (ptr + 8#64) .full hdr16 ∗
        ByteVecHeap block bs (leBytes64 (BitVec.ofNat 64 cap) ++ hdr16) := by
  unfold SpqrByteVecOwn ByteVecHeap
  simp only [↓reduceIte]
  ipm enter as ⟨pure cap, pure bufPtr, pure hp, hc, hb, hl, hbuf⟩
  rcases hp with ⟨_, hle, hc63, hne, hbnd⟩
  set hdr16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)
  have h16 : (ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length)) = ptsTo (ptr + 8#64) .full hdr16 := by
    rw [ptsTo_leBytes64_pair, show (ptr + 8#64) + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl]
  ipm goal exists cap; ipm goal exists hdr16
  ipm goal split left []; · ipm goal pure; exact ⟨hc63, by simp [hdr16]⟩
  ipm goal split left [hc]; · ipm goal exact hc
  ipm goal split left [hb, hl]; · rw [← h16]; ipm frame!
  ipm goal exists cap; ipm goal exists bufPtr
  ipm goal split left []; · ipm goal pure; exact ⟨rfl, hle, hc63, hne, hbnd⟩
  ipm goal exact hbuf

theorem unpack_byteVecOwn24 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ hdr24 : List (BitVec 8),
        ⌜hdr24.length = 24⌝ ∗ ptsTo ptr .full hdr24 ∗ ByteVecHeap block bs hdr24 := by
  ipm enter as h
  ipm have ⟨pure cap, pure hdr16, pure hp, hc, h16, hheap⟩ consuming [h] by (unpack_byteVecOwn block ptr bs)
  set hdr24 := leBytes64 (BitVec.ofNat 64 cap) ++ hdr16
  have hm : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full hdr16) =
      ptsTo ptr .full hdr24 := by
    rw [ptsTo_append (by simp [hp.2]), leBytes64_length]; rfl
  ipm goal exists hdr24; ipm goal split left []; · ipm goal pure; simp [hdr24, hp.2]
  ipm goal split left [hc, h16]; · rw [← hm]; ipm frame!
  ipm goal exact hheap

theorem repack_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (bs hdr24 : List (BitVec 8)) (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo dst .full hdr24 ∗ ByteVecHeap block bs hdr24) ⊢
      SpqrByteVecOwn block dst .full bs := by
  unfold ByteVecHeap SpqrByteVecOwn
  simp only [↓reduceIte]
  ipm enter as [hpts, ⟨pure cap, pure bufPtr, pure hp, hbuf⟩]
  rcases hp with ⟨rfl, hle, hc63, hne, hbnd⟩
  have hsp : ptsTo dst .full (leBytes64 (BitVec.ofNat 64 cap) ++
      (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length))) =
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 bs.length)) := by
    rw [ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
      show (dst + 8#64) + 8#64 = dst + 16#64 by rw [BitVec.add_assoc]; rfl]; rfl
  ipm have [h0, [h1, h2]] consuming [hpts] by (Entails.of_eq hsp)
  ipm goal exists cap; ipm goal exists bufPtr
  ipm goal split left []; · ipm goal pure; exact ⟨hdst, hle, hc63, hne, hbnd⟩
  ipm frame!

@[expose] def OptProtoAuthHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoAuthenticator) (bs48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail40 : List (BitVec 8),
      ⌜tail40.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ tail40⌝
  | some a =>
    ∃ₛ rk24 mk24 : List (BitVec 8),
      ⌜rk24.length = 24 ∧ mk24.length = 24 ∧ bs48 = rk24 ++ mk24⌝ ∗
      ByteVecHeap block a.rootKey rk24 ∗ ByteVecHeap block a.macKey mk24

theorem unpack_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block ptr .full opt ⊢
      ∃ₛ bs48 : List (BitVec 8),
        ⌜bs48.length = 48⌝ ∗ ptsTo ptr .full bs48 ∗ OptProtoAuthHeap block opt bs48 := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, OptProtoAuthHeap]
    ipm enter as ⟨pure tail40, pure hp, h0, ht⟩
    set bs48 := leBytes64 vecNoneNicheWord ++ tail40
    have hm : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail40) =
        ptsTo ptr .full bs48 := by
      rw [ptsTo_append (by simp [hp.2]), leBytes64_length]; rfl
    ipm goal exists bs48; ipm goal split left []; · ipm goal pure; simp [bs48, hp.2]
    ipm goal split left [h0, ht]; · rw [← hm]; ipm frame!
    ipm goal exists tail40; ipm goal pure; exact ⟨hp.2, rfl⟩
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptProtoAuthHeap]
    ipm enter as [pure h48, [hrk, hmk]]
    ipm have ⟨pure rk24, pure hrk24, hrkP, hrkH⟩ consuming [hrk] by (unpack_byteVecOwn24 block ptr a.rootKey)
    ipm have ⟨pure mk24, pure hmk24, hmkP, hmkH⟩ consuming [hmk] by (unpack_byteVecOwn24 block (ptr + 24#64) a.macKey)
    have hm : (ptsTo ptr .full rk24 ∗ ptsTo (ptr + 24#64) .full mk24) = ptsTo ptr .full (rk24 ++ mk24) := by
      rw [ptsTo_append (by omega), hrk24]
    ipm goal exists (rk24 ++ mk24); ipm goal split left []; · ipm goal pure; simp [hrk24, hmk24]
    ipm goal split left [hrkP, hmkP]; · rw [← hm]; ipm frame!
    ipm goal exists rk24; ipm goal exists mk24
    ipm goal split left []; · ipm goal pure; exact ⟨hrk24, hmk24, rfl⟩
    ipm frame!

theorem repack_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (opt : Option ProtoAuthenticator) (bs48 : List (BitVec 8))
    (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo dst .full bs48 ∗ OptProtoAuthHeap block opt bs48) ⊢
      OptProtoAuthenticatorOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, OptProtoAuthHeap]
    ipm enter as [hpts, ⟨pure tail40, pure hp⟩]
    rcases hp with ⟨ht40, rfl⟩
    have hsp : ptsTo dst .full (leBytes64 vecNoneNicheWord ++ tail40) =
        (ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail40) := by
      rw [ptsTo_append (by simp [ht40]), leBytes64_length]; rfl
    ipm have [h0, ht] consuming [hpts] by (Entails.of_eq hsp)
    ipm goal exists tail40; ipm goal split left []; · ipm goal pure; exact ⟨hdst, ht40⟩
    ipm frame!
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptProtoAuthHeap]
    ipm enter as [hpts, ⟨pure rk24, pure mk24, pure hp, hrkH, hmkH⟩]
    rcases hp with ⟨hrk24, hmk24, rfl⟩
    have hsp : ptsTo dst .full (rk24 ++ mk24) =
        (ptsTo dst .full rk24 ∗ ptsTo (dst + 24#64) .full mk24) := by
      rw [ptsTo_append (by omega), hrk24]
    ipm have [hrkP, hmkP] consuming [hpts] by (Entails.of_eq hsp)
    ipm goal split left []; · ipm goal pure; exact hdst
    ipm goal split left [hrkP, hrkH]
    · ipm goal apply by (repack_byteVecOwn block dst a.rootKey rk24 (by omega)); ipm frame!
    · ipm goal apply by (repack_byteVecOwn block (dst + 24#64) a.macKey mk24 (add_ofNat_bound hdst (by decide))); ipm frame!

/-! ## 4. Shared `PolyEncoder` Copy, Unpack, & `Ok` Staging Combinators -/

theorem split_s770_enc392 (sp0 : BitVec 64) (tag : BitVec 64) (src392 : List (BitVec 8))
    (h392 : src392.length = 392) :
    (ptsToU64 (sp0 + 0x770#64) .full tag ∗
      ptsTo (sp0 + 0x778#64) .full src392 ∗
      ptsToUninit (sp0 + 0x900#64) 0x10) ⊢
    |==> (ptsTo (sp0 + 0x770#64) .full (leBytes64 tag ++ src392.take 32) ∗
      ptsToUninit (sp0 + 0x798#64) 0x178) := by
  have hsp : ptsTo (sp0 + 0x778#64) .full src392 =
      (ptsTo (sp0 + 0x778#64) .full (src392.take 32) ∗ ptsTo (sp0 + 0x798#64) .full (src392.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 src392]
    rw [ptsTo_append (by simp [h392]), show (src392.take 32).length = 32 by simp [List.length_take, h392],
      show (sp0 + 0x778#64) + BitVec.ofNat 64 32 = sp0 + 0x798#64 by rw [BitVec.add_assoc]; rfl]
  have h770 : (ptsToU64 (sp0 + 0x770#64) .full tag ∗ ptsTo (sp0 + 0x778#64) .full (src392.take 32)) =
      ptsTo (sp0 + 0x770#64) .full (leBytes64 tag ++ src392.take 32) := by
    rw [ptsTo_append (by simp [List.length_take, h392]), leBytes64_length,
      show (sp0 + 0x770#64) + 8#64 = sp0 + 0x778#64 by rw [BitVec.add_assoc]; rfl]; rfl
  rw [hsp]
  ipm enter as [htag, [[ht, hd], hu]]
  ipm update hdu consuming [hd] by (bupd_uninit_pts (sp0 + 0x798#64) (src392.drop 32) 0x168 (by simp [List.length_drop, h392]))
  ipm update intro
  ipm goal split left [htag, ht]; · rw [← h770]; ipm frame!
  rw [← merge_uninit_off (base := sp0) 0x798 0x900 0x168 0x10]; ipm frame!

theorem enc392_sretBytes_eq (rb : MachineRegs) (bbc s250 s360 src392 : List (BitVec 8))
    (h392 : src392.length = 392)
    (hx9 : rb.x9 = word64OfBytesLE (readSlice src392 0x00 8) 0)
    (hx12 : rb.x12 = word64OfBytesLE (readSlice src392 0x08 8) 0)
    (hx30 : rb.x30 = word64OfBytesLE (readSlice src392 0x10 8) 0)
    (hx16 : rb.x16 = word64OfBytesLE (readSlice src392 0x18 8) 0)
    (hx7 : rb.x7 = word64OfBytesLE (readSlice src392 0x20 8) 0)
    (hx13 : rb.x13 = word64OfBytesLE (readSlice src392 0x28 8) 0)
    (hx15 : rb.x15 = word64OfBytesLE (readSlice src392 0x30 8) 0)
    (hx1 : rb.x1 = word64OfBytesLE (readSlice src392 0x38 8) 0)
    (hx0 : rb.x0 = word64OfBytesLE (readSlice src392 0x40 8) 0)
    (hx3 : rb.x3 = word64OfBytesLE (readSlice src392 0x48 8) 0)
    (hx6 : rb.x6 = BitVec.zeroExtend 64 ((readSlice src392 0x50 1).getD 0 0#8))
    (hx28 : rb.x28 = BitVec.zeroExtend 64 (word32OfBytesLE (readSlice src392 0x51 4) 0) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (word16OfBytesLE (readSlice src392 0x55 2) 0) |||
          BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice src392 0x57 1).getD 0 0#8) <<< 16))) <<< 32)
    (hv3 : rb.simd.v3 = word128OfBytesLE (readSlice src392 0x58 16) 0)
    (hx21 : rb.x21 = BitVec.zeroExtend 64 ((readSlice src392 0x68 1).getD 0 0#8))
    (hs360_r15 : readSlice s360 0x20 15 = readSlice src392 0x69 15)
    (hx4 : rb.x4 = word64OfBytesLE (readSlice src392 0x78 8) 0)
    (hbbc : [bbc.getD 0 0#8] = readSlice src392 0x80 1)
    (hs360_t23 : s360.take 23 = readSlice src392 0x81 23)
    (hs250_d : s250.drop 0x20 = readSlice src392 0x98 0xe8)
    (hx5 : rb.x5 = word64OfBytesLE (readSlice src392 0x180 8) 0) :
    sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = src392 := by
  dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
  rw [hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3, hx6, hx28, hv3, hx21, hx4, hx5,
    leBytes64_word64_readSlice8 src392 0x00 (by omega), leBytes64_word64_readSlice8 src392 0x08 (by omega),
    leBytes64_word64_readSlice8 src392 0x10 (by omega), leBytes64_word64_readSlice8 src392 0x18 (by omega),
    leBytes64_word64_readSlice8 src392 0x20 (by omega), leBytes64_word64_readSlice8 src392 0x28 (by omega),
    leBytes64_word64_readSlice8 src392 0x30 (by omega), leBytes64_word64_readSlice8 src392 0x38 (by omega),
    leBytes64_word64_readSlice8 src392 0x40 (by omega), leBytes64_word64_readSlice8 src392 0x48 (by omega),
    zext_trunc8_slice1 src392 0x50 (by omega), x28_word_eq, pack_x28_bytes7 src392 0x51 (by omega),
    leBytes128_word128_readSlice16 src392 0x58 (by omega), zext_trunc8_slice1 src392 0x68 (by omega),
    hs360_r15, leBytes64_word64_readSlice8 src392 0x78 (by omega),
    hbbc, hs360_t23, hs250_d, leBytes64_word64_readSlice8 src392 0x180 (by omega)]
  simp only [← List.append_assoc]
  rw [readSlice_adj_append src392 0x00 8 8 (by omega), readSlice_adj_append src392 0x00 16 8 (by omega),
    readSlice_adj_append src392 0x00 24 8 (by omega), readSlice_adj_append src392 0x00 32 8 (by omega),
    readSlice_adj_append src392 0x00 40 8 (by omega), readSlice_adj_append src392 0x00 48 8 (by omega),
    readSlice_adj_append src392 0x00 56 8 (by omega), readSlice_adj_append src392 0x00 64 8 (by omega),
    readSlice_adj_append src392 0x00 72 8 (by omega), readSlice_adj_append src392 0x00 80 1 (by omega),
    readSlice_adj_append src392 0x00 81 7 (by omega), readSlice_adj_append src392 0x00 88 16 (by omega),
    readSlice_adj_append src392 0x00 104 1 (by omega), readSlice_adj_append src392 0x00 105 15 (by omega),
    readSlice_adj_append src392 0x00 120 8 (by omega), readSlice_adj_append src392 0x00 128 1 (by omega),
    readSlice_adj_append src392 0x00 129 23 (by omega), readSlice_adj_append src392 0x00 152 232 (by omega),
    readSlice_adj_append src392 0x00 384 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h392)]

theorem polyEncOut_err_to_uninit (ptr : BitVec 64)
    (polyErr : CryptoVerification.LibsignalSpqrV1.PolynomialError) :
    (ptsToU64 ptr .full 2#64 ∗
      ptsToU8 (ptr + 8#64) .full (polyErrTagByte polyErr) ∗
      ptsToUninit (ptr + 9#64) (0x190 - 9)) ⊢
    |==> ptsToUninit ptr 0x190 := by
  ipm enter as [h0, [h1, h2]]
  ipm update h9 consuming [h0, h1] by (bupd_uninit_pair ptr 8 1 9 (forget_u64 ptr 2#64)
    (bupd_uninit_u8 (ptr + 8#64) (polyErrTagByte polyErr)))
  ipm update intro
  rw [ptsToUninit_add (addr := ptr) (m := 9) (n := 0x190 - 9) (by decide)]; ipm frame!

theorem ofNat64_ne_nicheMinus2 {cap : Nat} (hcap : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 cap + 2#64 == 0#64) = true) : False := by
  have h1 := congrArg BitVec.toNat (eq_of_beq h)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  change ((cap % 2 ^ 64 + 2) % 2 ^ 64) = 0 at h1; omega

theorem bfi_zero_trunc8 (w : BitVec 64) :
    (0#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
      (w &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8).truncate 8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]

theorem bfi_lsr8_reassemble (w : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&&
        ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
      ((w >>> 8) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8) = w := by
  rw [show ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) =
        BitVec.zeroExtend 64 (BitVec.allOnes 8) by decide,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) =
        BitVec.zeroExtend 64 (BitVec.allOnes 56) by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show i < 32 by omega]
  · simp [h8, show i - 8 < 56 by omega, show i - 8 < 64 by omega, show 8 + (i - 8) = i by omega]


/-! ## 1. Pure BitVec & Error Cleanup Helpers -/

theorem lsr8_reconstruct_u64 (w : BitVec 64) :
    [w.truncate 8] ++ (leBytes64 (w >>> 8)).take 7 = leBytes64 w := by
  have h0 : w.truncate 8 = w.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hk : ∀ k : Nat, (w >>> 8).extractLsb' k 8 = w.extractLsb' (8 + k) 8 := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; congr 1; omega
  unfold leBytes64; simp only [List.take, h0, hk, Nat.reduceAdd, List.singleton_append]

theorem polyDecOut_err_to_uninit (ptr : BitVec 64) (err : PolynomialError) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsToU8 (ptr + 8#64) .full (polyErrTagByte err) ∗
      ptsToUninit (ptr + 9#64) 391) ⊢ |==> ptsToUninit ptr 0x190 := by
  ipm enter as [h0, [h1, h2]]
  ipm update h9 consuming [h0, h1] by (bupd_uninit_pair ptr 8 1 9 (forget_u64 ptr vecNoneNicheWord)
    (bupd_uninit_pts (ptr + 8#64) [polyErrTagByte err] 1 rfl))
  ipm update intro
  rw [ptsToUninit_add (addr := ptr) (m := 9) (n := 391) (by decide)]; ipm frame!

/-! ## 2. Pointer-Independent `OptPolyDecoderPBOwn` Relocation (`OptDecHeap`) -/

@[expose] def OptDecHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w22 = vecNoneNicheWord⌝
  | some dpb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyDecHeap block (pbToProtoPolyDecoder dpb) cap0 (src32.take 25)

theorem unpack_optPolyDecPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialDecoder) :
    OptPolyDecoderPBOwn block ptr .full opt ⊢
      ∃ₛ w22 : BitVec 64, ∃ₛ src32 : List (BitVec 8),
        ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ src32.length = 32⌝ ∗
        ptsToU64 ptr .full w22 ∗ ptsTo (ptr + 8#64) .full src32 ∗
        OptDecHeap block opt w22 src32 := by
  cases opt with
  | none =>
    dsimp only [OptPolyDecoderPBOwn, OptDecHeap]
    ipm enter as ⟨pure tail, pure hp, h0, ht⟩
    ipm goal exists vecNoneNicheWord; ipm goal exists tail
    ipm goal split left []; · ipm goal pure; exact hp
    ipm goal split left [h0]; · ipm goal exact h0
    ipm goal split left [ht]; · ipm goal exact ht
    ipm goal pure; rfl
  | some dpb =>
    dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, OptDecHeap]
    ipm enter as h
    ipm have ⟨pure cap0, pure mid25, pure pad7, pure hp, hc0, hmid, hpad, hheap⟩ consuming [h] by (unpack_protoPolyDecoderOwn block ptr (pbToProtoPolyDecoder dpb))
    rcases hp with ⟨hbnd, hc0_63, hmid_len, hpad_len⟩
    have hm : ptsTo (ptr + 8#64) .full (mid25 ++ pad7) =
        (ptsTo (ptr + 8#64) .full mid25 ∗ ptsTo (ptr + 0x21#64) .full pad7) := by
      rw [ptsTo_append (by simp [hmid_len, hpad_len]), hmid_len,
        show (ptr + 8#64) + BitVec.ofNat 64 25 = ptr + 0x21#64 by rw [BitVec.add_assoc]; rfl]
    ipm goal exists (BitVec.ofNat 64 cap0); ipm goal exists (mid25 ++ pad7)
    ipm goal split left []; · ipm goal pure; exact ⟨hbnd, by simp [hmid_len, hpad_len]⟩
    ipm goal split left [hc0]; · ipm goal exact hc0
    ipm goal split left [hmid, hpad]; · rw [hm]; ipm frame!
    ipm goal exists cap0
    rw [List.take_append_of_le_length (Nat.le_of_eq hmid_len.symm),
      List.take_of_length_le (Nat.le_of_eq hmid_len)]
    ipm goal split left []; · ipm goal pure; exact ⟨hc0_63, rfl⟩
    ipm goal exact hheap

theorem repack_optPolyDec_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8))
    (hdst : dst.toNat + 0x28 ≤ 2 ^ 64) (h32 : src32.length = 32) :
    (ptsToU64 dst .full w22 ∗ ptsTo (dst + 8#64) .full src32 ∗
      OptDecHeap block (some dpb) w22 src32) ⊢
      ProtoPolyDecoderOwn block dst .full (pbToProtoPolyDecoder dpb) := by
  dsimp only [OptDecHeap]
  ipm enter as [hw, [hsrc, ⟨pure cap0, pure hp, hheap⟩]]
  rcases hp with ⟨_, rfl⟩
  have ht25 : (src32.take 25).length = 25 := by simp [List.length_take, h32]
  have hd7 : (src32.drop 25).length = 7 := by simp [List.length_drop, h32]
  have hsp : ptsTo (dst + 8#64) .full src32 =
      (ptsTo (dst + 8#64) .full (src32.take 25) ∗ ptsTo (dst + 0x21#64) .full (src32.drop 25)) := by
    conv_lhs => rw [← List.take_append_drop 25 src32]
    rw [ptsTo_append (by simp [ht25, hd7]), ht25,
      show (dst + 8#64) + BitVec.ofNat 64 25 = dst + 0x21#64 by rw [BitVec.add_assoc]; rfl]
  ipm have [ht, hp7] consuming [hsrc] by (Entails.of_eq hsp)
  ipm goal apply by (repack_protoPolyDecoderOwn block dst (pbToProtoPolyDecoder dpb) cap0
    (src32.take 25) (src32.drop 25) hdst hd7); ipm frame!

theorem optDec_some_pure (block : BitVec 64 → Nat → SepProp)
    (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8)) :
    OptDecHeap block (some dpb) w22 src32 ⊢
      ⌜∃ cap0 : Nat, cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0 ∧
        word32OfBytesLE (readSlice src32 16 4) 0 = dpb.ptsNeeded⌝ ∗
      OptDecHeap block (some dpb) w22 src32 := by
  dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
  ipm enter as ⟨pure cap0, pure hp, pure buf0, pure h1, hnv⟩
  have hslice : readSlice src32 16 4 = leBytes32 dpb.ptsNeeded := by
    have hr : readSlice src32 16 4 = ((src32.take 25).drop 16).take 4 := by
      unfold readSlice; rw [List.drop_take]; simp [List.take_take]
    have hrest : src32.take 25 =
        (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)) ++
          (leBytes32 dpb.ptsNeeded ++ (leBytes32 dpb.polys ++ [if dpb.isComplete = true then 1#8 else 0#8])) := by
      simpa [List.append_assoc] using h1.2
    rw [hr, hrest, List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp),
      List.nil_append, List.take_append_of_le_length (by simp [leBytes32]),
      List.take_of_length_le (by simp [leBytes32])]
  ipm goal split left []
  · ipm goal pure; exact ⟨cap0, hp.1, hp.2, by rw [hslice]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 _⟩
  · ipm goal exists cap0; ipm goal split left []; · ipm goal pure; exact hp
    ipm goal exists buf0; ipm goal split left []; · ipm goal pure; exact h1
    ipm goal exact hnv

/-! ## 3. Pointer-Independent `UnchunkedCt1SentPBOwn` Relocation (`Ct1SentPBHeap`) -/

@[expose] def Ct1SentPBHeap (block : BitVec 64 → Nat → SepProp)
    (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8)) : SepProp :=
  ∃ₛ hdr16 es24 ct1_24 auth48 : List (BitVec 8),
    ⌜capHdr < 2 ^ 63 ∧ hdr16.length = 16 ∧ es24.length = 24 ∧
      ct1_24.length = 24 ∧ auth48.length = 48 ∧
      mid120 = hdr16 ++ (es24 ++ (ct1_24 ++ (auth48 ++ leBytes64 u.epoch)))⌝ ∗
    ByteVecHeap block u.hdr (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16) ∗
    ByteVecHeap block u.es es24 ∗
    ByteVecHeap block u.ct1 ct1_24 ∗
    OptProtoAuthHeap block u.auth auth48

private theorem ct1Sent_mid120_pts (ptr : BitVec 64) (hdr16 es24 ct1_24 auth48 : List (BitVec 8))
    (ep : BitVec 64) (hh : hdr16.length = 16) (he : es24.length = 24)
    (hc : ct1_24.length = 24) (ha : auth48.length = 48) :
    ptsTo (ptr + 8#64) .full (hdr16 ++ (es24 ++ (ct1_24 ++ (auth48 ++ leBytes64 ep)))) =
      (ptsTo (ptr + 8#64) .full hdr16 ∗ ptsTo (ptr + 0x18#64) .full es24 ∗
        ptsTo (ptr + 0x30#64) .full ct1_24 ∗ ptsTo (ptr + 0x48#64) .full auth48 ∗
        ptsToU64 (ptr + 0x78#64) .full ep) := by
  rw [ptsTo_append (by simp [hh, he, hc, ha]), hh,
    ptsTo_append (by simp [he, hc, ha]), he,
    ptsTo_append (by simp [hc, ha]), hc,
    ptsTo_append (by simp [ha]), ha]
  simp only [BitVec.add_assoc]; rfl

theorem unpack_unchunkedCt1SentPB (block : BitVec 64 → Nat → SepProp)
    (src : BitVec 64) (u : V1State.Unchunked.Ct1Sent) :
    UnchunkedCt1SentPBOwn block src .full u ⊢
      ∃ₛ capHdr : Nat, ∃ₛ mid120 : List (BitVec 8),
        ⌜src.toNat + 0x80 ≤ 2 ^ 64 ∧ capHdr < 2 ^ 63 ∧ mid120.length = 120⌝ ∗
        ptsToU64 src .full (BitVec.ofNat 64 capHdr) ∗
        ptsTo (src + 8#64) .full mid120 ∗
        Ct1SentPBHeap block u capHdr mid120 := by
  unfold UnchunkedCt1SentPBOwn Ct1SentPBHeap
  ipm enter as [pure hsrc, [hhdr, [hes, [hct, [hau, hep]]]]]
  ipm have ⟨pure capHdr, pure hdr16, pure hh, hc0, hhP, hhH⟩ consuming [hhdr] by (unpack_byteVecOwn block src u.hdr)
  ipm have ⟨pure es24, pure he, heP, heH⟩ consuming [hes] by (unpack_byteVecOwn24 block (src + 0x18#64) u.es)
  ipm have ⟨pure ct1_24, pure hc, hcP, hcH⟩ consuming [hct] by (unpack_byteVecOwn24 block (src + 0x30#64) u.ct1)
  ipm have ⟨pure auth48, pure ha, haP, haH⟩ consuming [hau] by (unpack_optProtoAuth block (src + 0x48#64) u.auth)
  set mid120 := hdr16 ++ (es24 ++ (ct1_24 ++ (auth48 ++ leBytes64 u.epoch)))
  ipm goal exists capHdr; ipm goal exists mid120
  ipm goal split left []; · ipm goal pure; exact ⟨hsrc, hh.1, by simp [mid120, hh.2, he, hc, ha]⟩
  ipm goal split left [hc0]; · ipm goal exact hc0
  ipm goal split left [hhP, heP, hcP, haP, hep]; · rw [ct1Sent_mid120_pts src hdr16 es24 ct1_24 auth48 u.epoch hh.2 he hc ha]; ipm frame!
  ipm goal exists hdr16; ipm goal exists es24; ipm goal exists ct1_24; ipm goal exists auth48
  ipm goal split left []; · ipm goal pure; exact ⟨hh.1, hh.2, he, hc, ha, rfl⟩
  ipm frame!

theorem repack_unchunkedCt1SentPB (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8))
    (hdst : dst.toNat + 0x80 ≤ 2 ^ 64) :
    (ptsToU64 dst .full (BitVec.ofNat 64 capHdr) ∗
      ptsTo (dst + 8#64) .full mid120 ∗
      Ct1SentPBHeap block u capHdr mid120) ⊢
      UnchunkedCt1SentPBOwn block dst .full u := by
  unfold Ct1SentPBHeap UnchunkedCt1SentPBOwn
  ipm enter as [hc0, [hmid, ⟨pure hdr16, pure es24, pure ct1_24, pure auth48, pure hp, hhH, heH, hcH, haH⟩]]
  rcases hp with ⟨_, hh, he, hc, ha, rfl⟩
  ipm have [hhP, [heP, [hcP, [haP, hep]]]] consuming [hmid] by (Entails.of_eq (ct1Sent_mid120_pts dst hdr16 es24 ct1_24 auth48 u.epoch hh he hc ha))
  have hm0 : (ptsToU64 dst .full (BitVec.ofNat 64 capHdr) ∗ ptsTo (dst + 8#64) .full hdr16) =
      ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16) := by
    rw [ptsTo_append (by simp [hh]), leBytes64_length]; rfl
  ipm goal split left []; · ipm goal pure; exact hdst
  ipm goal split left [hc0, hhP, hhH]
  · ipm goal apply by (repack_byteVecOwn block dst u.hdr _ (by omega)); rw [← hm0]; ipm frame!
  ipm goal split left [heP, heH]
  · ipm goal apply by (repack_byteVecOwn block (dst + 0x18#64) u.es es24 (add_ofNat_bound hdst (by decide))); ipm frame!
  ipm goal split left [hcP, hcH]
  · ipm goal apply by (repack_byteVecOwn block (dst + 0x30#64) u.ct1 ct1_24 (add_ofNat_bound hdst (by decide))); ipm frame!
  ipm goal split left [haP, haH]
  · ipm goal apply by (repack_optProtoAuth block (dst + 0x48#64) u.auth auth48 (add_ofNat_bound hdst (by decide))); ipm frame!
  ipm goal exact hep


/-! ## 7. Jump-Table, Budget, Error-Packing & Parametric `Vec<Vec<u8>>` Drop-Loop -/

theorem statesFromPbJt_entry {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (k : Nat) (hk : 2 * k + 2 ≤ statesFromPbJtAtom.bytes.length) :
    ctx ⊢ ptsTo (pl.atomAddr spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtomId +
        BitVec.ofNat 64 (2 * k))
      .discarded (readSlice statesFromPbJtAtom.bytes (2 * k) 2) := by
  have hlen : statesFromPbJtAtom.bytes.length = statesFromPbJtAtom.size := rfl
  have hpts : RODataAtomLoaded statesFromPbJtAtom pl ⊢
      ptsTo (pl.atomAddr statesFromPbJtAtom.id) .discarded statesFromPbJtAtom.bytes := by
    simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
      roDataAtomLoaded_extract_slice (atom := statesFromPbJtAtom) (pl := pl)
        (off := 0) (len := statesFromPbJtAtom.size) (by decide) rfl hlen
  exact Entails.trans (Entails.trans hro hpts) (AtomSep.IPM.ptsTo_slice_ro_pers (2 * k) 2 hk)

private theorem optAuthMaxOk_of_inline (oa : Option ProtoAuthenticator) (physAvail : Nat)
    (hcost : optInlineAuthPhys oa ≤ physAvail) (hpa : physAvail ≤ MAX_MALLOC_REQ) : OptAuthMaxOk oa := by
  cases oa with
  | none => trivial
  | some a =>
    dsimp only [OptAuthMaxOk, optInlineAuthPhys, inlineAuthPhysCost, optAllocPhysCost] at hcost ⊢
    constructor
    · by_cases hr0 : a.rootKey.length = 0
      · unfold MAX_MALLOC_REQ; omega
      · simp only [hr0, ↓reduceIte] at hcost; exact req_le_max_of_phys_avail (by omega) (Or.inr hpa)
    · by_cases hm0 : a.macKey.length = 0
      · unfold MAX_MALLOC_REQ; omega
      · simp only [hm0, ↓reduceIte] at hcost; exact req_le_max_of_phys_avail (by omega) (Or.inr hpa)

private theorem optAuthMaxOk_of_call {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (oa : Option ProtoAuthenticator) (physAvail : Nat)
    (hcost : optCallAuthPhys deps oa ≤ physAvail) (hpa : physAvail ≤ MAX_MALLOC_REQ) : OptAuthMaxOk oa := by
  cases oa with
  | none => trivial
  | some a =>
    have hge := deps.auth_phys_ge a
    exact optAuthMaxOk_of_inline (some a) physAvail (by dsimp only [optCallAuthPhys, optInlineAuthPhys] at hcost ⊢; omega) hpa

theorem v1StateAuthMaxOk_of_budget {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State) (physAvail : Nat)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) : V1StateAuthMaxOk pb := by
  rcases hmax_or with h | hpa
  · exact h
  · unfold V1StateAuthMaxOk; unfold statesFromPbPhysNeed at hphys
    rcases hpb : pb.innerState with _ | st <;> simp only [hpb] at hphys ⊢
    cases st <;> (
      rename_i v; cases huc : v.uc <;> simp only [huc] at hphys ⊢
      first | exact optAuthMaxOk_of_inline _ physAvail (by omega) hpa
            | exact optAuthMaxOk_of_call deps _ physAvail (by omega) hpa)

theorem pack_stateDecode_1byte (errPtr : BitVec 64) (tail23 : List (BitVec 8))
    (hbnd : errPtr.toNat + 24 ≤ 2 ^ 64) (ht23 : tail23.length = 23) :
    (ptsTo errPtr .full [0#8] ∗ ptsTo (errPtr + 1#64) .full tail23) ⊢
      SpqrErrorOwn errPtr .full .stateDecode := by
  have hm : (ptsTo errPtr .full [0#8] ∗ ptsTo (errPtr + 1#64) .full tail23) =
      ptsTo errPtr .full (0#8 :: tail23) := by
    simpa only [List.singleton_append, List.length_singleton] using
      (ptsTo_append (addr := errPtr) (bs1 := [0#8]) (bs2 := tail23) (by simp [ht23])).symm
  rw [hm]; unfold SpqrErrorOwn; ipm enter as h; ipm goal exists (0#8 :: tail23)
  ipm goal split; · exact ⟨hbnd, ⟨by simp [ht23], rfl, trivial⟩⟩
  · dsimp only []; ipm frame!

theorem pack_stateDecode_3u64 (sretPtr w1 w2 : BitVec 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) :
    (ptsTo (sretPtr + 8#64) .full (leBytes64 0#64) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 w2)) ⊢
      SpqrErrorOwn (sretPtr + 8#64) .full .stateDecode := by
  have hpack := pack_spqrErr_3u64 (sretPtr + 8#64) 0#64 w1 w2 .stateDecode (add_ofNat_bound hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hpack
  ipm enter as [h8, [h10, h18]]; ipm goal apply by (hpack); ipm frame!
  ipm goal apply by (spqrErrWitness_stateDecode w1 w2); ipm frame!

theorem v2_x28_eq_v1_x28 (w32 : BitVec 32) (w16 : BitVec 16) (b8 : BitVec 8) :
    BitVec.zeroExtend 64 w32 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 w16 ||| BitVec.zeroExtend 32 b8 <<< 16) <<< 32 =
    BitVec.zeroExtend 64 w32 |||
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 w16 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b8 <<< 16))) <<< 32 := by
  congr 2; apply BitVec.eq_of_getLsbD_eq; intro i
  by_cases hi : i < 32
  · simp [BitVec.truncate_eq_setWidth, hi, show i < 64 by omega]
  · simp [BitVec.truncate_eq_setWidth, hi]

theorem nat_eq_zero_of_ofNat64_beq {n : Nat} (hn : n < 2 ^ 63)
    (h : (BitVec.ofNat 64 n == 0#64) = true) : n = 0 := by
  have ht : (BitVec.ofNat 64 n).toNat = 0 := by rw [beq_iff_eq.mp h]; rfl
  rw [BitVec.toNat_ofNat] at ht; omega

private theorem drop_vec_hdr24_uninit (base capW bufW lenW : BitVec 64) :
    (ptsTo base .full (leBytes64 capW) ∗ ptsTo (base + 8#64) .full (leBytes64 bufW) ∗
      ptsTo (base + 16#64) .full (leBytes64 lenW)) ⊢ |==> ptsToUninit base 24 := by
  ipm enter as [h0, h1, h2]
  ipm update h0 consuming [h0] by (ptsTo_uninit_of_full base (leBytes64 capW))
  ipm update h1 consuming [h1] by (ptsTo_uninit_of_full (base + 8#64) (leBytes64 bufW))
  ipm update h2 consuming [h2] by (ptsTo_uninit_of_full (base + 16#64) (leBytes64 lenW))
  ipm update intro
  have hm := Entails.of_eq (ptsToUninit_0_eq_list base [8, 8, 8] (by decide)).symm
  v2_unfold_list hm; ipm goal apply by (hm); simp only [leBytes64_length]; ipm frame!


/-! ### Generic V5 `Vec<Vec<u8>>` Drop-Loop Induction -/

/-- Generic V5 induction over a slice of `SpqrByteVecOwn` entries for any drop loop regardless of
    which parameter positions hold `(rem, cur)`. -/
theorem wp_drop_byteVecSlice_loop {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (bHdr : BlockId) (mkArgs : BitVec 64 → BitVec 64 → List Val)
    (pa sa : Nat) (R : SepProp)
    (vs : List (List (BitVec 8))) (base cur : BitVec 64)
    (hlen : 24 * vs.length < 2 ^ 64) (hcur : cur + 16#64 = base)
    (hExit : ∀ base', (ptsToUninit base (24 * vs.length) ∗ R ∗ m.Heap pa sa) ⊢ SWP c bHdr (mkArgs 0#64 base'))
    (hStep : ∀ (v : List (BitVec 8)) (rem : Nat) (b cur' : BitVec 64) (R' : SepProp),
      rem < 2 ^ 63 → cur' + 16#64 = b →
      ((ptsToUninit b 24 ∗ m.Heap pa sa ∗ R') ⊢ SWP c bHdr (mkArgs (BitVec.ofNat 64 rem) (b + 8#64))) →
      (SpqrByteVecOwn m.Block b .full v ∗ m.Heap pa sa ∗ R') ⊢
        SWP c bHdr (mkArgs (BitVec.ofNat 64 (rem + 1)) cur')) :
    (SpqrByteVecSliceOwn m.Block base .full vs ∗ m.Heap pa sa ∗ R) ⊢
      SWP c bHdr (mkArgs (BitVec.ofNat 64 vs.length) cur) := by
  induction vs generalizing base cur R with
  | nil =>
    dsimp only [SpqrByteVecSliceOwn, List.length_nil] at hExit ⊢
    rw [Nat.mul_zero, AtomSep.ptsToUninit_zero] at hExit
    ipm enter as [_, [hheap, hR]]
    ipm goal apply by (hExit cur); ipm frame!
  | cons v vs' ih =>
    dsimp only [SpqrByteVecSliceOwn, List.length_cons]
    ipm enter as [[hv, hrest], [hheap, hR]]
    have hrem : vs'.length < 2 ^ 63 := by simp only [List.length_cons] at hlen; omega
    have hlen' : 24 * vs'.length < 2 ^ 64 := by simp only [List.length_cons] at hlen; omega
    ipm goal apply by (hStep v vs'.length base cur (SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ R) hrem hcur ?_)
    · ipm frame!
    · ipm enter as [h24, [hheap, [hrest, hR]]]
      have hcur' : (base + 8#64) + 16#64 = base + 24#64 := by bv_omega
      have hExit' : ∀ base', (ptsToUninit (base + 24#64) (24 * vs'.length) ∗ (ptsToUninit base 24 ∗ R) ∗ m.Heap pa sa) ⊢
          SWP c bHdr (mkArgs 0#64 base') := by
        intro base'
        ipm enter as [htail, [[hhead, hR], hheap]]
        have hm : (ptsToUninit base 24 ∗ ptsToUninit (base + 24#64) (24 * vs'.length)) ⊢
            ptsToUninit base (24 * (vs'.length + 1)) := by
          apply Entails.of_eq
          rw [show 24 * (vs'.length + 1) = 24 + 24 * vs'.length by omega,
            ptsToUninit_add (by simp only [List.length_cons] at hlen; omega)]
        ipm have hall consuming [hhead, htail] by hm
        ipm goal apply by (hExit base'); ipm frame!
      ipm goal apply by (ih (ptsToUninit base 24 ∗ R) (base + 24#64) (base + 8#64) hlen' hcur' hExit')
      ipm frame!

/-! ## 8. Uninit, Flags, Bitfield, SIMD & Reassembly Helpers -/

theorem addPState_eq_iff (a b : BitVec 64) :
    (Arm64.ConditionHolds .EQ (AtomSep.addPState a b) = true) ↔ (a + b = 0#64) := by
  rw [AtomSep.conditionHolds_EQ_addPState]; simp

theorem addPState_ne_iff (a b : BitVec 64) :
    (Arm64.ConditionHolds .NE (AtomSep.addPState a b) = true) ↔ (a + b ≠ 0#64) := by
  rw [AtomSep.conditionHolds_NE_addPState]; simp

theorem subPState_ne_iff (a b : BitVec 64) :
    (Arm64.ConditionHolds .NE (AtomSep.subPState a b) = true) ↔ (a ≠ b) := by
  rw [AtomSep.conditionHolds_NE_subPState]; simp

theorem subPState32_eq_false {a b : BitVec 32} (h : a ≠ b) :
    Arm64.ConditionHolds .EQ (AtomSep.subPState a b) = false := by
  unfold Arm64.ConditionHolds AtomSep.subPState AtomSep.AddWithCarry
  simp only [↓reduceIte, beq_eq_false_iff_ne]; intro heq; exact h (by bv_omega)

theorem subPState64_ne_true_of_ne {a b : BitVec 64} (h : a ≠ b) :
    Arm64.ConditionHolds .NE (AtomSep.subPState a b) = true := by
  rw [subPState_ne_iff]; exact h

theorem ofNat64_beq_zero_true {n : Nat} (h : n = 0) : (BitVec.ofNat 64 n == 0#64) = true := by simp [h]

theorem ofNat64_beq_zero_false {n : Nat} (hn : n < 2 ^ 63) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h; exact hne (nat_eq_zero_of_ofNat64_beq hn (beq_iff_eq.mpr h))

theorem ofNat64_bne_zero_true {n : Nat} (hn : n < 2 ^ 63) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n != 0#64) = true := by
  simp only [bne, ofNat64_beq_zero_false hn hne, Bool.not_false]

theorem addPState_ls_true_of_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    Arm64.ConditionHolds .LS (AtomSep.addPState (BitVec.ofNat 64 n) 3#64) = true := by
  simp only [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, Bool.not_eq_true']
  have hmsb : ((if false = true then 1#(64 + 1) else 0#(64 + 1)) +
      (BitVec.zeroExtend (64 + 1) 3#64 + BitVec.zeroExtend (64 + 1) (BitVec.ofNat 64 n))).msb = false := by
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, BitVec.toNat_add, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [hmsb]; rfl

theorem addPState_ls_false_niche2 :
    Arm64.ConditionHolds .LS (AtomSep.addPState nicheMinus2Word 3#64) = false := by decide

theorem addPState_ls_false_niche1 :
    Arm64.ConditionHolds .LS (AtomSep.addPState vecNoneNicheWord 3#64) = false := by decide

theorem subPState_cc_true_niche2 :
    Arm64.ConditionHolds .CC (AtomSep.subPState (nicheMinus2Word + 2#64) 2#64) = true := by decide

theorem subPState_cc_true_niche1 :
    Arm64.ConditionHolds .CC (AtomSep.subPState (vecNoneNicheWord + 2#64) 2#64) = true := by decide

theorem subPState_cc_false_of_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n + 2#64) 2#64) = false := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, Bool.not_eq_false']
  rw [BitVec.msb_eq_decide, decide_eq_true_eq]
  simp only [↓reduceIte, BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_not]; omega

theorem addPState_eq_false_of_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    Arm64.ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 n) 1#64) = false := by
  rw [← Bool.not_eq_true, addPState_eq_iff]; intro h
  exact ofNat64_ne_nicheMinus1 hn (by
    have : BitVec.ofNat 64 n = (BitVec.ofNat 64 n + 1#64) - 1#64 := by bv_omega
    rw [h] at this; exact this)

theorem fmov_roundtrip_trunc64 (v : BitVec 128) (u : BitVec 64) :
    ((((v.truncate 64).zeroExtend 128) &&& 0xffffffffffffffff#128) |||
      (u.zeroExtend 128 <<< 64)).truncate 64 = v.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
    show i < 128 by omega, bv128_mask64_getLsbD i (by omega)]
  simp

theorem bfi_zero_trunc8_v2 (w : BitVec 64) :
    (Arm64.evalBitfield .W64 .BFM 0#64 w 56 55).truncate 8 = 0#8 :=
  bfi_zero_trunc8 w

theorem bfi_two_trunc8_v2 (w : BitVec 64) :
    (Arm64.evalBitfield .W64 .BFM 2#64 w 56 55).truncate 8 = 2#8 := by
  change (2#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
    (w &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8).truncate 8 = 2#8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem bfi_lsr8_reassemble_v2 (w : BitVec 64) :
    Arm64.evalBitfield .W64 .BFM (BitVec.zeroExtend 64 (w.truncate 32)) (w >>> 8) 56 55 = w :=
  bfi_lsr8_reassemble w

theorem mul24_shift_v2 (cap : Nat) :
    ((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3) = BitVec.ofNat 64 (cap * 24) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem mul24_shl_eq (cap : Nat) :
    ((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * cap) := by
  rw [mul24_shift_v2 cap, Nat.mul_comm]

theorem word64_readSlice_append_left {xs ys : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ xs.length) :
    word64OfBytesLE (readSlice (xs ++ ys) off 8) 0 = word64OfBytesLE (readSlice xs off 8) 0 := by
  rw [readSlice_append_left h]

theorem word64_readSlice_append_right {xs ys : List (BitVec 8)} {off : Nat} (h : xs.length ≤ off) :
    word64OfBytesLE (readSlice (xs ++ ys) off 8) 0 = word64OfBytesLE (readSlice ys (off - xs.length) 8) 0 := by
  rw [readSlice_append_right h]

theorem word64_readSlice_0_leBytes64 (w : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 w ++ rest) 0 8) 0 = w := by
  rw [readSlice_append_left (by simp),
    show readSlice (leBytes64 w) 0 8 = leBytes64 w by unfold readSlice; simp]
  exact AtomSep.Pure.word64OfBytesLE_leBytes64 w

theorem word64_readSlice_8_leBytes64 (w0 w1 : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 w0 ++ leBytes64 w1 ++ rest) 8 8) 0 = w1 := by
  rw [List.append_assoc, word64_readSlice_append_right (by simp), leBytes64_length]
  exact word64_readSlice_0_leBytes64 w1 rest

theorem word64_readSlice_16_leBytes64 (w0 w1 w2 : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ rest) 16 8) 0 = w2 := by
  rw [List.append_assoc, word64_readSlice_append_right (by simp), List.length_append,
    leBytes64_length, leBytes64_length]
  exact word64_readSlice_0_leBytes64 w2 rest

theorem word64_readSlice_leBytes64_exact (w : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 w) 0 8) 0 = w := by
  rw [← List.append_nil (leBytes64 w)]; exact word64_readSlice_0_leBytes64 w []

private theorem leBytes128_eq_lane64 (v : BitVec 128) :
    leBytes128 v = leBytes64 (AtomSep.Pure.lane64 v 0) ++ leBytes64 (AtomSep.Pure.lane64 v 1) := by
  unfold leBytes128
  exact congrArg₂ (· ++ ·)
    (congrArg leBytes64 (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [AtomSep.Pure.lane64, hi]))
    (congrArg leBytes64 (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [AtomSep.Pure.lane64, hi, Nat.add_comm]))

theorem leBytes128_simdIns64_hi (lo hi : BitVec 64) :
    leBytes128 (((lo.zeroExtend 128) &&& 0xffffffffffffffff#128) ||| (hi.zeroExtend 128 <<< 64)) =
      leBytes64 lo ++ leBytes64 hi := by
  rw [leBytes128_eq_lane64]
  congr 1
  · congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hlt
    simp only [AtomSep.Pure.lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      hlt, decide_true, Nat.zero_mul, Nat.zero_add, show i < 128 by omega,
      bv128_mask64_getLsbD i (by omega)]
    simp
  · congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hlt
    simp only [AtomSep.Pure.lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      hlt, decide_true, Nat.one_mul, show i < 128 by omega, show 64 + i < 128 by omega,
      show ¬ 64 + i < 64 by omega, decide_false, show 64 + i - 64 = i by omega,
      bv128_mask64_getLsbD (64 + i) (by omega)]
    simp

theorem leBytes128_simdIns64_lo (v : BitVec 128) (lo hi : BitVec 64) (hhi : v.extractLsb' 64 64 = hi) :
    leBytes128 ((v &&& ~~~0xffffffffffffffff#128) ||| lo.zeroExtend 128) =
      leBytes64 lo ++ leBytes64 hi := by
  rw [leBytes128_eq_lane64]
  congr 1
  · congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hlt
    simp only [AtomSep.Pure.lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hlt, decide_true, Nat.zero_mul, Nat.zero_add, show i < 128 by omega,
      bv128_mask64_getLsbD i (by omega)]
    simp
  · congr 1; rw [← hhi]; apply BitVec.eq_of_getLsbD_eq; intro i hlt
    simp only [AtomSep.Pure.lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, hlt, decide_true, Nat.one_mul,
      show 64 + i < 128 by omega, show ¬ 64 + i < 64 by omega, decide_false,
      bv128_mask64_getLsbD (64 + i) (by omega), BitVec.getLsbD_of_ge lo (64 + i) (by omega)]
    simp

theorem leBytes128_simdDup64 (x : BitVec 64) :
    leBytes128 (x.zeroExtend 128 ||| (x.zeroExtend 128 <<< 64)) =
      leBytes64 x ++ leBytes64 x := by
  have h := leBytes128_simdIns64_hi x x
  convert h using 2
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  by_cases h64 : i < 64
  · simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      hlt, h64, decide_true, bv128_mask64_getLsbD i hlt]
    simp
  · simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      hlt, h64, decide_true, decide_false, bv128_mask64_getLsbD i hlt,
      BitVec.getLsbD_of_ge x i (by omega)]
    simp

theorem reassemble_u64_1_4_2_1_v2 (w : BitVec 64) :
    [(leBytes64 w).headD 0#8] ++
      (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice (leBytes64 w) 1 4) 0) |||
        (BitVec.zeroExtend 64 ((word16OfBytesLE (readSlice (leBytes64 w) 5 2) 0).zeroExtend 32 |||
          (((readSlice (leBytes64 w) 7 1).headD 0#8).zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      leBytes64 w := by
  have hb4 : (readSlice (leBytes64 w) 1 4).length = 4 := readSlice_length (by rw [leBytes64_length]; decide)
  have hb2 : (readSlice (leBytes64 w) 5 2).length = 2 := readSlice_length (by rw [leBytes64_length]; decide)
  have h3 : (readSlice (leBytes64 w) 7 1).headD 0#8 = (leBytes64 w)[7]'(by rw [leBytes64_length]; decide) := by
    unfold leBytes64 readSlice; rfl
  rw [h3, v2_x28_eq_v1_x28, pack_x28_bytes7_slices _ _ _ hb4 hb2]
  unfold leBytes64 readSlice; rfl

theorem v2_x28_take7_of_readSlice (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs (off + 1) 4) 0) |||
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs (off + 5) 2) 0) |||
        (BitVec.zeroExtend 32 ((readSlice bs (off + 7) 1).headD 0#8) <<< 16)) <<< 32))).take 7 =
      readSlice bs (off + 1) 7 := by
  set w := word64OfBytesLE (readSlice bs off 8) 0
  have hw : leBytes64 w = readSlice bs off 8 := leBytes64_word64_readSlice8 bs off h
  have hsub : ∀ o n, o + n ≤ 8 → readSlice bs (off + o) n = readSlice (leBytes64 w) o n := fun o n ho => by
    rw [hw]; unfold readSlice; rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hd1 := congrArg (List.drop 1) (reassemble_u64_1_4_2_1_v2 w)
  simp only [List.singleton_append, List.drop_succ_cons, List.drop_zero] at hd1
  rw [hsub 1 4 (by decide), hsub 5 2 (by decide), hsub 7 1 (by decide), hd1, hw]
  unfold readSlice; rw [List.drop_take, List.drop_drop]

private theorem leBytes64_shl8_or_b0 (x : BitVec 64) (b : BitVec 8) :
    leBytes64 ((x <<< 8) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) =
      [b] ++ (leBytes64 x).take 7 := by
  have hb (k : Nat) (hk : k < 7) :
      BitVec.extractLsb' (8 * (k + 1)) 8 ((x <<< 8) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) =
        BitVec.extractLsb' (8 * k) 8 x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb0_ge : b.getLsbD (8 * (k + 1) + i) = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, show ¬ (8 * (k + 1) + i < 8) by omega,
      show 8 * (k + 1) + i < 64 by omega, show 8 * (k + 1) + i - 8 = 8 * k + i by omega,
      hb0_ge, decide_true, decide_false, Bool.true_and, Bool.and_false, Bool.not_false, Bool.or_false]
  have hb0 : BitVec.extractLsb' 0 8 ((x <<< 8) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi, show i < 64 by omega]
  unfold leBytes64; simp only [List.take_succ_cons, List.take_zero, List.singleton_append]
  exact congrArg₂ List.cons hb0 <| congrArg₂ List.cons (hb 0 (by decide)) <|
    congrArg₂ List.cons (hb 1 (by decide)) <| congrArg₂ List.cons (hb 2 (by decide)) <|
    congrArg₂ List.cons (hb 3 (by decide)) <| congrArg₂ List.cons (hb 4 (by decide)) <|
    congrArg₂ List.cons (hb 5 (by decide)) <| congrArg₂ List.cons (hb 6 (by decide)) rfl

theorem v2_x9_shl8_of_readSlice (bs : List (BitVec 8)) (h : 8 ≤ bs.length) :
    leBytes64 (((BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs 1 4) 0) <<< 8) |||
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs 5 2) 0) |||
        (BitVec.zeroExtend 32 ((readSlice bs 7 1).headD 0#8) <<< 16)) <<< 40)) |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs 0 1).headD 0#8))) = readSlice bs 0 8 := by
  set w0 := word64OfBytesLE (readSlice bs 0 8) 0
  have hw0 : leBytes64 w0 = readSlice bs 0 8 := leBytes64_word64_readSlice8 bs 0 h
  rw [← hw0]
  have hsub : ∀ o n, o + n ≤ 8 → readSlice bs o n = readSlice (leBytes64 w0) o n := fun o n ho => by
    rw [hw0]; unfold readSlice; rw [List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hshl (a b : BitVec 64) : ((a <<< 8) ||| (b <<< 40)) = ((a ||| (b <<< 32)) <<< 8) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · simp [hi, h8, show i < 40 by omega]
    · by_cases h40 : i < 40
      · simp [hi, h8, h40, show i - 8 < 32 by omega]
      · simp [hi, h8, h40, show ¬ (i - 8 < 32) by omega, show i - 8 - 32 = i - 40 by omega]
  rw [hsub 0 1 (by decide), hsub 1 4 (by decide), hsub 5 2 (by decide), hsub 7 1 (by decide),
    hshl, leBytes64_shl8_or_b0, show (readSlice (leBytes64 w0) 0 1).headD 0#8 = (leBytes64 w0).headD 0#8 by
      unfold leBytes64 readSlice; rfl]
  exact reassemble_u64_1_4_2_1_v2 w0

theorem v2_leBytes32_getD0_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off < bs.length) :
    [(leBytes32 (BitVec.zeroExtend 32 ((readSlice bs off 1).headD 0#8))).getD 0 0#8] = readSlice bs off 1 := by
  unfold readSlice; cases hd : bs.drop off with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons b _ =>
    simp only [List.take_succ_cons, List.take_zero, List.headD_cons]
    unfold leBytes32; simp only [List.getD_cons_zero]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi, show i < 32 by omega]

theorem write_u64_b1_w4_h2_b1 (u8 : List (BitVec 8)) (w : BitVec 64) (hu8 : u8.length = 8) :
    writeSlice (writeSlice (writeSlice (writeSlice u8 0
      [w.truncate 8]) 5
      (leBytes16 ((((w >>> 8) >>> 32).truncate 32).truncate 16))) 7
      [((w >>> 8) >>> 48).truncate 8]) 1
      (leBytes32 ((w >>> 8).truncate 32)) = leBytes64 w := by
  rcases u8 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hu8
  unfold writeSlice leBytes32 leBytes16 leBytes64
  dsimp only [List.length_cons, List.length_nil, Nat.add_zero, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  repeat' apply congrArg₂ List.cons
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show j < 32 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show 8 + j < 32 by omega]; congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show 16 + j < 32 by omega]; congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show 24 + j < 32 by omega]; congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show j < 16 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show 8 + j < 16 by omega]; congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj]
  · rfl

/-! ## 9. Staging, Packing, Unpacking & Scatter Combinators -/

theorem split_a0_240_stage (a0 : BitVec 64) :
    ptsToUninit (a0 + 240#64) 1656 =
      (ptsToUninit (a0 + 240#64) 8 ∗ ptsToUninit (a0 + 248#64) 328 ∗ ptsToUninit (a0 + 576#64) 8 ∗
       ptsToUninit (a0 + 584#64) 32 ∗ ptsToUninit (a0 + 616#64) 16 ∗ ptsToUninit (a0 + 632#64) 16 ∗
       ptsToUninit (a0 + 648#64) 16 ∗ ptsToUninit (a0 + 664#64) 16 ∗ ptsToUninit (a0 + 680#64) 16 ∗
       ptsToUninit (a0 + 696#64) 16 ∗ ptsToUninit (a0 + 712#64) 16 ∗ ptsToUninit (a0 + 728#64) 16 ∗
       ptsToUninit (a0 + 744#64) 16 ∗ ptsToUninit (a0 + 760#64) 16 ∗ ptsToUninit (a0 + 776#64) 16 ∗
       ptsToUninit (a0 + 792#64) 16 ∗ ptsToUninit (a0 + 808#64) 16 ∗ ptsToUninit (a0 + 824#64) 16 ∗
       ptsToUninit (a0 + 840#64) 8 ∗ ptsToUninit (a0 + 848#64) 8 ∗ ptsToUninit (a0 + 856#64) 24 ∗
       ptsToUninit (a0 + 880#64) 8 ∗ ptsToUninit (a0 + 888#64) 16 ∗ ptsToUninit (a0 + 904#64) 992) := by
  have h := ptsToUninit_eq_list a0 240
    [8, 328, 8, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 24, 8, 16, 992] (by decide)
  v2_unfold_list h; exact h

theorem v2_stage_merge_s250_L (a0 : BitVec 64) (u250 bs : List (BitVec 8)) (o : Nat)
    (hu250 : u250.length = 32) (hbnd : o + 232 ≤ bs.length) :
    (((((((((((((((ptsTo (a0 + 584#64) .full u250 ∗
      ptsTo (a0 + 616#64) .full (leBytes128 (word128OfBytesLE (readSlice bs o 16) 0))) ∗
      ptsTo (a0 + 632#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 16) 16) 0))) ∗
      ptsTo (a0 + 648#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 32) 16) 0))) ∗
      ptsTo (a0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 48) 16) 0))) ∗
      ptsTo (a0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 64) 16) 0))) ∗
      ptsTo (a0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 80) 16) 0))) ∗
      ptsTo (a0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 96) 16) 0))) ∗
      ptsTo (a0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 112) 16) 0))) ∗
      ptsTo (a0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 128) 16) 0))) ∗
      ptsTo (a0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 144) 16) 0))) ∗
      ptsTo (a0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 160) 16) 0))) ∗
      ptsTo (a0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 176) 16) 0))) ∗
      ptsTo (a0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 192) 16) 0))) ∗
      ptsTo (a0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 208) 16) 0))) ∗
      ptsTo (a0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice bs (o + 224) 8) 0))) ⊢
      ptsTo (a0 + 584#64) .full (u250 ++ readSlice bs o 232) := by
  have hr (k len : Nat) (h : k + len ≤ bs.length) : (readSlice bs k len).length = len := readSlice_length h
  have m16 (off n1 : Nat) (ho : 616 + n1 = off) (hn : n1 ≤ 224) (h : o + n1 + 16 ≤ bs.length) :
      (ptsTo (a0 + 616#64) .full (readSlice bs o n1) ∗
       ptsTo (a0 + BitVec.ofNat 64 off) .full (readSlice bs (o + n1) 16)) =
        ptsTo (a0 + 616#64) .full (readSlice bs o (n1 + 16)) := by
    rw [← readSlice_adj_append bs o n1 16 h,
      ptsTo_append (by rw [hr o n1 (by omega), hr (o + n1) 16 h]; omega),
      hr o n1 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, ho]
  rw [leBytes128_word128_readSlice16 bs o (by omega), leBytes128_word128_readSlice16 bs (o + 16) (by omega),
    leBytes128_word128_readSlice16 bs (o + 32) (by omega), leBytes128_word128_readSlice16 bs (o + 48) (by omega),
    leBytes128_word128_readSlice16 bs (o + 64) (by omega), leBytes128_word128_readSlice16 bs (o + 80) (by omega),
    leBytes128_word128_readSlice16 bs (o + 96) (by omega), leBytes128_word128_readSlice16 bs (o + 112) (by omega),
    leBytes128_word128_readSlice16 bs (o + 128) (by omega), leBytes128_word128_readSlice16 bs (o + 144) (by omega),
    leBytes128_word128_readSlice16 bs (o + 160) (by omega), leBytes128_word128_readSlice16 bs (o + 176) (by omega),
    leBytes128_word128_readSlice16 bs (o + 192) (by omega), leBytes128_word128_readSlice16 bs (o + 208) (by omega),
    leBytes64_word64_readSlice8 bs (o + 224) (by omega)]
  have hall : (ptsTo (a0 + 584#64) .full u250 ∗ ptsTo (a0 + 616#64) .full (readSlice bs o 232)) =
      ptsTo (a0 + 584#64) .full (u250 ++ readSlice bs o 232) := by
    symm; rw [ptsTo_append (by rw [hu250, hr o 232 hbnd]; decide), hu250, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm8 : (ptsTo (a0 + 616#64) .full (readSlice bs o 224) ∗ ptsTo (a0 + 840#64) .full (readSlice bs (o + 224) 8)) =
      ptsTo (a0 + 616#64) .full (readSlice bs o 232) := by
    rw [← readSlice_adj_append bs o 224 8 hbnd, ptsTo_append (by rw [hr o 224 (by omega), hr (o + 224) 8 hbnd]; decide),
      hr o 224 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  ipm enter as [[[[[[[[[[[[[[[h584, h0], h1], h2], h3], h4], h5], h6], h7], h8], h9], h10], h11], h12], h13], h14]
  ipm have h01 := combine [h0, h1]; rw [m16 632 16 rfl (by decide) (by omega)]
  ipm have h02 := combine [h01, h2]; rw [m16 648 32 rfl (by decide) (by omega)]
  ipm have h03 := combine [h02, h3]; rw [m16 664 48 rfl (by decide) (by omega)]
  ipm have h04 := combine [h03, h4]; rw [m16 680 64 rfl (by decide) (by omega)]
  ipm have h05 := combine [h04, h5]; rw [m16 696 80 rfl (by decide) (by omega)]
  ipm have h06 := combine [h05, h6]; rw [m16 712 96 rfl (by decide) (by omega)]
  ipm have h07 := combine [h06, h7]; rw [m16 728 112 rfl (by decide) (by omega)]
  ipm have h08 := combine [h07, h8]; rw [m16 744 128 rfl (by decide) (by omega)]
  ipm have h09 := combine [h08, h9]; rw [m16 760 144 rfl (by decide) (by omega)]
  ipm have h010 := combine [h09, h10]; rw [m16 776 160 rfl (by decide) (by omega)]
  ipm have h011 := combine [h010, h11]; rw [m16 792 176 rfl (by decide) (by omega)]
  ipm have h012 := combine [h011, h12]; rw [m16 808 192 rfl (by decide) (by omega)]
  ipm have h013 := combine [h012, h13]; rw [m16 824 208 rfl (by decide) (by omega)]
  ipm have h014 := combine [h013, h14]; rw [hm8]
  ipm have hfin := combine [h584, h014]; rw [hall]; ipm goal exact hfin

theorem v2_merge_s250_24_8_L (a0 : BitVec 64) (s250lo u250m bs : List (BitVec 8)) (o : Nat)
    (h24 : s250lo.length = 24) (h8 : u250m.length = 8) (hbnd : o + 232 ≤ bs.length) :
    ((ptsTo (a0 + 584#64) .full s250lo ∗ ptsTo (a0 + 608#64) .full u250m ∗
      ptsTo (a0 + 616#64) .full (leBytes128 (word128OfBytesLE (readSlice bs o 16) 0)) ∗
      ptsTo (a0 + 632#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 16) 16) 0))) ∗
     (ptsTo (a0 + 648#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 32) 16) 0)) ∗
      ptsTo (a0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 48) 16) 0)) ∗
      ptsTo (a0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 64) 16) 0)) ∗
      ptsTo (a0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 80) 16) 0))) ∗
     (ptsTo (a0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 96) 16) 0)) ∗
      ptsTo (a0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 112) 16) 0)) ∗
      ptsTo (a0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 128) 16) 0)) ∗
      ptsTo (a0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 144) 16) 0))) ∗
     (ptsTo (a0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 160) 16) 0)) ∗
      ptsTo (a0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 176) 16) 0)) ∗
      ptsTo (a0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 192) 16) 0)) ∗
      ptsTo (a0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 208) 16) 0)) ∗
      ptsTo (a0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice bs (o + 224) 8) 0)))) ⊢
      ptsTo (a0 + 584#64) .full (s250lo ++ u250m ++ readSlice bs o 232) := by
  ipm enter as [[h584, [h608, [h616, h632]]], [[h648, [h664, [h680, h696]]], [[h712, [h728, [h744, h760]]], [h776, [h792, [h808, [h824, h840]]]]]]]
  ipm have hu250 := combine [h584, h608]
  rw [merge_pts_off (base := a0) (o1 := 584) (o2 := 608) (n1 := 24) (n2 := 8) s250lo u250m h24 h8]
  ipm have hall := combine [hu250, h616, h632, h648, h664, h680, h696, h712, h728, h744, h760, h776, h792, h808, h824, h840]
  have h250m := v2_stage_merge_s250_L a0 (s250lo ++ u250m) bs o (by simp [h24, h8]) hbnd
  simp only [sepConj_assoc] at h250m
  ipm goal apply by h250m; ipm goal exact hall

theorem v2_stage_merge_s360 (a0 : BitVec 64) (lo24 mid8 hi16 : List (BitVec 8))
    (hlo : lo24.length = 24) (hmid : mid8.length = 8) (hhi : hi16.length = 16) :
    (ptsTo (a0 + 856#64) .full lo24 ∗ ptsTo (a0 + 880#64) .full mid8 ∗ ptsTo (a0 + 888#64) .full hi16) ⊢
      ptsTo (a0 + 856#64) .full (lo24 ++ mid8 ++ hi16) := by
  ipm enter as [h1, [h2, h3]]
  ipm have h12 := combine [h1, h2]; rw [merge_pts_off (base := a0) (o1 := 856) (o2 := 880) (n1 := 24) (n2 := 8) _ _ hlo hmid]
  ipm have h123 := combine [h12, h3]
  rw [merge_pts_off (base := a0) (o1 := 856) (o2 := 888) (n1 := 32) (n2 := 16) _ _ (by simp [hlo, hmid]) hhi]
  ipm goal exact h123

theorem v2_enc392_stage_finish_L (a0 tag : BitVec 64)
    (u250 u360lo u360m u360hi src392 : List (BitVec 8))
    (hu250 : u250.length = 32) (hlo : u360lo.length = 24) (hm : u360m.length = 8)
    (hhi : u360hi.length = 16) (h392 : src392.length = 392) :
    ((((((((((ptsTo (a0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xc8 16) 0)) ∗
              ptsTo (a0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xd8 16) 0))) ∗
              ptsTo (a0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x118 16) 0))) ∗
              ptsTo (a0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x128 16) 0))) ∗
              ptsTo (a0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x138 16) 0))) ∗
              ptsTo (a0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x148 16) 0))) ∗
              ptsTo (a0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x158 16) 0))) ∗
              ptsTo (a0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x168 16) 0))) ∗
              ptsTo (a0 + 856#64) .full (writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice src392 0x81 16) 0))) 15 (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)))) ∗
     ((((((((((((ptsTo (a0 + 584#64) .full u250 ∗
              ptsTo (a0 + 616#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x98 16) 0))) ∗
              ptsTo (a0 + 632#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xa8 16) 0))) ∗
              ptsTo (a0 + 648#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xb8 16) 0))) ∗
              ptsTo (a0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xe8 16) 0))) ∗
              ptsTo (a0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xf8 16) 0))) ∗
              ptsTo (a0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x108 16) 0))) ∗
              ptsTo (a0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice src392 0x178 8) 0))) ∗
              ptsTo (a0 + 880#64) .full u360m) ∗
              ptsTo (a0 + 888#64) .full (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice src392 0x69 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)))) ∗
              ptsTo (a0 + 1896#64) .full (leBytes64 tag)) ∗
              ptsTo (a0 + 1904#64) .full src392) ∗
              ptsToUninit (a0 + 2296#64) 16))) ⊢
      |==> (∃ₛ s250 s360 s770 : List (BitVec 8),
        ⌜s250.length = 0x108 ∧ s250.drop 0x20 = readSlice src392 0x98 0xe8 ∧
          s360.length = 0x30 ∧ s360.take 23 = readSlice src392 0x81 23 ∧
          readSlice s360 0x20 15 = readSlice src392 0x69 15 ∧ s770.length = 0x28⌝ ∗
        ptsTo (a0 + 584#64) .full s250 ∗ ptsTo (a0 + 856#64) .full s360 ∗
        ptsTo (a0 + 1896#64) .full s770 ∗ ptsToUninit (a0 + 1936#64) 376) := by
  rw [leBytes128_word128_readSlice16 src392 0x81 (by omega), leBytes64_word64_readSlice8 src392 0x90 (by omega),
    leBytes64_word64_readSlice8 src392 0x69 (by omega), leBytes64_word64_readSlice8 src392 0x70 (by omega)]
  obtain ⟨hlo_len, hlo_t23⟩ := ws_s360_lo_take23 u360lo src392 0x81 hlo (by omega)
  obtain ⟨hhi_len, hhi_t15⟩ := ws_s360_hi_take15 u360hi src392 0x69 hhi (by omega)
  set lo24 := writeSlice (writeSlice u360lo 0 (readSlice src392 0x81 16)) 15 (readSlice src392 0x90 8)
  set hi16 := writeSlice (writeSlice u360hi 0 (readSlice src392 0x69 8)) 7 (readSlice src392 0x70 8)
  ipm enter as [[[[[[[[[h664, h680], h744], h760], h776], h792], h808], h824], hlop], [[[[[[[[[[[[hu250p, h616], h632], h648], h696], h712], h728], h840], hmp], hhip], htag], hsrc], hg2296]]
  ipm have hall250 := combine [hu250p, h616, h632, h648, h664, h680, h696, h712, h728, h744, h760, h776, h792, h808, h824, h840]
  have h250m := v2_stage_merge_s250_L a0 u250 src392 0x98 hu250 (by omega)
  simp only [sepConj_assoc, Nat.reduceAdd] at h250m
  ipm have hs250p consuming [hall250] by h250m
  ipm have hs360p consuming [hlop, hmp, hhip] by (v2_stage_merge_s360 a0 lo24 u360m hi16 hlo_len hm hhi_len)
  have hs770_bupd := split_s770_enc392 (a0 - 8#64) tag src392 h392
  rw [show (a0 - 8#64) + 0x770#64 = a0 + 1896#64 from bv64_sub_add, show (a0 - 8#64) + 0x778#64 = a0 + 1904#64 from bv64_sub_add,
    show (a0 - 8#64) + 0x900#64 = a0 + 2296#64 from bv64_sub_add, show (a0 - 8#64) + 0x798#64 = a0 + 1936#64 from bv64_sub_add] at hs770_bupd
  ipm update [hs770p, hg1936] consuming [htag, hsrc, hg2296] by (hs770_bupd)
  ipm update intro; ipm goal exists (u250 ++ readSlice src392 0x98 0xe8); ipm goal exists (lo24 ++ u360m ++ hi16); ipm goal exists (leBytes64 tag ++ src392.take 32)
  ipm goal split left []
  · ipm goal pure
    refine ⟨by simp [hu250, readSlice_length (bs := src392) (off := 0x98) (len := 0xe8) (by omega)],
      by rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append],
      by simp [hlo_len, hm, hhi_len],
      by simp only [List.append_assoc]; rw [List.take_append_of_le_length (by omega)]; exact hlo_t23,
      by unfold readSlice; rw [List.drop_append_of_le_length (by simp [hlo_len, hm]),
           List.drop_eq_nil_of_le (by simp [hlo_len, hm]), List.nil_append]; exact hhi_t15,
      by simp [List.length_take, h392]⟩
  · ipm frame!

theorem merge_11x16_v2 (dst : BitVec 64) (bs : List (BitVec 8)) (h176 : bs.length = 176) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE (readSlice bs 0 16) 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 16 16) 0)) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 32 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 48 16) 0)) ∗
      ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 64 16) 0)) ∗
      ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 80 16) 0)) ∗
      ptsTo (dst + 96#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 96 16) 0)) ∗
      ptsTo (dst + 112#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 112 16) 0)) ∗
      ptsTo (dst + 128#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 128 16) 0)) ∗
      ptsTo (dst + 144#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 144 16) 0)) ∗
      ptsTo (dst + 160#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 160 16) 0))) ⊢
      ptsTo dst .full bs := by
  rw [leBytes128_word128_readSlice16 bs 0 (by omega), leBytes128_word128_readSlice16 bs 16 (by omega),
    leBytes128_word128_readSlice16 bs 32 (by omega), leBytes128_word128_readSlice16 bs 48 (by omega),
    leBytes128_word128_readSlice16 bs 64 (by omega), leBytes128_word128_readSlice16 bs 80 (by omega),
    leBytes128_word128_readSlice16 bs 96 (by omega), leBytes128_word128_readSlice16 bs 112 (by omega),
    leBytes128_word128_readSlice16 bs 128 (by omega), leBytes128_word128_readSlice16 bs 144 (by omega),
    leBytes128_word128_readSlice16 bs 160 (by omega)]
  have m16 (o n : Nat) (ho : o + 16 + n ≤ 176 := by decide) :
      (ptsTo (dst + BitVec.ofNat 64 o) .full (readSlice bs o 16) ∗
        ptsTo (dst + BitVec.ofNat 64 (o + 16)) .full (readSlice bs (o + 16) n)) =
        ptsTo (dst + BitVec.ofNat 64 o) .full (readSlice bs o (16 + n)) := by
    rw [merge_pts_off (base := dst) (o1 := o) (o2 := o + 16) (n1 := 16) (n2 := n) _ _
      (readSlice_length (by omega)) (readSlice_length (by omega)) (by omega) (by omega),
      readSlice_adj_append bs o 16 n (by omega)]
  apply Entails.of_eq
  rw [m16 144 16, m16 128 32, m16 112 48, m16 96 64, m16 80 80, m16 64 96, m16 48 112, m16 32 128, m16 16 144]
  have h0 := m16 0 160; simp only [BitVec.add_zero] at h0; rw [h0]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h176)]

theorem split_1400_copy_v2 (a0 : BitVec 64) (uBs : List (BitVec 8)) (ekW0 : BitVec 64)
    (ekTail48 : List (BitVec 8)) (huBs : uBs.length = 104) (hek48 : ekTail48.length = 48) :
    let pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
    (ptsTo (a0 + 1400#64) .full (readSlice pbBs 0 16) ∗
      ptsTo (a0 + 1416#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x10 16) 0)) ∗
      ptsTo (a0 + 1432#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x20 16) 0)) ∗
      ptsTo (a0 + 1448#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x30 16) 0)) ∗
      ptsTo (a0 + 1464#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x40 16) 0)) ∗
      ptsTo (a0 + 1480#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x50 16) 0)) ∗
      ptsTo (a0 + 1496#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x60 16) 0)) ∗
      ptsTo (a0 + 1512#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x70 16) 0)) ∗
      ptsTo (a0 + 1528#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x80 16) 0)) ∗
      ptsTo (a0 + 1544#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x90 16) 0))) ⊢
      |==> (ptsToUninit (a0 + 1400#64) 104 ∗ ptsTo (a0 + 1504#64) .full (leBytes64 ekW0) ∗
        ptsTo (a0 + 1512#64) .full ekTail48) := by
  intro pbBs
  have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
  rw [leBytes128_word128_readSlice16 pbBs 0x10 (by omega), leBytes128_word128_readSlice16 pbBs 0x20 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x30 (by omega), leBytes128_word128_readSlice16 pbBs 0x40 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x50 (by omega), leBytes128_word128_readSlice16 pbBs 0x60 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x70 (by omega), leBytes128_word128_readSlice16 pbBs 0x80 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x90 (by omega)]
  have h60 : readSlice pbBs 0x60 16 = readSlice uBs 0x60 8 ++ leBytes64 ekW0 := by
    have h60a : (uBs.drop 0x60).length = 8 := by simp [huBs]
    have hle8 : (leBytes64 ekW0).length = 8 := leBytes64_length ekW0
    unfold readSlice; dsimp only [pbBs]
    rw [List.drop_append_of_le_length (by omega), ← List.append_assoc,
      List.take_append_of_le_length (by simp [h60a, hle8]), List.take_append, h60a, show 16 - 8 = 8 by decide,
      List.take_of_length_le (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have h70 : readSlice pbBs 0x70 16 ++ readSlice pbBs 0x80 16 ++ readSlice pbBs 0x90 16 = ekTail48 := by
    rw [readSlice_adj_append pbBs 0x70 16 16 (by omega), readSlice_adj_append pbBs 0x70 32 16 (by omega)]
    unfold readSlice; dsimp only [pbBs]
    rw [List.drop_append, huBs, List.drop_eq_nil_of_le (by omega), List.nil_append, show 0x70 - 104 = 8 by decide,
      List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append, leBytes64_length, Nat.sub_self,
      List.drop_zero, List.take_of_length_le (Nat.le_of_eq hek48)]
  ipm enter as [h0, [h1, [h2, [h3, [h4, [h5, [h6, [h7, [h8, h9]]]]]]]]]
  have hr60 : ptsTo (a0 + 1496#64) .full (readSlice pbBs 0x60 16) =
      (ptsTo (a0 + 1496#64) .full (readSlice uBs 0x60 8) ∗ ptsTo (a0 + 1504#64) .full (leBytes64 ekW0)) := by
    rw [h60, ptsTo_append (by simp [readSlice_length (bs := uBs) (off := 0x60) (len := 8) (by omega)]),
      readSlice_length (bs := uBs) (off := 0x60) (len := 8) (by rw [huBs]), show (a0 + 1496#64) + 8#64 = a0 + 1504#64 from bv64_add_add]
  rw [hr60]; ipm have [h6a, h6b] from hyp h6
  ipm update u0 consuming [h0] by (by simpa [readSlice_length (bs := pbBs) (off := 0) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1400#64) (readSlice pbBs 0 16))
  ipm update u1 consuming [h1] by (by simpa [readSlice_length (bs := pbBs) (off := 0x10) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1416#64) (readSlice pbBs 0x10 16))
  ipm update u2 consuming [h2] by (by simpa [readSlice_length (bs := pbBs) (off := 0x20) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1432#64) (readSlice pbBs 0x20 16))
  ipm update u3 consuming [h3] by (by simpa [readSlice_length (bs := pbBs) (off := 0x30) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1448#64) (readSlice pbBs 0x30 16))
  ipm update u4 consuming [h4] by (by simpa [readSlice_length (bs := pbBs) (off := 0x40) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1464#64) (readSlice pbBs 0x40 16))
  ipm update u5 consuming [h5] by (by simpa [readSlice_length (bs := pbBs) (off := 0x50) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1480#64) (readSlice pbBs 0x50 16))
  ipm update u6 consuming [h6a] by (by simpa [readSlice_length (bs := uBs) (off := 0x60) (len := 8) (by omega)] using ptsTo_uninit_of_full (a0 + 1496#64) (readSlice uBs 0x60 8))
  ipm update intro
  have hmU := Entails.of_eq (ptsToUninit_eq_list a0 1400 [16, 16, 16, 16, 16, 16, 8] (by decide)).symm
  v2_unfold_list hmU; ipm have huAll consuming [u0, u1, u2, u3, u4, u5, u6] by (hmU)
  ipm have h78 := combine [h7, h8]
  rw [merge_pts_off (base := a0) (o1 := 1512) (o2 := 1528) (n1 := 16) (n2 := 16) _ _
    (readSlice_length (by omega)) (readSlice_length (by omega))]
  ipm have hTail := combine [h78, h9]
  rw [merge_pts_off (base := a0) (o1 := 1512) (o2 := 1544) (n1 := 32) (n2 := 16) _ _
    (by simp [readSlice_length (by omega : 0x70 + 16 ≤ pbBs.length), readSlice_length (by omega : 0x80 + 16 ≤ pbBs.length)])
    (readSlice_length (by omega)), h70]
  ipm frame!

private theorem readSlice1_zext_trunc8 (bs : List (BitVec 8)) (o : Nat) (ho : o < bs.length) :
    [(BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs o 1).headD 0#8))).truncate 8] = readSlice bs o 1 := by
  have ht : (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs o 1).headD 0#8))).truncate 8 =
      (readSlice bs o 1).headD 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  rw [ht]; unfold readSlice; cases hd : bs.drop o with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons _ _ => rfl

theorem v2_sretBytes010_190_of_enc392 (rb : MachineRegs) (enc392 s250 s360 : List (BitVec 8))
    (henc392_len : enc392.length = 392)
    (hs250_drop : s250.drop 32 = readSlice enc392 152 232)
    (hr23 : s360.take 23 = readSlice enc392 129 23)
    (hr15 : readSlice s360 32 15 = readSlice enc392 105 15)
    (hx9 : leBytes64 rb.x9 = readSlice enc392 0 8)
    (hx12 : rb.x12 = word64OfBytesLE (readSlice enc392 8 8) 0)
    (hx30 : rb.x30 = word64OfBytesLE (readSlice enc392 16 8) 0)
    (hx16 : rb.x16 = word64OfBytesLE (readSlice enc392 24 8) 0)
    (hx7 : rb.x7 = word64OfBytesLE (readSlice enc392 32 8) 0)
    (hx13 : rb.x13 = word64OfBytesLE (readSlice enc392 40 8) 0)
    (hx15 : rb.x15 = word64OfBytesLE (readSlice enc392 48 8) 0)
    (hx1 : rb.x1 = word64OfBytesLE (readSlice enc392 56 8) 0)
    (hx0 : rb.x0 = word64OfBytesLE (readSlice enc392 64 8) 0)
    (hx3 : rb.x3 = word64OfBytesLE (readSlice enc392 72 8) 0)
    (hx6 : rb.x6 = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 80 1).headD 0#8)))
    (hx28 : (leBytes64 rb.x28).take 7 = readSlice enc392 81 7)
    (hv3 : rb.simd.v3 = word128OfBytesLE (readSlice enc392 88 16) 0)
    (hx21 : rb.x21 = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 104 1).headD 0#8)))
    (hx4 : rb.x4 = word64OfBytesLE (readSlice enc392 120 8) 0)
    (hx5 : rb.x5 = word64OfBytesLE (readSlice enc392 384 8) 0) :
    sretBytes010_190 rb (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 128 1).headD 0#8)))
      s250 s360 ++ leBytes64 rb.x5 = enc392 := by
  dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
  rw [hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3, hx6, hx28, hv3, hx21, hx4, hx5]
  have hw8 : ∀ o, o + 8 ≤ 392 → leBytes64 (word64OfBytesLE (readSlice enc392 o 8) 0) = readSlice enc392 o 8 :=
    fun o ho => leBytes64_word64_readSlice8 enc392 o (by omega)
  rw [hw8 8 (by decide), hw8 16 (by decide), hw8 24 (by decide), hw8 32 (by decide),
    hw8 40 (by decide), hw8 48 (by decide), hw8 56 (by decide), hw8 64 (by decide), hw8 72 (by decide),
    readSlice1_zext_trunc8 enc392 80 (by omega), leBytes128_word128_readSlice16 enc392 88 (by omega),
    readSlice1_zext_trunc8 enc392 104 (by omega), hr15, hw8 120 (by decide),
    v2_leBytes32_getD0_readSlice1 enc392 128 (by omega), hr23, hs250_drop, hw8 384 (by decide)]
  simp only [List.append_assoc]
  have cat (o m n : Nat) (ho : o + m + n ≤ 392 := by decide) :
      readSlice enc392 o m ++ readSlice enc392 (o + m) n = readSlice enc392 o (m + n) :=
    readSlice_adj_append enc392 o m n (by omega)
  rw [cat 152 232 8, cat 129 23 240, cat 128 1 263, cat 120 8 264, cat 105 15 272, cat 104 1 287,
    cat 88 16 288, cat 81 7 304, cat 80 1 311, cat 72 8 312, cat 64 8 320, cat 56 8 328,
    cat 48 8 336, cat 40 8 344, cat 32 8 352, cat 24 8 360, cat 16 8 368, cat 8 8 376, cat 0 8 384]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq henc392_len)]

theorem v2_sretBytes008_190_of_enc392 (rb : MachineRegs) (enc392 s250 s360 : List (BitVec 8))
    (henc392_len : enc392.length = 392)
    (hs250_drop : s250.drop 32 = readSlice enc392 160 232)
    (hs360_lo : s360.take 23 = readSlice enc392 137 23)
    (hs360_hi : readSlice s360 32 15 = readSlice enc392 113 15)
    (hx18 : rb.x18 = word64OfBytesLE (readSlice enc392 0 8) 0)
    (hx9 : rb.x9 = word64OfBytesLE (readSlice enc392 8 8) 0)
    (hx12 : rb.x12 = word64OfBytesLE (readSlice enc392 16 8) 0)
    (hx30 : rb.x30 = word64OfBytesLE (readSlice enc392 24 8) 0)
    (hx16 : rb.x16 = word64OfBytesLE (readSlice enc392 32 8) 0)
    (hx7 : rb.x7 = word64OfBytesLE (readSlice enc392 40 8) 0)
    (hx13 : rb.x13 = word64OfBytesLE (readSlice enc392 48 8) 0)
    (hx15 : rb.x15 = word64OfBytesLE (readSlice enc392 56 8) 0)
    (hx1 : rb.x1 = word64OfBytesLE (readSlice enc392 64 8) 0)
    (hx0 : rb.x0 = word64OfBytesLE (readSlice enc392 72 8) 0)
    (hx3 : rb.x3 = word64OfBytesLE (readSlice enc392 80 8) 0)
    (hx6 : rb.x6 = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 88 1).headD 0#8)))
    (hx28 : (leBytes64 rb.x28).take 7 = readSlice enc392 89 7)
    (hv3 : rb.simd.v3 = word128OfBytesLE (readSlice enc392 96 16) 0)
    (hx21 : rb.x21 = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 112 1).headD 0#8)))
    (hx4 : rb.x4 = word64OfBytesLE (readSlice enc392 128 8) 0) :
    leBytes64 rb.x18 ++
      sretBytes010_190 rb (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 136 1).headD 0#8)))
        s250 s360 = enc392 := by
  dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
  rw [hx18, hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3, hx6, hx28, hv3, hx21, hx4]
  have hw8 : ∀ o, o + 8 ≤ 392 → leBytes64 (word64OfBytesLE (readSlice enc392 o 8) 0) = readSlice enc392 o 8 :=
    fun o ho => leBytes64_word64_readSlice8 enc392 o (by omega)
  rw [hw8 0 (by decide), hw8 8 (by decide), hw8 16 (by decide), hw8 24 (by decide),
    hw8 32 (by decide), hw8 40 (by decide), hw8 48 (by decide), hw8 56 (by decide),
    hw8 64 (by decide), hw8 72 (by decide), hw8 80 (by decide),
    readSlice1_zext_trunc8 enc392 88 (by omega), leBytes128_word128_readSlice16 enc392 96 (by omega),
    readSlice1_zext_trunc8 enc392 112 (by omega), hs360_hi, hw8 128 (by decide),
    v2_leBytes32_getD0_readSlice1 enc392 136 (by omega), hs360_lo, hs250_drop]
  simp only [← List.append_assoc]
  have cat (a n m : Nat) (ho : a + n + m ≤ 392 := by decide) :
      readSlice enc392 a n ++ readSlice enc392 (a + n) m = readSlice enc392 a (n + m) :=
    readSlice_adj_append enc392 a n m (by omega)
  rw [cat 0 8 8, cat 0 16 8, cat 0 24 8, cat 0 32 8, cat 0 40 8, cat 0 48 8, cat 0 56 8,
    cat 0 64 8, cat 0 72 8, cat 0 80 8, cat 0 88 1, cat 0 89 7, cat 0 96 16, cat 0 112 1,
    cat 0 113 15, cat 0 128 8, cat 0 136 1, cat 0 137 23, cat 0 160 232]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq henc392_len)]

theorem unpack_spqrErr_3u64_v2 (errPtr : BitVec 64) (err : Error) :
    SpqrErrorOwn errPtr .full err ⊢
      ∃ₛ w0 w1 w2 : BitVec 64,
        ptsTo errPtr .full (leBytes64 w0) ∗ ptsTo (errPtr + 8#64) .full (leBytes64 w1) ∗
        ptsTo (errPtr + 16#64) .full (leBytes64 w2) ∗ SpqrErrWitness w0 w1 w2 err := by
  dsimp only [SpqrErrorOwn]; ipm enter as ⟨pure bs24, pure hbsP, hbs, hextra⟩
  obtain ⟨_, hbsM⟩ := hbsP; have hlen : bs24.length = 24 := hbsM.1
  set w0 := word64OfBytesLE (readSlice bs24 0 8) 0
  set w1 := word64OfBytesLE (readSlice bs24 8 8) 0
  set w2 := word64OfBytesLE (readSlice bs24 16 8) 0
  have heq24 : leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2) = bs24 := by
    dsimp only [w0, w1, w2]
    rw [leBytes64_word64_readSlice8 bs24 0 (by omega), leBytes64_word64_readSlice8 bs24 8 (by omega),
      leBytes64_word64_readSlice8 bs24 16 (by omega), ← List.append_assoc,
      readSlice_adj_append bs24 0 8 8 (by omega), readSlice_adj_append bs24 0 16 8 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hlen)]
  have hsp : ptsTo errPtr .full bs24 =
      (ptsTo errPtr .full (leBytes64 w0) ∗ ptsTo (errPtr + 8#64) .full (leBytes64 w1) ∗
        ptsTo (errPtr + 16#64) .full (leBytes64 w2)) := by
    rw [← heq24, ptsTo_append (by simp), leBytes64_length, ptsTo_append (by simp), leBytes64_length,
      show (errPtr + 8#64) + 8#64 = errPtr + 16#64 from bv64_add_add]
  rw [hsp]; ipm have [h0, [h1, h2]] from hyp hbs
  ipm goal exists w0; ipm goal exists w1; ipm goal exists w2
  ipm goal split left [h0]; · ipm goal exact h0
  ipm goal split left [h1]; · ipm goal exact h1
  ipm goal split left [h2]; · ipm goal exact h2
  dsimp only [SpqrErrWitness]; rw [heq24]
  ipm goal split left []; · ipm goal pure; exact hbsM
  cases err <;> dsimp only <;> ipm goal exact hextra

theorem ptsTo_merge_eq {base : BitVec 64} {n1 n2 : Nat} (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = n1) (h2 : bs2.length = n2) (hb : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo base .full bs1 ∗ ptsTo (base + BitVec.ofNat 64 n1) .full bs2) =
      ptsTo base .full (bs1 ++ bs2) := by
  symm; rw [ptsTo_append (by rw [h1, h2]; exact hb), h1]

theorem pack_enc56_copy_v2 (dst capW : BitVec 64) (u24 src48 : List (BitVec 8))
    (hu24 : u24.length = 24) (h48 : src48.length = 48) :
    (ptsTo dst .full (leBytes64 capW) ∗
      ptsTo (dst + 8#64) .full (writeSlice (writeSlice (writeSlice u24 0 [(readSlice src48 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice src48 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0))) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice src48 24 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes64 (word64OfBytesLE (readSlice src48 40 8) 0))) ⊢
      ptsToU64 dst .full capW ∗ ptsTo (dst + 8#64) .full src48 := by
  rw [headD_readSlice1_eq_trunc8 src48 (by omega), copy24_b1_q16_u8 u24 src48 hu24 (by omega),
    leBytes128_word128_readSlice16 src48 24 (by omega), leBytes64_word64_readSlice8 src48 40 (by omega)]
  have hcat : src48.take 24 ++ readSlice src48 24 24 = src48 := by
    unfold readSlice; rw [show (src48.drop 24).take 24 = src48.drop 24 from List.take_of_length_le (by simp [h48]),
      List.take_append_drop]
  ipm enter as [h0, [h1, [h2, h3]]]; ipm have h23 := combine [h2, h3]
  rw [merge_pts_off (base := dst) (o1 := 32) (o2 := 48) (n1 := 16) (n2 := 8) _ _
    (readSlice_length (by omega)) (readSlice_length (by omega)), readSlice_adj_append src48 24 16 8 (by omega)]
  ipm have h123 := combine [h1, h23]
  rw [merge_pts_off (base := dst) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 24) _ _
    (by simp [h48]) (readSlice_length (by omega)), hcat]
  dsimp only [ptsToU64]; ipm frame!

private theorem pack_dec40_copy_v2 (dst capW : BitVec 64) (u24 src32 : List (BitVec 8))
    (hu24 : u24.length = 24) (h32 : src32.length = 32) :
    (ptsTo dst .full (leBytes64 capW) ∗
      ptsTo (dst + 8#64) .full (writeSlice (writeSlice (writeSlice u24 0 [(readSlice src32 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice src32 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice src32 16 8) 0))) ∗
      ptsTo (dst + 32#64) .full (leBytes64 (word64OfBytesLE (readSlice src32 24 8) 0))) ⊢
      ptsToU64 dst .full capW ∗ ptsTo (dst + 8#64) .full src32 := by
  rw [headD_readSlice1_eq_trunc8 src32 (by omega), copy24_b1_q16_u8 u24 src32 hu24 (by omega),
    leBytes64_word64_readSlice8 src32 24 (by omega)]
  have hcat : src32.take 24 ++ readSlice src32 24 8 = src32 := by
    unfold readSlice; rw [show (src32.drop 24).take 8 = src32.drop 24 from List.take_of_length_le (by simp [h32]),
      List.take_append_drop]
  ipm enter as [h0, [h1, h2]]; ipm have h12 := combine [h1, h2]
  rw [merge_pts_off (base := dst) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 8) _ _
    (by simp [h32]) (readSlice_length (by omega)), hcat]
  dsimp only [ptsToU64]; ipm frame!

structure EkSentUcParts {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (uc : EkSentCt1Received (spqrAuthApi F)) where
  (capRk : Nat) (bufRk : BitVec 64) (capMk : Nat) (bufMk : BitVec 64)
  (capDk : Nat) (bufDk : BitVec 64) (capCt1 : Nat) (bufCt1 : BitVec 64)
  (rk_le : uc.auth.rootKey.length ≤ capRk) (rk63 : capRk < 2 ^ 63) (rk_ne : bufRk ≠ 0#64) (rk_bnd : bufRk.toNat + capRk ≤ 2 ^ 64)
  (mk_le : uc.auth.macKey.length ≤ capMk) (mk63 : capMk < 2 ^ 63) (mk_ne : bufMk ≠ 0#64) (mk_bnd : bufMk.toNat + capMk ≤ 2 ^ 64)
  (dk_le : uc.dk.length ≤ capDk) (dk63 : capDk < 2 ^ 63) (dk_ne : bufDk ≠ 0#64) (dk_bnd : bufDk.toNat + capDk ≤ 2 ^ 64)
  (ct_le : uc.ct1.length ≤ capCt1) (ct63 : capCt1 < 2 ^ 63) (ct_ne : bufCt1 ≠ 0#64) (ct_bnd : bufCt1.toNat + capCt1 ≤ 2 ^ 64)

@[expose] def EkSentUcParts.liveHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : EkSentCt1Received (spqrAuthApi F)} (up : EkSentUcParts m uc) : SepProp :=
  (if up.capRk = 0 then emp else ptsTo up.bufRk .full uc.auth.rootKey ∗ ptsToUninit (up.bufRk + BitVec.ofNat 64 uc.auth.rootKey.length) (up.capRk - uc.auth.rootKey.length) ∗ m.Block up.bufRk up.capRk) ∗
  (if up.capMk = 0 then emp else ptsTo up.bufMk .full uc.auth.macKey ∗ ptsToUninit (up.bufMk + BitVec.ofNat 64 uc.auth.macKey.length) (up.capMk - uc.auth.macKey.length) ∗ m.Block up.bufMk up.capMk) ∗
  (if up.capDk = 0 then emp else ptsTo up.bufDk .full uc.dk ∗ ptsToUninit (up.bufDk + BitVec.ofNat 64 uc.dk.length) (up.capDk - uc.dk.length) ∗ m.Block up.bufDk up.capDk) ∗
  (if up.capCt1 = 0 then emp else ptsTo up.bufCt1 .full uc.ct1 ∗ ptsToUninit (up.bufCt1 + BitVec.ofNat 64 uc.ct1.length) (up.capCt1 - uc.ct1.length) ∗ m.Block up.bufCt1 up.capCt1)

@[expose] def EkSentUcParts.dropHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : EkSentCt1Received (spqrAuthApi F)} (up : EkSentUcParts m uc) : SepProp :=
  (if up.capRk = 0 then emp else ptsToUninit up.bufRk up.capRk ∗ m.Block up.bufRk up.capRk) ∗
  (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
  (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
  (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)

theorem EkSentUcParts.reclaimHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : EkSentCt1Received (spqrAuthApi F)} (up : EkSentUcParts m uc) :
    up.liveHeaps ⊢ |==> up.dropHeaps :=
  bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufRk uc.auth.rootKey up.capRk up.rk_le (by have := up.rk63; omega))
    (bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufMk uc.auth.macKey up.capMk up.mk_le (by have := up.mk63; omega))
      (bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufDk uc.dk up.capDk up.dk_le (by have := up.dk63; omega))
        (StatesFromPbUtil.reclaim_ite_buf m up.bufCt1 uc.ct1 up.capCt1 up.ct_le (by have := up.ct63; omega))))

theorem unpack_ekSentUcOwn_v2 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (src : BitVec 64) (uc : EkSentCt1Received (spqrAuthApi F)) :
    StatesDefs.UnchunkedEkSentCt1ReceivedOwn m.Block src .full uc ⊢
      ∃ₛ up : EkSentUcParts m uc,
        ptsTo src .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
        ptsTo (src + 0x08#64) .full (leBytes64 up.bufRk) ∗
        ptsTo (src + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
        ptsTo (src + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
        ptsTo (src + 0x20#64) .full (leBytes64 up.bufMk) ∗
        ptsTo (src + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
        ptsTo (src + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 up.capDk)) ∗
        ptsTo (src + 0x38#64) .full (leBytes64 up.bufDk) ∗
        ptsTo (src + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 uc.dk.length)) ∗
        ptsTo (src + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1)) ∗
        ptsTo (src + 0x50#64) .full (leBytes64 up.bufCt1) ∗
        ptsTo (src + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
        ptsTo (src + 0x60#64) .full (leBytes64 uc.epoch) ∗ up.liveHeaps := by
  dsimp only [StatesDefs.UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn, SpqrByteVecOwn, ptsToU64]
  ipm enter as [pure _h1, [[pure _h2, [hrk, hmk]], [hdk, [hct, hep]]]]
  ipm have ⟨pure cR, pure bR, pure hRP, hcR, hbR, hlR, hRB⟩ from hyp hrk
  ipm have ⟨pure cM, pure bM, pure hMP, hcM, hbM, hlM, hMB⟩ from hyp hmk
  ipm have ⟨pure cD, pure bD, pure hDP, hcD, hbD, hlD, hDB⟩ from hyp hdk
  ipm have ⟨pure cC, pure bC, pure hCP, hcC, hbC, hlC, hCB⟩ from hyp hct
  obtain ⟨_, hRl, hR63, hRn, hRb⟩ := hRP; obtain ⟨_, hMl, hM63, hMn, hMb⟩ := hMP
  obtain ⟨_, hDl, hD63, hDn, hDb⟩ := hDP; obtain ⟨_, hCl, hC63, hCn, hCb⟩ := hCP
  ipm goal exists (⟨cR, bR, cM, bM, cD, bD, cC, bC, hRl, hR63, hRn, hRb, hMl, hM63, hMn, hMb,
    hDl, hD63, hDn, hDb, hCl, hC63, hCn, hCb⟩ : EkSentUcParts m uc)
  dsimp only [EkSentUcParts.liveHeaps]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  ipm frame!

structure Ct1SentUcParts {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (uc : Ct1Sent (spqrAuthApi F)) where
  (capRk : Nat) (bufRk : BitVec 64) (capMk : Nat) (bufMk : BitVec 64)
  (capHdr : Nat) (bufHdr : BitVec 64) (capEs : Nat) (bufEs : BitVec 64)
  (capCt1 : Nat) (bufCt1 : BitVec 64)
  (rk_le : uc.auth.rootKey.length ≤ capRk) (rk63 : capRk < 2 ^ 63) (rk_ne : bufRk ≠ 0#64) (rk_bnd : bufRk.toNat + capRk ≤ 2 ^ 64)
  (mk_le : uc.auth.macKey.length ≤ capMk) (mk63 : capMk < 2 ^ 63) (mk_ne : bufMk ≠ 0#64) (mk_bnd : bufMk.toNat + capMk ≤ 2 ^ 64)
  (hdr_le : uc.hdr.length ≤ capHdr) (hdr63 : capHdr < 2 ^ 63) (hdr_ne : bufHdr ≠ 0#64) (hdr_bnd : bufHdr.toNat + capHdr ≤ 2 ^ 64)
  (es_le : uc.es.length ≤ capEs) (es63 : capEs < 2 ^ 63) (es_ne : bufEs ≠ 0#64) (es_bnd : bufEs.toNat + capEs ≤ 2 ^ 64)
  (ct_le : uc.ct1.length ≤ capCt1) (ct63 : capCt1 < 2 ^ 63) (ct_ne : bufCt1 ≠ 0#64) (ct_bnd : bufCt1.toNat + capCt1 ≤ 2 ^ 64)

@[expose] def Ct1SentUcParts.liveHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : Ct1Sent (spqrAuthApi F)} (up : Ct1SentUcParts m uc) : SepProp :=
  (if up.capRk = 0 then emp else ptsTo up.bufRk .full uc.auth.rootKey ∗ ptsToUninit (up.bufRk + BitVec.ofNat 64 uc.auth.rootKey.length) (up.capRk - uc.auth.rootKey.length) ∗ m.Block up.bufRk up.capRk) ∗
  (if up.capMk = 0 then emp else ptsTo up.bufMk .full uc.auth.macKey ∗ ptsToUninit (up.bufMk + BitVec.ofNat 64 uc.auth.macKey.length) (up.capMk - uc.auth.macKey.length) ∗ m.Block up.bufMk up.capMk) ∗
  (if up.capHdr = 0 then emp else ptsTo up.bufHdr .full uc.hdr ∗ ptsToUninit (up.bufHdr + BitVec.ofNat 64 uc.hdr.length) (up.capHdr - uc.hdr.length) ∗ m.Block up.bufHdr up.capHdr) ∗
  (if up.capEs = 0 then emp else ptsTo up.bufEs .full uc.es ∗ ptsToUninit (up.bufEs + BitVec.ofNat 64 uc.es.length) (up.capEs - uc.es.length) ∗ m.Block up.bufEs up.capEs) ∗
  (if up.capCt1 = 0 then emp else ptsTo up.bufCt1 .full uc.ct1 ∗ ptsToUninit (up.bufCt1 + BitVec.ofNat 64 uc.ct1.length) (up.capCt1 - uc.ct1.length) ∗ m.Block up.bufCt1 up.capCt1)

@[expose] def Ct1SentUcParts.dropHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : Ct1Sent (spqrAuthApi F)} (up : Ct1SentUcParts m uc) : SepProp :=
  (if up.capRk = 0 then emp else ptsToUninit up.bufRk up.capRk ∗ m.Block up.bufRk up.capRk) ∗
  (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
  (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
  (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
  (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)

theorem Ct1SentUcParts.reclaimHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : Ct1Sent (spqrAuthApi F)} (up : Ct1SentUcParts m uc) :
    up.liveHeaps ⊢ |==> up.dropHeaps :=
  bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufRk uc.auth.rootKey up.capRk up.rk_le (by have := up.rk63; omega))
    (bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufMk uc.auth.macKey up.capMk up.mk_le (by have := up.mk63; omega))
      (bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufHdr uc.hdr up.capHdr up.hdr_le (by have := up.hdr63; omega))
        (bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufEs uc.es up.capEs up.es_le (by have := up.es63; omega))
          (StatesFromPbUtil.reclaim_ite_buf m up.bufCt1 uc.ct1 up.capCt1 up.ct_le (by have := up.ct63; omega)))))

theorem unpack_ct1SentUcOwn_v2 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (src : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) :
    UnchunkedCt1SentOwn m.Block src .full uc ⊢
      ∃ₛ up : Ct1SentUcParts m uc,
        ptsTo src .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
        ptsTo (src + 0x08#64) .full (leBytes64 up.bufRk) ∗
        ptsTo (src + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
        ptsTo (src + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
        ptsTo (src + 0x20#64) .full (leBytes64 up.bufMk) ∗
        ptsTo (src + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
        ptsTo (src + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
        ptsTo (src + 0x38#64) .full (leBytes64 up.bufHdr) ∗
        ptsTo (src + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 uc.hdr.length)) ∗
        ptsTo (src + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
        ptsTo (src + 0x50#64) .full (leBytes64 up.bufEs) ∗
        ptsTo (src + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
        ptsTo (src + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1)) ∗
        ptsTo (src + 0x68#64) .full (leBytes64 up.bufCt1) ∗
        ptsTo (src + 0x70#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
        ptsTo (src + 0x78#64) .full (leBytes64 uc.epoch) ∗ up.liveHeaps := by
  dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn, SpqrByteVecOwn, ptsToU64]
  ipm enter as [pure _h1, [[pure _h2, [hrk, hmk]], [hhdr, [hes, [hct, hep]]]]]
  ipm have ⟨pure cR, pure bR, pure hRP, hcR, hbR, hlR, hRB⟩ from hyp hrk
  ipm have ⟨pure cM, pure bM, pure hMP, hcM, hbM, hlM, hMB⟩ from hyp hmk
  ipm have ⟨pure cH, pure bH, pure hHP, hcH, hbH, hlH, hHB⟩ from hyp hhdr
  ipm have ⟨pure cE, pure bE, pure hEP, hcE, hbE, hlE, hEB⟩ from hyp hes
  ipm have ⟨pure cC, pure bC, pure hCP, hcC, hbC, hlC, hCB⟩ from hyp hct
  obtain ⟨_, hRl, hR63, hRn, hRb⟩ := hRP; obtain ⟨_, hMl, hM63, hMn, hMb⟩ := hMP
  obtain ⟨_, hHl, hH63, hHn, hHb⟩ := hHP; obtain ⟨_, hEl, hE63, hEn, hEb⟩ := hEP
  obtain ⟨_, hCl, hC63, hCn, hCb⟩ := hCP
  ipm goal exists (⟨cR, bR, cM, bM, cH, bH, cE, bE, cC, bC, hRl, hR63, hRn, hRb, hMl, hM63, hMn, hMb,
    hHl, hH63, hHn, hHb, hEl, hE63, hEn, hEb, hCl, hC63, hCn, hCb⟩ : Ct1SentUcParts m uc)
  dsimp only [Ct1SentUcParts.liveHeaps]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  ipm frame!

abbrev IteNestedBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (pts : List (List (BitVec 8))) (cap : Nat) : SepProp :=
  NestedVecHeap m.Block pts cap bufPtr

theorem unpack_optDecHeap_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (d : PolynomialDecoder) (dCap : BitVec 64) (src32 : List (BitVec 8)) :
    OptDecHeap m.Block (some d) dCap src32 ⊢
      ∃ₛ capD : Nat, ∃ₛ bufD : BitVec 64,
        ⌜capD < 2 ^ 59 ∧ d.pts.length ≤ capD ∧ bufD ≠ 0#64 ∧ dCap = BitVec.ofNat 64 capD ∧
          word64OfBytesLE (readSlice src32 0 8) 0 = bufD ∧
          word64OfBytesLE (readSlice src32 8 8) 0 = BitVec.ofNat 64 d.pts.length ∧
          readSlice src32 16 4 = leBytes32 d.ptsNeeded ∧
          src32.take 25 = leBytes64 bufD ++ leBytes64 (BitVec.ofNat 64 d.pts.length) ++
            leBytes32 d.ptsNeeded ++ leBytes32 d.polys ++ [if d.isComplete then 1#8 else 0#8]⌝ ∗
        IteNestedBuf m bufD d.pts capD := by
  dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
  ipm enter as ⟨pure capD, pure hcapD, pure bufD, pure hbufD, hnest⟩
  rcases hcapD with ⟨_hc63, rfl⟩; rcases hbufD with ⟨_, htake25⟩
  dsimp only [NestedVecHeap]; ipm have [pure hnp, hnestBody] from hyp hnest
  rcases hnp with ⟨hleD, hc24, hneD, halD, hbndD⟩
  have h25 : ∀ o n, o + n ≤ 25 → readSlice src32 o n = readSlice (src32.take 25) o n := fun o n ho => by
    unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hd0 : word64OfBytesLE (readSlice src32 0 8) 0 = bufD := by
    rw [h25 0 8 (by decide), htake25]; simp only [List.append_assoc]; exact word64_readSlice_0_leBytes64 _ _
  have hd8 : word64OfBytesLE (readSlice src32 8 8) 0 = BitVec.ofNat 64 d.pts.length := by
    rw [h25 8 8 (by decide), htake25]; simp only [List.append_assoc]
    rw [← List.append_assoc (leBytes64 bufD)]; exact word64_readSlice_8_leBytes64 _ _ _
  have hd16 : readSlice src32 16 4 = leBytes32 d.ptsNeeded := by
    rw [h25 16 4 (by decide), htake25]; unfold readSlice; simp only [List.append_assoc]
    rw [List.drop_append, List.drop_of_length_le (by simp), leBytes64_length, show 16 - 8 = 8 from rfl,
      List.nil_append, List.drop_append, List.drop_of_length_le (by simp), leBytes64_length, Nat.sub_self,
      List.nil_append, List.drop_zero, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  ipm goal exists capD; ipm goal exists bufD; ipm goal split left []
  · ipm goal pure; exact ⟨by omega, hleD, hneD, rfl, hd0, hd8, hd16, htake25⟩
  · dsimp only [IteNestedBuf, NestedVecHeap]; ipm goal split left []; · ipm goal pure; exact ⟨hleD, hc24, hneD, halD, hbndD⟩
    ipm goal exact hnestBody

theorem v2_unpack_byteVec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (addr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn m.Block addr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ ptr : BitVec 64, ⌜VecProps ptr bs cap⌝ ∗
        ptsToU64 addr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (addr + 8#64) .full ptr ∗
        ptsToU64 (addr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ IteBuf m ptr bs cap := by
  dsimp only [SpqrByteVecOwn, IteBuf]
  ipm enter as ⟨pure cap, pure ptr, pure hp, hcap, hptr, hlen, hbuf⟩
  rcases hp with ⟨_, hle, hc63, hne, hbnd⟩
  ipm goal exists cap; ipm goal exists ptr; ipm goal split left []; · ipm goal pure; exact ⟨hle, hc63, hne, hbnd⟩
  ipm frame!

theorem unpack_polyDecFromPb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderFromPbOutOwn m.Block ptr (.ok dec) ⊢
      ∃ₛ cap0 : Nat, ∃ₛ mid376 : List (BitVec 8), ∃ₛ wDone : BitVec 64,
        ⌜cap0 < 2 ^ 63 ∧ mid376.length = 376 ∧ wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗ ptsTo (ptr + 8#64) .full mid376 ∗
        ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU64 (ptr + 0x188#64) .full wDone ∗ PolyDecCoreHeap m.Block dec cap0 mid376 := by
  dsimp only [PolyDecoderFromPbOutOwn]; ipm enter as hdec
  ipm have ⟨pure cap0, pure mid376, pure pad7, pure hp, hcap, hmid, hpts, hdone, hpad, hcore⟩ consuming [hdec] by (unpack_polyDecoderOwn m.Block ptr dec)
  rcases hp with ⟨_, hcap63, hmidL, hpadL⟩
  set bs8 := [if dec.isComplete then 1#8 else 0#8] ++ pad7
  set wDone := word64OfBytesLE bs8 0
  have hwd_eq : leBytes64 wDone = bs8 := (leBytes64_word64_exact bs8 (by simp [bs8, hpadL])).symm
  have hwd_t8 : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8 := by
    have h1 := congrArg (fun l => l.headD 0#8) hwd_eq
    have hlb : (leBytes64 wDone).headD 0#8 = wDone.truncate 8 := by
      unfold leBytes64; simp only [List.headD_cons]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
    rw [← hlb, h1]; rfl
  have hm8 : (ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗ ptsTo (ptr + 0x189#64) .full pad7) =
      ptsToU64 (ptr + 0x188#64) .full wDone := by
    dsimp only [ptsToU8, ptsToU64]; rw [hwd_eq]
    simpa only [bs8, List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_append (dq := .full) (addr := ptr + 0x188#64) (bs1 := [if dec.isComplete then 1#8 else 0#8]) (bs2 := pad7) (by simp [hpadL])).symm
  ipm goal exists cap0; ipm goal exists mid376; ipm goal exists wDone
  ipm goal split left []; · ipm goal pure; exact ⟨hcap63, hmidL, hwd_t8⟩
  ipm have hdone8 := combine [hdone, hpad]; rw [hm8]; ipm frame!

theorem pack_err_3u64_sd_p (sretPtr w0 w1 w2 : BitVec 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hw0 : w0.truncate 8 = 0#8) :
    (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 w2)) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full .stateDecode := by
  have hp := pack_spqrErr_3u64 (sretPtr + 8#64) w0 w1 w2 .stateDecode (add_ofNat_bound hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp
  ipm enter as [h8, [h10, h18]]; ipm goal apply by (hp); ipm frame!
  ipm goal apply by (StatesFromPbCommon.spqrErrWitness_of_tag_stateDecode w0 w1 w2 hw0); ipm goal pure

theorem pack_err_3u64_md_p (sretPtr w0 w1 w2 : BitVec 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hw0 : w0.truncate 8 = 2#8) :
    (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 w2)) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full .msgDecode := by
  have hp := pack_spqrErr_3u64 (sretPtr + 8#64) w0 w1 w2 .msgDecode (add_ofNat_bound hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp
  ipm enter as [h8, [h10, h18]]; ipm goal apply by (hp); ipm frame!
  ipm goal apply by (StatesFromPbCommon.spqrErrWitness_of_tag_msgDecode w0 w1 w2 hw0); ipm goal pure

abbrev ErrBfmPack (sretPtr x23 x26 x25 : BitVec 64) (err : Error) : Prop :=
  ∀ w : BitVec 64,
    (ptsTo (sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x23 x26 56 55)) ∗
     ptsTo (sretPtr + 16#64) .full (leBytes64 w) ∗
     ptsTo (sretPtr + 24#64) .full (leBytes64 x25)) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full err

theorem v2_err_sd_pack (sretPtr x26 x25 : BitVec 64) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) :
    ErrBfmPack sretPtr (BitVec.zeroExtend 64 0#32) x26 x25 .stateDecode :=
  fun w => pack_err_3u64_sd_p sretPtr _ w x25 hsret (by simpa using bfi_zero_trunc8_v2 x26)

theorem v2_err_md_pack (sretPtr x26 x25 : BitVec 64) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) :
    ErrBfmPack sretPtr (BitVec.zeroExtend 64 2#32) x26 x25 .msgDecode :=
  fun w => pack_err_3u64_md_p sretPtr _ w x25 hsret (by simpa using bfi_two_trunc8_v2 x26)

theorem polyEncoderTag64_to_own {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (hdst : dst.toNat + 0x190 ≤ 2 ^ 64) (hcore : core388.length = 388) (hpad : pad4.length = 4) :
    (ptsTo dst .full (leBytes64 (polyEncTag64 enc)) ∗ ptsTo (dst + 8#64) .full (core388 ++ pad4) ∗
      PolyEncCoreHeap m.Block enc core388) ⊢ PolyEncoderOwn m.Block dst .full enc := by
  have htag : leBytes64 (polyEncTag64 enc) = leBytes32 (polyEncTag32 enc) ++ leBytes32 0#32 := by
    unfold polyEncTag64 polyEncTag32; cases enc.s <;> dsimp only <;> decide
  have hsp_tag : ptsTo dst .full (leBytes64 (polyEncTag64 enc)) =
      (ptsToU32 dst .full (polyEncTag32 enc) ∗ ptsTo (dst + 4#64) .full (leBytes32 0#32)) := by
    rw [htag, ptsTo_append (by simp)]; rfl
  have hsp_core : ptsTo (dst + 8#64) .full (core388 ++ pad4) =
      (ptsTo (dst + 8#64) .full core388 ∗ ptsTo (dst + 0x18c#64) .full pad4) := by
    rw [ptsTo_append (by simp [hcore, hpad]), hcore, BitVec.add_assoc]; rfl
  rw [hsp_tag, hsp_core]; ipm enter as [[ht, hp0], [[hc, hp4], hcoreH]]
  ipm goal apply by (repack_polyEncoderOwn m.Block dst enc (leBytes32 0#32) core388 pad4 hdst (by decide) hcore hpad)
  ipm frame!

theorem v2_polyDec_merge_400 (base : BitVec 64) (cap0 : Nat) (mid376 : List (BitVec 8))
    (ptsNeeded : Nat) (wDone : BitVec 64) (hmid : mid376.length = 376) :
    (ptsToU64 base .full (BitVec.ofNat 64 cap0) ∗ ptsTo (base + 8#64) .full mid376 ∗
      ptsToU64 (base + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsToU64 (base + 0x188#64) .full wDone) ⊢
      ptsTo base .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
        leBytes64 (BitVec.ofNat 64 ptsNeeded) ++ leBytes64 wDone) := by
  dsimp only [ptsToU64]; ipm enter as [h0, [h1, [h2, h3]]]
  ipm have h01 := combine [h0, h1]; rw [ptsTo_merge_eq (n1 := 8) (n2 := 376) _ _ (leBytes64_length _) hmid]
  ipm have h012 := combine [h01, h2]; rw [ptsTo_merge_eq (n1 := 0x180) (n2 := 8) _ _ (by simp [hmid]) (leBytes64_length _)]
  ipm have h0123 := combine [h012, h3]; rw [ptsTo_merge_eq (n1 := 0x188) (n2 := 8) _ _ (by simp [hmid]) (leBytes64_length _)]
  ipm goal exact h0123

theorem v2_split_400_to_s770 (a0 : BitVec 64) (bs400 : List (BitVec 8)) (h400 : bs400.length = 400) :
    (ptsTo (a0 + 1896#64) .full bs400 ∗ ptsToUninit (a0 + 2296#64) 16) ⊢
      |==> (ptsTo (a0 + 1896#64) .full (bs400.take 40) ∗ ptsToUninit (a0 + 1936#64) 376) := by
  have hsp : ptsTo (a0 + 1896#64) .full bs400 =
      (ptsTo (a0 + 1896#64) .full (bs400.take 40) ∗ ptsTo (a0 + 1936#64) .full (bs400.drop 40)) := by
    conv_lhs => rw [← List.take_append_drop 40 bs400]
    rw [ptsTo_append (by simp [h400]), List.length_take, h400, show min 40 400 = 40 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
  ipm enter as [hb, hu16]; rw [hsp]; ipm have [h770, hrest] from hyp hb
  ipm update hu360 consuming [hrest] by (by simpa [List.length_drop, h400] using ptsTo_uninit_of_full (a0 + 1936#64) (bs400.drop 40))
  ipm update intro; ipm have hu376 := combine [hu360, hu16]
  rw [merge_uninit_off (base := a0) 1936 2296 360 16]; ipm frame!

private theorem ptsTo_split_take_readSlice (base : BitVec 64) (bs : List (BitVec 8)) (k n : Nat)
    (hlen : bs.length = k + n) (hb : k + n ≤ 2 ^ 64 := by decide) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take k) ∗ ptsTo (base + BitVec.ofNat 64 k) .full (readSlice bs k n)) := by
  have hcat : bs.take k ++ readSlice bs k n = bs := by
    unfold readSlice; rw [show (bs.drop k).take n = bs.drop k from List.take_of_length_le (by simp [hlen]),
      List.take_append_drop]
  conv_lhs => rw [← hcat]
  rw [ptsTo_append (by simp [List.length_take, readSlice_length (by omega : k + n ≤ bs.length), hlen]; omega),
    show (bs.take k).length = k by simp [hlen]]

theorem v2_split_enc392_24_368 (base : BitVec 64) (enc392 : List (BitVec 8)) (h392 : enc392.length = 392) :
    ptsTo base .full enc392 =
      (ptsTo base .full (enc392.take 24) ∗ ptsTo (base + 24#64) .full (readSlice enc392 24 368)) :=
  ptsTo_split_take_readSlice base enc392 24 368 h392

theorem v2_split_dec400_32_368 (base : BitVec 64) (dec400 : List (BitVec 8)) (h400 : dec400.length = 400) :
    ptsTo base .full dec400 =
      (ptsTo base .full (dec400.take 32) ∗ ptsTo (base + 32#64) .full (readSlice dec400 32 368)) :=
  ptsTo_split_take_readSlice base dec400 32 368 h400

theorem v2_merge_enc392_b24_368 (base : BitVec 64) (u24 enc392 : List (BitVec 8))
    (hu24 : u24.length = 24) (h392 : enc392.length = 392) :
    (ptsTo base .full (writeSlice (writeSlice (writeSlice u24 0 [(readSlice (enc392.take 24) 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice (enc392.take 24) 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice (enc392.take 24) 16 8) 0))) ∗
      ptsTo (base + 24#64) .full (readSlice enc392 24 368)) ⊢ ptsTo base .full enc392 := by
  have hr24 : ∀ o n, o + n ≤ 24 → readSlice (enc392.take 24) o n = readSlice enc392 o n := fun o n ho => by
    unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [hr24 0 1 (by decide), hr24 1 16 (by decide), hr24 16 8 (by decide),
    headD_readSlice1_eq_trunc8 enc392 (by omega), copy24_b1_q16_u8 u24 enc392 hu24 (by omega),
    ← v2_split_enc392_24_368 base enc392 h392]
  exact Entails.rfl

theorem v2_polyEnc_merge_392 (base : BitVec 64) (core388 pad4 : List (BitVec 8))
    (hcore : core388.length = 388) (hpad : pad4.length = 4) :
    (ptsTo base .full core388 ∗ ptsTo (base + 388#64) .full pad4) = ptsTo base .full (core388 ++ pad4) := by
  rw [ptsTo_append (by simp [hcore, hpad]), hcore]

theorem v2_dec400_readSlice_mid (cap0 ptsN : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (hmid : mid376.length = 376) (o n : Nat) (ho : o + n ≤ 376) :
    readSlice (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone) (8 + o) n =
      readSlice mid376 o n := by
  simp only [List.append_assoc]
  rw [readSlice_append_right (by simp), leBytes64_length, show 8 + o - 8 = o by omega,
    readSlice_append_left (by omega)]

theorem v2_dec400_s100_eq (cap0 ptsN : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (hmid : mid376.length = 376) :
    readSlice (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone) 72 328 =
      mid376.drop 64 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone := by
  unfold readSlice; simp only [List.append_assoc]
  rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length,
    show 72 - 8 = 64 from rfl, List.nil_append, List.drop_append, hmid, show 64 - 376 = 0 from rfl,
    List.drop_zero, List.take_of_length_le (by simp [List.length_drop, hmid])]

theorem v2_dec400_readSlice_pts (cap0 ptsN : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (hmid : mid376.length = 376) :
    readSlice (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone) 384 8 =
      leBytes64 (BitVec.ofNat 64 ptsN) := by
  simp only [List.append_assoc]
  rw [readSlice_append_right (by simp), leBytes64_length, show 384 - 8 = 376 from rfl,
    readSlice_append_right (by omega), hmid, Nat.sub_self, readSlice_append_left (by simp)]
  unfold readSlice; simp

theorem v2_dec400_readSlice_done (cap0 ptsN : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (hmid : mid376.length = 376) :
    readSlice (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone) 392 8 =
      leBytes64 wDone := by
  simp only [List.append_assoc]
  rw [readSlice_append_right (by simp), leBytes64_length, show 392 - 8 = 384 from rfl,
    readSlice_append_right (by omega), hmid, show 384 - 376 = 8 from rfl,
    readSlice_append_right (by simp), leBytes64_length, Nat.sub_self]
  unfold readSlice; simp

theorem pack_polyDecoder_from_sret_v2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (off : Nat)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 s100 s250 b94 : List (BitVec 8))
    (wd8 x17 wa8 wDone : BitVec 64) (v4 : BitVec 128)
    (hbnd : (sretPtr + BitVec.ofNat 64 off).toNat + 0x190 ≤ 2 ^ 64)
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hs100_eq : s100 = mid376.drop 64 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone)
    (hs250_t23 : s250.take 23 = readSlice mid376 41 23)
    (hwd8 : leBytes64 wd8 = readSlice mid376 0 8) (hx17 : leBytes64 x17 = readSlice mid376 8 8)
    (hv4 : leBytes128 v4 = readSlice mid376 16 16) (hwa8 : leBytes64 wa8 = readSlice mid376 32 8)
    (hb94_0 : [b94.getD 0 0#8] = readSlice mid376 40 1) :
    (ptsToU64 (sretPtr + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 cap0) ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 8)) .full wd8 ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 16)) .full x17 ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 24)) .full (leBytes128 v4) ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 40)) .full wa8 ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 48)) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 72)) .full s100 ∗
      PolyDecCoreHeap m.Block dec cap0 mid376) ⊢
      Defs.PolyDecoderOwn m.Block (sretPtr + BitVec.ofNat 64 off) .full dec := by
  have hlo : (ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 8)) .full wd8 ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 16)) .full x17 ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 24)) .full (leBytes128 v4) ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 40)) .full wa8 ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 48)) .full ([b94.getD 0 0#8] ++ s250.take 23)) =
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 8)) .full (mid376.take 64) := by
    have h48 : [b94.getD 0 0#8] ++ s250.take 23 = readSlice mid376 40 24 := by
      rw [hb94_0, hs250_t23, readSlice_adj_append mid376 40 1 23 (by omega)]
    dsimp only [ptsToU64]; rw [hwd8, hx17, hv4, hwa8, h48]; simp only [← sepConj_assoc]
    rw [merge_pts_off (base := sretPtr) (o1 := off + 8) (o2 := off + 16) (n1 := 8) (n2 := 8) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)) (by omega) (by decide),
      readSlice_adj_append mid376 0 8 8 (by omega),
      merge_pts_off (base := sretPtr) (o1 := off + 8) (o2 := off + 24) (n1 := 16) (n2 := 16) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)) (by omega) (by decide),
      readSlice_adj_append mid376 0 16 16 (by omega),
      merge_pts_off (base := sretPtr) (o1 := off + 8) (o2 := off + 40) (n1 := 32) (n2 := 8) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)) (by omega) (by decide),
      readSlice_adj_append mid376 0 32 8 (by omega),
      merge_pts_off (base := sretPtr) (o1 := off + 8) (o2 := off + 48) (n1 := 40) (n2 := 24) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)) (by omega) (by decide),
      readSlice_adj_append mid376 0 40 24 (by omega)]; rfl
  have hhi : ptsTo (sretPtr + BitVec.ofNat 64 (off + 72)) .full s100 =
      (ptsTo (sretPtr + BitVec.ofNat 64 (off + 72)) .full (mid376.drop 64) ∗
        ptsToU64 ((sretPtr + BitVec.ofNat 64 off) + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU64 ((sretPtr + BitVec.ofNat 64 off) + 0x188#64) .full wDone) := by
    have hd312 : (mid376.drop 64).length = 312 := by simp [List.length_drop, hmid]
    rw [hs100_eq, List.append_assoc, ptsTo_append (by simp [hd312]), hd312, ptsTo_leBytes64_pair]
    simp only [ptsToU64, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmidM : (ptsTo (sretPtr + BitVec.ofNat 64 (off + 8)) .full (mid376.take 64) ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 72)) .full (mid376.drop 64)) =
      ptsTo ((sretPtr + BitVec.ofNat 64 off) + 8#64) .full mid376 := by
    have hm := merge_pts_off (base := sretPtr) (o1 := off + 8) (o2 := off + 72) (n1 := 64) (n2 := 312)
      (mid376.take 64) (mid376.drop 64) (by simp [List.length_take, hmid]) (by simp [List.length_drop, hmid]) (by omega) (by decide)
    rw [List.take_append_drop 64 mid376] at hm
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using hm
  rw [hhi]; ipm enter as [hcap, [h1, [h2, [h3, [h4, [h5, [[h6, [hpts, hdone]], hcore]]]]]]]
  ipm have hloP := combine [h1, h2, h3, h4, h5]; rw [hlo]
  ipm have hmidP := combine [hloP, h6]; rw [hmidM]
  ipm goal apply by (StatesFromPbPack.pack_polyDecoder_u64Done m.Block (sretPtr + BitVec.ofNat 64 off) dec cap0 mid376
    (BitVec.ofNat 64 cap0) (BitVec.ofNat 64 dec.ptsNeeded) wDone hbnd hmid rfl rfl hwDone)
  ipm frame!

theorem ite_emp_eq_zero {P : SepProp} {n : Nat} (h : n = 0) : (if n = 0 then emp else P) ⊢ emp := by
  simp [h]; exact Entails.rfl

theorem ite_emp_ne_zero {P : SepProp} {n : Nat} (h : n ≠ 0) : (if n = 0 then emp else P) ⊢ P := by
  simp [h]; exact Entails.rfl

theorem iteBuf_to_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (h : VecProps ptr bs cap) :
    IteBuf m ptr bs cap ⊢ |==> (if cap = 0 then emp else ptsToUninit ptr cap ∗ m.Block ptr cap) := by
  dsimp only [IteBuf]; by_cases hc : cap = 0
  · simp only [hc, ↓reduceIte]; exact bupd_intro _
  · simp only [hc, ↓reduceIte]; ipm enter as [hbs, [htail, hblk]]
    ipm update hu consuming [hbs] by (ptsTo_uninit_of_full ptr bs)
    have hm : (ptsToUninit ptr bs.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ ptsToUninit ptr cap := by
      have hle := h.hle; have hc63 := h.hc63
      conv_rhs => rw [show cap = bs.length + (cap - bs.length) by omega, ptsToUninit_add (by omega)]
      exact Entails.rfl
    ipm have hall consuming [hu, htail] by (hm); ipm update intro; ipm frame!

theorem iteBuf_open_ne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (h : cap ≠ 0) :
    IteBuf m ptr bs cap ⊢ ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap := by
  dsimp only [IteBuf]; simp only [h, ↓reduceIte]; exact Entails.rfl

theorem iteBuf_close_ne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (h : cap ≠ 0) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap) ⊢ IteBuf m ptr bs cap := by
  dsimp only [IteBuf]; simp only [h, ↓reduceIte]; exact Entails.rfl

theorem v2_repack_optPolyEnc_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : BitVec 64) (epb : PolynomialEncoder) (capE : Nat)
    (enc48 : List (BitVec 8)) (hbnd : base.toNat + 56 ≤ 2 ^ 64) (hc63 : capE < 2 ^ 63) (h48 : enc48.length = 48) :
    (ptsTo base .full (leBytes64 (BitVec.ofNat 64 capE)) ∗ ptsTo (base + 8#64) .full enc48 ∗
      ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) capE (enc48.take 44)) ⊢
      ProtoPolyEncoderOwn m.Block base .full (pbToProtoPolyEncoder epb) := by
  have hre := repack_optPolyEnc_some m.Block base epb (BitVec.ofNat 64 capE) enc48 hbnd h48
  dsimp only [OptEncHeap, ptsToU64] at hre
  ipm enter as [h0, [h8, hcore]]; ipm goal apply by (hre); ipm frame!; ipm goal exists capE; ipm goal split left []; · ipm goal pure; exact ⟨hc63, rfl⟩
  ipm goal exact hcore

theorem v2_pack_protoPolyEnc_copy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : BitVec 64) (epb : PolynomialEncoder) (capE : Nat)
    (u24 enc48 : List (BitVec 8))
    (hbnd : base.toNat + 56 ≤ 2 ^ 64) (hc63 : capE < 2 ^ 63) (hu24 : u24.length = 24) (h48 : enc48.length = 48) :
    (ptsTo base .full (leBytes64 (BitVec.ofNat 64 capE)) ∗
      ptsTo (base + 8#64) .full (writeSlice (writeSlice (writeSlice u24 0 [(readSlice enc48 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice enc48 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice enc48 16 8) 0))) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice enc48 24 16) 0)) ∗
      ptsTo (base + 48#64) .full (leBytes64 (word64OfBytesLE (readSlice enc48 40 8) 0)) ∗
      ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) capE (enc48.take 44)) ⊢
      ProtoPolyEncoderOwn m.Block base .full (pbToProtoPolyEncoder epb) := by
  ipm enter as [h0, [h8, [h32, [h48p, hcore]]]]
  ipm have [hcap, he] consuming [h0, h8, h32, h48p] by (pack_enc56_copy_v2 base (BitVec.ofNat 64 capE) u24 enc48 hu24 h48)
  dsimp only [ptsToU64]; ipm goal apply by (v2_repack_optPolyEnc_some m base epb capE enc48 hbnd hc63 h48); ipm frame!

theorem v2_pack_optDecHeap_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (d : PolynomialDecoder) (capD : Nat) (bufD : BitVec 64)
    (dec32 : List (BitVec 8)) (hc59 : capD < 2 ^ 59)
    (ht25 : dec32.take 25 = leBytes64 bufD ++ leBytes64 (BitVec.ofNat 64 d.pts.length) ++
      leBytes32 d.ptsNeeded ++ leBytes32 d.polys ++ [if d.isComplete then 1#8 else 0#8]) :
    IteNestedBuf m bufD d.pts capD ⊢ OptDecHeap m.Block (some d) (BitVec.ofNat 64 capD) dec32 := by
  ipm enter as hnest; dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
  ipm goal exists capD; ipm goal split left []; · ipm goal pure; exact ⟨by omega, rfl⟩
  ipm goal exists bufD; ipm goal split left []; · ipm goal pure; exact ⟨by omega, ht25⟩
  ipm goal exact hnest

theorem v2_pack_protoPolyDec_copy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : BitVec 64) (d : PolynomialDecoder) (capD : Nat) (bufD : BitVec 64)
    (u24 dec32 : List (BitVec 8))
    (hbnd : base.toNat + 40 ≤ 2 ^ 64) (hc59 : capD < 2 ^ 59) (hu24 : u24.length = 24) (h32 : dec32.length = 32)
    (ht25 : dec32.take 25 = leBytes64 bufD ++ leBytes64 (BitVec.ofNat 64 d.pts.length) ++
      leBytes32 d.ptsNeeded ++ leBytes32 d.polys ++ [if d.isComplete then 1#8 else 0#8]) :
    (ptsTo base .full (leBytes64 (BitVec.ofNat 64 capD)) ∗
      ptsTo (base + 8#64) .full (writeSlice (writeSlice (writeSlice u24 0 [(readSlice dec32 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice dec32 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice dec32 16 8) 0))) ∗
      ptsTo (base + 32#64) .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0)) ∗
      IteNestedBuf m bufD d.pts capD) ⊢ ProtoPolyDecoderOwn m.Block base .full (pbToProtoPolyDecoder d) := by
  ipm enter as [h0, [h8, [h32p, hnest]]]
  ipm have [hcap, hd] consuming [h0, h8, h32p] by (pack_dec40_copy_v2 base (BitVec.ofNat 64 capD) u24 dec32 hu24 h32)
  ipm have hopt consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25)
  ipm goal apply by (repack_optPolyDec_some m.Block base d (BitVec.ofNat 64 capD) dec32 hbnd h32); ipm frame!

theorem v2_merge_vec24 (base w0 w1 w2 : BitVec 64) :
    (ptsToU64 base .full w0 ∗ ptsToU64 (base + 8#64) .full w1 ∗ ptsToU64 (base + 16#64) .full w2) =
      ptsTo base .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
  dsimp only [ptsToU64]
  rw [List.append_assoc, ptsTo_append (by simp), ptsTo_append (by simp), leBytes64_length, leBytes64_length]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

theorem v2_flatten_byteVec24 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (addr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn m.Block addr .full bs ⊢
      ∃ₛ u24 : List (BitVec 8), ∃ₛ cap : Nat, ∃ₛ ptr : BitVec 64,
        ⌜u24.length = 24 ∧ VecProps ptr bs cap ∧
          u24 = leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 bs.length) ∧
          word64OfBytesLE (readSlice u24 0 8) 0 = BitVec.ofNat 64 cap ∧
          word64OfBytesLE (readSlice u24 8 8) 0 = ptr ∧
          word64OfBytesLE (readSlice u24 16 8) 0 = BitVec.ofNat 64 bs.length⌝ ∗
        ptsTo addr .full u24 ∗ IteBuf m ptr bs cap := by
  ipm enter as hv
  ipm have ⟨pure cap, pure ptr, pure vp, hc, hp, hl, hbuf⟩ consuming [hv] by (v2_unpack_byteVec m addr bs)
  ipm have hall := combine [hc, hp, hl]; rw [v2_merge_vec24]
  ipm goal exists (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 bs.length))
  ipm goal exists cap; ipm goal exists ptr; ipm goal split left []
  · ipm goal pure
    exact ⟨by simp, vp, rfl,
      by rw [List.append_assoc]; exact word64_readSlice_0_leBytes64 _ _,
      word64_readSlice_8_leBytes64 _ _ _,
      by rw [← List.append_nil (leBytes64 (BitVec.ofNat 64 bs.length)), ← List.append_assoc]; exact word64_readSlice_16_leBytes64 _ _ _ []⟩
  · ipm frame!

abbrev OptAuthFlatSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (oa : Option ProtoAuthenticator) (u48 : List (BitVec 8)) (H : SepProp) : Prop :=
  match oa with
  | none => word64OfBytesLE (readSlice u48 0 8) 0 = vecNoneNicheWord ∧ H = emp
  | some a =>
      ∃ cRk cMk bRk bMk, VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
        word64OfBytesLE (readSlice u48 0 8) 0 = BitVec.ofNat 64 cRk ∧
        word64OfBytesLE (readSlice u48 8 8) 0 = bRk ∧
        word64OfBytesLE (readSlice u48 16 8) 0 = BitVec.ofNat 64 a.rootKey.length ∧
        word64OfBytesLE (readSlice u48 24 8) 0 = BitVec.ofNat 64 cMk ∧
        word64OfBytesLE (readSlice u48 32 8) 0 = bMk ∧
        word64OfBytesLE (readSlice u48 40 8) 0 = BitVec.ofNat 64 a.macKey.length ∧
        H = (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk)

theorem v2_flatten_optAuth48 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (addr : BitVec 64) (oa : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn m.Block addr .full oa ⊢
      ∃ₛ u48 : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜u48.length = 48 ∧ OptAuthFlatSpec m oa u48 H⌝ ∗ ptsTo addr .full u48 ∗ H := by
  cases oa with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, ptsToU64]
    ipm enter as ⟨pure p40, pure hp40, hnic, hp40P⟩
    ipm have h48 := combine [hnic, hp40P]; rw [ptsTo_merge_eq (n1 := 8) (n2 := 40) _ _ (leBytes64_length _) hp40.2]
    ipm goal exists (leBytes64 vecNoneNicheWord ++ p40); ipm goal exists emp; ipm goal split left []
    · ipm goal pure; exact ⟨by simp [hp40.2], word64_readSlice_0_leBytes64 _ _, rfl⟩
    · ipm frame!
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    ipm enter as [pure _hbnd, [hrk, hmk]]
    ipm have ⟨pure r24, pure cRk, pure bRk, pure hrP, hrP, hrB⟩ consuming [hrk] by (v2_flatten_byteVec24 m addr a.rootKey)
    ipm have ⟨pure m24, pure cMk, pure bMk, pure hmP, hmP, hmB⟩ consuming [hmk] by (v2_flatten_byteVec24 m (addr + 24#64) a.macKey)
    rcases hrP with ⟨hr24, vrk, _, hrc, hrb, hrl⟩; rcases hmP with ⟨hm24, vmk, _, hmc, hmb, hml⟩
    ipm have h48 := combine [hrP, hmP]; rw [ptsTo_merge_eq (n1 := 24) (n2 := 24) _ _ hr24 hm24]
    ipm goal exists (r24 ++ m24); ipm goal exists (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk); ipm goal split left []
    · ipm goal pure; refine ⟨by simp [hr24, hm24], cRk, cMk, bRk, bMk, vrk, vmk, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [readSlice_append_left (by omega)]; exact hrc
      · rw [readSlice_append_left (by omega)]; exact hrb
      · rw [readSlice_append_left (by omega)]; exact hrl
      · rw [readSlice_append_right (by omega), hr24, Nat.sub_self]; exact hmc
      · rw [readSlice_append_right (by omega), hr24, show 32 - 24 = 8 from rfl]; exact hmb
      · rw [readSlice_append_right (by omega), hr24, show 40 - 24 = 16 from rfl]; exact hml
    · ipm frame!


/-! ## 10. Exported V5 Tactics & Macros -/

macro "v5_call_shim" : tactic =>
  `(tactic| (
    ipm goal apply by (wpOps_call_ipm (sym := 2) (cc := 1) (spec := shimV5Spec) rfl)
    ipm goal split left []; · dsimp only [shimV5Spec]; ipm goal pure
    ipm intro pure _rets, _hPost
    dsimp only [shimV5Spec]
    ipm have pure _hrets from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]))

macro "v5_call_dealloc " m:term "," ptr:term "," sz:term "," pa:term "," sa:term ","
    hu:ident "," hblk:ident "," hheap:ident "," hne:term : tactic =>
  `(tactic| (
    ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
      (spec := deallocV5Spec $m $ptr $sz $pa $sa) ⟨$ptr, $sz, $pa, $sa, rfl⟩)
    ipm goal split left [$hu:ident, $hblk:ident, $hheap:ident]
    · dsimp only [deallocV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure; exact ⟨by bv_omega, $hne⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [deallocV5Spec]
    ipm have [pure _hrets, $hheap:ident] from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]))

macro "v5_call_alloc " m:term "," pa:term "," sa:term "," hheap:ident "," hpre:term ","
    ret:ident "," hretP:ident "," hdstU:ident "," hdstBlk:ident : tactic =>
  `(tactic| (
    ipm goal apply by (wpOps_call_ipm (sym := 3) (cc := 2)
      (spec := allocV5Spec $m $pa $sa) ⟨$pa, $sa, rfl⟩)
    ipm goal split left [$hheap:ident]
    · dsimp only [allocV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal split left []
      · ipm goal pure; exact $hpre
      · ipm goal exact $hheap:ident
    ipm intro pure _rets, _hPost
    dsimp only [allocV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
    ipm have ⟨pure $ret:ident, pure $hretP:ident, $hdstU:ident, $hdstBlk:ident, $hheap:ident⟩ from hyp _hPost
    have _hrets := ($hretP:ident).1; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]))

macro "v5_call_memcpy " bs:term "," hu:ident "," hsrc:ident "," hlen:term "," hdstB:term "," hsrcB:term : tactic =>
  `(tactic| (
    ipm goal apply by (wpOps_call_ipm (sym := 4) (cc := 3)
      (spec := memcpyV5Spec .full $bs) ⟨.full, $bs, rfl⟩)
    ipm goal split left [$hu:ident, $hsrc:ident]
    · dsimp only [memcpyV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal split left []
      · ipm goal pure; exact ⟨$hlen, $hdstB, $hsrcB⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [memcpyV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
    ipm have [pure _hrets, [$hu:ident, $hsrc:ident]] from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]))

/-! ## 11. Shared V5 Entry Context Bridge & `B0 -> B1 / B2 -> switch` Dispatch -/

theorem spqrStatesFromPb_v5_ctx_sound {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode_main : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hcode_ek : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn1 : V4Fn)
    (hChk : checkArm64Atom statesFromPbAtom ccTable hints fn1 = true)
    (hNoTls : ProofLib.Arm64.V4.fnUsesTlsBase fn1 = false)
    (hDead : (markDeadHints hints spqrStatesFromPbDeadIds).blocks.all
      (fun b => b.dead || b.off + b.insnsLen * 4 <= 11480 || 11540 < b.off) = true)
    (hEntry : fn1.entry = 0)
    (hCcId : fn1.cc = 0)
    (hCc0 : ccTable.lookup 0 = some spqrStatesFromPbCc0)
    (hCc1 : ccTable.lookup 1 = some { argLocs := [], retLocs := [], preservedLocs := spqrStatesFromPbPreserved, argTys := [], retTys := [], stackAlign := 16, callerReturnSlot := false })
    (hCc2 : ccTable.lookup 2 = some { argLocs := [.x 0, .x 1], retLocs := [.x 0], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64, .int .w64], retTys := [.int .w64], stackAlign := 16, callerReturnSlot := false })
    (hCc3 : ccTable.lookup 3 = some { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64, .int .w64, .int .w64], retTys := [.int .w64], stackAlign := 16, callerReturnSlot := false })
    (hCc4 : ccTable.lookup 4 = some { argLocs := [.x 0, .x 1, .x 2], retLocs := [], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64, .int .w64, .int .w64], retTys := [], stackAlign := 16, callerReturnSlot := false })
    (hCc5 : ccTable.lookup 5 = some { argLocs := [.x 0], retLocs := [], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64], retTys := [], stackAlign := 16, callerReturnSlot := false })
    (hCc6 : ccTable.lookup 6 = some { argLocs := [.x 0, .x 1], retLocs := [], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64, .int .w64], retTys := [], stackAlign := 16, callerReturnSlot := false })
    (hCc7 : ccTable.lookup 7 = some { argLocs := [.x 0, .x 1], retLocs := [.v 0, .v 1, .v 2, .v 3, .v 4], preservedLocs := spqrStatesFromPbPreserved, argTys := [.int .w64, .int .w64], retTys := [.v128, .v128, .v128, .v128, .v128], stackAlign := 16, callerReturnSlot := false })
    (hFrame : hints.frameSize = 2432)
    (hChunks : hints.chunks = spqrStatesFromPbChunks)
    (hAllocas : fn1.allocas = spqrStatesFromPbAllocas)
    (hDataRefs : hints.dataRefs = [{ sym := 1, target := .atom statesFromPbAtom.id 0, addend := 0, symAddend := 0 }])
    (hSyms : hints.syms = [{ sym := 0, target := .atom statesFromPbJtAtom.id 0, addend := 0 }])
    (hCallees : hints.callees.all (fun d =>
      (d.sym == 2 && d.ccId == 1 && d.target == .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 3 && d.ccId == 2 && d.target == .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 4 && d.ccId == 3 && d.target == .sym "memcpy" false && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 5 && d.ccId == 4 && d.target == .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 6 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 7 && d.ccId == 6 && d.target == .atom ekSentCt1RecvFromPbAtom.id 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 8 && d.ccId == 6 && d.target == .atom rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7from_pbAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 9 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 10 && d.ccId == 7 && d.target == .atom rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7from_pbAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 11 && d.ccId == 6 && d.target == .atom ct1SentFromPbAtom.id 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 12 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 13 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 14 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentEBIAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 15 && d.ccId == 5 && d.target == .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek6EkSentEBIAtomId 0 && d.addend == 0 && decide (d.flavor = .sysv)) ||
      (d.sym == 16 && d.ccId == 8)) = true)
    (hGotRefs : hints.gotRefs = []) (hIndCalls : hints.indCalls = [])
    (hIndCallees : hints.indCallees = []) (hGotPairs : hints.gotPairs = [])
    (hTlsDesc : hints.tlsDescRefs = []) (hTailAlloc : hints.tailAllocCallees = [])
    (hIndExt : hints.indCalleesExt = []) (hNoTailInd : hints.tailAllocIndCallees = [])
    (hJtExt : hints.jumpTablesExt = [])
    (hEp : StatesV5EpBlocks (ProofLib.V4.L2.raiseFn .erased (markDeadFn fn1 spqrStatesFromPbDeadIds) {}))
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hBody : ∀ (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m)
          (ProofLib.V4.L2.raiseFn .erased (markDeadFn fn1 spqrStatesFromPbDeadIds) {}))
        (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128),
      c.pb = pb →
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
        sretInitOwn (F := F) c.sretPtr c.pb ∗ V1StatePBOwn m.Block c.pbPtr .full c.pb ∗
        m.Heap c.physAvail c.slotsAvail) ⊢
      SWP c 0 [.int .w64 c.sretPtr, .int .w64 c.pbPtr,
        .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6,
        .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4])
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl (markDeadFn fn1 spqrStatesFromPbDeadIds) = true := by decide +kernel) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) .sysv := by
  refine spqrStatesFromPb_v5_sound deps hpl hcode_main hcode_ct1 hcode_ek ccTable hints fn1
    hChk hNoTls hDead hEntry hCcId hCc0 hCc1 hCc2 hCc3 hCc4 hCc5 hCc6 hCc7 hFrame hChunks hAllocas
    hDataRefs hSyms hCallees hGotRefs hIndCalls hIndCallees hGotPairs hTlsDesc hTailAlloc hIndExt
    hNoTailInd hJtExt pbPtr sretPtr pb physAvail slotsAvail (hNoStxr := hNoStxr) fun rb ab hLay => ?_
  have ha1Eq : ab 0 + 2328#64 = ab 1 := frameChunksAb_spqrStatesFromPb hLay
  obtain ⟨sp0, hsp0, rfl⟩ := hLay
  dsimp only [statesFromPbV5Pre, allocaRes, spqrStatesFromPbAllocas, ProofLib.Arm64.V4.allocaResAux,
    readCallConvArgs, spqrStatesFromPbCc0, v5A64, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64]
  ipm enter as [pers hctx, [[pure hPre, [hsret, [hpb, hheap]]], [pure hb0, [ha0Full, [pure hb1, [ha1P, _]]]]]]
  rcases hPre with ⟨hx0, hx8, hpbBnd, _, hsretBnd, _, hphys, hslots⟩
  rw [hx0, hx8]
  have ha0mod : (ProofLib.Arm64.V4.frameChunksAb sp0 2432 spqrStatesFromPbChunks 0).toNat % 16 = 0 := by
    change (sp0 + BitVec.ofInt 64 (-2432)).toNat % 16 = 0; bv_omega
  have ha1mod : (ProofLib.Arm64.V4.frameChunksAb sp0 2432 spqrStatesFromPbChunks 1).toNat % 8 = 0 := by
    change (sp0 + BitVec.ofInt 64 (-104)).toNat % 8 = 0; bv_omega
  have hmax : V1StateAuthMaxOk pb := v1StateAuthMaxOk_of_budget deps pb physAvail hphys hmax_or
  let c : StatesV5Ctx (F := F) (ctx := ctx) (m := m)
      (ProofLib.V4.L2.raiseFn .erased (markDeadFn fn1 spqrStatesFromPbDeadIds) {}) :=
    { deps := deps, hpl := hpl, hEp := hEp,
      allocaBase := ProofLib.Arm64.V4.frameChunksAb sp0 2432 spqrStatesFromPbChunks,
      pbPtr := pbPtr, sretPtr := sretPtr, pb := pb, physAvail := physAvail, slotsAvail := slotsAvail,
      ha0Full := ⟨hb0, ha0mod⟩, ha1Bnd := ⟨hb1, ha1mod⟩, ha1Eq := ha1Eq,
      hsret := hsretBnd, hpbBnd := hpbBnd, hphys := hphys, hslots := hslots, hmax := hmax }
  have hspA0 : ptsToUninit (c.allocaBase 0) 2320 ⊢
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit c.a0 2312) := by
    apply Entails.of_eq; dsimp only [StatesV5Ctx.a0]
    exact ptsToUninit_add (addr := c.allocaBase 0) (m := 8) (n := 2312) (by decide)
  ipm have [h8, ha0] consuming [ha0Full] by hspA0
  ipm goal apply by (hBody c rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6
    rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rfl)
  dsimp only [StatesV5Ctx.a1]
  ipm frame [h8, ha0, ha1P, hsret, hpb, hheap]
  ipm goal exact hctx

/-- Shared V5 entry proof for the `pb.innerState = none` error path (`B0 -> B1 -> B441 -> B442`). -/
theorem wp_entry_none {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (hnone : c.pb.innerState = none) :
    (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      sretInitOwn (F := F) c.sretPtr c.pb ∗ V1StatePBOwn m.Block c.pbPtr .full c.pb ∗
      m.Heap c.physAvail c.slotsAvail) ⊢
      SWP c 0 [.int .w64 c.sretPtr, .int .w64 c.pbPtr,
        .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6,
        .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
    unfold States.from_pb; rw [hnone]
  dsimp only [sretInitOwn, V1StatePBOwn]
  rw [hres, hnone]
  ipm enter as [h8, [ha0, [ha1, [[hs20, ⟨pure tail, pure htail, htailP⟩], [⟨pure pRest, pure hpRest, hdisc, hpRestP⟩, hheap]]]]]
  dsimp only [ptsToU64]
  have hsp20 : ptsToUninit c.sretPtr 0x20 ⊢
      (ptsToUninit c.sretPtr 8 ∗ ptsToUninit (c.sretPtr + 8#64) 1 ∗ ptsToUninit (c.sretPtr + 9#64) 23) := by
    have h1 := ptsToUninit_0_eq_list c.sretPtr [8, 1, 23] (by decide)
    v2_unfold_list h1; exact Entails.of_eq h1
  ipm have [hs00, [hs08, hs09]] consuming [hs20] by hsp20
  v5_enter_blk c.hEp.h0
  v5_step_one; v5_step_one; v5_step_one; v5_step_one
  ipm update exists tail23, [pure htail23, hs09] from hyp hs09
  v5_auto_steps
  v5_br_f
  v5_enter_blk c.hEp.h1
  v5_auto_steps
  v5_jump_fast
  ipm update h8 consuming [h8] by (ptsTo_uninit_of_full (c.allocaBase 0) (leBytes64 0#64))
  ipm update hdU consuming [hdisc] by (ptsTo_uninit_of_full c.pbPtr (leBytes64 nicheMinus2Word))
  ipm update hrU consuming [hpRestP] by (ptsTo_uninit_of_full (c.pbPtr + 8#64) pRest)
  simp only [leBytes64_length, hpRest.2]
  have hpbEq : (ptsToUninit c.pbPtr 8 ∗ ptsToUninit (c.pbPtr + 8#64) 216) ⊢ ptsToUninit c.pbPtr 0xe0 :=
    Entails.of_eq (ptsToUninit_add (addr := c.pbPtr) (m := 8) (n := 216) (by decide)).symm
  ipm have hpbU consuming [hdU, hrU] by hpbEq
  have hpack := pack_stateDecode_1byte (c.sretPtr + 8#64) tail23
    (add_ofNat_bound c.hsret (by decide)) htail23
  rw [show (c.sretPtr + 8#64) + 1#64 = c.sretPtr + 9#64 from bv64_add_add] at hpack
  ipm have herr consuming [hs08, hs09] by hpack
  ipm goal apply by (wp_err_441 c .stateDecode tail c.physAvail c.slotsAvail hres htail (by omega) (by omega))
  ipm frame!

/-- Shared V5 entry transition `B0 -> B2` for any `some` variant with discriminant `disc`
    (`disc + 2#64 ≠ 0#64`), also restoring `ptsToUninit (c.allocaBase 0) 8`. -/
theorem wp_entry_b0_to_b2 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (disc : BitVec 64) (R : SepProp)
    (hne : disc + 2#64 ≠ 0#64)
    (hnext : (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full disc ∗ R) ⊢
      SWP c 2 [.int .w64 c.pbPtr, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4,
        .int .w64 x5, .int .w64 x6, .v128 v3, .v128 v4, .int .w64 disc,
        .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64)]) :
    (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full disc ∗ R) ⊢
      SWP c 0 [.int .w64 c.sretPtr, .int .w64 c.pbPtr,
        .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6,
        .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  dsimp only [ptsToU64] at hnext ⊢
  ipm enter as [h8, [hdisc, hR]]
  v5_enter_blk c.hEp.h0
  v5_auto_steps
  have hbrEq : (disc + 2#64 != 0#64) = true := by simp [hne]
  v5_br_true hbrEq
  have : AtomSep.IPM.ElimBupd
      (wpBlockTerm arm64V4Arch .erased (statesFromPbV5EnvCtx c.deps) { tlsBase := 0#64 } fn c.allocaBase
        (statesFromPbV5Post c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
        (statesFromPbV5TailPost c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail)
        (fun out _ => onExit out) 2
        [.int .w64 c.pbPtr, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4,
          .int .w64 x5, .int .w64 x6, .v128 v3, .v128 v4, .int .w64 disc,
          .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64)]) := ⟨by
    refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
    refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
    dsimp only [ProofLib.V4.wpBlockStep]; rw [c.hEp.h2, arm64V4Arch.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [emp_sepConj]
    dsimp only [entry2Blk]
    exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _).elim_bupd⟩
  ipm update h8 consuming [h8] by (by simpa only [leBytes64_length] using ptsTo_uninit_of_full (c.allocaBase 0) (leBytes64 0#64))
  ipm goal apply by hnext; ipm frame!

/-- Shared V5 jump-table dispatch `B2 -> switch` for any tagged arm `k ∈ 0..10` (`k ≠ 7`). -/
theorem wp_entry_b2_arm {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v3 v4 : BitVec 128)
    (k : Nat) (hk : k < 11) (tgt : BlockId) (armArgs : List Val) (R : SepProp)
    (hArm :
      match k with
      | 0 => tgt = 3 ∧ armArgs = [.int .w64 c.pbPtr, .int .w64 x1, .int .w64 x2, .int .w64 x3,
          .int .w64 x4, .int .w64 x5, .int .w64 x6, .v128 v3, .v128 v4, .int .w64 c.sretPtr,
          .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (pl.atomAddr statesFromPbJtAtom.id),
          .int .w64 (pl.atomAddr statesFromPbAtom.id + 128#64), .int .w64 (c.allocaBase 0 + 864#64),
          .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr]
      | 1 => tgt = 49 ∧ armArgs = [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 c.pbPtr]
      | 2 => tgt = 25 ∧ armArgs = [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
          .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1408#64)]
      | 3 => tgt = 36 ∧ armArgs = [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
          .int .w64 (c.allocaBase 0 + 864#64), .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr]
      | 4 => tgt = 8 ∧ armArgs = [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
          .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1280#64)]
      | 5 => tgt = 56 ∧ armArgs = [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 c.pbPtr]
      | 6 => tgt = 63 ∧ armArgs = [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 c.pbPtr]
      | 7 => tgt = 44 ∧ armArgs = [.int .w64 (BitVec.ofNat 64 (0x8000000000000000 + 7)),
          .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
          .int .w64 (c.allocaBase 0 + 864#64), .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1408#64)]
      | 8 => tgt = 78 ∧ armArgs = [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
          .int .w64 (c.allocaBase 0 + 864#64), .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1408#64)]
      | 9 => tgt = 21 ∧ armArgs = [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
          .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1280#64)]
      | 10 => tgt = 73 ∧ armArgs = [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 c.pbPtr]
      | _ => False)
    (hnext : (ctx ∗ R) ⊢ SWP c tgt armArgs) :
    (ctx ∗ R) ⊢
      SWP c 2 [.int .w64 c.pbPtr, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4,
        .int .w64 x5, .int .w64 x6, .v128 v3, .v128 v4,
        .int .w64 (BitVec.ofNat 64 (0x8000000000000000 + k)),
        .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64)] := by
  have hjtBytesLen : statesFromPbJtAtom.bytes.length = 22 := rfl
  have hjtLen : 2 * k + 2 ≤ statesFromPbJtAtom.bytes.length := by omega
  have hjt := statesFromPbJt_entry hro k hjtLen
  have hjt0 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 0 2) 0 = 0#16 := by decide
  have hjt1 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 2 2) 0 = 237#16 := by decide
  have hjt2 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 4 2) 0 = 87#16 := by decide
  have hjt3 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 6 2) 0 = 133#16 := by decide
  have hjt4 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 8 2) 0 = 26#16 := by decide
  have hjt5 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 10 2) 0 = 296#16 := by decide
  have hjt6 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 12 2) 0 = 325#16 := by decide
  have hjt7 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 14 2) 0 = 225#16 := by decide
  have hjt8 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 16 2) 0 = 399#16 := by decide
  have hjt9 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 18 2) 0 = 71#16 := by decide
  have hjt10 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 20 2) 0 = 366#16 := by decide
  ipm enter as [pers hctx, hR]
  have hjtDup : ctx ⊢ (ctx ∗ ptsTo (pl.atomAddr statesFromPbJtAtom.id + BitVec.ofNat 64 (2 * k))
      .discarded (readSlice statesFromPbJtAtom.bytes (2 * k) 2)) := by
    ipm enter as pers hc; ipm goal split left []
    · ipm goal exact hc
    · ipm goal apply by hjt; ipm goal exact hc
  ipm have [pers hctx2, pers hjtP] consuming [hctx] by hjtDup
  v5_enter_blk c.hEp.h2
  interval_cases k <;> (
    rcases hArm with ⟨rfl, rfl⟩
    dsimp only [Nat.mul_zero, Nat.reduceMul, Nat.reduceAdd]
    v5_auto_steps
    dsimp only [statesFromPbV5EnvCtx]
    simp only [show (0#64 <<< 1 : BitVec 64) = 0#64 by decide,
      show (1#64 <<< 1 : BitVec 64) = 2#64 by decide,
      show (2#64 <<< 1 : BitVec 64) = 4#64 by decide,
      show (3#64 <<< 1 : BitVec 64) = 6#64 by decide,
      show (4#64 <<< 1 : BitVec 64) = 8#64 by decide,
      show (5#64 <<< 1 : BitVec 64) = 10#64 by decide,
      show (6#64 <<< 1 : BitVec 64) = 12#64 by decide,
      show (7#64 <<< 1 : BitVec 64) = 14#64 by decide,
      show (8#64 <<< 1 : BitVec 64) = 16#64 by decide,
      show (9#64 <<< 1 : BitVec 64) = 18#64 by decide,
      show (10#64 <<< 1 : BitVec 64) = 20#64 by decide]
    v5_auto_steps
    apply wpOps_fast_assert
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, ProofLib.V4.Val.asBool, statesFromPbV5EnvCtx]
      first | rw [hjt0] | rw [hjt1] | rw [hjt2] | rw [hjt3] | rw [hjt4]
            | rw [hjt5] | rw [hjt6] | rw [hjt7] | rw [hjt8] | rw [hjt9] | rw [hjt10]
      rw [beq_iff_eq]; exact bv64_add_add (by decide)
    dsimp only [wpOps]
    apply ProofLib.Arm64.V4.wpTerm_switch_arm_erased
    · rfl
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or]
    (try rw [hjt0, show (BitVec.zeroExtend 64 0#16 <<< 2 : BitVec 64) = 0#64 by decide])
    (try simp only [BitVec.add_zero])
    dsimp only [AtomSep.IPM.Env.interp]
    refine Entails.trans ?_ hnext
    ipm enter as [pers hP, hR]
    ipm have [[hctx, hctx2], hjtP] from hyp hP
    ipm goal split left [hctx]
    · ipm goal exact hctx
    · ipm goal exact hR)

/-- Shared V5 jump-table dispatch `B2 -> switch` for untagged Arm 7 (`ct1Sampled`), where
    `(disc ^^^ 0x8000000000000000#64).toNat ≥ 11` selects jump-table index `7`. -/
theorem wp_entry_b2_arm7 {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v3 v4 : BitVec 128)
    (disc : BitVec 64) (R : SepProp)
    (hge : 11 ≤ (disc ^^^ 0x8000000000000000#64).toNat)
    (hnext : (ctx ∗ R) ⊢
      SWP c 44 [.int .w64 disc, .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 864#64), .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1408#64)]) :
    (ctx ∗ R) ⊢
      SWP c 2 [.int .w64 c.pbPtr, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4,
        .int .w64 x5, .int .w64 x6, .v128 v3, .v128 v4, .int .w64 disc,
        .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64)] := by
  have hjtBytesLen : statesFromPbJtAtom.bytes.length = 22 := rfl
  have hjt := statesFromPbJt_entry hro 7 (by decide)
  have hjt7 : word16OfBytesLE (readSlice statesFromPbJtAtom.bytes 14 2) 0 = 225#16 := by decide
  have hult2 : BitVec.ult (disc ^^^ 0x8000000000000000#64) 11#64 = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
  have hjtDup : ctx ⊢ (ctx ∗ ptsTo (pl.atomAddr statesFromPbJtAtom.id + 14#64)
      .discarded (readSlice statesFromPbJtAtom.bytes 14 2)) := by
    ipm enter as pers hc; ipm goal split left []
    · ipm goal exact hc
    · ipm goal apply by hjt; ipm goal exact hc
  ipm enter as [pers hctx, hR]
  ipm have [pers hctx2, pers hjtP] consuming [hctx] by hjtDup
  v5_enter_blk c.hEp.h2
  v5_auto_steps
  dsimp only [statesFromPbV5EnvCtx]
  rw [hult2]
  simp only [Bool.false_eq_true, ↓reduceIte, show (7#64 <<< 1 : BitVec 64) = 14#64 by decide]
  v5_auto_steps
  apply wpOps_fast_assert
  · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ProofLib.V4.Val.asBool, statesFromPbV5EnvCtx]
    rw [hjt7, beq_iff_eq]; exact bv64_add_add (by decide)
  dsimp only [wpOps]
  apply ProofLib.Arm64.V4.wpTerm_switch_arm_erased
  · rfl
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or]
  dsimp only [AtomSep.IPM.Env.interp]
  refine Entails.trans ?_ hnext
  ipm enter as [pers hP, hR]
  ipm have [[hctx, hctx2], hjtP] from hyp hP
  ipm goal split left [hctx]
  · ipm goal exact hctx
  · ipm goal exact hR

/-! ## 12. Shared V5 Group Helpers (`base`, `errOk`, `v5_reclaim`, `v5_opt_dealloc`, `v5_clone_vec_fast`) -/

@[expose] def StatesV5Ctx.base {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn) (pa sa : Nat) : SepProp :=
  ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
    ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa

@[expose] def StatesV5Ctx.errOk {F onExit pl ctx} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {fn : V4Fn} (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) fn)
    (err : Error) (pa sa : Nat) : Prop :=
  States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) ∧
    c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa ∧
    c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa

theorem v5_pull_acc_step {Δs ΔR rem : AtomSep.IPM.Env SepProp} {pAcc p : SepProp}
    (h1 : Δs.interp ⊢ pAcc ∗ ΔR.interp) (h2 : ΔR.interp ⊢ p ∗ rem.interp) :
    Δs.interp ⊢ (pAcc ∗ p) ∗ rem.interp :=
  h1.trans ((sepConj_mono_right _ h2).trans (Entails.of_eq (sepConj_assoc _ _ _).symm))

theorem v5_ptsTo_to_uninit_len (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact ptsTo_uninit_of_full addr bs

theorem v5_bupd_lift (P Q : SepProp) (h : P ⊢ Q) : P ⊢ |==> Q :=
  h.trans (AtomSep.bupd_intro Q)

theorem v5_uninit_merge_entails (P Q : SepProp) (a1 a2 : BitVec 64) (n1 n2 n3 : Nat)
    (h1 : P ⊢ ptsToUninit a1 n1) (h2 : Q ⊢ ptsToUninit a2 n2)
    (ha : a2 = a1 + BitVec.ofNat 64 n1) (hm : n1 + n2 = n3) (hle : n3 ≤ 2 ^ 64) :
    (P ∗ Q) ⊢ ptsToUninit a1 n3 := by
  subst ha; subst hm
  exact (sepConj_mono h1 h2).trans (Entails.of_eq (ptsToUninit_add hle).symm)

theorem v5_bupd_merge_uninit (P Q : SepProp) (a1 a2 : BitVec 64) (n1 n2 n3 : Nat)
    (h1 : P ⊢ |==> ptsToUninit a1 n1) (h2 : Q ⊢ |==> ptsToUninit a2 n2)
    (ha : a2 = a1 + BitVec.ofNat 64 n1) (hm : n1 + n2 = n3) (hle : n3 ≤ 2 ^ 64) :
    (P ∗ Q) ⊢ |==> ptsToUninit a1 n3 := by
  subst ha; subst hm
  exact (bupd_sep h1 h2).trans (AtomSep.bupd_mono (Entails.of_eq (ptsToUninit_add hle).symm))

theorem v5_elim_spatial_entails (name : String) (Δp Δs rem : AtomSep.IPM.Env SepProp) (p outP Q : SepProp)
    (hpull : Δs.interp ⊢ p ∗ rem.interp) (hEnt : p ⊢ outP)
    (hNext : AtomSep.IPM.EnvsEntails Δp (.node rem (.leaf name outP)) Q) :
    AtomSep.IPM.EnvsEntails Δp Δs Q := by
  dsimp only [AtomSep.IPM.EnvsEntails, AtomSep.IPM.Env.interp] at hNext ⊢
  exact (sepConj_mono_right _ (hpull.trans ((sepConj_mono_left _ hEnt).trans
    (Entails.of_eq (sepConj_comm _ _))))).trans hNext

theorem v5_elim_spatial_bupd_entails (name : String) (Δp Δs rem : AtomSep.IPM.Env SepProp) (p outP Q : SepProp)
    [inst : AtomSep.IPM.ElimBupd Q]
    (hpull : Δs.interp ⊢ p ∗ rem.interp) (hEnt : p ⊢ |==> outP)
    (hNext : AtomSep.IPM.EnvsEntails Δp (.node rem (.leaf name outP)) Q) :
    AtomSep.IPM.EnvsEntails Δp Δs Q := by
  dsimp only [AtomSep.IPM.EnvsEntails, AtomSep.IPM.Env.interp] at hNext ⊢
  exact (sepConj_mono_right _ (hpull.trans ((sepConj_mono_left _ hEnt).trans
    ((AtomSep.bupd_frame_r _ _).trans (AtomSep.bupd_mono (Entails.of_eq (sepConj_comm _ _))))))).trans
    ((AtomSep.bupd_frame_l _ _).trans ((AtomSep.bupd_mono hNext).trans inst.elim_bupd))

theorem v5_elimBupd_wpBlockTerm_of_blk {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bid : BlockId} {args : List Val} {blk : V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    (hOps : AtomSep.IPM.ElimBupd (wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx bid
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit) post tailPost blk.term env'))) :
    AtomSep.IPM.ElimBupd (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args) := ⟨by
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]; rw [hBlk, arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [emp_sepConj]
  exact hOps.elim_bupd⟩

section V5ReclaimMeta

open Lean Meta Elab Tactic

private meta def v5UnfoldMemHead (p : Expr) : MetaM (Option (Bool × Expr × Nat × Expr)) := do
  let mut cur := p.consumeMData
  for _ in [:4] do
    match cur.getAppFnArgs with
    | (``AtomSep.ptsToUninit, #[addr, nExpr]) =>
      if let some n := v5ParseNatLit? nExpr then
        return some (false, addr, n, mkApp (mkConst ``AtomSep.Entails.rfl) p)
      if let some n := v5ParseNatLit? (← whnf nExpr) then
        return some (false, addr, n, mkApp (mkConst ``AtomSep.Entails.rfl) p)
      return none
    | (``AtomSep.ptsTo, #[addr, dq, bs]) =>
      if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
        if let some (n, hlen) ← v5ProveListLen bs then
          return some (true, addr, n, mkApp4 (mkConst ``v5_ptsTo_to_uninit_len) addr bs (mkNatLit n) hlen)
      return none
    | _ =>
      let some next ← unfoldDefinition? cur | break
      cur := next.consumeMData
  return none

theorem v5_goal_intro_bupd (Δp Δs : AtomSep.IPM.Env AtomSep.SepProp) (Q : SepProp)
    [h : AtomSep.IPM.ElimBupd Q]
    (hbody : AtomSep.IPM.EnvsEntails Δp Δs (|==> Q)) :
    AtomSep.IPM.EnvsEntails Δp Δs Q :=
  hbody.trans h.elim_bupd

private meta def mkAtomSepElimBupd (p : Expr) : Expr :=
  mkApp3 (mkConst ``AtomSep.IPM.ElimBupd) (mkConst ``AtomSep.SepProp)
    (mkConst ``AtomSep.IPM.instIpmLogicAtomSep) p

private meta partial def v5SynthElimBupdFuel (fuel : Nat) (Q : Expr) : MetaM (Option Expr) := do
  if let .some inst ← trySynthInstance (mkAtomSepElimBupd Q) then
    return some inst
  if fuel == 0 then return none
  let mut Qw := Q.consumeMData
  if Qw.isAppOf ``SWP then
    if let some q' ← unfoldDefinition? Qw then Qw := q'.consumeMData
  match Qw.getAppFnArgs with
  | (``ProofLib.V4.wpOps, #[_, arch, lm, envCtx, cfg, ab, onExit, ops, env, k]) =>
    if !arch.consumeMData.isAppOf ``ProofLib.Arm64.V4.arm64V4Arch then return none
    if !lm.consumeMData.isConstOf ``ProofLib.V4.LeakModel.erased then return none
    let opsW ← whnfR ops.consumeMData
    match opsW.getAppFnArgs with
    | (``List.nil, _) =>
      let kEnv := k.beta #[env]
      let some hK ← v5SynthElimBupdFuel fuel kEnv | return none
      return some (mkAppN (mkConst ``ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_nil)
        #[arch, lm, envCtx, cfg, ab, onExit, env, k, hK])
    | (``List.cons, #[_, op, rest]) =>
      let opW ← whnfR op.consumeMData
      match opW.getAppFnArgs with
      | (``ProofLib.V4.Op.pure, #[pop, argVars]) =>
        let symAddrFn := mkApp2 (mkConst ``ProofLib.V4.V4Arch.symAddr) (mkConst ``AtomSep.SepProp) arch
        let tlsBaseFn := mkApp2 (mkConst ``ProofLib.V4.V4Arch.tlsBase) (mkConst ``AtomSep.SepProp) arch
        let argsVal := mkApp2 (mkConst ``ProofLib.V4.envGetList) env argVars
        let evalVal := mkAppN (mkConst ``ProofLib.V4.evalCorePureOp)
          #[mkApp symAddrFn envCtx, ab, mkApp tlsBaseFn cfg, pop, argsVal]
        let env' := mkApp3 (mkConst ``List.cons [0]) (mkConst ``ProofLib.V4.Val) evalVal env
        let restWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
          #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, ab, onExit, rest, env', k]
        let some hRest ← v5SynthElimBupdFuel fuel restWp | return none
        return some (mkAppN (mkConst ``ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure)
          #[envCtx, cfg, ab, onExit, pop, argVars, rest, env, k, hRest])
      | (``ProofLib.V4.Op.undef, #[ty]) =>
        withLocalDeclD `_v (mkConst ``ProofLib.V4.Val) fun v => do
          let env' := mkApp3 (mkConst ``List.cons [0]) (mkConst ``ProofLib.V4.Val) v env
          let restWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
            #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, ab, onExit, rest, env', k]
          let some hRest ← v5SynthElimBupdFuel fuel restWp | return none
          let hFun ← mkLambdaFVars #[v] hRest
          return some (mkAppN (mkConst ``ProofLib.Arm64.V5.instElimBupdArm64WpOpsUndef)
            #[envCtx, cfg, ab, onExit, ty, rest, env, k, hFun])
      | _ => return none
    | _ => return none
  | (``ProofLib.V4.wpTerm, #[propTy, arch, lm, envCtx, blkId, jump, post, tailPost, term, env]) =>
    if !lm.consumeMData.isConstOf ``ProofLib.V4.LeakModel.erased then return none
    let termW ← whnfR term.consumeMData
    match termW.getAppFnArgs with
    | (``ProofLib.V4.Term.br, #[tgt, argVars]) =>
      let argsExpr := mkApp2 (mkConst ``ProofLib.V4.envGetList) env argVars
      let some hJump ← v5SynthElimBupdFuel fuel (jump.beta #[tgt, argsExpr]) | return none
      return some (mkAppN (mkConst ``ProofLib.Core.V5.instElimBupdWpTermBr)
        #[propTy, arch, envCtx, blkId, jump, post, tailPost, tgt, argVars, env, hJump])
    | (``ProofLib.V4.Term.condBr, #[condVar, tb, tArgs, eb, eArgs]) =>
      let tExpr := mkApp2 (mkConst ``ProofLib.V4.envGetList) env tArgs
      let eExpr := mkApp2 (mkConst ``ProofLib.V4.envGetList) env eArgs
      let some hT ← v5SynthElimBupdFuel fuel (jump.beta #[tb, tExpr]) | return none
      let some hE ← v5SynthElimBupdFuel fuel (jump.beta #[eb, eExpr]) | return none
      return some (mkAppN (mkConst ``ProofLib.Core.V5.instElimBupdWpTermCondBr)
        #[propTy, arch, envCtx, blkId, jump, post, tailPost, condVar, tb, tArgs, eb, eArgs, env, hT, hE])
    | (``ProofLib.V4.Term.ret, #[retVars]) =>
      let rExpr := mkApp2 (mkConst ``ProofLib.V4.envGetList) env retVars
      let some hPost ← v5SynthElimBupdFuel fuel (post.beta #[rExpr]) | return none
      return some (mkAppN (mkConst ``ProofLib.Core.V5.instElimBupdWpTermRet)
        #[propTy, arch, envCtx, blkId, jump, post, tailPost, retVars, env, hPost])
    | _ => return none
  | (``ProofLib.V4.wpBlockTerm, #[_, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, blkArgs]) =>
    if !arch.consumeMData.isAppOf ``ProofLib.Arm64.V4.arm64V4Arch then return none
    if !lm.consumeMData.isConstOf ``ProofLib.V4.LeakModel.erased then return none
    let fnW ← whnfR fnExpr.consumeMData
    let (``ProofLib.V4.L2.raiseFn, #[_, fn1Live, _]) := fnW.getAppFnArgs | return none
    let fn1LiveW ← whnfR fn1Live.consumeMData
    let (``ProofLib.V4.V4Fn.mk, #[_, _, _, blocksLive]) := fn1LiveW.getAppFnArgs | return none
    let (``mapIdxFast, #[_, _, fDead, _, blocks1]) := blocksLive.consumeMData.getAppFnArgs | return none
    let (``markDeadBlock, #[deadIds]) := fDead.consumeMData.getAppFnArgs | return none
    let (``ProofLib.V4.V4Fn.blocks, #[fn1]) := blocks1.consumeMData.getAppFnArgs | return none
    let lookup1 ← mkAppM ``GetElem?.getElem? #[blocks1, blkId]
    let lookup1W ← withTransparency .default <| whnf lookup1
    let (``Option.some, #[_, b1Raw]) := lookup1W.consumeMData.getAppFnArgs | return none
    let b1 ← reduce b1Raw (skipTypes := true) (skipProofs := true)
    let b2 ← reduce (mkApp3 (mkConst ``ProofLib.V4.L2.raiseBlock)
      (mkConst ``ProofLib.V4.LeakModel.erased) (mkConst ``ProofLib.V4.L2.L2Hints.default) b1)
      (skipTypes := true) (skipProofs := true)
    let hLive ← mkEqRefl (mkConst ``Bool.false)
    let h1 ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``ProofLib.V4.V4Block) b1)
    let h2 ← mkEqRefl b2
    let hBlk := mkAppN (mkConst ``raiseFn_markDead_getElem?) #[fn1, deadIds, blkId, b1, b2, hLive, h1, h2]
    let valTy := mkConst ``ProofLib.V4.Val
    let listValTy := mkApp (mkConst ``List [0]) valTy
    let revArgs := mkApp2 (mkConst ``List.reverse [0]) valTy blkArgs
    let jumpFn := mkAppN (mkConst ``ProofLib.V4.wpBlockTerm)
      #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
    let b2W ← whnfR b2
    let (``ProofLib.V4.V4Block.mk, #[_, ops2, term2]) := b2W.getAppFnArgs | return none
    let kExpr := Expr.lam `env' listValTy
      (mkAppN (mkConst ``ProofLib.V4.wpTerm)
        #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, blkId, jumpFn, post, tailPost, term2, Expr.bvar 0]) .default
    let bodyWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
      #[mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, ab, onExit, ops2, revArgs, kExpr]
    let some hOps ← v5SynthElimBupdFuel (fuel - 1) bodyWp | return none
    return some (mkAppN (mkConst ``v5_elimBupd_wpBlockTerm_of_blk)
      #[envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, blkArgs, b2, hBlk, hOps])
  | _ => return none

elab "v5_bupd_goal" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q) ← v5ParseGoal? ty | throwError "v5_bupd_goal: not an IPM goal"
    let some inst ← v5SynthElimBupdFuel 6 Q
      | throwError "v5_bupd_goal: failed to synthesize ElimBupd for goal {Q}"
    let bupdQ := mkApp (mkConst ``AtomSep.bupd) Q
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs bupdQ)
    g.assign (mkAppN (mkConst ``v5_goal_intro_bupd) #[Δp, Δs, Q, inst, nextMv])
    replaceMainGoal [nextMv.mvarId!]

macro "v5_bupd_with " t:tactic : tactic =>
  `(tactic| (v5_bupd_goal; $t; ipm goal apply by (AtomSep.bupd_intro _)))

elab "v5_reclaim " "[" names:ident* "]" " => " out:ident : tactic => do
  if names.isEmpty then throwError "v5_reclaim: expected at least one hypothesis"
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q) ← v5ParseGoal? ty | throwError "v5_reclaim: not an IPM goal"
    let mkUninit (a : Expr) (n : Nat) := mkApp2 (mkConst ``AtomSep.ptsToUninit) a (mkNatLit n)
    let mut ΔR := Δs
    let mut hcur := mkNatLit 0
    let mut pAcc := mkNatLit 0
    let mut baseAddr := mkNatLit 0
    let mut totLen : Nat := 0
    let mut usedBupd := false
    let mut hAcc := mkNatLit 0
    for i in [:names.size] do
      let target := names[i]!.getId.eraseMacroScopes.toString
      let some (p, rem, hpullEq) ← AtomSep.IPM.Engine.pullEnvNameCtx? ctx ΔR target
        | throwError "v5_reclaim: spatial hypothesis '{target}' not found"
      let hpull ← mkAppM ``AtomSep.Entails.of_eq #[hpullEq]
      let some (isBupd, addr, len, hPiece) ← v5UnfoldMemHead p
        | throwError "v5_reclaim: '{target}' is not a known-length ptsTo/ptsToUninit: {p}"
      if i == 0 then
        hcur := hpull; pAcc := p; baseAddr := addr; totLen := len; usedBupd := isBupd; hAcc := hPiece
      else
        hcur := mkAppN (mkConst ``v5_pull_acc_step) #[Δs, ΔR, rem, pAcc, p, hcur, hpull]
        let bvTy := mkApp (mkConst ``BitVec) (mkNatLit 64)
        let expected := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bvTy bvTy bvTy
          (mkApp2 (mkConst ``instHAdd [0]) bvTy (mkApp (mkConst ``BitVec.instAdd) (mkNatLit 64)))
          baseAddr (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit totLen))
        let some ha ← v5ProveAddrEq addr expected
          | throwError "v5_reclaim: '{target}' at {addr} not contiguous with {baseAddr} + {totLen}"
        let newLen := totLen + len
        if newLen > v5M64 then throwError "v5_reclaim: total length overflow"
        let hm ← mkEqRefl (mkNatLit newLen)
        let hle ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit newLen, mkNatLit v5M64])
        if !usedBupd && !isBupd then
          hAcc := mkAppN (mkConst ``v5_uninit_merge_entails)
            #[pAcc, p, baseAddr, addr, mkNatLit totLen, mkNatLit len, mkNatLit newLen, hAcc, hPiece, ha, hm, hle]
        else
          let h1 := if usedBupd then hAcc else mkApp3 (mkConst ``v5_bupd_lift) pAcc (mkUninit baseAddr totLen) hAcc
          let h2 := if isBupd then hPiece else mkApp3 (mkConst ``v5_bupd_lift) p (mkUninit addr len) hPiece
          usedBupd := true
          hAcc := mkAppN (mkConst ``v5_bupd_merge_uninit)
            #[pAcc, p, baseAddr, addr, mkNatLit totLen, mkNatLit len, mkNatLit newLen, h1, h2, ha, hm, hle]
        pAcc := mkApp2 (mkConst ``AtomSep.sepConj) pAcc p
        totLen := newLen
      ΔR := rem
    let outP := mkUninit baseAddr totLen
    let outName := out.getId.eraseMacroScopes.toString
    let nextΔs := ctx.mkEnvNode ΔR (ctx.mkEnvLeaf (mkStrLit outName) outP)
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp nextΔs Q)
    if !usedBupd then
      g.assign (mkAppN (mkConst ``v5_elim_spatial_entails)
        #[mkStrLit outName, Δp, Δs, ΔR, pAcc, outP, Q, hcur, hAcc, nextMv])
    else
      let some inst ← v5SynthElimBupdFuel 6 Q
        | throwError "v5_reclaim: failed to synthesize ElimBupd for goal {Q}"
      g.assign (mkAppN (mkConst ``v5_elim_spatial_bupd_entails)
        #[mkStrLit outName, Δp, Δs, ΔR, pAcc, outP, Q, inst, hcur, hAcc, nextMv])
    replaceMainGoal [nextMv.mvarId!]

end V5ReclaimMeta

macro "v5_opt_dealloc " m:term "," ptr:term "," cap:term ","
    pa:term "," sa:term "," hD:ident "," hheap:ident "," h63:term "," hne:term " => " k:tactic : tactic =>
  `(tactic| (
    by_cases _hc : $cap = 0
    · ipm have pure _hTriv consuming [$hD:ident] by ((ite_emp_eq_zero _hc).trans (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true _hc); $k
    · ipm have [_hu, _hblk] consuming [$hD:ident] by (ite_emp_ne_zero _hc)
      v5_br_false (ofNat64_beq_zero_false $h63 _hc)
      v5_auto_ops
      v5_call_dealloc $m, $ptr, $cap, $pa, $sa, _hu, _hblk, $hheap:ident, $hne
      v5_auto_steps; v5_jump_fast; $k))

macro "v5_opt_dealloc_ite " m:term "," ptr:term "," bs:term "," cap:term ","
    vp:term "," pa:term "," sa:term "," hB:ident "," hheap:ident " => " k:tactic : tactic =>
  `(tactic| (
    by_cases _hc : $cap = 0
    · ipm have pure _hTriv consuming [$hB:ident] by
        ((show IteBuf $m $ptr $bs $cap ⊢ emp by dsimp only [IteBuf]; simp only [_hc, ↓reduceIte]; exact Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true _hc); $k
    · v5_br_false (ofNat64_beq_zero_false ($vp).hc63 _hc)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := deallocV5Spec $m $ptr $cap $pa $sa) ⟨$ptr, $cap, $pa, $sa, rfl⟩)
      ipm goal split left [$hB:ident, $hheap:ident]
      · dsimp only [deallocV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
        ipm update _hU consuming [$hB:ident] by (iteBuf_to_uninit $m $ptr $bs $cap $vp)
        ipm have [_hu, _hblk] consuming [_hU] by (ite_emp_ne_zero _hc)
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, ($vp).hne⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [deallocV5Spec]
      ipm have [pure _hrets, $hheap:ident] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast; $k))

macro "v5_opt_dealloc_cloned " m:term "," dst:term "," bs:term ","
    pa:term "," sa:term "," hC:ident "," hheap:ident " => " k:tactic : tactic =>
  `(tactic| (
    by_cases _hc : ($bs).length = 0
    · ipm have pure _hTriv consuming [$hC:ident] by
        ((show ClonedVecBuf $m $dst $bs ⊢ emp by
            dsimp only [ClonedVecBuf]; simp only [_hc, ↓reduceIte]; exact pure_sepConj_elim_left fun _ => Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true _hc); $k
    · ipm have [pure _hP, [_hBs, _hBlk]] consuming [$hC:ident] by
        (show ClonedVecBuf $m $dst $bs ⊢
            ⌜$dst ≠ 0#64 ∧ ($dst).toNat + ($bs).length ≤ 2 ^ 64 ∧ ($bs).length < 2 ^ 63⌝ ∗
              ptsTo $dst .full $bs ∗ ($m).Block $dst ($bs).length by
          dsimp only [ClonedVecBuf]; simp only [_hc, ↓reduceIte]; exact Entails.rfl)
      v5_br_false (ofNat64_beq_zero_false _hP.2.2 _hc)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := deallocV5Spec $m $dst ($bs).length $pa $sa) ⟨$dst, ($bs).length, $pa, $sa, rfl⟩)
      ipm goal split left [_hBs, _hBlk, $hheap:ident]
      · dsimp only [deallocV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
        ipm update _hu consuming [_hBs] by (ptsTo_uninit_of_full $dst $bs)
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, _hP.1⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [deallocV5Spec]
      ipm have [pure _hrets, $hheap:ident] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast; $k))

macro "v5_clone_vec_fast " m:term "," ptr:term "," bs:term "," cap:term ","
    vp:term "," pa:term "," sa:term "," hheap:ident "," hsrc:ident ","
    hleMax:term "," hpa:term "," hsa:term ","
    dst:ident "," hC:ident " => " k:tactic : tactic =>
  `(tactic| (
    by_cases _hlen0 : ($bs).length = 0
    · v5_br_true (ofNat64_beq_zero_true _hlen0)
      v5_step_jmp
      try rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
      ipm have $hC:ident by (clonedVecBuf_empty $m $bs _hlen0)
      let $dst:ident : BitVec 64 := 1#64
      ipm have $hheap:ident consuming [$hheap:ident] by
        (Entails.of_eq (congrArg₂ ($m).Heap
          (show $pa = $pa - optAllocPhysCost ($bs).length by simp [optAllocPhysCost, _hlen0])
          (show $sa = $sa - optAllocSlotsCost ($bs).length by simp [optAllocSlotsCost, _hlen0])))
      $k
    · v5_br_false (ofNat64_beq_zero_false (by have := ($vp).hle; have := ($vp).hc63; omega) _hlen0)
      have _hc63 : ($bs).length < 2 ^ 63 := by have := ($vp).hle; have := ($vp).hc63; omega
      have _hcNe : $cap ≠ 0 := by have := ($vp).hle; omega
      have _hreq : (BitVec.ofNat 64 ($bs).length).toNat = ($bs).length := by
        simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have _hpa1 : optAllocPhysCost ($bs).length = mallocPhysCost ($bs).length := by simp [optAllocPhysCost, _hlen0]
      have _hsa1 : optAllocSlotsCost ($bs).length = mallocSlotsCost ($bs).length := by simp [optAllocSlotsCost, _hlen0]
      have _hpa' : mallocPhysCost ($bs).length ≤ $pa := by rw [← _hpa1]; exact $hpa
      have _hsa' : mallocSlotsCost ($bs).length ≤ $sa := by rw [← _hsa1]; exact $hsa
      v5_auto_ops; v5_call_shim; v5_auto_steps
      v5_call_alloc $m, $pa, $sa, $hheap:ident,
        ⟨by rw [_hreq]; omega, by rw [_hreq]; exact $hleMax, by decide,
         by rw [_hreq]; simp; omega,
         by rw [_hreq]; exact _hpa', by rw [_hreq]; exact _hsa'⟩,
        $dst:ident, _hretP, _hdstU, _hdstBlk
      rcases _hretP with ⟨_, _hretNe, _, _, _hretBnd⟩
      v5_auto_steps
      have _hfl : ($dst:ident == 0#64) = false := by simp [_hretNe]
      v5_br_false _hfl
      v5_auto_ops
      ipm have [_hsrcBs, _hsrcTail] consuming [$hsrc:ident] by (iteBuf_open_ne $m $ptr $bs $cap _hcNe)
      v5_call_memcpy $bs, _hdstU, _hsrcBs, _hreq.symm, _hretBnd,
        (by rw [_hreq]; have := ($vp).hbnd; have := ($vp).hle; omega)
      v5_auto_steps; v5_jump_fast
      rw [_hreq] at _hretBnd ⊢
      ipm have $hsrc:ident consuming [_hsrcBs, _hsrcTail] by (iteBuf_close_ne $m $ptr $bs $cap _hcNe)
      ipm have $hC:ident consuming [_hdstU, _hdstBlk] by
        (clonedVecBuf_nonempty $m $dst:ident $bs _hlen0 _hretNe _hretBnd _hc63)
      ipm have $hheap:ident consuming [$hheap:ident] by
        (Entails.of_eq (congrArg₂ ($m).Heap
          (show $pa - mallocPhysCost ($bs).length = $pa - optAllocPhysCost ($bs).length by rw [_hpa1])
          (show $sa - mallocSlotsCost ($bs).length = $sa - optAllocSlotsCost ($bs).length by rw [_hsa1])))
      $k))

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
