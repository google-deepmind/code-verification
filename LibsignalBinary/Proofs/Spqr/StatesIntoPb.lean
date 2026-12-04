/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.VDec.IR.WP
import ProofLib.VDec.IR.Focus
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesIntoPbBranchHelpers
import LibsignalBinary.Proofs.Spqr.StatesIntoPbWordsBase
import GeneratedLean.VDec.SpqrStatesIntoPbDecomp

/-!
# SPQR `States::into_pb` VDec Proof & Top-Level `AbiCallOk` Contracts (`StatesIntoPb`)

Verifies `spqr::v1::chunked::states::serialize::States::into_pb` (`615` ARM64 instructions,
acyclic `sret` `x8`/`x0`) via `v0.74.0` VDec `IRReaches` over
`GeneratedLean.VDec.SpqrStatesIntoPbDecomp.spqrStatesIntoPbIR`, lifted to `Carbon.AbiCallOk` via
`liftFnAtom_abi_sret_sound_alloca1_mat160`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.StatesIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs emp
  ptsTo ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_elim_left sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left affine_elim
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrStatesIntoPbSym extMemcpySym
  SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn PolyDecoderOwn
  ProtoPolyEncoderOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderTag64Own polyEncoderTag64Own_entails_polyEncoderOwn
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn UnchunkedEkSentOwn
  UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn
  StatesOwn statesIntoPbSpec polyEncoderIntoPbCallSpec polyDecoderIntoPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (
  statesIntoPbAtom statesIntoPbJtAtom polyEncoderIntoPbAtom polyDecoderIntoPbAtom
  SpqrStatesIntoPbPlacement optAllocPhysCost optAllocSlotsCost
  statesIntoPbPhysNeed statesIntoPbSlotsNeed statesIntoPbStackNeed
  statesIntoPbCt1Bounded StatesIntoPbDeps
)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBranchHelpers (
  add_bound_le add_align8_le
  relocatable_protoPolyEncoderOwn relocatable_protoPolyDecoderOwn
  irReaches_reloc_focus wpOps_reloc_focus
  bs_words2 bs_words3 bs_words4 bs_words5 bs_words6 bs_words7
  ptsTo_append_u64 ptsTo_split_u64_3 ptsTo_split_u64_4 ptsTo_split_u64_5
  ptsTo_split_u64_6 ptsTo_split_u64_7
  liftFnAtom_abi_sret_sound_alloca1_mat160
)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbWordsBase (
  pack_pb_keysUnsampled pack_pb_keysSampled pack_pb_headerSent pack_pb_ct1Received
  pack_pb_ekSentCt1Received pack_pb_noHeaderReceived pack_pb_headerReceived
  pack_pb_ct1Sampled pack_pb_ekReceivedCt1Sampled pack_pb_ct1Acknowledged pack_pb_ct2Sampled
)
open LibsignalBinary.Generated.Spqr (
  rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom
)
open GeneratedLean.VDec.SpqrStatesIntoPbDecomp (
  spqrStatesIntoPbMachCFG spqrStatesIntoPbHints spqrStatesIntoPbIR
  spqrStatesIntoPb_decompiled spqrStatesIntoPb_all64
)
open VDec.IR (
  Val IRCallSpec CalleeEnv AllocaId AllocaBaseOk IRReaches wpOps wpSwitch
  wpOps_call0 wpOps_call1 wpOps_load16_u32_slice wpOps_nil_switch_intro
)
open VDec.Lift (
  CalleeAbiEnv abiCallSpec abiCallPostSret calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom OnlyArgsRets OnlyArgsRetsSret abiCallOk_conseq_ctx
)

/-! ## 1. Callee Environment, VDec Spec, & Word Split/Merge Helpers -/

private abbrev statesIntoPbMcs
    (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat) : Nat :=
  Nat.max 16 (Nat.max (Nat.max encStackNeed decStackNeed)
    (Nat.max allocStackNeed deallocStackNeed))

private def statesIntoPbCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl)
    (encPhys : PolyEncoder → Nat) (encSlots : PolyEncoder → Nat)
    (decPhys : PolyDecoder → Nat) (decSlots : PolyDecoder → Nat)
    (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat) : CalleeEnv :=
  calleeEnvOfList pl spqrStatesIntoPbMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed),
    fun s => ∃ ptr req pa sa,
      s = abiCallSpec 3 0 (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ bs, s = abiCallSpec 3 1 (memcpyUninitSpec .full bs),
    fun s => ∃ outPtr srcPtr enc pa sa,
      outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ outPtr.toNat % 8 = 0 ∧
      srcPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ srcPtr.toNat % 8 = 0 ∧
      s = abiCallSpec 2 0 (polyEncoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr enc
        pa sa (encPhys enc) (encSlots enc) encStackNeed),
    fun s => ∃ outPtr srcPtr dec pa sa,
      outPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ outPtr.toNat % 8 = 0 ∧
      srcPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ srcPtr.toNat % 8 = 0 ∧
      s = abiCallSpec 2 0 (polyDecoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr dec
        pa sa (decPhys dec) (decSlots dec) decStackNeed),
    fun _ => False
  ]

private theorem states_into_pb_no_veneers {pl : LinkPlacement}
    (hpl : SpqrStatesIntoPbPlacement pl) :
    ∀ r ∈ statesIntoPbAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt statesIntoPbAtom.id r.offset = none := by
  have hoffs : ∀ r ∈ statesIntoPbAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ [0x09c, 0x0f8, 0x174, 0x1ac, 0x1bc, 0x1d0, 0x1f0, 0x24c, 0x258, 0x328,
        0x37c, 0x3e4, 0x464, 0x494, 0x4e8, 0x53c, 0x5c4, 0x6ac, 0x6b4, 0x6c4, 0x6d8,
        0x6e4, 0x6f4, 0x708, 0x758, 0x76c, 0x830, 0x840, 0x84c, 0x910, 0x920] := by
    decide
  intro r hr hk
  have ho := hoffs r hr hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_09c
  · exact hpl.ven_0f8
  · exact hpl.ven_174
  · exact hpl.ven_1ac
  · exact hpl.ven_1bc
  · exact hpl.ven_1d0
  · exact hpl.ven_1f0
  · exact hpl.ven_24c
  · exact hpl.ven_258
  · exact hpl.ven_328
  · exact hpl.ven_37c
  · exact hpl.ven_3e4
  · exact hpl.ven_464
  · exact hpl.ven_494
  · exact hpl.ven_4e8
  · exact hpl.ven_53c
  · exact hpl.ven_5c4
  · exact hpl.ven_6ac
  · exact hpl.ven_6b4
  · exact hpl.ven_6c4
  · exact hpl.ven_6d8
  · exact hpl.ven_6e4
  · exact hpl.ven_6f4
  · exact hpl.ven_708
  · exact hpl.ven_758
  · exact hpl.ven_76c
  · exact hpl.ven_830
  · exact hpl.ven_840
  · exact hpl.ven_84c
  · exact hpl.ven_910
  · exact hpl.ven_920

private theorem states_into_pb_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : StatesIntoPbDeps onExit pl ctx m)
    (hpl : SpqrStatesIntoPbPlacement pl) :
    CalleeAbiEnv onExit statesIntoPbAtom pl ctx
      (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed)
      spqrStatesIntoPbMachCFG.symSigs
      (statesIntoPbCallees pl m deps.encPhys deps.encSlots deps.decPhys deps.decSlots
        deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed)
      spqrStatesIntoPbMachCFG.sretSyms := by
  have hnv := states_into_pb_no_veneers hpl
  apply calleeAbiEnv_ofList
  intro i P hget
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hget
  · subst hget
    exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) (argCount := 2) (retCount := 1)
      rfl (fun r hr hk _ => hnv r hr hk) fun _ ⟨pa, sa, hs⟩ =>
        ⟨rdlAllocSpec m.Heap m.Block pa sa deps.allocStackNeed, hs, {},
          le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
          deps.alloc_ok pa sa⟩
  · subst hget
    exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) (argCount := 3) (retCount := 0)
      rfl (fun r hr hk _ => hnv r hr hk) fun _ ⟨ptr, req, pa, sa, hs⟩ =>
        ⟨freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deps.deallocStackNeed, hs, {},
          le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
          deps.dealloc_ok ptr req pa sa⟩
  · subst hget
    exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) (argCount := 0) (retCount := 0)
      rfl (fun r hr hk _ => hnv r hr hk) fun _ hs =>
        ⟨rustNoAllocShimSpec, hs, {}, by dsimp [rustNoAllocShimSpec]; omega, deps.shim_ok⟩
  · subst hget
    exact calleeEntryOk_abi (symId := 3) (symName := extMemcpySym) (argCount := 3) (retCount := 1)
      rfl (fun r hr hk _ => hnv r hr hk) fun _ ⟨bs, hs⟩ =>
        ⟨memcpyUninitSpec .full bs, hs, {}, by dsimp [memcpyUninitSpec]; omega, deps.memcpy_ok bs⟩
  · subst hget
    exact calleeEntryOk_abi_atom (symId := 4) (calleeId := polyEncoderIntoPbAtom.id)
      (argCount := 2) (retCount := 0) rfl (fun r hr hk _ => hnv r hr hk)
      fun _ ⟨outPtr, srcPtr, enc, pa, sa, ho, hoa, hs_, hsa, hs⟩ =>
        ⟨polyEncoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr enc pa sa
            (deps.encPhys enc) (deps.encSlots enc) deps.encStackNeed, hs, {},
          le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
          deps.enc_into_pb_ok outPtr srcPtr enc pa sa ho hoa hs_ hsa⟩
  · subst hget
    exact calleeEntryOk_abi_atom (symId := 5) (calleeId := polyDecoderIntoPbAtom.id)
      (argCount := 2) (retCount := 0) rfl (fun r hr hk _ => hnv r hr hk)
      fun _ ⟨outPtr, srcPtr, dec, pa, sa, ho, hoa, hs_, hsa, hs⟩ =>
        ⟨polyDecoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr dec pa sa
            (deps.decPhys dec) (deps.decSlots dec) deps.decStackNeed, hs, {},
          le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
          deps.dec_into_pb_ok outPtr srcPtr dec pa sa ho hoa hs_ hsa⟩
  · subst hget
    exact fun _ _ _ _ _ h => False.elim h
  · simp at hget

private def statesIntoPbVDecSpec {F : ShaCompress}
    (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed mcs : Nat) : AbiSpec where
  stackNeed := 1520 + mcs
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0xe0 ∗
    StatesOwn block selfPtr .full st ∗
    heap physAvail slotsAvail ∗
    ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      V1StatePBOwn block sretPtr .full st.into_pb ∗
      ptsToUninit selfPtr 0x3a0 ∗
      heap physAfter slotsAfter

private abbrev statesIntoPbIRPost {F : ShaCompress}
    (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed mcs : Nat)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rv =>
    abiCallPostSret
      (statesIntoPbVDecSpec pl heap block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed mcs)
      [.i64 sretPtr, .i64 selfPtr] 0 rv ∗
    ptsToUninit (ab 0) 1424 ∗ emp

private theorem sepEx {α : Type*} {P : SepProp} {Φ : α → SepProp} (a : α) (h : P ⊢ Φ a) :
    P ⊢ ∃ₛ x, Φ x :=
  Entails.trans h (sepExists_intro Φ a)

private structure Init19 where
  u1 : BitVec 64
  u2 : BitVec 64
  u3 : BitVec 64
  u4 : BitVec 64
  u5 : BitVec 64
  u6 : BitVec 64
  u7 : BitVec 64
  u8 : BitVec 64
  u9 : BitVec 64
  u10 : BitVec 64
  u11 : BitVec 64
  u12 : BitVec 64
  u13 : BitVec 64
  u14 : BitVec 64
  u15 : BitVec 64
  u16 : BitVec 64
  u17 : BitVec 64
  u18 : BitVec 64
  u19 : BitVec 64

private def init152 (a : BitVec 64) (u : Init19) : SepProp :=
  ptsToU64 (a + 0x08#64) .full u.u1 ∗ ptsToU64 (a + 0x10#64) .full u.u2 ∗
  ptsToU64 (a + 0x18#64) .full u.u3 ∗ ptsToU64 (a + 0x20#64) .full u.u4 ∗
  ptsToU64 (a + 0x28#64) .full u.u5 ∗ ptsToU64 (a + 0x30#64) .full u.u6 ∗
  ptsToU64 (a + 0x38#64) .full u.u7 ∗ ptsToU64 (a + 0x40#64) .full u.u8 ∗
  ptsToU64 (a + 0x48#64) .full u.u9 ∗ ptsToU64 (a + 0x50#64) .full u.u10 ∗
  ptsToU64 (a + 0x58#64) .full u.u11 ∗ ptsToU64 (a + 0x60#64) .full u.u12 ∗
  ptsToU64 (a + 0x68#64) .full u.u13 ∗ ptsToU64 (a + 0x70#64) .full u.u14 ∗
  ptsToU64 (a + 0x78#64) .full u.u15 ∗ ptsToU64 (a + 0x80#64) .full u.u16 ∗
  ptsToU64 (a + 0x88#64) .full u.u17 ∗ ptsToU64 (a + 0x90#64) .full u.u18 ∗
  ptsToU64 (a + 0x98#64) .full u.u19

private theorem init152_eq (a : BitVec 64) (u : Init19) :
    init152 a u =
      (ptsToU64 (a + 0x08#64) .full u.u1 ∗ ptsToU64 (a + 0x10#64) .full u.u2 ∗
       ptsToU64 (a + 0x18#64) .full u.u3 ∗ ptsToU64 (a + 0x20#64) .full u.u4 ∗
       ptsToU64 (a + 0x28#64) .full u.u5 ∗ ptsToU64 (a + 0x30#64) .full u.u6 ∗
       ptsToU64 (a + 0x38#64) .full u.u7 ∗ ptsToU64 (a + 0x40#64) .full u.u8 ∗
       ptsToU64 (a + 0x48#64) .full u.u9 ∗ ptsToU64 (a + 0x50#64) .full u.u10 ∗
       ptsToU64 (a + 0x58#64) .full u.u11 ∗ ptsToU64 (a + 0x60#64) .full u.u12 ∗
       ptsToU64 (a + 0x68#64) .full u.u13 ∗ ptsToU64 (a + 0x70#64) .full u.u14 ∗
       ptsToU64 (a + 0x78#64) .full u.u15 ∗ ptsToU64 (a + 0x80#64) .full u.u16 ∗
       ptsToU64 (a + 0x88#64) .full u.u17 ∗ ptsToU64 (a + 0x90#64) .full u.u18 ∗
       ptsToU64 (a + 0x98#64) .full u.u19) := rfl

private theorem ptsTo_split_init160 (a : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 160) :
    ptsTo a .full bs ⊢ ∃ₛ u0 : BitVec 64, ∃ₛ u : Init19, ptsToU64 a .full u0 ∗ init152 a u := by
  have h1 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
  rcases bs_words4 (bs := bs.take 32) (by simp; omega) with ⟨u0, u1, u2, u3, hu0⟩
  have h2 : bs.drop 32 = (bs.drop 32).take 32 ++ (bs.drop 32).drop 32 :=
    (List.take_append_drop 32 _).symm
  rcases bs_words4 (bs := (bs.drop 32).take 32) (by simp; omega) with ⟨u4, u5, u6, u7, hu4⟩
  have h3 : (bs.drop 32).drop 32 =
      ((bs.drop 32).drop 32).take 32 ++ ((bs.drop 32).drop 32).drop 32 :=
    (List.take_append_drop 32 _).symm
  rcases bs_words4 (bs := ((bs.drop 32).drop 32).take 32) (by simp; omega) with ⟨u8, u9, u10, u11, hu8⟩
  have h4 : ((bs.drop 32).drop 32).drop 32 =
      (((bs.drop 32).drop 32).drop 32).take 32 ++ (((bs.drop 32).drop 32).drop 32).drop 32 :=
    (List.take_append_drop 32 _).symm
  rcases bs_words4 (bs := (((bs.drop 32).drop 32).drop 32).take 32) (by simp; omega)
    with ⟨u12, u13, u14, u15, hu12⟩
  rcases bs_words4 (bs := (((bs.drop 32).drop 32).drop 32).drop 32) (by simp; omega)
    with ⟨u16, u17, u18, u19, hu16⟩
  let u : Init19 := ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19⟩
  have hsplit : ptsTo a .full bs = (ptsToU64 a .full u0 ∗ init152 a u) := by
    rw [init152_eq, h1, ptsTo_append (by simp; omega), hu0, ptsTo_split_u64_4,
        h2, ptsTo_append (by simp; omega), hu4, ptsTo_split_u64_4,
        h3, ptsTo_append (by simp; omega), hu8, ptsTo_split_u64_4,
        h4, ptsTo_append (by simp; omega), hu12, ptsTo_split_u64_4,
        hu16, ptsTo_split_u64_4]
    simp only [List.length_append, Carbon.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
    sep_perm
  rw [hsplit]
  exact sepEx u0 (sepEx u Entails.rfl)

private theorem ptsTo_merge_u64_28 (a : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 : BitVec 64) :
    (ptsToU64 a .full w0 ∗ ptsToU64 (a + 0x08#64) .full w1 ∗
     ptsToU64 (a + 0x10#64) .full w2 ∗ ptsToU64 (a + 0x18#64) .full w3 ∗
     ptsToU64 (a + 0x20#64) .full w4 ∗ ptsToU64 (a + 0x28#64) .full w5 ∗
     ptsToU64 (a + 0x30#64) .full w6 ∗ ptsToU64 (a + 0x38#64) .full w7 ∗
     ptsToU64 (a + 0x40#64) .full w8 ∗ ptsToU64 (a + 0x48#64) .full w9 ∗
     ptsToU64 (a + 0x50#64) .full w10 ∗ ptsToU64 (a + 0x58#64) .full w11 ∗
     ptsToU64 (a + 0x60#64) .full w12 ∗ ptsToU64 (a + 0x68#64) .full w13 ∗
     ptsToU64 (a + 0x70#64) .full w14 ∗ ptsToU64 (a + 0x78#64) .full w15 ∗
     ptsToU64 (a + 0x80#64) .full w16 ∗ ptsToU64 (a + 0x88#64) .full w17 ∗
     ptsToU64 (a + 0x90#64) .full w18 ∗ ptsToU64 (a + 0x98#64) .full w19 ∗
     ptsToU64 (a + 0xa0#64) .full w20 ∗ ptsToU64 (a + 0xa8#64) .full w21 ∗
     ptsToU64 (a + 0xb0#64) .full w22 ∗ ptsToU64 (a + 0xb8#64) .full w23 ∗
     ptsToU64 (a + 0xc0#64) .full w24 ∗ ptsToU64 (a + 0xc8#64) .full w25 ∗
     ptsToU64 (a + 0xd0#64) .full w26 ∗ ptsToU64 (a + 0xd8#64) .full w27) =
    ptsTo a .full
      ((leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
        (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))) ++
       ((leBytes64 w7 ++ (leBytes64 w8 ++ (leBytes64 w9 ++ (leBytes64 w10 ++
         (leBytes64 w11 ++ (leBytes64 w12 ++ leBytes64 w13)))))) ++
        ((leBytes64 w14 ++ (leBytes64 w15 ++ (leBytes64 w16 ++ (leBytes64 w17 ++
          (leBytes64 w18 ++ (leBytes64 w19 ++ leBytes64 w20)))))) ++
         (leBytes64 w21 ++ (leBytes64 w22 ++ (leBytes64 w23 ++ (leBytes64 w24 ++
          (leBytes64 w25 ++ (leBytes64 w26 ++ leBytes64 w27))))))))) := by
  rw [ptsTo_append (by simp), ptsTo_split_u64_7,
      ptsTo_append (by simp), ptsTo_split_u64_7,
      ptsTo_append (by simp), ptsTo_split_u64_7,
      ptsTo_split_u64_7]
  simp only [List.length_append, Carbon.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
  sep_perm

private theorem ptsTo_to_uninit_of_len {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by
  rw [← hlen]; exact ptsTo_uninit_of_full a bs

private theorem irReaches_bupd_ptsTo_uninit {fn callees ab post bid args P R tailPost}
    {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n)
    (hperm : P ⊢ ptsTo a .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : IRReaches fn callees ab post bid args (ptsToUninit a n ∗ R) tailPost) :
    IRReaches fn callees ab post bid args P tailPost :=
  IRReaches.bupd
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (ptsTo_to_uninit_of_len hlen))
      (bupd_frame_r _ R)))
    hnext

private theorem wpOps_bupd_ptsTo_uninit {callees ab ops env P R k}
    {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n)
    (hperm : P ⊢ ptsTo a .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : wpOps callees ab ops env (ptsToUninit a n ∗ R) k) :
    wpOps callees ab ops env P k :=
  StatesIntoPbBranchHelpers.wpOps_bupd_conseq
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (ptsTo_to_uninit_of_len hlen))
      (bupd_frame_r _ R)))
    hnext

private theorem irReaches_drop_pure {fn callees ab post bid args P R tailPost} (φ : Prop)
    (hperm : P ⊢ ⌜φ⌝ ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : φ → IRReaches fn callees ab post bid args R tailPost) :
    IRReaches fn callees ab post bid args P tailPost :=
  IRReaches.conseq hperm (IRReaches.pure_left hnext)

private theorem wpOps_reloc_reconstruct {callees ab ops env P R k} {Q : SepProp} {a : BitVec 64}
    {bs : List (BitVec 8)} {H : SepProp}
    (hrec : (ptsTo a .full bs ∗ H) ⊢ Q)
    (hperm : P ⊢ ptsTo a .full bs ∗ H ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : wpOps callees ab ops env (Q ∗ R) k) :
    wpOps callees ab ops env P k :=
  wpOps.conseq (Entails.trans hperm (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
    (sepConj_mono_left R hrec))) hnext

private theorem wpOps_call_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {encPhys : PolyEncoder → Nat} {encSlots : PolyEncoder → Nat}
    {decPhys : PolyDecoder → Nat} {decSlots : PolyDecoder → Nat}
    {encSN decSN allocSN deallocSN : Nat}
    {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op}
    {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (hnext :
      wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
        ab rest env P k) :
    wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab (.call 2 [] 0 :: rest) env P k := by
  refine wpOps_call0 (R := P) (spec := abiCallSpec 0 0 rustNoAllocShimSpec) rfl ?_ ?_
  · dsimp only [VDec.IR.envGetList, abiCallSpec]; rw [VDec.Lift.abiCallPre_0]
    dsimp only [rustNoAllocShimSpec]; rw [emp_sepConj]; exact Entails.rfl
  · change wpOps _ _ _ _ (emp ∗ P) k; rw [emp_sepConj]; exact hnext

private theorem wpOps_call_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {encPhys : PolyEncoder → Nat} {encSlots : PolyEncoder → Nat}
    {decPhys : PolyDecoder → Nat} {decSlots : PolyDecoder → Nat}
    {encSN decSN allocSN deallocSN : Nat}
    {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List VDec.IR.Op}
    {env : List Val} {P R : SepProp} {k : List Val → SepProp → Prop}
    {req pa sa : Nat}
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 (BitVec.ofNat 64 req), .i64 1#64])
    (h1 : 1 ≤ req) (hmax : req ≤ MAX_MALLOC_REQ)
    (hpa : mallocPhysCost req ≤ pa) (hsa : mallocSlotsCost req ≤ sa)
    (hperm : P ⊢ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ ptr : BitVec 64,
      ptr ≠ 0#64 → ptr.toNat % 16 = 0 → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
        ab rest (.i64 ptr :: env)
        (ptsToUninit ptr req ∗ m.Block ptr req ∗
         m.Heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req) ∗ R) k) :
    wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab (.call 0 argIdxs 1 :: rest) env P k := by
  have hreq64 : req < 2 ^ 64 := by unfold MAX_MALLOC_REQ at hmax; omega
  have hreq_bv : (BitVec.ofNat 64 req).toNat = req := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq64]
  refine wpOps_call1 (R := R) (spec := abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa allocSN))
    ⟨pa, sa, rfl⟩ ?_ ?_
  · rw [hargs]; dsimp only [abiCallSpec]; rw [VDec.Lift.abiCallPre_2]
    have h1_bv : (1#64).toNat = 1 := rfl
    dsimp only [rdlAllocSpec]; rw [hreq_bv, h1_bv]
    refine Entails.trans hperm ?_
    exact sepConj_mono_left R (pure_sepConj_intro_left ⟨h1, hmax, by decide, by omega, hpa, hsa⟩ Entails.rfl)
  · intro ptr
    rw [hargs]
    change wpOps _ _ _ _ ((rdlAllocSpec m.Heap m.Block pa sa allocSN).post
      { x0 := BitVec.ofNat 64 req, x1 := 1#64 } { x0 := ptr } ∗ R) k
    dsimp only [rdlAllocSpec]; rw [hreq_bv]
    rw [sepConj_assoc]; apply wpOps.pure_left; rintro ⟨hnn, hal, hva, hbnd⟩
    exact wpOps.conseq (by sep_perm) (hnext ptr hnn hal hva hbnd)

private theorem wpOps_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {encPhys : PolyEncoder → Nat} {encSlots : PolyEncoder → Nat}
    {decPhys : PolyDecoder → Nat} {decSlots : PolyDecoder → Nat}
    {encSN decSN allocSN deallocSN : Nat}
    {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List VDec.IR.Op}
    {env : List Val} {P R : SepProp} {k : List Val → SepProp → Prop}
    {ptr capWord : BitVec 64} {req pa sa : Nat}
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 ptr, .i64 capWord, .i64 1#64])
    (hnn : ptr ≠ 0#64)
    (hperm : P ⊢ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext :
      wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
        ab rest env (m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund req) sa ∗ R) k) :
    wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab (.call 1 argIdxs 0 :: rest) env P k := by
  refine wpOps_call0 (R := R) (spec := abiCallSpec 3 0
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocSN)) ⟨ptr, req, pa, sa, rfl⟩ ?_ ?_
  · rw [hargs]; dsimp only [abiCallSpec]; rw [VDec.Lift.abiCallPre_3]
    dsimp only [freeBlockBudgetSpec]
    refine Entails.trans hperm ?_
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ R) ?_
    exact sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hnn⟩ Entails.rfl)
  · rw [hargs]
    change wpOps _ _ _ _ ((freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocSN).post
      { x0 := ptr, x1 := capWord, x2 := 1#64 } {} ∗ R) k
    exact hnext

private theorem bv64_msb_false_of_lt {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]
  simp [Nat.testBit_eq_decide_div_mod_eq]; omega

private theorem bv64_eq_zero_iff_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp [BitVec.toNat_eq]; omega

private theorem spqrByteVecOwn_of_cloned {block : BitVec 64 → Nat → SepProp}
    {ct1 : List (BitVec 8)} {newPtr : BitVec 64} {Hnew : SepProp}
    (hlen63 : ct1.length < 2 ^ 63) (hptr_ne : newPtr ≠ 0#64)
    (hptr_bnd : newPtr.toNat + ct1.length ≤ 2 ^ 64)
    (hbuf : Hnew ⊢ (if ct1.length = 0 then emp
      else ptsTo newPtr .full ct1 ∗ ptsToUninit (newPtr + BitVec.ofNat 64 ct1.length) 0 ∗
        block newPtr ct1.length)) :
    ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full
        (leBytes64 (BitVec.ofNat 64 ct1.length) ++
          (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 ct1.length))) ∗ Hnew) ⊢
      SpqrByteVecOwn block dst .full ct1 := by
  intro dst hdst
  rw [ptsTo_split_u64_3]
  unfold SpqrByteVecOwn
  refine sepEx ct1.length (sepEx newPtr ?_)
  refine pure_sepConj_intro_left ⟨hdst, Nat.le_refl _, hlen63, hptr_ne, hptr_bnd⟩ ?_
  rw [Nat.sub_self]; simp only [↓reduceIte]
  exact Entails.trans (sepConj_mono_right _ hbuf) (by sep_perm)

private theorem wpOps_call_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {encPhys : PolyEncoder → Nat} {encSlots : PolyEncoder → Nat}
    {decPhys : PolyDecoder → Nat} {decSlots : PolyDecoder → Nat}
    {encSN decSN allocSN deallocSN : Nat}
    {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List VDec.IR.Op}
    {env : List Val} {P R : SepProp} {k : List Val → SepProp → Prop}
    {dstPtr srcPtr : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dstPtr, .i64 srcPtr, .i64 (BitVec.ofNat 64 len)])
    (hlen : bs.length = len) (hlen64 : len < 2 ^ 64 := by omega)
    (hdst : dstPtr.toNat + len ≤ 2 ^ 64) (hsrc : srcPtr.toNat + len ≤ 2 ^ 64)
    (hperm : P ⊢ ptsToUninit dstPtr len ∗ ptsTo srcPtr .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext :
      wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
        ab rest (.i64 dstPtr :: env)
        (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ R) k) :
    wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab (.call 3 argIdxs 1 :: rest) env P k := by
  have hlen_bv : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
  refine wpOps_call1 (R := R) (spec := abiCallSpec 3 1 (memcpyUninitSpec .full bs)) ⟨bs, rfl⟩ ?_ ?_
  · rw [hargs]; dsimp only [abiCallSpec]; rw [VDec.Lift.abiCallPre_3]
    dsimp only [memcpyUninitSpec]
    rw [hlen_bv]
    refine Entails.trans hperm ?_
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit dstPtr len ∗ ptsTo srcPtr .full bs) ∗ R) ?_
    exact sepConj_mono_left R (pure_sepConj_intro_left ⟨hlen, hdst, hsrc⟩ Entails.rfl)
  · intro rv
    rw [hargs]
    change wpOps _ _ _ _ ((memcpyUninitSpec .full bs).post
      { x0 := dstPtr, x1 := srcPtr, x2 := BitVec.ofNat 64 len } { x0 := rv } ∗ R) k
    dsimp only [memcpyUninitSpec]
    refine wpOps.conseq (Q := ⌜rv = dstPtr⌝ ∗ (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ R))
      (by sep_perm) (wpOps.pure_left fun hrv => by subst hrv; exact hnext)

private theorem wpOps_call_enc_into_pb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {encPhys : PolyEncoder → Nat} {encSlots : PolyEncoder → Nat}
    {decPhys : PolyDecoder → Nat} {decSlots : PolyDecoder → Nat}
    {encSN decSN allocSN deallocSN : Nat}
    {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List VDec.IR.Op}
    {env : List Val} {P R : SepProp} {k : List Val → SepProp → Prop}
    {outPtr srcPtr : BitVec 64} {enc : PolyEncoder} {pa sa : Nat}
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 outPtr, .i64 srcPtr])
    (ho : outPtr.toNat + 0x38 ≤ 2 ^ 64) (hoa : outPtr.toNat % 8 = 0)
    (hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64) (hsa : srcPtr.toNat % 8 = 0)
    (hpa : encPhys enc ≤ pa) (hsa' : encSlots enc ≤ sa)
    (hperm : P ⊢ ptsToUninit outPtr 0x38 ∗ PolyEncoderOwn m.Block srcPtr .full enc ∗
      m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ (_ : Unit) (pa' sa' : Nat),
      pa - encPhys enc ≤ pa' → sa - encSlots enc ≤ sa' →
      wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
        ab rest env
        (ProtoPolyEncoderOwn m.Block outPtr .full enc.intoPb ∗
         ptsToUninit srcPtr 0x190 ∗ m.Heap pa' sa' ∗ R) k) :
    wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab (.call 4 argIdxs 0 :: rest) env P k := by
  refine wpOps_call0 (R := R) (spec := abiCallSpec 2 0 (polyEncoderIntoPbCallSpec m.Heap m.Block
      outPtr srcPtr enc pa sa (encPhys enc) (encSlots enc) encSN))
    ⟨outPtr, srcPtr, enc, pa, sa, ho, hoa, hs, hsa, rfl⟩ ?_ ?_
  · rw [hargs]; dsimp only [abiCallSpec]; rw [VDec.Lift.abiCallPre_2]
    dsimp only [polyEncoderIntoPbCallSpec]
    refine Entails.trans hperm ?_
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit outPtr 0x38 ∗ PolyEncoderOwn m.Block srcPtr .full enc ∗ m.Heap pa sa) ∗ R) ?_
    exact sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, rfl, ho, hs, hpa, hsa'⟩ Entails.rfl)
  · rw [hargs]
    change wpOps _ _ _ _ ((polyEncoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr enc pa sa
      (encPhys enc) (encSlots enc) encSN).post {} {} ∗ R) k
    dsimp only [polyEncoderIntoPbCallSpec]
    rw [sepExists_sepConj_left]; apply wpOps.exists_left; intro pa'
    rw [sepExists_sepConj_left]; apply wpOps.exists_left; intro sa'
    rw [sepConj_assoc]; apply wpOps.pure_left; rintro ⟨hp', hs'⟩
    exact wpOps.conseq (by sep_perm) (hnext () pa' sa' hp' hs')

private theorem wpOps_call_dec_into_pb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {encPhys : PolyEncoder → Nat} {encSlots : PolyEncoder → Nat}
    {decPhys : PolyDecoder → Nat} {decSlots : PolyDecoder → Nat}
    {encSN decSN allocSN deallocSN : Nat}
    {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List VDec.IR.Op}
    {env : List Val} {P R : SepProp} {k : List Val → SepProp → Prop}
    {outPtr srcPtr : BitVec 64} {dec : PolyDecoder} {pa sa : Nat}
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 outPtr, .i64 srcPtr])
    (ho : outPtr.toNat + 0x28 ≤ 2 ^ 64) (hoa : outPtr.toNat % 8 = 0)
    (hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64) (hsa : srcPtr.toNat % 8 = 0)
    (hpa : decPhys dec ≤ pa) (hsa' : decSlots dec ≤ sa)
    (hperm : P ⊢ ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn m.Block srcPtr .full dec ∗
      m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ (_ : Unit) (pa' sa' : Nat),
      pa - decPhys dec ≤ pa' → sa - decSlots dec ≤ sa' →
      wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
        ab rest env
        (ProtoPolyDecoderOwn m.Block outPtr .full dec.intoPb ∗
         ptsToUninit srcPtr 0x190 ∗ m.Heap pa' sa' ∗ R) k) :
    wpOps (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab (.call 5 argIdxs 0 :: rest) env P k := by
  refine wpOps_call0 (R := R) (spec := abiCallSpec 2 0 (polyDecoderIntoPbCallSpec m.Heap m.Block
      outPtr srcPtr dec pa sa (decPhys dec) (decSlots dec) decSN))
    ⟨outPtr, srcPtr, dec, pa, sa, ho, hoa, hs, hsa, rfl⟩ ?_ ?_
  · rw [hargs]; dsimp only [abiCallSpec]; rw [VDec.Lift.abiCallPre_2]
    dsimp only [polyDecoderIntoPbCallSpec]
    refine Entails.trans hperm ?_
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn m.Block srcPtr .full dec ∗ m.Heap pa sa) ∗ R) ?_
    exact sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, rfl, ho, hs, hpa, hsa'⟩ Entails.rfl)
  · rw [hargs]
    change wpOps _ _ _ _ ((polyDecoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr dec pa sa
      (decPhys dec) (decSlots dec) decSN).post {} {} ∗ R) k
    dsimp only [polyDecoderIntoPbCallSpec]
    rw [sepExists_sepConj_left]; apply wpOps.exists_left; intro pa'
    rw [sepExists_sepConj_left]; apply wpOps.exists_left; intro sa'
    rw [sepConj_assoc]; apply wpOps.pure_left; rintro ⟨hp', hs'⟩
    exact wpOps.conseq (by sep_perm) (hnext () pa' sa' hp' hs')

/-! ## 2. Shared Epilogue `B18`, `B17`, and `B13` -/

section IrProofs

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl}
  {encPhys : PolyEncoder → Nat} {encSlots : PolyEncoder → Nat}
  {decPhys : PolyDecoder → Nat} {decSlots : PolyDecoder → Nat}
  {encSN decSN allocSN deallocSN : Nat}
  {ab : AllocaId → BitVec 64}

local macro "IrOk" selfPtr:term:max sretPtr:term:max pa:term:max sa:term:max
    st:term:max bid:term:max args:term:max P:term:max : term =>
  `(IRReaches spqrStatesIntoPbIR
    (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN) ab
    (statesIntoPbIRPost pl m.Heap m.Block $selfPtr $sretPtr $st $pa $sa
      (statesIntoPbPhysNeed encPhys decPhys $st)
      (statesIntoPbSlotsNeed encSlots decSlots $st)
      (statesIntoPbMcs encSN decSN allocSN deallocSN) ab)
    $bid $args $P
    (tailPost := fun rv => abiCallPostSret
      (statesIntoPbVDecSpec pl m.Heap m.Block $selfPtr $sretPtr $st $pa $sa
        (statesIntoPbPhysNeed encPhys decPhys $st)
        (statesIntoPbSlotsNeed encSlots decSlots $st)
        (statesIntoPbMcs encSN decSN allocSN deallocSN))
      [.i64 $sretPtr, .i64 $selfPtr] 0 rv))

private theorem epilogue_b18_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 : BitVec 64)
    (Hfields : SepProp)
    (hpa : physAvail - physNeed ≤ physAfter) (hsa : slotsAvail - slotsNeed ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full
      ((leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
        (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))) ++
       ((leBytes64 w7 ++ (leBytes64 w8 ++ (leBytes64 w9 ++ (leBytes64 w10 ++
         (leBytes64 w11 ++ (leBytes64 w12 ++ leBytes64 w13)))))) ++
        ((leBytes64 w14 ++ (leBytes64 w15 ++ (leBytes64 w16 ++ (leBytes64 w17 ++
          (leBytes64 w18 ++ (leBytes64 w19 ++ leBytes64 w20)))))) ++
         (leBytes64 w21 ++ (leBytes64 w22 ++ (leBytes64 w23 ++ (leBytes64 w24 ++
          (leBytes64 w25 ++ (leBytes64 w26 ++ leBytes64 w27))))))))) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    IRReaches spqrStatesIntoPbIR
      (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab
      (statesIntoPbIRPost pl m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed (statesIntoPbMcs encSN decSN allocSN deallocSN) ab)
      18 [.i64 sretPtr, .i64 w0, .i64 w7]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 (ab 0) .full w24 ∗ ptsToU64 (ab 0 + 0x08#64) .full w25 ∗
       ptsToU64 (ab 0 + 0x10#64) .full w26 ∗ ptsToU64 (ab 0 + 0x18#64) .full w27 ∗
       ptsToU64 (ab 0 + 0x20#64) .full w8 ∗ ptsToU64 (ab 0 + 0x28#64) .full w9 ∗
       ptsToU64 (ab 0 + 0x30#64) .full w10 ∗ ptsToU64 (ab 0 + 0x38#64) .full w11 ∗
       ptsToU64 (ab 0 + 0x40#64) .full w12 ∗ ptsToU64 (ab 0 + 0x48#64) .full w13 ∗
       ptsToU64 (ab 0 + 0x50#64) .full w14 ∗ ptsToU64 (ab 0 + 0x58#64) .full w15 ∗
       ptsToU64 (ab 0 + 0x60#64) .full w16 ∗ ptsToU64 (ab 0 + 0x68#64) .full w17 ∗
       ptsToU64 (ab 0 + 0x70#64) .full w18 ∗ ptsToU64 (ab 0 + 0x78#64) .full w19 ∗
       ptsToU64 (ab 0 + 0x80#64) .full w20 ∗ ptsToU64 (ab 0 + 0x88#64) .full w21 ∗
       ptsToU64 (ab 0 + 0x90#64) .full w22 ∗ ptsToU64 (ab 0 + 0x98#64) .full w23 ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x420 ∗
       ptsToU64 (ab 0 + 0x4c0#64) .full w1 ∗ ptsToU64 (ab 0 + 0x4c8#64) .full w2 ∗
       ptsToU64 (ab 0 + 0x4d0#64) .full w3 ∗ ptsToU64 (ab 0 + 0x4d8#64) .full w4 ∗
       ptsToU64 (ab 0 + 0x4e0#64) .full w5 ∗ ptsToU64 (ab 0 + 0x4e8#64) .full w6 ∗
       ptsToUninit (ab 0 + 0x4f0#64) 0xa0 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter)
      (tailPost := fun rv => abiCallPostSret
        (statesIntoPbVDecSpec pl m.Heap m.Block selfPtr sretPtr st
          physAvail slotsAvail physNeed slotsNeed (statesIntoPbMcs encSN decSN allocSN deallocSN))
        [.i64 sretPtr, .i64 selfPtr] 0 rv) := by
  ir_enter
  vdec_w64_ops
  vdec_carve_uninit (ab 0) 0 1424
  apply VDec.IR.wpOps_nil_ret_intro
  dsimp only [VDec.IR.envGetList, VDec.IR.envGet, statesIntoPbIRPost]
  change _ ⊢ (statesIntoPbVDecSpec pl m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
    physNeed slotsNeed (statesIntoPbMcs encSN decSN allocSN deallocSN)).post {} {} ∗
    ptsToUninit (ab 0) 1424 ∗ emp
  dsimp only [statesIntoPbVDecSpec]
  have hmerge := ptsTo_merge_u64_28 sretPtr
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
    w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27
  let tailF := Hfields ∗ ptsToUninit (ab 0) 1424 ∗ ptsToUninit selfPtr 0x3a0 ∗ m.Heap physAfter slotsAfter
  refine Entails.trans (Q := (ptsToU64 sretPtr .full w0 ∗ ptsToU64 (sretPtr + 0x08#64) .full w1 ∗
     ptsToU64 (sretPtr + 0x10#64) .full w2 ∗ ptsToU64 (sretPtr + 0x18#64) .full w3 ∗
     ptsToU64 (sretPtr + 0x20#64) .full w4 ∗ ptsToU64 (sretPtr + 0x28#64) .full w5 ∗
     ptsToU64 (sretPtr + 0x30#64) .full w6 ∗ ptsToU64 (sretPtr + 0x38#64) .full w7 ∗
     ptsToU64 (sretPtr + 0x40#64) .full w8 ∗ ptsToU64 (sretPtr + 0x48#64) .full w9 ∗
     ptsToU64 (sretPtr + 0x50#64) .full w10 ∗ ptsToU64 (sretPtr + 0x58#64) .full w11 ∗
     ptsToU64 (sretPtr + 0x60#64) .full w12 ∗ ptsToU64 (sretPtr + 0x68#64) .full w13 ∗
     ptsToU64 (sretPtr + 0x70#64) .full w14 ∗ ptsToU64 (sretPtr + 0x78#64) .full w15 ∗
     ptsToU64 (sretPtr + 0x80#64) .full w16 ∗ ptsToU64 (sretPtr + 0x88#64) .full w17 ∗
     ptsToU64 (sretPtr + 0x90#64) .full w18 ∗ ptsToU64 (sretPtr + 0x98#64) .full w19 ∗
     ptsToU64 (sretPtr + 0xa0#64) .full w20 ∗ ptsToU64 (sretPtr + 0xa8#64) .full w21 ∗
     ptsToU64 (sretPtr + 0xb0#64) .full w22 ∗ ptsToU64 (sretPtr + 0xb8#64) .full w23 ∗
     ptsToU64 (sretPtr + 0xc0#64) .full w24 ∗ ptsToU64 (sretPtr + 0xc8#64) .full w25 ∗
     ptsToU64 (sretPtr + 0xd0#64) .full w26 ∗ ptsToU64 (sretPtr + 0xd8#64) .full w27) ∗ tailF)
    (by dsimp only [tailF]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left tailF (Entails.of_eq hmerge)) ?_
  dsimp only [tailF]
  rw [← sepConj_assoc (ptsTo sretPtr _ _)]
  refine Entails.trans (sepConj_mono_left _ hpb) ?_
  refine Entails.trans (Q := (V1StatePBOwn m.Block sretPtr .full st.into_pb ∗
      ptsToUninit selfPtr 0x3a0 ∗ m.Heap physAfter slotsAfter) ∗ (ptsToUninit (ab 0) 1424 ∗ emp))
    (by rw [sepConj_emp]; sep_perm) ?_
  exact sepConj_mono_left _
    (sepEx physAfter (sepEx slotsAfter (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl)))

private theorem join_b17_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 u8 u9 : BitVec 64)
    (Hfields : SepProp)
    (hpa : physAvail - physNeed ≤ physAfter) (hsa : slotsAvail - slotsNeed ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full
      ((leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
        (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))) ++
       ((leBytes64 w7 ++ (leBytes64 w8 ++ (leBytes64 w9 ++ (leBytes64 w10 ++
         (leBytes64 w11 ++ (leBytes64 w12 ++ leBytes64 w13)))))) ++
        ((leBytes64 w14 ++ (leBytes64 w15 ++ (leBytes64 w16 ++ (leBytes64 w17 ++
          (leBytes64 w18 ++ (leBytes64 w19 ++ leBytes64 w20)))))) ++
         (leBytes64 w21 ++ (leBytes64 w22 ++ (leBytes64 w23 ++ (leBytes64 w24 ++
          (leBytes64 w25 ++ (leBytes64 w26 ++ leBytes64 w27))))))))) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    IRReaches spqrStatesIntoPbIR
      (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab
      (statesIntoPbIRPost pl m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed (statesIntoPbMcs encSN decSN allocSN deallocSN) ab)
      17 [.v128 (w9 ++ w8), .i64 sretPtr, .i64 w0, .i64 w7]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 (ab 0) .full w24 ∗ ptsToU64 (ab 0 + 0x08#64) .full w25 ∗
       ptsToU64 (ab 0 + 0x10#64) .full w26 ∗ ptsToU64 (ab 0 + 0x18#64) .full w27 ∗
       ptsToU64 (ab 0 + 0x20#64) .full u8 ∗ ptsToU64 (ab 0 + 0x28#64) .full u9 ∗
       ptsToU64 (ab 0 + 0x30#64) .full w10 ∗ ptsToU64 (ab 0 + 0x38#64) .full w11 ∗
       ptsToU64 (ab 0 + 0x40#64) .full w12 ∗ ptsToU64 (ab 0 + 0x48#64) .full w13 ∗
       ptsToU64 (ab 0 + 0x50#64) .full w14 ∗ ptsToU64 (ab 0 + 0x58#64) .full w15 ∗
       ptsToU64 (ab 0 + 0x60#64) .full w16 ∗ ptsToU64 (ab 0 + 0x68#64) .full w17 ∗
       ptsToU64 (ab 0 + 0x70#64) .full w18 ∗ ptsToU64 (ab 0 + 0x78#64) .full w19 ∗
       ptsToU64 (ab 0 + 0x80#64) .full w20 ∗ ptsToU64 (ab 0 + 0x88#64) .full w21 ∗
       ptsToU64 (ab 0 + 0x90#64) .full w22 ∗ ptsToU64 (ab 0 + 0x98#64) .full w23 ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x420 ∗
       ptsToU64 (ab 0 + 0x4c0#64) .full w1 ∗ ptsToU64 (ab 0 + 0x4c8#64) .full w2 ∗
       ptsToU64 (ab 0 + 0x4d0#64) .full w3 ∗ ptsToU64 (ab 0 + 0x4d8#64) .full w4 ∗
       ptsToU64 (ab 0 + 0x4e0#64) .full w5 ∗ ptsToU64 (ab 0 + 0x4e8#64) .full w6 ∗
       ptsToUninit (ab 0 + 0x4f0#64) 0xa0 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter)
      (tailPost := fun rv => abiCallPostSret
        (statesIntoPbVDecSpec pl m.Heap m.Block selfPtr sretPtr st
          physAvail slotsAvail physNeed slotsNeed (statesIntoPbMcs encSN decSN allocSN deallocSN))
        [.i64 sretPtr, .i64 selfPtr] 0 rv) := by
  ir_enter
  vdec_w64_steps
  exact IRReaches.conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed
    physAfter slotsAfter w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
    w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 Hfields hpa hsa hpb)

private theorem join_b13_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter : Nat)
    (w0 v0 v1 v2 v3 v4 v5 a0 a1 a2 a3 a4 a5 ep
     e0 e1 e2 e3 e4 e5 e6 u0 : BitVec 64) (u : Init19)
    (Hfields : SepProp)
    (hpa : physAvail - physNeed ≤ physAfter) (hsa : slotsAvail - slotsNeed ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full
      ((leBytes64 w0 ++ (leBytes64 v0 ++ (leBytes64 v1 ++ (leBytes64 v2 ++
        (leBytes64 v3 ++ (leBytes64 v4 ++ leBytes64 v5)))))) ++
       ((leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++ (leBytes64 a3 ++
         (leBytes64 a4 ++ (leBytes64 a5 ++ leBytes64 ep)))))) ++
        ((leBytes64 e0 ++ (leBytes64 e1 ++ (leBytes64 e2 ++ (leBytes64 e3 ++
          (leBytes64 e4 ++ (leBytes64 e5 ++ leBytes64 e6)))))) ++
         (leBytes64 u.u17 ++ (leBytes64 u.u18 ++ (leBytes64 u.u19 ++ (leBytes64 u0 ++
          (leBytes64 u.u1 ++ (leBytes64 u.u2 ++ leBytes64 u.u3))))))))) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    IRReaches spqrStatesIntoPbIR
      (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab
      (statesIntoPbIRPost pl m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed (statesIntoPbMcs encSN decSN allocSN deallocSN) ab)
      13 [.v128 (v5 ++ v4), .v128 (a1 ++ a0), .i64 ep, .i64 sretPtr, .i64 w0]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 (ab 0) .full u0 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x68 ∗
       ptsToU64 (ab 0 + 0x108#64) .full e0 ∗ ptsToU64 (ab 0 + 0x110#64) .full e1 ∗
       ptsToU64 (ab 0 + 0x118#64) .full e2 ∗ ptsToU64 (ab 0 + 0x120#64) .full e3 ∗
       ptsToU64 (ab 0 + 0x128#64) .full e4 ∗ ptsToU64 (ab 0 + 0x130#64) .full e5 ∗
       ptsToU64 (ab 0 + 0x138#64) .full e6 ∗
       ptsToUninit (ab 0 + 0x140#64) 0x2d0 ∗
       ptsToU64 (ab 0 + 0x410#64) .full v0 ∗ ptsToU64 (ab 0 + 0x418#64) .full v1 ∗
       ptsToU64 (ab 0 + 0x420#64) .full v2 ∗ ptsToU64 (ab 0 + 0x428#64) .full v3 ∗
       ptsToUninit (ab 0 + 0x430#64) 0x20 ∗
       ptsToU64 (ab 0 + 0x450#64) .full a2 ∗ ptsToU64 (ab 0 + 0x458#64) .full a3 ∗
       ptsToU64 (ab 0 + 0x460#64) .full a4 ∗ ptsToU64 (ab 0 + 0x468#64) .full a5 ∗
       ptsToUninit (ab 0 + 0x470#64) 0x120 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter)
      (tailPost := fun rv => abiCallPostSret
        (statesIntoPbVDecSpec pl m.Heap m.Block selfPtr sretPtr st
          physAvail slotsAvail physNeed slotsNeed (statesIntoPbMcs encSN decSN allocSN deallocSN))
        [.i64 sretPtr, .i64 selfPtr] 0 rv) := by
  rw [init152_eq]
  ir_enter
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 0xa0 0x420
  vdec_carve_uninit (ab 0) 0x4f0 0xa0
  exact IRReaches.conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed
    physAfter slotsAfter w0 v0 v1 v2 v3 v4 v5 a0 a1 a2 a3 a4 a5 ep
    e0 e1 e2 e3 e4 e5 e6 u.u17 u.u18 u.u19 u0 u.u1 u.u2 u.u3 Hfields hpa hsa hpb)

/-! ## 3. Simple Arms (`keysUnsampled`, `keysSampled`, `ct1Received`, `ct2Sampled`) -/

private theorem arm_keysUnsampled_ok
    (selfPtr sretPtr : BitVec 64) (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 864) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.keysUnsampled s) 1 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 2#64 ∗
       UnchunkedKeysUnsampledOwn m.Block (selfPtr + 8#64) .full s.uc ∗
       ptsTo (selfPtr + 0x40#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  unfold UnchunkedKeysUnsampledOwn
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _)))) ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 8) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [init152_eq]
  ir_enter
  vdec_w64_steps
  refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  vdec_carve_uninit selfPtr 0 0x3a0
  vdec_carve_uninit (ab 0) 0xa0 0x420
  vdec_carve_uninit (ab 0) 0x4f0 0xa0
  exact IRReaches.conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.keysUnsampled s)
    physAvail slotsAvail _ _ physAvail slotsAvail
    0x8000000000000000#64 a0 a1 a2 a3 a4 a5 s.uc.epoch
    u.u4 u.u5 u.u6 u.u7 u.u8 u.u9 u.u10 u.u11 u.u12 u.u13 u.u14 u.u15 u.u16 u.u17 u.u18 u.u19 0#64 u.u1 u.u2 u.u3
    Hauth (by simp [statesIntoPbPhysNeed]) (by simp [statesIntoPbSlotsNeed])
    (pack_pb_keysUnsampled m.Block sretPtr s _ authBs
      (leBytes64 u.u4 ++ leBytes64 u.u5 ++ leBytes64 u.u6 ++ leBytes64 u.u7 ++
       leBytes64 u.u8 ++ leBytes64 u.u9 ++ leBytes64 u.u10 ++ leBytes64 u.u11 ++
       leBytes64 u.u12 ++ leBytes64 u.u13 ++ leBytes64 u.u14 ++ leBytes64 u.u15 ++
       leBytes64 u.u16 ++ leBytes64 u.u17 ++ leBytes64 u.u18 ++ leBytes64 u.u19 ++
       leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hauth hsret_bnd hauth_len (by simp) hauth_rec
      (by rw [hauth_eq]; simp only [List.append_assoc])))

private theorem arm_keysSampled_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed encPhys decPhys (.keysSampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed encSlots decSlots (.keysSampled s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.keysSampled s) 12 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 3#64 ∗
       PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_hdr ∗
       UnchunkedHeaderSentOwn m.Block (selfPtr + 0x198#64) .full s.uc ∗
       ptsTo (selfPtr + 0x200#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold UnchunkedHeaderSentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _))))) ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x198) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.ek)
    (add_bound_le hself_bnd (k := 0x1c8) (m := 24)) (by sep_perm) fun ekBs Hek hek_len hek_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.dk)
    (add_bound_le hself_bnd (k := 0x1e0) (m := 24)) (by sep_perm) fun dkBs Hdk hdk_len hdk_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hek_len with ⟨ek0, ek1, ek2, hek_eq⟩
  rcases bs_words3 hdk_len with ⟨dk0, dk1, dk2, hdk_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6, hek_eq, ptsTo_split_u64_3, hdk_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ir_enter
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 264 0x38
  refine wpOps_call_enc_into_pb (enc := s.sending_hdr) (by rfl)
    (add_bound_le hab_bnd (k := 264) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 264))
    (add_bound_le hself_bnd (k := 8) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 8))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_hdr.intoPb)
    (add_bound_le hab_bnd (k := 264) (m := 0x38)) (by sep_perm) fun encPbBs HencPb henc_len henc_rec => ?_
  rcases bs_words7 henc_len with ⟨e0, e1, e2, e3, e4, e5, e6, henc_eq⟩
  rw [henc_eq, ptsTo_split_u64_7]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  vdec_carve_uninit selfPtr 0 0x3a0
  vdec_carve_uninit (ab 0) 0xa0 0x68
  vdec_carve_uninit (ab 0) 0x140 0x2d0
  vdec_carve_uninit (ab 0) 0x430 0x20
  vdec_carve_uninit (ab 0) 0x470 0x120
  exact IRReaches.conseq (by sep_perm) (join_b13_ok selfPtr sretPtr (.keysSampled s)
    physAvail slotsAvail _ _ pa' sa'
    0x8000000000000001#64 ek0 ek1 ek2 dk0 dk1 dk2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    e0 e1 e2 e3 e4 e5 e6
    0#64 u
    (Hek ∗ Hdk ∗ Hauth ∗ HencPb) hpa' hsa'
    (pack_pb_keysSampled m.Block sretPtr s _ ekBs dkBs authBs encPbBs
      (leBytes64 u.u17 ++ leBytes64 u.u18 ++ leBytes64 u.u19 ++
       leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hek Hdk Hauth HencPb hsret_bnd hek_len hdk_len hauth_len henc_len (by simp)
      hek_rec hdk_rec hauth_rec henc_rec
      (by rw [hek_eq, hdk_eq, hauth_eq, henc_eq]; simp only [List.append_assoc])))

private theorem arm_ct1Received_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed encPhys decPhys (.ct1Received s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed encSlots decSlots (.ct1Received s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Received s) 8 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 5#64 ∗
       ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 0x200#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold ChunkedCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (Entails.trans (sepConj_elim_right _ _)
      (sepConj_mono_right _ (sepConj_elim_right _ _)))))) ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x198) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.dk)
    (add_bound_le hself_bnd (k := 0x1c8) (m := 24)) (by sep_perm) fun dkBs Hdk hdk_len hdk_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.ct1)
    (add_bound_le hself_bnd (k := 0x1e0) (m := 24)) (by sep_perm) fun ct1Bs Hct1 hct1_len hct1_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hdk_len with ⟨dk0, dk1, dk2, hdk_eq⟩
  rcases bs_words3 hct1_len with ⟨c0, c1, c2, hct1_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6, hdk_eq, ptsTo_split_u64_3, hct1_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ir_enter
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 264 0x38
  refine wpOps_call_enc_into_pb (enc := s.sending_ek) (by rfl)
    (add_bound_le hab_bnd (k := 264) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 264))
    (add_bound_le hself_bnd (k := 8) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 8))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_ek.intoPb)
    (add_bound_le hab_bnd (k := 264) (m := 0x38)) (by sep_perm) fun encPbBs HencPb henc_len henc_rec => ?_
  rcases bs_words7 henc_len with ⟨e0, e1, e2, e3, e4, e5, e6, henc_eq⟩
  rw [henc_eq, ptsTo_split_u64_7]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  vdec_carve_uninit selfPtr 0 0x3a0
  vdec_carve_uninit (ab 0) 0xa0 0x68
  vdec_carve_uninit (ab 0) 0x140 0x2d0
  vdec_carve_uninit (ab 0) 0x430 0x20
  vdec_carve_uninit (ab 0) 0x470 0x120
  exact IRReaches.conseq (by sep_perm) (join_b13_ok selfPtr sretPtr (.ct1Received s)
    physAvail slotsAvail _ _ pa' sa'
    0x8000000000000003#64 dk0 dk1 dk2 c0 c1 c2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    e0 e1 e2 e3 e4 e5 e6
    0#64 u
    (Hdk ∗ Hct1 ∗ Hauth ∗ HencPb) hpa' hsa'
    (pack_pb_ct1Received m.Block sretPtr s _ dkBs ct1Bs authBs encPbBs
      (leBytes64 u.u17 ++ leBytes64 u.u18 ++ leBytes64 u.u19 ++
       leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hdk Hct1 Hauth HencPb hsret_bnd hdk_len hct1_len hauth_len henc_len (by simp)
      hdk_rec hct1_rec hauth_rec henc_rec
      (by rw [hdk_eq, hct1_eq, hauth_eq, henc_eq]; simp only [List.append_assoc])))

private theorem arm_ct2Sampled_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed encPhys decPhys (.ct2Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed encSlots decSlots (.ct2Sampled s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 464) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct2Sampled s) 16 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 12#64 ∗
       ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 0x1d0#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold ChunkedCt2SampledOwn UnchunkedCt2SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (Entails.trans (sepConj_elim_right _ _)
      (sepConj_mono_right _ (sepConj_elim_right _ _)))))) ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x198) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [init152_eq]
  ir_enter
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 160 0x38
  refine wpOps_call_enc_into_pb (enc := s.sending_ct2) (by rfl)
    (add_bound_le hab_bnd (k := 160) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 160))
    (add_bound_le hself_bnd (k := 8) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 8))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_ct2.intoPb)
    (add_bound_le hab_bnd (k := 160) (m := 0x38)) (by sep_perm) fun encPbBs HencPb henc_len henc_rec => ?_
  rcases bs_words7 henc_len with ⟨e0, e1, e2, e3, e4, e5, e6, henc_eq⟩
  rw [henc_eq, ptsTo_split_u64_7]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  vdec_carve_uninit selfPtr 0 0x3a0
  vdec_carve_uninit (ab 0) 0xa0 0x420
  vdec_carve_uninit (ab 0) 0x4f0 0xa0
  exact IRReaches.conseq (by sep_perm) (join_b17_ok selfPtr sretPtr (.ct2Sampled s)
    physAvail slotsAvail _ _ pa' sa'
    0x800000000000000a#64 e0 e1 e2 e3 e4 e5 e6 a0 a1 a2 a3 a4 a5 s.uc.epoch
    u.u11 u.u12 u.u13 u.u14 u.u15 u.u16 u.u17 u.u18 u.u19 0#64 u.u1 u.u2 u.u3 u.u4 u.u5
    (HencPb ∗ Hauth) hpa' hsa'
    (pack_pb_ct2Sampled m.Block sretPtr s _ encPbBs authBs
      (leBytes64 u.u11 ++ leBytes64 u.u12 ++ leBytes64 u.u13 ++ leBytes64 u.u14 ++
       leBytes64 u.u15 ++ leBytes64 u.u16 ++ leBytes64 u.u17 ++ leBytes64 u.u18 ++
       leBytes64 u.u19 ++ leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      HencPb Hauth hsret_bnd henc_len hauth_len (by simp)
      henc_rec hauth_rec
      (by rw [henc_eq, hauth_eq]; simp only [List.append_assoc])))

private theorem arm_noHeaderReceived_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed encPhys decPhys (.noHeaderReceived s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed encSlots decSlots (.noHeaderReceived s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 464) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.noHeaderReceived s) 14 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 7#64 ∗
       UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x40#64) .full s.receiving_hdr ∗
       ptsTo (selfPtr + 0x1d0#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold UnchunkedNoHeaderReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _)))) ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 8) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine irReaches_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_hdr)
    (add_bound_le hself_bnd (k := 0x40) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsToU64 (selfPtr + 0x38#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x40#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, ptsTo_append (by simp [hauth_len, hdec_len]),
        ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, Carbon.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.reduceAdd]; rfl
  rw [init152_eq]
  ir_enter
  vdec_carve_uninit (ab 0) 160 0x1c8
  refine wpOps_call_memcpy (bs := authBs ++ leBytes64 s.uc.epoch ++ decBs) (len := 0x1c8) (by rfl)
    (by simp [hauth_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x1c8))
    (add_bound_le hself_bnd (k := 8) (m := 0x1c8))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (authBs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full authBs ∗ ptsToU64 (ab 0 + 0xd0#64) .full s.uc.epoch ∗
       ptsTo (ab 0 + 216#64) .full decBs) := by
    rw [List.append_assoc, ptsTo_append (by simp [hauth_len, hdec_len]),
        ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, Carbon.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.reduceAdd]; rfl
  rw [hsplit_dst, ← hmerge_src]
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  refine wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) hauth_len (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x40#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_reloc_reconstruct (hdec_rec (ab 0 + 216#64) (add_bound_le hab_bnd (k := 216) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 1040 0x28
  refine wpOps_call_dec_into_pb (dec := s.receiving_hdr) (by rfl)
    (add_bound_le hab_bnd (k := 1040) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 1040))
    (add_bound_le hab_bnd (k := 216) (m := 0x190))
    (add_align8_le hab_al hab_bnd (k := 216))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_hdr.intoPb)
    (add_bound_le hab_bnd (k := 1040) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdecPb_len hdecPb_rec => ?_
  rcases bs_words5 hdecPb_len with ⟨d0, d1, d2, d3, d4, hdecPb_eq⟩
  rw [hdecPb_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  vdec_carve_uninit selfPtr 0 0x3a0
  vdec_carve_uninit (ab 0) 0xa0 0x420
  vdec_carve_uninit (ab 0) 0x4f0 0xa0
  exact IRReaches.conseq (by sep_perm) (join_b17_ok selfPtr sretPtr (.noHeaderReceived s)
    physAvail slotsAvail _ _ pa' sa'
    0x8000000000000005#64 d0 d1 d2 d3 d4 a0 a1 a2 a3 a4 a5 s.uc.epoch
    u.u9 u.u10 u.u11 u.u12 u.u13 u.u14 u.u15 u.u16 u.u17 u.u18 u.u19 0#64 u.u1 u.u2 u.u3 u.u4 u.u5
    (HdecPb ∗ Hauth) hpa' hsa'
    (pack_pb_noHeaderReceived m.Block sretPtr s _ decPbBs authBs
      (leBytes64 u.u9 ++ leBytes64 u.u10 ++ leBytes64 u.u11 ++ leBytes64 u.u12 ++
       leBytes64 u.u13 ++ leBytes64 u.u14 ++ leBytes64 u.u15 ++ leBytes64 u.u16 ++
       leBytes64 u.u17 ++ leBytes64 u.u18 ++ leBytes64 u.u19 ++
       leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      HdecPb Hauth hsret_bnd hdecPb_len hauth_len (by simp)
      hdecPb_rec hauth_rec
      (by rw [hdecPb_eq, hauth_eq]; simp only [List.append_assoc])))

private theorem arm_headerReceived_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed encPhys decPhys (.headerReceived s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed encSlots decSlots (.headerReceived s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 440) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.headerReceived s) 15 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 8#64 ∗
       UnchunkedHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x58#64) .full s.receiving_ek ∗
       ptsTo (selfPtr + 0x1e8#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold UnchunkedHeaderReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _)))) ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 8) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.hdr)
    (add_bound_le hself_bnd (k := 0x38) (m := 24)) (by sep_perm) fun hdrBs Hhdr hhdr_len hhdr_rec => ?_
  refine irReaches_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_bound_le hself_bnd (k := 0x58) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full hdrBs ∗
       ptsToU64 (selfPtr + 0x50#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 0x58#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ hdrBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hauth_len, hhdr_len, hdec_len]),
        ptsTo_append (by simp [hhdr_len, hdec_len]),
        ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, hhdr_len, Carbon.Pure.leBytes64_length, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [init152_eq]
  ir_enter
  vdec_carve_uninit (ab 0) 160 0x1e0
  refine wpOps_call_memcpy (bs := authBs ++ hdrBs ++ leBytes64 s.uc.epoch ++ decBs) (len := 0x1e0)
    (by rfl) (by simp [hauth_len, hhdr_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x1e0))
    (add_bound_le hself_bnd (k := 8) (m := 0x1e0))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (authBs ++ hdrBs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full (authBs ++ hdrBs) ∗
       ptsToU64 (ab 0 + 0xe8#64) .full s.uc.epoch ∗ ptsTo (ab 0 + 240#64) .full decBs) := by
    rw [List.append_assoc (authBs ++ hdrBs),
        ptsTo_append (bs1 := authBs ++ hdrBs) (by simp [hauth_len, hhdr_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len])]
    simp only [List.length_append, hauth_len, hhdr_len, Carbon.Pure.leBytes64_length,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [hsplit_dst, ← hmerge_src]
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hhdr_len with ⟨h0, h1, h2, hhdr_eq⟩
  refine wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := authBs ++ hdrBs) (n := 72)
    (by simp [hauth_len, hhdr_len]) (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x58#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_reloc_reconstruct (hdec_rec (ab 0 + 240#64) (add_bound_le hab_bnd (k := 240) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 1120 0x28
  refine wpOps_call_dec_into_pb (dec := s.receiving_ek) (by rfl)
    (add_bound_le hab_bnd (k := 1120) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 1120))
    (add_bound_le hab_bnd (k := 240) (m := 0x190))
    (add_align8_le hab_al hab_bnd (k := 240))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_ek.intoPb)
    (add_bound_le hab_bnd (k := 1120) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdecPb_len hdecPb_rec => ?_
  rcases bs_words5 hdecPb_len with ⟨d0, d1, d2, d3, d4, hdecPb_eq⟩
  rw [hdecPb_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  vdec_carve_uninit selfPtr 0 0x3a0
  vdec_carve_uninit (ab 0) 0xa0 0x420
  vdec_carve_uninit (ab 0) 0x4f0 0xa0
  exact IRReaches.conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.headerReceived s)
    physAvail slotsAvail _ _ pa' sa'
    0x8000000000000006#64 h0 h1 h2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    d0 d1 d2 d3 d4 u.u12 u.u13 u.u14 u.u15 u.u16 u.u17 u.u18 u.u19 0#64 u.u1 u.u2 u.u3
    (Hhdr ∗ Hauth ∗ HdecPb) hpa' hsa'
    (pack_pb_headerReceived m.Block sretPtr s _ hdrBs authBs decPbBs
      (leBytes64 u.u12 ++ leBytes64 u.u13 ++ leBytes64 u.u14 ++ leBytes64 u.u15 ++
       leBytes64 u.u16 ++ leBytes64 u.u17 ++ leBytes64 u.u18 ++ leBytes64 u.u19 ++
       leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hhdr Hauth HdecPb hsret_bnd hhdr_len hauth_len hdecPb_len (by simp)
      hhdr_rec hauth_rec hdecPb_rec
      (by rw [hhdr_eq, hauth_eq, hdecPb_eq]; simp only [List.append_assoc])))

private theorem arm_ekSentCt1Received_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed encPhys decPhys (.ekSentCt1Received s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed encSlots decSlots (.ekSentCt1Received s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekSentCt1Received s) 2 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 6#64 ∗
       ChunkedEkSentCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 0x200#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (Entails.trans (sepConj_elim_right _ _)
      (sepConj_mono_left _ (sepConj_elim_right _ _)))))) ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 8) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.dk)
    (add_bound_le hself_bnd (k := 0x38) (m := 24)) (by sep_perm) fun dkBs Hdk hdk_len hdk_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.ct1)
    (add_bound_le hself_bnd (k := 0x50) (m := 24)) (by sep_perm) fun ct1Bs Hct1 hct1_len hct1_rec => ?_
  refine irReaches_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ct2)
    (add_bound_le hself_bnd (k := 0x70) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full dkBs ∗
       ptsTo (selfPtr + 0x50#64) .full ct1Bs ∗ ptsToU64 (selfPtr + 0x68#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x70#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ dkBs ++ ct1Bs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hauth_len, hdk_len, hct1_len, hdec_len]),
        ptsTo_append (by simp [hdk_len, hct1_len, hdec_len]),
        ptsTo_append (by simp [hct1_len, hdec_len]),
        ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, hdk_len, hct1_len, Carbon.Pure.leBytes64_length, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [init152_eq]
  ir_enter
  vdec_carve_uninit (ab 0) 160 0x1f8
  refine wpOps_call_memcpy (bs := authBs ++ dkBs ++ ct1Bs ++ leBytes64 s.uc.epoch ++ decBs) (len := 0x1f8)
    (by rfl) (by simp [hauth_len, hdk_len, hct1_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x1f8))
    (add_bound_le hself_bnd (k := 8) (m := 0x1f8))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (authBs ++ dkBs ++ ct1Bs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full (authBs ++ dkBs ++ ct1Bs) ∗
       ptsToU64 (ab 0 + 0x100#64) .full s.uc.epoch ∗ ptsTo (ab 0 + 264#64) .full decBs) := by
    rw [List.append_assoc (authBs ++ dkBs ++ ct1Bs),
        ptsTo_append (bs1 := authBs ++ dkBs ++ ct1Bs) (by simp [hauth_len, hdk_len, hct1_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len])]
    simp only [List.length_append, hauth_len, hdk_len, hct1_len, Carbon.Pure.leBytes64_length,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [hsplit_dst, ← hmerge_src]
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hdk_len with ⟨dk0, dk1, dk2, hdk_eq⟩
  rcases bs_words3 hct1_len with ⟨c0, c1, c2, hct1_eq⟩
  refine wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := authBs ++ dkBs ++ ct1Bs) (n := 96)
    (by simp [hauth_len, hdk_len, hct1_len]) (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x70#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_reloc_reconstruct (hdec_rec (ab 0 + 264#64) (add_bound_le hab_bnd (k := 264) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hdk_eq, ptsTo_split_u64_3, hct1_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 1144 0x28
  refine wpOps_call_dec_into_pb (dec := s.receiving_ct2) (by rfl)
    (add_bound_le hab_bnd (k := 1144) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 1144))
    (add_bound_le hab_bnd (k := 264) (m := 0x190))
    (add_align8_le hab_al hab_bnd (k := 264))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_ct2.intoPb)
    (add_bound_le hab_bnd (k := 1144) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdecPb_len hdecPb_rec => ?_
  rcases bs_words5 hdecPb_len with ⟨d0, d1, d2, d3, d4, hdecPb_eq⟩
  rw [hdecPb_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  vdec_carve_uninit selfPtr 0 0x3a0
  vdec_carve_uninit (ab 0) 0xa0 0x420
  vdec_carve_uninit (ab 0) 0x4f0 0xa0
  exact IRReaches.conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.ekSentCt1Received s)
    physAvail slotsAvail _ _ pa' sa'
    0x8000000000000004#64 dk0 dk1 dk2 c0 c1 c2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    d0 d1 d2 d3 d4 u.u15 u.u16 u.u17 u.u18 u.u19 0#64 u.u1 u.u2 u.u3
    (Hdk ∗ Hct1 ∗ Hauth ∗ HdecPb) hpa' hsa'
    (pack_pb_ekSentCt1Received m.Block sretPtr s _ dkBs ct1Bs authBs decPbBs
      (leBytes64 u.u15 ++ leBytes64 u.u16 ++ leBytes64 u.u17 ++ leBytes64 u.u18 ++
       leBytes64 u.u19 ++ leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hdk Hct1 Hauth HdecPb hsret_bnd hdk_len hct1_len hauth_len hdecPb_len (by simp)
      hdk_rec hct1_rec hauth_rec hdecPb_rec
      (by rw [hdk_eq, hct1_eq, hauth_eq, hdecPb_eq]; simp only [List.append_assoc])))

private theorem arm_headerSent_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed encPhys decPhys (.headerSent s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed encSlots decSlots (.headerSent s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 40) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.headerSent s) 7 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 4#64 ∗
       ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 0x378#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold ChunkedHeaderSentOwn UnchunkedEkSentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (Entails.trans (sepConj_elim_right _ _)
      (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_elim_right _ _))))))) ?_
  refine irReaches_reloc_focus (relocatable_polyEncoderOwn m.Block s.sending_ek)
    (add_bound_le hself_bnd (k := 8) (m := 0x190)) (by sep_perm) fun encBs Henc henc_len henc_rec => ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x198) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.dk)
    (add_bound_le hself_bnd (k := 0x1c8) (m := 24)) (by sep_perm) fun dkBs Hdk hdk_len hdk_rec => ?_
  refine irReaches_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ct1)
    (add_bound_le hself_bnd (k := 0x1e8) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full encBs ∗ ptsTo (selfPtr + 0x198#64) .full authBs ∗
       ptsTo (selfPtr + 0x1c8#64) .full dkBs ∗ ptsToU64 (selfPtr + 0x1e0#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x1e8#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (encBs ++ authBs ++ dkBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [henc_len, hauth_len, hdk_len, hdec_len]),
        ptsTo_append (by simp [hauth_len, hdk_len, hdec_len]),
        ptsTo_append (by simp [hdk_len, hdec_len]),
        ptsTo_append (by simp [hdec_len])]
    simp only [henc_len, hauth_len, hdk_len, Carbon.Pure.leBytes64_length, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [init152_eq]
  ir_enter
  vdec_carve_uninit (ab 0) 160 0x370
  refine wpOps_call_memcpy (bs := encBs ++ authBs ++ dkBs ++ leBytes64 s.uc.epoch ++ decBs) (len := 0x370)
    (by rfl) (by simp [henc_len, hauth_len, hdk_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x370))
    (add_bound_le hself_bnd (k := 8) (m := 0x370))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (encBs ++ authBs ++ dkBs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full (encBs ++ authBs ++ dkBs) ∗
       ptsToU64 (ab 0 + 0x278#64) .full s.uc.epoch ∗ ptsTo (ab 0 + 640#64) .full decBs) := by
    rw [List.append_assoc (encBs ++ authBs ++ dkBs),
        ptsTo_append (bs1 := encBs ++ authBs ++ dkBs) (by simp [henc_len, hauth_len, hdk_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len])]
    simp only [List.length_append, henc_len, hauth_len, hdk_len, Carbon.Pure.leBytes64_length,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [hsplit_dst, ← hmerge_src]
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hdk_len with ⟨dk0, dk1, dk2, hdk_eq⟩
  refine wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := encBs ++ authBs ++ dkBs) (n := 472)
    (by simp [henc_len, hauth_len, hdk_len]) (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x1e8#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_reloc_reconstruct (henc_rec (selfPtr + 8#64) (add_bound_le hself_bnd (k := 8) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_reloc_reconstruct (hdec_rec (ab 0 + 640#64) (add_bound_le hab_bnd (k := 640) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hdk_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 1120 0x38
  have hpa_enc : encPhys s.sending_ek ≤ physAvail := by
    simp only [statesIntoPbPhysNeed] at hpa; omega
  have hsa_enc : encSlots s.sending_ek ≤ slotsAvail := by
    simp only [statesIntoPbSlotsNeed] at hsa; omega
  refine wpOps_call_enc_into_pb (enc := s.sending_ek) (by rfl)
    (add_bound_le hab_bnd (k := 1120) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 1120))
    (add_bound_le hself_bnd (k := 8) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 8))
    hpa_enc hsa_enc (by sep_perm) fun _ pa1 sa1 hpa1 hsa1 => ?_
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 1176 0x28
  have hpa_dec : decPhys s.receiving_ct1 ≤ pa1 := by
    simp only [statesIntoPbPhysNeed] at hpa; omega
  have hsa_dec : decSlots s.receiving_ct1 ≤ sa1 := by
    simp only [statesIntoPbSlotsNeed] at hsa; omega
  refine wpOps_call_dec_into_pb (dec := s.receiving_ct1) (by rfl)
    (add_bound_le hab_bnd (k := 1176) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 1176))
    (add_bound_le hab_bnd (k := 640) (m := 0x190))
    (add_align8_le hab_al hab_bnd (k := 640))
    hpa_dec hsa_dec (by sep_perm) fun _ pa2 sa2 hpa2 hsa2 => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_ek.intoPb)
    (add_bound_le hab_bnd (k := 1120) (m := 0x38)) (by sep_perm) fun encPbBs HencPb hencPb_len hencPb_rec => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_ct1.intoPb)
    (add_bound_le hab_bnd (k := 1176) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdecPb_len hdecPb_rec => ?_
  rcases bs_words7 hencPb_len with ⟨e0, e1, e2, e3, e4, e5, e6, hencPb_eq⟩
  rcases bs_words5 hdecPb_len with ⟨d0, d1, d2, d3, d4, hdecPb_eq⟩
  rw [hencPb_eq, ptsTo_split_u64_7, hdecPb_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  vdec_carve_uninit selfPtr 0 0x3a0
  vdec_carve_uninit (ab 0) 0xa0 0x420
  vdec_carve_uninit (ab 0) 0x4f0 0xa0
  exact IRReaches.conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.headerSent s)
    physAvail slotsAvail _ _ pa2 sa2
    0x8000000000000002#64 dk0 dk1 dk2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    e0 e1 e2 e3 e4 e5 e6 d0 d1 d2 d3 d4 u.u19 0#64 u.u1 u.u2 u.u3
    (Hdk ∗ Hauth ∗ HencPb ∗ HdecPb)
    (by simp only [statesIntoPbPhysNeed]; omega)
    (by simp only [statesIntoPbSlotsNeed]; omega)
    (pack_pb_headerSent m.Block sretPtr s _ dkBs authBs encPbBs decPbBs
      (leBytes64 u.u19 ++ leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hdk Hauth HencPb HdecPb hsret_bnd hdk_len hauth_len hencPb_len hdecPb_len (by simp)
      hdk_rec hauth_rec hencPb_rec hdecPb_rec
      (by rw [hdk_eq, hauth_eq, hencPb_eq, hdecPb_eq]; simp only [List.append_assoc])))

/-! ## 4. `ct1`-Cloning Arms (`ct1Sampled`, `ekReceivedCt1Sampled`, `ct1Acknowledged`) -/

private theorem tail_b35_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail pa2 sa2 : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa2 : encPhys s.sending_ct1 + decPhys s.receiving_ek ≤ pa2)
    (hsa2 : encSlots s.sending_ct1 + decSlots s.receiving_ek ≤ sa2)
    (hpa2_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa2)
    (hsa2_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa2)
    (h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (hdrBs esBs authBs : List (BitVec 8)) (Hhdr Hes Hct1New Hauth : SepProp)
    (hhdr_len : hdrBs.length = 24) (hes_len : esBs.length = 24) (hauth_len : authBs.length = 48)
    (hhdr_eq : hdrBs = leBytes64 h0 ++ (leBytes64 h1 ++ leBytes64 h2))
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.hdr)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Sampled s) 35 [.i64 selfPtr, .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 sretPtr, .i64 newPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x190#64) 0x80 ∗
       PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x370 ∗
       ptsToU64 (ab 0 + 0x410#64) .full h0 ∗ ptsToU64 (ab 0 + 0x418#64) .full h1 ∗
       ptsToU64 (ab 0 + 0x420#64) .full h2 ∗ ptsToU64 (ab 0 + 0x428#64) .full es0 ∗
       ptsToU64 (ab 0 + 0x430#64) .full es1 ∗ ptsToU64 (ab 0 + 0x438#64) .full es2 ∗
       ptsToUninit (ab 0 + 0x440#64) 0xb0 ∗
       ptsToU64 (ab 0 + 0x4f0#64) .full a0 ∗ ptsToU64 (ab 0 + 0x4f8#64) .full a1 ∗
       ptsToU64 (ab 0 + 0x500#64) .full a2 ∗ ptsToU64 (ab 0 + 0x508#64) .full a3 ∗
       ptsToU64 (ab 0 + 0x510#64) .full a4 ∗ ptsToU64 (ab 0 + 0x518#64) .full a5 ∗
       ptsToUninit (ab 0 + 0x520#64) 0x70 ∗
       Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  rw [init152_eq]
  ir_enter
  vdec_carve_uninit (ab 0) 288 0x38
  refine wpOps_call_enc_into_pb (enc := s.sending_ct1) (pa := pa2) (sa := sa2) (by rfl)
    (add_bound_le hab_bnd (k := 288) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 288))
    (by omega) hself_al (by omega) (by omega) (by sep_perm) fun _ pa3 sa3 hpa3 hsa3 => ?_
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 344 0x28
  refine wpOps_call_dec_into_pb (dec := s.receiving_ek) (pa := pa3) (sa := sa3) (by rfl)
    (add_bound_le hab_bnd (k := 344) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 344))
    (add_bound_le hself_bnd (k := 0x210) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 0x210))
    (by omega) (by omega) (by sep_perm) fun _ pa4 sa4 hpa4 hsa4 => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_ct1.intoPb)
    (add_bound_le hab_bnd (k := 288) (m := 0x38)) (by sep_perm) fun encPbBs HencPb henc_len henc_rec => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_ek.intoPb)
    (add_bound_le hab_bnd (k := 344) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdec_len hdec_rec => ?_
  rcases bs_words7 henc_len with ⟨e0, e1, e2, e3, e4, e5, e6, henc_eq⟩
  rcases bs_words5 hdec_len with ⟨d0, d1, d2, d3, d4, hdec_eq⟩
  rw [henc_eq, ptsTo_split_u64_7, hdec_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  vdec_carve_uninit selfPtr 0 0x3a0
  vdec_carve_uninit (ab 0) 0xa0 0x420
  vdec_carve_uninit (ab 0) 0x4f0 0xa0
  exact IRReaches.conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.ct1Sampled s)
    physAvail slotsAvail _ _ pa4 sa4
    h0 h1 h2 es0 es1 es2 (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
    a0 a1 a2 a3 a4 a5 s.uc.epoch e0 e1 e2 e3 e4 e5 e6 d0 d1 d2 d3 d4
    (Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ HencPb ∗ HdecPb)
    (by simp only [statesIntoPbPhysNeed]; omega)
    (by simp only [statesIntoPbSlotsNeed]; omega)
    (pack_pb_ct1Sampled m.Block sretPtr s _ hdrBs esBs
      (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length)))
      authBs encPbBs decPbBs Hhdr Hes Hct1New Hauth HencPb HdecPb
      hsret_bnd hhdr_len hes_len (by simp) hauth_len henc_len hdec_len
      hhdr_rec hes_rec hct1_rec hauth_rec henc_rec hdec_rec
      (by rw [hhdr_eq, hes_eq, hauth_eq, henc_eq, hdec_eq]; simp only [List.append_assoc])))

private theorem join_b33_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr bufPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (cap physAvail slotsAvail pa1 sa1 : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hcap_le : s.uc.ct1.length ≤ cap) (hcap63 : cap < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hpa1 : encPhys s.sending_ct1 + decPhys s.receiving_ek ≤ pa1)
    (hsa1 : encSlots s.sending_ct1 + decSlots s.receiving_ek ≤ sa1)
    (hpa1_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa1)
    (hsa1_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa1)
    (h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (hdrBs esBs authBs : List (BitVec 8)) (Hhdr Hes Hct1New Hauth : SepProp)
    (hhdr_len : hdrBs.length = 24) (hes_len : esBs.length = 24) (hauth_len : authBs.length = 48)
    (hhdr_eq : hdrBs = leBytes64 h0 ++ (leBytes64 h1 ++ leBytes64 h2))
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.hdr)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Sampled s) 33 [.i64 selfPtr, .i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 s.uc.ct1.length),
          .i64 s.uc.epoch, .i64 bufPtr, .i64 sretPtr, .i64 newPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x190#64) 0x30 ∗
       ptsToU64 (selfPtr + 0x1c0#64) .full h0 ∗ ptsToU64 (selfPtr + 0x1c8#64) .full h1 ∗
       ptsToU64 (selfPtr + 0x1d0#64) .full h2 ∗
       ptsToU64 (selfPtr + 0x1d8#64) .full es0 ∗ ptsToU64 (selfPtr + 0x1e0#64) .full es1 ∗
       ptsToU64 (selfPtr + 0x1e8#64) .full es2 ∗
       ptsToUninit (selfPtr + 0x1f0#64) 0x20 ∗
       PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToU64 (ab 0 + 0xa0#64) .full a0 ∗ ptsToU64 (ab 0 + 0xa8#64) .full a1 ∗
       ptsToU64 (ab 0 + 0xb0#64) .full a2 ∗ ptsToU64 (ab 0 + 0xb8#64) .full a3 ∗
       ptsToU64 (ab 0 + 0xc0#64) .full a4 ∗ ptsToU64 (ab 0 + 0xc8#64) .full a5 ∗
       ptsToUninit (ab 0 + 0xd0#64) 0x4c0 ∗
       (if cap = 0 then emp else
         ptsTo bufPtr .full s.uc.ct1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length) ∗
         m.Block bufPtr cap) ∗
       Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
  ir_enter
  vdec_w64_steps
  constructor
  · intro hcz
    have hcap0 : cap = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hcz
    refine IRReaches.conseq Entails.rfl ?_
    simp only [hcap0, ↓reduceIte, emp_sepConj]
    vdec_carve_uninit selfPtr 0x190 0x80
    vdec_carve_uninit (ab 0) 0xa0 0x370
    vdec_carve_uninit (ab 0) 0x440 0xb0
    vdec_carve_uninit (ab 0) 0x520 0x70
    exact IRReaches.conseq (by sep_perm) (tail_b35_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail pa1 sa1
      hself_bnd hself_al hsret_bnd hpa1 hsa1 hpa1_lb hsa1_lb
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes Hct1New Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)
  · intro hcnz
    have hcap0 : cap ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hcnz; exact absurd hcnz (by decide)
    simp only [hcap0, ↓reduceIte]
    ir_enter
    refine wpOps_bupd_ptsTo_uninit (a := bufPtr) (bs := s.uc.ct1) (n := s.uc.ct1.length) rfl
      (by sep_frame; exact Entails.rfl) ?_
    have hbuf_merge :
        (ptsToUninit bufPtr s.uc.ct1.length ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length)) =
        ptsToUninit bufPtr cap := by
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hcap_le]
    refine wpOps_call_dealloc (ptr := bufPtr) (req := cap) (by rfl) hbuf_ne
      (by rw [← hbuf_merge]; sep_frame; exact Entails.rfl) ?_
    vdec_w64_steps
    vdec_carve_uninit selfPtr 0x190 0x80
    vdec_carve_uninit (ab 0) 0xa0 0x370
    vdec_carve_uninit (ab 0) 0x440 0xb0
    vdec_carve_uninit (ab 0) 0x520 0x70
    exact IRReaches.conseq (by sep_perm) (tail_b35_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail
      (pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa1
      hself_bnd hself_al hsret_bnd (by omega) hsa1 (by omega) hsa1_lb
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes Hct1New Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)

private theorem arm_ct1Sampled_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed encPhys decPhys (.ct1Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed encSlots decSlots (.ct1Sampled s) ≤ slotsAvail)
    (u : Init19) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Sampled s) 9 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
       UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  unfold UnchunkedCt1SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _)))) ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x190) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.hdr)
    (add_bound_le hself_bnd (k := 0x1c0) (m := 24)) (by sep_perm) fun hdrBs Hhdr hhdr_len hhdr_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.es)
    (add_bound_le hself_bnd (k := 0x1d8) (m := 24)) (by sep_perm) fun esBs Hes hes_len hes_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hhdr_len with ⟨h0, h1, h2, hhdr_eq⟩
  rcases bs_words3 hes_len with ⟨es0, es1, es2, hes_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3, hes_eq, ptsTo_split_u64_3]
  unfold SpqrByteVecOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
  apply IRReaches.exists_left; intro cap
  apply IRReaches.exists_left; intro bufPtr
  refine IRReaches.conseq (P' := ⌜(selfPtr + 0x1f0#64).toNat + 24 ≤ 2 ^ 64 ∧
      s.uc.ct1.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (IRReaches.pure_left fun ⟨_, hcap_le, hcap63, hbuf_ne, hbuf_bnd⟩ => ?_)
  ir_enter
  vdec_w64_steps
  have hmsb : (BitVec.ofNat 64 s.uc.ct1.length).getLsbD 63 = false :=
    bv64_msb_false_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)
  refine ⟨fun _ => ?_, fun h => by rw [hmsb] at h; exact absurd h (by decide)⟩
  ir_enter
  constructor
  · intro hlz
    have hlen0 : s.uc.ct1.length = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hlz
    ir_enter
    vdec_carve_uninit selfPtr 0x190 0x30
    vdec_carve_uninit selfPtr 0x1f0 0x20
    vdec_carve_uninit (ab 0) 0xd0 0x4c0
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ emp) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) (by decide) (by rw [hlen0]; decide)
        (by simp [hlen0]; exact Entails.rfl)
    exact IRReaches.conseq (by simp only [emp_sepConj]; sep_perm) (join_b33_ok hab selfPtr sretPtr bufPtr 1#64 s cap physAvail slotsAvail
      physAvail slotsAvail hself_bnd hself_al hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes emp Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)
  · intro hlnz
    have hlen0 : s.uc.ct1.length ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hlnz; exact absurd hlnz (by decide)
    have hcap_ne : cap ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte]
    ir_enter
    refine wpOps_call_shim ?_
    vdec_w64_steps
    refine wpOps_call_alloc (req := s.uc.ct1.length) (pa := physAvail) (sa := slotsAvail)
      (by rfl) (by omega) hct1
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by sep_frame; exact Entails.rfl) fun newPtr hnew_ne _ _ hnew_bnd => ?_
    vdec_w64_steps
    refine ⟨fun h => by simp [beq_iff_eq, hnew_ne] at h, fun _ => ?_⟩
    ir_enter
    refine wpOps_call_memcpy (bs := s.uc.ct1) (len := s.uc.ct1.length) (by rfl) rfl (by omega)
      hnew_bnd (by omega) (by sep_frame; exact Entails.rfl) ?_
    vdec_w64_steps
    vdec_carve_uninit selfPtr 0x190 0x30
    vdec_carve_uninit selfPtr 0x1f0 0x20
    vdec_carve_uninit (ab 0) 0xd0 0x4c0
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗
          (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length)) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) hnew_ne hnew_bnd
        (by simp [hlen0, ptsToUninit_zero]; sep_perm)
    exact IRReaches.conseq (by simp [hcap_ne]; sep_perm) (join_b33_ok hab selfPtr sretPtr bufPtr newPtr s cap physAvail slotsAvail
      (physAvail - mallocPhysCost s.uc.ct1.length) (slotsAvail - mallocSlotsCost s.uc.ct1.length)
      hself_bnd hself_al hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length) Hauth
      hhdr_len hes_len hauth_len hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)

private theorem tail_b39_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail pa2 sa2 : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa2 : encPhys s.sending_ct1 ≤ pa2) (hsa2 : encSlots s.sending_ct1 ≤ sa2)
    (hpa2_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa2)
    (hsa2_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa2)
    (es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (esBs ekBs authBs : List (BitVec 8)) (Hes Hek Hct1New Hauth : SepProp)
    (hes_len : esBs.length = 24) (hek_len : ekBs.length = 24) (hauth_len : authBs.length = 48)
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hek_eq : ekBs = leBytes64 ek0 ++ (leBytes64 ek1 ++ leBytes64 ek2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hek_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ekBs ∗ Hek) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.ek)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekReceivedCt1Sampled s) 39 [.i64 selfPtr, .i64 newPtr, .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToUninit selfPtr 8 ∗
       PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x198#64) 0x208 ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x370 ∗
       ptsToU64 (ab 0 + 0x410#64) .full es0 ∗ ptsToU64 (ab 0 + 0x418#64) .full es1 ∗
       ptsToU64 (ab 0 + 0x420#64) .full es2 ∗ ptsToU64 (ab 0 + 0x428#64) .full ek0 ∗
       ptsToU64 (ab 0 + 0x430#64) .full ek1 ∗ ptsToU64 (ab 0 + 0x438#64) .full ek2 ∗
       ptsToUninit (ab 0 + 0x440#64) 0xb0 ∗
       ptsToU64 (ab 0 + 0x4f0#64) .full a0 ∗ ptsToU64 (ab 0 + 0x4f8#64) .full a1 ∗
       ptsToU64 (ab 0 + 0x500#64) .full a2 ∗ ptsToU64 (ab 0 + 0x508#64) .full a3 ∗
       ptsToU64 (ab 0 + 0x510#64) .full a4 ∗ ptsToU64 (ab 0 + 0x518#64) .full a5 ∗
       ptsToUninit (ab 0 + 0x520#64) 0x70 ∗
       Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  rw [init152_eq]
  ir_enter
  vdec_carve_uninit (ab 0) 288 0x38
  refine wpOps_call_enc_into_pb (enc := s.sending_ct1) (by rfl)
    (add_bound_le hab_bnd (k := 288) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 288))
    (add_bound_le hself_bnd (k := 8) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 8))
    hpa2 hsa2 (by sep_perm) fun _ pa3 sa3 hpa3 hsa3 => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_ct1.intoPb)
    (add_bound_le hab_bnd (k := 288) (m := 0x38)) (by sep_perm) fun encPbBs HencPb henc_len henc_rec => ?_
  rcases bs_words7 henc_len with ⟨e0, e1, e2, e3, e4, e5, e6, henc_eq⟩
  rw [henc_eq, ptsTo_split_u64_7]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  vdec_carve_uninit selfPtr 0 0x3a0
  vdec_carve_uninit (ab 0) 0xa0 0x420
  vdec_carve_uninit (ab 0) 0x4f0 0xa0
  exact IRReaches.conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.ekReceivedCt1Sampled s)
    physAvail slotsAvail _ _ pa3 sa3
    0x8000000000000008#64 es0 es1 es2 ek0 ek1 ek2
    (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
    a0 a1 a2 a3 a4 a5 s.uc.epoch e0 e1 e2 e3 e4 e5 e6 0#64 u.u1 u.u2 u.u3
    (Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ HencPb)
    (by simp only [statesIntoPbPhysNeed]; omega)
    (by simp only [statesIntoPbSlotsNeed]; omega)
    (pack_pb_ekReceivedCt1Sampled m.Block sretPtr s _ esBs ekBs
      (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length)))
      authBs encPbBs (leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hes Hek Hct1New Hauth HencPb
      hsret_bnd hes_len hek_len (by simp) hauth_len henc_len (by simp)
      hes_rec hek_rec hct1_rec hauth_rec henc_rec
      (by rw [hes_eq, hek_eq, hauth_eq, henc_eq]; simp only [List.append_assoc])))

private theorem join_b37_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr bufPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (cap physAvail slotsAvail pa1 sa1 : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hcap_le : s.uc.ct1.length ≤ cap) (hcap63 : cap < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hpa1 : encPhys s.sending_ct1 ≤ pa1) (hsa1 : encSlots s.sending_ct1 ≤ sa1)
    (hpa1_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa1)
    (hsa1_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa1)
    (es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (esBs ekBs authBs : List (BitVec 8)) (Hes Hek Hct1New Hauth : SepProp)
    (hes_len : esBs.length = 24) (hek_len : ekBs.length = 24) (hauth_len : authBs.length = 48)
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hek_eq : ekBs = leBytes64 ek0 ++ (leBytes64 ek1 ++ leBytes64 ek2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hek_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ekBs ∗ Hek) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.ek)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekReceivedCt1Sampled s) 37 [.i64 selfPtr, .i64 (BitVec.ofNat 64 cap), .i64 newPtr,
          .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 bufPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToUninit selfPtr 8 ∗
       PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x198#64) 0x30 ∗
       ptsToU64 (selfPtr + 0x1c8#64) .full es0 ∗ ptsToU64 (selfPtr + 0x1d0#64) .full es1 ∗
       ptsToU64 (selfPtr + 0x1d8#64) .full es2 ∗
       ptsToU64 (selfPtr + 0x1e0#64) .full ek0 ∗ ptsToU64 (selfPtr + 0x1e8#64) .full ek1 ∗
       ptsToU64 (selfPtr + 0x1f0#64) .full ek2 ∗
       ptsToUninit (selfPtr + 0x1f8#64) 0x1a8 ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToU64 (ab 0 + 0xa0#64) .full a0 ∗ ptsToU64 (ab 0 + 0xa8#64) .full a1 ∗
       ptsToU64 (ab 0 + 0xb0#64) .full a2 ∗ ptsToU64 (ab 0 + 0xb8#64) .full a3 ∗
       ptsToU64 (ab 0 + 0xc0#64) .full a4 ∗ ptsToU64 (ab 0 + 0xc8#64) .full a5 ∗
       ptsToUninit (ab 0 + 0xd0#64) 0x4c0 ∗
       (if cap = 0 then emp else
         ptsTo bufPtr .full s.uc.ct1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length) ∗
         m.Block bufPtr cap) ∗
       Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
  ir_enter
  vdec_w64_steps
  constructor
  · intro hcz
    have hcap0 : cap = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hcz
    refine IRReaches.conseq Entails.rfl ?_
    simp only [hcap0, ↓reduceIte, emp_sepConj]
    vdec_carve_uninit selfPtr 0x198 0x208
    vdec_carve_uninit (ab 0) 0xa0 0x370
    vdec_carve_uninit (ab 0) 0x440 0xb0
    vdec_carve_uninit (ab 0) 0x520 0x70
    exact IRReaches.conseq (by sep_perm) (tail_b39_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail pa1 sa1
      hself_bnd hself_al hsret_bnd hpa1 hsa1 hpa1_lb hsa1_lb
      es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5
      u
      esBs ekBs authBs Hes Hek Hct1New Hauth hes_len hek_len hauth_len
      hes_eq hek_eq hauth_eq hes_rec hek_rec hct1_rec hauth_rec)
  · intro hcnz
    have hcap0 : cap ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hcnz; exact absurd hcnz (by decide)
    simp only [hcap0, ↓reduceIte]
    ir_enter
    refine wpOps_bupd_ptsTo_uninit (a := bufPtr) (bs := s.uc.ct1) (n := s.uc.ct1.length) rfl
      (by sep_frame; exact Entails.rfl) ?_
    have hbuf_merge :
        (ptsToUninit bufPtr s.uc.ct1.length ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length)) =
        ptsToUninit bufPtr cap := by
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hcap_le]
    refine wpOps_call_dealloc (ptr := bufPtr) (req := cap) (by rfl) hbuf_ne
      (by rw [← hbuf_merge]; sep_frame; exact Entails.rfl) ?_
    vdec_w64_steps
    vdec_carve_uninit selfPtr 0x198 0x208
    vdec_carve_uninit (ab 0) 0xa0 0x370
    vdec_carve_uninit (ab 0) 0x440 0xb0
    vdec_carve_uninit (ab 0) 0x520 0x70
    exact IRReaches.conseq (by sep_perm) (tail_b39_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail
      (pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa1
      hself_bnd hself_al hsret_bnd (by omega) hsa1 (by omega) hsa1_lb
      es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5
      u
      esBs ekBs authBs Hes Hek Hct1New Hauth hes_len hek_len hauth_len
      hes_eq hek_eq hauth_eq hes_rec hek_rec hct1_rec hauth_rec)

private theorem arm_ekReceivedCt1Sampled_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed encPhys decPhys (.ekReceivedCt1Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed encSlots decSlots (.ekReceivedCt1Sampled s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 392) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekReceivedCt1Sampled s) 19 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 10#64 ∗
       ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 0x218#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  unfold ChunkedEkReceivedCt1SampledOwn UnchunkedCt1SentEkReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (Entails.trans (sepConj_elim_right _ _)
      (sepConj_mono_right _ (sepConj_elim_right _ _)))))) ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x198) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.es)
    (add_bound_le hself_bnd (k := 0x1c8) (m := 24)) (by sep_perm) fun esBs Hes hes_len hes_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.ek)
    (add_bound_le hself_bnd (k := 0x1e0) (m := 24)) (by sep_perm) fun ekBs Hek hek_len hek_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hes_len with ⟨es0, es1, es2, hes_eq⟩
  rcases bs_words3 hek_len with ⟨ek0, ek1, ek2, hek_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6, hes_eq, ptsTo_split_u64_3, hek_eq, ptsTo_split_u64_3]
  unfold SpqrByteVecOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
  apply IRReaches.exists_left; intro cap
  apply IRReaches.exists_left; intro bufPtr
  refine IRReaches.conseq (P' := ⌜(selfPtr + 0x1f8#64).toNat + 24 ≤ 2 ^ 64 ∧
      s.uc.ct1.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (IRReaches.pure_left fun ⟨_, hcap_le, hcap63, hbuf_ne, hbuf_bnd⟩ => ?_)
  ir_enter
  vdec_w64_steps
  have hmsb : (BitVec.ofNat 64 s.uc.ct1.length).getLsbD 63 = false :=
    bv64_msb_false_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)
  refine ⟨fun _ => ?_, fun h => by rw [hmsb] at h; exact absurd h (by decide)⟩
  ir_enter
  constructor
  · intro hlz
    have hlen0 : s.uc.ct1.length = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hlz
    ir_enter
    refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
    vdec_carve_uninit selfPtr 0 8
    vdec_carve_uninit selfPtr 0x198 0x30
    vdec_carve_uninit selfPtr 0x1f8 0x1a8
    vdec_carve_uninit (ab 0) 0xd0 0x4c0
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ emp) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) (by decide) (by rw [hlen0]; decide)
        (by simp [hlen0]; exact Entails.rfl)
    exact IRReaches.conseq (by simp only [emp_sepConj]; sep_perm) (join_b37_ok hab selfPtr sretPtr bufPtr 1#64 s cap physAvail slotsAvail
      physAvail slotsAvail hself_bnd hself_al hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5
      u
      esBs ekBs authBs Hes Hek emp Hauth hes_len hek_len hauth_len
      hes_eq hek_eq hauth_eq hes_rec hek_rec hct1_rec hauth_rec)
  · intro hlnz
    have hlen0 : s.uc.ct1.length ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hlnz; exact absurd hlnz (by decide)
    have hcap_ne : cap ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte]
    ir_enter
    refine wpOps_call_shim ?_
    vdec_w64_steps
    refine wpOps_call_alloc (req := s.uc.ct1.length) (pa := physAvail) (sa := slotsAvail)
      (by rfl) (by omega) hct1
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by sep_frame; exact Entails.rfl) fun newPtr hnew_ne _ _ hnew_bnd => ?_
    vdec_w64_steps
    refine ⟨fun h => by simp [beq_iff_eq, hnew_ne] at h, fun _ => ?_⟩
    ir_enter
    refine wpOps_call_memcpy (bs := s.uc.ct1) (len := s.uc.ct1.length) (by rfl) rfl (by omega)
      hnew_bnd (by omega) (by sep_frame; exact Entails.rfl) ?_
    vdec_w64_steps
    refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
    vdec_carve_uninit selfPtr 0 8
    vdec_carve_uninit selfPtr 0x198 0x30
    vdec_carve_uninit selfPtr 0x1f8 0x1a8
    vdec_carve_uninit (ab 0) 0xd0 0x4c0
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗
          (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length)) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) hnew_ne hnew_bnd
        (by simp [hlen0, ptsToUninit_zero]; sep_perm)
    exact IRReaches.conseq (by simp [hcap_ne]; sep_perm) (join_b37_ok hab selfPtr sretPtr bufPtr newPtr s cap physAvail slotsAvail
      (physAvail - mallocPhysCost s.uc.ct1.length) (slotsAvail - mallocSlotsCost s.uc.ct1.length)
      hself_bnd hself_al hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5
      u
      esBs ekBs authBs Hes Hek (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length) Hauth
      hes_len hek_len hauth_len hes_eq hek_eq hauth_eq hes_rec hek_rec hct1_rec hauth_rec)

private theorem tail_b31_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail pa2 sa2 : Nat)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa2 : decPhys s.receiving_ek ≤ pa2) (hsa2 : decSlots s.receiving_ek ≤ sa2)
    (hpa2_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa2)
    (hsa2_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa2)
    (h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (hdrBs esBs authBs : List (BitVec 8)) (Hhdr Hes Hct1New Hauth : SepProp)
    (hhdr_len : hdrBs.length = 24) (hes_len : esBs.length = 24) (hauth_len : authBs.length = 48)
    (hhdr_eq : hdrBs = leBytes64 h0 ++ (leBytes64 h1 ++ leBytes64 h2))
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.hdr)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Acknowledged s) 31 [.i64 newPtr, .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x80 ∗
       PolyDecoderOwn m.Block (ab 0 + 288#64) .full s.receiving_ek ∗
       ptsToUninit (ab 0 + 688#64) 0x240 ∗
       ptsToU64 (ab 0 + 0x4f0#64) .full h0 ∗ ptsToU64 (ab 0 + 0x4f8#64) .full h1 ∗
       ptsToU64 (ab 0 + 0x500#64) .full h2 ∗ ptsToU64 (ab 0 + 0x508#64) .full es0 ∗
       ptsToU64 (ab 0 + 0x510#64) .full es1 ∗ ptsToU64 (ab 0 + 0x518#64) .full es2 ∗
       ptsToUninit (ab 0 + 0x520#64) 0x30 ∗
       ptsToU64 (ab 0 + 0x550#64) .full a0 ∗ ptsToU64 (ab 0 + 0x558#64) .full a1 ∗
       ptsToU64 (ab 0 + 0x560#64) .full a2 ∗ ptsToU64 (ab 0 + 0x568#64) .full a3 ∗
       ptsToU64 (ab 0 + 0x570#64) .full a4 ∗ ptsToU64 (ab 0 + 0x578#64) .full a5 ∗
       ptsToUninit (ab 0 + 0x580#64) 0x10 ∗
       Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  rw [init152_eq]
  ir_enter
  vdec_carve_uninit (ab 0) 1168 0x28
  refine wpOps_call_dec_into_pb (dec := s.receiving_ek) (by rfl)
    (add_bound_le hab_bnd (k := 1168) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 1168))
    (add_bound_le hab_bnd (k := 288) (m := 0x190))
    (add_align8_le hab_al hab_bnd (k := 288))
    hpa2 hsa2 (by sep_perm) fun _ pa3 sa3 hpa3 hsa3 => ?_
  refine wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_ek.intoPb)
    (add_bound_le hab_bnd (k := 1168) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdec_len hdec_rec => ?_
  rcases bs_words5 hdec_len with ⟨d0, d1, d2, d3, d4, hdec_eq⟩
  rw [hdec_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  vdec_carve_uninit (ab 0) 0xa0 0x420
  vdec_carve_uninit (ab 0) 0x4f0 0xa0
  exact IRReaches.conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.ct1Acknowledged s)
    physAvail slotsAvail _ _ pa3 sa3
    0x8000000000000009#64 h0 h1 h2 es0 es1 es2
    (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
    a0 a1 a2 a3 a4 a5 s.uc.epoch d0 d1 d2 d3 d4 u.u18 u.u19 0#64 u.u1 u.u2 u.u3
    (Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ HdecPb)
    (by simp only [statesIntoPbPhysNeed]; omega)
    (by simp only [statesIntoPbSlotsNeed]; omega)
    (pack_pb_ct1Acknowledged m.Block sretPtr s _ hdrBs esBs
      (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length)))
      authBs decPbBs
      (leBytes64 u.u18 ++ leBytes64 u.u19 ++ leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hhdr Hes Hct1New Hauth HdecPb
      hsret_bnd hhdr_len hes_len (by simp) hauth_len hdec_len (by simp)
      hhdr_rec hes_rec hct1_rec hauth_rec hdec_rec
      (by rw [hhdr_eq, hes_eq, hauth_eq, hdec_eq]; simp only [List.append_assoc])))

private theorem join_b29_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr bufPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (cap physAvail slotsAvail pa1 sa1 : Nat)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hcap_le : s.uc.ct1.length ≤ cap) (hcap63 : cap < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hpa1 : decPhys s.receiving_ek ≤ pa1) (hsa1 : decSlots s.receiving_ek ≤ sa1)
    (hpa1_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa1)
    (hsa1_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa1)
    (h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (hdrBs esBs authBs : List (BitVec 8)) (Hhdr Hes Hct1New Hauth : SepProp)
    (hhdr_len : hdrBs.length = 24) (hes_len : esBs.length = 24) (hauth_len : authBs.length = 48)
    (hhdr_eq : hdrBs = leBytes64 h0 ++ (leBytes64 h1 ++ leBytes64 h2))
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.hdr)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Acknowledged s) 29 [.i64 selfPtr, .i64 (BitVec.ofNat 64 cap), .i64 newPtr,
          .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 bufPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToUninit selfPtr 0x38 ∗
       ptsToU64 (selfPtr + 0x38#64) .full h0 ∗ ptsToU64 (selfPtr + 0x40#64) .full h1 ∗
       ptsToU64 (selfPtr + 0x48#64) .full h2 ∗
       ptsToU64 (selfPtr + 0x50#64) .full es0 ∗ ptsToU64 (selfPtr + 0x58#64) .full es1 ∗
       ptsToU64 (selfPtr + 0x60#64) .full es2 ∗
       ptsToUninit (selfPtr + 0x68#64) 0x338 ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x80 ∗
       PolyDecoderOwn m.Block (ab 0 + 288#64) .full s.receiving_ek ∗
       ptsToUninit (ab 0 + 688#64) 0x160 ∗
       ptsToU64 (ab 0 + 0x410#64) .full a0 ∗ ptsToU64 (ab 0 + 0x418#64) .full a1 ∗
       ptsToU64 (ab 0 + 0x420#64) .full a2 ∗ ptsToU64 (ab 0 + 0x428#64) .full a3 ∗
       ptsToU64 (ab 0 + 0x430#64) .full a4 ∗ ptsToU64 (ab 0 + 0x438#64) .full a5 ∗
       ptsToUninit (ab 0 + 0x440#64) 0x150 ∗
       (if cap = 0 then emp else
         ptsTo bufPtr .full s.uc.ct1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length) ∗
         m.Block bufPtr cap) ∗
       Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
  ir_enter
  vdec_w64_steps
  constructor
  · intro hcz
    have hcap0 : cap = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hcz
    refine IRReaches.conseq Entails.rfl ?_
    simp only [hcap0, ↓reduceIte, emp_sepConj]
    vdec_carve_uninit selfPtr 0 0x3a0
    vdec_carve_uninit (ab 0) 688 0x240
    vdec_carve_uninit (ab 0) 0x520 0x30
    vdec_carve_uninit (ab 0) 0x580 0x10
    exact IRReaches.conseq (by sep_perm) (tail_b31_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail pa1 sa1
      hsret_bnd hpa1 hsa1 hpa1_lb hsa1_lb
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes Hct1New Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)
  · intro hcnz
    have hcap0 : cap ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hcnz; exact absurd hcnz (by decide)
    simp only [hcap0, ↓reduceIte]
    ir_enter
    refine wpOps_bupd_ptsTo_uninit (a := bufPtr) (bs := s.uc.ct1) (n := s.uc.ct1.length) rfl
      (by sep_frame; exact Entails.rfl) ?_
    have hbuf_merge :
        (ptsToUninit bufPtr s.uc.ct1.length ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length)) =
        ptsToUninit bufPtr cap := by
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hcap_le]
    refine wpOps_call_dealloc (ptr := bufPtr) (req := cap) (by rfl) hbuf_ne
      (by rw [← hbuf_merge]; sep_frame; exact Entails.rfl) ?_
    vdec_w64_steps
    vdec_carve_uninit selfPtr 0 0x3a0
    vdec_carve_uninit (ab 0) 688 0x240
    vdec_carve_uninit (ab 0) 0x520 0x30
    vdec_carve_uninit (ab 0) 0x580 0x10
    exact IRReaches.conseq (by sep_perm) (tail_b31_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail
      (pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa1
      hsret_bnd (by omega) hsa1 (by omega) hsa1_lb
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes Hct1New Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)

private theorem arm_ct1Acknowledged_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed encPhys decPhys (.ct1Acknowledged s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed encSlots decSlots (.ct1Acknowledged s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 392) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Acknowledged s) 3 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 11#64 ∗
       UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x88#64) .full s.receiving_ek ∗
       ptsTo (selfPtr + 0x218#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, _, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold UnchunkedCt1SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine IRReaches.conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _)))) ?_
  refine irReaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 8) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.hdr)
    (add_bound_le hself_bnd (k := 0x38) (m := 24)) (by sep_perm) fun hdrBs Hhdr hhdr_len hhdr_rec => ?_
  refine irReaches_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.es)
    (add_bound_le hself_bnd (k := 0x50) (m := 24)) (by sep_perm) fun esBs Hes hes_len hes_rec => ?_
  refine irReaches_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_bound_le hself_bnd (k := 0x88) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  unfold SpqrByteVecOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
  apply IRReaches.exists_left; intro cap
  apply IRReaches.exists_left; intro bufPtr
  refine IRReaches.conseq (P' := ⌜(selfPtr + 0x68#64).toNat + 24 ≤ 2 ^ 64 ∧
      s.uc.ct1.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (IRReaches.pure_left fun ⟨_, hcap_le, hcap63, hbuf_ne, hbuf_bnd⟩ => ?_)
  let ct1HdrBs := leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))
  have hct1Hdr_len : ct1HdrBs.length = 24 := by simp [ct1HdrBs]
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full hdrBs ∗
       ptsTo (selfPtr + 0x50#64) .full esBs ∗
       ptsToU64 (selfPtr + 0x68#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (selfPtr + 0x70#64) .full bufPtr ∗
       ptsToU64 (selfPtr + 0x78#64) .full (BitVec.ofNat 64 s.uc.ct1.length) ∗
       ptsToU64 (selfPtr + 0x80#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x88#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ hdrBs ++ esBs ++ ct1HdrBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (bs1 := authBs) (by simp [hauth_len, hhdr_len, hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := hdrBs) (by simp [hhdr_len, hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := esBs) (by simp [hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := ct1HdrBs) (by simp [hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len]),
        ptsTo_split_u64_3]
    simp only [hauth_len, hhdr_len, hes_len, hct1Hdr_len, Carbon.Pure.leBytes64_length,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm
  ir_enter
  vdec_carve_uninit (ab 0) 160 0x210
  refine wpOps_call_memcpy (bs := authBs ++ hdrBs ++ esBs ++ ct1HdrBs ++ leBytes64 s.uc.epoch ++ decBs)
    (len := 0x210) (by rfl) (by simp [hauth_len, hhdr_len, hes_len, hct1Hdr_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x210))
    (add_bound_le hself_bnd (k := 8) (m := 0x210))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (authBs ++ hdrBs ++ esBs ++ ct1HdrBs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full (authBs ++ hdrBs ++ esBs) ∗
       ptsToU64 (ab 0 + 0x100#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 0x108#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 0x110#64) .full (BitVec.ofNat 64 s.uc.ct1.length) ∗
       ptsToU64 (ab 0 + 0x118#64) .full s.uc.epoch ∗
       ptsTo (ab 0 + 288#64) .full decBs) := by
    rw [List.append_assoc (authBs ++ hdrBs ++ esBs), List.append_assoc (authBs ++ hdrBs ++ esBs),
        List.append_assoc ct1HdrBs,
        ptsTo_append (bs1 := authBs ++ hdrBs ++ esBs) (by simp [hauth_len, hhdr_len, hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := ct1HdrBs) (by simp [hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len]),
        ptsTo_split_u64_3]
    simp only [List.length_append, hauth_len, hhdr_len, hes_len, hct1Hdr_len,
      Carbon.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm
  rw [hsplit_dst, ← hmerge_src]
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hhdr_len with ⟨h0, h1, h2, hhdr_eq⟩
  rcases bs_words3 hes_len with ⟨es0, es1, es2, hes_eq⟩
  refine wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := authBs ++ hdrBs ++ esBs) (n := 96)
    (by simp [hauth_len, hhdr_len, hes_len]) (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x88#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_reloc_reconstruct (hdec_rec (ab 0 + 288#64) (add_bound_le hab_bnd (k := 288) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3, hes_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  vdec_w64_steps
  have hmsb : (BitVec.ofNat 64 s.uc.ct1.length).getLsbD 63 = false :=
    bv64_msb_false_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)
  refine ⟨fun h => by rw [hmsb] at h; exact absurd h (by decide), fun _ => ?_⟩
  ir_enter
  constructor
  · intro hlz
    have hlen0 : s.uc.ct1.length = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hlz
    ir_enter
    refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
    vdec_carve_uninit selfPtr 0 0x38
    vdec_carve_uninit selfPtr 0x68 0x338
    vdec_carve_uninit (ab 0) 0xa0 0x80
    vdec_carve_uninit (ab 0) 688 0x160
    vdec_carve_uninit (ab 0) 0x440 0x150
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ emp) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) (by decide) (by rw [hlen0]; decide)
        (by simp [hlen0]; exact Entails.rfl)
    exact IRReaches.conseq (by simp only [emp_sepConj]; sep_perm) (join_b29_ok hab selfPtr sretPtr bufPtr 1#64 s cap physAvail slotsAvail
      physAvail slotsAvail hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes emp Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)
  · intro hlnz
    have hlen0 : s.uc.ct1.length ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hlnz; exact absurd hlnz (by decide)
    have hcap_ne : cap ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte]
    ir_enter
    refine wpOps_call_shim ?_
    vdec_w64_steps
    refine wpOps_call_alloc (req := s.uc.ct1.length) (pa := physAvail) (sa := slotsAvail)
      (by rfl) (by omega) hct1
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by sep_frame; exact Entails.rfl) fun newPtr hnew_ne _ _ hnew_bnd => ?_
    vdec_w64_steps
    refine ⟨fun h => by simp [beq_iff_eq, hnew_ne] at h, fun _ => ?_⟩
    ir_enter
    refine wpOps_call_memcpy (bs := s.uc.ct1) (len := s.uc.ct1.length) (by rfl) rfl (by omega)
      hnew_bnd (by omega) (by sep_frame; exact Entails.rfl) ?_
    vdec_w64_steps
    refine irReaches_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
    vdec_carve_uninit selfPtr 0 0x38
    vdec_carve_uninit selfPtr 0x68 0x338
    vdec_carve_uninit (ab 0) 0xa0 0x80
    vdec_carve_uninit (ab 0) 688 0x160
    vdec_carve_uninit (ab 0) 0x440 0x150
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗
          (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length)) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) hnew_ne hnew_bnd
        (by simp [hlen0, ptsToUninit_zero]; sep_perm)
    exact IRReaches.conseq (by simp [hcap_ne]; sep_perm) (join_b29_ok hab selfPtr sretPtr bufPtr newPtr s cap physAvail slotsAvail
      (physAvail - mallocPhysCost s.uc.ct1.length) (slotsAvail - mallocSlotsCost s.uc.ct1.length)
      hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length) Hauth
      hhdr_len hes_len hauth_len hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)

/-! ## 5. Main `B0` Switch & Top-Level `AbiCallOk` Contracts -/

private theorem statesIntoPbCallees_symAddr6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (encPhys encSlots : PolyEncoder → Nat)
    (decPhys decSlots : PolyDecoder → Nat) (encSN decSN allocSN deallocSN : Nat) :
    (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN).symAddr 6 =
      pl.atomAddr statesIntoPbJtAtom.id := by
  change pl.atomAddr statesIntoPbJtAtom.id + 0#64 = _
  exact BitVec.add_zero _

private theorem wpSwitch_hit {onJump : VDec.IR.BlockId → List Val → SepProp → Prop}
    {env : List Val} {v : BitVec 64} {P : SepProp}
    {cases : List (BitVec 64 × VDec.IR.BlockId × List Nat)}
    {tgt : VDec.IR.BlockId} {argIdxs : List Nat}
    (hmem : cases.find? (fun c => v == c.1) = some (v, tgt, argIdxs))
    (h : onJump tgt (VDec.IR.envGetList env argIdxs) P) :
    wpSwitch onJump env v P cases := by
  induction cases with
  | nil => simp at hmem
  | cons c rest ih =>
    rcases c with ⟨k, t, a⟩
    dsimp only [wpSwitch]
    by_cases hvk : v = k
    · subst hvk
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, rfl⟩
      exact ⟨fun _ => h, fun hne => absurd rfl hne⟩
    · have hbeq : (v == k) = false := beq_false_of_ne hvk
      simp only [List.find?_cons, hbeq] at hmem
      exact ⟨fun heq => absurd heq hvk, fun _ => ih hmem⟩

private theorem b0_dispatch (post tailPost : List Val → SepProp)
    (sretArg selfArg tagWord u0 : BitVec 64) (idx : Nat) (jtVal : BitVec 16)
    (targetBid : VDec.IR.BlockId) (targetArgIdxs : List Nat) (targetArgs : List Val)
    {P Rest : SepProp}
    (hidx_bnd : 2 * idx + 2 ≤ statesIntoPbJtAtom.bytes.length)
    (hjt_eq : Arm64.word16OfBytesLE statesIntoPbJtAtom.bytes (2 * idx) = jtVal)
    (hidx_addr :
      (pl.atomAddr statesIntoPbJtAtom.id +
        ((if Arm64.ConditionHolds .HI (Carbon.subPState tagWord 1#64)
          then tagWord - 2#64 else 7#64) <<< (1 % 64))) =
      pl.atomAddr statesIntoPbJtAtom.id + BitVec.ofNat 64 (2 * idx))
    (hperm : P ⊢ ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes ∗
      ptsToU64 selfArg .full tagWord ∗ ptsToU64 (ab 0) .full u0 ∗ Rest)
    (hsw : [(0x0000#64, 1, [13, 16]), (0x00c7#64, 12, [13, 16]),
         (0x005d#64, 7, [13, 16]), (0x0098#64, 8, [13, 16]),
         (0x000a#64, 2, [13, 16]), (0x00fc#64, 14, [13, 16]),
         (0x011d#64, 15, [13, 16]), (0x00b6#64, 9, [13, 16]),
         (0x0182#64, 19, [13, 16]), (0x0041#64, 3, [13, 16]),
         (0x014d#64, 16, [13, 16])].find?
        (fun c => BitVec.zeroExtend 64 (BitVec.zeroExtend 32 jtVal) == c.1) =
      some (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 jtVal), targetBid, targetArgIdxs))
    (hargs : VDec.IR.envGetList
        [Val.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 jtVal)),
         Val.i32 (BitVec.zeroExtend 32 jtVal),
         Val.i64 (pl.atomAddr statesIntoPbJtAtom.id +
           ((if Arm64.ConditionHolds .HI (Carbon.subPState tagWord 1#64)
             then tagWord - 2#64 else 7#64) <<< (1 % 64))),
         Val.i64 ((if Arm64.ConditionHolds .HI (Carbon.subPState tagWord 1#64)
           then tagWord - 2#64 else 7#64) <<< (1 % 64)),
         Val.i64 (pl.atomAddr statesIntoPbJtAtom.id),
         Val.i64 (if Arm64.ConditionHolds .HI (Carbon.subPState tagWord 1#64)
           then tagWord - 2#64 else 7#64),
         Val.i64 7#64, Val.i32 7#32, Val.flags (Carbon.subPState tagWord 1#64),
         Val.i64 (tagWord - 1#64), Val.i64 1#64, Val.i64 (tagWord - 2#64), Val.i64 2#64,
         Val.i64 selfArg, Val.i64 0#64, Val.i64 tagWord, Val.i64 sretArg, Val.i64 0#64,
         Val.i64 0#64, Val.i64 (ab 0), Val.i64 selfArg, Val.i64 sretArg]
        targetArgIdxs = targetArgs)
    (hk : IRReaches spqrStatesIntoPbIR
      (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab post targetBid targetArgs
      (ptsToU64 selfArg .full tagWord ∗ ptsToU64 (ab 0) .full 0#64 ∗ Rest) tailPost) :
    IRReaches spqrStatesIntoPbIR
      (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab post 0 [.i64 sretArg, .i64 selfArg] P tailPost := by
  refine IRReaches.conseq hperm ?_
  ir_enter
  vdec_w64_ops
  refine wpOps_load16_u32_slice (base := pl.atomAddr statesIntoPbJtAtom.id)
    (dq := .discarded) (fullBs := statesIntoPbJtAtom.bytes) (idx := idx)
    (by sep_perm) ?_ hidx_bnd ?_
  · dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
    rw [statesIntoPbCallees_symAddr6]
    exact hidx_addr
  · refine wpOps.conseq (Entails.trans (by sep_perm : _ ⊢
        ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes ∗
        (ptsToU64 selfArg .full tagWord ∗ ptsToU64 (ab 0) .full 0#64 ∗ Rest))
      (sepConj_elim_right _ _)) ?_
    vdec_w64_ops
    apply wpOps_nil_switch_intro
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
    rw [statesIntoPbCallees_symAddr6, hjt_eq]
    refine wpSwitch_hit hsw ?_
    have h7 : BitVec.zeroExtend 64 7#32 = 7#64 := rfl
    rw [h7, hargs]
    exact hk

end IrProofs

private theorem states_into_pb_ir_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (encPhys : PolyEncoder → Nat) (encSlots : PolyEncoder → Nat)
    (decPhys : PolyDecoder → Nat) (decSlots : PolyDecoder → Nat)
    (encSN decSN allocSN deallocSN : Nat)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (ab : AllocaId → BitVec 64) (init160 : List (BitVec 8))
    (sretArg selfArg : BitVec 64)
    (hab : AllocaBaseOk [1424] ab) (hinit160 : init160.length = 160) :
    IRReaches spqrStatesIntoPbIR
      (statesIntoPbCallees pl m encPhys encSlots decPhys decSlots encSN decSN allocSN deallocSN)
      ab
      (fun rv =>
        abiCallPostSret
          (statesIntoPbVDecSpec pl m.Heap m.Block selfPtr sretPtr st
            physAvail slotsAvail
            (statesIntoPbPhysNeed encPhys decPhys st)
            (statesIntoPbSlotsNeed encSlots decSlots st)
            (statesIntoPbMcs encSN decSN allocSN deallocSN))
          [.i64 sretArg, .i64 selfArg] 0 rv ∗
        ptsToUninit (ab 0) 1424 ∗ emp)
      spqrStatesIntoPbIR.entry [.i64 sretArg, .i64 selfArg]
      ((statesIntoPbVDecSpec pl m.Heap m.Block selfPtr sretPtr st
          physAvail slotsAvail
          (statesIntoPbPhysNeed encPhys decPhys st)
          (statesIntoPbSlotsNeed encSlots decSlots st)
          (statesIntoPbMcs encSN decSN allocSN deallocSN)).pre { x8 := sretArg, x0 := selfArg } ∗
        ptsTo (ab 0) .full init160 ∗
        ptsToUninit (ab 0 + 160#64) (1424 - 160))
      (tailPost := fun rv => abiCallPostSret
        (statesIntoPbVDecSpec pl m.Heap m.Block selfPtr sretPtr st
          physAvail slotsAvail
          (statesIntoPbPhysNeed encPhys decPhys st)
          (statesIntoPbSlotsNeed encSlots decSlots st)
          (statesIntoPbMcs encSN decSN allocSN deallocSN))
        [.i64 sretArg, .i64 selfArg] 0 rv) := by
  dsimp only [statesIntoPbVDecSpec, spqrStatesIntoPbIR]
  rw [sepConj_assoc]
  refine IRReaches.pure_left fun hpre => ?_
  rcases hpre with ⟨rfl, rfl, hself_bnd, hself_al, hsret_bnd, hsret_al, hpa, hsa⟩
  refine IRReaches.conseq (P' := ptsTo (ab 0) .full init160 ∗
      (ptsToUninit sretArg 0xe0 ∗ StatesOwn m.Block selfArg .full st ∗
       m.Heap physAvail slotsAvail ∗
       ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes ∗
       ptsToUninit (ab 0 + 160#64) (1424 - 160))) (by sep_perm) ?_
  refine IRReaches.conseq (sepConj_mono_left _ (ptsTo_split_init160 (ab 0) hinit160)) ?_
  rw [sepExists_sepConj_left]; apply IRReaches.exists_left; intro u0
  rw [sepExists_sepConj_left]; apply IRReaches.exists_left; intro u
  cases st with
  | keysUnsampled s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro tail
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 864⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 2#64 u0 0 0x0000#16
      1 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact IRReaches.conseq (by sep_perm) (arm_keysUnsampled_ok selfArg sretArg s physAvail slotsAvail hself_bnd hsret_bnd
      u tail htail)
  | keysSampled s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro tail
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 3#64 u0 1 0x00c7#16
      12 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact IRReaches.conseq (by sep_perm) (arm_keysSampled_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hself_al hsret_bnd hpa hsa
      u tail htail)
  | headerSent s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro tail
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 4#64 u0 2 0x005d#16
      7 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact IRReaches.conseq (by sep_perm) (arm_headerSent_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hself_al hsret_bnd hpa hsa
      u tail htail)
  | ct1Received s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro tail
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 5#64 u0 3 0x0098#16
      8 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact IRReaches.conseq (by sep_perm) (arm_ct1Received_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hself_al hsret_bnd hpa hsa
      u tail htail)
  | ekSentCt1Received s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro tail
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 6#64 u0 4 0x000a#16
      2 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact IRReaches.conseq (by sep_perm) (arm_ekSentCt1Received_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hsret_bnd hpa hsa
      u tail htail)
  | noHeaderReceived s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro tail
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 7#64 u0 5 0x00fc#16
      14 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact IRReaches.conseq (by sep_perm) (arm_noHeaderReceived_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hsret_bnd hpa hsa
      u tail htail)
  | headerReceived s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro tail
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 440⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 8#64 u0 6 0x011d#16
      15 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact IRReaches.conseq (by sep_perm) (arm_headerReceived_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hsret_bnd hpa hsa
      u tail htail)
  | ct1Sampled s =>
    dsimp only [StatesOwn]
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun _ => ?_)
    unfold PolyEncoderTag64Own
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro pad1
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨henc_bnd, hpad1⟩ => ?_)
    cases hs : s.sending_ct1.s with
    | points pts =>
      dsimp only
      refine IRReaches.conseq (P' := ⌜pts.length = 16⌝ ∗ _) (by sep_perm)
        (IRReaches.pure_left fun hpts => ?_)
      refine b0_dispatch _ _ sretArg selfArg 0#64 u0 7 0x00b6#16
        9 [13, 16] [.i64 selfArg, .i64 sretArg]
        (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
      have htag64 : ∀ R,
          (ptsToU64 selfArg .full 0#64 ∗ Carbon.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
           ptsTo (selfArg + 0x18c#64) .full pad1 ∗
           LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn m.Block (selfArg + 8#64) .full pts ∗ R) ⊢
          (PolyEncoderOwn m.Block selfArg .full s.sending_ct1 ∗ R) := by
        intro R
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 selfArg .full 0#64 ∗ Carbon.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
           ptsTo (selfArg + 0x18c#64) .full pad1 ∗
           LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn m.Block (selfArg + 8#64) .full pts) ∗ R)
          (sepConj_mono_left R ?_)
        refine Entails.trans ?_ (polyEncoderTag64Own_entails_polyEncoderOwn m.Block selfArg .full s.sending_ct1)
        unfold PolyEncoderTag64Own; rw [hs]
        refine sepEx pad1 (pure_sepConj_intro_left ⟨henc_bnd, hpad1⟩ ?_)
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hpts Entails.rfl)))
        sep_perm
      refine IRReaches.conseq (Entails.trans (by sep_frame; exact Entails.rfl) (htag64 _)) ?_
      exact IRReaches.conseq (by sep_perm) (arm_ct1Sampled_ok hab selfArg sretArg s physAvail slotsAvail hct1
        hself_bnd hself_al hsret_bnd hpa hsa
        u)
    | polys polys =>
      dsimp only
      refine IRReaches.conseq (P' := ⌜polys.length = 16⌝ ∗ _) (by sep_perm)
        (IRReaches.pure_left fun hpolys => ?_)
      refine b0_dispatch _ _ sretArg selfArg 1#64 u0 7 0x00b6#16
        9 [13, 16] [.i64 selfArg, .i64 sretArg]
        (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
      have htag64 : ∀ R,
          (ptsToU64 selfArg .full 1#64 ∗ Carbon.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
           ptsTo (selfArg + 0x18c#64) .full pad1 ∗
           LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn m.Block (selfArg + 8#64) .full polys ∗ R) ⊢
          (PolyEncoderOwn m.Block selfArg .full s.sending_ct1 ∗ R) := by
        intro R
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 selfArg .full 1#64 ∗ Carbon.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
           ptsTo (selfArg + 0x18c#64) .full pad1 ∗
           LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn m.Block (selfArg + 8#64) .full polys) ∗ R)
          (sepConj_mono_left R ?_)
        refine Entails.trans ?_ (polyEncoderTag64Own_entails_polyEncoderOwn m.Block selfArg .full s.sending_ct1)
        unfold PolyEncoderTag64Own; rw [hs]
        refine sepEx pad1 (pure_sepConj_intro_left ⟨henc_bnd, hpad1⟩ ?_)
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hpolys Entails.rfl)))
        sep_perm
      refine IRReaches.conseq (Entails.trans (by sep_frame; exact Entails.rfl) (htag64 _)) ?_
      exact IRReaches.conseq (by sep_perm) (arm_ct1Sampled_ok hab selfArg sretArg s physAvail slotsAvail hct1
        hself_bnd hself_al hsret_bnd hpa hsa
        u)
  | ekReceivedCt1Sampled s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro tail
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 10#64 u0 8 0x0182#16
      19 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact IRReaches.conseq (by sep_perm) (arm_ekReceivedCt1Sampled_ok hab selfArg sretArg s physAvail slotsAvail hct1
      hself_bnd hself_al hsret_bnd hpa hsa
      u tail htail)
  | ct1Acknowledged s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro tail
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 11#64 u0 9 0x0041#16
      3 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact IRReaches.conseq (by sep_perm) (arm_ct1Acknowledged_ok hab selfArg sretArg s physAvail slotsAvail hct1
      hself_bnd hsret_bnd hpa hsa
      u tail htail)
  | ct2Sampled s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply IRReaches.exists_left; intro tail
    refine IRReaches.conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗ _)
      (by sep_perm) (IRReaches.pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 12#64 u0 10 0x014d#16
      16 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact IRReaches.conseq (by sep_perm) (arm_ct2Sampled_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hself_al hsret_bnd hpa hsa
      u tail htail)

public section

/-- Exact-budget `AbiCallOk` contract for `statesIntoPbAtom` given `StatesIntoPbDeps`. -/
theorem states_into_pb_atom_ok_exact_of_deps {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : StatesIntoPbDeps onExit pl ctx m)
    (hpl : SpqrStatesIntoPbPlacement pl)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail stackNeed : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (hstk : statesIntoPbStackNeed deps.encStackNeed deps.decStackNeed
      deps.allocStackNeed deps.deallocStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded statesIntoPbAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesIntoPbJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr statesIntoPbAtom.id) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st)
        stackNeed) := by
  let mcs := statesIntoPbMcs deps.encStackNeed deps.decStackNeed
    deps.allocStackNeed deps.deallocStackNeed
  have hbase : AbiCallOk onExit (pl.atomAddr statesIntoPbAtom.id) ctx
      (statesIntoPbVDecSpec pl m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) mcs) :=
    liftFnAtom_abi_sret_sound_alloca1_mat160
      statesIntoPbAtom spqrStatesIntoPbMachCFG spqrStatesIntoPbHints spqrStatesIntoPbIR
      (statesIntoPbCallees pl m deps.encPhys deps.encSlots deps.decPhys deps.decSlots
        deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed)
      (statesIntoPbVDecSpec pl m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) mcs)
      mcs 1424 hcode spqrStatesIntoPb_decompiled spqrStatesIntoPb_all64
      rfl rfl rfl rfl (by omega) (by omega) rfl {}
      (states_into_pb_callees_ok m deps hpl)
      (by decide)
      (by
        have h16 : 16 ≤ mcs := Nat.le_max_left _ _
        simp only [VDec.Lift.FrameLayout.allAllocasNonNull, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl (by omega))
      (fun ab init160 sretArg selfArg hab hinit160 =>
        states_into_pb_ir_ok m deps.encPhys deps.encSlots deps.decPhys deps.decSlots
          deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed
          selfPtr sretPtr st physAvail slotsAvail hct1 ab init160 sretArg selfArg hab hinit160)
  refine abiCallOk_conseq_ctx (spec := statesIntoPbVDecSpec pl m.Heap m.Block selfPtr sretPtr st
      physAvail slotsAvail (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) mcs) ?_ ?_ (fun _ _ => Entails.rfl) hbase
  · dsimp only [statesIntoPbVDecSpec, statesIntoPbSpec, mcs, statesIntoPbMcs]
    simpa [statesIntoPbStackNeed] using hstk
  · intro rb
    dsimp only [statesIntoPbVDecSpec, statesIntoPbSpec]
    have hjt' : ctx ⊢ ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes := by
      refine Entails.trans hjt ?_
      unfold RODataAtomLoaded
      refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
      rw [Carbon.ObjLink.dataAtomRealizesSlice_noRelocs_eq hreal rfl (by decide)]
      exact Entails.rfl
    exact Entails.trans (sepConj_mono_left _ hjt') (by sep_perm)

/-- Monotone-budget `AbiCallOk` contract for `statesIntoPbAtom` given `StatesIntoPbDeps`. -/
theorem states_into_pb_atom_ok_of_deps {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : StatesIntoPbDeps onExit pl ctx m)
    (hpl : SpqrStatesIntoPbPlacement pl)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (hphys_le : statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physNeed)
    (hslots_le : statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsNeed)
    (hstk_le : statesIntoPbStackNeed deps.encStackNeed deps.decStackNeed
      deps.allocStackNeed deps.deallocStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded statesIntoPbAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesIntoPbJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr statesIntoPbAtom.id) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_conseq_ctx (Nat.le_refl stackNeed) ?_ ?_
    (states_into_pb_atom_ok_exact_of_deps m deps hpl selfPtr sretPtr st
      physAvail slotsAvail stackNeed hct1 hstk_le hcode hjt)
  · intro rb
    dsimp only [statesIntoPbSpec]
    refine Entails.trans (sepConj_elim_right ctx _) ?_
    refine pure_sepConj_elim_left fun ⟨h0, h8, hsb, hsa, hrb, hra, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left ⟨h0, h8, hsb, hsa, hrb, hra, le_trans hphys_le hp, le_trans hslots_le hs⟩
      Entails.rfl
  · intro _ _
    dsimp only [statesIntoPbSpec]
    refine sepExists_elim fun pa => sepExists_elim fun sa =>
      pure_sepConj_elim_left fun ⟨hp, hs⟩ =>
        sepEx pa (sepEx sa (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))

/-- Atom-level `AbiCallOk` contract for `States::into_pb`
(`rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom`). -/
theorem states_into_pb_atom_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : SpqrStatesIntoPbPlacement pl)
    (encPhys : PolyEncoder → Nat) (encSlots : PolyEncoder → Nat)
    (decPhys : PolyDecoder → Nat) (decSlots : PolyDecoder → Nat)
    (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (hphys_le : statesIntoPbPhysNeed encPhys decPhys st ≤ physNeed)
    (hslots_le : statesIntoPbSlotsNeed encSlots decSlots st ≤ slotsNeed)
    (hstk_le : statesIntoPbStackNeed encStackNeed decStackNeed
      allocStackNeed deallocStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded
      spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom pl)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hshim :
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocStackNeed))
    (henc : ∀ (outPtr srcPtr : BitVec 64) (enc : PolyEncoder) (pa sa : Nat),
      outPtr.toNat + 0x38 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
      srcPtr.toNat + 0x190 ≤ 2 ^ 64 → srcPtr.toNat % 8 = 0 →
      AbiCallOk onExit
        (pl.atomAddr rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom.id)
        ctx
        (polyEncoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr enc
          pa sa (encPhys enc) (encSlots enc) encStackNeed))
    (hdec : ∀ (outPtr srcPtr : BitVec 64) (dec : PolyDecoder) (pa sa : Nat),
      outPtr.toNat + 0x28 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
      srcPtr.toNat + 0x190 ≤ 2 ^ 64 → srcPtr.toNat % 8 = 0 →
      AbiCallOk onExit
        (pl.atomAddr rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom.id)
        ctx
        (polyDecoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr dec
          pa sa (decPhys dec) (decSlots dec) decStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom.id)
      ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_into_pb_atom_ok_of_deps m
    { encPhys, encSlots, decPhys, decSlots,
      encStackNeed, decStackNeed, allocStackNeed, deallocStackNeed,
      memcpy_ok := hmemcpy, shim_ok := hshim, alloc_ok := halloc, dealloc_ok := hdealloc,
      enc_into_pb_ok := henc, dec_into_pb_ok := hdec }
    hpl selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed stackNeed
    hct1 hphys_le hslots_le hstk_le hcode hjt

/-- Symbol-level `AbiCallOk` contract for EXPORT `spqrStatesIntoPbSym`
(`_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pb`). -/
@[fn_spec "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pb"]
theorem states_into_pb_sym_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : SpqrStatesIntoPbPlacement pl)
    (encPhys : PolyEncoder → Nat) (encSlots : PolyEncoder → Nat)
    (decPhys : PolyDecoder → Nat) (decSlots : PolyDecoder → Nat)
    (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (hphys_le : statesIntoPbPhysNeed encPhys decPhys st ≤ physNeed)
    (hslots_le : statesIntoPbSlotsNeed encSlots decSlots st ≤ slotsNeed)
    (hstk_le : statesIntoPbStackNeed encStackNeed decStackNeed
      allocStackNeed deallocStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded
      spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom pl)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hshim :
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocStackNeed))
    (henc : ∀ (outPtr srcPtr : BitVec 64) (enc : PolyEncoder) (pa sa : Nat),
      outPtr.toNat + 0x38 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
      srcPtr.toNat + 0x190 ≤ 2 ^ 64 → srcPtr.toNat % 8 = 0 →
      AbiCallOk onExit
        (pl.atomAddr rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom.id)
        ctx
        (polyEncoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr enc
          pa sa (encPhys enc) (encSlots enc) encStackNeed))
    (hdec : ∀ (outPtr srcPtr : BitVec 64) (dec : PolyDecoder) (pa sa : Nat),
      outPtr.toNat + 0x28 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
      srcPtr.toNat + 0x190 ≤ 2 ^ 64 → srcPtr.toNat % 8 = 0 →
      AbiCallOk onExit
        (pl.atomAddr rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom.id)
        ctx
        (polyDecoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr dec
          pa sa (decPhys dec) (decSlots dec) decStackNeed)) :
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hpl.sym_states_into_pb]
  exact states_into_pb_atom_ok m hpl
    encPhys encSlots decPhys decSlots
    encStackNeed decStackNeed allocStackNeed deallocStackNeed
    selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed stackNeed
    hct1 hphys_le hslots_le hstk_le
    hcode hjt hmemcpy hshim halloc hdealloc henc hdec

end

end LibsignalBinary.Proofs.Spqr.StatesIntoPb
