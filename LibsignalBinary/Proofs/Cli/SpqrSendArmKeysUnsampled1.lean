/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendRawVec

/-!
# `States::KeysUnsampled` Arm Phase 1 (`0x0178..0x0368 -> 0x0a20`) (`Cli.SpqrSendArmKeysUnsampled1`)

Proves Phase 1 of the `States::KeysUnsampled` arm (`SendArmEntry` -> `KeysUnsampledAt0a20`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon.ObjLink (LinkPlacement)
open Carbon (SepProp SepPersistent Qp Dfrac Entails MachineRegs CalleeSavedPreserved Reaches emp ptsTo
  ptsToU64 ptsToUninit regsOwn StackBelow ptsTo_append ptsToUninit_add sepConj_comm sepConj_assoc
  sepConj_mono sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator PolyEncoder Chunk V1Send V1State PqRatchetState
  States expectEncodeBytes spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith spqrDecodeState
  pqRatchetStateToPb sendAfterStates send sendPanicsPureB MlKem)
open LibsignalBinary.Generated.Cli (libsignal_cli_ratchet_cst16_off20Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (UnchunkedKeysUnsampledOwn StatesOwn SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter spqrSendTapeAfter_eq_drop_of_rem)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (spqrSendNextPtrAfter CliSpqrSendBudgets CliSpqrSendExtDeps)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (spqrSendNextPtrAfter_of_tape_drop
  sampleNttTerminates_keysUnsampled statesSend_ok_of_no_panic generate_coinsTapePad_eq
  expectEncodeBytes_spqrPolyApi_eq_ok spqrPolyApi_next_chunk_eq_ok bokTight_after_statesSend)
open LibsignalBinary.Proofs.Cli.SpqrSendRawVec (RustVecU8CapOwn rustVecU8Own_eq_exists_cap ratchet_do_reserve_grow_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (CliSpqrSendArmsExtraDeps SimdCalleeSaved
  simdCalleeSaved_of_call SavedCalleeRegsOwn SendArmEntry)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (ctx_send_code ctx_cst16_off20 ctx_memcpy_ok
  ctx_coins_fill_drop_ok reaches_forget_ptsTo reaches_materialize_pull roData_ptsTo_with_bounds
  leBytes128_word128_exact ptsToU64_pair_eq_ptsTo16 AuthHdrChunks AuthHeapOwn
  authenticatorOwn_to_chunks authenticatorOwn_half_split authenticatorOwn_half_rejoin
  drop_min_eq_drop macHdr_length_eq_32)

attribute [local irreducible] CliSpqrSendLoadedCtx SpqrOnceStorageInv Mlkem768FromSeedTerminates spqrHkdfWith
set_option maxRecDepth 100000

/-! ## 1. Arm Heap & Stack Budgets and Pure `KeysUnsampled` Unpacker -/

/-- Physical-page heap budget consumed by the `States::KeysUnsampled` arm (`0x0178..0x0bfc`). -/
@[expose] def keysUnsampledArmPhys (B : CliSpqrSendBudgets) : Nat :=
  mallocPhysCost 64 + mallocPhysCost 1152 + mallocPhysCost 2400 +
    B.authMacHdrPhys + reallocPhysCost 128 + B.encodeBytesPhys 96 + B.nextChunkPhys

/-- Heap-slot budget consumed by the `States::KeysUnsampled` arm (`0x0178..0x0bfc`). -/
@[expose] def keysUnsampledArmSlots (B : CliSpqrSendBudgets) : Nat :=
  mallocSlotsCost 64 + mallocSlotsCost 1152 + mallocSlotsCost 2400 +
    B.authMacHdrSlots + reallocSlotsCost 128 + B.encodeBytesSlots 96 + B.nextChunkSlots

/-- Callee downward stack headroom required by the `States::KeysUnsampled` arm (`0x0178..0x0bfc`). -/
@[expose] def keysUnsampledArmStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) : Nat :=
  Nat.max 80 (Nat.max B.mlkemFromSeedStack (Nat.max m.mallocStackNeed
    (Nat.max B.authMacHdrStack (Nat.max (96 + Nat.max 64 m.reallocStackNeed)
      (Nat.max B.encodeBytesStack (Nat.max B.nextChunkStack m.freeStackNeed))))))

theorem keysUnsampled_send_unpack {F : ShaCompress} {K : MlKem}
    {stateBs tape : List (BitVec 8)} {stPb : PqRatchetState} {v1Pb : V1State}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F)}
    (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hdec : spqrDecodeState stateBs = .ok stPb) (hinner : stPb.inner = some (.v1 v1Pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.keysUnsampled s))
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false) :
    let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
    Mlkem768FromSeedTerminates seed ∧ ∃ (mac : List (BitVec 8)) (enc0 enc1 : PolyEncoder) (chunk : Chunk),
      s.uc.auth.macHdr F s.uc.epoch (K.fromSeed seed).1.toList = .ok mac ∧ mac.length = 32 ∧
      PolyEncoder.encodeBytes ((K.fromSeed seed).1.toList ++ mac) = .ok (.ok enc0) ∧
      PolyEncoder.nextChunk enc0 = .ok (enc1, chunk) ∧
      spqrSendTapeAfter F K stateBs tape = tape.drop (min tape.length 64) ∧
      (∀ nextPtr, spqrSendNextPtrAfter F K nextPtr stateBs tape = nextPtr + BitVec.ofNat 64 (min tape.length 64)) ∧
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := s.uc.auth, ek := (K.fromSeed seed).2.1.toList, dk := (K.fromSeed seed).2.2.toList }, sending_hdr := enc1 }
      let sOut : V1Send spqrPolyApi (spqrAuthApi F) := { state := .keysSampled s', msg := { epoch := s.uc.epoch, payload := .hdr chunk }, key := none }
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state ∧
      (BOkTight (.keysUnsampled s) → BOkTight sOut.state) := by
  have hsterm := sampleNttTerminates_keysUnsampled hterm hdec hinner hfpb
  obtain ⟨sOut, tape', hst, hsend⟩ := statesSend_ok_of_no_panic hdec hinner hfpb hnp
  have hbok_fn : BOkTight (.keysUnsampled s) → BOkTight sOut.state := fun hb => bokTight_after_statesSend hb hst
  refine ⟨hsterm, ?_⟩; let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
  have hgen : CryptoVerification.LibsignalSpqrV1.generate K (coinsTapePad tape) =
      .ok ({ ek := (K.fromSeed seed).2.1.toList, dk := (K.fromSeed seed).2.2.toList, hdr := (K.fromSeed seed).1.toList }, (coinsTapePad tape).drop 64) :=
    generate_coinsTapePad_eq K tape
  unfold States.send CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header at hst
  rw [hgen] at hst; dsimp only [spqrAuthApi, CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Except.mapError, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic] at hst
  cases hmac : Authenticator.macHdr F s.uc.auth s.uc.epoch (K.fromSeed seed).1.toList with
  | error _ => rw [hmac] at hst; cases hst
  | ok mac =>
    rw [hmac] at hst; dsimp only at hst
    cases henc : expectEncodeBytes spqrPolyApi "v1/chunked/send_ek.rs:63" ((K.fromSeed seed).1.toList ++ mac) with
    | error _ => rw [henc] at hst; cases hst
    | ok enc0 =>
      rw [henc] at hst; dsimp only at hst
      cases hnc : spqrPolyApi.next_chunk enc0 with
      | error _ => rw [hnc] at hst; cases hst
      | ok pair =>
        rcases pair with ⟨enc1, chunk⟩; rw [hnc] at hst; dsimp only at hst
        injection hst with hp; injection hp with hsOut htape'; subst hsOut htape'
        have hrem : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).2 = (coinsTapePad tape).drop 64 := by rw [hsend]
        have htape_eq := spqrSendTapeAfter_eq_drop_of_rem (by decide : 64 ≤ 64) hrem
        exact ⟨mac, enc0, enc1, chunk, rfl, macHdr_length_eq_32 hmac, expectEncodeBytes_spqrPolyApi_eq_ok henc,
          spqrPolyApi_next_chunk_eq_ok hnc, htape_eq.trans (drop_min_eq_drop tape 64).symm,
          fun nextPtr => spqrSendNextPtrAfter_of_tape_drop htape_eq, by rw [hsend]; rfl, hbok_fn⟩

attribute [local irreducible] send sendAfterStates sendPanicsPureB spqrSendTapeAfter spqrSendNextPtrAfter
/-! ## 2. Slice Helpers & Mid-Arm Cut-Point `KeysUnsampledAt0a20` (`0x0a20`) -/

theorem simd_eq {rb0 rb1 rb2 : MachineRegs} (h : SimdCalleeSaved rb0 rb1)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl) (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl) (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl) (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl) (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    SimdCalleeSaved rb0 rb2 := by unfold SimdCalleeSaved at h ⊢; rw [h8, h9, h10, h11, h12, h13, h14, h15]; exact h

theorem simd_call {rb0 rb1 rb2 rb3 : MachineRegs} (h : SimdCalleeSaved rb0 rb1) (hcs : CalleeSavedPreserved rb2 rb3)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl) (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl) (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl) (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl) (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    SimdCalleeSaved rb0 rb3 := simdCalleeSaved_of_call (simd_eq h h8 h9 h10 h11 h12 h13 h14 h15) hcs

private theorem split_64_into_4x16 (xs : List (BitVec 8)) (h : xs.length = 64) :
    ∃ x0 x1 x2 x3 : List (BitVec 8),
      x0.length = 16 ∧ x1.length = 16 ∧ x2.length = 16 ∧ x3.length = 16 ∧ xs = x0 ++ (x1 ++ (x2 ++ x3)) := by
  refine ⟨xs.take 16, (xs.drop 16).take 16, (xs.drop 32).take 16, xs.drop 48,
    by simp [h], by simp [h], by simp [h], by simp [h], ?_⟩
  have c1 := (List.take_append_drop 16 xs).symm; have c2 := (List.take_append_drop 16 (xs.drop 16)).symm
  have c3 := (List.take_append_drop 16 (xs.drop 32)).symm
  rw [List.drop_drop] at c2 c3; conv => lhs; rw [c1, c2, c3]

private theorem ptsTo64_split_4x16 (p : BitVec 64) {xs x0 x1 x2 x3 : List (BitVec 8)}
    (h0 : x0.length = 16) (h1 : x1.length = 16) (h2 : x2.length = 16) (h3 : x3.length = 16)
    (hcat : xs = x0 ++ (x1 ++ (x2 ++ x3))) :
    ptsTo p .full xs =
      (ptsTo p .full x0 ∗ ptsTo (p + 16#64) .full x1 ∗ ptsTo (p + 32#64) .full x2 ∗ ptsTo (p + 48#64) .full x3) := by
  subst hcat
  rw [ptsTo_append (by simp [h0, h1, h2, h3]), h0, ptsTo_append (by simp [h1, h2, h3]), h1,
      ptsTo_append (by simp [h2, h3]), h2]; simp only [BitVec.add_assoc]; rfl

private theorem kp_split_parts (K : MlKem) (seed : List.Vector (BitVec 8) 64) (p : BitVec 64) :
    ptsTo p .full (K.keyPair seed).toList =
      (ptsTo p .full ((K.keyPair seed).toList.take 1152) ∗ ptsTo (p + 0x480#64) .full (K.fromSeed seed).2.1.toList ∗
       ptsTo (p + 0x900#64) .full (K.fromSeed seed).1.toList ∗ ptsTo (p + 0x940#64) .full ((K.keyPair seed).toList.drop 2368)) := by
  let kp := (K.keyPair seed).toList; have hkp : kp.length = 2400 := (K.keyPair seed).2
  have hek : (K.fromSeed seed).2.1.toList = (kp.drop 1152).take 1152 := MlKem.fromSeed_ek K seed
  have hhdr : (K.fromSeed seed).1.toList = (kp.drop 2304).take 64 := MlKem.fromSeed_hdr K seed
  have hcat_kp : kp = kp.take 1152 ++ ((K.fromSeed seed).2.1.toList ++ ((K.fromSeed seed).1.toList ++ kp.drop 2368)) := by
    have c1 := (List.take_append_drop 1152 kp).symm; have c2 := (List.take_append_drop 1152 (kp.drop 1152)).symm
    have c3 := (List.take_append_drop 64 (kp.drop 2304)).symm
    rw [List.drop_drop] at c2 c3; rw [← hek] at c2; rw [← hhdr] at c3
    exact c1.trans (congrArg (kp.take 1152 ++ ·) (c2.trans (congrArg (_ ++ ·) c3)))
  conv => lhs; change ptsTo p .full kp; rw [hcat_kp]
  have l0 : (kp.take 1152).length = 1152 := by simp [hkp]
  have l1 : (K.fromSeed seed).2.1.toList.length = 1152 := (K.fromSeed seed).2.1.2
  have lh : (K.fromSeed seed).1.toList.length = 64 := (K.fromSeed seed).1.2
  have lt : (kp.drop 2368).length = 32 := by simp [hkp]
  rw [ptsTo_append (by simp [l0, l1, lh, lt]), l0, ptsTo_append (by simp [l1, lh, lt]), l1,
      ptsTo_append (by simp [lh, lt]), lh]; simp only [BitVec.add_assoc]; rfl

private theorem kp_split_parts_ex (K : MlKem) (seed : List.Vector (BitVec 8) 64) :
    ∃ kpLo kpHi : List (BitVec 8), kpLo.length = 1152 ∧ kpHi.length = 32 ∧ ∀ (p : BitVec 64),
      ptsTo p .full (K.keyPair seed).toList =
        (ptsTo p .full kpLo ∗ ptsTo (p + 0x480#64) .full (K.fromSeed seed).2.1.toList ∗
         ptsTo (p + 0x900#64) .full (K.fromSeed seed).1.toList ∗ ptsTo (p + 0x940#64) .full kpHi) :=
  ⟨(K.keyPair seed).toList.take 1152, (K.keyPair seed).toList.drop 2368, by simp, by simp, fun p => kp_split_parts K seed p⟩

private theorem cst16_off20_eq :
    libsignal_cli_ratchet_cst16_off20Atom.bytes = leBytes64 0x480#64 ++ leBytes64 0x960#64 := by decide

private theorem extract_lo64 (hi lo : BitVec 64) : (hi ++ lo).extractLsb' 0 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt; rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hlt]

@[expose] def KeysUnsampledAt0a20 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (hdr ek dk mac : List (BitVec 8)) (enc0 enc1 : PolyEncoder) (chunk : Chunk) : SepProp :=
  let sp := rb0.sp - 0x1f80#64
  let remPhys := B.encodeBytesPhys 96 + B.nextChunkPhys + chainAndEncodePhys
  let remSlots := B.encodeBytesSlots 96 + B.nextChunkSlots + chainAndEncodeSlots
  ∃ₛ (physCur slotsCur macCap : Nat) (macPtr newHdrPtr ekPtr dkPtr : BitVec 64)
     (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64),
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 s.uc.auth.rootKey.length cap1 ptr1 s.uc.auth.macKey.length
    ⌜rb.sp = sp ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧ SimdCalleeSaved rb0 rb ∧
      rb.x19 = sretPtr ∧ rb.x20 = BitVec.ofNat 64 macCap ∧ rb.x21 = macPtr ∧
      rb.x22 = s.uc.epoch ∧ rb.x23 = newHdrPtr ∧ rb.x24 = 64#64 ∧ rb.x25 = 32#64 ∧
      rb.x26 = sp + 0x1260#64 ∧ rb.x28 = sp + 0x1060#64 ∧ rb.x29 = rb0.sp - 0x60#64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      hdr.length = 64 ∧ mac.length = 32 ∧ ek.length = 1152 ∧ dk.length = 2400 ∧
      a0.length = 16 ∧ a1.length = 16 ∧ a2.length = 16 ∧
      32 ≤ macCap ∧ macCap < 2 ^ 63 ∧ macPtr ≠ 0#64 ∧ macPtr.toNat + macCap ≤ 2 ^ 64 ∧
      newHdrPtr ≠ 0#64 ∧ newHdrPtr.toNat + 128 ≤ 2 ^ 64 ∧ ekPtr ≠ 0#64 ∧ ekPtr.toNat + 1152 ≤ 2 ^ 64 ∧
      dkPtr ≠ 0#64 ∧ dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ PolyEncoder.encodeBytes (hdr ++ mac) = .ok (.ok enc0) ∧
      PolyEncoder.nextChunk enc0 = .ok (enc1, chunk) ∧ remPhys ≤ physCur ∧ remSlots ≤ slotsCur ∧
      physAvail - physNeed ≤ physCur - remPhys ∧ slotsAvail - slotsNeed ≤ slotsCur - remSlots⌝ ∗
    regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
    OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
    OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0xff0 - 0xb0) ∗
    ptsTo (sp + 0xff0#64) .full a0 ∗ ptsTo (sp + 0x1000#64) .full a1 ∗ ptsTo (sp + 0x1010#64) .full a2 ∗
    ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
    ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
    ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
    ptsToU64 (sp + 0x1050#64) .full s.uc.epoch ∗ ptsToUninit (sp + 0x1058#64) (0x1bc0 - 0x1058) ∗
    ptsToU64 (sp + 0x1bc0#64) .full 128#64 ∗ ptsToU64 (sp + 0x1bc8#64) .full newHdrPtr ∗
    ptsToU64 (sp + 0x1bd0#64) .full 64#64 ∗ ptsToUninit (sp + 0x1bd8#64) (0x1f20 - 0x1bd8) ∗
    AuthHeapOwn m.Block s.uc.auth cap0 ptr0 cap1 ptr1 ∗
    ptsTo ekPtr .full ek ∗ m.Block ekPtr 1152 ∗ ptsTo dkPtr .full dk ∗ m.Block dkPtr 2400 ∗
    ptsTo macPtr .full mac ∗ ptsToUninit (macPtr + 32#64) (macCap - 32) ∗ m.Block macPtr macCap ∗
    ptsTo newHdrPtr .full (hdr ++ mac) ∗ ptsToUninit (newHdrPtr + 96#64) 32 ∗ m.Block newHdrPtr 128 ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 0x48 ∗
    RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape) ∗
    SpqrOnceStorageInv pl ∗ m.Heap physCur slotsCur

/-! ## 3. Phase 1 (`0x0178..0x0368` + `0x2e6c..0x2e84` -> `0x0a20`) -/

private theorem leBytes128_pair_32 {xs : List (BitVec 8)} (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE xs 0) ++ leBytes128 (word128OfBytesLE xs 16) = xs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      show (xs.drop 16).take 16 = xs.drop 16 by simp [h], List.take_append_drop]

private theorem spqrByteVecOwn_unpack_pos (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = n) (hn : n ≠ 0) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢ ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
      ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ n ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗ ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 n) (cap - n) ∗ block bufPtr cap := by
  subst hlen; change RustVecU8Own block hdrPtr .full bs ⊢ _; rw [rustVecU8Own_eq_exists_cap]; dsimp only [RustVecU8CapOwn]
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hhdr, hle, hlt, hne, hbnd⟩
  have hc0 : cap ≠ 0 := by omega
  simp only [hc0, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl

set_option maxHeartbeats 300000 in
private theorem keys_unsampled_01f4_to_0294 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr epoch : BitVec 64) (seed : List.Vector (BitVec 8) 64) (physMid slotsMid calleeStack : Nat)
    (rb0 rb_in : MachineRegs) (R_frame : SepProp) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsn_80 : 80 ≤ calleeStack) (hsn_al : m.mallocStackNeed ≤ calleeStack)
    (hpa_req : mallocPhysCost 64 + mallocPhysCost 1152 + mallocPhysCost 2400 ≤ physMid)
    (hsa_req : mallocSlotsCost 64 + mallocSlotsCost 1152 + mallocSlotsCost 2400 ≤ slotsMid)
    (hsp_in : rb_in.sp = rb0.sp - 0x1f80#64) (hsimd_in : SimdCalleeSaved rb0 rb_in)
    (hx19_in : rb_in.x19 = sretPtr) (hx22_in : rb_in.x22 = epoch) (hx24_in : rb_in.x24 = (rb0.sp - 0x1f80#64) + 0x950#64)
    (hx26_in : rb_in.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28_in : rb_in.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64)
    (hx29_in : rb_in.x29 = rb0.sp - 0x60#64) {post : BitVec 64 → SepProp}
    (hk : ∀ (rb294 : MachineRegs) (hdrPtr ekPtr dkPtr : BitVec 64),
      let sp := rb0.sp - 0x1f80#64
      rb294.sp = sp → SimdCalleeSaved rb0 rb294 → rb294.x19 = sretPtr → rb294.x20 = hdrPtr → rb294.x21 = ekPtr →
      rb294.x22 = epoch → rb294.x23 = dkPtr → rb294.x24 = sp + 0x950#64 → rb294.x25 = 0x960#64 →
      rb294.x26 = sp + 0x1260#64 → rb294.x27 = sp + 0x1260#64 → rb294.x28 = sp + 0x1060#64 → rb294.x29 = rb0.sp - 0x60#64 →
      hdrPtr ≠ 0#64 → hdrPtr.toNat + 64 ≤ 2 ^ 64 → ekPtr ≠ 0#64 → ekPtr.toNat + 1152 ≤ 2 ^ 64 →
      dkPtr ≠ 0#64 → dkPtr.toNat + 2400 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0294#64)
        (ctx ∗ regsOwn rb294 ∗ StackBelow sp calleeStack ∗ ptsToUninit (sp + 0x1260#64) 2400 ∗
         ptsTo hdrPtr .full (K.fromSeed seed).1.toList ∗ m.Block hdrPtr 64 ∗
         ptsTo ekPtr .full (K.fromSeed seed).2.1.toList ∗ m.Block ekPtr 1152 ∗
         ptsTo dkPtr .full (K.fromSeed seed).2.2.toList ∗ m.Block dkPtr 2400 ∗
         m.Heap (physMid - mallocPhysCost 64 - mallocPhysCost 1152 - mallocPhysCost 2400)
           (slotsMid - mallocSlotsCost 64 - mallocSlotsCost 1152 - mallocSlotsCost 2400) ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x01f4#64)
      (ctx ∗ regsOwn rb_in ∗ StackBelow sp calleeStack ∗ ptsTo (sp + 0x1260#64) .full (K.keyPair seed).toList ∗
       m.Heap physMid slotsMid ∗ R_frame) post := by
  intro sp; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_pk1 := hpl.no_veneers spqrSendCoinsAtom.id 0x01fc; have hven_na1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0204
  have hven_al1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0210; have hven_pk2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0234
  have hven_na2 := hpl.no_veneers spqrSendCoinsAtom.id 0x023c; have hven_al2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0248
  have hven_mc2 := hpl.no_veneers spqrSendCoinsAtom.id 0x025c; have hven_na3 := hpl.no_veneers spqrSendCoinsAtom.id 0x0260
  have hven_al3 := hpl.no_veneers spqrSendCoinsAtom.id 0x026c; have hven_mc3 := hpl.no_veneers spqrSendCoinsAtom.id 0x0290
  have hrb_in :
      rb_in = { rb_in with sp := sp, x19 := sretPtr, x22 := epoch, x24 := sp + 0x950#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb_in; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_in]; clear hrb_in; obtain ⟨kpLo, kpHi, _, _, hkp_parts⟩ := kp_split_parts_ex K seed
  have hkp_split := hkp_parts (sp + 0x1260#64)
  simp only [BitVec.add_assoc, show (0x1260#64 : BitVec 64) + 0x480#64 = 0x16e0#64 from rfl,
    show (0x1260#64 : BitVec 64) + 0x900#64 = 0x1b60#64 from rfl, show (0x1260#64 : BitVec 64) + 0x940#64 = 0x1ba0#64 from rfl] at hkp_split
  sep_rw [Entails.of_eq hkp_split]; sym_steps; sym_call extra.mlkem_pk1_ok; have hs3 := simd_call hsimd_in hcs; sym_bind_regs rb_pk1
  refine Reaches.mono_pre (by dsimp only [rb_pk1]; sep_frame; exact Entails.rfl : _ ⊢ ⌜rb_pk1.x0 = sp + 0x1b60#64⌝ ∗ _) (Reaches.pure_left fun hpk1 => ?_)
  dsimp only [rb_pk1] at hpk1; clear rb_pk1; rw [hpk1]; sym_steps
  have hcall_na := deps.runtime.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  sym_call hcall_na; have hs4 := simd_call hs3 hcs; sym_steps
  sym_call (deps.runtime.rust_alloc_ok m physMid slotsMid hrt_ctx hm); have hs5 := simd_call hs4 hcs; sym_branch hcbz_hdr
  · simp only [beq_iff_eq] at hcbz_hdr; simp only [hcbz_hdr, ne_eq, not_true_eq_false, false_and]
    exact Reaches.mono_pre (by sep_frame : _ ⊢ ⌜False⌝ ∗ emp) (Reaches.pure_left False.elim)
  · sym_bind_regs rb_al1; generalize hhdr_ptr : rb_al1.x0 = hdrPtr; dsimp only [rb_al1] at hhdr_ptr ⊢; clear rb_al1; rw [hhdr_ptr]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜hdrPtr ≠ 0#64 ∧ hdrPtr.toNat % 16 = 0 ∧ hdrPtr.toNat + 64 ≤ USER_VA_LIMIT ∧ hdrPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗ _)
      (Reaches.pure_left fun ⟨hhdr_ne, _, _, hhdr_bnd⟩ => ?_)
    refine reaches_materialize_pull hdrPtr 32 (by sep_rw [Entails.of_eq (ptsToUninit_add (addr := hdrPtr) (m := 32) (n := 32) (by decide))]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
    refine reaches_materialize_pull (hdrPtr + 32#64) 32 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    have hhdr_len : (K.fromSeed seed).1.toList.length = 64 := (K.fromSeed seed).1.2
    let lhLo := (K.fromSeed seed).1.toList.take 32; let lhHi := (K.fromSeed seed).1.toList.drop 32
    have hlhLo : lhLo.length = 32 := by simp [lhLo, hhdr_len]
    have hlhHi : lhHi.length = 32 := by simp [lhHi, hhdr_len]
    have hhdr_src : ptsTo (sp + 0x1b60#64) .full (K.fromSeed seed).1.toList = (ptsTo (sp + 0x1b60#64) .full lhLo ∗ ptsTo (sp + 0x1b80#64) .full lhHi) := by
      conv => lhs; rw [← List.take_append_drop 32 (K.fromSeed seed).1.toList]
      rw [ptsTo_append (by simp [lhLo, lhHi, hlhLo, hlhHi]), hlhLo, BitVec.add_assoc]; rfl
    have hhdr_dst : ptsTo hdrPtr .full (K.fromSeed seed).1.toList = (ptsTo hdrPtr .full lhLo ∗ ptsTo (hdrPtr + 32#64) .full lhHi) := by
      conv => lhs; rw [← List.take_append_drop 32 (K.fromSeed seed).1.toList]
      rw [ptsTo_append (by simp [lhLo, lhHi, hlhLo, hlhHi]), hlhLo]
    sep_rw [Entails.of_eq hhdr_src]; sym_steps; rw [leBytes128_pair_32 hlhLo, leBytes128_pair_32 hlhHi]
    sep_rw [Entails.of_eq hhdr_src.symm]; sep_rw [Entails.of_eq hhdr_dst.symm]
    sym_call extra.mlkem_pk2_ok; have hs6 := simd_call hs5 hcs; sym_bind_regs rb_pk2
    refine Reaches.mono_pre (by dsimp only [rb_pk2]; sep_frame; exact Entails.rfl : _ ⊢ ⌜rb_pk2.x0 = sp + 0x16e0#64⌝ ∗ _) (Reaches.pure_left fun hpk2 => ?_)
    dsimp only [rb_pk2] at hpk2; clear rb_pk2; rw [hpk2]; sym_steps; sym_call hcall_na; have hs7 := simd_call hs6 hcs; sym_steps
    let pa1 := physMid - mallocPhysCost 64; let sa1 := slotsMid - mallocSlotsCost 64
    sym_call (deps.runtime.rust_alloc_ok m pa1 sa1 hrt_ctx hm); have hs8 := simd_call hs7 hcs; sym_branch hcbz_ek
    · simp only [beq_iff_eq] at hcbz_ek; simp only [hcbz_ek, ne_eq, not_true_eq_false, false_and]
      exact Reaches.mono_pre (by sep_frame : _ ⊢ ⌜False⌝ ∗ emp) (Reaches.pure_left False.elim)
    · sym_bind_regs rb_al2; generalize hek_ptr : rb_al2.x0 = ekPtr; dsimp only [rb_al2] at hek_ptr ⊢; clear rb_al2; rw [hek_ptr]
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
        ⌜ekPtr ≠ 0#64 ∧ ekPtr.toNat % 16 = 0 ∧ ekPtr.toNat + 1152 ≤ USER_VA_LIMIT ∧ ekPtr.toNat + 1152 ≤ 2 ^ 64⌝ ∗ _)
        (Reaches.pure_left fun ⟨hek_ne, _, _, hek_bnd⟩ => ?_)
      sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full (K.fromSeed seed).2.1.toList hpl hctx)
      have hs9 := simd_call hs8 hcs; sym_call hcall_na; have hs10 := simd_call hs9 hcs; sym_steps
      let pa2 := pa1 - mallocPhysCost 1152; let sa2 := sa1 - mallocSlotsCost 1152
      sym_call (deps.runtime.rust_alloc_ok m pa2 sa2 hrt_ctx hm); have hs11 := simd_call hs10 hcs; sym_branch hcbz_dk
      · simp only [beq_iff_eq] at hcbz_dk; simp only [hcbz_dk, ne_eq, not_true_eq_false, false_and]
        exact Reaches.mono_pre (by sep_frame : _ ⊢ ⌜False⌝ ∗ emp) (Reaches.pure_left False.elim)
      · sym_bind_regs rb_al3; generalize hdk_ptr : rb_al3.x0 = dkPtr; dsimp only [rb_al3] at hdk_ptr ⊢; clear rb_al3; rw [hdk_ptr]
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
          ⌜dkPtr ≠ 0#64 ∧ dkPtr.toNat % 16 = 0 ∧ dkPtr.toNat + 2400 ≤ USER_VA_LIMIT ∧ dkPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗ _)
          (Reaches.pure_left fun ⟨hdk_ne, _, _, hdk_bnd⟩ => ?_)
        sep_rw [Entails.of_eq hkp_split.symm]; rw [← MlKem.fromSeed_dk K seed]; sym_steps
        sym_call (ctx_memcpy_ok (onExit := onExit) .full (K.fromSeed seed).2.2.toList hpl hctx); have hs12 := simd_call hs11 hcs
        refine reaches_forget_ptsTo (sp + 0x1260#64) 2400 (by sep_cancel; exact Entails.rfl) (K.fromSeed seed).2.2.toList_length ?_
        sym_bind_regs rb294
        exact Reaches.mono_pre (by sep_cancel) (hk rb294 hdrPtr ekPtr dkPtr rfl (by dsimp [rb294]; exact simd_eq hs12)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hhdr_ne hhdr_bnd hek_ne hek_bnd hdk_ne hdk_bnd)

set_option maxHeartbeats 300000 in
private theorem keys_unsampled_0178_to_01f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr epoch nextPtr : BitVec 64) (dqTape : Dfrac) (a0 a1 a2 tape : List (BitVec 8)) (calleeStack : Nat)
    (rb0 rb : MachineRegs) (R_frame : SepProp) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsn_80 : 80 ≤ calleeStack) (hsn_fs : B.mlkemFromSeedStack ≤ calleeStack)
    (ha0_len : a0.length = 16) (ha1_len : a1.length = 16) (ha2_len : a2.length = 16)
    (hsterm : Mlkem768FromSeedTerminates ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hsimd0 : SimdCalleeSaved rb0 rb) (hx19 : rb.x19 = sretPtr)
    (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64)
    (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64)
    (hx29 : rb.x29 = rb0.sp - 0x60#64) {post : BitVec 64 → SepProp}
    (hk : ∀ rb1f4 : MachineRegs,
      let sp := rb0.sp - 0x1f80#64
      let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
      rb1f4.sp = sp → SimdCalleeSaved rb0 rb1f4 → rb1f4.x19 = sretPtr → rb1f4.x22 = epoch →
      rb1f4.x24 = sp + 0x950#64 → rb1f4.x26 = sp + 0x1260#64 → rb1f4.x28 = sp + 0x1060#64 → rb1f4.x29 = rb0.sp - 0x60#64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x01f4#64)
        (ctx ∗ regsOwn rb1f4 ∗ StackBelow sp calleeStack ∗
         ptsTo (sp + 0x958#64) .full a0 ∗ ptsTo (sp + 0x968#64) .full a1 ∗ ptsTo (sp + 0x978#64) .full a2 ∗
         ptsToU64 (sp + 0x988#64) .full epoch ∗ ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0) ∗
         ptsTo (sp + 0xfd8#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0xfe0#64) 16 ∗ ptsToUninit (sp + 0xff0#64) 0x68 ∗
         ptsToUninit (sp + 0x1058#64) 8 ∗ ptsToUninit (sp + 0x1060#64) 64 ∗ ptsToUninit (sp + 0x10a0#64) (0x1260 - 0x10a0) ∗
         ptsTo (sp + 0x1260#64) .full (K.keyPair seed).toList ∗ ptsToUninit (sp + 0x1bc0#64) 32 ∗
         ptsTo (sp + 0x1be0#64) .full a0 ∗ ptsTo (sp + 0x1bf0#64) .full a1 ∗ ptsTo (sp + 0x1c00#64) .full a2 ∗
         ptsTo (sp + 0x1c10#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0x1c18#64) (0x1d70 - 0x1c18) ∗
         ptsToUninit (sp + 0x1d70#64) 16 ∗ ptsToUninit (sp + 0x1d80#64) 16 ∗ ptsToUninit (sp + 0x1d90#64) 16 ∗
         ptsToUninit (sp + 0x1da0#64) 16 ∗ ptsToUninit (sp + 0x1db0#64) (0x1f20 - 0x1db0) ∗
         CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0178#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
       ptsTo (sp + 0x958#64) .full a0 ∗ ptsTo (sp + 0x968#64) .full a1 ∗ ptsTo (sp + 0x978#64) .full a2 ∗
       ptsToU64 (sp + 0x988#64) .full epoch ∗ ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) ∗
       CoinsState pl dqTape nextPtr tape ∗ R_frame) post := by
  intro sp; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
  have hcarve_cf0 : ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) =
      (ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0) ∗ ptsToUninit (sp + 0xfd8#64) 8 ∗ ptsToUninit (sp + 0xfe0#64) 16 ∗
       ptsToUninit (sp + 0xff0#64) 0x68 ∗ ptsToUninit (sp + 0x1058#64) 8 ∗ ptsToUninit (sp + 0x1060#64) 64 ∗
       ptsToUninit (sp + 0x10a0#64) (0x1260 - 0x10a0) ∗ ptsToUninit (sp + 0x1260#64) 2400 ∗ ptsToUninit (sp + 0x1bc0#64) 32 ∗
       ptsToUninit (sp + 0x1be0#64) 56 ∗ ptsToUninit (sp + 0x1c18#64) (0x1d70 - 0x1c18) ∗ ptsToUninit (sp + 0x1d70#64) 64 ∗
       ptsToUninit (sp + 0x1db0#64) (0x1f20 - 0x1db0)) := by
    conv => lhs; rw [show (0x1f20 - 0xcf0 : Nat) = (0xfd8 - 0xcf0) + (8 + (16 + (0x68 + (8 + (64 + ((0x1260 - 0x10a0) + (2400 + (32 + (56 + ((0x1d70 - 0x1c18) + (64 + (0x1f20 - 0x1db0)))))))))))) by decide]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hcarve_cf0]
  refine reaches_materialize_pull (sp + 0xfd8#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1be0#64) 16 (by rw [ptsToUninit_add (addr := sp + 0x1be0#64) (m := 16) (n := 40) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1bf0#64) 16 (by rw [show sp + 0x1be0#64 + 16#64 = sp + 0x1bf0#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1bf0#64) (m := 16) (n := 24) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1c00#64) 16 (by rw [show sp + 0x1bf0#64 + 16#64 = sp + 0x1c00#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1c00#64) (m := 16) (n := 8) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1c10#64) 8 (by rw [show sp + 0x1c00#64 + 16#64 = sp + 0x1c10#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1d70#64) 16 (by rw [ptsToUninit_add (addr := sp + 0x1d70#64) (m := 16) (n := 48) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1d80#64) 16 (by rw [show sp + 0x1d70#64 + 16#64 = sp + 0x1d80#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1d80#64) (m := 16) (n := 32) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1d90#64) 16 (by rw [show sp + 0x1d80#64 + 16#64 = sp + 0x1d90#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1d90#64) (m := 16) (n := 16) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1da0#64) 16 (by rw [show sp + 0x1d90#64 + 16#64 = sp + 0x1da0#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1060#64) 16 (by rw [ptsToUninit_add (addr := sp + 0x1060#64) (m := 16) (n := 48) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1070#64) 16 (by rw [show sp + 0x1060#64 + 16#64 = sp + 0x1070#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1070#64) (m := 16) (n := 32) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1080#64) 16 (by rw [show sp + 0x1070#64 + 16#64 = sp + 0x1080#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1080#64) (m := 16) (n := 16) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1090#64) 16 (by rw [show sp + 0x1080#64 + 16#64 = sp + 0x1090#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  have hven_cf := hpl.no_veneers spqrSendCoinsAtom.id 0x01bc; have hven_fs := hpl.no_veneers spqrSendCoinsAtom.id 0x01f0
  have hrb_in :
      rb = { rb with sp := sp, x19 := sretPtr, x24 := sp + 0x950#64, x25 := sp + 0x550#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_in]; clear hrb_in; sym_steps; let z16 := leBytes128 0#128
  have hz64_join : (ptsTo (sp + 0x1d70#64) .full z16 ∗ ptsTo (sp + 0x1d80#64) .full z16 ∗
       ptsTo (sp + 0x1d90#64) .full z16 ∗ ptsTo (sp + 0x1da0#64) .full z16) = ptsTo (sp + 0x1d70#64) .full (List.replicate 64 0#8) := by
    have hz_len : z16.length = 16 := Carbon.Pure.leBytes128_length 0#128
    have hz2_len : (z16 ++ z16).length = 32 := by simp [hz_len]
    have hz3_len : (z16 ++ z16 ++ z16).length = 48 := by simp [hz_len]
    rw [show List.replicate 64 (0#8 : BitVec 8) = z16 ++ z16 ++ z16 ++ z16 by decide,
        ptsTo_append (by rw [hz3_len, hz_len]; decide), hz3_len, ptsTo_append (by rw [hz2_len, hz_len]; decide), hz2_len,
        ptsTo_append (by rw [hz_len]; decide), hz_len,
        show sp + 0x1d70#64 + BitVec.ofNat 64 16 = sp + 0x1d80#64 by rw [BitVec.add_assoc]; rfl,
        show sp + 0x1d70#64 + BitVec.ofNat 64 32 = sp + 0x1d90#64 by rw [BitVec.add_assoc]; rfl,
        show sp + 0x1d70#64 + BitVec.ofNat 64 48 = sp + 0x1da0#64 by rw [BitVec.add_assoc]; rfl, sepConj_assoc, sepConj_assoc]
  sep_rw [Entails.of_eq hz64_join]
  sym_call (ctx_coins_fill_drop_ok (onExit := onExit) dqTape (sp + 0x1d70#64) nextPtr (List.replicate 64 0#8) tape hpl hctx)
  have hs1 := simd_call hsimd0 hcs; have hseed_len : seed.toList.length = 64 := seed.2
  obtain ⟨s0, s1, s2, s3, hls0, hls1, hls2, hls3, hseed_cat⟩ := split_64_into_4x16 seed.toList hseed_len
  have hseed_1d70 := ptsTo64_split_4x16 (sp + 0x1d70#64) hls0 hls1 hls2 hls3 hseed_cat
  simp only [BitVec.add_assoc, show (0x1d70#64 : BitVec 64) + 16#64 = 0x1d80#64 from rfl,
    show (0x1d70#64 : BitVec 64) + 32#64 = 0x1d90#64 from rfl, show (0x1d70#64 : BitVec 64) + 48#64 = 0x1da0#64 from rfl] at hseed_1d70
  sep_rw [Entails.of_eq (show ptsTo (sp + 0x1d70#64) .full (coinsDraw tape 64).1 = _ from hseed_1d70)]; sym_steps
  rw [leBytes128_word128_exact hls0, leBytes128_word128_exact hls1, leBytes128_word128_exact hls2, leBytes128_word128_exact hls3]
  have hseed_1060 := (ptsTo64_split_4x16 (sp + 0x1060#64) hls0 hls1 hls2 hls3 hseed_cat).symm
  simp only [BitVec.add_assoc, show (0x1060#64 : BitVec 64) + 16#64 = 0x1070#64 from rfl,
    show (0x1060#64 : BitVec 64) + 32#64 = 0x1080#64 from rfl, show (0x1060#64 : BitVec 64) + 48#64 = 0x1090#64 from rfl] at hseed_1060
  sep_rw [Entails.of_eq hseed_1060]
  sym_call (deps.mlkem_from_seed_ok (sp + 0x1060#64) (sp + 0x1260#64) .full seed); have hs2 := simd_call hs1 hcs
  refine reaches_forget_ptsTo (sp + 0x1060#64) 64 (by sep_cancel; exact Entails.rfl) hseed_len ?_
  refine reaches_forget_ptsTo (sp + 0x1d70#64) 16 (by sep_cancel; exact Entails.rfl) hls0 ?_; refine reaches_forget_ptsTo (sp + 0x1d80#64) 16 (by sep_cancel; exact Entails.rfl) hls1 ?_
  refine reaches_forget_ptsTo (sp + 0x1d90#64) 16 (by sep_cancel; exact Entails.rfl) hls2 ?_; refine reaches_forget_ptsTo (sp + 0x1da0#64) 16 (by sep_cancel; exact Entails.rfl) hls3 ?_
  rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len]
  sym_bind_regs rb1f4; sep_rw [(rfl : ctx = ctx)]
  exact Reaches.mono_pre (Carbon.sepConj_mono_right ctx (by dsimp only [ptsToU64]; sep_cancel))
    (hk rb1f4 rfl (by dsimp [rb1f4]; exact simd_eq hs2) rfl rfl rfl rfl rfl rfl)

set_option maxHeartbeats 400000 in
private theorem keys_unsampled_0294_to_2e6c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr epoch hdrPtr ekPtr dkPtr : BitVec 64) (auth : Authenticator) (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (hdr mac : List (BitVec 8)) (pa3 sa3 calleeStack : Nat) (rb0 rb294 : MachineRegs) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (_hsn_80 : 80 ≤ calleeStack) (hsn_mh : B.authMacHdrStack ≤ calleeStack)
    (hhdr_ne : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64) (hhdr_len : hdr.length = 64)
    (hmac : auth.macHdr F epoch hdr = .ok mac) (hmac_len : mac.length = 32)
    (hpa_mh : B.authMacHdrPhys ≤ pa3) (hsa_mh : B.authMacHdrSlots ≤ sa3)
    (hsp_294 : rb294.sp = rb0.sp - 0x1f80#64) (hs12 : SimdCalleeSaved rb0 rb294)
    (hx19 : rb294.x19 = sretPtr) (hx20 : rb294.x20 = hdrPtr) (hx21 : rb294.x21 = ekPtr) (hx22 : rb294.x22 = epoch)
    (hx23 : rb294.x23 = dkPtr) (hx24 : rb294.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb294.x25 = 0x960#64)
    (hx26 : rb294.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx27 : rb294.x27 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rb294.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb294.x29 = rb0.sp - 0x60#64) {post : BitVec 64 → SepProp}
    (hk : ∀ (rb2e6c : MachineRegs) (pa4 sa4 macCap : Nat) (macPtr : BitVec 64),
      let sp := rb0.sp - 0x1f80#64
      let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
      rb2e6c.sp = sp → SimdCalleeSaved rb0 rb2e6c → rb2e6c.x19 = sretPtr →
      rb2e6c.x20 = BitVec.ofNat 64 macCap → rb2e6c.x21 = macPtr → rb2e6c.x22 = epoch →
      rb2e6c.x24 = 64#64 → rb2e6c.x25 = 32#64 → rb2e6c.x26 = sp + 0x1260#64 →
      rb2e6c.x28 = sp + 0x1060#64 → rb2e6c.x29 = rb0.sp - 0x60#64 →
      32 ≤ macCap → macCap < 2 ^ 63 → macPtr ≠ 0#64 → macPtr.toNat + macCap ≤ 2 ^ 64 →
      pa3 - B.authMacHdrPhys ≤ pa4 → sa3 - B.authMacHdrSlots ≤ sa4 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x2e6c#64)
        (ctx ∗ regsOwn rb2e6c ∗ StackBelow sp calleeStack ∗ ptsToUninit (sp + 0x958#64) 48 ∗
         ptsTo (sp + 0xff0#64) .full a0 ∗ ptsTo (sp + 0x1000#64) .full a1 ∗ ptsTo (sp + 0x1010#64) .full a2 ∗
         ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
         ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
         ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
         ptsToU64 (sp + 0x1050#64) .full epoch ∗ ptsToUninit (sp + 0x1260#64) 2400 ∗
         ptsToU64 (sp + 0x1bc0#64) .full 64#64 ∗ ptsToU64 (sp + 0x1bc8#64) .full hdrPtr ∗
         ptsToU64 (sp + 0x1bd0#64) .full 64#64 ∗ ptsToUninit (sp + 0x1bd8#64) 64 ∗
         AuthHeapOwn m.Block auth cap0 ptr0 cap1 ptr1 ∗ ptsTo hdrPtr .full hdr ∗
         ptsTo macPtr .full mac ∗ ptsToUninit (macPtr + 32#64) (macCap - 32) ∗ m.Block macPtr macCap ∗
         m.Heap pa4 sa4 ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0294#64)
      (ctx ∗ regsOwn rb294 ∗ StackBelow sp calleeStack ∗
       ptsTo (sp + 0x958#64) .full a0 ∗ ptsTo (sp + 0x968#64) .full a1 ∗ ptsTo (sp + 0x978#64) .full a2 ∗
       ptsToUninit (sp + 0xff0#64) 0x68 ∗ ptsToUninit (sp + 0x1260#64) 2400 ∗ ptsToUninit (sp + 0x1bc0#64) 32 ∗
       ptsTo (sp + 0x1be0#64) .full a0 ∗ ptsTo (sp + 0x1bf0#64) .full a1 ∗ ptsTo (sp + 0x1c00#64) .full a2 ∗
       ptsTo (sp + 0x1c10#64) .full (leBytes64 epoch) ∗ AuthHeapOwn m.Block auth cap0 ptr0 cap1 ptr1 ∗
       ptsTo hdrPtr .full hdr ∗ m.Heap pa3 sa3 ∗ R_frame) post := by
  intro sp; dsimp only; have hcode := ctx_send_code hctx; have _hro_cst16 := roData_ptsTo_with_bounds (ctx_cst16_off20 hctx)
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_mh := hpl.no_veneers spqrSendCoinsAtom.id 0x02b0
  set a0 := (AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length).1
  set a1 := (AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length).2.1
  set a2 := (AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length).2.2
  have ha0_len : a0.length = 16 := by simp [a0, AuthHdrChunks]
  have ha1_len : a1.length = 16 := by simp [a1, AuthHdrChunks]
  have ha2_len : a2.length = 16 := by simp [a2, AuthHdrChunks]
  have hrb294 :
      rb294 = { rb294 with sp := sp, x19 := sretPtr, x20 := hdrPtr, x21 := ekPtr, x22 := epoch, x23 := dkPtr, x24 := sp + 0x950#64, x25 := 0x960#64, x26 := sp + 0x1260#64, x27 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb294; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb294]; clear hrb294
  have hc_1260 : ptsToUninit (sp + 0x1260#64) 2400 =
      (ptsToUninit (sp + 0x1260#64) 16 ∗ ptsToUninit (sp + 0x1270#64) 16 ∗ ptsToUninit (sp + 0x1280#64) 16 ∗ ptsToUninit (sp + 0x1290#64) 8 ∗
       ptsToUninit (sp + 0x1298#64) 8 ∗ ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit (sp + 0x12b0#64) 8 ∗ ptsToUninit (sp + 0x12b8#64) 8 ∗
       ptsToUninit (sp + 0x12c0#64) 8 ∗ ptsToUninit (sp + 0x12c8#64) 8 ∗ ptsToUninit (sp + 0x12d0#64) 8 ∗ ptsToUninit (sp + 0x12d8#64) 8 ∗
       ptsToUninit (sp + 0x12e0#64) 24 ∗ ptsToUninit (sp + 0x12f8#64) (0x960 - 0x98)) := by
    (conv => lhs; rw [show (2400 : Nat) = 16 + (16 + (16 + (8 + (8 + (16 + (8 + (8 + (8 + (8 + (8 + (8 + (24 + (0x960 - 0x98))))))))))))) by decide])
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_ff0 : ptsToUninit (sp + 0xff0#64) 0x68 =
      (ptsToUninit (sp + 0xff0#64) 16 ∗ ptsToUninit (sp + 0x1000#64) 16 ∗ ptsToUninit (sp + 0x1010#64) 16 ∗
       ptsToUninit (sp + 0x1020#64) 16 ∗ ptsToUninit (sp + 0x1030#64) 16 ∗ ptsToUninit (sp + 0x1040#64) 16 ∗ ptsToUninit (sp + 0x1050#64) 8) := by
    (conv => lhs; rw [show (0x68 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + 8))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_1bc0 : ptsToUninit (sp + 0x1bc0#64) 32 = (ptsToUninit (sp + 0x1bc0#64) 16 ∗ ptsToUninit (sp + 0x1bd0#64) 8 ∗ ptsToUninit (sp + 0x1bd8#64) 8) := by
    (conv => lhs; rw [show (32 : Nat) = 16 + (8 + 8) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hc_1260, hc_ff0, hc_1bc0]
  have hauth_sp := authenticatorOwn_half_split m.Block (sp + 0x1be0#64) auth cap0 ptr0 cap1 ptr1 (by dsimp [sp]; bv_omega); dsimp only at hauth_sp
  rw [show sp + 0x1be0#64 + 16#64 = sp + 0x1bf0#64 by bv_omega, show sp + 0x1be0#64 + 32#64 = sp + 0x1c00#64 by bv_omega] at hauth_sp
  sep_rw [hauth_sp]; sym_steps
  have _hmh_req : 41 + hdr.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by rw [hhdr_len]; decide
  have _hmh_len : BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = BitVec.ofNat 64 hdr.length := by rw [hhdr_len]; rfl
  sym_call (deps.auth_mac_hdr_ok (sp + 0x1be0#64) hdrPtr (sp + 0x12e0#64) (.own Qp.full.div2) .full auth epoch hdr mac pa3 sa3 hhdr_len); have hs13 := simd_call hs12 hcs
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun pa4 => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun sa4 => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜pa3 - B.authMacHdrPhys ≤ pa4 ∧ sa3 - B.authMacHdrSlots ≤ sa4⌝ ∗ _) (Reaches.pure_left fun ⟨hpa4, hsa4⟩ => ?_)
  have hauth_rj := authenticatorOwn_half_rejoin m.Block (sp + 0x1be0#64) auth cap0 ptr0 cap1 ptr1; dsimp only at hauth_rj
  rw [show sp + 0x1be0#64 + 16#64 = sp + 0x1bf0#64 by bv_omega, show sp + 0x1be0#64 + 32#64 = sp + 0x1c00#64 by bv_omega] at hauth_rj; sep_rw [hauth_rj]
  refine reaches_forget_ptsTo (sp + 0x1be0#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_; refine reaches_forget_ptsTo (sp + 0x1bf0#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1c00#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_; refine reaches_forget_ptsTo (sp + 0x1c10#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  sep_rw [spqrByteVecOwn_unpack_pos m.Block (sp + 0x12e0#64) hmac_len (by decide)]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun macCap => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun macPtr => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜(sp + 0x12e0#64).toNat + 24 ≤ 2 ^ 64 ∧ 32 ≤ macCap ∧ macCap < 2 ^ 63 ∧ macPtr ≠ 0#64 ∧ macPtr.toNat + macCap ≤ 2 ^ 64⌝ ∗ _)
    (Reaches.pure_left fun ⟨_, hmac_cap_ge, hmac_cap_lt, hmac_ne, hmac_bnd⟩ => ?_)
  rw [show sp + 0x12e0#64 + 8#64 = sp + 0x12e8#64 by bv_omega, show sp + 0x12e0#64 + 16#64 = sp + 0x12f0#64 by bv_omega, show BitVec.ofNat 64 32 = 32#64 from rfl]
  refine reaches_materialize_pull (sp + 0x1260#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1270#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1280#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1290#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1298#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x12a0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x12b0#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x12b8#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x12c0#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x12c8#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x12d0#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x12d8#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0xff0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1000#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1010#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1020#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1030#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1040#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1050#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1bc0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1bd0#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  let φ_c16 := (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id).toNat % Nat.max libsignal_cli_ratchet_cst16_off20Atom.align 1 = 0 ∧
    (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id).toNat + libsignal_cli_ratchet_cst16_off20Atom.size ≤ 2 ^ 48
  sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (Entails.trans (Carbon.sepConj_mono_left _ (Entails.trans (Entails.of_eq (Carbon.pers_dup ctx))
    (Carbon.sepConj_mono_right ctx (Entails.trans _hro_cst16 (by sep_cancel : (⌜φ_c16⌝ ∗ _) ⊢ ⌜φ_c16⌝ ∗ emp)))))
    (Entails.of_eq (by rw [Carbon.sepConj_emp]; sep_perm : (ctx ∗ (⌜φ_c16⌝ ∗ emp)) ∗ _ = ⌜φ_c16⌝ ∗ (ctx ∗ _)))) (Reaches.pure_left fun ⟨hcst16_al, hcst16_48⟩ => ?_)
  sym_steps; apply Carbon.Reaches.with_ctx_ptsTo_discarded (Entails.trans _hro_cst16 (pure_sepConj_elim_left fun _ => Entails.rfl))
  sym_step; apply Carbon.Reaches.drop_discarded_after_regs; sym_steps
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1152#64) = 0x480#64 from rfl, extract_lo64, cst16_off20_eq,
      leBytes128_word128_exact (by simp : (leBytes64 0x480#64 ++ leBytes64 0x960#64).length = 16)]
  repeat rw [Carbon.Pure.leBytes128_append]
  have hp_1290 := ptsToU64_pair_eq_ptsTo16 (sp + 0x1290#64) 0x480#64 ekPtr; have hp_12b0 := ptsToU64_pair_eq_ptsTo16 (sp + 0x12b0#64) dkPtr 0x960#64
  have hp_12c8 := ptsToU64_pair_eq_ptsTo16 (sp + 0x12c8#64) 64#64 hdrPtr; have hp_1bc0 := (ptsToU64_pair_eq_ptsTo16 (sp + 0x1bc0#64) 64#64 hdrPtr).symm
  dsimp only [ptsToU64] at hp_1290 hp_12b0 hp_12c8
  rw [show sp + 0x1290#64 + 8#64 = sp + 0x1298#64 by rw [BitVec.add_assoc]; rfl] at hp_1290; rw [show sp + 0x12b0#64 + 8#64 = sp + 0x12b8#64 by rw [BitVec.add_assoc]; rfl] at hp_12b0
  rw [show sp + 0x12c8#64 + 8#64 = sp + 0x12d0#64 by rw [BitVec.add_assoc]; rfl] at hp_12c8; rw [show sp + 0x1bc0#64 + 8#64 = sp + 0x1bc8#64 by rw [BitVec.add_assoc]; rfl] at hp_1bc0
  sep_rw [Entails.of_eq hp_1290]; sep_rw [Entails.of_eq hp_12b0]; sep_rw [Entails.of_eq hp_12c8]; sep_rw [Entails.of_eq hp_1bc0]
  rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len]
  sym_branch hhi
  dsimp only [ptsToU64]
  refine reaches_forget_ptsTo (sp + 0x958#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_; refine reaches_forget_ptsTo (sp + 0x968#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_
  refine reaches_forget_ptsTo (sp + 0x978#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_
  refine reaches_forget_ptsTo (sp + 0x1260#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_; refine reaches_forget_ptsTo (sp + 0x1270#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1280#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_; refine reaches_forget_ptsTo (sp + 0x1290#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12b0#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x12c0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12c8#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x12d8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12e0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x12e8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12f0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  have hm_958 : (ptsToUninit (sp + 0x958#64) 16 ∗ ptsToUninit (sp + 0x968#64) 16 ∗ ptsToUninit (sp + 0x978#64) 16) = ptsToUninit (sp + 0x958#64) 48 := by
    symm; (conv => lhs; rw [show (48 : Nat) = 16 + (16 + 16) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_1260 : (ptsToUninit (sp + 0x1260#64) 16 ∗ ptsToUninit (sp + 0x1270#64) 16 ∗ ptsToUninit (sp + 0x1280#64) 16 ∗
       ptsToUninit (sp + 0x1290#64) 16 ∗ ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit (sp + 0x12b0#64) 16 ∗ ptsToUninit (sp + 0x12c0#64) 8 ∗
       ptsToUninit (sp + 0x12c8#64) 16 ∗ ptsToUninit (sp + 0x12d8#64) 8 ∗ ptsToUninit (sp + 0x12e0#64) 8 ∗ ptsToUninit (sp + 0x12e8#64) 8 ∗
       ptsToUninit (sp + 0x12f0#64) 8 ∗ ptsToUninit (sp + 0x12f8#64) (0x960 - 0x98)) = ptsToUninit (sp + 0x1260#64) 2400 := by
    symm; (conv => lhs; rw [show (2400 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (8 + (16 + (8 + (8 + (8 + (8 + (0x960 - 0x98)))))))))))) by decide])
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_1bd8 : (ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 16 ∗ ptsToUninit (sp + 0x1bf0#64) 16 ∗
       ptsToUninit (sp + 0x1c00#64) 16 ∗ ptsToUninit (sp + 0x1c10#64) 8) = ptsToUninit (sp + 0x1bd8#64) 64 := by
    symm; change ptsToUninit (sp + 0x1bd8#64) (8 + (16 + (16 + (16 + 8)))) = _; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_958]; sep_rw [Entails.of_eq hm_1260]; sep_rw [Entails.of_eq hm_1bd8]; sym_bind_regs rb2e6c; sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (Carbon.sepConj_mono_right ctx (by dsimp only [ptsToU64, a0, a1, a2, AuthHdrChunks]; sep_cancel))
    (hk rb2e6c pa4 sa4 macCap macPtr ?_ (by dsimp [rb2e6c]; exact simd_eq hs13)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmac_cap_ge hmac_cap_lt hmac_ne hmac_bnd hpa4 hsa4)
  all_goals rfl

set_option maxHeartbeats 400000 in
theorem keys_unsampled_phase1_to_0a20 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hstack : keysUnsampledArmStack m B ≤ calleeStack)
    (hbok0 : BOkTight (.keysUnsampled s)) {post : BitVec 64 → SepProp}
    (hk : ∀ rbMid mac enc0 enc1 chunk,
      let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := s.uc.auth, ek := (K.fromSeed seed).2.1.toList, dk := (K.fromSeed seed).2.2.toList }, sending_hdr := enc1 }
      let sOut : V1Send spqrPolyApi (spqrAuthApi F) := { state := .keysSampled s', msg := { epoch := s.uc.epoch, payload := .hdr chunk }, key := none }
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state →
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false →
      BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0a20#64)
        (ctx ∗ KeysUnsampledAt0a20 F K m B sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail
          physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack rb0 rbMid stPb s (K.fromSeed seed).1.toList
          (K.fromSeed seed).2.1.toList (K.fromSeed seed).2.2.toList mac enc0 enc1 chunk) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0178#64)
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail physNeed slotsNeed
        (keysUnsampledArmPhys B + chainAndEncodePhys) (keysUnsampledArmSlots B + chainAndEncodeSlots) calleeStack rb0 rb stPb v1Pb (.keysUnsampled s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := ctx_send_code hctx
  unfold SendArmEntry; dsimp only
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; refine Reaches.exists_left fun physMid => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; refine Reaches.exists_left fun slotsMid => ?_
  simp only [sepConj_assoc]; rw [← sepConj_assoc, sepConj_comm ctx, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp_eq, hsp_al, hsp_cap, hsimd0, hx19, hx20, hx24, hx25, hx26,
      hx28, hx29, hsret_al, hsret_bnd, hdec, hinner, hfpb, hterm, hnp, harm_p, harm_s, hpa_in, hsa_in⟩ => ?_
  unfold keysUnsampledArmPhys at harm_p hpa_in; unfold keysUnsampledArmSlots at harm_s hsa_in
  set sp := rb0.sp - 0x1f80#64; have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  obtain ⟨hsterm, mac, enc0, enc1, chunk, hmac, hmac_len, henc, hnc, htape_after, hnext_after, hsend_eq, hbok_fn⟩ :=
    keysUnsampled_send_unpack hterm hdec hinner hfpb hnp
  clear hterm hdec hinner hfpb; let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
  dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    (∃ₛ tail864, ⌜(sp + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail864.length = 864⌝ ∗ ptsToU64 (sp + 0x950#64) .full 2#64 ∗
      (⌜(sp + 0x950#64 + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ AuthenticatorOwn m.Block (sp + 0x950#64 + 8#64) .full s.uc.auth ∗
        ptsToU64 (sp + 0x950#64 + 8#64 + 0x30#64) .full s.uc.epoch) ∗ ptsTo (sp + 0x950#64 + 0x40#64) .full tail864) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail864 => ?_; rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, htail864⟩ => ?_
  rw [show sp + 0x950#64 + 8#64 = sp + 0x958#64 by rw [BitVec.add_assoc]; rfl,
      show sp + 0x958#64 + 0x30#64 = sp + 0x988#64 by rw [BitVec.add_assoc]; rfl,
      show sp + 0x950#64 + 0x40#64 = sp + 0x990#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜(sp + 0x958#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
    AuthenticatorOwn m.Block (sp + 0x958#64) .full s.uc.auth ∗ _)
    (sepConj_mono Entails.rfl (sepConj_mono (authenticatorOwn_to_chunks m.Block (sp + 0x958#64) s.uc.auth) Entails.rfl))) (Reaches.pure_left fun _ => ?_)
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap0 => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ptr0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap1 => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ptr1 => ?_; dsimp only
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, ha0_len, ha1_len, ha2_len⟩ => ?_
  rw [show sp + 0x958#64 + 16#64 = sp + 0x968#64 by rw [BitVec.add_assoc]; rfl,
      show sp + 0x958#64 + 32#64 = sp + 0x978#64 by rw [BitVec.add_assoc]; rfl]
  have hven_dr := hpl.no_veneers spqrSendCoinsAtom.id 0x2e7c; have hven_mc4 := hpl.no_veneers spqrSendCoinsAtom.id 0x0364
  unfold keysUnsampledArmStack at hstack; simp only [Nat.max_le] at hstack
  have hsn_80 : 80 ≤ calleeStack := hstack.1; have hsn_fs : B.mlkemFromSeedStack ≤ calleeStack := hstack.2.1
  have hsn_al : m.mallocStackNeed ≤ calleeStack := hstack.2.2.1; have hsn_mh : B.authMacHdrStack ≤ calleeStack := hstack.2.2.2.1
  have hsn_dr : 96 + Nat.max 64 m.reallocStackNeed ≤ calleeStack := by
    have := hstack.2.2.2.2.1; simp only [Nat.max_def] at this ⊢; omega
  sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (Carbon.sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (keys_unsampled_0178_to_01f4 F K m B sretPtr s.uc.epoch nextPtr dqTape _ _ _ tape calleeStack rb0 rb _
      hpl hctx deps hsp_al hsp_cap hsn_80 hsn_fs ha0_len ha1_len ha2_len hsterm
      hsp_eq hsimd0 hx19 hx24 hx25 hx26 hx28 hx29
      fun rb1f4 hsp_1f4 hs2 hx19_1 hx22_1 hx24_1 hx26_1 hx28_1 hx29_1 => ?_)
  have hhdr_len : (K.fromSeed seed).1.toList.length = 64 := (K.fromSeed seed).1.2
  refine Reaches.mono_pre (Carbon.sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (keys_unsampled_01f4_to_0294 F K m B sretPtr s.uc.epoch seed physMid slotsMid calleeStack rb0 rb1f4 _
      hpl hctx hrt_ctx hm deps extra hsp_al hsp_cap hsn_80 hsn_al (by omega) (by omega)
      hsp_1f4 hs2 hx19_1 hx22_1 hx24_1 hx26_1 hx28_1 hx29_1
      fun rb294 hdrPtr ekPtr dkPtr hsp_294 hs12 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2
        hx26_2 hx27_2 hx28_2 hx29_2 hhdr_ne hhdr_bnd hek_ne hek_bnd hdk_ne hdk_bnd => ?_)
  generalize mallocPhysCost 64 = mp64, mallocPhysCost 1152 = mp1152, mallocPhysCost 2400 = mp2400,
    mallocSlotsCost 64 = ms64, mallocSlotsCost 1152 = ms1152, mallocSlotsCost 2400 = ms2400 at harm_p harm_s hpa_in hsa_in ⊢
  refine Reaches.mono_pre (Carbon.sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (keys_unsampled_0294_to_2e6c F K m B sretPtr s.uc.epoch hdrPtr ekPtr dkPtr s.uc.auth cap0 ptr0 cap1 ptr1
      (K.fromSeed seed).1.toList mac (physMid - mp64 - mp1152 - mp2400) (slotsMid - ms64 - ms1152 - ms2400) calleeStack rb0 rb294 _
      hpl hctx deps hsp_al hsp_cap hsn_80 hsn_mh hhdr_ne hhdr_bnd hhdr_len hmac hmac_len
      (by omega) (by omega)
      hsp_294 hs12 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hx29_2
      fun rb2e6c pa4 sa4 macCap macPtr hsp_2e hs13 hx19_3 hx20_3 hx21_3 hx22_3 hx24_3 hx25_3
        hx26_3 hx28_3 hx29_3 hmac_cap_ge hmac_cap_lt hmac_ne hmac_bnd hpa4 hsa4 => ?_)
  repeat rw [show rb0.sp - 0x1f80#64 = sp from rfl]
  have hrb2e6c :
      rb2e6c = { rb2e6c with sp := sp, x19 := sretPtr, x20 := BitVec.ofNat 64 macCap, x21 := macPtr, x22 := s.uc.epoch, x24 := 64#64, x25 := 32#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb2e6c; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb2e6c]; clear hrb2e6c; sym_steps
  have huninit0 : ptsToUninit (hdrPtr + BitVec.ofNat 64 (K.fromSeed seed).1.toList.length) (64 - (K.fromSeed seed).1.toList.length) = emp := by
    rw [hhdr_len]; exact Carbon.ptsToUninit_zero _
  sep_rw [Entails.of_eq huninit0.symm]
  have hgrow96 : rawVecGrowCap 64 96 = 128 := by decide
  have _hdr_p : reallocPhysCost (rawVecGrowCap 64 96) ≤ pa4 := by rw [hgrow96]; generalize reallocPhysCost 128 = rp128 at *; omega
  have _hdr_s : reallocSlotsCost (rawVecGrowCap 64 96) ≤ sa4 := by rw [hgrow96]; generalize reallocSlotsCost 128 = rs128 at *; omega
  have hcall_dr := ratchet_do_reserve_grow_ok m (sp + 0x1bc0#64) hdrPtr 64 (K.fromSeed seed).1.toList pa4 sa4 hpl hctx hrt_ctx hm deps.runtime
  sym_call hcall_dr; have hs14 := simd_call hs13 hcs
  rw [hhdr_len, show rawVecGrowCap 64 (64 + 32) = 128 from hgrow96]
  generalize reallocPhysCost 128 = rp128, reallocSlotsCost 128 = rs128, freePhysRefund 64 = fr64 at harm_p harm_s hpa_in hsa_in ⊢
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun newHdrPtr => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜newHdrPtr ≠ 0#64 ∧ newHdrPtr.toNat % 16 = 0 ∧ newHdrPtr.toNat + 128 ≤ USER_VA_LIMIT ∧ newHdrPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗ _)
    (Reaches.pure_left fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_)
  have hsplit_new64 : ptsToUninit (newHdrPtr + 64#64) (128 - 64) = (ptsToUninit (newHdrPtr + 64#64) 32 ∗ ptsToUninit (newHdrPtr + 96#64) 32) := by
    (conv => lhs; rw [show (128 - 64 : Nat) = 32 + 32 by decide])
    rw [ptsToUninit_add (by decide), show newHdrPtr + 64#64 + BitVec.ofNat 64 32 = newHdrPtr + 96#64 by rw [BitVec.add_assoc]; rfl]
  rw [hsplit_new64]; sym_steps
  have _hmc_len : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = BitVec.ofNat 64 mac.length := by rw [hmac_len]; rfl
  sym_call (ctx_memcpy_ok (onExit := onExit) .full mac hpl hctx); have hs15 := simd_call hs14 hcs; sym_steps to 0x0a20
  have hjoin_hm : (ptsTo newHdrPtr .full (K.fromSeed seed).1.toList ∗ ptsTo (newHdrPtr + 64#64) .full mac) =
      ptsTo newHdrPtr .full ((K.fromSeed seed).1.toList ++ mac) := by
    rw [ptsTo_append (by rw [hhdr_len, hmac_len]; decide), hhdr_len]
  sep_rw [Entails.of_eq hjoin_hm]; dsimp only [ptsToU64]
  refine reaches_forget_ptsTo (sp + 0x950#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x988#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x990#64) 864 (by sep_cancel; exact Entails.rfl) htail864 ?_; refine reaches_forget_ptsTo (sp + 0xfd8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  have hm_b0_ff0 : (ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗ ptsToUninit (sp + 0x950#64) 8 ∗ ptsToUninit (sp + 0x958#64) 48 ∗
       ptsToUninit (sp + 0x988#64) 8 ∗ ptsToUninit (sp + 0x990#64) 864 ∗ ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0) ∗
       ptsToUninit (sp + 0xfd8#64) 8 ∗ ptsToUninit (sp + 0xfe0#64) 16) = ptsToUninit (sp + 0xb0#64) (0xff0 - 0xb0) := by
    symm; (conv => lhs; rw [show (0xff0 - 0xb0 : Nat) = (0x950 - 0xb0) + (8 + (48 + (8 + (864 + ((0xfd8 - 0xcf0) + (8 + 16)))))) by decide])
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_1058_1bc0 : (ptsToUninit (sp + 0x1058#64) 8 ∗ ptsToUninit (sp + 0x1060#64) 64 ∗
       ptsToUninit (sp + 0x10a0#64) (0x1260 - 0x10a0) ∗ ptsToUninit (sp + 0x1260#64) 2400) = ptsToUninit (sp + 0x1058#64) (0x1bc0 - 0x1058) := by
    symm; (conv => lhs; rw [show (0x1bc0 - 0x1058 : Nat) = 8 + (64 + ((0x1260 - 0x10a0) + 2400)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_1bd8_1f20 : (ptsToUninit (sp + 0x1bd8#64) 64 ∗ ptsToUninit (sp + 0x1c18#64) (0x1d70 - 0x1c18) ∗ ptsToUninit (sp + 0x1d70#64) 16 ∗
       ptsToUninit (sp + 0x1d80#64) 16 ∗ ptsToUninit (sp + 0x1d90#64) 16 ∗ ptsToUninit (sp + 0x1da0#64) 16 ∗
       ptsToUninit (sp + 0x1db0#64) (0x1f20 - 0x1db0)) = ptsToUninit (sp + 0x1bd8#64) (0x1f20 - 0x1bd8) := by
    symm; (conv => lhs; rw [show (0x1f20 - 0x1bd8 : Nat) = 64 + ((0x1d70 - 0x1c18) + (16 + (16 + (16 + (16 + (0x1f20 - 0x1db0)))))) by decide])
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_b0_ff0]; sep_rw [Entails.of_eq hm_1058_1bc0]; sep_rw [Entails.of_eq hm_1bd8_1f20]
  rw [← hnext_after nextPtr, ← htape_after]; sym_bind_regs rb_mid; refine Reaches.mono_pre ?_ (hk rb_mid mac enc0 enc1 chunk hsend_eq hnp (hbok_fn hbok0))
  unfold KeysUnsampledAt0a20; dsimp only [ptsToU64]
  sep_rw [(rfl : ctx = ctx)]; refine sepConj_mono Entails.rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ (pa4 - rp128 + fr64)); refine Entails.trans ?_ (sepExists_intro _ (sa4 - rs128)); refine Entails.trans ?_ (sepExists_intro _ macCap)
  refine Entails.trans ?_ (sepExists_intro _ macPtr); refine Entails.trans ?_ (sepExists_intro _ newHdrPtr); refine Entails.trans ?_ (sepExists_intro _ ekPtr)
  refine Entails.trans ?_ (sepExists_intro _ dkPtr); refine Entails.trans ?_ (sepExists_intro _ cap0); refine Entails.trans ?_ (sepExists_intro _ ptr0)
  refine Entails.trans ?_ (sepExists_intro _ cap1); refine Entails.trans ?_ (sepExists_intro _ ptr1)
  refine pure_sepConj_intro_left ?_ (by sep_cancel)
  refine ⟨?_, hsp_al, hsp_cap, (by dsimp [rb_mid]; exact simd_eq hs15), ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_,
    hsret_al, hsret_bnd, hhdr_len, hmac_len, (K.fromSeed seed).2.1.2, (K.fromSeed seed).2.2.2, ha0_len, ha1_len, ha2_len,
    hmac_cap_ge, hmac_cap_lt, hmac_ne, hmac_bnd, hnew_ne, hnew_bnd, hek_ne, hek_bnd, hdk_ne, hdk_bnd, henc, hnc,
    by omega, by omega, by omega, by omega⟩
  all_goals rfl

end LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1
