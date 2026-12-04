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
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc

/-!
# Non-KEM `States::send` Arms — Part 1 (`Cli.SpqrSendArmsSimple`)

Shared `Reaches`/uninit combinators and proofs of the 3 pure-copy arms (`.ekSentCt1Received`,
`.ct1Acknowledged`, `.noHeaderReceived`) and first 2 encoder-chunk arms (`.keysSampled`,
`.headerSent`) of `spqrSendCoinsAtom` from `SendArmEntry` to `SendChainAt0c00` (`0x0c00`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved CodeAtomLoaded StackBelow emp regsOwn ptsTo ptsToU16 ptsToU64 ptsToUninit Reaches sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_r)
open Carbon.ObjLink (LinkPlacement step_atom_call26_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Chunk PolyEncoder V1State PqRatchetState V1Send pqRatchetStateToPb States StatesResult spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith spqrDecodeState send sendAfterStates sendPanicsPureB)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom spqrKeysSampledSendHdrChunkSym CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (ChunkOwn PolyEncoderOwn PolyDecoderOwn OptVersionNegotiationPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  UnchunkedHeaderSentOwn UnchunkedEkSentCt1ReceivedOwn
  UnchunkedNoHeaderReceivedOwn UnchunkedCt1SentOwn
  ChunkedEkSentCt1ReceivedOwn StatesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  coinsTapePad spqrSendTapeAfter spqrSendTapeAfter_eq_drop_of_rem sendChunkSingleSpec
  sendChunkSingleSpec_frameX16 sendChunkSingleSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  spqrSendNextPtrAfter NextChunkExtraPre NextChunkExtraPost CliSpqrSendBudgets)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight EncWF)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (
  spqrSendNextPtrAfter_of_tape_eq statesSend_ok_of_no_panic spqrPolyApi_next_chunk_eq_ok
  bokTight_after_statesSend bokTight_encWF_keysSampled)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_polyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn relocatable_statesBodyOwn relocatable_unchunkedHeaderSentOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  SimdCalleeSaved simdCalleeSaved_of_call SavedCalleeRegsOwn
  MsgSlotAt0c00 OptEsSlotAt0c00 SendChainAt0c00 armEntryOffset SendArmEntry
  CliSpqrSendArmsExtraDeps)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  sendChunkSingleSpec_frameX16 sendChunkSingleSpec_frameX30

/-! ## 1. Shared `Reaches`, `ptsTo`, `ChunkOwn`, & Non-KEM Cut-Point Combinators -/

theorem arm_ctx_send_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem arm_ctx_memcpy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx CoinsCodeCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem arm_simd_eq {rb0 rb1 rb2 : MachineRegs} (h : SimdCalleeSaved rb0 rb1)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl) (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl) (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl) (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl) (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    SimdCalleeSaved rb0 rb2 := by
  unfold SimdCalleeSaved at h ⊢; rw [h8, h9, h10, h11, h12, h13, h14, h15]; exact h

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000

theorem arm_mat {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (hpull : pre ⊢ ptsToUninit addr len ∗ frame := by sep_frame; exact Entails.rfl)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ frame) post) : Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (Reaches.materialize_uninit addr len hk)

theorem arm_forget {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat) (hlen : bs.length = n)
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post)
    (hperm : P ⊢ ptsTo p .full bs ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full p bs))
      (bupd_frame_r _ R))) hk

theorem arm_merge {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (base p : BitVec 64) (m n : Nat)
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit base (m + n) ∗ R) post)
    (hp : base + BitVec.ofNat 64 m = p := by bv_omega) (h : m + n ≤ 2 ^ 64 := by decide)
    (hperm : P ⊢ (ptsToUninit base m ∗ ptsToUninit p n) ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by subst hp; rw [← ptsToUninit_add h]; exact Entails.rfl)) hk

theorem arm_absorb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (base p : BitVec 64) (m n : Nat) (hlen : bs.length = n)
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit base (m + n) ∗ R) post)
    (hp : base + BitVec.ofNat 64 m = p := by bv_omega) (h : m + n ≤ 2 ^ 64 := by decide)
    (hperm : P ⊢ (ptsToUninit base m ∗ ptsTo p .full bs) ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  arm_forget (R := ptsToUninit base m ∗ R) p n hlen (arm_merge base p m n hk hp h (by sep_perm))
    (Entails.trans hperm (by sep_perm))

theorem ptsTo_split2 (p : BitVec 64) (bs : List (BitVec 8)) (n0 n1 : Nat)
    (hlen : bs.length = n0 + n1) (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n0) ∗ ptsTo (p + BitVec.ofNat 64 n0) .full (bs.drop n0)) := by
  conv_lhs => rw [← List.take_append_drop n0 bs]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take n0) (bs2 := bs.drop n0)
    (by simp [hlen]; omega)
  rwa [show (bs.take n0).length = n0 by simp [hlen]] at h

theorem ptsTo_join2 (p : BitVec 64) (b0 b1 : List (BitVec 8)) (n0 n1 : Nat)
    (h0 : b0.length = n0) (h1 : b1.length = n1) (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    (ptsTo p .full b0 ∗ ptsTo (p + BitVec.ofNat 64 n0) .full b1) = ptsTo p .full (b0 ++ b1) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := b0) (bs2 := b1)
    (by rw [h0, h1]; omega)
  rw [h0] at h; exact h.symm

theorem nonKem_tape_unchanged {F : ShaCompress} {K : MlKem}
    {stateBs tape : List (BitVec 8)} {stPb : PqRatchetState}
    {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    (hsend : send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
      (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
        sOut.msg sOut.key sOut.state, coinsTapePad tape)) :
    (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
        sOut.msg sOut.key sOut.state ∧
    spqrSendTapeAfter F K stateBs tape = tape ∧
    ∀ nextPtr, spqrSendNextPtrAfter F K nextPtr stateBs tape = nextPtr := by
  have h1 := congrArg Prod.fst hsend
  have hrem : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).2 =
      (coinsTapePad tape).drop 0 := by simpa using congrArg Prod.snd hsend
  have htape : spqrSendTapeAfter F K stateBs tape = tape := by
    simpa using spqrSendTapeAfter_eq_drop_of_rem (F := F) (K := K) (by decide : 0 ≤ 64) hrem
  exact ⟨h1, htape, fun nextPtr => spqrSendNextPtrAfter_of_tape_eq htape⟩

theorem chunkOwn_split (ptr : BitVec 64) (c : Chunk) :
    ChunkOwn ptr .full c ⊢ ∃ₛ (c0 c1 : List (BitVec 8)),
      ⌜c0.length = 16 ∧ c1.length = 16 ∧ c.data.toList = c0 ++ c1⌝ ∗
      ptsTo ptr .full c0 ∗ ptsTo (ptr + 16#64) .full c1 ∗ ptsToU16 (ptr + 32#64) .full c.index := by
  unfold ChunkOwn; apply pure_sepConj_elim_left; intro hbnd
  have h32 : c.data.toList.length = 32 := c.data.toList_length
  have hsp := ptsTo_split2 ptr c.data.toList 16 16 h32 (by omega)
  refine Entails.trans ?_ (sepExists_intro _ (c.data.toList.take 16))
  refine Entails.trans ?_ (sepExists_intro _ (c.data.toList.drop 16))
  rw [hsp]; sep_cancel
  exact ⟨by simp [h32], by simp [h32], (List.take_append_drop 16 c.data.toList).symm⟩

theorem chunkOwn_pack (dst : BitVec 64) (c : Chunk) (c0 c1 : List (BitVec 8))
    (hdst : dst.toNat + 0x22 ≤ 2 ^ 64) (hc0 : c0.length = 16) (hc1 : c1.length = 16)
    (hcat : c.data.toList = c0 ++ c1) :
    (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1 ∗ ptsToU16 (dst + 32#64) .full c.index) ⊢
      ChunkOwn dst .full c := by
  unfold ChunkOwn
  have hj := ptsTo_join2 dst c0 c1 16 16 hc0 hc1 (by omega)
  rw [← hcat] at hj; sep_rw [hj]; exact pure_sepConj_intro_left hdst Entails.rfl

theorem split_low_for_copy (sp : BitVec 64) :
    ptsToUninit (sp + 176#64) (2384 - 176) =
      (ptsToUninit (sp + 176#64) (1360 - 176) ∗ ptsToUninit (sp + 0x550#64) 38 ∗
        ptsToUninit (sp + 1398#64) (1408 - 1398) ∗ ptsToUninit (sp + 0x580#64) 16 ∗
        ptsToUninit (sp + 0x590#64) 0x398 ∗ ptsToUninit (sp + 2344#64) 40) := by
  rw [ptsToUninit_add (m := 2168) (n := 40) (by decide),
    ptsToUninit_add (m := 1248) (n := 0x398) (by decide),
    ptsToUninit_add (m := 1232) (n := 16) (by decide),
    ptsToUninit_add (m := 1222) (n := 10) (by decide),
    ptsToUninit_add (m := 1184) (n := 38) (by decide)]
  simp only [BitVec.add_assoc, sepConj_assoc]; rfl

theorem split_low_for_chunk (sp : BitVec 64) (stateSz tailSz : Nat)
    (hsum : stateSz + tailSz = 0x398) :
    ptsToUninit (sp + 176#64) (2384 - 176) =
      (ptsToUninit (sp + 176#64) (1360 - 176) ∗ ptsToUninit (sp + 0x550#64) 16 ∗
        ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 2 ∗
        ptsToUninit (sp + 0x572#64) 4 ∗ ptsToUninit (sp + 1398#64) (1408 - 1398) ∗
        ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) stateSz ∗
        ptsToUninit (sp + BitVec.ofNat 64 (0x590 + stateSz)) tailSz ∗
        ptsToUninit (sp + 2344#64) 40) := by
  rw [split_low_for_copy sp, ← hsum,
    ptsToUninit_add (addr := sp + 0x590#64) (m := stateSz) (n := tailSz) (by omega),
    ptsToUninit_add (addr := sp + 0x550#64) (m := 34) (n := 4) (by decide),
    ptsToUninit_add (addr := sp + 0x550#64) (m := 32) (n := 2) (by decide),
    ptsToUninit_add (addr := sp + 0x550#64) (m := 16) (n := 16) (by decide)]
  have haddr : (sp + 0x590#64) + BitVec.ofNat 64 stateSz = sp + BitVec.ofNat 64 (0x590 + stateSz) := by
    have : stateSz ≤ 0x398 := by omega
    rw [BitVec.add_assoc, show 0x590#64 + BitVec.ofNat 64 stateSz = BitVec.ofNat 64 (0x590 + stateSz) by bv_omega]
  rw [haddr]; simp only [BitVec.add_assoc, sepConj_assoc]; rfl

theorem ncExtraPre_intro (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (B : CliSpqrSendBudgets) {pa sa : Nat}
    (hp : B.nextChunkPhys ≤ pa) (hs : B.nextChunkSlots ≤ sa) :
    (SpqrOnceStorageInv pl ∗ heap pa sa) ⊢ NextChunkExtraPre pl heap B pa sa :=
  pure_sepConj_intro_left ⟨hp, hs⟩ Entails.rfl

theorem reaches_unpack_nc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx P R : SepProp} {heap : Nat → Nat → SepProp}
    {B : CliSpqrSendBudgets} {pa sa : Nat} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ NextChunkExtraPost pl heap B pa sa ∗ R)
    (hk : ∀ pa' sa', pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      Reaches onExit pc (ctx ∗ SpqrOnceStorageInv pl ∗ heap pa' sa' ∗ R) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right ctx hpull) ?_; unfold NextChunkExtraPost
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa' => Reaches.exists_left fun sa' => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜pa - B.nextChunkPhys ≤ pa' ∧ sa - B.nextChunkSlots ≤ sa'⌝ ∗ _)
    (Reaches.pure_left fun ⟨h1, h2⟩ => Reaches.mono_pre (by sep_perm) (hk pa' sa' h1 h2))

theorem unpack_sendArmEntry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {F : ShaCompress} {K : MlKem}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat}
    {rb0 rb : MachineRegs} {stPb : PqRatchetState} {v1Pb : V1State}
    {st0 : States spqrPolyApi (spqrAuthApi F)} {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hbok0 : BOkTight st0)
    (hk : ∀ (pa sa : Nat) (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape' : List (BitVec 8)),
      let sp := rb0.sp - 8064#64
      rb0.sp.toNat % 16 = 0 → 8064 + calleeStack ≤ rb0.sp.toNat →
      SimdCalleeSaved rb0 rb → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 72 ≤ 2 ^ 64 →
      st0.send K (coinsTapePad tape) = .ok (sOut, tape') → BOkTight sOut.state →
      send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
        (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state, tape') →
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false →
      chainAndEncodePhys ≤ pa → chainAndEncodeSlots ≤ sa →
      physAvail - physNeed ≤ pa - chainAndEncodePhys → slotsAvail - slotsNeed ≤ sa - chainAndEncodeSlots →
      Reaches onExit pc
        (ctx ∗ regsOwn { rb with
            sp := sp, x19 := sretPtr, x20 := statesTagWord st0, x24 := sp + 2384#64,
            x25 := sp + 1360#64, x26 := sp + 4704#64, x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } ∗
          StackBelow sp calleeStack ∗ ptsToUninit sp 48 ∗
          OptVersionNegotiationPBOwn block (sp + 48#64) .full stPb.versionNegotiation ∗
          OptChainPBOwn block (sp + 96#64) .full stPb.chain ∗ ptsToUninit (sp + 176#64) (2384 - 176) ∗
          StatesOwn block (sp + 2384#64) .full st0 ∗ ptsToUninit (sp + 3312#64) (7968 - 3312) ∗
          SavedCalleeRegsOwn (rb0.sp - 96#64) rb0 ∗ ptsToUninit sretPtr 72 ∗
          RustVecU8Own block stateHdrPtr dqState stateBs ∗
          CoinsState pl dqTape nextPtr tape ∗ SpqrOnceStorageInv pl ∗ heap pa sa) post) :
    Reaches onExit pc
      (ctx ∗ SendArmEntry pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
        calleeStack rb0 rb stPb v1Pb st0 ∗ SpqrOnceStorageInv pl) post := by
  unfold SendArmEntry
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro pa; apply Reaches.exists_left; intro sa
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜rb.sp = rb0.sp - 8064#64 ∧ rb0.sp.toNat % 16 = 0 ∧ 8064 + calleeStack ≤ rb0.sp.toNat ∧
      SimdCalleeSaved rb0 rb ∧ rb.x19 = sretPtr ∧ rb.x20 = statesTagWord st0 ∧
      rb.x24 = (rb0.sp - 8064#64) + 2384#64 ∧ rb.x25 = (rb0.sp - 8064#64) + 1360#64 ∧
      rb.x26 = (rb0.sp - 8064#64) + 4704#64 ∧ rb.x28 = (rb0.sp - 8064#64) + 4192#64 ∧
      rb.x29 = rb0.sp - 96#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧
      spqrDecodeState stateBs = .ok stPb ∧ stPb.inner = some (.v1 v1Pb) ∧
      States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0 ∧
      SpqrSendOwn.SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) ∧
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false ∧
      chainAndEncodePhys ≤ pa ∧ chainAndEncodeSlots ≤ sa ∧
      physAvail - physNeed ≤ pa - chainAndEncodePhys ∧
      slotsAvail - slotsNeed ≤ sa - chainAndEncodeSlots⌝ ∗ _) ?_
  apply Reaches.pure_left
  rintro ⟨hrb_sp, hsp0, hsp_bnd, hsimd, hx19, hx20, hx24, hx25, hx26, hx28, hx29,
    hsret_al, hsret_bnd, hdec, hinner, hfpb, _, hnp, hcpa, hcsa, hrpa, hrsa⟩
  obtain ⟨sOut, tape', hst_send, hsend⟩ := statesSend_ok_of_no_panic hdec hinner hfpb hnp
  have hbok_out := bokTight_after_statesSend hbok0 hst_send
  have hrb_eq : rb = { rb with
      sp := rb0.sp - 8064#64, x19 := sretPtr, x20 := statesTagWord st0,
      x24 := (rb0.sp - 8064#64) + 2384#64, x25 := (rb0.sp - 8064#64) + 1360#64,
      x26 := (rb0.sp - 8064#64) + 4704#64, x28 := (rb0.sp - 8064#64) + 4192#64,
      x29 := rb0.sp - 96#64 } := by cases rb; simp_all only
  rw [hrb_eq]
  exact Reaches.mono_pre (by sep_perm)
    (hk pa sa sOut tape' hsp0 hsp_bnd hsimd hsret_al hsret_bnd hst_send hbok_out hsend hnp hcpa hcsa hrpa hrsa)

theorem finish_nonKem_0c00 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {F : ShaCompress} {K : MlKem}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat}
    {pa sa : Nat} {rb0 : MachineRegs} (rbEnd : MachineRegs) {stPb : PqRatchetState}
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) {post : BitVec 64 → SepProp}
    (hbok_out : BOkTight sOut.state) (hkey : sOut.key = none) (hsp : rbEnd.sp = rb0.sp - 8064#64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 8064 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rbEnd)
    (hx19 : rbEnd.x19 = sretPtr) (hx20 : rbEnd.x20 = statesTagWord sOut.state)
    (hx21 : rbEnd.x21 = vecNoneNicheWord) (hx25 : rbEnd.x25 = (rb0.sp - 8064#64) + 1360#64)
    (hx26 : rbEnd.x26 = (rb0.sp - 8064#64) + 4704#64) (hx28 : rbEnd.x28 = (rb0.sp - 8064#64) + 4192#64)
    (hx29 : rbEnd.x29 = rb0.sp - 96#64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 72 ≤ 2 ^ 64)
    (hsend : send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
      (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
        sOut.msg sOut.key sOut.state, coinsTapePad tape))
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false)
    (hcpa : chainAndEncodePhys ≤ pa) (hcsa : chainAndEncodeSlots ≤ sa)
    (hrpa : physAvail - physNeed ≤ pa - chainAndEncodePhys)
    (hrsa : slotsAvail - slotsNeed ≤ sa - chainAndEncodeSlots)
    (hcont : ∀ rb' sOut', BOkTight sOut'.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut' ∗ SpqrOnceStorageInv pl) post) :
    let sp := rb0.sp - 8064#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
      (ctx ∗ regsOwn rbEnd ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 48 ∗
        OptVersionNegotiationPBOwn block (sp + 48#64) .full stPb.versionNegotiation ∗
        OptChainPBOwn block (sp + 96#64) .full stPb.chain ∗ ptsToUninit (sp + 176#64) (1360 - 176) ∗
        MsgSlotAt0c00 sp rbEnd.x22 rbEnd.x24 sOut.msg ∗ ptsToUninit (sp + 1398#64) (1408 - 1398) ∗
        ptsToUninit (sp + 1408#64) 16 ∗ StatesBodyOwn block (sp + 1424#64) .full sOut.state ∗
        ptsToUninit (sp + 2344#64) (7968 - 2344) ∗ SavedCalleeRegsOwn (rb0.sp - 96#64) rb0 ∗
        ptsToUninit sretPtr 72 ∗ RustVecU8Own block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape nextPtr tape ∗ SpqrOnceStorageInv pl ∗ heap pa sa) post := by
  intro sp
  obtain ⟨hsend1, htape_eq, hnext_eq⟩ := nonKem_tape_unchanged hsend
  refine Reaches.mono_pre ?_ (hcont rbEnd sOut hbok_out)
  unfold SendChainAt0c00 OptEsSlotAt0c00; rw [hkey]; dsimp only; rw [htape_eq, hnext_eq nextPtr]
  refine Entails.trans ?_ (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono (sepExists_intro _ pa) Entails.rfl))
  refine Entails.trans ?_ (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono (sepExists_intro _ sa) Entails.rfl))
  refine Entails.trans ?_ (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono (pure_sepConj_intro_left
    ⟨hsp, hsp0, hsp_bnd, hsimd, hx19, hx25, hx26, hx28, hx29, hsret_al, hsret_bnd,
      hx20, hkey ▸ hsend1, hnp, hcpa, hcsa, hrpa, hrsa⟩ Entails.rfl) Entails.rfl))
  have hes : ptsToUninit (sp + 1408#64) 16 ⊢
      ⌜rbEnd.x21 = vecNoneNicheWord⌝ ∗ ptsToUninit (sp + 1408#64) 16 :=
    pure_sepConj_intro_left hx21 Entails.rfl
  sep_rw [hes]; sep_perm

/-! ## 2. Pure-Copy Arms (`.ekSentCt1Received`, `.ct1Acknowledged`, `.noHeaderReceived`) -/

section Arms1To5

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
  (stateBs tape : List (BitVec 8))
  (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat)

/-- Arm 1 (`.ekSentCt1Received s`, `0x03a0 -> 0x0bfc -> 0x0c00`). -/
theorem arm_ekSentCt1Received_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (hbok0 : BOkTight (.ekSentCt1Received s)) {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset (.ekSentCt1Received s))
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
        calleeStack rb0 rb stPb v1Pb (.ekSentCt1Received s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := arm_ctx_send_code hctx; have hven := hpl.no_veneers spqrSendCoinsAtom.id 0x3b0
  dsimp only [armEntryOffset]
  refine unpack_sendArmEntry hbok0 fun pa sa sOut tape' hsp0 hsp_bnd hsimd hsret_al hsret_bnd
    hst_send hbok_out hsend hnp hcpa hcsa hrpa hrsa => ?_
  set sp := rb0.sp - 8064#64
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  simp only [States.send, Except.ok.injEq, Prod.mk.injEq] at hst_send
  rcases hst_send with ⟨rfl, rfl⟩
  dsimp only [StatesOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, statesTagWord]
  refine Reaches.mono_pre (by
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro tail416
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail416.length = 416⌝ ∗
    (⌜((sp + 2384#64) + 8#64).toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗
      (⌜((sp + 2384#64) + 8#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _))) ?_
  apply Reaches.pure_left; intro ⟨_, htail⟩; apply Reaches.pure_left; intro _; apply Reaches.pure_left; intro _
  refine Reaches.mono_pre (by
    rw [show ((sp + 2384#64) + 8#64) + 0x60#64 = sp + 0x9b8#64 by bv_omega, split_low_for_copy sp]
    exact Entails.rfl) ?_
  sym_steps to 0x3a4
  have hbody_in : (SpqrSendDefs.AuthenticatorOwn m.Block ((sp + 2384#64) + 8#64) .full s.uc.auth ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (((sp + 2384#64) + 8#64) + 0x30#64) .full s.uc.dk ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (((sp + 2384#64) + 8#64) + 0x48#64) .full s.uc.ct1 ∗
      ptsToU64 (sp + 0x9b8#64) .full s.uc.epoch ∗
      PolyDecoderOwn m.Block (((sp + 2384#64) + 8#64) + 0x68#64) .full s.receiving_ct2 ∗
      ptsTo ((sp + 2384#64) + 0x200#64) .full tail416) ⊢
      StatesBodyOwn m.Block ((sp + 2384#64) + 8#64) .full (.ekSentCt1Received s) := by
    unfold StatesBodyOwn ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn; dsimp only
    refine Entails.trans ?_ (sepExists_intro _ tail416)
    rw [show ((sp + 2384#64) + 8#64) + 0x60#64 = sp + 0x9b8#64 by bv_omega,
      show ((sp + 2384#64) + 8#64) + 0x1f8#64 = (sp + 2384#64) + 0x200#64 by bv_omega]
    sep_cancel; exact ⟨by dsimp [sp]; bv_omega, htail⟩
  have hrel := Entails.trans hbody_in
    (relocatable_statesBodyOwn m.Block (.ekSentCt1Received s) ((sp + 2384#64) + 8#64) (by dsimp [sp]; bv_omega))
  refine Reaches.mono_pre (by
    sep_rw [hrel]; simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro bs920; apply Reaches.exists_left; intro H920
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜bs920.length = 0x398 ∧ (∀ dst : BitVec 64, dst.toNat + 0x398 ≤ 2 ^ 64 →
      (ptsTo dst .full bs920 ∗ H920) ⊢ StatesBodyOwn m.Block dst .full (.ekSentCt1Received s))⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hbs920, hrec920⟩
  have h590_b : (sp + 0x590#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h958_b : (sp + 2392#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  rw [show (sp + 2384#64) + 8#64 = sp + 2392#64 by bv_omega]
  sym_steps to 0x3b0
  sym_call (arm_ctx_memcpy_ok .full bs920 hpl hctx)
  have hsimd_mc : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd) hcs
  sym_steps to 0xc00; sym_bind_regs rbEnd
  have hout := hrec920 (sp + 1424#64) h590_b
  have hmsg : ptsToUninit (sp + 0x550#64) 38 ⊢
      MsgSlotAt0c00 sp rbEnd.x22 rbEnd.x24 { epoch := s.epoch, payload := .ct1Ack true } := by
    unfold MsgSlotAt0c00; dsimp [rbEnd]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
  refine Reaches.mono_pre (by sep_rw [hout, hmsg]; exact Entails.rfl) ?_
  refine arm_absorb (bs := leBytes64 _) (sp + 2344#64) (sp + 2384#64) 40 8 rfl (hk := ?_)
  refine arm_absorb (sp + 2344#64) (sp + 2392#64) 48 920 hbs920 (hk := ?_)
  refine arm_merge (sp + 2344#64) (sp + 3312#64) 968 (7968 - 3312) (hk := ?_)
  refine Reaches.mono_pre (by sep_perm)
    (finish_nonKem_0c00 rbEnd
      { state := .ekSentCt1Received s, msg := { epoch := s.epoch, payload := .ct1Ack true }, key := none }
      hbok_out rfl rfl hsp0 hsp_bnd (by dsimp [rbEnd]; exact arm_simd_eq hsimd_mc)
      rfl rfl rfl rfl rfl rfl rfl hsret_al hsret_bnd hsend hnp hcpa hcsa hrpa hrsa hcont)

/-- Shared tail `0x050c..0x0520 -> 0x0bfc -> 0x0c00` for `.ct1Acknowledged` and `.noHeaderReceived`. -/
private theorem finish_copy_050c (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    {pa sa : Nat} {rb0 rb : MachineRegs} {stPb : PqRatchetState}
    (st0 : States spqrPolyApi (spqrAuthApi F)) (ep : BitVec 64) {post : BitVec 64 → SepProp}
    (hbok0 : BOkTight st0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 8064 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 72 ≤ 2 ^ 64)
    (hsend : send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
      (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
        { epoch := ep, payload := .none } none st0, coinsTapePad tape))
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false)
    (hcpa : chainAndEncodePhys ≤ pa) (hcsa : chainAndEncodeSlots ≤ sa)
    (hrpa : physAvail - physNeed ≤ pa - chainAndEncodePhys)
    (hrsa : slotsAvail - slotsNeed ≤ sa - chainAndEncodeSlots)
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    let sp := rb0.sp - 8064#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x050c#64)
      (ctx ∗ regsOwn { rb with
          sp := sp, x19 := sretPtr, x20 := statesTagWord st0, x22 := ep,
          x24 := sp + 2384#64, x25 := sp + 1360#64, x26 := sp + 4704#64,
          x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } ∗
        StackBelow sp calleeStack ∗ ptsToUninit sp 48 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 48#64) .full stPb.versionNegotiation ∗
        OptChainPBOwn m.Block (sp + 96#64) .full stPb.chain ∗
        ptsToUninit (sp + 176#64) (2384 - 176) ∗
        ptsToU64 (sp + 2384#64) .full (statesTagWord st0) ∗
        StatesBodyOwn m.Block ((sp + 2384#64) + 8#64) .full st0 ∗
        ptsToUninit (sp + 3312#64) (7968 - 3312) ∗
        SavedCalleeRegsOwn (rb0.sp - 96#64) rb0 ∗ ptsToUninit sretPtr 72 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape nextPtr tape ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa) post := by
  intro sp; have hcode := arm_ctx_send_code hctx; have hven := hpl.no_veneers spqrSendCoinsAtom.id 0x518
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrel := relocatable_statesBodyOwn m.Block st0 ((sp + 2384#64) + 8#64) (by dsimp [sp]; bv_omega)
  refine Reaches.mono_pre (by
    rw [split_low_for_copy sp]; sep_rw [hrel]
    simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro bs920; apply Reaches.exists_left; intro H920
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜bs920.length = 0x398 ∧ (∀ dst : BitVec 64, dst.toNat + 0x398 ≤ 2 ^ 64 →
      (ptsTo dst .full bs920 ∗ H920) ⊢ StatesBodyOwn m.Block dst .full st0)⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hbs920, hrec920⟩
  have h590_b : (sp + 0x590#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h958_b : (sp + 2392#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  rw [show (sp + 2384#64) + 8#64 = sp + 2392#64 by bv_omega]
  sym_steps to 0x518; sym_call (arm_ctx_memcpy_ok .full bs920 hpl hctx)
  have hsimd_mc : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd) hcs
  sym_steps to 0xc00; sym_bind_regs rbEnd
  have hout := hrec920 (sp + 1424#64) h590_b
  have hmsg : ptsToUninit (sp + 0x550#64) 38 ⊢
      MsgSlotAt0c00 sp rbEnd.x22 rbEnd.x24 { epoch := ep, payload := .none } := by
    unfold MsgSlotAt0c00; dsimp [rbEnd]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
  refine Reaches.mono_pre (by sep_rw [hout, hmsg]; exact Entails.rfl) ?_
  refine arm_absorb (bs := leBytes64 _) (sp + 2344#64) (sp + 2384#64) 40 8 rfl (hk := ?_)
  refine arm_absorb (sp + 2344#64) (sp + 2392#64) 48 920 hbs920 (hk := ?_)
  refine arm_merge (sp + 2344#64) (sp + 3312#64) 968 (7968 - 3312) (hk := ?_)
  refine Reaches.mono_pre (by sep_perm)
    (finish_nonKem_0c00 rbEnd { state := st0, msg := { epoch := ep, payload := .none }, key := none }
      hbok0 rfl rfl hsp0 hsp_bnd (by dsimp [rbEnd]; exact arm_simd_eq hsimd_mc)
      rfl rfl rfl rfl rfl rfl rfl hsret_al hsret_bnd hsend hnp hcpa hcsa hrpa hrsa hcont)

/-- Arm 2 (`.ct1Acknowledged s`, `0x03bc -> 0x050c -> 0x0bfc -> 0x0c00`). -/
theorem arm_ct1Acknowledged_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (hbok0 : BOkTight (.ct1Acknowledged s)) {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset (.ct1Acknowledged s))
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
        calleeStack rb0 rb stPb v1Pb (.ct1Acknowledged s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := arm_ctx_send_code hctx; dsimp only [armEntryOffset]
  refine unpack_sendArmEntry hbok0 fun pa sa sOut tape' hsp0 hsp_bnd hsimd hsret_al hsret_bnd
    hst_send _hbok_out hsend hnp hcpa hcsa hrpa hrsa => ?_
  set sp := rb0.sp - 8064#64
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  simp only [States.send, Except.ok.injEq, Prod.mk.injEq] at hst_send
  rcases hst_send with ⟨rfl, rfl⟩
  dsimp only [StatesOwn, UnchunkedCt1SentOwn]
  refine Reaches.mono_pre (by
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro tail392
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail392.length = 392⌝ ∗
    (⌜((sp + 2384#64) + 8#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _)) ?_
  apply Reaches.pure_left; intro ⟨_, htail⟩; apply Reaches.pure_left; intro _
  refine Reaches.mono_pre (by
    rw [show ((sp + 2384#64) + 8#64) + 0x78#64 = sp + 0x9d0#64 by bv_omega]; exact Entails.rfl) ?_
  sym_steps to 0x50c; sym_bind_regs rb50c
  have hbody : (SpqrSendDefs.AuthenticatorOwn m.Block ((sp + 2384#64) + 8#64) .full s.uc.auth ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (((sp + 2384#64) + 8#64) + 0x30#64) .full s.uc.hdr ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (((sp + 2384#64) + 8#64) + 0x48#64) .full s.uc.es ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (((sp + 2384#64) + 8#64) + 0x60#64) .full s.uc.ct1 ∗
      ptsToU64 (sp + 0x9d0#64) .full s.uc.epoch ∗
      PolyDecoderOwn m.Block ((sp + 2384#64) + 0x88#64) .full s.receiving_ek ∗
      ptsTo ((sp + 2384#64) + 0x218#64) .full tail392) ⊢
      StatesBodyOwn m.Block ((sp + 2384#64) + 8#64) .full (.ct1Acknowledged s) := by
    unfold StatesBodyOwn UnchunkedCt1SentOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail392)
    rw [show ((sp + 2384#64) + 8#64) + 0x78#64 = sp + 0x9d0#64 by bv_omega,
      show ((sp + 2384#64) + 8#64) + 0x80#64 = (sp + 2384#64) + 0x88#64 by bv_omega,
      show ((sp + 2384#64) + 8#64) + 0x210#64 = (sp + 2384#64) + 0x218#64 by bv_omega]
    sep_cancel; exact ⟨by dsimp [sp]; bv_omega, htail⟩
  refine Reaches.mono_pre (by sep_rw [hbody]; sep_perm)
    (finish_copy_050c m F K sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
      physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack
      hpl hctx (rb := rb50c) (.ct1Acknowledged s) s.uc.epoch hbok0 hsp0 hsp_bnd
      (by dsimp [rb50c]; exact arm_simd_eq hsimd) hsret_al hsret_bnd hsend hnp hcpa hcsa hrpa hrsa hcont)

/-- Arm 3 (`.noHeaderReceived s`, `0x0508 -> 0x050c -> 0x0bfc -> 0x0c00`). -/
theorem arm_noHeaderReceived_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (hbok0 : BOkTight (.noHeaderReceived s)) {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset (.noHeaderReceived s))
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
        calleeStack rb0 rb stPb v1Pb (.noHeaderReceived s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := arm_ctx_send_code hctx; dsimp only [armEntryOffset]
  refine unpack_sendArmEntry hbok0 fun pa sa sOut tape' hsp0 hsp_bnd hsimd hsret_al hsret_bnd
    hst_send _hbok_out hsend hnp hcpa hcsa hrpa hrsa => ?_
  set sp := rb0.sp - 8064#64
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  simp only [States.send, Except.ok.injEq, Prod.mk.injEq] at hst_send
  rcases hst_send with ⟨rfl, rfl⟩
  dsimp only [StatesOwn, UnchunkedNoHeaderReceivedOwn]
  refine Reaches.mono_pre (by
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro tail464
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail464.length = 464⌝ ∗
    (⌜((sp + 2384#64) + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _)) ?_
  apply Reaches.pure_left; intro ⟨_, htail⟩; apply Reaches.pure_left; intro _
  refine Reaches.mono_pre (by
    rw [show ((sp + 2384#64) + 8#64) + 0x30#64 = sp + 0x988#64 by bv_omega]; exact Entails.rfl) ?_
  sym_steps to 0x50c; sym_bind_regs rb50c
  have hbody : (SpqrSendDefs.AuthenticatorOwn m.Block ((sp + 2384#64) + 8#64) .full s.uc.auth ∗
      ptsToU64 (sp + 0x988#64) .full s.uc.epoch ∗
      PolyDecoderOwn m.Block ((sp + 2384#64) + 0x40#64) .full s.receiving_hdr ∗
      ptsTo ((sp + 2384#64) + 0x1d0#64) .full tail464) ⊢
      StatesBodyOwn m.Block ((sp + 2384#64) + 8#64) .full (.noHeaderReceived s) := by
    unfold StatesBodyOwn UnchunkedNoHeaderReceivedOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail464)
    rw [show ((sp + 2384#64) + 8#64) + 0x30#64 = sp + 0x988#64 by bv_omega,
      show ((sp + 2384#64) + 8#64) + 0x38#64 = (sp + 2384#64) + 0x40#64 by bv_omega,
      show ((sp + 2384#64) + 8#64) + 0x1c8#64 = (sp + 2384#64) + 0x1d0#64 by bv_omega]
    sep_cancel; exact ⟨by dsimp [sp]; bv_omega, htail⟩
  refine Reaches.mono_pre (by sep_rw [hbody]; sep_perm)
    (finish_copy_050c m F K sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
      physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack
      hpl hctx (rb := rb50c) (.noHeaderReceived s) s.uc.epoch hbok0 hsp0 hsp_bnd
      (by dsimp [rb50c]; exact arm_simd_eq hsimd) hsret_al hsret_bnd hsend hnp hcpa hcsa hrpa hrsa hcont)

/-! ## 3. Encoder-Chunk Arms 4 & 5 (`.keysSampled`, `.headerSent`) -/

private theorem step_send_hdr_chunk_68 (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hven : pl.veneerAt spqrSendCoinsAtom.id 0x4d4 = none)
    (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    {uc : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F)}
    {sp selfPtr sretPtr : BitVec 64} {pa sa : Nat}
    {enc enc' : PolyEncoder} {chunk : Chunk} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc)
    (hnc_pa : B.nextChunkPhys ≤ pa) (hnc_sa : B.nextChunkSlots ≤ sa)
    (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk))
    (hrb_sp : rb.sp = sp) (hsp : sp.toNat % 16 = 0) (hcap : 64 + B.nextChunkStack ≤ calleeStack)
    (hpre_pure : rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + (0x190 + 0x68) ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + (0x190 + 0x68 + 0x22) ≤ 2 ^ 64)
    (hpull : P ⊢ regsOwn rb ∗ StackBelow sp calleeStack ∗ PolyEncoderOwn m.Block selfPtr .full enc ∗
      UnchunkedHeaderSentOwn m.Block (selfPtr + 0x190#64) .full uc ∗
      ptsToUninit sretPtr (0x1f8 + 0x22) ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ R)
    (hcont : ∀ rb_ret pa' sa', CalleeSavedPreserved rb rb_ret →
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x4d8#64)
        (ctx ∗ regsOwn rb_ret ∗ StackBelow sp calleeStack ∗ PolyEncoderOwn m.Block sretPtr .full enc' ∗
          UnchunkedHeaderSentOwn m.Block (sretPtr + 0x190#64) .full uc ∗
          ChunkOwn (sretPtr + BitVec.ofNat 64 (0x190 + 104)) .full chunk ∗
          ptsToUninit selfPtr 504 ∗ SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x4d4#64) (ctx ∗ P) post := by
  subst hrb_sp
  let TailOwn := fun p => UnchunkedHeaderSentOwn m.Block p .full uc
  have hok := extra.keys_sampled_send_hdr_chunk_68_ok TailOwn selfPtr sretPtr enc enc' chunk pa sa
    (relocatable_unchunkedHeaderSentOwn m.Block uc) hwf hnc
  have hct : pl.callTarget spqrSendCoinsAtom.id 0x4d4 (.sym spqrKeysSampledSendHdrChunkSym false) =
      pl.symAddr spqrKeysSampledSendHdrChunkSym := by
    rw [Carbon.ObjLink.LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]; rfl
  rw [← hct] at hok
  refine Reaches.mono_pre (Entails.trans (Carbon.sepConj_mono_right ctx hpull) ?_) (step_atom_call26_frameX30 (R := R)
    (r := { offset := 0x4d4, kind := .call26, target := .sym spqrKeysSampledSendHdrChunkSym false, addend := 0 })
    (sendChunkSingleSpec_frameX30 m.Block 0x68 64 TailOwn selfPtr sretPtr enc enc' chunk
      (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
    hcode (by decide) (by decide) (by decide) rfl (by decide) (by decide) hsp hcap hok fun rb_ret hcs => ?_)
  · dsimp only [sendChunkSingleSpec, TailOwn]; sep_rw [ncExtraPre_intro pl m.Heap B hnc_pa hnc_sa]; sep_cancel
  · rw [show (pl.atomAddr spqrSendCoinsAtom.id + 0x4d4#64) + 4#64 =
        pl.atomAddr spqrSendCoinsAtom.id + 0x4d8#64 by rw [BitVec.add_assoc]; rfl]
    dsimp only [sendChunkSingleSpec, TailOwn]
    exact reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' =>
      Reaches.mono_pre (by sep_perm) (hcont rb_ret pa' sa' hcs hpa' hsa')

set_option maxHeartbeats 300000 in
/-- Arm 4 (`.keysSampled s`, `0x04bc..0x0504 -> 0x0bf4..0x0c00`). -/
theorem arm_keysSampled_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (hbok0 : BOkTight (.keysSampled s)) {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset (.keysSampled s))
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (B.nextChunkPhys + chainAndEncodePhys) (B.nextChunkSlots + chainAndEncodeSlots)
        calleeStack rb0 rb stPb v1Pb (.keysSampled s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := arm_ctx_send_code hctx; have hven1 := hpl.no_veneers spqrSendCoinsAtom.id 0x4d4
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x4e8; dsimp only [armEntryOffset]
  refine unpack_sendArmEntry hbok0 fun pa sa sOut tape' hsp0 hsp_bnd hsimd hsret_al hsret_bnd
    hst_send hbok_out hsend hnp hcpa hcsa hrpa hrsa => ?_
  set sp := rb0.sp - 8064#64; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.send_hdr_chunk,
    StatesResult.ofPanic, Bind.bind, Except.bind] at hst_send
  cases hnc_raw : spqrPolyApi.next_chunk s.sending_hdr with
  | error p => rw [hnc_raw] at hst_send; cases hst_send
  | ok pair =>
    rcases pair with ⟨enc', chunk⟩; rw [hnc_raw] at hst_send; cases hst_send
    have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw
    dsimp only [StatesOwn, UnchunkedHeaderSentOwn, statesTagWord]
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro tail416
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail416.length = 416⌝ ∗
      (⌜((sp + 2384#64) + 0x198#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _)) ?_
    apply Reaches.pure_left; intro ⟨_, htail⟩; apply Reaches.pure_left; intro h68
    have hhi : ptsToUninit (sp + 3312#64) (7968 - 3312) =
        (ptsToUninit (sp + 3312#64) 1392 ∗ ptsToUninit (sp + 0x1260#64) (0x1f8 + 0x22) ∗
          ptsToUninit (sp + 0x147a#64) (7968 - 0x147a)) := by
      rw [ptsToUninit_add (m := 1392 + (0x1f8 + 0x22)) (n := 7968 - 0x147a) (by decide),
        ptsToUninit_add (m := 1392) (n := 0x1f8 + 0x22) (by decide)]
      simp only [BitVec.add_assoc, Carbon.sepConj_assoc]; rfl
    refine Reaches.mono_pre (by
      rw [show ((sp + 2384#64) + 0x198#64) + 0x60#64 = sp + 0xb48#64 by bv_omega,
        split_low_for_chunk sp 0x1f8 416 rfl, hhi]; exact Entails.rfl) ?_
    sym_steps to 0x4d4; sym_bind_regs rbCall
    have huc_pack : (SpqrSendDefs.AuthenticatorOwn m.Block ((sp + 2384#64) + 0x198#64) .full s.uc.auth ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (((sp + 2384#64) + 0x198#64) + 0x30#64) .full s.uc.ek ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (((sp + 2384#64) + 0x198#64) + 0x48#64) .full s.uc.dk ∗
        ptsToU64 (sp + 0xb48#64) .full s.uc.epoch) ⊢
        UnchunkedHeaderSentOwn m.Block ((sp + 2392#64) + 0x190#64) .full s.uc := by
      unfold UnchunkedHeaderSentOwn
      rw [show (sp + 2392#64) + 0x190#64 = (sp + 2384#64) + 0x198#64 by bv_omega,
        show ((sp + 2384#64) + 0x198#64) + 0x60#64 = sp + 0xb48#64 by bv_omega]
      exact pure_sepConj_intro_left h68 Entails.rfl
    have hb_call : rbCall.x0 = sp + 2392#64 ∧ rbCall.x8 = sp + 0x1260#64 ∧
        sp + 2392#64 ≠ 0#64 ∧ (sp + 2392#64).toNat % 8 = 0 ∧
        (sp + 2392#64).toNat + (0x190 + 104) ≤ 2 ^ 64 ∧
        sp + 0x1260#64 ≠ 0#64 ∧ (sp + 0x1260#64).toNat % 8 = 0 ∧
        (sp + 0x1260#64).toNat + (0x190 + 104 + 0x22) ≤ 2 ^ 64 := by
      dsimp [rbCall, sp]
      refine ⟨by bv_omega, rfl, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
    refine step_send_hdr_chunk_68 m F B calleeStack hcode hven1 extra
      (uc := s.uc) (sp := sp) (selfPtr := sp + 2392#64) (sretPtr := sp + 0x1260#64) (pa := pa) (sa := sa)
      (enc := s.sending_hdr) (enc' := enc') (chunk := chunk) (rb := rbCall)
      (bokTight_encWF_keysSampled hbok0) (by omega) (by omega) hnc rfl hsp_al hstack_chunk hb_call
      (by sep_rw [huc_pack]; rw [show (sp + 2384#64) + 8#64 = sp + 2392#64 by bv_omega]; sep_cancel; exact Entails.rfl)
      fun rb_ret pa' sa' hcs hpa' hsa' => ?_
    have hsimd_c1 : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (by dsimp [rbCall]; exact arm_simd_eq hsimd) hcs
    have hrb_ret : rb_ret = { rb_ret with
        x19 := sretPtr, x20 := sp + 0x1260#64, x22 := s.uc.epoch,
        x24 := sp + 2384#64, x25 := sp + 0x550#64, x26 := sp + 0x1260#64,
        x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64, sp := sp } := by
      cases rb_ret; cases hcs; dsimp [rbCall] at *; congr
    rw [hrb_ret]
    have hrel := ((relocatable_polyEncoderOwn m.Block enc').seq
      (relocatable_unchunkedHeaderSentOwn m.Block s.uc)) (sp + 0x1260#64) (by dsimp [sp]; bv_omega)
    dsimp only at hrel
    refine Reaches.mono_pre (by
      sep_rw [hrel, chunkOwn_split ((sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 104)) chunk]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro bs504; apply Reaches.exists_left; intro H504
    apply Reaches.exists_left; intro c0; apply Reaches.exists_left; intro c1
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜bs504.length = 0x190 + 0x68 ∧ (∀ dst : BitVec 64, dst.toNat + (0x190 + 0x68) ≤ 2 ^ 64 →
        (ptsTo dst .full bs504 ∗ H504) ⊢ PolyEncoderOwn m.Block dst .full enc' ∗
          UnchunkedHeaderSentOwn m.Block (dst + BitVec.ofNat 64 0x190) .full s.uc)⌝ ∗
      (⌜c0.length = 16 ∧ c1.length = 16 ∧ chunk.data.toList = c0 ++ c1⌝ ∗ _)) ?_
    apply Reaches.pure_left; intro ⟨hbs504, hrec504⟩; apply Reaches.pure_left; intro ⟨hc0, hc1, hcat⟩
    refine arm_mat (sp + 0x550#64) 16 (hk := fun _ _ => ?_); refine arm_mat (sp + 0x560#64) 16 (hk := fun _ _ => ?_)
    refine arm_mat (sp + 0x570#64) 2 (hk := fun _ _ => ?_)
    refine arm_mat (sp + BitVec.ofNat 64 (0x590 + 0x1f8)) 416 (hk := fun mTail hmTail => ?_)
    have h590_b : (sp + 0x590#64).toNat + 504 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h1260_b : (sp + 0x1260#64).toNat + 504 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    refine Reaches.mono_pre (by
      rw [show (sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 104) = sp + 0x1458#64 by bv_omega,
        show (sp + 0x1458#64) + 16#64 = sp + 0x1468#64 by bv_omega,
        show (sp + 0x1458#64) + 32#64 = sp + 0x1478#64 by bv_omega]; exact Entails.rfl) ?_
    sym_steps to 0x4e8
    sym_call (arm_ctx_memcpy_ok .full bs504 hpl hctx)
    have hsimd_mc : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd_c1) hcs
    sym_steps to 0xc00; sym_bind_regs rbEnd
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := c0 ++ c1) (off := 0) (by simp [hc0, hc1]),
      Carbon.Pure.leBytes128_word128OfBytesLE (xs := c0 ++ c1) (off := 16) (by simp [hc0, hc1]),
      show ((c0 ++ c1).drop 0).take 16 = c0 by simp [hc0], show ((c0 ++ c1).drop 16).take 16 = c1 by simp [hc0, hc1],
      show BitVec.truncate 16 (BitVec.zeroExtend 64 chunk.index) = chunk.index by bv_omega,
      show ptsTo (sp + 1392#64) .full (leBytes16 chunk.index) = ptsToU16 (sp + 1392#64) .full chunk.index from rfl]
    have hout504 := hrec504 (sp + 1424#64) (by dsimp [sp]; bv_omega)
    have hbody_out : (PolyEncoderOwn m.Block (sp + 1424#64) .full enc' ∗
        UnchunkedHeaderSentOwn m.Block ((sp + 1424#64) + BitVec.ofNat 64 0x190) .full s.uc ∗
        ptsTo (sp + BitVec.ofNat 64 (0x590 + 0x1f8)) .full mTail) ⊢
        StatesBodyOwn m.Block (sp + 1424#64) .full (.keysSampled { uc := s.uc, sending_hdr := enc' }) := by
      unfold StatesBodyOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ mTail)
      rw [show sp + BitVec.ofNat 64 (0x590 + 0x1f8) = (sp + 1424#64) + 0x1f8#64 by bv_omega]
      sep_cancel; exact ⟨by dsimp [sp]; bv_omega, hmTail⟩
    have hchunk_out := chunkOwn_pack (sp + 0x550#64) chunk c0 c1 (by dsimp [sp]; bv_omega) hc0 hc1 hcat
    rw [show (sp + 0x550#64) + 16#64 = sp + 0x560#64 by bv_omega,
      show (sp + 0x550#64) + 32#64 = sp + 0x570#64 by bv_omega] at hchunk_out
    have hmsg : (ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4) ⊢
        MsgSlotAt0c00 sp rbEnd.x22 rbEnd.x24 { epoch := s.epoch, payload := .hdr chunk } := by
      unfold MsgSlotAt0c00; dsimp [rbEnd]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    refine Reaches.mono_pre (by sep_rw [hout504, hbody_out, hchunk_out, hmsg]; exact Entails.rfl) ?_; dsimp only [ptsToU16, ptsToU64]
    refine arm_absorb (bs := leBytes64 _) (sp + 2344#64) (sp + 2384#64) 40 8 rfl (hk := ?_); refine arm_merge (sp + 2344#64) (sp + 2392#64) 48 504 (hk := ?_)
    refine arm_absorb (sp + 2344#64) ((sp + 2384#64) + 0x200#64) 552 416 htail (hk := ?_); refine arm_merge (sp + 2344#64) (sp + 3312#64) 968 1392 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1260#64) 2360 504 hbs504 (hk := ?_); refine arm_absorb (sp + 2344#64) (sp + 0x1458#64) 2864 16 hc0 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1468#64) 2880 16 hc1 (hk := ?_); refine arm_absorb (bs := leBytes16 _) (sp + 2344#64) (sp + 0x1478#64) 2896 2 rfl (hk := ?_)
    refine arm_merge (sp + 2344#64) (sp + 0x147a#64) 2898 (7968 - 0x147a) (hk := ?_)
    refine Reaches.mono_pre (by sep_perm) (finish_nonKem_0c00 (pa := pa') (sa := sa') rbEnd
      { state := .keysSampled { uc := s.uc, sending_hdr := enc' },
        msg := { epoch := s.epoch, payload := .hdr chunk }, key := none }
      hbok_out rfl rfl hsp0 hsp_bnd (by dsimp [rbEnd]; exact arm_simd_eq hsimd_mc)
      rfl rfl rfl rfl rfl rfl rfl hsret_al hsret_bnd hsend hnp (by omega) (by omega) (by omega) (by omega) hcont)

end Arms1To5

end LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple
