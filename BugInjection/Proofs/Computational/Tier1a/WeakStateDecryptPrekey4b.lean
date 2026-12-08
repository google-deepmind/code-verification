/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1
import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1

/-!
# `Historical/WeakState` `message_decrypt_prekey` Stage B Commit & Epilogue (`WeakStateDecryptPrekey4b`)

Verifies `WeakState`'s Stage B commit & epilogue (`+0x0060 -> rb0.x30`):
1. Polls `save_identity` (`0x0060 -> 0x02b4`) and drops its future (`0x02b4 -> 0x0300`).
2. Checks `opkWord.truncate 32 = 0#32 ≠ 2#32`, copies the 20B `PreKeyOffsets` from
   `a.futPtr + 0x298..0x2ac` to `a.futPtr + 0x2ac..0x2c0`, checks `kyberWord` bit 0 = 1,
   calls & polls `mark_kyber_pre_key_used` (`0x0300 -> 0x0168 -> 0x0354`), and drops its future.
3. Takes `tbz w8, #0, 0x3c4` (no OPK -> skips `remove_pre_key`).
4. Calls, polls, and drops `store_session` (`0x03c4 -> 0x045c`).
5. Stashes `pt` (`a.futPtr + 0x280..0x298`) onto `spF + 0x370..0x384` + `w22`, calls
   `drop_glue<SessionStructure>` on `oldSd'`, drops every element of the non-empty
   `previous_sessions` slice (`ws_drop_prev_slice_at_4a4`), deallocates the outer `prevBuf`
   (`0x0500`), and exits at `0x33bc` writing `PollReadyVecResultOwn (some pt)` + state `1#8`.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow emp fdCredit fsEntries ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsTo_nil
  pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_elim_right
  sepConj_emp sepConj_mono_left sepExists_intro emp_sepConj stackBelow_free_uninit
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptSessionStructureOwn ProtoSessionData RustVecU8Own RustVecU8SliceOwn
  RustVecVecU8Own SessionRecordRawOwn SessionStructureOwn resultOkNeg2Word
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliAddressRef DirOwn PollReadyUnitResultOwn
  PollReadyVecResultOwn PreKeySignalMessageOwn addressTextBytes decimalBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture32Ptr3Own DirValidRead PollReadyBoolResultOwn StoresTraitVtablesLoaded
  baseKeysSuffixBytes dirUpsert evalMarkKyberUsed evalPeerIdentity
  identitiesDirBytes kyberPreKeyStoreVtAtom lastResortKyberDirBytes
  markKyberPreKeyUsedFutVtAtom noopRetSpec noopRetSpec_frameX16
  noopRetSpec_frameX30 oneTimeKyberDirBytes saveIdentityFutVtAtom
  sessionStoreVtAtom storeSessionFutVtAtom
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed32Ptr3TraitSpec boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  markKyberPreKeyUsedPollSpec markKyberPreKeyUsedPollSpec_frameX16
  markKyberPreKeyUsedPollSpec_frameX30 markKyberPreKeyUsedSpec
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  saveIdentityPollSpec saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  storeSessionPollSpec storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  storeSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomAddr shiftAtomPl
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_add_one_ne_zero ofNat64_eq_zero_iff reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reaches_blr_call reaches_materialize_uninit split_ptsTo_word128
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  reaches_apply_sub readSlice_zero_leBytes128_pair sessionStructure_peek_cap
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  BoxedFutRawOwn MdpSavedRegs SimdV10To15Eq boxedFut32MarkKyber_to_raw
  boxedFut32Ptr3_to_raw simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid exit_mdpSub reaches_bupd_sub
  reaches_pers_extract reaches_with_fut_vt regs_eq_of_fields sepImp_mp_swap
  simdV10To15Eq_upd split_ptsTo_word32 split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (reaches_forget_u32)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (split_vec24_4_16_4)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase (
  vt_slot_mark_kpk_of_vt vt_slot_store_session_of_vt
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1 (
  ptsTo_drop_future_dealloc reaches_forget_u128
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms (
  WeakStateDecryptPrekeyCtx wsMdpWin_0060 wsMdpWin_0168 wsMdpWin_02b4
  wsMdpWin_0354 wsMdpWin_03c4 wsMdpWin_0500 wsMdpWin_33bc
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  WeakStatePlacement reaches_with_wsMdp ws_drop_glue_session_structure_ok
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1 (
  liftWsMdpAtomOk liftWsMdpSymOk
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  markKyberPreKeyUsedPollSpec_frameX16 markKyberPreKeyUsedPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

local macro "exit_ws4b_to " c:term:max targetOff:term : tactic =>
  `(tactic| (
    apply exit_mdpSub $c $targetOff
    on_goal 1 => (
      dsimp only [shiftAtomPl, shiftAtomAddr]
      simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceAdd]
      try rfl)))

/-! ## 1. Pure Byte / Word Splitting Helpers -/

private theorem split_tail40_4_16_16_4 (p : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
       ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
       ptsToU128 (p + 20#64) .full (word128OfBytesLE (bs.drop 20) 0) ∗
       ptsToU32 (p + 36#64) .full (word32OfBytesLE (bs.drop 36) 0)) := by
  rw [split_ptsTo_word32 p (n := 36) h,
    split_ptsTo_word128 (p + 4#64) (n := 20) (by simp [h]),
    split_ptsTo_word128 ((p + 4#64) + 16#64) (n := 4) (by simp [h]),
    split_ptsTo_word32 (((p + 4#64) + 16#64) + 16#64) (n := 0) (by simp [h])]
  have hnil : List.drop 4 (List.drop 16 (List.drop 16 (List.drop 4 bs))) = [] := by
    simp [h]
  rw [hnil, ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem u64_eq_pair32_bytes (w : BitVec 64) :
    leBytes64 w = leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) := by
  have hlo : ∀ s, s + 8 ≤ 32 →
      BitVec.extractLsb' s 8 w = BitVec.extractLsb' s 8 (w.truncate 32) := by
    intro s hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show s + i < 32 by omega]
  have hhi : ∀ s, s + 8 ≤ 32 →
      BitVec.extractLsb' (32 + s) 8 w = BitVec.extractLsb' s 8 ((w >>> 32).truncate 32) := by
    intro s hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight,
      hi, show s + i < 32 by omega, show 32 + (s + i) = 32 + s + i by omega]
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨hlo 0 (by decide), hlo 8 (by decide), hlo 16 (by decide), hlo 24 (by decide),
    hhi 0 (by decide), hhi 8 (by decide), hhi 16 (by decide), hhi 24 (by decide)⟩

private theorem ptsToU64_eq_pair32 (p : BitVec 64) (w : BitVec 64) :
    ptsToU64 p .full w =
      (ptsToU32 p .full (w.truncate 32) ∗
       ptsToU32 (p + 4#64) .full ((w >>> 32).truncate 32)) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [u64_eq_pair32_bytes w, ptsTo_append (addr := p) (by simp)]
  simp only [AtomSep.Pure.leBytes32_length]

private theorem kyberWord_lo32 (id : BitVec 32) :
    (1#64 ||| (id.zeroExtend 64 <<< 32)).truncate 32 = 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [h0, hi]

private theorem kyberWord_hi32 (id : BitVec 32) :
    ((1#64 ||| (id.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = id := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  simp [hi, show 32 + i < 64 by omega, show 32 + i - 32 = i by omega, show i < 64 by omega]

private theorem ptsTo_u128_append_eq_u32_4 (p : BitVec 64) (lo hi : BitVec 64) :
    ptsTo p .full (leBytes128 (hi ++ lo)) =
      (ptsToU32 p .full (lo.truncate 32) ∗
       ptsToU32 (p + 4#64) .full ((lo >>> 32).truncate 32) ∗
       ptsToU32 (p + 8#64) .full (hi.truncate 32) ∗
       ptsToU32 (p + 12#64) .full ((hi >>> 32).truncate 32)) := by
  rw [AtomSep.Pure.leBytes128_append, (ptsToU64_pair_eq p lo hi).symm, ptsToU64_eq_pair32 p lo,
    ptsToU64_eq_pair32 (p + 8#64) hi]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-! ## 2. Exit Epilogue at `+0x33bc` (`ws_exit_at_33bc`) -/

set_option maxHeartbeats 600000 in
private theorem ws_exit_at_33bc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 r : MachineRegs} {rem : Nat} {pt tail40 : List (BitVec 8)}
    {Keep Out : SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3296 ≤ rb0.sp.toNat)
    (ht40 : tail40.length = 40)
    (hsp : r.sp = rb0.sp - 0xce0#64) (hx19 : r.x19 = a.futPtr)
    (hx22 : r.x22.truncate 32 = word32OfBytesLE tail40 0)
    (hx23 : r.x23 = -2#64) (hx27 : r.x27 = (rb0.sp - 0xce0#64) + 0x210#64)
    (hsimd : SimdV10To15Eq rb0 r)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ Keep) ⊢ Out) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x33bc#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit spF 0xd0 ∗ ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0x298 ∗
       ptsTo (spF + 0x370#64) .full
         (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
          leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
       ptsToU32 (spF + 0x390#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
       ptsToUninit (spF + 0x394#64) 0x8dc ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
       ((ptsToU64 a.pollSretPtr .full (-2#64) ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
         PollReadyVecResultOwn m.Block a.pollSretPtr (some pt)) ∗
       Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 3296) ∗ Out) := by
  dsimp only; set spF := rb0.sp - 0xce0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hsp_lt : spF.toNat + 0xce0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsret_sp : ptsToUninit a.pollSretPtr 48 =
      (ptsToUninit a.pollSretPtr 8 ∗ ptsToUninit (a.pollSretPtr + 8#64) 4 ∗
       ptsToUninit (a.pollSretPtr + 12#64) 16 ∗ ptsToUninit (a.pollSretPtr + 28#64) 16 ∗
       ptsToUninit (a.pollSretPtr + 44#64) 4) := by
    rw [split_uninit a.pollSretPtr 8 40 48,
      split_uninit (a.pollSretPtr + 8#64) 4 36 40,
      show (a.pollSretPtr + 8#64) + 4#64 = a.pollSretPtr + 12#64 by bv_omega,
      split_uninit (a.pollSretPtr + 12#64) 16 20 36,
      show (a.pollSretPtr + 12#64) + 16#64 = a.pollSretPtr + 28#64 by bv_omega,
      split_uninit (a.pollSretPtr + 28#64) 16 4 20,
      show (a.pollSretPtr + 28#64) + 16#64 = a.pollSretPtr + 44#64 by bv_omega]
  sep_rw [Entails.of_eq hsret_sp]
  dsimp only [MdpSavedRegs]
  rw [show rb0.sp - 0x70#64 = spF + 0xc70#64 by dsimp only [spF]; bv_omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_wsMdp wsMdpWin_33bc 0x33bc 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
  have _ := hcode
  rw [regs_eq_of_fields r
    { r with
      sp := spF, x19 := a.futPtr, x22 := r.x22,
      x23 := -2#64, x27 := spF + 0x210#64 }
    (hsp := hsp) (h19 := hx19) (h23 := hx23) (h27 := hx27)]
  sym_steps 19; sym_bind_regs rbFin
  have h10 := hsimd.1; have h11 := hsimd.2.1; have h12 := hsimd.2.2.1
  have h13 := hsimd.2.2.2.1; have h14 := hsimd.2.2.2.2.1; have h15 := hsimd.2.2.2.2.2
  have hcs : CalleeSavedPreserved rb0 rbFin :=
    { x19_eq := by dsimp [rbFin],
      x20_eq := by dsimp [rbFin],
      x21_eq := by dsimp [rbFin],
      x22_eq := by dsimp [rbFin],
      x23_eq := by dsimp [rbFin],
      x24_eq := by dsimp [rbFin],
      x25_eq := by dsimp [rbFin],
      x26_eq := by dsimp [rbFin],
      x27_eq := by dsimp [rbFin],
      x28_eq := by dsimp [rbFin],
      x29_eq := by dsimp [rbFin],
      sp_eq := by dsimp [rbFin, spF]; bv_omega,
      d8_eq := by dsimp [rbFin]; bv_omega,
      d9_eq := by dsimp [rbFin]; bv_omega,
      d10_eq := h10, d11_eq := h11, d12_eq := h12, d13_eq := h13,
      d14_eq := h14, d15_eq := h15 }
  -- Reassemble PollReadyVecResultOwn at a.pollSretPtr
  rw [hx22]
  have h40_eq := (split_tail40_4_16_16_4 (a.pollSretPtr + 8#64) ht40).symm
  dsimp only [ptsToU32, ptsToU128] at h40_eq
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_eq
  sep_rw [Entails.of_eq h40_eq]
  have hmp_poll :
      (ptsToU64 a.pollSretPtr .full (-2#64) ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40 ∗
       ((ptsToU64 a.pollSretPtr .full (-2#64) ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
         PollReadyVecResultOwn m.Block a.pollSretPtr (some pt))) ⊢
      PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) := by
    rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hmp_poll (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  -- Forget frame stack slots and free 3296B stack back into StackBelow rb0.sp (rem + 3296)
  refine reaches_forget_u64 (spF + 0xd0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x370#64)
    (bs := leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
           leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) 32
    (by simp [AtomSep.Pure.leBytes128_length]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x390#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xc70#64)
    (bs := leBytes64 (BitVec.truncate 64 rb0.simd.v9) ++ leBytes64 (BitVec.truncate 64 rb0.simd.v8)) 16
    (by simp [AtomSep.Pure.leBytes64_length]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xc80#64)
    (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) 16
    (by simp [AtomSep.Pure.leBytes64_length]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xc90#64)
    (bs := leBytes64 rb0.x28 ++ leBytes64 rb0.x27) 16
    (by simp [AtomSep.Pure.leBytes64_length]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xca0#64)
    (bs := leBytes64 rb0.x26 ++ leBytes64 rb0.x25) 16
    (by simp [AtomSep.Pure.leBytes64_length]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xcb0#64)
    (bs := leBytes64 rb0.x24 ++ leBytes64 rb0.x23) 16
    (by simp [AtomSep.Pure.leBytes64_length]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xcc0#64)
    (bs := leBytes64 rb0.x22 ++ leBytes64 rb0.x21) 16
    (by simp [AtomSep.Pure.leBytes64_length]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xcd0#64)
    (bs := leBytes64 rb0.x20 ++ leBytes64 rb0.x19) 16
    (by simp [AtomSep.Pure.leBytes64_length]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xd8 0x298 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x370 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x390 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x394 0x8dc (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc70 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc80 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc90 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xca0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xcb0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xcc0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xcd0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hfree : (StackBelow spF rem ∗ ptsToUninit spF 3296) ⊢ StackBelow rb0.sp (rem + 3296) := by
    have hsp_eq : spF = rb0.sp - BitVec.ofNat 64 3296 := rfl
    rw [hsp_eq]
    exact Entails.of_eq (stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3296) hf_le)
  refine reaches_apply_sub hfree (by sep_frame; exact Entails.rfl) ?_
  have hst1 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
  rw [hst1]
  refine reaches_apply_sub hwand (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans ?_ (sepExists_intro _ rbFin)
  exact pure_sepConj_intro_left hcs (by sep_cancel)

/-! ## 3. Shared Boxed-Future Drop Helper (`ws_fut_drop_ok`) -/

private inductive WsFutSite
  | saveId
  | markKpk
  | storeSess

private def WsFutSite.winAtom : WsFutSite → CodeAtom
  | .saveId => wsMdpWin_02b4
  | .markKpk => wsMdpWin_0354
  | .storeSess => wsMdpWin_03c4

private def WsFutSite.winBase : WsFutSite → Nat
  | .saveId => 0x2b4
  | .markKpk => 0x354
  | .storeSess => 0x3c4

private def WsFutSite.localOff : WsFutSite → Nat
  | .saveId => 0x0
  | .markKpk => 0x0
  | .storeSess => 0x4c

private def WsFutSite.dstOff : WsFutSite → BitVec 64
  | .saveId => 0x2b0#64
  | .markKpk => 0x2e0#64
  | .storeSess => 0x340#64

private def WsFutSite.vtAtom : WsFutSite → AtomSep.ObjLink.ObjDataAtom
  | .saveId => saveIdentityFutVtAtom
  | .markKpk => markKyberPreKeyUsedFutVtAtom
  | .storeSess => storeSessionFutVtAtom

private def WsFutSite.pollAtom : WsFutSite → CodeAtom
  | .saveId => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.saveIdentityPollAtom
  | .markKpk => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.markKyberPreKeyUsedPollAtom
  | .storeSess => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.storeSessionPollAtom

private theorem WsFutSite.vtLoaded {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) :
    (s : WsFutSite) →
    ctx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DynFutureVtableLoaded
      pl s.vtAtom s.pollAtom 32
  | .saveId => hs.vt_save_identity
  | .markKpk => hs.vt_mark_kpk
  | .storeSess => hs.vt_store_session

set_option maxHeartbeats 600000 in
private theorem ws_fut_drop_ok (site : WsFutSite)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r : MachineRegs} {spF futPtr : BitVec 64}
    {rem pa sa : Nat} {tail40 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hrem : 32 + m.freeStackNeed ≤ rem) (ht40 : tail40.length = 40)
    (hsp : r.sp = spF) (hx19 : r.x19 = a.futPtr) (hx23 : r.x23 = -2#64)
    (hx26 : r.x26 = spF + 0x370#64) (hx27 : r.x27 = spF + 0x210#64)
    (hx28 : r.x28 = a.cxPtr) (hx29 : r.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = spF → rOut.x19 = a.futPtr → rOut.x23 = -2#64 →
      rOut.x26 = spF + 0x370#64 → rOut.x27 = spF + 0x210#64 →
      rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id +
          BitVec.ofNat 64 (site.winBase + site.localOff + 0x4c))
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
         ptsToUninit (a.futPtr + 0x2c8#64) 8 ∗
         ptsToUninit (a.futPtr + 0x2d0#64) 8 ∗
         ptsToUninit (spF + site.dstOff) 36 ∗
         ptsToUninit (spF + 0x3e0#64) 48 ∗ m.Heap pa sa ∗ Keep) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id +
        BitVec.ofNat 64 (site.winBase + site.localOff))
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
       ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
       ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr site.vtAtom.id) ∗
       BoxedFutRawOwn m.Block futPtr 32 ∗
       ptsToUninit (spF + site.dstOff) 36 ∗
       ptsToU64 (spF + 0x3e0#64) .full (-2#64) ∗
       ptsTo (spF + 0x3e8#64) .full tail40 ∗ m.Heap pa sa ∗ Keep) post := by
  have _ := hfut_lt; have _ := hsp_lt; have _ := hspF_al
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_ne, hfp_al, hfp_bnd⟩
  have _ := hfp_ne; have _ := hfp_al; have _ := hfp_bnd
  have hsp40 := split_tail40_4_16_16_4 (spF + 0x3e8#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40
  sep_rw [hsp40]
  refine reaches_with_fut_vt (site.vtLoaded hs) (hk := ?_); dsimp only
  have hdst_sp : ptsToUninit (spF + site.dstOff) 36 =
      (ptsToUninit (spF + site.dstOff) 32 ∗
       ptsToUninit ((spF + site.dstOff) + 32#64) 4) := by
    rw [split_uninit (spF + site.dstOff) 32 4 36]
  sep_rw [Entails.of_eq hdst_sp]
  rw [regs_eq_of_fields r
    { r with
      sp := spF, x19 := a.futPtr, x23 := -2#64, x26 := spF + 0x370#64,
      x27 := spF + 0x210#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h23 := hx23) (h26 := hx26)
    (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  cases site with
  | saveId =>
    dsimp only [WsFutSite.winAtom, WsFutSite.winBase, WsFutSite.localOff,
      WsFutSite.dstOff, WsFutSite.vtAtom, WsFutSite.pollAtom] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_wsMdp wsMdpWin_02b4 0x2b4 0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode hven1 => ?_
    have _ := hcode; have _ := hven1 wsMdpWin_02b4.id 0x40
    sym_steps 9; sym_bind_regs rPre
    have hsimdPre : SimdV10To15Eq rb0 rPre := simdV10To15Eq_upd hsimd
    have hjoin : ∀ rD : MachineRegs, CalleeSavedPreserved rPre rD →
        Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            wsMdpWin_02b4.id 0x2b4).atomAddr wsMdpWin_02b4.id + 0x30#64)
          ((CodeAtomLoaded wsMdpWin_02b4
              (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_02b4.id 0x2b4) ∗ ctx) ∗
           regsOwn rD ∗ StackBelow spF rem ∗
           ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id) ∗
           ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
           ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
           ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 24#64) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.saveIdentityPollAtom.id) ∗
           ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
           ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
           ptsToUninit futPtr 32 ∗ m.Block futPtr 32 ∗
           ptsTo (spF + 0x2b0#64) .full
             (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
           ptsToU32 (spF + 0x2d0#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           ptsToU64 (spF + 0x3e0#64) .full (-2#64) ∗
           ptsToU32 (spF + 0x3e8#64) .full (word32OfBytesLE tail40 0) ∗
           ptsToU128 (spF + 0x3ec#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
           ptsToU128 (spF + 0x3fc#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
           ptsToU32 (spF + 0x40c#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           m.Heap pa sa ∗ Keep) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
      rw [regs_eq_of_fields rD
        { rD with
          sp := spF, x19 := a.futPtr, x21 := futPtr, x23 := -2#64,
          x24 := pl.atomAddr saveIdentityFutVtAtom.id,
          x26 := spF + 0x370#64, x27 := spF + 0x210#64, x28 := a.cxPtr,
          x29 := rb0.sp - 0x60#64 }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h21 := hcsD.x21_eq)
        (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h26 := hcsD.x26_eq)
        (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
      sym_steps 4
      sym_call (liftWsMdpSymOk wsMdpWin_02b4 0x2b4
        (ptsTo_drop_future_dealloc m futPtr 32 pa sa hpl hrt hm))
      sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
      have hsimdF : SimdV10To15Eq rb0 rF :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdD) hcsF)
      sym_steps 2; sym_bind_regs rOut
      exit_ws4b_to ctx 0x300#64
      refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x2b0#64) 32 rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x2d0#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3ec#64) _ (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3fc#64) _ (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x40c#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x2b0#64) 32 4 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 12 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 28 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 44 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel)
        (hk rOut rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))
    sym_branch hcbz
    · exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rPre (CalleeSavedPreserved.refl rPre))
    · sym_steps 1; sym_step; sym_bind_regs rCallD
      refine reaches_blr_call (rb := rCallD) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          wsMdpWin_02b4.id 0x2b4).atomAddr wsMdpWin_02b4.id + 0x30#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
        hspF_al rfl (by dsimp [noopRetSpec]; omega)
        (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rD (CalleeSavedPreserved.trans (by
          exact {
            x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
            d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }) hcsD))
  | markKpk =>
    dsimp only [WsFutSite.winAtom, WsFutSite.winBase, WsFutSite.localOff,
      WsFutSite.dstOff, WsFutSite.vtAtom, WsFutSite.pollAtom] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_wsMdp wsMdpWin_0354 0x354 0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode hven1 => ?_
    have _ := hcode; have _ := hven1 wsMdpWin_0354.id 0x40
    sym_steps 9; sym_bind_regs rPre
    have hsimdPre : SimdV10To15Eq rb0 rPre := simdV10To15Eq_upd hsimd
    have hjoin : ∀ rD : MachineRegs, CalleeSavedPreserved rPre rD →
        Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            wsMdpWin_0354.id 0x354).atomAddr wsMdpWin_0354.id + 0x30#64)
          ((CodeAtomLoaded wsMdpWin_0354
              (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_0354.id 0x354) ∗ ctx) ∗
           regsOwn rD ∗ StackBelow spF rem ∗
           ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id) ∗
           ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 8#64) .discarded 32#64 ∗
           ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 16#64) .discarded 8#64 ∗
           ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 24#64) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.markKyberPreKeyUsedPollAtom.id) ∗
           ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
           ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
           ptsToUninit futPtr 32 ∗ m.Block futPtr 32 ∗
           ptsTo (spF + 0x2e0#64) .full
             (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
           ptsToU32 (spF + 0x300#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           ptsToU64 (spF + 0x3e0#64) .full (-2#64) ∗
           ptsToU32 (spF + 0x3e8#64) .full (word32OfBytesLE tail40 0) ∗
           ptsToU128 (spF + 0x3ec#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
           ptsToU128 (spF + 0x3fc#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
           ptsToU32 (spF + 0x40c#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           m.Heap pa sa ∗ Keep) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
      rw [regs_eq_of_fields rD
        { rD with
          sp := spF, x19 := a.futPtr, x21 := futPtr, x23 := -2#64,
          x24 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id,
          x26 := spF + 0x370#64, x27 := spF + 0x210#64, x28 := a.cxPtr,
          x29 := rb0.sp - 0x60#64 }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h21 := hcsD.x21_eq)
        (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h26 := hcsD.x26_eq)
        (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
      sym_steps 4
      sym_call (liftWsMdpSymOk wsMdpWin_0354 0x354
        (ptsTo_drop_future_dealloc m futPtr 32 pa sa hpl hrt hm))
      sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
      have hsimdF : SimdV10To15Eq rb0 rF :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdD) hcsF)
      sym_steps 2; sym_bind_regs rOut
      exit_ws4b_to ctx 0x3a0#64
      refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x2e0#64) 32 rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x300#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3ec#64) _ (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3fc#64) _ (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x40c#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x2e0#64) 32 4 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 12 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 28 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 44 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel)
        (hk rOut rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))
    sym_branch hcbz
    · exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rPre (CalleeSavedPreserved.refl rPre))
    · sym_steps 1; sym_step; sym_bind_regs rCallD
      refine reaches_blr_call (rb := rCallD) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          wsMdpWin_0354.id 0x354).atomAddr wsMdpWin_0354.id + 0x30#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
        hspF_al rfl (by dsimp [noopRetSpec]; omega)
        (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rD (CalleeSavedPreserved.trans (by
          exact {
            x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
            d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }) hcsD))
  | storeSess =>
    dsimp only [WsFutSite.winAtom, WsFutSite.winBase, WsFutSite.localOff,
      WsFutSite.dstOff, WsFutSite.vtAtom, WsFutSite.pollAtom] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0x4c hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode hven1 => ?_
    have _ := hcode; have _ := hven1 wsMdpWin_03c4.id 0x8c
    sym_steps 9; sym_bind_regs rPre
    have hsimdPre : SimdV10To15Eq rb0 rPre := simdV10To15Eq_upd hsimd
    have hjoin : ∀ rD : MachineRegs, CalleeSavedPreserved rPre rD →
        Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            wsMdpWin_03c4.id 0x3c4).atomAddr wsMdpWin_03c4.id + 0x7c#64)
          ((CodeAtomLoaded wsMdpWin_03c4
              (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_03c4.id 0x3c4) ∗ ctx) ∗
           regsOwn rD ∗ StackBelow spF rem ∗
           ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id) ∗
           ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
           ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
           ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 24#64) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.storeSessionPollAtom.id) ∗
           ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
           ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
           ptsToUninit futPtr 32 ∗ m.Block futPtr 32 ∗
           ptsTo (spF + 0x340#64) .full
             (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
           ptsToU32 (spF + 0x360#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           ptsToU64 (spF + 0x3e0#64) .full (-2#64) ∗
           ptsToU32 (spF + 0x3e8#64) .full (word32OfBytesLE tail40 0) ∗
           ptsToU128 (spF + 0x3ec#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
           ptsToU128 (spF + 0x3fc#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
           ptsToU32 (spF + 0x40c#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           m.Heap pa sa ∗ Keep) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
      rw [regs_eq_of_fields rD
        { rD with
          sp := spF, x19 := a.futPtr, x21 := futPtr, x23 := -2#64,
          x24 := pl.atomAddr storeSessionFutVtAtom.id,
          x26 := spF + 0x370#64, x27 := spF + 0x210#64, x28 := a.cxPtr,
          x29 := rb0.sp - 0x60#64 }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h21 := hcsD.x21_eq)
        (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h26 := hcsD.x26_eq)
        (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
      sym_steps 4
      sym_call (liftWsMdpSymOk wsMdpWin_03c4 0x3c4
        (ptsTo_drop_future_dealloc m futPtr 32 pa sa hpl hrt hm))
      sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
      have hsimdF : SimdV10To15Eq rb0 rF :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdD) hcsF)
      sym_steps 2; sym_bind_regs rOut
      exit_ws4b_to ctx 0x45c#64
      refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x340#64) 32 rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x360#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3ec#64) _ (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3fc#64) _ (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x40c#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x340#64) 32 4 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 12 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 28 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3e0#64) 44 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel)
        (hk rOut rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))
    sym_branch hcbz
    · exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rPre (CalleeSavedPreserved.refl rPre))
    · sym_steps 1; sym_step; sym_bind_regs rCallD
      refine reaches_blr_call (rb := rCallD) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          wsMdpWin_03c4.id 0x3c4).atomAddr wsMdpWin_03c4.id + 0x7c#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
        hspF_al rfl (by dsimp [noopRetSpec]; omega)
        (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rD (CalleeSavedPreserved.trans (by
          exact {
            x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
            d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }) hcsD))

/-! ## 4. Non-Empty `previous_sessions` Element Drop Loop (`+0x04a4 -> +0x0500`) -/

set_option maxHeartbeats 600000 in
private theorem ws_drop_prev_slice_at_4a4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 : MachineRegs} {spF prevPtr : BitVec 64} {rem pa sa : Nat}
    {w22 : BitVec 32} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspF_al : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8))
      (basePtr : BitVec 64) (r : MachineRegs) (Keep : SepProp),
      basePtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      (v :: vs).length < 2 ^ 63 →
      r.sp = spF → r.x19 = a.futPtr → r.x21 = prevPtr →
      r.x22.truncate 32 = w22 → r.x23 = BitVec.ofNat 64 (v :: vs).length →
      r.x24 = basePtr + 8#64 → r.x27 = spF + 0x210#64 →
      SimdV10To15Eq rb0 r →
      (∀ rOut : MachineRegs,
        rOut.sp = spF → rOut.x19 = a.futPtr → rOut.x21 = prevPtr →
        rOut.x22.truncate 32 = w22 → rOut.x27 = spF + 0x210#64 →
        SimdV10To15Eq rb0 rOut →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0500#64)
          (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
           ptsToUninit basePtr (24 * (v :: vs).length) ∗ m.Heap pa sa ∗ Keep) post) →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x04a4#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
         RustVecU8SliceOwn m.Block basePtr .full (v :: vs) ∗ m.Heap pa sa ∗ Keep) post := by
  intro vs
  induction vs with
  | nil =>
    intro v basePtr r Keep hbd _ hsp hx19 hx21 hx22 hx23 hx24 hx27 hsimd hk
    dsimp only [RustVecU8SliceOwn, RustVecU8Own]
    sym_open_inv as ⟨elCap, elBuf, _, hel_le, hel63, hel_ne, hel_bd⟩
    have hba8 : (basePtr + 8#64) + (-8#64) = basePtr := by bv_omega
    have hjoin498 : ∀ rJ : MachineRegs,
        rJ.sp = spF → rJ.x19 = a.futPtr → rJ.x21 = prevPtr →
        rJ.x22.truncate 32 = w22 → rJ.x23 = 1#64 →
        rJ.x24 = basePtr + 8#64 → rJ.x27 = spF + 0x210#64 →
        SimdV10To15Eq rb0 rJ →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0498#64)
          (ctx ∗ regsOwn rJ ∗ StackBelow spF rem ∗
           ptsToU64 basePtr .full (BitVec.ofNat 64 elCap) ∗
           ptsToU64 (basePtr + 8#64) .full elBuf ∗
           ptsToU64 (basePtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
           m.Heap pa sa ∗ Keep) post := by
      intro rJ j_sp j_19 j_21 j_22 j_23 j_24 j_27 j_simd
      refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0xd4 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] hcodeJ _ => ?_
      have _ := hcodeJ
      rw [regs_eq_of_fields rJ
        { rJ with
          sp := spF, x19 := a.futPtr, x21 := prevPtr, x22 := rJ.x22,
          x23 := 1#64, x24 := basePtr + 8#64, x27 := spF + 0x210#64 }
        (hsp := j_sp) (h19 := j_19) (h21 := j_21) (h23 := j_23)
        (h24 := j_24) (h27 := j_27)]
      sym_steps 3; sym_bind_regs rOut
      exit_ws4b_to ctx 0x0500#64
      refine reaches_forget_u64 basePtr _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (basePtr + 8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (basePtr + 16#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit basePtr 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit basePtr 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by simp only [List.length_singleton, Nat.mul_one]; sep_cancel)
        (hk rOut rfl rfl rfl j_22 rfl (simdV10To15Eq_upd j_simd))
    refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0xe0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode hven1 => ?_
    have _ := hcode; have _ := hven1 wsMdpWin_03c4.id 0xf0
    rw [regs_eq_of_fields r
      { r with
        sp := spF, x19 := a.futPtr, x21 := prevPtr, x22 := r.x22,
        x23 := 1#64, x24 := basePtr + 8#64, x27 := spF + 0x210#64 }
      (hsp := hsp) (h19 := hx19) (h21 := hx21) (h23 := hx23)
      (h24 := hx24) (h27 := hx27)]
    sym_steps 1; sym_branch hcapz
    · have hc0 : elCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcapz
      subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rZ
      exit_ws4b_to ctx 0x0498#64
      exact Reaches.mono_pre (by sep_cancel)
        (hjoin498 rZ rfl rfl rfl hx22 rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · have hc_ne : elCap ≠ 0 := fun h0 => by subst h0; simp at hcapz
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_ptsTo_len elBuf v.length rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit elBuf v.length (elCap - v.length) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show v.length + (elCap - v.length) = elCap by omega]
      sym_steps 2
      have hcap_nat : (BitVec.ofNat 64 elCap).toNat = elCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_call (liftWsMdpSymOk wsMdpWin_03c4 0x3c4
        (ptsTo_drop_future_dealloc m elBuf elCap pa sa hpl hrt hm))
      sym_bind_regs rDe; have hcsDe := ‹CalleeSavedPreserved _ _›
      have hsimdDe : SimdV10To15Eq rb0 rDe :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsDe)
      sym_steps 1; sym_bind_regs rNZ
      exit_ws4b_to ctx 0x0498#64
      exact Reaches.mono_pre (by sep_cancel)
        (hjoin498 rNZ rfl rfl rfl hx22 rfl rfl rfl (simdV10To15Eq_upd hsimdDe))
  | cons v' vs' ih =>
    intro v basePtr r Keep hbd hlen63 hsp hx19 hx21 hx22 hx23 hx24 hx27 hsimd hk
    rw [show RustVecU8SliceOwn m.Block basePtr .full (v :: v' :: vs') =
        (RustVecU8Own m.Block basePtr .full v ∗
         RustVecU8SliceOwn m.Block (basePtr + 24#64) .full (v' :: vs')) from rfl]
    dsimp only [RustVecU8Own]
    sym_open_inv as ⟨elCap, elBuf, _, hel_le, hel63, hel_ne, hel_bd⟩
    have hba8 : (basePtr + 8#64) + (-8#64) = basePtr := by bv_omega
    have hlen_sub : BitVec.ofNat 64 (v :: v' :: vs').length - 1#64 =
        BitVec.ofNat 64 (v' :: vs').length := by
      simp only [List.length_cons] at hlen63 ⊢
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hsub_ne : (BitVec.ofNat 64 (v :: v' :: vs').length - 1#64 == 0#64) = false := by
      rw [hlen_sub]; exact Bool.eq_false_iff.mpr fun h => by
        have := (ofNat64_eq_zero_iff (by simp at hlen63 ⊢; omega)).mp h
        simp at this
    have hjoin498 : ∀ rJ : MachineRegs,
        rJ.sp = spF → rJ.x19 = a.futPtr → rJ.x21 = prevPtr →
        rJ.x22.truncate 32 = w22 → rJ.x23 = BitVec.ofNat 64 (v :: v' :: vs').length →
        rJ.x24 = basePtr + 8#64 → rJ.x27 = spF + 0x210#64 →
        SimdV10To15Eq rb0 rJ →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0498#64)
          (ctx ∗ regsOwn rJ ∗ StackBelow spF rem ∗
           ptsToU64 basePtr .full (BitVec.ofNat 64 elCap) ∗
           ptsToU64 (basePtr + 8#64) .full elBuf ∗
           ptsToU64 (basePtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
           RustVecU8SliceOwn m.Block (basePtr + 24#64) .full (v' :: vs') ∗
           m.Heap pa sa ∗ Keep) post := by
      intro rJ j_sp j_19 j_21 j_22 j_23 j_24 j_27 j_simd
      refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0xd4 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] hcodeJ _ => ?_
      have _ := hcodeJ
      rw [regs_eq_of_fields rJ
        { rJ with
          sp := spF, x19 := a.futPtr, x21 := prevPtr, x22 := rJ.x22,
          x23 := BitVec.ofNat 64 (v :: v' :: vs').length,
          x24 := basePtr + 8#64, x27 := spF + 0x210#64 }
        (hsp := j_sp) (h19 := j_19) (h21 := j_21) (h23 := j_23)
        (h24 := j_24) (h27 := j_27)]
      sym_steps 2; sym_branch heqz
      · exfalso
        have h1 := congrArg BitVec.toNat (beq_iff_eq.mp heqz)
        simp only [BitVec.toNat_ofNat, List.length_cons] at h1 hlen63
        omega
      · sym_bind_regs rNext
        exit_ws4b_to ctx 0x04a4#64
        refine reaches_forget_u64 basePtr _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (basePtr + 8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (basePtr + 16#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit basePtr 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit basePtr 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        have hbd' : (basePtr + 24#64).toNat + 24 * (v' :: vs').length ≤ 2 ^ 64 := by
          simp only [List.length_cons] at hbd ⊢; bv_omega
        refine Reaches.mono_pre (by sep_cancel)
          (ih v' (basePtr + 24#64) rNext (ptsToUninit basePtr 24 ∗ Keep)
            hbd' (by simp at hlen63 ⊢; omega)
            rfl rfl rfl j_22
            (by dsimp only [rNext]; exact hlen_sub)
            (by dsimp only [rNext]; bv_omega) rfl
            (simdV10To15Eq_upd j_simd)
            (fun rOut o_sp o_19 o_21 o_22 o_27 o_simd => ?_))
        refine reaches_merge_uninit basePtr 24 (24 * (v' :: vs').length)
          (by simp only [List.length_cons] at hbd ⊢; omega)
          (by sep_frame; exact Entails.rfl) ?_
        have hlen_m : 24 + 24 * (v' :: vs').length = 24 * (v :: v' :: vs').length := by
          simp only [List.length_cons]; omega
        rw [hlen_m]
        exact Reaches.mono_pre (by sep_cancel) (hk rOut o_sp o_19 o_21 o_22 o_27 o_simd)
    refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0xe0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode hven1 => ?_
    have _ := hcode; have _ := hven1 wsMdpWin_03c4.id 0xf0
    rw [regs_eq_of_fields r
      { r with
        sp := spF, x19 := a.futPtr, x21 := prevPtr, x22 := r.x22,
        x23 := BitVec.ofNat 64 (v :: v' :: vs').length,
        x24 := basePtr + 8#64, x27 := spF + 0x210#64 }
      (hsp := hsp) (h19 := hx19) (h21 := hx21) (h23 := hx23)
      (h24 := hx24) (h27 := hx27)]
    sym_steps 1; sym_branch hcapz
    · have hc0 : elCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcapz
      subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rZ
      exit_ws4b_to ctx 0x0498#64
      exact Reaches.mono_pre (by sep_cancel)
        (hjoin498 rZ rfl rfl rfl hx22 rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · have hc_ne : elCap ≠ 0 := fun h0 => by subst h0; simp at hcapz
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_ptsTo_len elBuf v.length rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit elBuf v.length (elCap - v.length) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show v.length + (elCap - v.length) = elCap by omega]
      sym_steps 2
      have hcap_nat : (BitVec.ofNat 64 elCap).toNat = elCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_call (liftWsMdpSymOk wsMdpWin_03c4 0x3c4
        (ptsTo_drop_future_dealloc m elBuf elCap pa sa hpl hrt hm))
      sym_bind_regs rDe; have hcsDe := ‹CalleeSavedPreserved _ _›
      have hsimdDe : SimdV10To15Eq rb0 rDe :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsDe)
      sym_steps 1; sym_bind_regs rNZ
      exit_ws4b_to ctx 0x0498#64
      exact Reaches.mono_pre (by sep_cancel)
        (hjoin498 rNZ rfl rfl rfl hx22 rfl rfl rfl (simdV10To15Eq_upd hsimdDe))

/-! ## 5. Main Stage B Commit Theorem (`+0x0060 -> rb0.x30`) -/

set_option maxHeartbeats 1200000 in
theorem ws_stageb_commit_0060 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rD : MachineRegs} {rem paD saD : Nat} {saveFut opkWord : BitVec 64}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chKpkOt chKpkLr chSess : DirChanges}
    {chOt' chLr' : DirChanges} {serBs : List (BitVec 8)}
    {prevAfter : List (List (BitVec 8))} {oldSd' : ProtoSessionData}
    {pt : List (BitVec 8)} {Out : SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hopk32 : opkWord.truncate 32 = 0#32)
    (hprev_pos : 1 ≤ prevAfter.length)
    (hrn_len : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hch_ot : chKpkOt.length ≤ 64)
    (hch_lr : chKpkLr.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_some : ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hmk_ok : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId
      pm.baseKey = (true, chOt', chLr'))
    (hser_bnd : sops.sessSerBounded prevAfter (some oldSd'))
    (hser_ok : sops.sessEnc prevAfter (some oldSd') = some serBs)
    (hpaD : 2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys +
      sops.sessPollPhys ≤ paD)
    (hsaD : 2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots +
      sops.sessPollSlots ≤ saD)
    (hspD : rD.sp = rb0.sp - 0xce0#64) (hx0 : rD.x0 = saveFut)
    (hx1 : rD.x1 = pl.atomAddr saveIdentityFutVtAtom.id)
    (hx19 : rD.x19 = a.futPtr)
    (hx26 : rD.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx27 : rD.x27 = (rb0.sp - 0xce0#64) + 0x210#64)
    (hx28 : rD.x28 = a.cxPtr)
    (hx29 : rD.x29 = rb0.sp - 0x60#64) (hsimdD : SimdV10To15Eq rb0 rD)
    (hwand : ∀ paE saE,
      paD - 2 * mallocPhysCost 32 - sops.pollPhys - sops.keyPollPhys -
        sops.sessPollPhys ≤ paE →
      saD - 2 * mallocSlotsCost 32 - sops.pollSlots - sops.keyPollSlots -
        sops.sessPollSlots ≤ saE →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
         (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
         (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paE saE ∗ Keep) ⊢ Out) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0060#64)
      (ctx ∗ regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prevAfter (some oldSd') ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
       RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
       ptsToU64 (a.futPtr + 0x298#64) .full opkWord ∗
       ptsToU64 (a.futPtr + 0x2a0#64) .full (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
       ptsToU32 (a.futPtr + 0x2a8#64) .full pm.signedPreKeyId ∗
       ptsToUninit (a.futPtr + 0x2ac#64) 0x1c ∗
       ptsToU64 (a.futPtr + 0x2c8#64) .full saveFut ∗
       ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
       BoxedFuture32Ptr3Own m.Block saveFut a.identityStorePtr a.remoteAddrPtr
         (a.ctPtr + 0xc8#64) 0#8 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0xd0 ∗ ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paD saD ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 3296) ∗ Out) := by
  dsimp only; set spF := rb0.sp - 0xce0#64
  have hrtPl : RuntimePlacement pl := hpl.runtime
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hfut_al : a.futPtr.toNat % 16 = 0 := ha.2.2.2.2.1
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_48 : (spF + 0x3e0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hf8_al : (a.futPtr + 0xf8#64).toNat % 8 = 0 := by bv_omega
  have hf8_nz : a.futPtr + 0xf8#64 ≠ 0#64 := by bv_omega
  -- Split [spF + 0xd8..0xc70] (`0xb98`) into the fixed commit + epilogue scratch slots
  have hsp_sp : ptsToUninit (spF + 0xd8#64) 0xb98 =
      (ptsToUninit (spF + 0xd8#64) 0x1d8 ∗ ptsToUninit (spF + 0x2b0#64) 36 ∗
       ptsToUninit (spF + 0x2d4#64) 12 ∗ ptsToUninit (spF + 0x2e0#64) 36 ∗
       ptsToUninit (spF + 0x304#64) 0x3c ∗ ptsToUninit (spF + 0x340#64) 36 ∗
       ptsToUninit (spF + 0x364#64) 12 ∗ ptsToUninit (spF + 0x370#64) 16 ∗
       ptsToUninit (spF + 0x380#64) 4 ∗ ptsToUninit (spF + 0x384#64) 12 ∗
       ptsToUninit (spF + 0x390#64) 4 ∗ ptsToUninit (spF + 0x394#64) 0x4c ∗
       ptsToUninit (spF + 0x3e0#64) 48 ∗ ptsToUninit (spF + 0x410#64) 0x860) := by
    rw [split_uninit (spF + 0xd8#64) 0x1d8 0x9c0 0xb98,
      show (spF + 0xd8#64) + 0x1d8#64 = spF + 0x2b0#64 by bv_omega,
      split_uninit (spF + 0x2b0#64) 36 0x99c 0x9c0,
      show (spF + 0x2b0#64) + 36#64 = spF + 0x2d4#64 by bv_omega,
      split_uninit (spF + 0x2d4#64) 12 0x990 0x99c,
      show (spF + 0x2d4#64) + 12#64 = spF + 0x2e0#64 by bv_omega,
      split_uninit (spF + 0x2e0#64) 36 0x96c 0x990,
      show (spF + 0x2e0#64) + 36#64 = spF + 0x304#64 by bv_omega,
      split_uninit (spF + 0x304#64) 0x3c 0x930 0x96c,
      show (spF + 0x304#64) + 0x3c#64 = spF + 0x340#64 by bv_omega,
      split_uninit (spF + 0x340#64) 36 0x90c 0x930,
      show (spF + 0x340#64) + 36#64 = spF + 0x364#64 by bv_omega,
      split_uninit (spF + 0x364#64) 12 0x900 0x90c,
      show (spF + 0x364#64) + 12#64 = spF + 0x370#64 by bv_omega,
      split_uninit (spF + 0x370#64) 16 0x8f0 0x900,
      show (spF + 0x370#64) + 16#64 = spF + 0x380#64 by bv_omega,
      split_uninit (spF + 0x380#64) 4 0x8ec 0x8f0,
      show (spF + 0x380#64) + 4#64 = spF + 0x384#64 by bv_omega,
      split_uninit (spF + 0x384#64) 12 0x8e0 0x8ec,
      show (spF + 0x384#64) + 12#64 = spF + 0x390#64 by bv_omega,
      split_uninit (spF + 0x390#64) 4 0x8dc 0x8e0,
      show (spF + 0x390#64) + 4#64 = spF + 0x394#64 by bv_omega,
      split_uninit (spF + 0x394#64) 0x4c 0x890 0x8dc,
      show (spF + 0x394#64) + 0x4c#64 = spF + 0x3e0#64 by bv_omega,
      split_uninit (spF + 0x3e0#64) 48 0x860 0x890,
      show (spF + 0x3e0#64) + 48#64 = spF + 0x410#64 by bv_omega]
  have h2ac_sp : ptsToUninit (a.futPtr + 0x2ac#64) 0x1c =
      (ptsToUninit (a.futPtr + 0x2ac#64) 16 ∗ ptsToUninit (a.futPtr + 0x2bc#64) 4 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7) := by
    rw [split_uninit (a.futPtr + 0x2ac#64) 16 12 0x1c,
      show (a.futPtr + 0x2ac#64) + 16#64 = a.futPtr + 0x2bc#64 by bv_omega,
      split_uninit (a.futPtr + 0x2bc#64) 4 8 12,
      show (a.futPtr + 0x2bc#64) + 4#64 = a.futPtr + 0x2c0#64 by bv_omega,
      split_uninit (a.futPtr + 0x2c0#64) 1 7 8,
      show (a.futPtr + 0x2c0#64) + 1#64 = a.futPtr + 0x2c1#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_sp]; sep_rw [Entails.of_eq h2ac_sp]
  -- 1. Poll save_identity at 0x0060 -> 0x02b4
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct248, hpad7Pm⟩
  have href_in : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrem32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt hs.vt_save_identity (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_0060 0x60 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rD
    { rD with
      sp := spF, x0 := saveFut, x1 := pl.atomAddr saveIdentityFutVtAtom.id,
      x19 := a.futPtr, x26 := spF + 0x370#64, x27 := spF + 0x210#64,
      x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hspD) (h0 := hx0) (h1 := hx1) (h19 := hx19)
    (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd hsimdD
  refine reaches_blr_call (rb := rPollS) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_0060.id 0x60).atomAddr wsMdpWin_0060.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_save_identity_ok (spF + 0x3e0#64) saveFut a.identityStorePtr
        a.remoteAddrPtr (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers
        rName rDev pm.identityKey paD saD))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_48, hid_80, hrn_len, hch_peers,
          hv_peers, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec, CliAddressRef]
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1, _⟩
  rcases hpeer_some with ⟨peerOpt, hpeer_eq⟩
  rw [hpeer_eq]; dsimp only [PollReadyBoolResultOwn]
  sym_open_inv as ⟨tail39, _, hl39⟩
  let replaced := match peerOpt with | some known => known != pm.identityKey | none => false
  let bs40S : List (BitVec 8) := (if replaced then 1#8 else 0#8) :: tail39
  have hbs40S : bs40S.length = 40 := by simp [bs40S, hl39]
  have hjoin40S : (ptsToU8 ((spF + 0x3e0#64) + 8#64) .full (if replaced then 1#8 else 0#8) ∗
      ptsTo ((spF + 0x3e0#64) + 9#64) .full tail39) =
      ptsTo (spF + 0x3e8#64) .full bs40S := by
    dsimp only [ptsToU8, bs40S]
    have h := ptsTo_append (addr := spF + 0x3e8#64) (dq := .full)
      (bs1 := [if replaced then 1#8 else 0#8]) (bs2 := tail39) (by simp [hl39])
    rw [List.singleton_append,
      show BitVec.ofNat 64 ([if replaced then 1#8 else 0#8] : List (BitVec 8)).length = 1#64 from rfl] at h
    rw [show (spF + 0x3e0#64) + 8#64 = spF + 0x3e8#64 by bv_omega,
      show (spF + 0x3e0#64) + 9#64 = (spF + 0x3e8#64) + 1#64 by bv_omega]
    exact h.symm
  dsimp only [replaced] at hjoin40S; sep_rw [hjoin40S]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block saveFut a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  rw [regs_eq_of_fields rS2
    { rS2 with
      sp := spF, x19 := a.futPtr, x26 := spF + 0x370#64,
      x27 := spF + 0x210#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h26 := hcsS2.x26_eq)
    (h27 := hcsS2.x27_eq) (h28 := hcsS2.x28_eq) (h29 := hcsS2.x29_eq)]
  dsimp only [resultOkNeg2Word]; sym_steps 3; sym_bind_regs r02b4
  exit_ws4b_to ctx 0x02b4#64
  -- 2. Drop save_identity future (0x02b4 -> 0x0300)
  refine Reaches.mono_pre
    (by dsimp only [WsFutSite.dstOff, WsFutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (ws_fut_drop_ok .saveId m a hs (r := r02b4) (rem := rem) hrtPl hven hctx hrt hm
      hfut_lt hsp_lt hspF_al (by omega) hbs40S rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdS2)
      (fun r0300 f_sp f_19 _ f_26 f_27 f_28 f_29 f_simd => ?_))
  dsimp only [WsFutSite.winBase, WsFutSite.localOff, WsFutSite.dstOff] at *
  -- 3. Check opkWord.truncate 32 = 0 ≠ 2, copy 20B PreKeyOffsets, call mark_kyber_pre_key_used -> 0x0168
  let kyberWord : BitVec 64 := 1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)
  have hopk_sp := ptsToU64_eq_pair32 (a.futPtr + 0x298#64) opkWord
  rw [hopk32] at hopk_sp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_sp
  sep_rw [Entails.of_eq hopk_sp]
  dsimp only [MdpArgsBlock]
  have hkpk_pair := ptsToU64_pair_eq (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr
    (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkpk_pair ⊢
  sep_rw [Entails.of_eq hkpk_pair]
  refine reaches_pers_extract (vt_slot_mark_kpk_of_vt hvt) (hk := ?_)
  refine reaches_with_wsMdp wsMdpWin_02b4 0x2b4 0x4c hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 _ => ?_
  have _ := hcode1
  rw [regs_eq_of_fields r0300
    { r0300 with
      sp := spF, x19 := a.futPtr, x26 := spF + 0x370#64,
      x27 := spF + 0x210#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := f_sp) (h19 := f_19) (h26 := f_26) (h27 := f_27) (h28 := f_28) (h29 := f_29)]
  sym_steps 3
  -- Rejoin [a.futPtr + 0x298..0x2a8] into 16B for `314: ldr q0, [x8]`
  sep_rw [Entails.of_eq hopk_sp.symm]
  have h298_join := ptsToU64_pair_eq (a.futPtr + 0x298#64) opkWord kyberWord
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h298_join
  sep_rw [Entails.of_eq h298_join]
  sym_steps 5
  -- Split [a.futPtr + 0x2ac..0x2bc] into 4 u32s: 0#32, opkHi, 1#32, kp.preKeyId
  have h2ac_4 := ptsTo_u128_append_eq_u32_4 (a.futPtr + 0x2ac#64) opkWord kyberWord
  rw [hopk32, kyberWord_lo32, kyberWord_hi32] at h2ac_4
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2ac_4
  sep_rw [Entails.of_eq h2ac_4]
  sym_steps 9; sym_step; sym_bind_regs rCallK
  have hsimdCK : SimdV10To15Eq rb0 rCallK := simdV10To15Eq_upd f_simd
  refine reaches_blr_call (rb := rCallK) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_02b4.id 0x2b4).atomAddr wsMdpWin_02b4.id + 0x94#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.mark_kpk_ok a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64)
        kp.preKeyId pm.signedPreKeyId pa1 sa1))
    hspF_al rfl (by dsimp [markKyberPreKeyUsedSpec]; omega)
    (by dsimp only [markKyberPreKeyUsedSpec]
        rw [pure_eq_emp ⟨rfl, by dsimp only [rCallK]; simp,
          by dsimp only [rCallK]; simp, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK1 hcsK1 => ?_
  dsimp only [markKyberPreKeyUsedSpec]; sym_open_inv as ⟨hvt_k1⟩
  have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdCK hcsK1
  rw [regs_eq_of_fields rK1
    { rK1 with
      sp := spF, x1 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id,
      x19 := a.futPtr, x26 := spF + 0x370#64, x27 := spF + 0x210#64,
      x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK1.sp_eq) (h1 := hvt_k1) (h19 := hcsK1.x19_eq)
    (h26 := hcsK1.x26_eq) (h27 := hcsK1.x27_eq) (h28 := hcsK1.x28_eq)
    (h29 := hcsK1.x29_eq)]
  sym_steps 3; sym_bind_regs r0168
  exit_ws4b_to ctx 0x0168#64
  sep_rw [Entails.of_eq hkpk_pair.symm]
  -- 4. Poll mark_kyber_pre_key_used at 0x0168 -> 0x0354
  refine reaches_with_fut_vt hs.vt_mark_kpk (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_0168 0x168 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 _ => ?_
  have _ := hcode2
  sym_steps 3; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdK1)
  refine reaches_blr_call (rb := rPollK) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_0168.id 0x168).atomAddr wsMdpWin_0168.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_mark_kpk_ok (spF + 0x3e0#64) rK1.x0 a.kyberPreKeyStorePtr
        (a.ctPtr + 0xa8#64) kp.preKeyId pm.signedPreKeyId dqCt dqFs entries
        chKpkOt chKpkLr pm.baseKey (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [markKyberPreKeyUsedPollSpec]; omega)
    (by dsimp only [markKyberPreKeyUsedPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_48, hkpk_80, hch_ot, hch_lr,
          hv_ot, hv_lr, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK2 hcsK2 => ?_
  dsimp only [markKyberPreKeyUsedPollSpec]; rw [hmk_ok]; dsimp only
  dsimp only [PollReadyUnitResultOwn, resultOkNeg2Word]; simp only [↓reduceIte]
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2, tail40K, _, ht40K⟩
  rw [show (spF + 0x3e0#64) + 8#64 = spF + 0x3e8#64 by bv_omega]
  have hpm_repack :
      (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
       ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
       ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    exact pure_sepConj_intro_left ⟨hct248, hpad7Pm⟩ Entails.rfl
  refine reaches_apply_sub hpm_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32MarkKyber_to_raw m.Block rK1.x0 a.kyberPreKeyStorePtr
      (a.ctPtr + 0xa8#64) kp.preKeyId pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
  rw [regs_eq_of_fields rK2
    { rK2 with
      sp := spF, x19 := a.futPtr, x26 := spF + 0x370#64,
      x27 := spF + 0x210#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h26 := hcsK2.x26_eq)
    (h27 := hcsK2.x27_eq) (h28 := hcsK2.x28_eq) (h29 := hcsK2.x29_eq)]
  sym_steps 3; sym_bind_regs r0354
  exit_ws4b_to ctx 0x0354#64
  -- 5. Drop mark_kyber_used future (0x0354 -> 0x03a0), then tbz w8, #0, 0x3c4 (no OPK!)
  refine Reaches.mono_pre
    (by dsimp only [WsFutSite.dstOff, WsFutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (ws_fut_drop_ok .markKpk m a hs (r := r0354) (rem := rem) hrtPl hven hctx hrt hm
      hfut_lt hsp_lt hspF_al (by omega) ht40K rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdK2)
      (fun r03a0 k_sp k_19 _ k_26 k_27 k_28 k_29 k_simd => ?_))
  dsimp only [WsFutSite.winBase, WsFutSite.localOff, WsFutSite.dstOff] at *
  refine reaches_with_wsMdp wsMdpWin_0354 0x354 0x4c hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3a _ => ?_
  have _ := hcode3a
  rw [regs_eq_of_fields r03a0
    { r03a0 with
      sp := spF, x19 := a.futPtr, x26 := spF + 0x370#64,
      x27 := spF + 0x210#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := k_sp) (h19 := k_19) (h26 := k_26) (h27 := k_27) (h28 := k_28) (h29 := k_29)]
  sym_steps 2; sym_bind_regs r03c4
  exit_ws4b_to ctx 0x03c4#64
  -- 6. Call & poll store_session (0x03c4 -> 0x0410)
  have hsess_pair := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr
    (pl.atomAddr sessionStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsess_pair ⊢
  sep_rw [Entails.of_eq hsess_pair]
  refine reaches_pers_extract (vt_slot_store_session_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_store_session (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 _ => ?_
  have _ := hcode3
  sym_steps 4; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd (simdV10To15Eq_upd k_simd)
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_03c4.id 0x3c4).atomAddr wsMdpWin_03c4.id + 0x14#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa2 sa2))
    hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with
      sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id,
      x19 := a.futPtr, x26 := spF + 0x370#64, x27 := spF + 0x210#64,
      x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq)
    (h26 := hcsT1.x26_eq) (h27 := hcsT1.x27_eq) (h28 := hcsT1.x28_eq)
    (h29 := hcsT1.x29_eq)]
  sym_steps 5; sym_step; sym_bind_regs rPollT
  have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd hsimdT1
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rPollT) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_03c4.id 0x3c4).atomAddr wsMdpWin_03c4.id + 0x2c#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_store_session_ok (spF + 0x3e0#64) rT1.x0 a.sessionStorePtr
        a.remoteAddrPtr (a.futPtr + 0xe0#64) dqR .full chSess rName rDev prevAfter (some oldSd')
        (pa2 - mallocPhysCost 32) (sa2 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_48, hrn_len, hch_sess, hser_bnd,
          by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [storeSessionPollSpec, CliAddressRef]; rw [hser_ok]; dsimp only
  dsimp only [PollReadyUnitResultOwn, resultOkNeg2Word]; simp only [↓reduceIte]
  sym_open_inv as ⟨pa3, sa3, hpa3, hsa3, tail40T, _, ht40T⟩
  rw [show (spF + 0x3e0#64) + 8#64 = spF + 0x3e8#64 by bv_omega]
  have hadr_repack : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
      ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7R)
    exact pure_sepConj_intro_left ⟨hrem32, hl7R⟩ Entails.rfl
  refine reaches_apply_sub hadr_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rT1.x0 a.sessionStorePtr a.remoteAddrPtr
      (a.futPtr + 0xe0#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
  rw [regs_eq_of_fields rT2
    { rT2 with
      sp := spF, x19 := a.futPtr, x26 := spF + 0x370#64,
      x27 := spF + 0x210#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h26 := hcsT2.x26_eq)
    (h27 := hcsT2.x27_eq) (h28 := hcsT2.x28_eq) (h29 := hcsT2.x29_eq)]
  sym_steps 3; sym_bind_regs r0410
  exit_ws4b_to ctx 0x0410#64
  sep_rw [Entails.of_eq hsess_pair.symm]
  -- 7. Drop store_session future (0x0410 -> 0x045c)
  refine Reaches.mono_pre
    (by dsimp only [WsFutSite.dstOff, WsFutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (ws_fut_drop_ok .storeSess m a hs (r := r0410) (rem := rem) hrtPl hven hctx hrt hm
      hfut_lt hsp_lt hspF_al (by omega) ht40T rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdT2)
      (fun r045c t_sp t_19 _ t_26 t_27 t_28 t_29 t_simd => ?_))
  dsimp only [WsFutSite.winBase, WsFutSite.localOff, WsFutSite.dstOff] at *
  -- 8. Copy pt to stack, drop SessionStructure, drop prevAfter slice, dealloc prevPtr, exit 0x33bc
  sep_rw [reloc_vecU8 m.Block .full pt (a.futPtr + 0x280#64) (a.pollSretPtr + 8#64) (by bv_omega)]
  sym_open_inv as ⟨vecBs24, hvec24⟩
  sep_rw [split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv as ⟨_⟩
  sep_rw [sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) oldSd']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  dsimp only [RustVecVecU8Own]
  sym_open_inv as ⟨prevCap, prevPtr, _, hprev_le, hprevCap63, hprev24_63,
    hprev_ne, hprev_al, hprev_bnd⟩
  have hprevCap_ne : prevCap ≠ 0 := by omega
  simp only [hprevCap_ne, ↓reduceIte]
  have hprev_pair := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevPtr
    (BitVec.ofNat 64 prevAfter.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hprev_pair ⊢
  sep_rw [Entails.of_eq hprev_pair]
  refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0x98 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode4 hven4 => ?_
  have _ := hcode4; have _ := hven4 wsMdpWin_03c4.id 0xc0
  rw [regs_eq_of_fields r045c
    { r045c with
      sp := spF, x19 := a.futPtr, x26 := spF + 0x370#64,
      x27 := spF + 0x210#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := t_sp) (h19 := t_19) (h26 := t_26) (h27 := t_27) (h28 := t_28) (h29 := t_29)]
  sym_steps 9; sym_branch hcmn_ss
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hss63) hcmn_ss)
  · have hrestore_ss :
        (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
         ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full oldSd')) ⊢
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full oldSd' := by
      rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hrestore_ss (by sep_frame; exact Entails.rfl) ?_
    have hdrop_rem : m.freeStackNeed ≤ rem := by omega
    sym_call (liftWsMdpAtomOk wsMdpWin_03c4 0x3c4 (by decide)
      (ws_drop_glue_session_structure_ok m (a.futPtr + 0xf8#64) oldSd' pa3 sa3
        hpl hctx hrt hm))
    sym_bind_regs rDrop; have hcsDrop := ‹CalleeSavedPreserved _ _›
    have hsimdDrop : SimdV10To15Eq rb0 rDrop :=
      simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd t_simd) hcsDrop)
    have hw22_drop : rDrop.x22.truncate 32 = word32OfBytesLE vecBs24 0 := by
      dsimp only [rDrop]; simp
    sym_steps 1; sym_branch hplen_z
    · exfalso
      have h0 := (ofNat64_eq_zero_iff (by omega)).mp hplen_z; omega
    · sym_steps 2; sym_bind_regs r04a4
      exit_ws4b_to ctx 0x04a4#64
      -- Drop every element of prevAfter (`prevAfter = pv :: pvs`)
      cases hpa_eq : prevAfter with
      | nil => simp [hpa_eq] at hprev_pos
      | cons pv pvs =>
        rw [hpa_eq] at hprev_le
        have hlen_lt : (pv :: pvs).length < 2 ^ 63 := by omega
        have hbd_sl : prevPtr.toNat + 24 * (pv :: pvs).length ≤ 2 ^ 64 := by omega
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (ws_drop_prev_slice_at_4a4 m a (rb0 := rb0) (spF := spF) (prevPtr := prevPtr)
            (rem := rem) (pa := pa3) (sa := sa3) (w22 := word32OfBytesLE vecBs24 0)
            hrtPl hven hctx hrt hm hspF_al hdrop_rem pvs pv prevPtr r04a4 _
            hbd_sl hlen_lt rfl rfl rfl hw22_drop
            (by dsimp only [r04a4]; rw [hpa_eq]) rfl rfl
            (simdV10To15Eq_upd hsimdDrop)
            (fun r0500 d_sp d_19 d_21 d_22 d_27 d_simd => ?_))
        -- Merge dropped elements + tail capacity into ptsToUninit prevPtr (24 * prevCap)
        refine reaches_merge_uninit prevPtr (24 * (pv :: pvs).length)
          (24 * (prevCap - (pv :: pvs).length)) (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        rw [show 24 * (pv :: pvs).length + 24 * (prevCap - (pv :: pvs).length) = 24 * prevCap by omega]
        -- 9. wsMdpWin_0500: dealloc(prevPtr, 24 * prevCap, 8) -> 0x33bc
        refine reaches_with_wsMdp wsMdpWin_0500 0x500 0 hven hctx (by decide) rfl
          (by sep_frame; exact Entails.rfl) fun [_] hcode5 hven5 => ?_
        have _ := hcode5; have _ := hven5 wsMdpWin_0500.id 0x18
        rw [regs_eq_of_fields r0500
          { r0500 with
            sp := spF, x19 := a.futPtr, x21 := prevPtr, x22 := r0500.x22,
            x27 := spF + 0x210#64 }
          (hsp := d_sp) (h19 := d_19) (h21 := d_21) (h27 := d_27)]
        sym_steps 1; sym_branch hcapz5
        · exfalso; exact hprevCap_ne ((ofNat64_eq_zero_iff (by omega)).mp hcapz5)
        · sym_steps 4
          have hsz24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) =
              BitVec.ofNat 64 (24 * prevCap) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            omega
          have hsz24_p : (BitVec.ofNat 64 (24 * prevCap)).toNat = 24 * prevCap := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          sym_call (liftWsMdpSymOk wsMdpWin_0500 0x500
            (ptsTo_drop_future_dealloc m prevPtr (24 * prevCap) pa3 sa3 hrtPl hrt hm))
          sym_bind_regs rFv; have hcsFv := ‹CalleeSavedPreserved _ _›
          have hsimdFv : SimdV10To15Eq rb0 rFv :=
            simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd d_simd) hcsFv)
          sym_steps 2; sym_bind_regs r33bc
          exit_ws4b_to ctx 0x33bc#64
          -- Materialize 12B + 4B tail padding at spF + 0x384..0x394 for PollReadyVecResultOwn
          refine reaches_materialize_uninit (spF + 0x384#64) 12 (by sep_frame; exact Entails.rfl)
            fun t12 ht12 => ?_
          refine reaches_materialize_uninit (spF + 0x390#64) 4 (by sep_frame; exact Entails.rfl)
            fun t4 ht4 => ?_
          let tail16 : List (BitVec 8) := t12 ++ t4
          let tail40 : List (BitVec 8) := vecBs24 ++ tail16
          have ht16 : tail16.length = 16 := by simp [tail16, ht12, ht4]
          have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
          have hw0_eq : word32OfBytesLE vecBs24 0 = word32OfBytesLE tail40 0 := by
            have e1 : leBytes32 (word32OfBytesLE vecBs24 0) = vecBs24.take 4 := by
              rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
            have e2 : leBytes32 (word32OfBytesLE tail40 0) = tail40.take 4 := by
              rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
            have et : vecBs24.take 4 = tail40.take 4 := by
              dsimp only [tail40]; rw [List.take_append_of_le_length (by omega)]
            simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
              congrArg (fun l => word32OfBytesLE l 0) (e1.trans (et.trans e2.symm))
          have h370_32 :
              (ptsTo (spF + 0x370#64) .full (leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0)) ∗
               ptsTo (spF + 0x380#64) .full (leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0)) ∗
               ptsTo (spF + 0x384#64) .full t12 ∗ ptsTo (spF + 0x390#64) .full t4) =
              (ptsTo (spF + 0x370#64) .full
                 (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
                  leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
               ptsToU32 (spF + 0x390#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
            have h4_eq : leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0) =
                leBytes128 (word128OfBytesLE (tail40.drop 4) 0) := by
              rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hvec24]),
                AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ht40]),
                List.drop_zero, List.drop_zero]
              dsimp only [tail40]
              rw [List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by simp [hvec24])]
            have h20_eq : leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0) ++ t12 =
                leBytes128 (word128OfBytesLE (tail40.drop 20) 0) := by
              rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hvec24]),
                AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ht40]),
                List.drop_zero, List.drop_zero]
              dsimp only [tail40, tail16]
              rw [List.drop_append_of_le_length (by omega),
                List.take_of_length_le (by simp [hvec24]),
                List.take_append, List.take_of_length_le (by simp [hvec24]),
                show (vecBs24.drop 20).length = 4 by simp [hvec24],
                show 16 - 4 = 12 from rfl, List.take_append_of_le_length (by omega),
                List.take_of_length_le (by omega)]
            have h36_eq : t4 = leBytes32 (word32OfBytesLE (tail40.drop 36) 0) := by
              rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [ht40]), List.drop_zero]
              dsimp only [tail40, tail16]
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                show 36 - vecBs24.length - t12.length = 0 by omega, List.drop_zero,
                List.take_of_length_le (by omega)]
            dsimp only [ptsToU32]
            rw [← h36_eq, ← h4_eq, ← h20_eq]
            have ha1 := ptsTo_append (addr := spF + 0x370#64) (dq := .full)
              (bs1 := leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0))
              (bs2 := leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0) ++ t12)
              (by simp [ht12])
            have ha2 := ptsTo_append (addr := spF + 0x380#64) (dq := .full)
              (bs1 := leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0)) (bs2 := t12)
              (by simp [ht12])
            simp only [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes32_length,
              BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
            rw [ha1, ha2]; simp only [sepConj_assoc]
          sep_rw [Entails.of_eq h370_32]
          have hwand_poll :
              (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
                RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ⊢
              ((ptsToU64 a.pollSretPtr .full (-2#64) ∗
                ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
                PollReadyVecResultOwn m.Block a.pollSretPtr (some pt)) := by
            refine AtomSep.sepImp_intro ?_
            have hsp40 := ptsTo_append (addr := a.pollSretPtr + 8#64) (dq := .full)
              (bs1 := vecBs24) (bs2 := tail16) (by simp [hvec24, ht16])
            rw [hvec24, show (a.pollSretPtr + 8#64) + BitVec.ofNat 64 24 = a.pollSretPtr + 32#64 by bv_omega] at hsp40
            dsimp only [tail40]; rw [hsp40]
            unfold PollReadyVecResultOwn
            refine Entails.trans ?_ (sepExists_intro _ tail16)
            rw [pure_eq_emp ⟨hsret_48, ht16⟩, emp_sepConj]
            dsimp only [resultOkNeg2Word]
            refine Entails.trans (by sep_perm : _ ⊢
              ((ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗
                (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
                 RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ∗
               ptsToU64 a.pollSretPtr .full (-2#64) ∗
               ptsTo (a.pollSretPtr + 32#64) .full tail16)) ?_
            refine Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _)) (by sep_perm)
          refine reaches_apply_sub hwand_poll (by sep_frame; exact Entails.rfl) ?_
          -- Forget dead futPtr fields and merge into [0..0x2c0), [0x2c0..0x2c1), [0x2c1..0x7d8)
          rw [hpa_eq] at hprev_pair
          sep_rw [Entails.of_eq hprev_pair.symm]
          refine reaches_forget_u64 (a.futPtr + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0x98#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xd8#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xe8#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0xf0#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 (a.futPtr + 0x280#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u128 (a.futPtr + 0x284#64) _ (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 (a.futPtr + 0x294#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo_len (a.futPtr + 0x298#64)
            (bs := leBytes64 opkWord ++ leBytes64 kyberWord) 16
            (by simp [AtomSep.Pure.leBytes64_length]) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 (a.futPtr + 0x2a8#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 (a.futPtr + 0x2ac#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 (a.futPtr + 0x2b0#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 (a.futPtr + 0x2b4#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 (a.futPtr + 0x2b8#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 (a.futPtr + 0x2bc#64) _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x90 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x98 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xb0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xb8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xc0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xc8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xd8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xe0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xe8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xf0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0xf8 344 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x250 0x30 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x280 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x284 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x294 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x298 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x2a8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x2ac 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x2b0 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x2b4 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x2b8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit a.futPtr 0x2bc 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 7 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 15 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 23 0x500 (by decide) (by sep_frame; exact Entails.rfl) ?_
          -- Merge stack uninit into [spF+0xd8..0x370) (`0x298`) and [spF+0x394..0xc70) (`0x8dc`)
          refine reaches_merge_uninit (spF + 0xd8#64) 0x1d8 36 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0xd8#64) 0x1fc 12 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0xd8#64) 0x208 36 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0xd8#64) 0x22c 0x3c (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0xd8#64) 0x268 36 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0xd8#64) 0x28c 12 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x394#64) 0x4c 48 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x394#64) 0x7c 0x860 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          have hw22_fv : r33bc.x22.truncate 32 = word32OfBytesLE tail40 0 := by
            dsimp only [r33bc]; rw [← hw0_eq]; exact d_22
          exact Reaches.mono_pre (by sep_cancel)
            (ws_exit_at_33bc m a hven hctx ha hsp0 hf_le ht40 rfl rfl hw22_fv rfl rfl
              (simdV10To15Eq_upd hsimdFv)
              (hwand pa3 sa3 (by omega) (by omega)))

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4b
