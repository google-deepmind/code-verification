/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.VDec
import GeneratedLean.VDec.SpqrMsgDeserDecomp

/-!
# SPQR v1.6.0 `Message::deserialize` Verification (`LibsignalBinary.Proofs.Spqr.MsgDeserialize`)

Proves `0-sorry` `AbiCallOk` contracts in `LibsignalBinary` for `Message::deserialize`
(`spqrMessageDeserializeAtom`) via `ProofLib.VDec` (`SpqrMsgDeserDecomp`), covering both the
tightened `.ct1Ack` `[outPtr + 9] = 1#8` contract (`messageDeserializeCt1AckByteSpec`) and
`messageDeserializeSpec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.MsgDeserialize

open Arm64 (ConditionHolds CondCode leBytes16 leBytes32 leBytes64 leBytes128
  word16OfBytesLE word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit sepExists_intro sepExists_elim
  bupd_intro bupd_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp emp_sepConj
  pure_sepConj_intro_left ptsTo_append ptsToUninit_add ptsTo_nil CodeAtomLoaded)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (Epoch Chunk Message MessagePayload MessageType spqrPolyApi
  decodeVarintLoop decode_varint decode_chunk bytesToVector?)
open LibsignalBinary.Proofs.Spqr.Defs (extRustDeallocSym extFormatInnerSym extDisplayU8Sym
  SpqrByteVecOwn ChunkOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (spqrMessageDeserializeAtom SpqrMsgFmtPlacement
  bupd_sepConj forget_ptsTo take_drop_split
  MessageOwnCt1AckByte MessageDeserializeOutOwn MessageDeserializeOutOwnCt1AckByte
  messageDeserializeOutOwnCt1AckByte_to_outOwn
  allocFmtFormatInnerU8Spec allocFmtFormatInnerU8Spec_frameX16 allocFmtFormatInnerU8Spec_frameX30
  messageDeserializeSpec messageDeserializeCt1AckByteSpec
  uninit48_split_err pack_msgDecode_err
  sbfm_sxtb_bit31 byte_and80_zero_iff varint_step_acc_eq min10_bv_eq decodeVarintLoop_at_limit cap_ne_niche)
open LibsignalBinary.Generated.Spqr (str1_1_offad3Atom)

attribute [local simp] freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  allocFmtFormatInnerU8Spec_frameX16 allocFmtFormatInnerU8Spec_frameX30

private abbrev mdIR : VDec.IR.IRFn := GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserIR

private def mdCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (fmtPN fmtSN fmtStN deallocStN : Nat) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserMachCFG.symSigs [
    fun s => ∃ fmtPtr cap pa sa,
      s = VDec.Lift.abiCallSpec 3 0 (freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN),
    fun s => ∃ argsPtr valPtr sretFmtPtr val pa sa,
      s = VDec.Lift.abiCallSpecSret 2 0
        (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id)
          argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN),
    fun _ => False,
    fun _ => False
  ]

private theorem sepExists_intro2 {α β : Type} (P : α → β → SepProp) (a : α) (b : β) :
    P a b ⊢ ∃ₛ x, ∃ₛ y, P x y :=
  Entails.trans (sepExists_intro (P a) b) (sepExists_intro (fun x => ∃ₛ y, P x y) a)

private theorem bv_add_ofNat_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem ptsTo_u32_eq (p : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8)) (h : xs.length = 4) :
    ptsTo p dq xs = ptsToU32 p dq (word32OfBytesLE xs 0) := by
  unfold ptsToU32; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := xs) (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_u16_eq (p : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8)) (h : xs.length = 2) :
    ptsTo p dq xs = ptsToU16 p dq (word16OfBytesLE xs 0) := by
  unfold ptsToU16; rw [AtomSep.Pure.leBytes16_word16OfBytesLE (xs := xs) (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem le128_w128 (xs : List (BitVec 8)) (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := xs) (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem zext64_zext32 (b : BitVec 8) : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b) = b.zeroExtend 64 := by
  ext j hj; by_cases h8 : j < 8 <;> simp [h8]

private theorem sbfm_zext32_bit31 (bi : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (Arm64.evalBitfield Arm64.RegWidth.W32 Arm64.BitfieldOp.SBFM 0#64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 bi)) 0 7))).getLsbD 31 = bi[7] := by
  revert bi; decide

private theorem ptsTo25_split0 (p : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8)) (h : xs.length = 25) :
    ptsTo p dq xs = (ptsTo p dq (xs.take 16) ∗ ptsTo (p + 16#64) dq (xs.drop 16)) := by
  conv_lhs => rw [← List.take_append_drop 16 xs]
  rw [ptsTo_append (by simp [h]), List.length_take_of_le (by omega)]

private theorem ptsTo25_split9 (p : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8)) (h : xs.length = 25) :
    ptsTo p dq xs = (ptsTo p dq (xs.take 9) ∗ ptsTo (p + 9#64) dq (xs.drop 9)) := by
  conv_lhs => rw [← List.take_append_drop 9 xs]
  rw [ptsTo_append (by simp [h]), List.length_take_of_le (by omega)]

private theorem ptsTo25_resplit (base : BitVec 64) (off : Nat) (a b : List (BitVec 8))
    (ha : a.length = 16) (hb : b.length = 9) :
    (ptsTo (base + BitVec.ofNat 64 off) .full a ∗ ptsTo (base + BitVec.ofNat 64 off + 16#64) .full b) =
      (ptsTo (base + BitVec.ofNat 64 off) .full (a.take 9) ∗ ptsTo (base + BitVec.ofNat 64 (off + 9)) .full (a.drop 9 ++ b)) := by
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 a.length by rw [ha],
      ← ptsTo_append (by simp [ha, hb]), ptsTo25_split9 (base + BitVec.ofNat 64 off) .full (a ++ b) (by simp [ha, hb]),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      show (9#64 : BitVec 64) = BitVec.ofNat 64 9 from rfl, bv_add_ofNat_add]

private theorem decode_chunk_of_varint {rest tail : List (BitVec 8)} {acc : BitVec 64}
    (h : decodeVarintLoop 0 0#64 rest = some (acc, tail)) :
    decode_chunk spqrPolyApi rest =
      if tail.length < 32 ∨ 65535 < acc.toNat then .error .msgDecode
      else match bytesToVector? 32 (tail.take 32) with
        | some v => .ok (spqrPolyApi.mkChunk (acc.truncate 16) v, tail.drop 32)
        | none => .error .msgDecode := by
  unfold decode_chunk decode_varint; rw [h]
  simp [Bind.bind, Except.bind, Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]; split <;> rfl

private theorem ptsTo_split_at (p : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8)) (k : Nat)
    (hk : k < xs.length) (h64 : xs.length ≤ 2 ^ 64) :
    ptsTo p dq xs =
      (ptsTo p dq (xs.take k) ∗ ptsToU8 (p + BitVec.ofNat 64 k) dq (xs[k]'hk) ∗
        ptsTo (p + BitVec.ofNat 64 (k + 1)) dq (xs.drop (k + 1))) := by
  conv_lhs => rw [← List.take_append_drop k xs, List.drop_eq_getElem_cons hk]
  have hl1 : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  rw [ptsTo_append (by simp [hl1]; omega), hl1]
  change _ = (ptsTo p dq (xs.take k) ∗ (ptsTo (p + BitVec.ofNat 64 k) dq [xs[k]'hk] ∗ _))
  rw [show xs[k]'hk :: xs.drop (k + 1) = [xs[k]'hk] ++ xs.drop (k + 1) from rfl,
    ptsTo_append (by simp; omega), List.length_singleton, bv_add_ofNat_add]

private theorem c32_eq_parts (c32 : List (BitVec 8)) (hc : c32.length = 32) :
    c32 = c32.take 4 ++ ((c32.drop 4).take 2 ++ ([c32[6]'(by omega)] ++ c32.drop 7)) := by
  have h6 : c32.drop 6 = [c32[6]'(by omega)] ++ c32.drop 7 := List.drop_eq_getElem_cons (by omega)
  conv_lhs => rw [← List.take_append_drop 4 c32, take_drop_split c32 4 2, show 4 + 2 = 6 from rfl, h6]

private theorem alloca88_split_work (a : BitVec 64) (stk : List (BitVec 8)) (h88 : stk.length = 88) :
    ptsTo a .full stk ⊢ |==> (ptsToUninit a 24 ∗ ptsTo (a + 24#64) .full ((stk.drop 24).take 25) ∗ ptsToUninit (a + 49#64) 11 ∗
       ptsTo (a + 60#64) .full ((stk.drop 60).take 4) ∗ ptsTo (a + 64#64) .full ((stk.drop 64).take 2) ∗ ptsToUninit (a + 66#64) 22) := by
  conv_lhs => rw [← List.take_append_drop 24 stk, take_drop_split stk 24 25, take_drop_split stk 49 11, take_drop_split stk 60 4, take_drop_split stk 64 2]
  rw [ptsTo_append (by simp [h88]), List.length_take_of_le (by omega),
      ptsTo_append (by simp [h88]), show ((stk.drop 24).take 25).length = 25 by simp [h88], bv_add_ofNat_add,
      ptsTo_append (by simp [h88]), show ((stk.drop 49).take 11).length = 11 by simp [h88], bv_add_ofNat_add,
      ptsTo_append (by simp [h88]), show ((stk.drop 60).take 4).length = 4 by simp [h88], bv_add_ofNat_add,
      ptsTo_append (by simp [h88]), show ((stk.drop 64).take 2).length = 2 by simp [h88], bv_add_ofNat_add]
  exact bupd_sepConj (forget_ptsTo _ _ (by simp [h88])) (bupd_sepConj (bupd_intro _) (bupd_sepConj (forget_ptsTo _ _ (by simp [h88]))
    (bupd_sepConj (bupd_intro _) (bupd_sepConj (bupd_intro _) (forget_ptsTo _ _ (by simp [h88]))))))

private theorem alloca88_merge_work (a : BitVec 64) (s25 s4 s2 : List (BitVec 8)) (h25 : s25.length = 25) (h4 : s4.length = 4) (h2 : s2.length = 2) :
    (ptsToUninit a 24 ∗ ptsTo (a + 24#64) .full s25 ∗ ptsToUninit (a + 49#64) 11 ∗
     ptsTo (a + 60#64) .full s4 ∗ ptsTo (a + 64#64) .full s2 ∗ ptsToUninit (a + 66#64) 22) ⊢ |==> ptsToUninit a 88 := by
  refine Entails.trans (bupd_sepConj (bupd_intro _) (bupd_sepConj (forget_ptsTo _ s25 h25) (bupd_sepConj (bupd_intro _)
    (bupd_sepConj (forget_ptsTo _ s4 h4) (bupd_sepConj (forget_ptsTo _ s2 h2) (bupd_intro _)))))) (bupd_mono ?_)
  rw [show (88 : Nat) = 24 + (25 + (11 + (4 + (2 + 22)))) from rfl,
      ptsToUninit_add (addr := a) (m := 24) (n := 64) (by decide), ptsToUninit_add (addr := a + 24#64) (m := 25) (n := 39) (by decide), bv_add_ofNat_add,
      ptsToUninit_add (addr := a + 49#64) (m := 11) (n := 28) (by decide), bv_add_ofNat_add,
      ptsToUninit_add (addr := a + 60#64) (m := 4) (n := 24) (by decide), bv_add_ofNat_add,
      ptsToUninit_add (addr := a + 64#64) (m := 2) (n := 22) (by decide), bv_add_ofNat_add]; exact Entails.rfl

private theorem out48_split_ok (outPtr : BitVec 64) (oInit : List (BitVec 8)) (ho48 : oInit.length = 48) :
    ptsTo outPtr .full oInit ⊢ |==> (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) 1 ∗
       ptsToUninit (outPtr + 10#64) 4 ∗ ptsToUninit (outPtr + 14#64) 2 ∗ ptsToUninit (outPtr + 16#64) 1 ∗
       ptsTo (outPtr + 17#64) .full ((oInit.drop 17).take 25) ∗ ptsToUninit (outPtr + 42#64) 2 ∗ ptsTo (outPtr + 44#64) .full (oInit.drop 44)) := by
  conv_lhs => rw [← List.take_append_drop 17 oInit, take_drop_split oInit 17 25, take_drop_split oInit 42 2]
  rw [ptsTo_append (by simp [ho48]), show (oInit.take 17).length = 17 by simp [ho48],
      ptsTo_append (by simp [ho48]), show ((oInit.drop 17).take 25).length = 25 by simp [ho48], bv_add_ofNat_add,
      ptsTo_append (by simp [ho48]), show ((oInit.drop 42).take 2).length = 2 by simp [ho48], bv_add_ofNat_add]
  refine Entails.trans (bupd_sepConj (forget_ptsTo (n := 17) _ _ (by simp [ho48]))
    (bupd_sepConj (bupd_intro _) (bupd_sepConj (forget_ptsTo (n := 2) _ _ (by simp [ho48])) (bupd_intro _)))) (bupd_mono ?_)
  rw [show (17 : Nat) = 8 + (1 + (1 + (4 + (2 + 1)))) from rfl,
      ptsToUninit_add (addr := outPtr) (m := 8) (n := 9) (by decide), ptsToUninit_add (addr := outPtr + 8#64) (m := 1) (n := 8) (by decide), bv_add_ofNat_add,
      ptsToUninit_add (addr := outPtr + 9#64) (m := 1) (n := 7) (by decide), bv_add_ofNat_add,
      ptsToUninit_add (addr := outPtr + 10#64) (m := 4) (n := 3) (by decide), bv_add_ofNat_add,
      ptsToUninit_add (addr := outPtr + 14#64) (m := 2) (n := 1) (by decide), bv_add_ofNat_add]; sep_perm

private theorem alloca88_split_fmt (a : BitVec 64) :
    ptsToUninit a 88 = (ptsToUninit a 24 ∗ ptsToUninit (a + 24#64) 44 ∗ ptsToUninit (a + 68#64) 1 ∗ ptsToUninit (a + 69#64) 3 ∗ ptsToUninit (a + 72#64) 16) := by
  rw [show (88 : Nat) = 24 + (44 + (1 + (3 + 16))) from rfl, ptsToUninit_add (m := 24) (n := 64) (by decide),
      ptsToUninit_add (m := 44) (n := 20) (by decide), bv_add_ofNat_add, ptsToUninit_add (m := 1) (n := 19) (by decide), bv_add_ofNat_add,
      ptsToUninit_add (m := 3) (n := 16) (by decide), bv_add_ofNat_add]

set_option maxHeartbeats 800000 in
/-- Verification of `Message::deserialize` (`spqrMessageDeserializeAtom`) with the tightened
`.ct1Ack` `[outPtr + 9] = 1#8` postcondition (`messageDeserializeCt1AckByteSpec`). -/
theorem spqr_message_deserialize_atom_ct1AckByte_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hpl : SpqrMsgFmtPlacement pl)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hfmt : ∀ argsPtr valPtr sretFmtPtr val pa sa, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id) argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN))
    (hdealloc : ∀ fmtPtr cap pa sa, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN)) :
    AbiCallOk onExit (pl.atomAddr spqrMessageDeserializeAtom.id) ctx
      (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN)) := by
  let mcs := Nat.max fmtStN deallocStN
  let callees := mdCallees m fmtPN fmtSN fmtStN deallocStN
  have hrel_dealloc : ∀ r ∈ spqrMessageDeserializeAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym extRustDeallocSym false → r.offset = 0x328 := by decide
  have hrel_fmt : ∀ r ∈ spqrMessageDeserializeAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym extFormatInnerSym false → r.offset = 0x2ec := by decide
  have hcallees : VDec.Lift.CalleeAbiEnv onExit spqrMessageDeserializeAtom pl ctx mcs
      GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserMachCFG.symSigs callees
      GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserMachCFG.sretSyms := by
    refine VDec.Lift.calleeAbiEnv_ofEntries
      (VDec.Lift.calleeEntriesOk_cons ?_ (VDec.Lift.calleeEntriesOk_cons ?_
        (VDec.Lift.calleeEntriesOk_cons VDec.Lift.calleeEntryOk_data
          (VDec.Lift.calleeEntriesOk_cons VDec.Lift.calleeEntryOk_data VDec.Lift.calleeEntriesOk_nil))))
    · exact VDec.Lift.calleeEntryOk_abi (symId := 0) (symName := extRustDeallocSym) (argCount := 3) (retCount := 0) rfl
        (fun r hr hk ht => by rw [hrel_dealloc r hr hk ht]; exact hpl.ven_mdes_328)
        (fun _ ⟨fp, cap, pa, sa, hs⟩ => ⟨_, hs, {}, Nat.le_max_right _ _, hdealloc fp cap pa sa⟩)
    · exact VDec.Lift.calleeEntryOk_abi_sret (symId := 1) (symName := extFormatInnerSym) (argCount := 2) (retCount := 0) rfl
        (fun r hr hk ht => by rw [hrel_fmt r hr hk ht]; exact hpl.ven_mdes_2ec)
        (fun _ ⟨ap, vp, sp, v, pa, sa, hs⟩ => ⟨_, hs, {}, Nat.le_max_left _ _, hfmt ap vp sp v pa sa⟩)
  refine VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack_alloca spqrMessageDeserializeAtom
    GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserMachCFG GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserHints
    GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserIR callees _ 4 0 mcs hcode
    GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeser_decompiled GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeser_all64
    rfl rfl rfl rfl {} hcallees ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  apply VDec.Lift.irFnOkWith_abi4; intro ab x0 x1 x2 x3 hab
  have ⟨habNe, habAl8, habLim⟩ := hab 0 88 rfl
  have hab88_lt : (ab 0).toNat + 88 < 2 ^ 64 := Nat.lt_of_le_of_lt habLim (by decide)
  let tpost := VDec.Lift.abiCallPost
    (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN (144 + mcs))
    [.i64 outPtr, .i64 epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 rem.length)] 0
  let post : List VDec.IR.Val → SepProp := fun rv => tpost rv ∗ VDec.IR.allocasUninit ab mdIR.allocas 0
  dsimp only [messageDeserializeCt1AckByteSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, houtNe, houtAl8, hout48, hrem63, hremNe, hpa0, hsa0⟩; subst x0 x1 x2 x3
  -- Shared error exit for B10, B40, B46 (all identical 8-op blocks).
  have hErrBlock : ∀ (bid : VDec.IR.BlockId), (bid = 10 ∨ bid = 40 ∨ bid = 46) → ∀ (pa' sa' : Nat),
      pa0 - fmtPN ≤ pa' → sa0 - fmtSN ≤ sa' → Message.deserialize spqrPolyApi epoch rem = .error .msgDecode →
      VDec.IR.IRReaches mdIR callees ab post bid [.i64 outPtr]
        (ptsToUninit outPtr 48 ∗ ptsToUninit (ab 0) 88 ∗ ptsTo remPtr dqRem rem ∗ m.Heap pa' sa') (tailPost := tpost) := by
    intro bid hbid pa' sa' hpa' hsa' herr
    refine VDec.IR.IRReaches.materialize_uninit outPtr 48 fun sInit hs48 => ?_
    ir_sep_apply (uninit48_split_err outPtr sInit hs48 hout48)
    rcases hbid with rfl | rfl | rfl <;> (
      ir_enter; ir_steps
      have hpack := pack_msgDecode_err outPtr hout48 (sInit.take 8) ((sInit.drop 9).take 7)
        ((sInit.drop 17).take 23) (sInit.drop 40) (by simp [hs48]) (by simp [hs48]) (by simp [hs48]) (by simp [hs48])
      dsimp only [post, tpost, VDec.Lift.abiCallPost, messageDeserializeCt1AckByteSpec, VDec.IR.allocasUninit, mdIR, GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserIR]
      rw [herr]; simp only [sepConj_emp]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro2 _ pa' sa'))
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
      sep_rw [hpack]; sep_perm)
  ir_enter; ir_branch hbr0
  · rcases rem with _ | ⟨b0, rest⟩
    · refine VDec.IR.IRReaches.conseq (by simp [VDec.IR.allocasUninit, GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserIR]; sep_perm)
        (hErrBlock 10 (Or.inl rfl) pa0 sa0 (by omega) (by omega) rfl)
    · exfalso; have ht := congrArg BitVec.toNat (by simpa using hbr0 : BitVec.ofNat 64 (b0 :: rest).length = 0#64)
      simp only [List.length_cons] at hrem63 ht; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change rest.length + 1 = 0 at ht; omega
  rcases rem with _ | ⟨b0, rest⟩
  · exfalso; simp at hbr0
  have ⟨_, hremBd⟩ := hremNe (List.cons_ne_nil b0 rest); have hr63 : rest.length + 1 < 2 ^ 63 := by simpa using hrem63
  -- Shared B39 (success exit) for all valid tags (0..6): params = [outPtr, tag8, epoch, vMid, vIdx].
  have hB39 : ∀ (tag8 : BitVec 8) (vMid vIdx : BitVec 64) (s25 s4 s2 : List (BitVec 8)) (msgOut : Message spqrPolyApi),
      s25.length = 25 → s4.length = 4 → s2.length = 2 → Message.deserialize spqrPolyApi epoch (b0 :: rest) = .ok msgOut →
      (∀ p1 : List (BitVec 8), p1.length = 4 → (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full tag8 ∗ ptsTo (outPtr + 9#64) .full [1#8] ∗
        ptsTo (outPtr + 10#64) .full (s4 ++ (s2 ++ ([vMid.truncate 8] ++ s25))) ∗ ptsToU16 (outPtr + 42#64) .full (vIdx.truncate 16) ∗
        ptsTo (outPtr + 44#64) .full p1) ⊢ MessageOwnCt1AckByte outPtr .full msgOut) →
      VDec.IR.IRReaches mdIR callees ab post 39 [.i64 outPtr, .i64 (tag8.zeroExtend 64), .i64 epoch, .i64 vMid, .i64 vIdx]
        (ptsToUninit outPtr 48 ∗ ptsToUninit (ab 0) 24 ∗ ptsTo (ab 0 + 24#64) .full s25 ∗ ptsToUninit (ab 0 + 49#64) 11 ∗
         ptsTo (ab 0 + 60#64) .full s4 ∗ ptsTo (ab 0 + 64#64) .full s2 ∗ ptsToUninit (ab 0 + 66#64) 22 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0)
        (tailPost := tpost) := by
    intro tag8 vMid vIdx s25 s4 s2 msgOut h25 h4 h2 hdes hpack_msg
    refine VDec.IR.IRReaches.materialize_uninit outPtr 48 fun oInit ho48 => ?_
    ir_sep_apply (out48_split_ok outPtr oInit ho48)
    let op1 := oInit.drop 44; have hop1 : op1.length = 4 := by simp [op1, ho48]
    ir_sep_rw [ptsTo_u32_eq (ab 0 + 60#64) .full s4 h4]; ir_sep_rw [ptsTo_u16_eq (ab 0 + 64#64) .full s2 h2]
    ir_sep_rw [ptsTo25_split0 (ab 0 + 24#64) .full s25 h25]; ir_enter; ir_steps
    have hresplit_a : (ptsTo (ab 0 + 24#64) .full (s25.take 16) ∗ ptsTo (ab 0 + 24#64 + 16#64) .full (s25.drop 16)) =
        (ptsTo (ab 0 + 24#64) .full (s25.take 9) ∗ ptsTo (ab 0 + 33#64) .full (s25.drop 9)) := by
      rw [← ptsTo25_split0 _ .full s25 h25, ptsTo25_split9 _ .full s25 h25, bv_add_ofNat_add]
    ir_sep_rw [hresplit_a]; ir_sep_rw [ptsTo25_split0 (outPtr + 17#64) .full ((oInit.drop 17).take 25) (by simp [ho48])]
    ir_steps; rw [le128_w128 (s25.take 16) (by simp [h25])]
    have hab_rest : (ptsTo (ab 0 + 24#64) .full (s25.take 9) ∗ ptsTo (ab 0 + 33#64) .full (s25.drop 9)) =
        ptsTo (ab 0 + 24#64) .full s25 := by rw [ptsTo25_split9 _ .full s25 h25, bv_add_ofNat_add]
    ir_sep_rw [hab_rest]; ir_sep_rw [(ptsTo_u32_eq (ab 0 + 60#64) .full s4 h4).symm]; ir_sep_rw [(ptsTo_u16_eq (ab 0 + 64#64) .full s2 h2).symm]
    ir_sep_apply (alloca88_merge_work (ab 0) s25 s4 s2 h25 h4 h2)
    ir_sep_rw [ptsTo25_resplit outPtr 17 (s25.take 16) (((oInit.drop 17).take 25).drop 16) (by simp [h25]) (by simp [ho48])]
    ir_steps; rw [le128_w128 (s25.drop 9) (by simp [h25])]
    have ho25_rest : (ptsTo (outPtr + 17#64) .full ((s25.take 16).take 9) ∗ ptsTo (outPtr + 26#64) .full (s25.drop 9)) =
        ptsTo (outPtr + 17#64) .full s25 := by rw [List.take_take, show min 9 16 = 9 from rfl, ptsTo25_split9 _ .full s25 h25, bv_add_ofNat_add]
    have hmerge32 : (ptsToU32 (outPtr + 10#64) .full (word32OfBytesLE s4 0) ∗
        ptsToU16 (outPtr + 14#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE s2 0))) ∗
        ptsToU8 (outPtr + 16#64) .full (vMid.truncate 8) ∗ ptsTo (outPtr + 17#64) .full s25) =
        ptsTo (outPtr + 10#64) .full (s4 ++ (s2 ++ ([vMid.truncate 8] ++ s25))) := by
      rw [show BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE s2 0)) = word16OfBytesLE s2 0 by ext i hi; simp,
          ← ptsTo_u32_eq _ .full s4 h4, ← ptsTo_u16_eq _ .full s2 h2]; unfold ptsToU8; symm
      rw [ptsTo_append (by simp [h4, h2, h25]), h4, bv_add_ofNat_add, ptsTo_append (by simp [h2, h25]), h2, bv_add_ofNat_add,
          ptsTo_append (by simp [h25]), List.length_singleton, bv_add_ofNat_add]
    dsimp only [post, tpost, VDec.Lift.abiCallPost, messageDeserializeCt1AckByteSpec, VDec.IR.allocasUninit, mdIR, GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserIR]
    rw [hdes]; simp only [sepConj_emp, show BitVec.truncate 8 (tag8.zeroExtend 64) = tag8 by ext i hi; simp, show BitVec.truncate 8 (1#32 : BitVec 32) = 1#8 from rfl]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro2 _ pa0 sa0))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
    sep_rw [Entails.of_eq ho25_rest]; sep_rw [Entails.of_eq hmerge32]
    sep_rw [hpack_msg op1 hop1]; dsimp only [MessageDeserializeOutOwnCt1AckByte]; sep_perm
  -- Shared B35..B38 (post-varint chunk decode -> B39 or B40)
  have hB35 : ∀ (k : Nat) (acc bSxt : BitVec 64) (bLast : BitVec 8)
      (ctor : Chunk → MessagePayload spqrPolyApi),
      1 ≤ k → k ≤ rest.length → bSxt.getLsbD 31 = bLast[7] →
      (if bLast[7] = true then decodeVarintLoop 0 0#64 rest = none
       else decodeVarintLoop 0 0#64 rest = some (acc, rest.drop k)) →
      Message.deserialize spqrPolyApi epoch (b0 :: rest) =
        (do let (c, _) ← decode_chunk spqrPolyApi rest; .ok { epoch := epoch, payload := ctor c }) →
      (∀ (c : Chunk) (p0 p1 : List (BitVec 8)), p0.length = 1 → p1.length = 4 →
        (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full b0 ∗ ptsTo (outPtr + 9#64) .full p0 ∗
         ChunkOwn (outPtr + 10#64) .full c ∗ ptsTo (outPtr + 44#64) .full p1) ⊢
        MessageOwnCt1AckByte outPtr .full { epoch := epoch, payload := ctor c }) →
      VDec.IR.IRReaches mdIR callees ab post 35
        [.i64 bSxt, .i64 outPtr, .i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 (b0 :: rest).length),
         .i64 acc, .i64 remPtr, .i64 (b0.zeroExtend 64), .i64 epoch]
        (ptsToUninit outPtr 48 ∗ ptsToUninit (ab 0) 88 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0)
        (tailPost := tpost) := by
    intro k acc bSxt bLast ctor hk1 hk_le hbSxt hloop hdes_eq hchunk_own
    ir_enter; ir_branch hbr_b31
    · have hb7 : bLast[7] = true := hbSxt.symm.trans (by simpa using hbr_b31)
      simp only [hb7, ↓reduceIte] at hloop
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hErrBlock 40 (Or.inr (Or.inl rfl)) pa0 sa0 (by omega) (by omega)
        (by rw [hdes_eq]; simp [decode_chunk, decode_varint, hloop]; rfl))
    have hb7 : bLast[7] = false := hbSxt.symm.trans (by simpa using hbr_b31)
    simp only [hb7, Bool.false_eq_true, ↓reduceIte] at hloop
    have h33 : (BitVec.ofNat 64 k + 33#64).toNat = k + 33 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    ir_enter; ir_branch hbr_short
    · have hlt32 : (rest.drop k).length < 32 := by
        ir_bv at hbr_short; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hbr_short
        have hle := hbr_short.1; rw [h33, BitVec.toNat_ofNat, List.length_cons, Nat.mod_eq_of_lt (by omega)] at hle
        have hne : k + 33 ≠ rest.length + 1 := fun h => hbr_short.2 (BitVec.eq_of_toNat_eq (by
          rw [h33, BitVec.toNat_ofNat, List.length_cons, Nat.mod_eq_of_lt (by omega)]; exact h))
        simp only [List.length_drop]; omega
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hErrBlock 40 (Or.inr (Or.inl rfl)) pa0 sa0 (by omega) (by omega)
        (by rw [hdes_eq, decode_chunk_of_varint hloop]
            simp [Bind.bind, Except.bind, show rest.length - k < 32 by simp at hlt32; omega]))
    have hge32 : 32 ≤ (rest.drop k).length := by
      ir_bv at hbr_short; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', beq_iff_eq] at hbr_short
      rcases hbr_short with hlt | heq
      · rw [h33, BitVec.toNat_ofNat, List.length_cons, Nat.mod_eq_of_lt (by omega)] at hlt; simp only [List.length_drop]; omega
      · have := congrArg BitVec.toNat heq; rw [h33, BitVec.toNat_ofNat, List.length_cons, Nat.mod_eq_of_lt (by omega)] at this
        simp only [List.length_drop]; omega
    ir_enter; ir_branch hbr_hi
    · have hgt16 : 65535 < acc.toNat := by
        have hne : (acc >>> 16) ≠ 0#64 := by simpa using hbr_hi
        by_contra hle; apply hne; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; change acc.toNat / 65536 = 0; omega
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hErrBlock 40 (Or.inr (Or.inl rfl)) pa0 sa0 (by omega) (by omega)
        (by rw [hdes_eq, decode_chunk_of_varint hloop]; simp [Bind.bind, Except.bind, hgt16]))
    have hle16 : acc.toNat ≤ 65535 := by
      have ht := congrArg BitVec.toNat (by simpa using hbr_hi : acc >>> 16 = 0#64)
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at ht; change acc.toNat / 65536 = 0 at ht; omega
    -- B38: copy 32 chunk bytes from remPtr + k + 1 into ab 0, then jump to B39
    let c32 := (rest.drop k).take 32; have hc32 : c32.length = 32 := by simp [c32]; simp at hge32; omega
    let chk : Chunk := ⟨acc.truncate 16, ⟨c32, hc32⟩⟩
    have hdes : Message.deserialize spqrPolyApi epoch (b0 :: rest) = .ok { epoch := epoch, payload := ctor chk } := by
      rw [hdes_eq, decode_chunk_of_varint hloop]
      simp [Bind.bind, Except.bind, show ¬ 65535 < acc.toNat by omega, show ¬ rest.length - k < 32 by simp at hge32; omega,
        bytesToVector?, c32, hc32, spqrPolyApi]; rfl
    refine VDec.IR.IRReaches.conseq (by sep_perm) (VDec.IR.IRReaches.materialize_uninit (ab 0) 88 fun stk88 hstk88 => ?_)
    ir_sep_apply (alloca88_split_work (ab 0) stk88 hstk88)
    let s4 := (stk88.drop 60).take 4; let s2 := (stk88.drop 64).take 2
    let preK := (b0 :: rest).take (k + 1); let postR := (b0 :: rest).drop (k + 33)
    have hc25 : (c32.drop 7).length = 25 := by simp [hc32]
    have hrem_split : ptsTo remPtr dqRem (b0 :: rest) =
        (ptsTo remPtr dqRem preK ∗ ptsToU32 (remPtr + BitVec.ofNat 64 (k + 1)) dqRem (word32OfBytesLE (c32.take 4) 0) ∗
         ptsToU16 (remPtr + BitVec.ofNat 64 (k + 5)) dqRem (word16OfBytesLE ((c32.drop 4).take 2) 0) ∗
         ptsToU8 (remPtr + BitVec.ofNat 64 (k + 7)) dqRem (c32[6]'(by omega)) ∗
         ptsTo (remPtr + BitVec.ofNat 64 (k + 8)) dqRem (c32.drop 7) ∗
         ptsTo (remPtr + BitVec.ofNat 64 (k + 33)) dqRem postR) := by
      have hfull : b0 :: rest = preK ++ (c32 ++ postR) := by
        dsimp only [preK, postR]
        rw [show c32 = ((b0 :: rest).drop (k + 1)).take 32 by simp [c32], ← List.append_assoc, ← List.take_add,
          show k + 1 + 32 = k + 33 by omega, List.take_append_drop]
      have hcat : b0 :: rest = preK ++ (c32.take 4 ++ ((c32.drop 4).take 2 ++ ([c32[6]'(by omega)] ++ (c32.drop 7 ++ postR)))) :=
        calc b0 :: rest = preK ++ (c32 ++ postR) := hfull
          _ = preK ++ ((c32.take 4 ++ ((c32.drop 4).take 2 ++ ([c32[6]'(by omega)] ++ c32.drop 7))) ++ postR) :=
                congrArg (fun l => preK ++ (l ++ postR)) (c32_eq_parts c32 hc32)
          _ = _ := by simp only [List.append_assoc]
      have hlen_pre : preK.length = k + 1 := by simp [preK]; omega
      conv_lhs => rw [hcat]
      rw [ptsTo_append (by simp [hlen_pre, hc32, postR]; omega), hlen_pre,
          ptsTo_append (by simp [hc32, postR]; omega), List.length_take_of_le (by omega), bv_add_ofNat_add,
          ptsTo_append (by simp [hc32, postR]; omega), show ((c32.drop 4).take 2).length = 2 by simp [hc32], bv_add_ofNat_add,
          ptsTo_append (by simp [hc32, postR]; omega), List.length_singleton, bv_add_ofNat_add,
          ptsTo_append (by simp [hc32, postR]; omega), hc25, bv_add_ofNat_add,
          ptsTo_u32_eq _ dqRem (c32.take 4) (by simp [hc32]),
          ptsTo_u16_eq _ dqRem ((c32.drop 4).take 2) (by simp [hc32]),
          show k + 1 + 4 = k + 5 by omega, show k + 5 + 2 = k + 7 by omega,
          show k + 7 + 1 = k + 8 by omega, show k + 8 + 25 = k + 33 by omega]; rfl
    have hbase_eq : ∀ d : Nat, remPtr + (BitVec.ofNat 64 k - 1#64) + BitVec.ofNat 64 d = remPtr + BitVec.ofNat 64 (k - 1 + d) := by
      intro d; rw [show BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega,
        bv_add_ofNat_add]
    ir_sep_rw [hrem_split]
    ir_sep_rw [ptsTo25_split0 (remPtr + BitVec.ofNat 64 (k + 8)) dqRem (c32.drop 7) hc25]
    ir_sep_rw [ptsTo_u32_eq (ab 0 + 60#64) .full s4 (by simp [s4, hstk88])]
    ir_sep_rw [ptsTo_u16_eq (ab 0 + 64#64) .full s2 (by simp [s2, hstk88])]
    ir_enter; ir_steps
    rw [hbase_eq 2, show k - 1 + 2 = k + 1 by omega, hbase_eq 6, show k - 1 + 6 = k + 5 by omega,
      hbase_eq 9, show k - 1 + 9 = k + 8 by omega]
    have hrc25 : (ptsTo (remPtr + BitVec.ofNat 64 (k + 8)) dqRem ((c32.drop 7).take 16) ∗
        ptsTo (remPtr + BitVec.ofNat 64 (k + 8) + 16#64) dqRem ((c32.drop 7).drop 16)) =
        (ptsTo (remPtr + BitVec.ofNat 64 (k + 8)) dqRem ((c32.drop 7).take 9) ∗
         ptsTo (remPtr + BitVec.ofNat 64 (k + 17)) dqRem ((c32.drop 7).drop 9)) := by
      rw [← ptsTo25_split0 _ dqRem (c32.drop 7) hc25, ptsTo25_split9 _ dqRem (c32.drop 7) hc25, bv_add_ofNat_add, show k + 8 + 9 = k + 17 by omega]
    ir_sep_rw [hrc25]; rw [hbase_eq 18, show k - 1 + 18 = k + 17 by omega]; ir_steps
    rw [hbase_eq 8, show k - 1 + 8 = k + 7 by omega]
    ir_sep_rw [ptsTo25_split0 (ab 0 + 24#64) .full ((stk88.drop 24).take 25) (by simp [hstk88])]
    ir_steps; rw [le128_w128 ((c32.drop 7).take 16) (by simp [hc25])]
    ir_sep_rw [ptsTo25_resplit (ab 0) 24 ((c32.drop 7).take 16) (((stk88.drop 24).take 25).drop 16) (by simp [hc25]) (by simp [hstk88])]
    ir_steps; rw [le128_w128 ((c32.drop 7).drop 9) (by simp [hc32])]
    have ha_c25 : (ptsTo (ab 0 + 24#64) .full (((c32.drop 7).take 16).take 9) ∗ ptsTo (ab 0 + 33#64) .full ((c32.drop 7).drop 9)) =
        ptsTo (ab 0 + 24#64) .full (c32.drop 7) := by
      rw [List.take_take, show min 9 16 = 9 from rfl, ptsTo25_split9 _ .full (c32.drop 7) hc25, bv_add_ofNat_add]
    have hmid_zext : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (c32[6]'(by omega))) = (c32[6]'(by omega)).zeroExtend 64 := zext64_zext32 _
    rw [hmid_zext]
    refine VDec.IR.IRReaches.conseq ?_ (hB39 b0 ((c32[6]'(by omega)).zeroExtend 64) acc (c32.drop 7)
      (c32.take 4) ((c32.drop 4).take 2) { epoch := epoch, payload := ctor chk } hc25 (by simp [hc32]) (by simp [hc32]) hdes ?_)
    · rw [show BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE ((c32.drop 4).take 2) 0)) =
            word16OfBytesLE ((c32.drop 4).take 2) 0 by ext i hi; simp]
      sep_rw [Entails.of_eq (ptsTo_u32_eq (ab 0 + 60#64) .full (c32.take 4) (by simp [hc32])).symm]
      sep_rw [Entails.of_eq (ptsTo_u16_eq (ab 0 + 64#64) .full ((c32.drop 4).take 2) (by simp [hc32])).symm]
      sep_rw [Entails.of_eq ha_c25]; sep_rw [Entails.of_eq hrc25.symm]
      sep_rw [Entails.of_eq (ptsTo25_split0 (remPtr + BitVec.ofNat 64 (k + 8)) dqRem (c32.drop 7) hc25).symm]
      sep_rw [Entails.of_eq hrem_split.symm]; sep_perm
    · intro p1 hp1
      rw [show BitVec.truncate 8 ((c32[6]'(by omega)).zeroExtend 64) = c32[6]'(by omega) by ext i hi; simp, ← c32_eq_parts c32 hc32]
      have hchk_own : (ptsTo (outPtr + 10#64) .full c32 ∗ ptsToU16 (outPtr + 42#64) .full (acc.truncate 16)) ⊢
          ChunkOwn (outPtr + 10#64) .full chk := by
        unfold ChunkOwn; dsimp only [chk]
        refine pure_sepConj_intro_left ?_ (by rw [show (outPtr + 10#64) + 32#64 = outPtr + 42#64 by bv_solve]; exact Entails.rfl)
        rw [BitVec.toNat_add, show (10#64 : BitVec 64).toNat = 10 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      sep_rw [hchk_own]; exact Entails.trans (by sep_perm) (hchunk_own chk [1#8] p1 rfl hp1)
  -- Shared handler for all 5 identical varint chunk arms (tags 3@B5, 1@B15, 5@B21, 2@B26, 6@B31).
  have hChunkArm : ∀ (entryBid loopBid : VDec.IR.BlockId) (ctor : Chunk → MessagePayload spqrPolyApi),
      (entryBid = 5 ∧ loopBid = 7 ∨ entryBid = 15 ∧ loopBid = 17 ∨ entryBid = 21 ∧ loopBid = 23 ∨
       entryBid = 26 ∧ loopBid = 28 ∨ entryBid = 31 ∧ loopBid = 33) →
      Message.deserialize spqrPolyApi epoch (b0 :: rest) =
        (do let (c, _) ← decode_chunk spqrPolyApi rest; .ok { epoch := epoch, payload := ctor c }) →
      (∀ (c : Chunk) (p0 p1 : List (BitVec 8)), p0.length = 1 → p1.length = 4 →
        (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full b0 ∗ ptsTo (outPtr + 9#64) .full p0 ∗
         ChunkOwn (outPtr + 10#64) .full c ∗ ptsTo (outPtr + 44#64) .full p1) ⊢
        MessageOwnCt1AckByte outPtr .full { epoch := epoch, payload := ctor c }) →
      VDec.IR.IRReaches mdIR callees ab post entryBid
        [.i64 (BitVec.ofNat 64 (b0 :: rest).length), .i64 outPtr, .i64 remPtr, .i64 (b0.zeroExtend 64), .i64 epoch]
        (ptsToUninit outPtr 48 ∗ ptsToUninit (ab 0) 88 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0)
        (tailPost := tpost) := by
    intro entryBid loopBid ctor hbids hdes_eq hchunk_own
    have hbody_step : ∀ (lb : VDec.IR.BlockId), (lb = 7 ∨ lb = 17 ∨ lb = 23 ∨ lb = 28 ∨ lb = 33) →
        rest ≠ [] → let limit := Nat.min rest.length 10
        ∀ (remSteps idx : Nat) (acc : BitVec 64),
          idx + remSteps + 1 = limit →
          decodeVarintLoop 0 0#64 rest = decodeVarintLoop idx acc (rest.drop idx) →
          VDec.IR.IRReaches mdIR callees ab post lb
            [.i64 (remPtr + 1#64), .i64 (BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 limit),
             .i64 (BitVec.ofNat 64 (7 * idx)), .i64 acc, .i64 outPtr,
             .i64 (BitVec.ofNat 64 (b0 :: rest).length), .i64 remPtr, .i64 (b0.zeroExtend 64), .i64 epoch]
            (ptsToUninit outPtr 48 ∗ ptsToUninit (ab 0) 88 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0)
            (tailPost := tpost) := by
      intro lb hlb hne limit remSteps
      induction remSteps using Nat.strongRecOn with
      | ind remSteps ih =>
        intro idx acc hrem_eq hinv
        have hidx_lt : idx < rest.length := by have : limit ≤ rest.length := Nat.min_le_left _ _; omega
        have hidx_10 : idx < 10 := by have : limit ≤ 10 := Nat.min_le_right _ _; omega
        let bi := rest[idx]'hidx_lt
        have hdrop_eq : rest.drop idx = bi :: rest.drop (idx + 1) := List.drop_eq_getElem_cons hidx_lt
        have hsp_rem := ptsTo_split_at remPtr dqRem (b0 :: rest) (idx + 1) (by simp; omega) (by simp; omega)
        have hget_b : (b0 :: rest)[idx + 1]'(by simp; omega) = bi := rfl; rw [hget_b] at hsp_rem
        have hk_add : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        let acc' := acc ||| ((bi &&& 0x7f#8).zeroExtend 64 <<< (7 * idx))
        have hacc_ir : (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 bi) &&& 0x7f#64) <<< ((BitVec.ofNat 64 (7 * idx)).toNat % 64) ||| acc = acc' := by
          rw [zext64_zext32]; exact varint_step_acc_eq acc bi idx hidx_10
        let bSxt := BitVec.zeroExtend 64 (BitVec.truncate 32
          (Arm64.evalBitfield Arm64.RegWidth.W32 Arm64.BitfieldOp.SBFM 0#64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 bi)) 0 7))
        have hbSxt : bSxt.getLsbD 31 = bi[7] := sbfm_zext32_bit31 bi
        have hlim10 : limit ≤ 10 := Nat.min_le_right _ _
        ir_sep_rw [hsp_rem]
        rcases hlb with rfl | rfl | rfl | rfl | rfl <;> (
          ir_enter; ir_steps; rw [hk_add, hacc_ir]
          ir_branch hbr_lim
          · have hlim_ge : limit ≤ idx + 1 := by
              ir_bv at hbr_lim; simp only [decide_eq_true_eq, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : limit < 2 ^ 64)] at hbr_lim; exact hbr_lim
            have hloop_res : if bi[7] = true then decodeVarintLoop 0 0#64 rest = none
                else decodeVarintLoop 0 0#64 rest = some (acc', rest.drop (idx + 1)) := by
              rw [hinv, hdrop_eq]
              exact decodeVarintLoop_at_limit (i := idx) (acc := acc) (bi := bi) (tl := rest.drop (idx + 1))
                (restLen := rest.length) (by omega) (by simp)
            ir_sep_rw [hsp_rem.symm]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hB35 (idx + 1) acc' bSxt bi ctor (by omega) (by omega) hbSxt hloop_res hdes_eq hchunk_own)
          · have hlim_lt : idx + 1 < limit := by
              ir_bv at hbr_lim; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : limit < 2 ^ 64)] at hbr_lim; omega
            ir_sep_rw [hsp_rem.symm]; ir_enter; ir_branch hbr_cont
            · have hb7 : bi[7] = true := hbSxt.symm.trans hbr_cont
              have hinv' : decodeVarintLoop 0 0#64 rest = decodeVarintLoop (idx + 1) acc' (rest.drop (idx + 1)) := by
                rw [hinv, hdrop_eq]; conv_lhs => unfold decodeVarintLoop
                have hnz : ¬ (bi &&& 0x80#8 = 0#8) := by rw [byte_and80_zero_iff, hb7]; decide
                have hne10 : idx + 1 ≠ CryptoVerification.LibsignalSpqrV1.MAX_VARINT_BYTES_LEN := by
                  change idx + 1 ≠ 10; omega
                simp only [hnz, hne10, ↓reduceIte]; rfl
              rw [show BitVec.ofNat 64 (7 * idx) + 7#64 = BitVec.ofNat 64 (7 * (idx + 1)) by
                rw [show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ← BitVec.ofNat_add]; congr 1]
              cases remSteps with
              | zero => omega
              | succ r' => exact VDec.IR.IRReaches.conseq (by sep_perm) (ih r' (by omega) (idx + 1) acc' (by omega) hinv')
            · have hb7 : bi[7] = false := hbSxt.symm.trans hbr_cont
              have hloop_res : if bi[7] = true then decodeVarintLoop 0 0#64 rest = none
                  else decodeVarintLoop 0 0#64 rest = some (acc', rest.drop (idx + 1)) := by
                rw [hinv, hdrop_eq]; simp only [hb7, Bool.false_eq_true, ↓reduceIte]
                unfold decodeVarintLoop; simp [(byte_and80_zero_iff bi).mpr hb7, acc']
              first
              | exact VDec.IR.IRReaches.conseq (by sep_perm)
                  (hB35 (idx + 1) acc' bSxt bi ctor (by omega) (by omega) hbSxt hloop_res hdes_eq hchunk_own)
              | (ir_enter; exact VDec.IR.IRReaches.conseq (by sep_perm)
                  (hB35 (idx + 1) acc' bSxt bi ctor (by omega) (by omega) hbSxt hloop_res hdes_eq hchunk_own)))
    rcases hbids with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      ir_enter; ir_branch hbr_len1
      · have hrest_nil : rest = [] := by
          simp only [beq_iff_eq] at hbr_len1; have := congrArg BitVec.toNat hbr_len1
          simp only [List.length_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64)] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hrest_nil
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hErrBlock 40 (Or.inr (Or.inl rfl)) pa0 sa0 (by omega) (by omega)
          (by rw [hdes_eq]; simp [decode_chunk, decode_varint, decodeVarintLoop]; rfl))
      · have hrest_ne : rest ≠ [] := fun h => by subst h; simp at hbr_len1
        have hlim_pos : 0 < Nat.min rest.length 10 := Nat.lt_min.mpr ⟨List.length_pos_of_ne_nil hrest_ne, by decide⟩
        ir_enter
        have hsub1 : BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
          apply BitVec.eq_of_toNat_eq
          have h1le : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (b0 :: rest).length := by
            rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, List.length_cons, Nat.mod_eq_of_lt (by omega)]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [BitVec.toNat_sub_of_le h1le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, List.length_cons,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsub1, AtomSep.conditionHolds_CC_subPState, show BitVec.zeroExtend 64 10#32 = 10#64 from rfl]
        simp only [decide_eq_true_eq]
        rw [min10_bv_eq (by omega)]
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (hbody_step _ (by simp) hrest_ne (Nat.min rest.length 10 - 1) 0 0#64 (by omega) (by simp)))
  -- B1: load b0 from remPtr, store b0 to ab 0 + 68, branch on b0 ≥ 5
  have hsp0 := ptsTo_split_at remPtr dqRem (b0 :: rest) 0 (by simp) (by omega)
  simp only [List.take_zero, BitVec.add_zero, ptsTo_nil, emp_sepConj, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] at hsp0
  ir_sep_rw [show VDec.IR.allocasUninit ab mdIR.allocas 0 = ptsToUninit (ab 0) 88 by
    simp [VDec.IR.allocasUninit, GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserIR, sepConj_emp]]
  ir_sep_rw [hsp0]; ir_sep_rw [alloca88_split_fmt (ab 0)]
  ir_enter; ir_steps
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 32 b0) = b0 by ext i hi; simp]
  -- Dispatch on b0: ≥ 7 (invalid tag -> B41), or 0..6
  by_cases hb7 : 7 ≤ b0.toNat
  · have hb_lt256 : b0.toNat < 256 := b0.isLt
    ir_branch hge5; swap
    · exfalso; ir_bv at hge5; simp at hge5; omega
    ir_sep_rw [hsp0.symm]; ir_enter; ir_branch hgt6; swap
    · exfalso; ir_bv at hgt6
      have h5le : (5#32 : BitVec 32) ≤ b0.zeroExtend 32 := by simp [BitVec.le_def]; omega
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', beq_iff_eq] at hgt6
      rcases hgt6 with hlt | heq
      · rw [BitVec.toNat_sub_of_le h5le, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32), show (5#32 : BitVec 32).toNat = 5 from rfl,
          show (1#32 : BitVec 32).toNat = 1 from rfl] at hlt; omega
      · have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_sub_of_le h5le, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32), show (5#32 : BitVec 32).toNat = 5 from rfl,
          show (1#32 : BitVec 32).toNat = 1 from rfl] at this; omega
    have htry : MessageType.tryFromU8 b0 = Option.none := by
      unfold MessageType.tryFromU8
      have hne : ∀ k : BitVec 8, k.toNat < 7 → (b0 == k) = false := fun k hk => by
        cases h : (b0 == k) <;> [rfl; (exfalso; have := congrArg BitVec.toNat (LawfulBEq.eq_of_beq h); omega)]
      simp [hne 0#8 (by decide), hne 1#8 (by decide), hne 2#8 (by decide), hne 3#8 (by decide),
        hne 4#8 (by decide), hne 5#8 (by decide), hne 6#8 (by decide)]
    ir_enter; ir_steps
    have hfmt_c : callees.hasCall 1 (VDec.Lift.abiCallSpecSret 2 0
        (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id)
          (ab 0 + 72#64) (ab 0 + 68#64) (ab 0) .full b0 pa0 sa0 fmtPN fmtSN fmtStN)) :=
      ⟨ab 0 + 72#64, ab 0 + 68#64, ab 0, b0, pa0, sa0, rfl⟩
    have hab_off : ∀ d : BitVec 64, d.toNat ≤ 88 → (ab 0 + d).toNat = (ab 0).toNat + d.toNat := fun d hd => by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    ir_sep_rw [ptsToU64_pair_eq (ab 0 + 72#64) (ab 0 + 68#64) (pl.symAddr extDisplayU8Sym)]
    ir_call hfmt_c; swap
    · exact ⟨by simp [callees, mdCallees, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
            GeneratedLean.VDec.SpqrMsgDeserDecomp.spqrMsgDeserMachCFG, str1_1_offad3Atom, AtomSep.ObjLink.LinkPlacement.targetBase],
        rfl, rfl, by rw [hab_off 72#64 (by decide)]; change ((ab 0).toNat + 72) % 8 = 0; omega,
        by rw [hab_off 72#64 (by decide)]; change (ab 0).toNat + 72 + 16 ≤ 2 ^ 64; omega, habAl8, by omega,
        by rw [hab_off 68#64 (by decide)]; change (ab 0).toNat + 68 + 1 ≤ 2 ^ 64; omega, hpa0, hsa0⟩
    ir_exists fmtBs; ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    dsimp only [SpqrByteVecOwn]; ir_exists fCap; ir_exists fPtr; ir_pure_left ⟨_, hfle, hfCap63, hfPtrNe, hfPtrBd⟩; ir_steps
    have hrejoin88 : (ptsToU64 (ab 0) .full (BitVec.ofNat 64 fCap) ∗ ptsToU64 (ab 0 + 8#64) .full fPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 fmtBs.length) ∗ ptsToUninit (ab 0 + 24#64) 44 ∗
        ptsToU8 (ab 0 + 68#64) .full b0 ∗ ptsToUninit (ab 0 + 69#64) 3 ∗
        ptsTo (ab 0 + 72#64) .full (leBytes64 (ab 0 + 68#64) ++ leBytes64 (pl.symAddr extDisplayU8Sym))) ⊢ |==> ptsToUninit (ab 0) 88 := by
      rw [alloca88_split_fmt (ab 0)]
      have h24 : (ptsToU64 (ab 0) .full (BitVec.ofNat 64 fCap) ∗ ptsToU64 (ab 0 + 8#64) .full fPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 fmtBs.length)) ⊢ |==> ptsToUninit (ab 0) 24 := by
        have hm : ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 fCap) ++ leBytes64 fPtr ++ leBytes64 (BitVec.ofNat 64 fmtBs.length)) =
            (ptsToU64 (ab 0) .full (BitVec.ofNat 64 fCap) ∗ ptsToU64 (ab 0 + 8#64) .full fPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 fmtBs.length)) := by
          unfold ptsToU64; rw [List.append_assoc, ptsTo_append (by simp), show (leBytes64 _).length = 8 from rfl,
            ptsTo_append (by simp), show (leBytes64 _).length = 8 from rfl, bv_add_ofNat_add]
        rw [← hm]; exact forget_ptsTo (ab 0) _ (by simp)
      refine Entails.trans (by unfold ptsToU8; sep_perm) (bupd_sepConj h24 (bupd_sepConj (bupd_intro _) (bupd_sepConj (forget_ptsTo _ [b0] rfl)
        (bupd_sepConj (bupd_intro _) (forget_ptsTo _ (leBytes64 (ab 0 + 68#64) ++ leBytes64 (pl.symAddr extDisplayU8Sym)) (by simp [Arm64.leBytes64]))))))
    ir_branch hbr_cap0
    · have hfCap0 : fCap = 0 := by
        have := congrArg BitVec.toNat (by simpa using hbr_cap0 : BitVec.ofNat 64 fCap = 0#64)
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fCap < 2 ^ 64)] at this
      ir_sep_apply hrejoin88; simp only [hfCap0, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hErrBlock 46 (Or.inr (Or.inr rfl)) pa1 sa1 hpa1 hsa1 (by simp [Message.deserialize, htry]))
    · have hfCapNe : fCap ≠ 0 := fun h => by subst h; simp at hbr_cap0
      simp only [show (fCap = 0) = False from eq_false hfCapNe, ↓reduceIte]; ir_enter; ir_branch hbr_niche
      swap; · exfalso; have ⟨h1, h2⟩ := cap_ne_niche hfCap63; simp_all
      ir_enter; ir_steps
      have hbuf_un : (ptsTo fPtr .full fmtBs ∗ ptsToUninit (fPtr + BitVec.ofNat 64 fmtBs.length) (fCap - fmtBs.length)) ⊢ |==> ptsToUninit fPtr fCap := by
        refine Entails.trans (bupd_sepConj (forget_ptsTo fPtr fmtBs rfl) (bupd_intro _)) (bupd_mono ?_)
        rw [← ptsToUninit_add (m := fmtBs.length) (n := fCap - fmtBs.length) (by omega), Nat.add_sub_cancel' hfle]; exact Entails.rfl
      ir_sep_apply hbuf_un
      have hdeal_c : callees.hasCall 0 (VDec.Lift.abiCallSpec 3 0 (freeBlockBudgetSpec m.Heap m.Block fPtr fCap pa1 sa1 deallocStN)) := ⟨fPtr, fCap, pa1, sa1, rfl⟩
      ir_call hdeal_c
      ir_steps; ir_sep_apply hrejoin88
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hErrBlock 46 (Or.inr (Or.inr rfl))
        (pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund fCap) sa1 (by omega) hsa1 (by simp [Message.deserialize, htry]))
  -- Valid tags b0 ∈ {0..6}
  have hre_alloca : (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 44 ∗ ptsToU8 (ab 0 + 68#64) .full b0 ∗
      ptsToUninit (ab 0 + 69#64) 3 ∗ ptsToUninit (ab 0 + 72#64) 16) ⊢ |==> ptsToUninit (ab 0) 88 := by
    rw [alloca88_split_fmt (ab 0)]
    exact bupd_sepConj (bupd_intro _) (bupd_sepConj (bupd_intro _) (bupd_sepConj (forget_ptsTo _ [b0] rfl) (bupd_intro _)))
  have hpack_chunk_ok : ∀ (tagLit : BitVec 8) (ctor : Chunk → MessagePayload spqrPolyApi),
      (∀ c, MessageOwnCt1AckByte outPtr .full { epoch := epoch, payload := ctor c } =
        (⌜outPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 outPtr .full epoch ∗ ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (outPtr + 8#64) .full tagLit ∗ ptsTo (outPtr + 9#64) .full p0 ∗ ChunkOwn (outPtr + 0x0a#64) .full c ∗ ptsTo (outPtr + 0x2c#64) .full p1)) →
      ∀ (c : Chunk) (p0 p1 : List (BitVec 8)), p0.length = 1 → p1.length = 4 →
        (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full tagLit ∗ ptsTo (outPtr + 9#64) .full p0 ∗
         ChunkOwn (outPtr + 10#64) .full c ∗ ptsTo (outPtr + 44#64) .full p1) ⊢ MessageOwnCt1AckByte outPtr .full { epoch := epoch, payload := ctor c } := by
    intro tagLit ctor heq c p0 p1 hp0 hp1; rw [heq]
    refine pure_sepConj_intro_left hout48 (sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro2 _ p0 p1)))
    exact pure_sepConj_intro_left ⟨hp0, hp1⟩ (by sep_perm)
  have hm38 : ∀ (mid32 p1 : List (BitVec 8)) (idx16 : BitVec 16), mid32.length = 32 → p1.length = 4 →
      (ptsTo (outPtr + 10#64) .full mid32 ∗ ptsToU16 (outPtr + 42#64) .full idx16 ∗ ptsTo (outPtr + 44#64) .full p1) =
        ptsTo (outPtr + 10#64) .full ((mid32 ++ leBytes16 idx16) ++ p1) := by
    intro mid32 p1 idx16 hm32 hp1; unfold ptsToU16; symm
    rw [ptsTo_append (by simp [hm32, hp1, Arm64.leBytes16]), show (mid32 ++ leBytes16 idx16).length = 34 by simp [hm32, Arm64.leBytes16],
        bv_add_ofNat_add, ptsTo_append (by simp [hm32, Arm64.leBytes16]), hm32, bv_add_ofNat_add]; simp [sepConj_assoc]
  have hsp8 : ptsToUninit (ab 0) 24 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1 ∗ ptsToUninit (ab 0 + 9#64) 15) := by
    rw [show (24 : Nat) = 8 + (1 + 15) from rfl, ptsToUninit_add (m := 8) (n := 16) (by decide), ptsToUninit_add (m := 1) (n := 15) (by decide), bv_add_ofNat_add]
  have hre_sp8 : ∀ b : BitVec 8, (ptsToUninit (ab 0) 8 ∗ ptsToU8 (ab 0 + 8#64) .full b ∗ ptsToUninit (ab 0 + 9#64) 15) ⊢ |==> ptsToUninit (ab 0) 24 :=
    fun b => by rw [hsp8]; exact bupd_sepConj (bupd_intro _) (bupd_sepConj (forget_ptsTo _ [b] rfl) (bupd_intro _))
  rcases (by omega : b0.toNat = 0 ∨ b0.toNat = 1 ∨ b0.toNat = 2 ∨ b0.toNat = 3 ∨ b0.toNat = 4 ∨ b0.toNat = 5 ∨ b0.toNat = 6) with
    ht0 | ht1 | ht2 | ht3 | ht4 | ht5 | ht6
  · rcases BitVec.eq_of_toNat_eq (y := 0#8) ht0 with rfl
    ir_branch h1; · exact absurd h1 (by decide)
    ir_sep_rw [hsp0.symm]; ir_enter; ir_branch h2; swap; · exact absurd h2 (by decide)
    ir_enter; ir_undef vUndef; ir_branch h3; swap; · exact absurd h3 (by decide)
    ir_sep_apply hre_alloca; rw [zext64_zext32]
    refine VDec.IR.IRReaches.conseq (by sep_perm) (VDec.IR.IRReaches.materialize_uninit (ab 0) 88 fun stk88 hstk88 => ?_)
    ir_sep_apply (alloca88_split_work (ab 0) stk88 hstk88)
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hB39 0#8 vUndef _ ((stk88.drop 24).take 25) ((stk88.drop 60).take 4) ((stk88.drop 64).take 2)
      { epoch := epoch, payload := .none } (by simp [hstk88]) (by simp [hstk88]) (by simp [hstk88]) (by simp [Message.deserialize, MessageType.tryFromU8]; rfl) ?_)
    intro p1 hp1; unfold MessageOwnCt1AckByte MessageOwn; dsimp only
    let mid32 := (stk88.drop 60).take 4 ++ ((stk88.drop 64).take 2 ++ ([BitVec.truncate 8 vUndef] ++ (stk88.drop 24).take 25))
    let idx16 := BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 0#8 - 5#32))
    let tail39 := 1#8 :: ((mid32 ++ leBytes16 idx16) ++ p1)
    have hm39 : (ptsTo (outPtr + 9#64) .full [1#8] ∗ ptsTo (outPtr + 10#64) .full ((mid32 ++ leBytes16 idx16) ++ p1)) = ptsTo (outPtr + 9#64) .full tail39 := by
      rw [show outPtr + 10#64 = (outPtr + 9#64) + 1#64 by bv_solve]; exact (ptsTo_append (bs1 := [1#8]) (by simp [mid32, hstk88, hp1, Arm64.leBytes16])).symm
    refine pure_sepConj_intro_left hout48 (sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ tail39)))
    refine pure_sepConj_intro_left (by simp [tail39, mid32, hstk88, hp1, Arm64.leBytes16]) ?_
    sep_rw [Entails.of_eq (hm38 mid32 p1 idx16 (by simp [mid32, hstk88]) hp1)]; sep_rw [Entails.of_eq hm39]; sep_perm
  · rcases BitVec.eq_of_toNat_eq (y := 1#8) ht1 with rfl
    ir_branch h1; · exact absurd h1 (by decide)
    ir_sep_rw [hsp0.symm]; ir_enter; ir_branch h2; swap; · exact absurd h2 (by decide)
    ir_enter; ir_undef vUndef; ir_branch h3; · exact absurd h3 (by decide)
    ir_enter; ir_branch h4; · exact absurd h4 (by decide)
    ir_sep_apply hre_alloca; rw [zext64_zext32]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hChunkArm 15 17 (@MessagePayload.hdr spqrPolyApi) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by simp [Message.deserialize, MessageType.tryFromU8]; rfl) (hpack_chunk_ok 1#8 _ fun _ => rfl))
  · rcases BitVec.eq_of_toNat_eq (y := 2#8) ht2 with rfl
    ir_branch h1; · exact absurd h1 (by decide)
    ir_sep_rw [hsp0.symm]; ir_enter; ir_branch h2; swap; · exact absurd h2 (by decide)
    ir_enter; ir_undef vUndef; ir_branch h3; · exact absurd h3 (by decide)
    ir_enter; ir_branch h4; swap; · exact absurd h4 (by decide)
    ir_sep_apply hre_alloca; rw [zext64_zext32]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hChunkArm 26 28 (@MessagePayload.ek spqrPolyApi) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by simp [Message.deserialize, MessageType.tryFromU8]; rfl) (hpack_chunk_ok 2#8 _ fun _ => rfl))
  · rcases BitVec.eq_of_toNat_eq (y := 3#8) ht3 with rfl
    ir_branch h1; · exact absurd h1 (by decide)
    ir_sep_rw [hsp0.symm]; ir_enter; ir_branch h2; · exact absurd h2 (by decide)
    ir_enter; ir_branch h3; · exact absurd h3 (by decide)
    ir_enter; ir_undef vUndef; ir_branch h4; · exact absurd h4 (by decide)
    ir_sep_apply hre_alloca; rw [zext64_zext32]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hChunkArm 5 7 (@MessagePayload.ekCt1Ack spqrPolyApi) (Or.inl ⟨rfl, rfl⟩) (by simp [Message.deserialize, MessageType.tryFromU8]; rfl) (hpack_chunk_ok 3#8 _ fun _ => rfl))
  · rcases BitVec.eq_of_toNat_eq (y := 4#8) ht4 with rfl
    ir_branch h1; · exact absurd h1 (by decide)
    ir_sep_rw [hsp0.symm]; ir_enter; ir_branch h2; · exact absurd h2 (by decide)
    ir_enter; ir_branch h3; · exact absurd h3 (by decide)
    ir_enter; ir_undef vUndef; ir_branch h4; swap; · exact absurd h4 (by decide)
    ir_sep_apply hre_alloca; rw [zext64_zext32]
    refine VDec.IR.IRReaches.conseq (by sep_perm) (VDec.IR.IRReaches.materialize_uninit (ab 0) 88 fun stk88 hstk88 => ?_)
    ir_sep_apply (alloca88_split_work (ab 0) stk88 hstk88)
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hB39 4#8 vUndef _ ((stk88.drop 24).take 25) ((stk88.drop 60).take 4) ((stk88.drop 64).take 2)
      { epoch := epoch, payload := .ct1Ack true } (by simp [hstk88]) (by simp [hstk88]) (by simp [hstk88]) (by simp [Message.deserialize, MessageType.tryFromU8]; rfl) ?_)
    intro p1 hp1; unfold MessageOwnCt1AckByte; simp only [↓reduceIte]
    let mid32 := (stk88.drop 60).take 4 ++ ((stk88.drop 64).take 2 ++ ([BitVec.truncate 8 vUndef] ++ (stk88.drop 24).take 25))
    let idx16 := BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 4#8 - 5#32))
    let tail38 := (mid32 ++ leBytes16 idx16) ++ p1
    refine pure_sepConj_intro_left hout48 (sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ tail38)))
    refine pure_sepConj_intro_left (by simp [tail38, mid32, hstk88, hp1, Arm64.leBytes16]) ?_
    sep_rw [Entails.of_eq (hm38 mid32 p1 idx16 (by simp [mid32, hstk88]) hp1)]; unfold ptsToU8; sep_perm
  · rcases BitVec.eq_of_toNat_eq (y := 5#8) ht5 with rfl
    ir_branch h1; swap; · exact absurd h1 (by decide)
    ir_sep_rw [hsp0.symm]; ir_enter; ir_branch h2; · exact absurd h2 (by decide)
    ir_sep_rw [hsp8]; ir_enter; ir_steps; ir_branch h3; swap; · exact absurd h3 (by decide)
    ir_enter; ir_branch h4; swap; · exact absurd h4 (by decide)
    ir_enter; ir_branch h5; · exact absurd h5 (by decide)
    ir_sep_apply (hre_sp8 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 5#8)))); ir_sep_apply hre_alloca; rw [zext64_zext32]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hChunkArm 21 23 (@MessagePayload.ct1 spqrPolyApi) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by simp [Message.deserialize, MessageType.tryFromU8]; rfl) (hpack_chunk_ok 5#8 _ fun _ => rfl))
  · rcases BitVec.eq_of_toNat_eq (y := 6#8) ht6 with rfl
    ir_branch h1; swap; · exact absurd h1 (by decide)
    ir_sep_rw [hsp0.symm]; ir_enter; ir_branch h2; · exact absurd h2 (by decide)
    ir_sep_rw [hsp8]; ir_enter; ir_steps; ir_branch h3; swap; · exact absurd h3 (by decide)
    ir_enter; ir_branch h4; swap; · exact absurd h4 (by decide)
    ir_enter; ir_branch h5; swap; · exact absurd h5 (by decide)
    ir_sep_apply (hre_sp8 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 6#8)))); ir_sep_apply hre_alloca; rw [zext64_zext32]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hChunkArm 31 33 (@MessagePayload.ct2 spqrPolyApi) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (by simp [Message.deserialize, MessageType.tryFromU8]; rfl) (hpack_chunk_ok 6#8 _ fun _ => rfl))

/-- Verification of `Message::deserialize` (`spqrMessageDeserializeAtom`). -/
theorem spqr_message_deserialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hpl : SpqrMsgFmtPlacement pl)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hfmt : ∀ argsPtr valPtr sretFmtPtr val pa sa, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id) argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN))
    (hdealloc : ∀ fmtPtr cap pa sa, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN)) :
    AbiCallOk onExit (pl.atomAddr spqrMessageDeserializeAtom.id) ctx
      (messageDeserializeSpec m.Heap outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN)) := by
  refine AbiCallOk.conseq
    (spec := messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN))
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (spqr_message_deserialize_atom_ct1AckByte_ok m hpl outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN fmtStN deallocStN hcode hfmt hdealloc)
  dsimp only [messageDeserializeCt1AckByteSpec, messageDeserializeSpec]
  refine sepExists_elim fun pa' => sepExists_elim fun sa' => Entails.trans ?_ (sepExists_intro2 _ pa' sa')
  sep_rw [messageDeserializeOutOwnCt1AckByte_to_outOwn outPtr .full (Message.deserialize spqrPolyApi epoch rem)]
  sep_cancel

end LibsignalBinary.Proofs.Spqr.MsgDeserialize
