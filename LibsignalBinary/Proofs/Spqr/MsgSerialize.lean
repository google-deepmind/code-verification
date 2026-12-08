/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrMsgSerDecomp

/-!
# SPQR v1.6.0 `Message::serialize` Verification (`LibsignalBinary.Proofs.Spqr.MsgSerialize`)

Proves `0-sorry` `AbiCallOk` contracts in `LibsignalBinary` for **EXPORT**
`spqrMessageSerializeSym` (`Message::serialize`, `spqrMessageSerializeAtom`) via `ProofLib.VDec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.MsgSerialize

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU16 ptsToU64 ptsToUninit sepExists_intro
  sepConj_mono_right pure_sepConj_intro_left ptsTo_append ptsToUninit_add
  ptsTo_uninit_of_full affine_elim CodeAtomLoaded)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec doReserveGrowSpec rawVecGrowCapGen)
open CryptoVerification.LibsignalSpqrV1 (Chunk Message MessageType spqrPolyApi
  encode_chunk encodeVarint)
open LibsignalBinary.Proofs.Spqr.Defs (spqrMessageSerializeSym SpqrByteVecOwn ChunkOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrFinishGrowAtom spqrDoReserveAtom
  ptsToU64_pair_eq spqr_do_reserve_grow_atom_ok)
open LibsignalBinary.Proofs.Spqr.MsgVarint (spqrEncodeVarintAtom SpqrMsgVecCapOwn
  spqrEncodeVarintReserveSpec encodeVarint_len_bounds spqr_encode_varint_reserve_atom_ok)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (spqrMessageSerializeAtom SpqrMsgFmtPlacement
  SpqrMsgFmtCodeCtx bv_add_ofNat_eq uninit_split_at rawVecGrowCapGen_40_to_80)
open GeneratedLean.VDec.SpqrMsgSerDecomp (spqrMsgSerMachCFG spqrMsgSerHints spqrMsgSerIR
  spqrMsgSer_decompiled spqrMsgSer_all64 spqrMsgSer_noVen_at)
open VDec.IR (CalleeEnv IRReaches AllocaBaseBoundsOk allocasUninit)
open VDec.Lift (abiCallSpec abiCallPostSret calleeEnvOfList calleeAbiEnv_5 calleeEntryOk_abi
  calleeEntryOk_abi_atom irFnOkWith_abiSret2
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds)

/-! ## 1. Contract 1 (EXPORT): `Message::serialize` (`spqrMessageSerializeSym`) -/

@[expose] def msgSerializePhysNeed : Nat := mallocPhysCost 40 + reallocPhysCost 80
@[expose] def msgSerializeSlotsNeed : Nat := mallocSlotsCost 40 + reallocSlotsCost 80

@[expose] def spqrMessageSerializeSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max allocStackNeed (112 + reallocStackNeed)
  pre := fun rb => ⌜rb.x0 = msgPtr ∧ rb.x1.truncate 32 = index ∧ rb.x8 = sretPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgSerializePhysNeed ≤ physAvail ∧ msgSerializeSlotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ MessageOwn msgPtr dqMsg msg ∗ heap physAvail slotsAvail
  post := fun _ _ => ∃ₛ physAfter slotsAfter : Nat,
    ⌜physAvail - msgSerializePhysNeed ≤ physAfter ∧ slotsAvail - msgSerializeSlotsNeed ≤ slotsAfter⌝ ∗
    SpqrByteVecOwn block sretPtr .full (msg.serialize index) ∗ MessageOwn msgPtr dqMsg msg ∗ heap physAfter slotsAfter

#derive_abi_frames spqrMessageSerializeSpec

private def mserCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pa0 sa0 asn rsn : Nat) : CalleeEnv :=
  calleeEnvOfList pl spqrMsgSerMachCFG.symSigs [
    fun s => s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa0 sa0 asn),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False,
    fun s => ∃ selfPtr oldPtr bs pa sa,
      s = abiCallSpec 5 0 (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr 1 1 40 bs pa sa rsn),
    fun s => ∃ val vecPtr bufPtr bs,
      s = abiCallSpec 2 1 (spqrEncodeVarintReserveSpec val vecPtr bufPtr 40 bs)
  ]

private theorem cap_own_pack {vecPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hv24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length ≤ 40)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + 40 ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full 40#64 ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (40 - bs.length)) ⊢
    SpqrMsgVecCapOwn vecPtr bufPtr 40 bs := by
  unfold SpqrMsgVecCapOwn; simp only [show (40 : Nat) ≠ 0 by decide, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hv24, hlen, by decide, hbufNe, hbufBd⟩ (by sep_perm)

private theorem alloca_forget_24 (a : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗ ptsToU64 (a + 16#64) .full w2) ⊢
      |==> ptsToUninit a 24 := by
  have heq : (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗ ptsToU64 (a + 16#64) .full w2) =
      ptsTo a .full ((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) := by
    dsimp [ptsToU64]
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 w0 ++ leBytes64 w1).length = 16 from rfl,
      ptsTo_append (by simp [leBytes64]), show (leBytes64 w0).length = 8 from rfl]
    simp only [AtomSep.sepConj_assoc]
  rw [heq]; exact ptsTo_uninit_of_full a _

set_option hygiene false in
local macro "mser_unit_arm" tagLit:term:max : tactic => `(tactic| {
  dsimp only; ir_exists tail; ir_pure_left htail; ir_steps
  repeat (first
    | (refine IRReaches.conseq ?_ (hclose_u $tagLit tail htail
        (by unfold MessageOwn; rw [hpay]; dsimp only; refine pure_sepConj_intro_left hmsg48 (sepConj_mono_right _ ?_)
            refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail (by sep_perm))
        (by simp [Message.serialize, hpay, MessageType.from_payload, MessageType.toU8, bs2, bs1, encodeVarint]));
       dsimp only [pa1, sa1, bs2]; sep_perm)
    | (ir_branch hbr <;> first | exact kill_br hbr | exact kill_br' hbr | exact kill_br_not hbr | exact kill_br_not' hbr | (exfalso; exact absurd hbr (by decide)) | (ir_enter; ir_steps))
    | (ir_enter; ir_steps)) })

set_option hygiene false in
local macro "mser_chunk_arm" tagLit:term:max : tactic => `(tactic| {
  dsimp only; ir_exists p0; ir_exists p1; ir_pure_left hp01; ir_steps
  repeat (first
    | (refine IRReaches.conseq ?_ (hB21 bufPtr pa1 sa1 bs2 p0 p1 $tagLit c hmsg48 hbs2_le hbufNe hbufBd hpa1_r hpa1_b hsa1_r hsa1_b
        (by unfold MessageOwn; rw [hpay]; dsimp only; apply AtomSep.pure_sepConj_elim_left; intro hm; refine pure_sepConj_intro_left hm (sepConj_mono_right _ ?_)
            refine Entails.trans ?_ (sepExists_intro _ p0); refine Entails.trans ?_ (sepExists_intro _ p1); exact pure_sepConj_intro_left hp01 (by sep_perm))
        (by simp [Message.serialize, hpay, MessageType.from_payload, MessageType.toU8, bs2, bs1, encodeVarint]));
       dsimp only [pa1, sa1, bs2]; sep_perm)
    | (ir_branch hbr <;> first | exact kill_br hbr | exact kill_br' hbr | exact kill_br_not hbr | exact kill_br_not' hbr | (exfalso; exact absurd hbr (by decide)) | (ir_enter; ir_steps))
    | (ir_enter; ir_steps)) })

set_option maxHeartbeats 600000 in
theorem spqr_message_serialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (pa0 sa0 allocStackNeed reallocStackNeed : Nat) (hpl : SpqrMsgFmtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageSerializeAtom pl) (hcode_ev : ctx ⊢ CodeAtomLoaded spqrEncodeVarintAtom pl)
    (hcode_dr : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ oldPtr curBs oldReq pa sa, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr curBs oldReq pa sa reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrMessageSerializeAtom.id) ctx
      (spqrMessageSerializeSpec m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0 allocStackNeed reallocStackNeed) := by
  let mcs := Nat.max allocStackNeed (112 + reallocStackNeed)
  have hcallees : VDec.Lift.CalleeAbiEnv onExit spqrMessageSerializeAtom pl ctx mcs
      spqrMsgSerMachCFG.symSigs (mserCallees pl m pa0 sa0 allocStackNeed reallocStackNeed) :=
    calleeAbiEnv_5
      (calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) (argCount := 2) (retCount := 1) rfl
        (spqrMsgSer_noVen_at pl [0x30] (by intro off ho; simp at ho; subst ho; exact hpl.ven_mser_30))
        fun _ hs => ⟨_, hs, {}, by dsimp [rdlAllocSpec, mcs]; exact Nat.le_max_left _ _, halloc pa0 sa0⟩)
      (calleeEntryOk_abi (symId := 1) (symName := rustNoAllocShimSym) (argCount := 0) (retCount := 0) rfl
        (spqrMsgSer_noVen_at pl [0x20] (by intro off ho; simp at ho; subst ho; exact hpl.ven_mser_20))
        fun _ hs => ⟨_, hs, {}, Nat.zero_le _, hshim⟩)
      (calleeEntryOk_abi (symId := 2) (symName := "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7_") (argCount := 1) (retCount := 1) rfl
        (spqrMsgSer_noVen_at pl [0xf4, 0x108] (by intro off ho; rcases by simpa using ho with rfl | rfl; exact hpl.ven_mser_f4; exact hpl.ven_mser_108))
        fun _ h => False.elim h)
      (calleeEntryOk_abi_atom (symId := 3) (calleeId := spqrDoReserveAtom.id) (argCount := 5) (retCount := 0) rfl
        (spqrMsgSer_noVen_at pl [0x1a0] (by intro off ho; simp at ho; subst ho; exact hpl.ven_mser_1a0))
        fun _ ⟨sp, op, bs, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [doReserveGrowSpec, mcs]; exact Nat.le_max_right _ _,
          spqr_do_reserve_grow_atom_ok m sp op 1 1 40 bs pa sa reallocStackNeed hcode_dr hcode_fg
            hpl.ven_do_res_54 hpl.ven_fg_58 (fun oldReq => hrealloc op bs oldReq pa sa)⟩)
      (calleeEntryOk_abi_atom (symId := 4) (calleeId := spqrEncodeVarintAtom.id) (argCount := 2) (retCount := 1) rfl
        (spqrMsgSer_noVen_at pl [0x50, 0x5c, 0x124] (by intro off ho; rcases by simpa using ho with rfl | rfl | rfl; exact hpl.ven_mser_50; exact hpl.ven_mser_5c; exact hpl.ven_mser_124))
        fun _ ⟨val, vp, bp, bs, hs⟩ => ⟨_, hs, {}, by dsimp [spqrEncodeVarintReserveSpec, mcs]; exact Nat.le_trans (by omega) (Nat.le_max_right _ _),
          spqr_encode_varint_reserve_atom_ok val vp bp 40 bs hcode_ev⟩)
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds spqrMessageSerializeAtom
    spqrMsgSerMachCFG spqrMsgSerHints spqrMsgSerIR (mserCallees pl m pa0 sa0 allocStackNeed reallocStackNeed) _ 2 0 mcs
    hcode spqrMsgSer_decompiled spqrMsgSer_all64 rfl rfl rfl rfl {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  apply irFnOkWith_abiSret2; intro ab sret x0 x1 hab
  have ha24 : (ab 0).toNat + 24 ≤ 2 ^ 64 := Nat.le_trans (hab 0 24 rfl).2 (by decide)
  dsimp only [spqrMessageSerializeSpec]; ir_pure_left ⟨hx0, hx1_32, hsret, hsret24, hpa0, hsa0⟩
  subst x0 sret
  let tpost := abiCallPostSret
    (spqrMessageSerializeSpec m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0 allocStackNeed reallocStackNeed)
    [.i64 sretPtr, .i64 msgPtr, .i64 x1] 0
  let post := fun rv => tpost rv ∗ allocasUninit ab spqrMsgSerIR.allocas 0
  change IRReaches spqrMsgSerIR (mserCallees pl m pa0 sa0 allocStackNeed reallocStackNeed) ab post 0 _ _ (tailPost := tpost)
  -- B25: epilogue
  have hB25 : ∀ (capF paF saF : Nat) (ptrF spLenW : BitVec 64) (outBs : List (BitVec 8)),
      0 < capF → capF < 2 ^ 63 → outBs.length ≤ capF → ptrF ≠ 0#64 → ptrF.toNat + capF ≤ 2 ^ 64 →
      pa0 - msgSerializePhysNeed ≤ paF → sa0 - msgSerializeSlotsNeed ≤ saF →
      outBs = msg.serialize index →
      IRReaches spqrMsgSerIR (mserCallees pl m pa0 sa0 allocStackNeed reallocStackNeed) ab post 25
        [.i64 sretPtr, .i64 (BitVec.ofNat 64 outBs.length)]
        (ptsToU64 (ab 0) .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (ab 0 + 8#64) .full ptrF ∗
         ptsToU64 (ab 0 + 16#64) .full spLenW ∗ ptsToUninit sretPtr 24 ∗
         ptsTo ptrF .full outBs ∗ ptsToUninit (ptrF + BitVec.ofNat 64 outBs.length) (capF - outBs.length) ∗
         m.Block ptrF capF ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap paF saF) (tailPost := tpost) := by
    intro capF paF saF ptrF spLenW outBs hcp hc63 hle hne hbd hpa hsa hout
    have hpair : (ptsToU64 (ab 0) .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (ab 0 + 8#64) .full ptrF) =
        ptsTo (ab 0) .full (leBytes128 (ptrF ++ BitVec.ofNat 64 capF)) := by
      rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (ab 0)]
    have hsret_sp : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
      ptsToUninit_add (m := 16) (n := 8) (by decide)
    ir_sep_rw [hpair]; ir_sep_rw [hsret_sp]; ir_enter; ir_step_mem
    ir_sep_rw [hpair.symm]
    ir_sep_apply (alloca_forget_24 (ab 0) (BitVec.ofNat 64 capF) ptrF spLenW)
    ir_steps
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rfl : 0 + 16 ≤ (leBytes128 (ptrF ++ BitVec.ofNat 64 capF)).length),
        List.drop_zero, show List.take 16 (leBytes128 (ptrF ++ BitVec.ofNat 64 capF)) = leBytes128 (ptrF ++ BitVec.ofNat 64 capF) from List.take_of_length_le (by rfl)]
    have hsr : ptsTo sretPtr .full (leBytes128 (ptrF ++ BitVec.ofNat 64 capF)) =
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (sretPtr + 8#64) .full ptrF) := by
      rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq sretPtr]
    rw [hsr]
    have hvec : (ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (sretPtr + 8#64) .full ptrF ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsTo ptrF .full outBs ∗
        ptsToUninit (ptrF + BitVec.ofNat 64 outBs.length) (capF - outBs.length) ∗ m.Block ptrF capF) ⊢
        SpqrByteVecOwn m.Block sretPtr .full (msg.serialize index) := by
      subst hout; unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ capF); refine Entails.trans ?_ (sepExists_intro _ ptrF)
      simp only [show capF ≠ 0 by omega, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨hsret24, hle, hc63, hne, hbd⟩ (by sep_perm)
    dsimp only [post, tpost, abiCallPostSret, spqrMessageSerializeSpec, allocasUninit, spqrMsgSerIR]
    simp only []
    have hex : (SpqrByteVecOwn m.Block sretPtr .full (msg.serialize index) ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap paF saF) ⊢
        ∃ₛ pa' sa', ⌜pa0 - msgSerializePhysNeed ≤ pa' ∧ sa0 - msgSerializeSlotsNeed ≤ sa'⌝ ∗
          SpqrByteVecOwn m.Block sretPtr .full (msg.serialize index) ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa' sa' := by
      refine Entails.trans ?_ (sepExists_intro _ paF); refine Entails.trans ?_ (sepExists_intro _ saF)
      exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl
    sep_rw [hvec]; sep_rw [hex]; sep_perm
  -- B24: unit payload tail
  have hB24 : ∀ (bufPtr : BitVec 64) (pa1 sa1 : Nat) (bs2 : List (BitVec 8)) (tag : BitVec 8),
      bs2.length ≤ 21 → bufPtr ≠ 0#64 → bufPtr.toNat + 40 ≤ 2 ^ 64 →
      pa0 - msgSerializePhysNeed ≤ pa1 → sa0 - msgSerializeSlotsNeed ≤ sa1 →
      bs2 ++ [tag] = msg.serialize index →
      IRReaches spqrMsgSerIR (mserCallees pl m pa0 sa0 allocStackNeed reallocStackNeed) ab post 24
        [.i64 (BitVec.ofNat 64 bs2.length), .i64 (tag.zeroExtend 64), .i64 sretPtr]
        (ptsToU64 (ab 0) .full 40#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs2.length) ∗ ptsToUninit sretPtr 24 ∗
         ptsTo bufPtr .full bs2 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs2.length) (40 - bs2.length) ∗
         m.Block bufPtr 40 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa1 sa1) (tailPost := tpost) := by
    intro bufPtr pa1 sa1 bs2 tag hbs2 hbufNe hbufBd hpa hsa hser
    rw [uninit_split_at bufPtr bs2.length 1 40 (by omega) (by decide)]
    ir_enter; ir_steps
    have htr : (tag.zeroExtend 64).truncate 8 = tag := by bv_solve
    rw [htr, bv_add_ofNat_eq (by omega : bs2.length + 1 < 2 ^ 64)]
    dsimp only [ptsToU8]
    ir_sep_rw [(ptsTo_append (addr := bufPtr) (bs1 := bs2) (bs2 := [tag]) (by simp; omega)).symm]
    have hlen : (bs2 ++ [tag]).length = bs2.length + 1 := by simp
    rw [← hlen]
    exact IRReaches.conseq (by sep_perm)
      (hB25 40 pa1 sa1 bufPtr (BitVec.ofNat 64 bs2.length) (bs2 ++ [tag])
        (by decide) (by decide) (by omega) hbufNe hbufBd hpa hsa hser)
  -- B21: chunk payload tail (B21 -> B27/B22 -> B25)
  have hB21 : ∀ (bufPtr : BitVec 64) (pa1 sa1 : Nat) (bs2 p0 p1 : List (BitVec 8)) (tag : BitVec 8) (c : Chunk),
      msgPtr.toNat + 0x30 ≤ 2 ^ 64 → bs2.length ≤ 21 → bufPtr ≠ 0#64 → bufPtr.toNat + 40 ≤ 2 ^ 64 →
      reallocPhysCost 80 ≤ pa1 → pa0 - msgSerializePhysNeed ≤ pa1 - reallocPhysCost 80 →
      reallocSlotsCost 80 ≤ sa1 → sa0 - msgSerializeSlotsNeed ≤ sa1 - reallocSlotsCost 80 →
      ((⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗
        ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢
        MessageOwn msgPtr dqMsg msg) →
      encode_chunk (P := spqrPolyApi) c (bs2 ++ [tag]) = msg.serialize index →
      IRReaches spqrMsgSerIR (mserCallees pl m pa0 sa0 allocStackNeed reallocStackNeed) ab post 21
        [.i64 msgPtr, .i64 (BitVec.ofNat 64 bs2.length), .i64 (tag.zeroExtend 64), .i64 sretPtr]
        (ptsToU64 (ab 0) .full 40#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs2.length) ∗ ptsToUninit sretPtr 24 ∗
         ptsTo bufPtr .full bs2 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs2.length) (40 - bs2.length) ∗ m.Block bufPtr 40 ∗
         ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
         ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗ m.Heap pa1 sa1) (tailPost := tpost) := by
    intro bufPtr pa1 sa1 bs2 p0 p1 tag c hmsg48 hbs2 hbufNe hbufBd hpa_r hpa_b hsa_r hsa_b hrepack hser
    unfold ChunkOwn; ir_pure_left _
    have ha2a : (msgPtr + 0x0a#64) + 0x20#64 = msgPtr + 0x2a#64 := by bv_solve
    rw [ha2a, uninit_split_at bufPtr bs2.length 1 40 (by omega) (by decide)]
    ir_enter; ir_steps
    have htr : (tag.zeroExtend 64).truncate 8 = tag := by bv_solve
    rw [htr, bv_add_ofNat_eq (by omega : bs2.length + 1 < 2 ^ 64)]
    dsimp only [ptsToU8]
    ir_sep_rw [(ptsTo_append (addr := bufPtr) (bs1 := bs2) (bs2 := [tag]) (by simp; omega)).symm]
    let bs3 := encodeVarint (c.index.zeroExtend 64) (bs2 ++ [tag])
    have hbs3_le32 : bs3.length ≤ 32 := by
      have hb := encodeVarint_len_bounds (c.index.zeroExtend 64) (bs2 ++ [tag]); simp only [bs3, List.length_append, List.length_cons, List.length_nil] at hb ⊢; omega
    have hlen1 : (bs2 ++ [tag]).length = bs2.length + 1 := by simp
    rw [← hlen1]; ir_sep_apply (cap_own_pack ha24 (bs := bs2 ++ [tag]) (by omega) hbufNe hbufBd)
    ir_call (spqrEncodeVarintReserveSpec (c.index.zeroExtend 64) (ab 0) bufPtr 40 (bs2 ++ [tag])) with rv3
    · dsimp only [SpqrMsgVecCapOwn]; simp only [show (40 : Nat) ≠ 0 by decide, ↓reduceIte]
      ir_pure_left _
      have hB22 : ∀ (capF paF saF : Nat) (ptrF : BitVec 64),
          bs3.length + 32 ≤ capF → capF < 2 ^ 63 → ptrF ≠ 0#64 → ptrF.toNat + capF ≤ 2 ^ 64 →
          pa0 - msgSerializePhysNeed ≤ paF → sa0 - msgSerializeSlotsNeed ≤ saF →
          IRReaches spqrMsgSerIR (mserCallees pl m pa0 sa0 allocStackNeed reallocStackNeed) ab post 22
            [.i64 msgPtr, .i64 (BitVec.ofNat 64 bs3.length), .i64 sretPtr]
            (ptsToU64 (ab 0) .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (ab 0 + 8#64) .full ptrF ∗
             ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs3.length) ∗ ptsToUninit sretPtr 24 ∗
             ptsTo ptrF .full bs3 ∗ ptsToUninit (ptrF + BitVec.ofNat 64 bs3.length) (capF - bs3.length) ∗ m.Block ptrF capF ∗
             ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
             ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList ∗ ptsToU16 (msgPtr + 0x2a#64) dqMsg c.index ∗
             ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗ m.Heap paF saF) (tailPost := tpost) := by
        intro capF paF saF ptrF hfitF hcapF63 hptrNe hptrBd hpaF hsaF
        have hd32 : c.data.toList.length = 32 := c.data.2
        let d0 := c.data.toList.take 16; let d1 := c.data.toList.drop 16
        have hd0 : d0.length = 16 := by simp [d0, hd32]
        have hd1 : d1.length = 16 := by simp [d1, hd32]
        have hsplit_c : ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList = (ptsTo (msgPtr + 0x0a#64) dqMsg d0 ∗ ptsTo (msgPtr + 0x1a#64) dqMsg d1) := by
          conv => lhs; rw [← List.take_append_drop 16 c.data.toList]
          rw [ptsTo_append (by rw [hd0, hd1]; decide), hd0, BitVec.add_assoc]; rfl
        have hsp32 : ptsToUninit (ptrF + BitVec.ofNat 64 bs3.length) 32 =
            (ptsToUninit (ptrF + BitVec.ofNat 64 bs3.length) 16 ∗ ptsToUninit (ptrF + BitVec.ofNat 64 bs3.length + 16#64) 16) :=
          ptsToUninit_add (m := 16) (n := 16) (by decide)
        rw [hsplit_c, uninit_split_at ptrF bs3.length 32 capF hfitF hcapF63, hsp32]
        ir_enter; ir_steps
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ d0.length),
            AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ d1.length)]
        simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hd0), List.take_of_length_le (Nat.le_of_eq hd1)]
        have hd01 : (ptsTo (ptrF + BitVec.ofNat 64 bs3.length) .full d0 ∗ ptsTo (ptrF + BitVec.ofNat 64 bs3.length + 16#64) .full d1) =
            ptsTo (ptrF + BitVec.ofNat 64 bs3.length) .full c.data.toList := by
          have h := (ptsTo_append (addr := ptrF + BitVec.ofNat 64 bs3.length) (dq := .full) (bs1 := d0) (bs2 := d1) (by omega)).symm
          rw [hd0, show d0 ++ d1 = c.data.toList from List.take_append_drop 16 c.data.toList] at h; exact h
        ir_sep_rw [hd01]
        rw [bv_add_ofNat_eq (by omega : bs3.length + 32 < 2 ^ 64)]
        ir_sep_rw [(ptsTo_append (addr := ptrF) (bs1 := bs3) (bs2 := c.data.toList) (Nat.le_trans (by rw [hd32]; omega : _ ≤ 64) (by decide))).symm]
        ir_sep_rw [hsplit_c.symm]
        have hc_own : (ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList ∗ ptsToU16 (msgPtr + 0x2a#64) dqMsg c.index) ⊢ ChunkOwn (msgPtr + 0x0a#64) dqMsg c := by
          unfold ChunkOwn; rw [ha2a]
          exact pure_sepConj_intro_left (by rw [BitVec.toNat_add, show (0x0a#64 : BitVec 64).toNat = 10 from rfl, Nat.mod_eq_of_lt (by omega)]; omega) Entails.rfl
        have hpack_msg : (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
            ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList ∗ ptsToU16 (msgPtr + 0x2a#64) dqMsg c.index ∗
            ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg := by
          refine Entails.trans ?_ (Entails.trans (pure_sepConj_intro_left hmsg48 Entails.rfl) hrepack)
          sep_rw [hc_own]; sep_perm
        have hout_len : (bs3 ++ c.data.toList).length = bs3.length + 32 := by rw [List.length_append, hd32]
        rw [← hout_len]
        exact IRReaches.conseq (by sep_rw [hpack_msg]; sep_perm)
          (hB25 capF paF saF ptrF (BitVec.ofNat 64 bs3.length) (bs3 ++ c.data.toList)
            (by omega) hcapF63 (by rw [hout_len]; exact hfitF) hptrNe hptrBd hpaF hsaF hser)
      ir_steps; ir_branch hls
      · ir_enter
        have hgrow80 : rawVecGrowCapGen 1 40 ((BitVec.ofNat 64 bs3.length).toNat + (BitVec.zeroExtend 64 32#32).toNat) = 80 := by
          change rawVecGrowCapGen 1 40 ((BitVec.ofNat 64 bs3.length).toNat + 32) = 80
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact rawVecGrowCapGen_40_to_80 (bs3.length + 32) (by omega)
        ir_call (doReserveGrowSpec m.Heap m.Block (ab 0) bufPtr 1 1 40 bs3 pa1 sa1 reallocStackNeed)
        · simp only [show encodeVarint (c.index.zeroExtend 64) (bs2 ++ [tag]) = bs3 from rfl, hgrow80, Nat.one_mul]
          ir_exists newPtr; ir_pure_left ⟨hne_new, _, _, hbd_new⟩; ir_steps
          exact IRReaches.conseq (by sep_perm)
            (hB22 80 (pa1 - reallocPhysCost 80 + freePhysRefund 40) (sa1 - reallocSlotsCost 80) newPtr
              (by omega) (by decide) hne_new hbd_new (by omega) hsa_b)
        · refine ⟨rfl, by omega, by decide, by decide, by decide, by decide, by decide, by decide, hbufNe,
            by change bs3.length ≤ 40; omega,
            by rw [Nat.one_mul, show encodeVarint (c.index.zeroExtend 64) (bs2 ++ [tag]) = bs3 from rfl, hgrow80]; decide,
            by rw [Nat.one_mul, show encodeVarint (c.index.zeroExtend 64) (bs2 ++ [tag]) = bs3 from rfl, hgrow80]; exact hpa_r,
            by rw [Nat.one_mul, show encodeVarint (c.index.zeroExtend 64) (bs2 ++ [tag]) = bs3 from rfl, hgrow80]; exact hsa_r⟩
      · have hbs3_le8 : bs3.length ≤ 8 := by
          ir_bv at hls
          simp only [show encodeVarint (c.index.zeroExtend 64) (bs2 ++ [tag]) = bs3 from rfl,
            Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hls
          have hsub : (40#64 - BitVec.ofNat 64 bs3.length).toNat = 40 - bs3.length := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; change bs3.length ≤ 40; omega),
                BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hne : (40#64 - BitVec.ofNat 64 bs3.length).toNat ≠ 31 := fun h =>
            hls.2 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
          have hge : 31 ≤ (40#64 - BitVec.ofNat 64 bs3.length).toNat := hls.1
          rw [hsub] at hne hge; omega
        exact IRReaches.conseq (by sep_perm) (hB22 40 pa1 sa1 bufPtr (by omega) (by decide) hbufNe hbufBd (by omega) (by omega))
    · exact ⟨rfl, rfl, by change bs3.length ≤ 40; omega⟩
  -- B0: shim + alloc(40, 1)
  ir_enter
  ir_call rustNoAllocShimSpec
  · ir_steps
    ir_call (rdlAllocSpec m.Heap m.Block pa0 sa0 allocStackNeed) with bufPtr
    · ir_pure_left ⟨hbufNe, _, _, hbufBd⟩; ir_steps; ir_branch hnull
      · exfalso; exact hbufNe (by simpa using hnull)
      · -- B1: init Vec {40, bufPtr, 1}, write 1#8, encode epoch & index, dispatch tag
        dsimp only [allocasUninit, spqrMsgSerIR, MessageOwn]; ir_pure_left hmsg48
        simp only [show (BitVec.zeroExtend 64 40#32).toNat = 40 from rfl]
        have ha_sp : ptsToUninit (ab 0) 24 = (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8) :=
          ptsToUninit_add (m := 16) (n := 8) (by decide)
        have hb_sp : ptsToUninit bufPtr 40 = (ptsToUninit bufPtr 1 ∗ ptsToUninit (bufPtr + 1#64) 39) :=
          ptsToUninit_add (m := 1) (n := 39) (by decide)
        ir_sep_rw [ha_sp]; ir_sep_rw [hb_sp]; ir_enter; ir_steps
        simp only [show (BitVec.zeroExtend 64 40#32 : BitVec 64) = 40#64 from rfl,
          show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
        dsimp only [ptsToU8]
        ir_sep_apply (cap_own_pack ha24 (bs := [1#8]) (by decide) hbufNe hbufBd)
        let bs1 := encodeVarint msg.epoch [1#8]
        have hbs1_le : bs1.length ≤ 11 := by have := (encodeVarint_len_bounds msg.epoch [1#8]).2; simp at this; exact this
        ir_call (spqrEncodeVarintReserveSpec msg.epoch (ab 0) bufPtr 40 [1#8]) with rv1
        · ir_steps
          rw [show (x1.truncate 32).zeroExtend 64 = index.zeroExtend 64 by rw [hx1_32]]
          let bs2 := encodeVarint (index.zeroExtend 64) bs1
          have hbs2_le : bs2.length ≤ 21 := by have := (encodeVarint_len_bounds (index.zeroExtend 64) bs1).2; dsimp only [bs2]; omega
          have hne40 : BitVec.ofNat 64 (encodeVarint (index.zeroExtend 64) bs1).length ≠ 40#64 := fun h => by
            have ht := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change bs2.length < 2 ^ 64; omega)] at ht; change bs2.length = 40 at ht; omega
          ir_call (spqrEncodeVarintReserveSpec (index.zeroExtend 64) (ab 0) bufPtr 40 bs1) with rv2
          · dsimp only [SpqrMsgVecCapOwn]; simp only [show (40 : Nat) ≠ 0 by decide, ↓reduceIte]
            ir_pure_left _
            let pa1 := pa0 - mallocPhysCost 40; let sa1 := sa0 - mallocSlotsCost 40
            have hpa1_r : reallocPhysCost 80 ≤ pa1 := by dsimp [pa1, msgSerializePhysNeed] at hpa0 ⊢; omega
            have hpa1_b : pa0 - msgSerializePhysNeed ≤ pa1 - reallocPhysCost 80 := by dsimp [pa1, msgSerializePhysNeed] at hpa0 ⊢; omega
            have hsa1_r : reallocSlotsCost 80 ≤ sa1 := by dsimp [sa1, msgSerializeSlotsNeed] at hsa0 ⊢; omega
            have hsa1_b : sa0 - msgSerializeSlotsNeed ≤ sa1 - reallocSlotsCost 80 := by dsimp [sa1, msgSerializeSlotsNeed] at hsa0 ⊢; omega
            have hclose_u : ∀ (tag : BitVec 8) (tail : List (BitVec 8)), tail.length = 39 →
                ((ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg tail) ⊢ MessageOwn msgPtr dqMsg msg) →
                bs2 ++ [tag] = msg.serialize index →
                IRReaches spqrMsgSerIR (mserCallees pl m pa0 sa0 allocStackNeed reallocStackNeed) ab post 24
                  [.i64 (BitVec.ofNat 64 bs2.length), .i64 (tag.zeroExtend 64), .i64 sretPtr]
                  (ptsToU64 (ab 0) .full 40#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                   ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs2.length) ∗ ptsToUninit sretPtr 24 ∗
                   ptsTo bufPtr .full bs2 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs2.length) (40 - bs2.length) ∗
                   m.Block bufPtr 40 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗
                   ptsTo (msgPtr + 9#64) dqMsg tail ∗ m.Heap pa1 sa1) (tailPost := tpost) := fun tag tail _ hr hser =>
              IRReaches.conseq (by sep_rw [hr]; sep_perm) (hB24 bufPtr pa1 sa1 bs2 tag hbs2_le hbufNe hbufBd (by omega) (by omega) hser)
            let kill_br : ∀ {P : Prop}, (BitVec.ofNat 64 bs2.length == 40#64) = true → P := fun h =>
              False.elim (hne40 (beq_iff_eq.mp h))
            let kill_br' : ∀ {P : Prop}, (40#64 == BitVec.ofNat 64 bs2.length) = true → P := fun h =>
              False.elim (hne40.symm (beq_iff_eq.mp h))
            let kill_br_not : ∀ {P : Prop}, (!(BitVec.ofNat 64 bs2.length == 40#64)) = false → P := fun h =>
              False.elim (hne40 (beq_iff_eq.mp (Bool.not_eq_false' _ ▸ h)))
            let kill_br_not' : ∀ {P : Prop}, (!(40#64 == BitVec.ofNat 64 bs2.length)) = false → P := fun h =>
              False.elim (hne40.symm (beq_iff_eq.mp (Bool.not_eq_false' _ ▸ h)))
            rcases hpay : msg.payload with _ | ⟨c⟩ | ⟨c⟩ | ⟨c⟩ | ⟨b⟩ | ⟨c⟩ | ⟨c⟩
            · mser_unit_arm 0#8
            · mser_chunk_arm 1#8
            · mser_chunk_arm 2#8
            · mser_chunk_arm 3#8
            · mser_unit_arm 4#8
            · mser_chunk_arm 5#8
            · mser_chunk_arm 6#8
          · exact ⟨by bv_solve, rfl, by change bs2.length ≤ 40; omega⟩
        · exact ⟨rfl, rfl, by change bs1.length ≤ 40; omega⟩
    · refine ⟨by decide, by decide, by decide, by decide,
        by change mallocPhysCost 40 ≤ pa0; dsimp [msgSerializePhysNeed] at hpa0; omega,
        by change mallocSlotsCost 40 ≤ sa0; dsimp [msgSerializeSlotsNeed] at hsa0; omega⟩

/-- **EXPORT** verification of `spqrMessageSerializeSym` (`Message::serialize`). -/
theorem spqr_message_serialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (pa0 sa0 allocStackNeed reallocStackNeed : Nat) (hpl : SpqrMsgFmtPlacement pl) (hctx : ctx ⊢ SpqrMsgFmtCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ oldPtr curBs oldReq pa sa, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr curBs oldReq pa sa reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr spqrMessageSerializeSym) ctx
      (spqrMessageSerializeSpec m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0 allocStackNeed reallocStackNeed) := by
  rw [hpl.sym_msg_ser]; unfold SpqrMsgFmtCodeCtx at hctx
  exact spqr_message_serialize_atom_ok m msgPtr sretPtr dqMsg msg index pa0 sa0 allocStackNeed reallocStackNeed hpl
    (Entails.trans hctx (by sep_cancel)) (Entails.trans hctx (by sep_cancel))
    (Entails.trans hctx (by sep_cancel)) (Entails.trans hctx (by sep_cancel)) hshim halloc hrealloc

end LibsignalBinary.Proofs.Spqr.MsgSerialize
