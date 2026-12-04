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
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Message::serialize` Verification (`LibsignalBinary.Proofs.Spqr.MsgSerialize`)

Proves `0-sorry` `AbiCallOk` contracts in `LibsignalBinary`
for **EXPORT**
`spqrMessageSerializeSym` (`Message::serialize`, `spqrMessageSerializeAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.MsgSerialize

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU16 ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepExists_intro
  bupd_intro bupd_frame_l sepConj_mono_left sepConj_mono_right
  emp_sepConj pure_sepConj_intro_left ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  affine_elim CodeAtomLoaded)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 rdlReallocGrowSpec
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30 rawVecGrowCapGen)
open CryptoVerification.LibsignalSpqrV1 (Chunk Message MessageType spqrPolyApi
  encode_chunk encodeVarint)
open LibsignalBinary.Proofs.Spqr.Defs (spqrMessageSerializeSym
  SpqrByteVecOwn ChunkOwn MessageOwn reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrFinishGrowAtom spqrDoReserveAtom ptsToU64_pair_eq spqr_do_reserve_grow_atom_ok)
open LibsignalBinary.Proofs.Spqr.MsgVarint (spqrEncodeVarintAtom SpqrMsgVecCapOwn
  encodeVarint_len_bounds spqrEncodeVarintReserveSpec_frameX16 spqrEncodeVarintReserveSpec_frameX30 spqr_encode_varint_reserve_atom_ok)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (spqrMessageSerializeAtom SpqrMsgFmtPlacement SpqrMsgFmtCodeCtx
  NonFrameCS22 nonFrameCS22_step nonFrameCS22_call nonFrameCS22_to_cs regs_eta_sp reaches_of_perm
  reaches_pull_pure_5 reaches_bupd_from_2nd with_nf22 bupd_with_frame
  with_cur_regs1 with_cur_regs2 with_cur_regs3 with_cur_regs4 with_cur_regs5
  bv_add_ofNat_eq uninit_split_at rawVecGrowCapGen_40_to_80 bv64_eq_40_contradict sp_sub_aligned)

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30 spqrEncodeVarintReserveSpec_frameX16
  spqrEncodeVarintReserveSpec_frameX30

set_option hygiene false in
local macro "cur_regs" x:ident : tactic =>
  `(tactic| (first | refine with_cur_regs1 ?_ | refine with_cur_regs2 ?_ | refine with_cur_regs3 ?_ | refine with_cur_regs4 ?_ | refine with_cur_regs5 ?_) <;> intro $x:ident)

private theorem reaches_pull_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (φ : Prop) {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ⌜φ⌝ ∗ Q) (hk : φ → Reaches onExit pc Q post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (Reaches.pure_left hk)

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

@[simp] theorem spqrMessageSerializeSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32) (pa sa asn rsn : Nat) :
    (spqrMessageSerializeSpec heap block msgPtr sretPtr dqMsg msg index pa sa asn rsn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem spqrMessageSerializeSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32) (pa sa asn rsn : Nat) :
    (spqrMessageSerializeSpec heap block msgPtr sretPtr dqMsg msg index pa sa asn rsn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private abbrev SerPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (pa0 sa0 asn rsn : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (80 + Nat.max asn (112 + rsn)) ∗
    (∃ₛ pa' sa' : Nat, ⌜pa0 - msgSerializePhysNeed ≤ pa' ∧ sa0 - msgSerializeSlotsNeed ≤ sa'⌝ ∗
      SpqrByteVecOwn block sretPtr .full (msg.serialize index) ∗ MessageOwn msgPtr dqMsg msg ∗ heap pa' sa')

private def SerSaved (rb : MachineRegs) (asn rsn : Nat) : SepProp :=
  StackBelow (rb.sp - 80#64) (Nat.max asn (112 + rsn)) ∗ ptsToUninit (rb.sp - 80#64) 8 ∗
  ptsTo (rb.sp - 80#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private theorem mser_epilogue_174 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb rCur : MachineRegs} {msgPtr sretPtr ptrF spLenW : BitVec 64} {dqMsg : Dfrac}
    {msg : Message spqrPolyApi} {index : BitVec 32} {capF pa0 sa0 paF saF asn rsn : Nat} {outBs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageSerializeAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp80 : 80 ≤ rb.sp.toNat) (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hnf : NonFrameCS22 rb rCur) (hrsp : rCur.sp = rb.sp - 80#64)
    (hcap_pos : 0 < capF) (hcap63 : capF < 2 ^ 63) (hlen_le : outBs.length ≤ capF)
    (hptrNe : ptrF ≠ 0#64) (hptrBd : ptrF.toNat + capF ≤ 2 ^ 64)
    (hpa : pa0 - msgSerializePhysNeed ≤ paF) (hsa : sa0 - msgSerializeSlotsNeed ≤ saF)
    (hout : outBs = msg.serialize index) :
    Reaches onExit (pl.atomAddr spqrMessageSerializeAtom.id + 0x174#64)
      (ctx ∗ regsOwn rCur ∗ SerSaved rb asn rsn ∗
        ptsToU64 (rb.sp - 80#64 + 8#64) .full (BitVec.ofNat 64 capF) ∗
        ptsToU64 (rb.sp - 80#64 + 16#64) .full ptrF ∗ ptsToU64 (rb.sp - 80#64 + 24#64) .full spLenW ∗
        ptsTo sretPtr .full (leBytes128 (ptrF ++ BitVec.ofNat 64 capF)) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 outBs.length)) ∗
        ptsTo ptrF .full outBs ∗ ptsToUninit (ptrF + BitVec.ofNat 64 outBs.length) (capF - outBs.length) ∗
        m.Block ptrF capF ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap paF saF)
      (SerPost m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0 asn rsn rb) := by
  have hcs_base := nonFrameCS22_to_cs hnf; have ⟨_, hsp_nw⟩ := sp_sub_aligned hsp hsp80 (by decide)
  (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (hsp := hrsp)]); unfold SerSaved
  rw [Carbon.Pure.leBytes128_append, ← ptsToU64_pair_eq sretPtr _ _]
  have hsp24 : (ptsToU64 (rb.sp - 80#64 + 8#64) .full (BitVec.ofNat 64 capF) ∗
      ptsToU64 (rb.sp - 80#64 + 16#64) .full ptrF ∗ ptsToU64 (rb.sp - 80#64 + 24#64) .full spLenW) =
      ptsTo (rb.sp - 80#64 + 8#64) .full ((leBytes64 (BitVec.ofNat 64 capF) ++ leBytes64 ptrF) ++ leBytes64 spLenW) := by
    dsimp [ptsToU64]
    rw [ptsTo_append (by simp [Arm64.leBytes64]), show (leBytes64 (BitVec.ofNat 64 capF) ++ leBytes64 ptrF).length = 16 from rfl,
        BitVec.add_assoc, show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl,
        ptsTo_append (by simp [Arm64.leBytes64]), show (leBytes64 (BitVec.ofNat 64 capF)).length = 8 from rfl,
        BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]; simp only [Carbon.sepConj_assoc]
  have hforget : (ptsToUninit (rb.sp - 80#64) 8 ∗ ptsToU64 (rb.sp - 80#64 + 8#64) .full (BitVec.ofNat 64 capF) ∗
      ptsToU64 (rb.sp - 80#64 + 16#64) .full ptrF ∗ ptsToU64 (rb.sp - 80#64 + 24#64) .full spLenW) ⊢
      |==> ptsToUninit (rb.sp - 80#64) 32 := by
    rw [hsp24]
    refine Entails.trans (Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (bupd_frame_l _ _)) (Carbon.bupd_mono ?_)
    change (ptsToUninit (rb.sp - 80#64) 8 ∗ ptsToUninit (rb.sp - 80#64 + 8#64) 24) ⊢ _
    rw [← ptsToUninit_add (m := 8) (n := 24) (by decide)]; exact Entails.rfl
  let frame := StackBelow (rb.sp - 80#64) (Nat.max asn (112 + rsn)) ∗
    ptsTo (rb.sp - 80#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (sretPtr + 8#64) .full ptrF ∗
    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsTo ptrF .full outBs ∗
    ptsToUninit (ptrF + BitVec.ofNat 64 outBs.length) (capF - outBs.length) ∗
    m.Block ptrF capF ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap paF saF
  refine reaches_bupd_from_2nd (rest' := StackBelow (rb.sp - 80#64) ((80 + Nat.max asn (112 + rsn)) - 80) ∗
      ptsToUninit (rb.sp - 80#64) 32 ∗ ptsTo (rb.sp - 80#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (sretPtr + 8#64) .full ptrF ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsTo ptrF .full outBs ∗
      ptsToUninit (ptrF + BitVec.ofNat 64 outBs.length) (capF - outBs.length) ∗
      m.Block ptrF capF ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap paF saF) ?_ ?_
  · rw [show (80 + Nat.max asn (112 + rsn)) - 80 = Nat.max asn (112 + rsn) by omega]
    exact bupd_with_frame (frame := frame) hforget (by dsimp [frame, ptsToU64]; sep_perm) (by dsimp [frame, ptsToU64]; sep_perm)
  sym_steps; sym_stack_free; sym_ret
  have hc0 : capF ≠ 0 := by omega
  have hvec : (ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (sretPtr + 8#64) .full ptrF ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsTo ptrF .full outBs ∗
      ptsToUninit (ptrF + BitVec.ofNat 64 outBs.length) (capF - outBs.length) ∗ m.Block ptrF capF) ⊢
      SpqrByteVecOwn m.Block sretPtr .full (msg.serialize index) := by
    subst hout; unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ capF); refine Entails.trans ?_ (sepExists_intro _ ptrF)
    simp only [hc0, ↓reduceIte]; exact pure_sepConj_intro_left ⟨hsret24, hlen_le, hcap63, hptrNe, hptrBd⟩ (by sep_perm)
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro (fun pa' => ∃ₛ sa', ⌜pa0 - msgSerializePhysNeed ≤ pa' ∧ sa0 - msgSerializeSlotsNeed ≤ sa'⌝ ∗
    SpqrByteVecOwn m.Block sretPtr .full (msg.serialize index) ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa' sa') paF)
  refine Entails.trans ?_ (sepExists_intro (fun sa' => ⌜pa0 - msgSerializePhysNeed ≤ paF ∧ sa0 - msgSerializeSlotsNeed ≤ sa'⌝ ∗
    SpqrByteVecOwn m.Block sretPtr .full (msg.serialize index) ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap paF sa') saF)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl); sep_rw [hvec]; sep_cancel

private theorem mser_unit_15c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb rCur : MachineRegs} {msgPtr sretPtr bufPtr : BitVec 64} {dqMsg : Dfrac}
    {msg : Message spqrPolyApi} {index : BitVec 32} {pa0 sa0 pa1 sa1 asn rsn : Nat} {bs2 : List (BitVec 8)} {tag : BitVec 8}
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageSerializeAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp80 : 80 ≤ rb.sp.toNat) (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hnf : NonFrameCS22 rb rCur) (hx19 : rCur.x19 = sretPtr) (hx21 : rCur.x21 = BitVec.ofNat 64 bs2.length)
    (hx22 : rCur.x22.truncate 8 = tag) (hrsp : rCur.sp = rb.sp - 80#64)
    (hbs2 : bs2.length ≤ 21) (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + 40 ≤ 2 ^ 64)
    (hpa : pa0 - msgSerializePhysNeed ≤ pa1) (hsa : sa0 - msgSerializeSlotsNeed ≤ sa1) (hser : bs2 ++ [tag] = msg.serialize index) :
    Reaches onExit (pl.atomAddr spqrMessageSerializeAtom.id + 0x15c#64)
      (ctx ∗ regsOwn rCur ∗ SerSaved rb asn rsn ∗
        ptsToU64 (rb.sp - 80#64 + 8#64) .full 40#64 ∗ ptsToU64 (rb.sp - 80#64 + 16#64) .full bufPtr ∗
        ptsToU64 (rb.sp - 80#64 + 24#64) .full (BitVec.ofNat 64 bs2.length) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo bufPtr .full bs2 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs2.length) (40 - bs2.length) ∗
        m.Block bufPtr 40 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa1 sa1)
      (SerPost m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0 asn rsn rb) := by
  (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h19 := hx19) (h21 := hx21) (hsp := hrsp)])
  rw [uninit_split_at bufPtr bs2.length 1 40 (by omega) (by decide)]
  sym_steps; rw [hx22, bv_add_ofNat_eq (by omega : bs2.length + 1 < 2 ^ 64)]
  sep_rw [Entails.of_eq ((ptsTo_append (addr := bufPtr) (bs1 := bs2) (bs2 := [tag]) (by simp; omega)).symm)]
  cur_regs rEnd
  apply reaches_of_perm
  · exact mser_epilogue_174 m (rCur := rEnd) (msgPtr := msgPtr) (dqMsg := dqMsg)
      (pa0 := pa0) (sa0 := sa0) (asn := asn) (rsn := rsn)
      (ptrF := bufPtr) (capF := 40) (paF := pa1) (saF := sa1)
      (outBs := bs2 ++ [tag]) (spLenW := BitVec.ofNat 64 bs2.length)
      hcode hsp hsp80 hsret24 (nonFrameCS22_step hnf) rfl
      (by decide) (by decide) (by simp [List.length_append]; omega) hbufNe hbufBd hpa hsa hser
  · simp only [List.length_append, List.length_cons, List.length_nil]; sep_cancel

set_option maxHeartbeats 400000 in
private theorem mser_chunk_10c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hpl : SpqrMsgFmtPlacement pl)
    {rb rCur : MachineRegs} {msgPtr sretPtr bufPtr : BitVec 64} {dqMsg : Dfrac}
    {msg : Message spqrPolyApi} {index : BitVec 32} {pa0 sa0 pa1 sa1 asn rsn : Nat}
    {bs2 p0 p1 : List (BitVec 8)} {tag : BitVec 8} {c : Chunk}
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageSerializeAtom pl) (hcode_ev : ctx ⊢ CodeAtomLoaded spqrEncodeVarintAtom pl)
    (hcode_dr : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hrealloc : ∀ oldPtr curBs oldReq pa sa, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr curBs oldReq pa sa rsn))
    (hsp : rb.sp.toNat % 16 = 0) (hsp80 : 80 ≤ rb.sp.toNat) (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64) (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hnf : NonFrameCS22 rb rCur) (hx19 : rCur.x19 = sretPtr) (hx20 : rCur.x20 = msgPtr)
    (hx21 : rCur.x21 = BitVec.ofNat 64 bs2.length) (hx22 : rCur.x22.truncate 8 = tag)
    (hx29 : rCur.x29 = rb.sp - 80#64 + 32#64) (hrsp : rCur.sp = rb.sp - 80#64)
    (hbs2 : bs2.length ≤ 21) (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + 40 ≤ 2 ^ 64)
    (hpa1 : reallocPhysCost 80 ≤ pa1 ∧ pa0 - msgSerializePhysNeed ≤ pa1 - reallocPhysCost 80)
    (hsa1 : reallocSlotsCost 80 ≤ sa1 ∧ sa0 - msgSerializeSlotsNeed ≤ sa1 - reallocSlotsCost 80)
    (hmsg_repack : (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
      ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
      ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg)
    (hser : encode_chunk (P := spqrPolyApi) c (bs2 ++ [tag]) = msg.serialize index) :
    Reaches onExit (pl.atomAddr spqrMessageSerializeAtom.id + 0x10c#64)
      (ctx ∗ regsOwn rCur ∗ SerSaved rb asn rsn ∗
        ptsToU64 (rb.sp - 80#64 + 8#64) .full 40#64 ∗ ptsToU64 (rb.sp - 80#64 + 16#64) .full bufPtr ∗
        ptsToU64 (rb.sp - 80#64 + 24#64) .full (BitVec.ofNat 64 bs2.length) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo bufPtr .full bs2 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs2.length) (40 - bs2.length) ∗ m.Block bufPtr 40 ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗ m.Heap pa1 sa1)
      (SerPost m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0 asn rsn rb) := by
  have ⟨hsp0_16, hsp0_nw⟩ := sp_sub_aligned hsp hsp80 (by decide)
  (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hrsp)])
  unfold ChunkOwn SerSaved
  have ha2a : (msgPtr + 0x0a#64) + 0x20#64 = msgPtr + 0x2a#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha2a, uninit_split_at bufPtr bs2.length 1 40 (by omega) (by decide)]
  sep_rw [show (⌜(msgPtr + 0x0a#64).toNat + 0x22 ≤ 2 ^ 64⌝ : SepProp) ⊢ emp from affine_elim _]
  sym_steps; rw [hx22, bv_add_ofNat_eq (by omega : bs2.length + 1 < 2 ^ 64)]
  sep_rw [Entails.of_eq ((ptsTo_append (addr := bufPtr) (bs1 := bs2) (bs2 := [tag]) (by simp; omega)).symm)]
  let bs3 := encodeVarint (c.index.zeroExtend 64) (bs2 ++ [tag])
  have hbs3_le32 : bs3.length ≤ 32 := by have hb := encodeVarint_len_bounds (c.index.zeroExtend 64) (bs2 ++ [tag]); simp only [bs3, List.length_append, List.length_cons, List.length_nil] at hb ⊢; omega
  have hven124 := hpl.ven_mser_124
  have hsp8_24 : (rb.sp - 80#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hcap_pre : (ptsToU64 (rb.sp - 80#64 + 8#64) .full 40#64 ∗ ptsToU64 (rb.sp - 80#64 + 16#64) .full bufPtr ∗
      ptsToU64 (rb.sp - 80#64 + 24#64) .full (BitVec.ofNat 64 (bs2.length + 1)) ∗ ptsTo bufPtr .full (bs2 ++ [tag]) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2.length + 1)) (40 - (bs2.length + 1))) ⊢
      SpqrMsgVecCapOwn (rb.sp - 80#64 + 8#64) bufPtr 40 (bs2 ++ [tag]) := by
    unfold SpqrMsgVecCapOwn; simp only [show (40 : Nat) ≠ 0 by decide, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl, BitVec.add_assoc, show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]
    exact pure_sepConj_intro_left ⟨hsp8_24, by omega, by decide, hbufNe, hbufBd⟩ (by sep_perm)
  sep_rw [hcap_pre]
  have hev3 := spqr_encode_varint_reserve_atom_ok (onExit := onExit) (c.index.zeroExtend 64) (rb.sp - 80#64 + 8#64) bufPtr 40 (bs2 ++ [tag]) hcode_ev
  have hfit3 : bs3.length ≤ 40 := by omega
  sym_call hev3; apply with_nf22 (nonFrameCS22_call hnf (by assumption)); intro hnf_ev
  conv => arg 3; dsimp only [SpqrMsgVecCapOwn]; simp only [show (40 : Nat) ≠ 0 by decide, ↓reduceIte, Carbon.sepConj_assoc]
  refine reaches_pull_pure_4 fun _ => ?_
  rw [BitVec.add_assoc (rb.sp - 80#64) 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      BitVec.add_assoc (rb.sp - 80#64) 8#64 16#64, show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]
  have hjoin_13c : ∀ (rJ : MachineRegs) (capF : Nat) (ptrF : BitVec 64) (paF saF : Nat),
      NonFrameCS22 rb rJ → rJ.x19 = sretPtr → rJ.x20 = msgPtr → rJ.x1 = BitVec.ofNat 64 bs3.length →
      rJ.sp = rb.sp - 80#64 → bs3.length + 32 ≤ capF → capF < 2 ^ 63 → ptrF ≠ 0#64 → ptrF.toNat + capF ≤ 2 ^ 64 →
      pa0 - msgSerializePhysNeed ≤ paF → sa0 - msgSerializeSlotsNeed ≤ saF →
      Reaches onExit (pl.atomAddr spqrMessageSerializeAtom.id + 0x13c#64)
        (ctx ∗ regsOwn rJ ∗ SerSaved rb asn rsn ∗
          ptsToU64 (rb.sp - 80#64 + 8#64) .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (rb.sp - 80#64 + 16#64) .full ptrF ∗
          ptsToU64 (rb.sp - 80#64 + 24#64) .full (BitVec.ofNat 64 bs3.length) ∗ ptsToUninit sretPtr 24 ∗
          ptsTo ptrF .full bs3 ∗ ptsToUninit (ptrF + BitVec.ofNat 64 bs3.length) (capF - bs3.length) ∗ m.Block ptrF capF ∗
          ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList ∗ ptsToU16 (msgPtr + 0x2a#64) dqMsg c.index ∗
          ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗ m.Heap paF saF)
        (SerPost m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0 asn rsn rb) := by
    intro rJ capF ptrF paF saF hnfJ hx19J hx20J hx1J hrspJ hfitF hcapF63 hptrNe hptrBd hpaF hsaF
    (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h1 := hx1J) (h19 := hx19J) (h20 := hx20J) (hsp := hrspJ)])
    have hd32 : c.data.toList.length = 32 := c.data.2
    let d0 := c.data.toList.take 16; let d1 := c.data.toList.drop 16
    have hd0 : d0.length = 16 := by simp [d0, hd32]
    have hd1 : d1.length = 16 := by simp [d1, hd32]
    have hsplit_c : ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList = (ptsTo (msgPtr + 0x0a#64) dqMsg d0 ∗ ptsTo (msgPtr + 0x1a#64) dqMsg d1) := by
      conv => lhs; rw [← List.take_append_drop 16 c.data.toList]
      rw [ptsTo_append (by rw [hd0, hd1]; decide), hd0, BitVec.add_assoc]; rfl
    rw [hsplit_c, uninit_split_at ptrF bs3.length 32 capF hfitF hcapF63]
    sym_steps
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ d0.length), Carbon.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ d1.length)]
    simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hd0), List.take_of_length_le (Nat.le_of_eq hd1)]
    rw [show d0 ++ d1 = c.data.toList from List.take_append_drop 16 c.data.toList, bv_add_ofNat_eq (by omega : bs3.length + 32 < 2 ^ 64)]
    have hbs3_c_64 : bs3.length + c.data.toList.length ≤ 2 ^ 64 := Nat.le_trans (by rw [hd32]; omega : _ ≤ 64) (by decide)
    sep_rw [Entails.of_eq ((ptsTo_append (addr := ptrF) (bs1 := bs3) (bs2 := c.data.toList) hbs3_c_64).symm), Entails.of_eq hsplit_c.symm]
    have hc_own : (ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList ∗ ptsToU16 (msgPtr + 0x2a#64) dqMsg c.index) ⊢ ChunkOwn (msgPtr + 0x0a#64) dqMsg c := by
      unfold ChunkOwn; rw [ha2a]; have c10 : (0x0a#64 : BitVec 64).toNat = 10 := rfl
      exact pure_sepConj_intro_left (by rw [BitVec.toNat_add, c10, Nat.mod_eq_of_lt (by omega)]; omega) Entails.rfl
    have hpack_msg : (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗
        ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList ∗
        ptsToU16 (msgPtr + 0x2a#64) dqMsg c.index ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg := by
      refine Entails.trans ?_ (Entails.trans (pure_sepConj_intro_left hmsg48 Entails.rfl) hmsg_repack)
      sep_rw [hc_own]; sep_perm
    have hout_len : (bs3 ++ c.data.toList).length = bs3.length + 32 := by rw [List.length_append, hd32]
    cur_regs rEnd
    apply reaches_of_perm
    · exact mser_epilogue_174 m (rCur := rEnd) (msgPtr := msgPtr) (dqMsg := dqMsg)
        (pa0 := pa0) (sa0 := sa0) (asn := asn) (rsn := rsn)
        (ptrF := ptrF) (capF := capF) (paF := paF) (saF := saF)
        (outBs := bs3 ++ c.data.toList) (spLenW := BitVec.ofNat 64 bs3.length)
        hcode hsp hsp80 hsret24 (nonFrameCS22_step hnfJ) rfl
        (by omega) hcapF63 (by rw [hout_len]; exact hfitF) hptrNe hptrBd hpaF hsaF hser
    · rw [hout_len]; sep_rw [hpack_msg]; sep_cancel
  sym_steps; sym_branch hls
  · have hven1a0 := hpl.ven_mser_1a0; sym_steps
    have hdr := spqr_do_reserve_grow_atom_ok m (rb.sp - 80#64 + 8#64) bufPtr 1 1 40 bs3 pa1 sa1 rsn hcode_dr hcode_fg
      hpl.ven_do_res_54 hpl.ven_fg_58 (fun oldReq => hrealloc bufPtr bs3 oldReq pa1 sa1)
    have hsp8_16 : (rb.sp - 80#64 + 8#64).toNat + 16 ≤ 2 ^ 64 := by omega
    have hgrow80 : rawVecGrowCapGen 1 40 ((BitVec.ofNat 64 bs3.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat) = 80 := by
      change rawVecGrowCapGen 1 40 ((BitVec.ofNat 64 bs3.length).toNat + 32) = 80
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact rawVecGrowCapGen_40_to_80 (bs3.length + 32) (by omega)
    have hmax80 : 1 * rawVecGrowCapGen 1 40 ((BitVec.ofNat 64 bs3.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat) ≤ MAX_MALLOC_REQ := by rw [hgrow80]; decide
    have hpa_dr : reallocPhysCost (1 * rawVecGrowCapGen 1 40 ((BitVec.ofNat 64 bs3.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat)) ≤ pa1 := by rw [hgrow80, Nat.one_mul]; exact hpa1.1
    have hsa_dr : reallocSlotsCost (1 * rawVecGrowCapGen 1 40 ((BitVec.ofNat 64 bs3.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat)) ≤ sa1 := by rw [hgrow80, Nat.one_mul]; exact hsa1.1
    sym_call hdr; apply with_nf22 (nonFrameCS22_call hnf_ev (by assumption)); intro hnf_dr
    (conv => arg 3; simp only [show encodeVarint (c.index.zeroExtend 64) (bs2 ++ [tag]) = bs3 from rfl, hgrow80, Nat.one_mul, Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right])
    refine Reaches.exists_left fun newPtr => ?_
    (conv => arg 3; simp only [Carbon.sepConj_assoc]); refine reaches_pull_pure_4 fun ⟨hne_new, _, _, hbd_new⟩ => ?_
    try rw [BitVec.add_assoc (rb.sp - 80#64) 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
    sym_steps to 0x13c
    cur_regs rJ1
    apply reaches_of_perm
    · exact hjoin_13c rJ1 80 newPtr (pa1 - reallocPhysCost 80 + freePhysRefund 40)
        (sa1 - reallocSlotsCost 80) (nonFrameCS22_step hnf_dr) rfl rfl rfl rfl (by omega) (by decide) hne_new hbd_new (by omega) hsa1.2
    · unfold SerSaved; sep_cancel
  · have hbs3_le8 : bs3.length ≤ 8 := by
      have c40 : (40#64 : BitVec 64).toNat = 40 := rfl
      have hsub : (40#64 - BitVec.ofNat 64 bs3.length).toNat = 40 - bs3.length := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, c40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit3),
            c40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hgt : ¬ (40#64 - BitVec.ofNat 64 bs3.length) ≤ 0x1f#64 := by simpa using hls
      rw [BitVec.le_def, hsub] at hgt; change ¬ (40 - bs3.length ≤ 31) at hgt; omega
    cur_regs rJ2
    apply reaches_of_perm
    · exact hjoin_13c rJ2 40 bufPtr pa1 sa1 (nonFrameCS22_step hnf_ev) rfl rfl rfl rfl
        (by omega) (by decide) hbufNe hbufBd (by omega) (by omega)
    · unfold SerSaved; sep_cancel

set_option hygiene false in
local macro "mser_chunk_arm" tagLit:term:max : tactic =>
  `(tactic| {
    (conv => arg 3; simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right])
    refine Reaches.exists_left fun p0 => Reaches.exists_left fun p1 => ?_
    refine reaches_pull_pure (p0.length = 1 ∧ p1.length = 4) (by sep_cancel; exact Entails.rfl) fun hp01 => ?_
    sym_steps; sym_branch hbr40 <;> first
      | (exfalso; simp [hne40, Ne.symm hne40] at hbr40; done)
      | (sym_steps to 0x10c; cur_regs rArm
         apply reaches_of_perm
         · exact mser_chunk_10c m hpl (rCur := rArm) (msgPtr := msgPtr) (sretPtr := sretPtr)
             (dqMsg := dqMsg) (msg := msg) (index := index) (pa0 := pa0) (sa0 := sa0)
             (asn := allocStackNeed) (rsn := reallocStackNeed)
             (bufPtr := bufPtr) (bs2 := bs2) (p0 := p0) (p1 := p1) (tag := $tagLit) (c := c)
             (pa1 := pa1) (sa1 := sa1)
             hcode hcode_ev hcode_dr hcode_fg hrealloc
             hsp hsp80 hsret24 hmsg48 (nonFrameCS22_step hnf4) rfl rfl rfl rfl rfl rfl hbs2_le hbufNe hbufBd hpa1_b hsa1_b
             (by unfold MessageOwn; rw [hpay]; apply Carbon.pure_sepConj_elim_left; intro hm; refine pure_sepConj_intro_left hm (sepConj_mono_right _ ?_)
                 refine Entails.trans ?_ (sepExists_intro (fun p0 => ∃ₛ p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg $tagLit ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) p0)
                 refine Entails.trans ?_ (sepExists_intro (fun p1 => ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg $tagLit ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) p1)
                 exact pure_sepConj_intro_left hp01 (by sep_perm))
             (by simp [Message.serialize, hpay, MessageType.from_payload, MessageType.toU8, bs2, bs1, encodeVarint])
         · unfold SerSaved; sep_cancel) })

set_option hygiene false in
local macro "mser_unit_arm" tagLit:term:max : tactic =>
  `(tactic| {
    (conv => arg 3; simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]); refine Reaches.exists_left fun tail => ?_
    refine reaches_pull_pure (tail.length = 39) (by sep_cancel; exact Entails.rfl) fun htail => ?_
    sym_steps; sym_branch hbr40 <;> first
      | (exfalso; simp [hne40, Ne.symm hne40] at hbr40; done)
      | (sym_steps to 0x15c
         have hrepack : (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg $tagLit ∗ ptsTo (msgPtr + 9#64) dqMsg tail) ⊢ MessageOwn msgPtr dqMsg msg := by
           unfold MessageOwn; rw [hpay]; refine pure_sepConj_intro_left hmsg48 (sepConj_mono_right _ ?_)
           exact Entails.trans (pure_sepConj_intro_left htail (by sep_perm))
             (sepExists_intro (fun t => ⌜t.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg $tagLit ∗ ptsTo (msgPtr + 9#64) dqMsg t) tail)
         sep_rw [hrepack]; cur_regs rUnit
         apply reaches_of_perm
         · exact mser_unit_15c m (rCur := rUnit) (msgPtr := msgPtr) (sretPtr := sretPtr)
             (dqMsg := dqMsg) (msg := msg) (index := index) (pa0 := pa0) (sa0 := sa0)
             (asn := allocStackNeed) (rsn := reallocStackNeed)
             (bufPtr := bufPtr) (pa1 := pa1) (sa1 := sa1) (bs2 := bs2) (tag := $tagLit)
             hcode hsp hsp80 hsret24 (nonFrameCS22_step hnf4)
             rfl rfl rfl rfl hbs2_le hbufNe hbufBd (by omega) (by omega)
             (by simp [Message.serialize, hpay, MessageType.from_payload, MessageType.toU8, bs2, bs1, encodeVarint])
         · unfold SerSaved; sep_cancel) })

set_option maxHeartbeats 400000 in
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
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [spqrMessageSerializeSpec]; conv => arg 3; dsimp only [MessageOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1_32, hx8, hsret24, hpa0, hsa0⟩ => ?_
  (conv => arg 3; simp only [Carbon.sepConj_assoc]); refine reaches_pull_pure_5 fun hmsg48 => ?_
  (conv => arg 3; arg 2; arg 1; rw [show rb = { rb with x0 := msgPtr, x8 := sretPtr } by cases rb; dsimp at hx0 hx8; subst hx0 hx8; rfl])
  sym_stack_alloc 80; have hsp80 : 80 ≤ rb.sp.toNat := by assumption
  have ⟨hsp0_16, hsp0_nw⟩ := sp_sub_aligned hsp hsp80 (by decide)
  rw [show 80 + Nat.max allocStackNeed (112 + reallocStackNeed) - 80 = Nat.max allocStackNeed (112 + reallocStackNeed) by omega]
  have hven20 := hpl.ven_mser_20; have hven30 := hpl.ven_mser_30; have hven50 := hpl.ven_mser_50; have hven5c := hpl.ven_mser_5c
  sym_steps; rw [hx1_32]; sym_call hshim; apply with_nf22 (nonFrameCS22_call (rb := rb) {} (by assumption)); intro hnf1; sym_steps
  have hm40_max : 40 ≤ MAX_MALLOC_REQ := by decide
  have hm40_pa : mallocPhysCost 40 ≤ pa0 := by dsimp [msgSerializePhysNeed] at hpa0; omega
  have hm40_sa : mallocSlotsCost 40 ≤ sa0 := by dsimp [msgSerializeSlotsNeed] at hsa0; omega
  have ha_call := halloc pa0 sa0; sym_call ha_call; apply with_nf22 (nonFrameCS22_call hnf1 (by assumption)); intro hnf2
  cur_regs rAlloc; let bufPtr := rAlloc.x0
  refine reaches_pull_pure_4 fun ⟨hbufNe, _, _, hbufBd⟩ => ?_
  sym_branch hnull; · exfalso; exact hbufNe (by simpa using hnull)
  (conv => arg 3; simp only [show (BitVec.zeroExtend 64 (BitVec.truncate 32 40#64)).toNat = 40 from rfl])
  rw [show ptsToUninit _ 40 = (ptsToUninit _ 1 ∗ ptsToUninit (_ + 1#64) 39) from ptsToUninit_add (m := 1) (n := 39) (by decide),
      show ptsToUninit (rb.sp - 80#64) 32 = (ptsToUninit (rb.sp - 80#64) 8 ∗ ptsToUninit (rb.sp - 80#64 + 8#64) 24) from ptsToUninit_add (m := 8) (n := 24) (by decide),
      show ptsToUninit (rb.sp - 80#64 + 8#64) 24 = (ptsToUninit (rb.sp - 80#64 + 8#64) 16 ∗ ptsToUninit (rb.sp - 80#64 + 24#64) 8) by
        rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (m := 16) (n := 8) (by decide), BitVec.add_assoc]; rfl]
  sym_steps
  have hsp8_24 : (rb.sp - 80#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hcap0 : ∀ bp : BitVec 64, bp ≠ 0#64 → bp.toNat + 40 ≤ 2 ^ 64 →
      (ptsTo (rb.sp - 80#64 + 8#64) .full (leBytes64 40#64 ++ leBytes64 bp) ∗
        ptsToU64 (rb.sp - 80#64 + 24#64) .full 1#64 ∗ ptsTo bp .full [1#8] ∗ ptsToUninit (bp + 1#64) 39) ⊢
      SpqrMsgVecCapOwn (rb.sp - 80#64 + 8#64) bp 40 [1#8] := by
    intro bp hne hbd; rw [← ptsToU64_pair_eq (rb.sp - 80#64 + 8#64) 40#64 bp]
    unfold SpqrMsgVecCapOwn; simp only [show (40 : Nat) ≠ 0 by decide, ↓reduceIte, List.length_singleton]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl, BitVec.add_assoc, show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]
    exact pure_sepConj_intro_left ⟨hsp8_24, by decide, by decide, hne, hbd⟩ (by sep_perm)
  sep_rw [hcap0 bufPtr hbufNe hbufBd]
  let bs1 := encodeVarint msg.epoch [1#8]
  have hbs1_le : bs1.length ≤ 11 := by have := (encodeVarint_len_bounds msg.epoch [1#8]).2; simp at this; exact this
  have hev1 := spqr_encode_varint_reserve_atom_ok (onExit := onExit) msg.epoch (rb.sp - 80#64 + 8#64) bufPtr 40 [1#8] hcode_ev
  have hfit1 : bs1.length ≤ 40 := by omega
  sym_call hev1; apply with_nf22 (nonFrameCS22_call hnf2 (by assumption)); intro hnf3
  sym_steps
  rw [show BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 index)))) =
      index.zeroExtend 64 by simp]
  have hbs2_le : (encodeVarint (index.zeroExtend 64) bs1).length ≤ 21 := by
    have := (encodeVarint_len_bounds (index.zeroExtend 64) bs1).2; omega
  have hne40 : BitVec.ofNat 64 (encodeVarint (index.zeroExtend 64) bs1).length ≠ 40#64 := fun h => by
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change _ = 40 at ht; omega
  let bs2 := encodeVarint (index.zeroExtend 64) bs1
  have hev2 := spqr_encode_varint_reserve_atom_ok (onExit := onExit) (index.zeroExtend 64) (rb.sp - 80#64 + 8#64) bufPtr 40 bs1 hcode_ev
  have hfit2 : bs2.length ≤ 40 := Nat.le_trans hbs2_le (by decide)
  sym_call hev2; apply with_nf22 (nonFrameCS22_call hnf3 (by assumption)); intro hnf4
  conv => arg 3; dsimp only [SpqrMsgVecCapOwn]; simp only [show (40 : Nat) ≠ 0 by decide, ↓reduceIte, Carbon.sepConj_assoc]
  refine reaches_pull_pure_4 fun _ => ?_
  rw [BitVec.add_assoc (rb.sp - 80#64) 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      BitVec.add_assoc (rb.sp - 80#64) 8#64 16#64, show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]
  let pa1 := pa0 - mallocPhysCost 40; let sa1 := sa0 - mallocSlotsCost 40
  have hpa1_b : reallocPhysCost 80 ≤ pa1 ∧ pa0 - msgSerializePhysNeed ≤ pa1 - reallocPhysCost 80 := by dsimp [pa1, msgSerializePhysNeed] at hpa0 ⊢; omega
  have hsa1_b : reallocSlotsCost 80 ≤ sa1 ∧ sa0 - msgSerializeSlotsNeed ≤ sa1 - reallocSlotsCost 80 := by dsimp [sa1, msgSerializeSlotsNeed] at hsa0 ⊢; omega
  rcases hpay : msg.payload with _ | ⟨c⟩ | ⟨c⟩ | ⟨c⟩ | ⟨b⟩ | ⟨c⟩ | ⟨c⟩
  · mser_unit_arm 0#8
  · mser_chunk_arm 1#8
  · mser_chunk_arm 2#8
  · mser_chunk_arm 3#8
  · mser_unit_arm 4#8
  · mser_chunk_arm 5#8
  · mser_chunk_arm 6#8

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
