/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
import LibsignalBinary.Proofs.Spqr.ChainNewPure
import GeneratedLean.VDec.SpqrV5ChainNewDecomp
import ProofLib.Arm64.V5

/-!
# SPQR v1.6.0 `Chain::new` (`LibsignalBinary.Proofs.Spqr.ChainNewCore`)

Proves the `0-sorry` `AbiCallOk` contract `chain_new_atom_ok` for `Chain::new` (`chainNewAtom`)
via ProofLib V5 (`ProofLib.Arm64.V5`, Tier 0 `MidProg` `wpProgCall`) over the prebuilt
`GeneratedLean.VDec.SpqrV5ChainNewDecomp` certificate.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ChainNewCore

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left ptsTo_append ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded ObjDataAtom)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec
  rustReallocSym rdlReallocGrowSpec
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  Direction ChainParamsPB ChainEpoch Chain chainStartInfo spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainEpochOwn ChainEpochSliceOwn
  VecDequeChainEpochOwn ChainOwn ChainResultOwn spqrVecDequeChainEpochGrowSym
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainNewAtom hkdfToSliceAtom chainStartInfoAtom cst16Offf0Atom cst32Off0Atom
  SpqrChainPlacement SpqrChainCodeCtx roDataAtomLoaded_ptsTo_bounds
  chainStartInfoAtom_bytes cst32Off0Atom_bytes cst16Offf0Atom_bytes128
  spqrHkdfWith_length hkdfToSliceCallSpec VecDequeChainEpochWithCapOwn
  add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  vecDequeGrowPhysCost vecDequeGrowSlotsCost vecDequeChainEpochGrowSpec
  vec_deque_chain_epoch_grow_sym_ok
)
open LibsignalBinary.Proofs.Spqr.ChainNewPure (
  split_bytes96_as_u128x6 pack_new_chainEpochOwn madd_112_eq
)
open GeneratedLean.VDec.SpqrV5ChainNewDecomp (
  spqrChainNew_cc spqrChainNew_ccTable spqrChainNew_hints spqrChainNew_l1
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5

public section

/-- Physical heap budget required by `Chain::new`. -/
@[expose] def chainNewPhysCost : Nat :=
  2 * mallocPhysCost 72 + 3 * mallocPhysCost 32 + mallocPhysCost 448

/-- Slot heap budget required by `Chain::new`. -/
@[expose] def chainNewSlotsCost : Nat :=
  2 * mallocSlotsCost 72 + 3 * mallocSlotsCost 32 + mallocSlotsCost 448

/-- AAPCS64 contract for `Chain::new` (`chainNewAtom`):
`Chain::new(sret @ x0, ikmPtr @ x1, ikmLen @ x2, dir @ w3, maxJump @ w4, maxOooKeys @ w5)`. -/
@[expose] def chainNewSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqIkm : Dfrac) (sretPtr ikmPtr : BitVec 64)
    (initialKey : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 368 + hkdfStackNeed + allocStackNeed + reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧
      rb.x1 = ikmPtr ∧
      rb.x2 = BitVec.ofNat 64 initialKey.length ∧
      rb.x3.truncate 32 = dir.toI32 ∧
      rb.x4.truncate 32 = params.maxJump ∧
      rb.x5.truncate 32 = params.maxOooKeys ∧
      sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      initialKey.length < 2 ^ 60 ∧
      ikmPtr.toNat + initialKey.length ≤ 2 ^ 64 ∧
      chainNewPhysCost ≤ physAvail ∧
      chainNewSlotsCost ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    ptsTo ikmPtr dqIkm initialKey ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ChainResultOwn block sretPtr .full
      (Chain.new (spqrHkdfWith F) initialKey dir params) ∗
    ptsTo ikmPtr dqIkm initialKey ∗
    heap (physAvail - chainNewPhysCost) (slotsAvail - chainNewSlotsCost)

#derive_abi_frames chainNewSpec

end

/-! ## ProofLib V5 Certificate Adapter (`liveVeneers` with cold OOM block 6 marked dead) -/

private def chainNewHintsLive : Arm64AtomHints :=
  { spqrChainNew_hints with
    callees := spqrChainNew_hints.callees.filter (fun d => d.sym != 7)
    blocks := spqrChainNew_hints.blocks.mapIdx fun i b =>
      if i == 6 then { b with insnsLen := 0, dead := true } else b }

private def chainNewL1Live : V4Fn :=
  { spqrChainNew_l1 with
    blocks := spqrChainNew_l1.blocks.mapIdx fun i b =>
      if i == 6 then { params := [], ops := [], term := .unreachable } else b }

private theorem chainNewL1Live_atom_ok :
    checkArm64Atom chainNewAtom spqrChainNew_ccTable chainNewHintsLive chainNewL1Live = true := by
  decide +kernel

private theorem chainNewL1Live_no_tls : fnUsesTlsBase chainNewL1Live = false := by
  decide

private theorem chainNewLiveVeneers (pl : LinkPlacement) (hpl : SpqrChainPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded chainNewAtom chainNewHintsLive pl := by
  apply atomLiveVeneersLoaded_of_relocs
  intro r hr hkind hlive
  have hall : chainNewAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if chainNewHintsLive.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then ([0x68, 0x78, 0x84, 0x90, 0x9c, 0xc4, 0xd0, 0xdc, 0xe8, 0x108, 0x160, 0x16c] : List Nat).contains r.offset
        else true
      else true) = true := by decide
  have hk_b : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  have hl_b : chainNewHintsLive.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hnd, hle, hlt⟩; exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hle, hlt]⟩
  have hr_ok := List.all_eq_true.mp hall r hr
  simp only [hk_b, hl_b, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false] at hr_ok
  rcases hr_ok with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_new_hkdf
  · exact hpl.ven_new_shim1
  · exact hpl.ven_new_alloc1
  · exact hpl.ven_new_shim2
  · exact hpl.ven_new_alloc2
  · exact hpl.ven_new_shim3
  · exact hpl.ven_new_alloc3
  · exact hpl.ven_new_shim4
  · exact hpl.ven_new_alloc4
  · exact hpl.ven_new_grow
  · exact hpl.ven_new_shim5
  · exact hpl.ven_new_alloc5

private def chainNewSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cst32Off0Atom.id | 1 => pl.atomAddr chainStartInfoAtom.id
  | 2 => pl.atomAddr hkdfToSliceAtom.id | 3 => pl.symAddr rustNoAllocShimSym
  | 4 => pl.symAddr rustAllocSym | 5 => pl.symAddr spqrVecDequeChainEpochGrowSym
  | 6 => pl.atomAddr cst16Offf0Atom.id | 8 => pl.atomAddr chainNewAtom.id | _ => 0#64

private def chainNewStackOf (hkdfStackNeed allocStackNeed reallocStackNeed : Nat) : SymId → Nat
  | 2 => hkdfStackNeed | 3 => 0 | 4 => allocStackNeed
  | 5 => 144 + allocStackNeed + reallocStackNeed
  | 8 => 368 + hkdfStackNeed + allocStackNeed + reallocStackNeed | _ => 0

private def chainNewProg : MidProg :=
  MidProg.add MidProg.empty 8
    { fn := chainNewL1Live, cc := 0,
      abPred := FrameChunksAbLayout chainNewHintsLive.frameSize chainNewHintsLive.chunks }

/-! ## Pure & Spatial Helpers -/

private def dirSendOff : Direction → BitVec 64 | .a2b => 32#64 | .b2a => 64#64
private def dirRecvOff : Direction → BitVec 64 | .a2b => 64#64 | .b2a => 32#64

private theorem dir_send_select (dir : Direction) (p : BitVec 64) :
    (if (!dir.toI32 &&& 1#32 == 0#32) = true then p + 64#64 else p + 32#64) = p + dirSendOff dir := by
  cases dir <;> rfl

private theorem dir_recv_select (dir : Direction) (p : BitVec 64) :
    (if (!dir.toI32 &&& 1#32 == 0#32) = true then p + 32#64 else p + 64#64) = p + dirRecvOff dir := by
  cases dir <;> rfl

private theorem split_uninit_32 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) :=
  AtomSep.ptsToUninit_add (m := 16) (n := 16) (by decide)

private theorem split_uninit_128_6x16_4x8 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 8 ∗ ptsToUninit (p + 104#64) 8 ∗
       ptsToUninit (p + 112#64) 8 ∗ ptsToUninit (p + 120#64) 8) := by
  simpa [allocaLayoutAt] using ptsToUninit_eq_layoutAt AtomSep.IPM.instIpmLogicAtomSep p
    (total := 128) [16, 16, 16, 16, 16, 16, 8, 8, 8, 8] (by decide) (by decide)

private theorem split_uninit_84_sret (p : BitVec 64) :
    ptsToUninit p 84 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
       ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗ ptsToUninit (p + 48#64) 8 ∗
       ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗
       ptsToUninit (p + 72#64) 4 ∗ ptsToUninit (p + 76#64) 4 ∗ ptsToUninit (p + 80#64) 4) := by
  simpa [allocaLayoutAt] using ptsToUninit_eq_layoutAt AtomSep.IPM.instIpmLogicAtomSep p
    (total := 84) [16, 16, 8, 8, 8, 8, 8, 4, 4, 4] (by decide) (by decide)

private theorem split_uninit_112_epoch (p : BitVec 64) :
    ptsToUninit p 112 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 16 ∗
       ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 4 ∗ ptsToUninit (p + 52#64) 4 ∗
       ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 16 ∗
       ptsToUninit (p + 88#64) 8 ∗ ptsToUninit (p + 96#64) 8 ∗
       ptsToUninit (p + 104#64) 4 ∗ ptsToUninit (p + 108#64) 4) := by
  simpa [allocaLayoutAt] using ptsToUninit_eq_layoutAt AtomSep.IPM.instIpmLogicAtomSep p
    (total := 112) [8, 8, 16, 8, 8, 4, 4, 8, 8, 16, 8, 8, 4, 4] (by decide) (by decide)

private theorem bupd_uninit_join {p : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ((|==> ptsToUninit p m) ∗ (|==> ptsToUninit (p + BitVec.ofNat 64 m) n)) ⊢
      |==> ptsToUninit p (m + n) := by
  rw [AtomSep.ptsToUninit_add h]; exact AtomSep.bupd_sepConj _ _

private theorem reclaim_6x16_to_96 (p : BitVec 64) (b : List (BitVec 8)) (hb : b.length = 16) :
    (ptsTo p .full b ∗ ptsTo (p + 16#64) .full b ∗ ptsTo (p + 32#64) .full b ∗
     ptsTo (p + 48#64) .full b ∗ ptsTo (p + 64#64) .full b ∗ ptsTo (p + 80#64) .full b) ⊢
    |==> ptsToUninit p 96 := by
  have r (q : BitVec 64) : ptsTo q .full b ⊢ |==> ptsToUninit q 16 := hb ▸ AtomSep.ptsTo_uninit_of_full q b
  have hm : (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
      ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16) =
      ptsToUninit p 96 := by
    simpa [allocaLayoutAt] using (ptsToUninit_eq_layoutAt AtomSep.IPM.instIpmLogicAtomSep p
      (total := 96) [16, 16, 16, 16, 16, 16] (by decide) (by decide)).symm
  rw [← hm]
  refine Entails.trans (AtomSep.sepConj_mono (r _) (AtomSep.sepConj_mono (r _) (AtomSep.sepConj_mono (r _)
    (AtomSep.sepConj_mono (r _) (AtomSep.sepConj_mono (r _) (r _)))))) ?_
  refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))
      (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _)))
    (AtomSep.bupd_sepConj _ _)

private abbrev genr8rChunks (p : BitVec 64) (genr8r : List (BitVec 8)) (dir : Direction) : SepProp :=
  ptsTo p .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
  ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16)) ∗
  ptsTo (p + dirSendOff dir) .full (leBytes128 (word128OfBytesLE (Chain.cedForDirection genr8r dir).next 0)) ∗
  ptsTo (p + dirSendOff dir + 16#64) .full (leBytes128 (word128OfBytesLE (Chain.cedForDirection genr8r dir).next 16)) ∗
  ptsTo (p + dirRecvOff dir) .full (leBytes128 (word128OfBytesLE (Chain.cedForDirection genr8r dir.switch).next 0)) ∗
  ptsTo (p + dirRecvOff dir + 16#64) .full (leBytes128 (word128OfBytesLE (Chain.cedForDirection genr8r dir.switch).next 16))

private abbrev epochSlotWritten (slotPtr pNextS pPrevS pNextR pPrevR : BitVec 64)
    (padS padR : List (BitVec 8)) : SepProp :=
  ptsTo slotPtr .full (leBytes64 32#64) ∗ ptsTo (slotPtr + 8#64) .full (leBytes64 pNextS) ∗
  ptsTo (slotPtr + 16#64) .full (leBytes128 0x0000000000000048_0000000000000020#128) ∗
  ptsTo (slotPtr + 32#64) .full (leBytes64 pPrevS) ∗ ptsTo (slotPtr + 40#64) .full (leBytes64 0#64) ∗
  ptsTo (slotPtr + 48#64) .full (leBytes32 0#32) ∗ ptsTo (slotPtr + 52#64) .full padS ∗
  ptsTo (slotPtr + 56#64) .full (leBytes64 32#64) ∗ ptsTo (slotPtr + 64#64) .full (leBytes64 pNextR) ∗
  ptsTo (slotPtr + 72#64) .full (leBytes128 0x0000000000000048_0000000000000020#128) ∗
  ptsTo (slotPtr + 88#64) .full (leBytes64 pPrevR) ∗ ptsTo (slotPtr + 96#64) .full (leBytes64 0#64) ∗
  ptsTo (slotPtr + 104#64) .full (leBytes32 0#32) ∗ ptsTo (slotPtr + 108#64) .full padR

private abbrev sretWritten (sretPtr vdBuf pRoot : BitVec 64) (vdHead : Nat)
    (dir : Direction) (params : ChainParamsPB) : SepProp :=
  ptsTo sretPtr .full (leBytes64 4#64 ++ leBytes64 vdBuf) ∗
  ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64) ∗
  ptsToU64 (sretPtr + 32#64) .full 32#64 ∗ ptsToU64 (sretPtr + 40#64) .full pRoot ∗
  ptsToU64 (sretPtr + 48#64) .full 32#64 ∗ ptsToU64 (sretPtr + 56#64) .full 0#64 ∗
  ptsToU64 (sretPtr + 64#64) .full 0#64 ∗ ptsToU32 (sretPtr + 72#64) .full params.maxJump ∗
  ptsToU32 (sretPtr + 76#64) .full params.maxOooKeys ∗ ptsToU32 (sretPtr + 80#64) .full dir.toI32

private theorem genr8r_split_dir (p : BitVec 64) (genr8r : List (BitVec 8)) (dir : Direction)
    (hlen : genr8r.length = 96) :
    ptsTo p .full genr8r = genr8rChunks p genr8r dir := by
  obtain ⟨hsplit, _, h23, h45⟩ := split_bytes96_as_u128x6 hlen
  have h6 : ptsTo p .full genr8r =
      (ptsTo p .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE genr8r 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE genr8r 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE genr8r 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE genr8r 80))) := by
    conv_lhs =>
      rw [hsplit]; simp only [List.append_assoc]
      rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
        ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]; rfl
  have hlo {a b : BitVec 128} {xs : List (BitVec 8)} (h : leBytes128 a ++ leBytes128 b = xs) :
      leBytes128 (word128OfBytesLE xs 0) = leBytes128 a ∧
      leBytes128 (word128OfBytesLE xs 16) = leBytes128 b := by
    constructor
    · rw [← h, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.take_left' (by simp)]
    · rw [← h, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_left' (by simp), List.take_of_length_le (by simp)]
  obtain ⟨h23_0, h23_16⟩ := hlo h23; obtain ⟨h45_0, h45_16⟩ := hlo h45
  rw [h6]
  cases dir <;> (
    dsimp only [genr8rChunks, dirSendOff, dirRecvOff, Direction.switch, Chain.cedForDirection,
      CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.new]
    rw [h23_0, h23_16, h45_0, h45_16]; simp only [BitVec.add_assoc]
    exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm))

private theorem rodata_extract_3 {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (a1 a2 a3 : ObjDataAtom)
    (h1 : ctx ⊢ RODataAtomLoaded a1 pl) (h2 : ctx ⊢ RODataAtomLoaded a2 pl) (h3 : ctx ⊢ RODataAtomLoaded a3 pl)
    (hr1 : a1.relocs = [] := by rfl) (hl1 : a1.bytes.length = a1.size := by decide)
    (hr2 : a2.relocs = [] := by rfl) (hl2 : a2.bytes.length = a2.size := by decide)
    (hr3 : a3.relocs = [] := by rfl) (hl3 : a3.bytes.length = a3.size := by decide) :
    ctx ⊢
      ⌜(pl.atomAddr a1.id).toNat + a1.size ≤ 2 ^ 48 ∧
       (pl.atomAddr a2.id).toNat + a2.size ≤ 2 ^ 48 ∧
       (pl.atomAddr a3.id).toNat + a3.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗
      ptsTo (pl.atomAddr a2.id) .discarded a2.bytes ∗
      ptsTo (pl.atomAddr a3.id) .discarded a3.bytes := by
  have hdup : ctx ⊢ ctx ∗ ctx ∗ ctx :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx (Entails.of_eq (AtomSep.pers_dup ctx)))
  refine Entails.trans hdup (Entails.trans (AtomSep.sepConj_mono
    (Entails.trans h1 (roDataAtomLoaded_ptsTo_bounds hr1 hl1))
    (AtomSep.sepConj_mono (Entails.trans h2 (roDataAtomLoaded_ptsTo_bounds hr2 hl2))
      (Entails.trans h3 (roDataAtomLoaded_ptsTo_bounds hr3 hl3)))) ?_)
  ipm enter as [[pure b1, p1], [[pure b2, p2], [pure b3, p3]]]
  ipm exit
  exact pure_sepConj_intro_left ⟨b1.2, b2.2, b3.2⟩ (by sep_cancel)

private theorem pack_vecDeque0 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗
     ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 (p + 24#64) .full 0#64) ⊢
    VecDequeChainEpochWithCapOwn block p .full 0 [] := by
  dsimp only [VecDequeChainEpochWithCapOwn]
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  refine pure_sepConj_intro_left ⟨hbnd, Nat.zero_le _, by decide, by decide, fun h => h, by decide, by decide, by decide⟩ ?_
  simp only [List.length_nil, ite_true]; sep_perm

private theorem join_u64_pair (p : BitVec 64) (a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
    ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  rw [ptsTo_append (by simp)]; rfl

private theorem join_u128_copy_take32 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : 32 ≤ bs.length) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) =
    ptsTo p .full (bs.take 32) := by
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have h2 : leBytes128 (word128OfBytesLE bs 16) = (bs.drop 16).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have h3 : bs.take 16 ++ (bs.drop 16).take 16 = bs.take 32 := by
    rw [← List.take_append_drop 16 (bs.take 32), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
  rw [h1, h2, ← h3, ptsTo_append (by simp; omega)]
  have hl : (bs.take 16).length = 16 := by simp; omega
  rw [hl]

private theorem join_u128_copy_bytes32 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) =
    ptsTo p .full bs := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using join_u128_copy_take32 p (bs := bs) (by omega)

private theorem chain_new_pack_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (dqIkm : Dfrac) (sretPtr ikmPtr pRoot pNextS pPrevS pNextR pPrevR vdBuf slotPtr : BitVec 64)
    (initialKey padS padR padChain : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB)
    (vdHead physAvail slotsAvail : Nat)
    (hsret_bnd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hpadS : padS.length = 4) (hpadR : padR.length = 4) (hpadChain : padChain.length = 4)
    (hvdHead_lt4 : vdHead < 4)
    (hvdBuf_ne : vdBuf ≠ 0#64) (hvdBuf_al8 : vdBuf.toNat % 8 = 0) (hvdBuf_bnd : vdBuf.toNat + 4 * 112 ≤ 2 ^ 64)
    (hslot_def : slotPtr = vdBuf + BitVec.ofNat 64 (vdHead * 112))
    (hslot_bnd : slotPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hpRoot_ne : pRoot ≠ 0#64) (hpRoot_bnd : pRoot.toNat + 32 ≤ 2 ^ 64)
    (hpNextS_ne : pNextS ≠ 0#64) (hpNextS_bnd : pNextS.toNat + 32 ≤ 2 ^ 64)
    (hpPrevS_ne : pPrevS ≠ 0#64) (hpPrevS_bnd : pPrevS.toNat + 72 ≤ 2 ^ 64)
    (hpNextR_ne : pNextR ≠ 0#64) (hpNextR_bnd : pNextR.toNat + 32 ≤ 2 ^ 64)
    (hpPrevR_ne : pPrevR ≠ 0#64) (hpPrevR_bnd : pPrevR.toNat + 72 ≤ 2 ^ 64)
    (Ppers : SepProp) [SepPersistent Ppers] :
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) initialKey chainStartInfo 96
    (ptsTo pNextR .full (Chain.cedForDirection genr8r dir.switch).next ∗
     ptsTo pNextS .full (Chain.cedForDirection genr8r dir).next ∗
     ptsTo pRoot .full (genr8r.take 32) ∗
     sretWritten sretPtr vdBuf pRoot vdHead dir params ∗
     ptsTo (sretPtr + 84#64) .full padChain ∗
     epochSlotWritten slotPtr pNextS pPrevS pNextR pPrevR padS padR ∗
     m.Block pRoot 32 ∗
     m.Heap (physAvail - chainNewPhysCost) (slotsAvail - chainNewSlotsCost) ∗
     ptsToUninit (slotPtr + 112#64) ((4 - (vdHead + 1)) * 112) ∗
     ptsToUninit vdBuf (vdHead * 112) ∗ m.Block vdBuf (4 * 112) ∗
     m.Block pNextR 32 ∗ ptsToUninit pPrevR 72 ∗ m.Block pPrevR 72 ∗
     m.Block pNextS 32 ∗ ptsToUninit pPrevS 72 ∗ m.Block pPrevS 72 ∗
     ptsTo ikmPtr dqIkm initialKey ∗ Ppers) ⊢
    (ChainResultOwn m.Block sretPtr .full (Chain.new (spqrHkdfWith F) initialKey dir params) ∗
     ptsTo ikmPtr dqIkm initialKey ∗ m.Heap (physAvail - chainNewPhysCost) (slotsAvail - chainNewSlotsCost)) := by
  intro genr8r
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  have h_sr0 : (ptsTo sretPtr .full (leBytes64 4#64 ++ leBytes64 vdBuf) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64)) =
      (ptsToU64 sretPtr .full 4#64 ∗ ptsToU64 (sretPtr + 8#64) .full vdBuf ∗
       ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 vdHead) ∗ ptsToU64 (sretPtr + 24#64) .full 1#64) := by
    rw [ptsTo_append (by simp), ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
      AtomSep.Pure.leBytes64_length, BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl
  let ep0 : ChainEpoch := { send := Chain.cedForDirection genr8r dir, recv := Chain.cedForDirection genr8r dir.switch }
  have hep0 := pack_new_chainEpochOwn m.Block slotPtr pNextS pPrevS pNextR pPrevR
    genr8r padS padR dir hslot_bnd hgen_len hpadS hpadR
    hpNextS_ne hpNextS_bnd hpPrevS_ne hpPrevS_bnd hpNextR_ne hpNextR_bnd hpPrevR_ne hpPrevR_bnd
  have hpack_vd : (ptsToU64 sretPtr .full 4#64 ∗ ptsToU64 (sretPtr + 8#64) .full vdBuf ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 vdHead) ∗
      ptsToU64 (sretPtr + 24#64) .full 1#64 ∗
      ptsToUninit vdBuf (vdHead * 112) ∗ ChainEpochOwn m.Block slotPtr .full ep0 ∗
      ptsToUninit (slotPtr + 112#64) ((4 - (vdHead + 1)) * 112) ∗ m.Block vdBuf (4 * 112)) ⊢
      VecDequeChainEpochOwn m.Block sretPtr .full [ep0] := by
    dsimp only [VecDequeChainEpochOwn, ChainEpochSliceOwn]
    have hadj : slotPtr + 112#64 = vdBuf + BitVec.ofNat 64 ((vdHead + 1) * 112) := by
      rw [hslot_def, Nat.add_mul, Nat.one_mul]; exact addr_add_nat_add vdBuf (vdHead * 112) 112
    rw [hadj]
    refine Entails.trans ?_ (sepExists_intro _ 4)
    refine Entails.trans ?_ (sepExists_intro _ vdHead)
    refine Entails.trans ?_ (sepExists_intro _ vdBuf)
    refine pure_sepConj_intro_left
      ⟨by omega, by simp, by decide, fun h => absurd h (by decide), fun _ => hvdHead_lt4, hvdBuf_ne, hvdBuf_al8, hvdBuf_bnd⟩ ?_
    simp only [List.length_singleton, show ¬(4 = 0) by decide, show vdHead + 1 ≤ 4 by omega, ite_false, ite_true]
    rw [hslot_def]; sep_perm
  have hpack_root : (ptsToU64 (sretPtr + 32#64) .full 32#64 ∗ ptsToU64 (sretPtr + 40#64) .full pRoot ∗
      ptsToU64 (sretPtr + 48#64) .full 32#64 ∗ ptsTo pRoot .full (genr8r.take 32) ∗ m.Block pRoot 32) ⊢
      SpqrByteVecOwn m.Block (sretPtr + 32#64) .full (genr8r.take 32) := by
    dsimp only [SpqrByteVecOwn]
    have hrl : (genr8r.take 32).length = 32 := by simp [hgen_len]
    refine Entails.trans ?_ (sepExists_intro _ 32)
    refine Entails.trans ?_ (sepExists_intro _ pRoot)
    refine pure_sepConj_intro_left
      ⟨add_ofNat_bound (n1 := 32) (n2 := 24) (by omega), by omega, by decide, hpRoot_ne, hpRoot_bnd⟩ ?_
    simp only [hrl, show ¬(32 = 0) by decide, Nat.sub_self, ptsToUninit_zero, ite_false, ite_true, BitVec.add_assoc]
    sep_perm
  dsimp only [sretWritten, epochSlotWritten]
  dsimp only [ptsToU64, ptsToU32] at hep0
  have hs32 : slotPtr + 32#64 + 8#64 = slotPtr + 40#64 := by bv_solve
  have hs56 : slotPtr + 56#64 + 8#64 = slotPtr + 64#64 := by bv_solve
  have hs88 : slotPtr + 88#64 + 8#64 = slotPtr + 96#64 := by bv_solve
  rw [← hs32, ← hs56, ← hs88]
  sep_rw [Entails.of_eq (show (ptsTo slotPtr .full (leBytes64 32#64) ∗ ptsTo (slotPtr + 8#64) .full (leBytes64 pNextS)) =
    ptsTo slotPtr .full (leBytes64 32#64 ++ leBytes64 pNextS) from join_u64_pair slotPtr 32#64 pNextS)]
  sep_rw [Entails.of_eq (show (ptsTo (slotPtr + 32#64) .full (leBytes64 pPrevS) ∗ ptsTo (slotPtr + 32#64 + 8#64) .full (leBytes64 0#64)) =
    ptsTo (slotPtr + 32#64) .full (leBytes64 pPrevS ++ leBytes64 0#64) from join_u64_pair (slotPtr + 32#64) pPrevS 0#64)]
  sep_rw [Entails.of_eq (show (ptsTo (slotPtr + 56#64) .full (leBytes64 32#64) ∗ ptsTo (slotPtr + 56#64 + 8#64) .full (leBytes64 pNextR)) =
    ptsTo (slotPtr + 56#64) .full (leBytes64 32#64 ++ leBytes64 pNextR) from join_u64_pair (slotPtr + 56#64) 32#64 pNextR)]
  sep_rw [Entails.of_eq (show (ptsTo (slotPtr + 88#64) .full (leBytes64 pPrevR) ∗ ptsTo (slotPtr + 88#64 + 8#64) .full (leBytes64 0#64)) =
    ptsTo (slotPtr + 88#64) .full (leBytes64 pPrevR ++ leBytes64 0#64) from join_u64_pair (slotPtr + 88#64) pPrevR 0#64)]
  dsimp only [ChainResultOwn, Chain.new, ChainOwn]
  sep_rw [Entails.of_eq h_sr0]; sep_rw [hep0]; sep_rw [hpack_vd]; sep_rw [hpack_root]
  refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ padChain))
  refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret_bnd, hpadChain⟩ Entails.rfl))
  sep_cancel

/-! ## External Callee Specs & `MidProg` Linking -/

private def hkdfV4Spec (F : ShaState → List (BitVec 8) → ShaState) (heap : Nat → Nat → SepProp)
    (dqIkm : Dfrac) (saltPtr ikmPtr infoPtr outPtr : BitVec 64) (ikm : List (BitVec 8))
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 8 1
    (fun xs =>
      ⌜xs = [saltPtr, 32#64, ikmPtr, BitVec.ofNat 64 ikm.length, infoPtr, 33#64, outPtr, 96#64] ∧
       ikm.length < 2 ^ 60 ∧ saltPtr.toNat + 32 ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
       infoPtr.toNat + 33 ≤ 2 ^ 64 ∧ outPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
      heap pa sa ∗ ptsTo saltPtr .discarded (List.replicate 32 0#8) ∗ ptsTo ikmPtr dqIkm ikm ∗
      ptsTo infoPtr .discarded chainStartInfo ∗ ptsToUninit outPtr 96)
    (fun _ _ =>
      heap pa sa ∗ ptsTo saltPtr .discarded (List.replicate 32 0#8) ∗ ptsTo ikmPtr dqIkm ikm ∗
      ptsTo infoPtr .discarded chainStartInfo ∗ ptsTo outPtr .full (spqrHkdfWith F (List.replicate 32 0#8) ikm chainStartInfo 96))

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1
    (fun xs =>
      let req := (xs.getD 0 0#64).toNat; let align := (xs.getD 1 0#64).toNat
      ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
       mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗ heap pa sa)
    (fun xs rs =>
      let req := (xs.getD 0 0#64).toNat; let ptr := rs.getD 0 0#64
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗ heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req))

private def growV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 1 0
    (fun xs => ⌜xs = [hdrPtr] ∧ 112 * 4 ≤ MAX_MALLOC_REQ ∧
      vecDequeGrowPhysCost 0 ≤ pa ∧ vecDequeGrowSlotsCost 0 ≤ sa⌝ ∗
      VecDequeChainEpochWithCapOwn block hdrPtr .full 0 [] ∗ heap pa sa)
    (fun _ _ => VecDequeChainEpochWithCapOwn block hdrPtr .full 4 [] ∗
      heap (pa - vecDequeGrowPhysCost 0) (sa - vecDequeGrowSlotsCost 0))

private def chainNewExt (pl : LinkPlacement) (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqIkm : Dfrac) (ikmPtr : BitVec 64) (initialKey : List (BitVec 8)) : Arm64EnvCtx where
  symAddr := chainNewSymAddr pl
  callConvs := spqrChainNew_ccTable
  calls := fun s cc sp =>
    (s = 2 ∧ cc = 1 ∧ ∃ pa sa outPtr,
      sp = hkdfV4Spec F heap dqIkm (pl.atomAddr cst32Off0Atom.id) ikmPtr (pl.atomAddr chainStartInfoAtom.id) outPtr initialKey pa sa) ∨
    (s = 3 ∧ cc = 2 ∧ sp = shimV4Spec) ∨
    (s = 4 ∧ cc = 3 ∧ ∃ pa sa, sp = allocV4Spec heap block pa sa) ∨
    (s = 5 ∧ cc = 4 ∧ ∃ hdrPtr pa sa, sp = growV4Spec heap block hdrPtr pa sa)
  callsInd := fun _ _ _ => False

private theorem chainNewExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (dqIkm : Dfrac) (ikmPtr : BitVec 64) (initialKey : List (BitVec 8))
    (hkdfStackNeed allocStackNeed reallocStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hhkdf : ∀ (pa sa : Nat) (dqS dqK dqI : Dfrac) (sPtr kPtr iPtr oPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (hmemcpy : ∀ srcBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs)) :
    Arm64ExtSound onExit ctx (chainNewExt pl F m.Heap m.Block dqIkm ikmPtr initialKey)
      (chainNewStackOf hkdfStackNeed allocStackNeed reallocStackNeed) .sysv := by
  intro s cId c sig sp hCall hLk hSig
  rcases hCall with ⟨rfl, rfl, pa, sa, outPtr, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, pa, sa, rfl⟩ | ⟨rfl, rfl, hdrPtr, pa, sa, rfl⟩
  · have : c = aapcs64CallConv 8 1 0 0 false := Option.some.inj (hLk.symm.trans (show spqrChainNew_ccTable.lookup 1 = some _ by decide))
    subst this
    have : sig = CallSig.c 8 1 hkdfStackNeed .sysv := Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 8 1 _ .sysv (by omega) (by omega)))
    subst this
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun rb => by
        dsimp only [aapcs64GprVals, hkdfToSliceCallSpec]
        refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, hikm60, hs, hk, hi, ho⟩ => ?_
        injection hxs with h0 hxs; injection hxs with h1 hxs; injection hxs with h2 hxs
        injection hxs with h3 hxs; injection hxs with h4 hxs; injection hxs with h5 hxs
        injection hxs with h6 hxs; injection hxs with h7 _
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, by decide, by decide, hikm60, by decide,
          by simpa using hs, hk, by have : chainStartInfo.length = 33 := (by decide); omega, ho⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (hhkdf pa sa .discarded dqIkm .discarded (pl.atomAddr cst32Off0Atom.id) ikmPtr
        (pl.atomAddr chainStartInfoAtom.id) outPtr (List.replicate 32 0#8) initialKey chainStartInfo 96)
  · have : c = aapcs64CallConv 0 0 0 0 false := Option.some.inj (hLk.symm.trans (show spqrChainNew_ccTable.lookup 2 = some _ by decide))
    subst this
    have : sig = CallSig.c 0 0 0 .sysv := Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 0 0 0 .sysv (by omega) (by omega)))
    subst this
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  · have : c = aapcs64CallConv 2 1 0 0 false := Option.some.inj (hLk.symm.trans (show spqrChainNew_ccTable.lookup 3 = some _ by decide))
    subst this
    have : sig = CallSig.c 2 1 allocStackNeed .sysv := Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 2 1 _ .sysv (by omega) (by omega)))
    subst this
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (halloc pa sa)
  · have : c = aapcs64CallConv 1 0 0 0 false := Option.some.inj (hLk.symm.trans (show spqrChainNew_ccTable.lookup 4 = some _ by decide))
    subst this
    have : sig = CallSig.c 1 0 (144 + allocStackNeed + reallocStackNeed) .sysv := Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 1 0 _ .sysv (by omega) (by omega)))
    subst this
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun rb => by
        dsimp only [aapcs64GprVals, vecDequeChainEpochGrowSpec]
        refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, hcap, hpa, hsa⟩ => ?_
        injection hxs with h0 _; exact pure_sepConj_intro_left ⟨h0, hcap, hpa, hsa⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (vec_deque_chain_epoch_grow_sym_ok m hdrPtr 0 [] pa sa allocStackNeed reallocStackNeed
        hpl hctx hshim halloc hrealloc hmemcpy hmemmove)

private theorem chainNewProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (dqIkm : Dfrac) (ikmPtr : BitVec 64) (initialKey : List (BitVec 8))
    (hkdfStackNeed allocStackNeed reallocStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hExt : Arm64ExtSound onExit ctx (chainNewExt pl F m.Heap m.Block dqIkm ikmPtr initialKey)
      (chainNewStackOf hkdfStackNeed allocStackNeed reallocStackNeed) .sysv) :
    Arm64ProgLinked onExit ctx chainNewProg (chainNewExt pl F m.Heap m.Block dqIkm ikmPtr initialKey)
      (chainNewStackOf hkdfStackNeed allocStackNeed reallocStackNeed) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded chainNewAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded chainNewAtom chainNewHintsLive pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (chainNewLiveVeneers pl hpl)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := spqrChainNew_cc) rfl ?_
  intro envCtx hSym _ _ hCallsEnv
  let mcs := 144 + hkdfStackNeed + allocStackNeed + reallocStackNeed
  let cStack : Arm64AtomCalleeDesc → Nat := fun d => chainNewStackOf hkdfStackNeed allocStackNeed reallocStackNeed d.sym
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr chainNewAtom.id) ctx envCtx
      spqrChainNew_cc (chainNewHintsLive.frameSize + mcs) .sysv
      (FrameChunksAbLayout chainNewHintsLive.frameSize chainNewHintsLive.chunks) chainNewL1Live :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit chainNewAtom pl ctx
      spqrChainNew_ccTable spqrChainNew_cc chainNewHintsLive chainNewL1Live envCtx mcs cStack
      rfl (fun _ h => h) chainNewL1Live_no_tls hcode hven chainNewL1Live_atom_ok
      (fun d hd => by
        dsimp only [chainNewHintsLive, spqrChainNew_hints] at hd
        simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with ⟨rfl | rfl | rfl | rfl | rfl, hne⟩ <;> (simp only [cStack, chainNewStackOf, mcs] at *; omega))
      (fun desc calleeCc sig spec hmem hlk hsig hcall => by
        dsimp only [chainNewHintsLive, spqrChainNew_hints] at hmem
        simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨rfl | rfl | rfl | rfl | rfl, hne⟩ <;>
          first
          | (refine ⟨rfl, ?_⟩
             dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
             simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
             exact hCallsEnv _ _ calleeCc sig spec hlk hsig hcall)
          | simp at hne)
      (hDataRefs := fun desc hmem => by
        dsimp only [chainNewHintsLive, spqrChainNew_hints] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl
        rw [hSym]
        dsimp only [chainNewExt, chainNewSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)
      (hSyms := fun desc hmem => by
        dsimp only [chainNewHintsLive, spqrChainNew_hints] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> (
          rw [hSym]
          dsimp only [chainNewExt, chainNewSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl))
  exact arm64NoTpidrWith_mono_stackNeed (by simp only [chainNewHintsLive, spqrChainNew_hints, chainNewStackOf, mcs]; omega) hL1

/-! ## Hoisted Exit Block 5 & `chain_new_atom_ok` -/

private theorem chain_new_block5 {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {pRoot sretPtr vdBuf : BitVec 64} {genr8r : List (BitVec 8)}
    {dir : Direction} {params : ChainParamsPB} {vdHead : Nat} {R : SepProp}
    (hab_bnd : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hgen_len : genr8r.length = 96)
    (hPost : (ptsTo pRoot .full (genr8r.take 32) ∗ sretWritten sretPtr vdBuf pRoot vdHead dir params ∗ R) ⊢
      post [.int .w64 pRoot]) :
    (genr8rChunks (ab 0) genr8r dir ∗
     ptsTo (ab 0 + 96#64) .full (leBytes64 4#64) ∗ ptsTo (ab 0 + 104#64) .full (leBytes64 vdBuf) ∗
     ptsTo (ab 0 + 112#64) .full (leBytes64 (BitVec.ofNat 64 vdHead)) ∗ ptsTo (ab 0 + 120#64) .full (leBytes64 1#64) ∗
     ptsToUninit pRoot 32 ∗ ptsToUninit sretPtr 84 ∗ R) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased chainNewProg ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext
      { tlsBase := 0#64 } chainNewL1Live ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 128, align := 16 }] ab ∗ post rets))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 128, align := 16 }] ab ∗ post rets))
      (fun o _ => onExit o) 5
      [.int .w64 pRoot, .int .w64 (BitVec.zeroExtend 64 params.maxOooKeys),
       .int .w64 (BitVec.zeroExtend 64 dir.toI32), .int .w64 (BitVec.zeroExtend 64 params.maxJump),
       .int .w64 sretPtr, .int .w64 (ab 0 + 128#64)] := by
  have hj (off : BitVec 64) (a b : BitVec 64) :
      (ptsTo (ab 0 + off) .full (leBytes64 a) ∗ ptsTo (ab 0 + (off + 8#64)) .full (leBytes64 b)) =
      ptsTo (ab 0 + off) .full (Val.encodeLE .w128 (.v128 (b ++ a))) := by
    rw [ProofLib.V4.L2.encodeLE_w128_append, ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w64]
    simpa [ptsToU64, BitVec.add_assoc] using join_u64_pair (ab 0 + off) a b
  have h128 (a b : BitVec 64) : leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
    rw [← ProofLib.V4.Tactics.val_encodeLE_w128, ProofLib.V4.L2.encodeLE_w128_append,
      ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w64]
  dsimp only [genr8rChunks]
  rw [split_uninit_32 pRoot, split_uninit_84_sret sretPtr]
  sep_rw [Entails.of_eq (hj 96#64 4#64 vdBuf)]
  sep_rw [Entails.of_eq (hj 112#64 (BitVec.ofNat 64 vdHead) 1#64)]
  rw [← ProofLib.V4.Tactics.val_encodeLE_w128 (word128OfBytesLE genr8r 0),
      ← ProofLib.V4.Tactics.val_encodeLE_w128 (word128OfBytesLE genr8r 16)]
  prog_enter; prog_steps_block
  simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w32,
    ProofLib.V4.Tactics.val_encodeLE_w128, h128]
  have hgen_re : genr8rChunks (ab 0) genr8r dir ⊢ |==> ptsToUninit (ab 0) 96 := by
    rw [← genr8r_split_dir (ab 0) genr8r dir hgen_len]; exact hgen_len ▸ AtomSep.ptsTo_uninit_of_full (ab 0) genr8r
  have hvd_re : (ptsTo (ab 0 + 96#64) .full (leBytes64 4#64 ++ leBytes64 vdBuf) ∗
      ptsTo (ab 0 + 112#64) .full (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64)) ⊢
      |==> ptsToUninit (ab 0 + 96#64) 32 := by
    refine Entails.trans (AtomSep.sepConj_mono
      (by simpa using AtomSep.ptsTo_uninit_of_full (ab 0 + 96#64) (leBytes64 4#64 ++ leBytes64 vdBuf))
      (by simpa using AtomSep.ptsTo_uninit_of_full (ab 0 + 112#64) (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64))) ?_
    simpa [BitVec.add_assoc] using bupd_uninit_join (p := ab 0 + 96#64) (m := 16) (n := 16) (by decide)
  have hab_re : (genr8rChunks (ab 0) genr8r dir ∗
      ptsTo (ab 0 + 96#64) .full (leBytes64 4#64 ++ leBytes64 vdBuf) ∗
      ptsTo (ab 0 + 112#64) .full (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64)) ⊢
      |==> midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 128, align := 16 }] ab := by
    rw [show midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 128, align := 16 }] ab =
      (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) from rfl]
    refine Entails.trans (AtomSep.sepConj_mono hgen_re hvd_re)
      (Entails.trans (bupd_uninit_join (p := ab 0) (m := 96) (n := 32) (by decide))
        (AtomSep.bupd_mono (pure_sepConj_intro_left hab_bnd (by sep_perm))))
  refine Entails.trans (by dsimp only [genr8rChunks, sretWritten]; sep_perm : _ ⊢
    (genr8rChunks (ab 0) genr8r dir ∗
     ptsTo (ab 0 + 96#64) .full (leBytes64 4#64 ++ leBytes64 vdBuf) ∗
     ptsTo (ab 0 + 112#64) .full (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64)) ∗
    ((ptsTo pRoot .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
      ptsTo (pRoot + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16))) ∗
     sretWritten sretPtr vdBuf pRoot vdHead dir params ∗ R)) ?_
  rw [join_u128_copy_take32 pRoot (bs := genr8r) (by omega)]
  exact Entails.trans (AtomSep.sepConj_mono hab_re (Entails.trans hPost (AtomSep.bupd_intro _)))
    (AtomSep.bupd_sepConj _ _)

private theorem wpProgOps_call_alloc {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {sym : SymId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa req align : Nat} {Pre F : SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym 3 (allocV4Spec heap block pa sa))
    (hArgs : envGetList env argVars = [.int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 align)])
    (hPure : 1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa)
    (hPre : Pre ⊢ heap pa sa ∗ F)
    (hCont : ∀ ptr : BitVec 64, ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      (heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req) ∗ ptsToUninit ptr req ∗ block ptr req ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab
          (fun o _ => onExit o) rest (.int .w64 ptr :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab
      (fun o _ => onExit o) (.call sym 3 argVars :: rest) env k := by
  have hreq_lt : req < 2 ^ 64 := by have : MAX_MALLOC_REQ < 2 ^ 64 := (by decide); omega
  have hreq_eq : (BitVec.ofNat 64 req).toNat = req := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hreq_lt
  have hal_eq : (BitVec.ofNat 64 align).toNat = align := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine wpProgOps_call_ext_gpr1 (xs := [BitVec.ofNat 64 req, BitVec.ofNat 64 align]) (F := F)
    hNone hExt hArgs rfl
    (Entails.trans hPre (AtomSep.sepConj_mono_left _
      (pure_sepConj_intro_left (by simpa only [List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD, hreq_eq, hal_eq] using hPure) Entails.rfl))) ?_
  intro ptr
  dsimp only [List.getD, List.getElem?_cons_zero, Option.getD]; rw [hreq_eq]
  refine Entails.trans (by sep_perm) ?_
  exact AtomSep.pure_sepConj_elim_left fun ⟨hne, hal, hva, hbnd⟩ =>
    Entails.trans (by sep_perm) (hCont ptr hne hal hva hbnd)

private theorem decodeLE_w64_slice0 (v : BitVec 64) :
    Val.decodeLE .w64 (List.take 8 (List.drop 0 (leBytes64 v))) = .int .w64 v := by
  rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq (by simp))]
  exact ProofLib.V4.Tactics.val_decodeLE_w64 v

private theorem wpProgOps_call_materialize {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {len : Nat} {Pre F : SepProp} (hPre : Pre ⊢ ptsToUninit addr len ∗ F)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab
        (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab
      (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  Entails.trans hPre <|
    (ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall P ext cfg ab (fun o _ => onExit o) sym cc argVars rest env k).elim_uninit
      addr len F hCont

local macro "v5_shim_alloc" hShim:term "," hAlloc:term "," hp:term "with" ptr:ident hne:ident hbnd:ident : tactic => `(tactic| (
  apply wpProgOps_call_ext_gpr0 (xs := []) (hNone := rfl) (hExt := $hShim) (hArgs := rfl) (hLen := rfl)
    (hPre := Entails.of_eq (AtomSep.emp_sepConj _).symm)
  rw [AtomSep.emp_sepConj]; prog_steps_block
  refine wpProgOps_call_alloc rfl ($hAlloc) rfl ($hp) (Entails.of_eq (by sep_perm)) ?_
  intro $ptr $hne _ _ $hbnd; prog_steps_block
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [beq_iff_eq]; exact $hne))]))

private theorem chain_new_block4 {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pPrevS pNextS pPrevR pNextR sretPtr cst16Addr : BitVec 64} {genr8r : List (BitVec 8)}
    {dir : Direction} {params : ChainParamsPB} {pa4 sa4 : Nat} {R : SepProp}
    (ha96_bnd : (ab 0 + 96#64).toNat + 32 ≤ 2 ^ 64)
    (hpa4 : vecDequeGrowPhysCost 0 + mallocPhysCost 32 ≤ pa4)
    (hsa4 : vecDequeGrowSlotsCost 0 + mallocSlotsCost 32 ≤ sa4)
    (hSym6 : ext.symAddr 6 = cst16Addr)
    (hGrow : ext.calls 5 4 (growV4Spec heap block (ab 0 + 96#64) pa4 sa4))
    (hShim : ext.calls 3 2 shimV4Spec)
    (hAlloc : ext.calls 4 3 (allocV4Spec heap block (pa4 - vecDequeGrowPhysCost 0) (sa4 - vecDequeGrowSlotsCost 0)))
    (hBlock5 : ∀ (vdHead : Nat) (vdBuf pRoot : BitVec 64) (padS padR : List (BitVec 8)),
      vdHead < 4 → vdBuf ≠ 0#64 → vdBuf.toNat % 8 = 0 → vdBuf.toNat + 4 * 112 ≤ 2 ^ 64 →
      pRoot ≠ 0#64 → pRoot.toNat + 32 ≤ 2 ^ 64 → padS.length = 4 → padR.length = 4 →
      let slotPtr := vdBuf + BitVec.ofNat 64 (vdHead * 112)
      (ptsTo (ab 0 + dirRecvOff dir) .full (leBytes128 (word128OfBytesLE (Chain.cedForDirection genr8r dir.switch).next 0)) ∗
       ptsTo (ab 0 + dirRecvOff dir + 16#64) .full (leBytes128 (word128OfBytesLE (Chain.cedForDirection genr8r dir.switch).next 16)) ∗
       ptsTo pNextR .full (leBytes128 (word128OfBytesLE (Chain.cedForDirection genr8r dir.switch).next 0)) ∗
       ptsTo (pNextR + 16#64) .full (leBytes128 (word128OfBytesLE (Chain.cedForDirection genr8r dir.switch).next 16)) ∗
       ptsTo (ab 0 + 96#64) .full (leBytes64 4#64) ∗ ptsTo (ab 0 + 104#64) .full (leBytes64 vdBuf) ∗
       ptsTo (ab 0 + 112#64) .full (leBytes64 (BitVec.ofNat 64 vdHead)) ∗ ptsTo (ab 0 + 120#64) .full (leBytes64 1#64) ∗
       ptsTo cst16Addr .discarded (leBytes128 0x0000000000000048_0000000000000020#128) ∗
       ptsToUninit vdBuf (vdHead * 112) ∗ ptsToUninit (slotPtr + 112#64) ((4 - (vdHead + 1)) * 112) ∗
       block vdBuf (4 * 112) ∗ epochSlotWritten slotPtr pNextS pPrevS pNextR pPrevR padS padR ∗
       ptsToUninit pRoot 32 ∗ block pRoot 32 ∗
       heap (pa4 - vecDequeGrowPhysCost 0 - mallocPhysCost 32) (sa4 - vecDequeGrowSlotsCost 0 - mallocSlotsCost 32) ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased chainNewProg ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext
        { tlsBase := 0#64 } chainNewL1Live ab post tailPost (fun o _ => onExit o) 5
        [.int .w64 pRoot, .int .w64 (BitVec.zeroExtend 64 params.maxOooKeys),
         .int .w64 (BitVec.zeroExtend 64 dir.toI32), .int .w64 (BitVec.zeroExtend 64 params.maxJump),
         .int .w64 sretPtr, .int .w64 (ab 0 + 128#64)]) :
    (ptsTo (ab 0 + dirRecvOff dir) .full (leBytes128 (word128OfBytesLE (Chain.cedForDirection genr8r dir.switch).next 0)) ∗
     ptsTo (ab 0 + dirRecvOff dir + 16#64) .full (leBytes128 (word128OfBytesLE (Chain.cedForDirection genr8r dir.switch).next 16)) ∗
     ptsToUninit pNextR 32 ∗
     ptsTo (ab 0 + 96#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
     ptsTo (ab 0 + 104#64) .full (Val.encodeLE .w64 (.int .w64 8#64)) ∗
     ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
     ptsTo (ab 0 + 120#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
     ptsTo cst16Addr .discarded (leBytes128 0x0000000000000048_0000000000000020#128) ∗
     heap pa4 sa4 ∗ R) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased chainNewProg ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext
      { tlsBase := 0#64 } chainNewL1Live ab post tailPost (fun o _ => onExit o) 4
      [.int .w64 pNextR, .int .w64 (BitVec.zeroExtend 64 params.maxOooKeys),
       .int .w64 (BitVec.zeroExtend 64 dir.toI32), .int .w64 (BitVec.zeroExtend 64 params.maxJump),
       .int .w64 sretPtr, .int .w64 (ab 0 + 128#64), .int .w64 pPrevS, .int .w64 pNextS,
       .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 32#64), .int .w64 pPrevR] := by
  sep_rw [Entails.of_eq (split_uninit_32 pNextR)]
  rw [← ProofLib.V4.Tactics.val_encodeLE_w128 (word128OfBytesLE (Chain.cedForDirection genr8r dir.switch).next 0),
      ← ProofLib.V4.Tactics.val_encodeLE_w128 (word128OfBytesLE (Chain.cedForDirection genr8r dir.switch).next 16)]
  prog_enter; prog_steps_block
  rw [dir_recv_select dir (ab 0)]; prog_steps_block
  sep_rw [pack_vecDeque0 block (ab 0 + 96#64) ha96_bnd]
  refine wpProgOps_call_ext_gpr0 (xs := [ab 0 + 96#64]) rfl hGrow rfl rfl
    (Entails.trans (Entails.of_eq (by sep_perm : _ = (VecDequeChainEpochWithCapOwn block (ab 0 + 96#64) .full 0 [] ∗ heap pa4 sa4) ∗ _))
      (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by decide, by omega, by omega⟩ Entails.rfl))) ?_
  dsimp only [VecDequeChainEpochWithCapOwn]
  rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun vdHead => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun vdBuf => ?_
  refine Entails.trans (by sep_perm) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, _, _, _, hlt, hvdBuf_ne, hvdBuf_al8, hvdBuf_bnd⟩ => ?_
  have hvdHead_lt4 : vdHead < 4 := hlt (by decide)
  simp only [show ¬(4 = 0) by decide, show vdHead ≤ 4 by omega, ChainEpochSliceOwn, List.length_nil,
    Nat.add_zero, ite_false, ite_true, AtomSep.emp_sepConj, ptsToU64,
    show ab 0 + 96#64 + 8#64 = ab 0 + 104#64 by bv_solve,
    show ab 0 + 96#64 + 16#64 = ab 0 + 112#64 by bv_solve,
    show ab 0 + 96#64 + 24#64 = ab 0 + 120#64 by bv_solve]
  let slotPtr := vdBuf + BitVec.ofNat 64 (vdHead * 112)
  prog_steps 8; simp only [decodeLE_w64_slice0]; prog_steps 3
  have hsym6 : (progArch arm64V4Arch .erased chainNewProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext 6 = cst16Addr := hSym6
  rw [hsym6, ← ProofLib.V4.Tactics.val_encodeLE_w128 0x0000000000000048_0000000000000020#128]
  prog_steps 2
  have hge_f : (4#64).ule (BitVec.ofNat 64 vdHead) = false := by simp [BitVec.ule, BitVec.toNat_ofNat]; omega
  have hslot_eq : vdBuf + (BitVec.ofNat 64 vdHead - 0#64) * 112#64 = slotPtr := by
    rw [BitVec.sub_zero]; exact madd_112_eq vdBuf (by omega)
  have hspl_vd : ptsToUninit slotPtr ((4 - vdHead) * 112) =
      (ptsToUninit slotPtr 112 ∗ ptsToUninit (slotPtr + 112#64) ((4 - (vdHead + 1)) * 112)) := by
    rw [show (4 - vdHead) * 112 = 112 + (4 - (vdHead + 1)) * 112 by omega, AtomSep.ptsToUninit_add (by omega)]
  simp only [hge_f, Bool.not_false, ↓reduceIte, hslot_eq]
  sep_rw [Entails.of_eq hspl_vd]; sep_rw [Entails.of_eq (split_uninit_112_epoch slotPtr)]
  prog_steps_block
  refine wpProgOps_call_materialize (addr := slotPtr + 52#64) (len := 4) (Entails.of_eq (by sep_perm)) ?_
  intro padS hpadS
  refine wpProgOps_call_materialize (addr := slotPtr + 108#64) (len := 4) (Entails.of_eq (by sep_perm)) ?_
  intro padR hpadR
  v5_shim_alloc hShim, hAlloc, ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩ with pRoot hpRoot_ne hpRoot_bnd
  simp only [ProofLib.V4.Tactics.val_encodeLE_w128, ProofLib.V4.Tactics.val_encodeLE_w64,
    ProofLib.V4.Tactics.val_encodeLE_w32]
  exact Entails.trans (by dsimp only [epochSlotWritten]; sep_perm) (hBlock5 vdHead vdBuf pRoot padS padR hvdHead_lt4 hvdBuf_ne hvdBuf_al8 hvdBuf_bnd hpRoot_ne hpRoot_bnd hpadS hpadR)

section ChainNewProof
attribute [local irreducible] spqrHkdfWith

public theorem chain_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (dqIkm : Dfrac) (sretPtr ikmPtr : BitVec 64)
    (initialKey : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hhkdf : ∀ (pa sa : Nat) (dqS dqK dqI : Dfrac) (sPtr kPtr iPtr oPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs)) :
    AbiCallOk onExit (pl.atomAddr chainNewAtom.id) ctx
      (chainNewSpec F m.Heap m.Block dqIkm sretPtr ikmPtr initialKey dir params
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed) := by
  have hExt := chainNewExt_sound F m dqIkm ikmPtr initialKey hkdfStackNeed allocStackNeed reallocStackNeed
    hpl hctx hhkdf hshim halloc hrealloc hmemcpy hmemmove
  have hLinked := chainNewProg_linked F m dqIkm ikmPtr initialKey hkdfStackNeed allocStackNeed reallocStackNeed
    hpl hctx hExt
  refine abiCallOk_of_wpProgCall_gpr (sym := 8) (ccId := 0) (nArgs := 6) (nRets := 1)
    (tp := 0#64) hLinked (show spqrChainNew_ccTable.lookup 0 = some (aapcs64CallConv 6 1 0 0 false) by decide)
    (by simp only [chainNewStackOf, chainNewSpec]; omega)
    (fun xs =>
      ⌜xs.length = 6 ∧ xs.getD 0 0#64 = sretPtr ∧ xs.getD 1 0#64 = ikmPtr ∧
       xs.getD 2 0#64 = BitVec.ofNat 64 initialKey.length ∧
       (xs.getD 3 0#64).truncate 32 = dir.toI32 ∧ (xs.getD 4 0#64).truncate 32 = params.maxJump ∧
       (xs.getD 5 0#64).truncate 32 = params.maxOooKeys ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
       initialKey.length < 2 ^ 60 ∧ ikmPtr.toNat + initialKey.length ≤ 2 ^ 64 ∧
       chainNewPhysCost ≤ physAvail ∧ chainNewSlotsCost ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 0x58 ∗ ptsTo ikmPtr dqIkm initialKey ∗ m.Heap physAvail slotsAvail)
    (fun _ _ =>
      ChainResultOwn m.Block sretPtr .full (Chain.new (spqrHkdfWith F) initialKey dir params) ∗
      ptsTo ikmPtr dqIkm initialKey ∗ m.Heap (physAvail - chainNewPhysCost) (slotsAvail - chainNewSlotsCost))
    (fun rb => by
      dsimp only [chainNewSpec, aapcs64GprVals]
      refine AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, hsret, hikm60, hikmB, hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left ⟨rfl, h0, h1, h2, h3, h4, h5, hsret, hikm60, hikmB, hpa, hsa⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  match xs, hlen with
  | [x0, x1, x2, x3, x4, x5], _ =>
    have hro_start : ctx ⊢ RODataAtomLoaded chainStartInfoAtom pl :=
      Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
    have hro_f0 : ctx ⊢ RODataAtomLoaded cst16Offf0Atom pl :=
      Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
    have hro := rodata_extract_3 cst32Off0Atom chainStartInfoAtom cst16Offf0Atom hro_cst32 hro_start hro_f0
    rw [cst32Off0Atom_bytes, chainStartInfoAtom_bytes, cst16Offf0Atom_bytes128] at hro
    refine Entails.trans (AtomSep.sepConj_mono_left _ hro) ?_
    ipm enter as [[pure hro_bnds, hro32, hroInfo, hroF0], [pure hpre_p, hsret, hikm, hheap]]
    ipm exit
    rcases hro_bnds with ⟨hcst32_bnd, hinfo_bnd, hf0_bnd⟩
    rcases hpre_p with ⟨_, hx0, hx1, hx2, hx3, hx4, hx5, hsret_bnd, hikm_lt60, hikm_bnd, hpa_in, hsa_in⟩
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] at hx0 hx1 hx2 hx3 hx4 hx5
    subst x0 x1 x2
    -- Materialize 4-byte Chain padding at sretPtr + 84 right at entry, keep sretPtr 84B unsplit
    rw [show (88 : Nat) = 84 + 4 from rfl, AtomSep.ptsToUninit_add (by decide)]
    prog_materialize (sretPtr + 84#64)
    intro padChain hpadChain
    -- Inline Chain::new body
    dsimp only [List.map]
    prog_inline
    intro ab _
    rw [show chainNewL1Live.allocas = [{ size := 128, align := 16 }] from rfl]
    rw [show midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 128, align := 16 }] ab =
      (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) from rfl]
    ipm enter as [hrest, [pure hab_bnd, halloca, _]]
    ipm have halloca_spl consuming halloca by Entails.of_eq (split_uninit_128_6x16_4x8 (ab 0))
    ipm exit
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) initialKey chainStartInfo 96
    have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
    have ha96_bnd : (ab 0 + 96#64).toNat + 32 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 96) (n2 := 32) (by omega)
    let pa1 := physAvail - mallocPhysCost 72; let sa1 := slotsAvail - mallocSlotsCost 72
    let pa2 := pa1 - mallocPhysCost 32; let sa2 := sa1 - mallocSlotsCost 32
    let pa3 := pa2 - mallocPhysCost 72; let sa3 := sa2 - mallocSlotsCost 72
    let pa4 := pa3 - mallocPhysCost 32; let sa4 := sa3 - mallocSlotsCost 32
    let pa5 := pa4 - vecDequeGrowPhysCost 0; let sa5 := sa4 - vecDequeGrowSlotsCost 0
    have hgr_p : vecDequeGrowPhysCost 0 = mallocPhysCost 448 := by unfold vecDequeGrowPhysCost; rfl
    have hgr_s : vecDequeGrowSlotsCost 0 = mallocSlotsCost 448 := by unfold vecDequeGrowSlotsCost; rfl
    have hpa5_eq : pa5 - mallocPhysCost 32 = physAvail - chainNewPhysCost := by
      dsimp only [pa5, pa4, pa3, pa2, pa1, chainNewPhysCost]; rw [hgr_p]; omega
    have hsa5_eq : sa5 - mallocSlotsCost 32 = slotsAvail - chainNewSlotsCost := by
      dsimp only [sa5, sa4, sa3, sa2, sa1, chainNewSlotsCost]; rw [hgr_s]; omega
    have hShim : (chainNewExt pl F m.Heap m.Block dqIkm ikmPtr initialKey).calls 3 2 shimV4Spec :=
      Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    have hAlloc (pa sa : Nat) :
        (chainNewExt pl F m.Heap m.Block dqIkm ikmPtr initialKey).calls 4 3 (allocV4Spec m.Heap m.Block pa sa) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, pa, sa, rfl⟩))
    -- Block 0: zero ab 0 [0..96), call hkdf -> genr8r, init VecDeque0, shim + alloc(72) -> pPrevS
    prog_enter; prog_steps_block
    have hrec96 := reclaim_6x16_to_96 (ab 0) (Val.encodeLE .w128 (.v128 0#128)) (Val.encodeLE_length .w128 _)
    ipm enter as [h80, h64, h48, h32, h16, h0, hrest0]
    ipm update h96 consuming [h0, h16, h32, h48, h64, h80] by hrec96
    ipm exit
    have hsym (s : SymId) :
        (progArch arm64V4Arch .erased chainNewProg (chainNewExt pl F m.Heap m.Block dqIkm ikmPtr initialKey)
          { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
          (chainNewExt pl F m.Heap m.Block dqIkm ikmPtr initialKey) s = chainNewSymAddr pl s := rfl
    rw [hsym 0, hsym 1, show chainNewSymAddr pl 0 = pl.atomAddr cst32Off0Atom.id from rfl,
      show chainNewSymAddr pl 1 = pl.atomAddr chainStartInfoAtom.id from rfl]
    let R_sret : SepProp := ptsTo (sretPtr + 84#64) .full padChain ∗ ptsToUninit sretPtr 84
    let F_hkdf : SepProp := R_sret ∗
      ptsTo (pl.atomAddr cst16Offf0Atom.id) .discarded (leBytes128 0x0000000000000048_0000000000000020#128) ∗
      ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
      ptsToUninit (ab 0 + 112#64) 8 ∗ ptsToUninit (ab 0 + 120#64) 8
    apply wpProgOps_call_ext_gpr1
      (xs := [pl.atomAddr cst32Off0Atom.id, 32#64, ikmPtr, BitVec.ofNat 64 initialKey.length,
              pl.atomAddr chainStartInfoAtom.id, 33#64, ab 0, 96#64])
      (F := F_hkdf) (hNone := rfl) (hExt := Or.inl ⟨rfl, rfl, physAvail, slotsAvail, ab 0, rfl⟩)
      (hArgs := rfl) (hLen := rfl)
    · refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, hikm_lt60, by have : cst32Off0Atom.size = 32 := rfl; omega,
         hikm_bnd, by have : chainStartInfoAtom.size = 33 := rfl; omega, by omega⟩ Entails.rfl))
      dsimp only [F_hkdf, R_sret]; sep_cancel
    intro rvHk
    dsimp only [F_hkdf]; prog_steps_block
    v5_shim_alloc hShim, hAlloc physAvail slotsAvail,
      ⟨by decide, by decide, by decide, by decide,
       by dsimp only [chainNewPhysCost] at *; omega, by dsimp only [chainNewSlotsCost] at *; omega⟩
      with pPrevS hpPrevS_ne hpPrevS_bnd
    -- Block 1: shim + alloc(32) -> pNextS
    prog_enter; prog_steps_block
    v5_shim_alloc hShim, hAlloc pa1 sa1,
      ⟨by decide, by decide, by decide, by decide,
       by dsimp only [pa1, chainNewPhysCost] at *; omega, by dsimp only [sa1, chainNewSlotsCost] at *; omega⟩
      with pNextS hpNextS_ne hpNextS_bnd
    -- Block 2: split genr8r by dir, copy send slice to pNextS, shim + alloc(72) -> pPrevR
    sep_rw [Entails.of_eq (genr8r_split_dir (ab 0) genr8r dir hgen_len)]
    dsimp only [genr8rChunks]
    sep_rw [Entails.of_eq (split_uninit_32 pNextS)]
    rw [← ProofLib.V4.Tactics.val_encodeLE_w128 (word128OfBytesLE (Chain.cedForDirection genr8r dir).next 0),
        ← ProofLib.V4.Tactics.val_encodeLE_w128 (word128OfBytesLE (Chain.cedForDirection genr8r dir).next 16)]
    prog_enter; prog_steps_block
    rw [hx3, dir_send_select dir (ab 0)]; prog_steps_block
    v5_shim_alloc hShim, hAlloc pa2 sa2,
      ⟨by decide, by decide, by decide, by decide,
       by dsimp only [pa2, pa1, chainNewPhysCost] at *; omega, by dsimp only [sa2, sa1, chainNewSlotsCost] at *; omega⟩
      with pPrevR hpPrevR_ne hpPrevR_bnd
    -- Block 3: shim + alloc(32) -> pNextR
    prog_enter; prog_steps_block
    v5_shim_alloc hShim, hAlloc pa3 sa3,
      ⟨by decide, by decide, by decide, by decide,
       by dsimp only [pa3, pa2, pa1, chainNewPhysCost] at *; omega, by dsimp only [sa3, sa2, sa1, chainNewSlotsCost] at *; omega⟩
      with pNextR hpNextR_ne hpNextR_bnd
    -- Block 4: delegate to hoisted `chain_new_block4` with opaque frame `R`!
    rw [hx4, hx5]
    refine Entails.trans (Entails.of_eq (by sep_perm))
      (chain_new_block4 (heap := m.Heap) (block := m.Block) (genr8r := genr8r) (dir := dir)
        (params := params) (pa4 := pa4) (sa4 := sa4) ha96_bnd
        (by dsimp only [pa4, pa3, pa2, pa1, chainNewPhysCost] at *; rw [hgr_p]; omega)
        (by dsimp only [sa4, sa3, sa2, sa1, chainNewSlotsCost] at *; rw [hgr_s]; omega)
        rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 96#64, pa4, sa4, rfl⟩)))
        hShim (hAlloc pa5 sa5) ?_)
    intro vdHead vdBuf pRoot padS padR hvdHead_lt4 hvdBuf_ne hvdBuf_al8 hvdBuf_bnd hpRoot_ne hpRoot_bnd hpadS hpadR
    let slotPtr := vdBuf + BitVec.ofNat 64 (vdHead * 112)
    have hslot_bnd : slotPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := vdHead * 112) (n2 := 112) (by omega)
    -- Block 5: delegate to hoisted `chain_new_block5` with opaque frame `R`!
    dsimp only [R_sret]
    have hsend_len : (Chain.cedForDirection genr8r dir).next.length = 32 := by
      cases dir <;> simp [Chain.cedForDirection, CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.new, hgen_len]
    have hrecv_len : (Chain.cedForDirection genr8r dir.switch).next.length = 32 := by
      cases dir <;> simp [Chain.cedForDirection, Direction.switch, CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.new, hgen_len]
    sep_rw [Entails.of_eq (join_u128_copy_bytes32 pNextS hsend_len)]
    sep_rw [Entails.of_eq (join_u128_copy_bytes32 pNextR hrecv_len)]
    refine Entails.trans (Entails.of_eq (by dsimp only [genr8rChunks]; sep_perm))
      (chain_new_block5 (vdBuf := vdBuf) (vdHead := vdHead) hab_bnd hgen_len ?_)
    rw [hpa5_eq, hsa5_eq]
    dsimp only [matchGprList]
    have hpk := chain_new_pack_post F m dqIkm sretPtr ikmPtr pRoot pNextS pPrevS pNextR pPrevR
      vdBuf slotPtr initialKey padS padR padChain dir params vdHead physAvail slotsAvail
      hsret_bnd hpadS hpadR hpadChain hvdHead_lt4 hvdBuf_ne hvdBuf_al8 hvdBuf_bnd rfl hslot_bnd
      hpRoot_ne hpRoot_bnd hpNextS_ne hpNextS_bnd hpPrevS_ne hpPrevS_bnd hpNextR_ne hpNextR_bnd
      hpPrevR_ne hpPrevR_bnd
      (ptsTo (pl.atomAddr cst16Offf0Atom.id) .discarded (leBytes128 0x0000000000000048_0000000000000020#128) ∗
       ptsTo (pl.atomAddr cst32Off0Atom.id) .discarded (List.replicate 32 0#8) ∗
       ptsTo (pl.atomAddr chainStartInfoAtom.id) .discarded chainStartInfo)
    exact Entails.trans (by sep_perm) hpk

end ChainNewProof
end LibsignalBinary.Proofs.Spqr.ChainNewCore
