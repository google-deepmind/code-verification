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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure

/-!
# SPQR v1.6.0 `Chain::from_pb` Post-Loop Convergence (`LibsignalBinary.Proofs.Spqr.ChainFromPbAfter`)

Proves `fromPb_after_318` (`0x318..0x490`) for `Chain::from_pb` and re-exports `chainFromPbSpec`
and helper lemmas from `ChainFromPbAfterBase` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainFromPbAfter

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToUninit regsOwn ptsToUninit_zero
)
open AtomSep.Pure (leBytes64_word64OfBytesLE)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (
  Direction ChainPB ChainEpoch ChainEpochPB Chain
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn VecDequeChainEpochOwn
  ChainEpochSliceOwn ChainEpochPBSliceOwn ChainOwn ChainResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainFromPbAtom SpqrChainPlacement SpqrChainCodeCtx
  add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  dealloc_no_refund_ok reaches_forget_ptsTo reaches_merge_uninit
  lsl7_sub_lsl4 ofNat64_eq_zero_iff drop_slice_chain_epoch_atom_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (
  drop_slice_epoch_pb_atom_ok drop_slice_epoch_pb_empty_atom_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain (
  drop_slice_chain_epoch_empty_atom_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_materialize_uninit reaches_join_ptsTo reaches_split_ptsTo
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbPure (
  sub_ofNat112_mul_inv7 chainPBHdr80 chainPBHdr80_length
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbExitsBase (
  SimdPreserved FromPbAt318
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase (
  exactAbiPost chainFromPbSpec chainFromPbSpec_frameX16 chainFromPbSpec_frameX30
  CalleeSavedSlots192 reaches_pack_err_sret1 reaches_pack_err_sret16
  reaches_forget_fromPb_stack96 csel_sub_lo_zero csel_min_lo_eq csel_eq_buf_count
  linksFromPb_err_eq_stateDecode chainPBHdr80_read64 chainPBHdr80_read68
  fromPb_finish_err_3e4 fromPb_finish_err_470
)

export LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase (
  chainFromPbSpec CalleeSavedSlots192 reaches_pack_err_sret1 fromPb_finish_err_3e4
)

/-! ## Post-Loop Convergence `0x318..0x490` (`fromPb_after_318`) -/

abbrev FromPbAfterRest (block : BitVec 64 → Nat → SepProp)
    (spF pbPtr sretPtr bufPtr nrBufPtr : BitVec 64)
    (pb : ChainPB) (cap nrCap : Nat) (pTag : BitVec 32) (pTailW : BitVec 64)
    (rb0 : AtomSep.MachineRegs) : SepProp :=
  ptsTo (spF + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pb.nextRoot.length)) ∗
  ptsTo (spF + 0x18#64) .full (leBytes64 pb.currentEpoch) ∗
  ptsTo (spF + 0x20#64) .full (leBytes64 pb.sendEpoch) ∗
  ptsToUninit (spF + 0x28#64) 4 ∗
  ptsTo (spF + 0x2c#64) .full (leBytes32 pb.direction) ∗
  ptsTo (spF + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
  CalleeSavedSlots192 rb0 ∗
  ptsTo pbPtr .full
    (chainPBHdr80 cap bufPtr pb.links.length nrCap nrBufPtr pb.nextRoot.length
      pb.currentEpoch pb.sendEpoch pTag (leBytes64 pTailW) pb.direction) ∗
  (if cap = 0 then emp
   else ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
       ((cap - pb.links.length) * 112) ∗
     block bufPtr (cap * 112)) ∗
  (if nrCap = 0 then emp
   else ptsTo nrBufPtr .full pb.nextRoot ∗
     ptsToUninit (nrBufPtr + BitVec.ofNat 64 pb.nextRoot.length) (nrCap - pb.nextRoot.length) ∗
     block nrBufPtr nrCap) ∗
  ptsToUninit sretPtr 88

private theorem sp192_toNat {sp : BitVec 64} (h : 192 ≤ sp.toNat) :
    (sp - 192#64).toNat = sp.toNat - 192 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 192 ≤ sp.toNat; omega)]; rfl

private theorem ptsTo_append_u64 (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b) :=
  AtomSep.ptsTo_append (by simp)

private theorem ptsTo_append_u32 (p : BitVec 64) (a b : BitVec 32) :
    ptsTo p .full (leBytes32 a ++ leBytes32 b) =
      ptsTo p .full (leBytes32 a) ∗ ptsTo (p + 4#64) .full (leBytes32 b) :=
  AtomSep.ptsTo_append (by simp)

private abbrev FromPbJoinedStack (block : BitVec 64 → Nat → SepProp)
    (spF pbPtr sretPtr bufPtr nrBufPtr : BitVec 64) (pb : ChainPB) (cap nrCap : Nat)
    (pTag : BitVec 32) (pTailW : BitVec 64) (sp0Bs : List (BitVec 8)) (rb0 : AtomSep.MachineRegs) : SepProp :=
  ptsTo spF .full sp0Bs ∗
  ptsTo (spF + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))) ∗
  ptsTo (spF + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pb.nextRoot.length) ++ leBytes64 pb.currentEpoch) ∗
  ptsTo (spF + 0x20#64) .full (leBytes64 pb.sendEpoch) ∗ ptsToUninit (spF + 0x28#64) 4 ∗
  ptsTo (spF + 0x2c#64) .full (leBytes32 pb.direction) ∗ ptsTo (spF + 0x30#64) .full (leBytes64 pbPtr) ∗
  ptsTo (spF + 0x38#64) .full (leBytes64 sretPtr ++ (leBytes64 nrBufPtr ++ leBytes64 (BitVec.ofNat 64 nrCap))) ∗
  ptsTo (spF + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr) ∗
  CalleeSavedSlots192 rb0 ∗
  ptsTo pbPtr .full (chainPBHdr80 cap bufPtr pb.links.length nrCap nrBufPtr pb.nextRoot.length
    pb.currentEpoch pb.sendEpoch pTag (leBytes64 pTailW) pb.direction) ∗
  (if nrCap = 0 then emp
   else ptsTo nrBufPtr .full pb.nextRoot ∗
     ptsToUninit (nrBufPtr + BitVec.ofNat 64 pb.nextRoot.length) (nrCap - pb.nextRoot.length) ∗
     block nrBufPtr nrCap)

private theorem reaches_join_fromPb_pairs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF bufPtr : BitVec 64) (nrLen cap : Nat) (curEp : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hP : P ⊢ (ptsTo (spF + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 nrLen)) ∗
        ptsTo (spF + 0x18#64) .full (leBytes64 curEp) ∗
        ptsTo (spF + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (spF + 0x58#64) .full (leBytes64 bufPtr)) ∗ R)
    (hk : Reaches onExit pc
      ((ptsTo (spF + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 nrLen) ++ leBytes64 curEp) ∗
        ptsTo (spF + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr)) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hP ?_
  refine reaches_join_ptsTo (spF + 0x10#64) (leBytes64 (BitVec.ofNat 64 nrLen)) (leBytes64 curEp) (by simp)
    (by rw [show (leBytes64 (BitVec.ofNat 64 nrLen)).length = 8 by simp,
          show spF + 0x10#64 + BitVec.ofNat 64 8 = spF + 0x18#64 from addr_add_nat_add spF 16 8]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_join_ptsTo (spF + 0x50#64) (leBytes64 (BitVec.ofNat 64 cap)) (leBytes64 bufPtr) (by simp)
    (by rw [show (leBytes64 (BitVec.ofNat 64 cap)).length = 8 by simp,
          show spF + 0x50#64 + BitVec.ofNat 64 8 = spF + 0x58#64 from addr_add_nat_add spF 80 8]
        sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm) hk)

set_option maxHeartbeats 400000 in
private theorem fromPb_after_318_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pbPtr sretPtr bufPtr nrBufPtr : BitVec 64)
    (pb : ChainPB) (dir : Direction) (cap nrCap physAvail slotsAvail freeStackNeed : Nat)
    (pTag : BitVec 32) (pTailW : BitVec 64) (errL : CryptoVerification.LibsignalSpqrV1.Error)
    (rb0 : AtomSep.MachineRegs) (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hcode : ctx ⊢ CodeAtomLoaded chainFromPbAtom pl)
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : 192 ≤ rb0.sp.toNat)
    (_hpb_bnd : pbPtr.toNat + 0x50 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hdir_ok : Direction.fromI32? pb.direction = some dir) (hlinks : Chain.linksFromPb pb.links = .error errL)
    (hlen_le_cap : pb.links.length ≤ cap) (hcap_lt63 : cap * 112 < 2 ^ 63)
    (_hbuf_ne : bufPtr ≠ 0#64) (_hbuf_al : bufPtr.toNat % 8 = 0) (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hlnNr : pb.nextRoot.length ≤ nrCap) (hnrCap : nrCap < 2 ^ 63)
    (hnrNe : nrBufPtr ≠ 0#64) (hnrBnd : nrBufPtr.toNat + nrCap ≤ 2 ^ 64) :
    let spF := rb0.sp - 192#64
    let N := pb.links.length
    Reaches onExit (pl.atomAddr chainFromPbAtom.id + 0x318#64)
      (ctx ∗ AtomSep.StackBelow spF (256 + freeStackNeed - 192) ∗
        (∃ₛ (rb : AtomSep.MachineRegs) (sp0Bs : List (BitVec 8))
            (validPref : List ChainEpoch) (remSuffix : List ChainEpochPB),
          ⌜validPref.length + 1 + remSuffix.length = N ∧ sp0Bs.length = 8 ∧
            rb.sp = spF ∧ rb.x29 = spF + 0x60#64 ∧
            rb.x23 = bufPtr + BitVec.ofNat 64 ((0 + validPref.length) * 112) ∧
            rb.x0 = bufPtr + BitVec.ofNat 64 ((0 + validPref.length + 1) * 112) ∧
            rb.x20 = bufPtr + BitVec.ofNat 64 (N * 112) ∧
            rb.x11 = bufPtr ∧ rb.x19 = 0#64 ∧ rb.x27 = 0#64 ∧
            rb.x24 = sretPtr ∧ rb.x22 = nrBufPtr ∧ rb.x21 = BitVec.ofNat 64 nrCap ∧
            rb.x25 = pbPtr ∧ SimdPreserved rb0 rb⌝ ∗
          regsOwn rb ∗ ptsTo spF .full sp0Bs ∗
          ptsTo (spF + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (N * 112))) ∗
          ptsTo (spF + 0x30#64) .full (leBytes64 pbPtr) ∗
          ptsTo (spF + 0x38#64) .full
            (leBytes64 sretPtr ++ (leBytes64 nrBufPtr ++ leBytes64 (BitVec.ofNat 64 nrCap))) ∗
          ptsTo (spF + 0x58#64) .full (leBytes64 bufPtr) ∗
          ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (0 * 112)) .full validPref ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 ((0 + validPref.length) * 112)) 112 ∗
          ChainEpochPBSliceOwn m.Block
            (bufPtr + BitVec.ofNat 64 ((0 + validPref.length + 1) * 112)) .full remSuffix ∗
          m.Heap physAvail slotsAvail) ∗
        FromPbAfterRest m.Block spF pbPtr sretPtr bufPtr nrBufPtr pb cap nrCap pTag pTailW rb0)
      (exactAbiPost rb0
        (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail freeStackNeed)) := by
  intro spF N
  have hsp0_lt := rb0.sp.isLt; have hspF_toNat : spF.toNat = rb0.sp.toNat - 192 := sp192_toNat hsp_ge
  have hven_epb2 := hpl.ven_from_pb_drop_epb2; have hven_ce1 := hpl.ven_from_pb_drop_ce1
  have hven_ce2 := hpl.ven_from_pb_drop_ce2; have hven_3d0 := hpl.ven_from_pb_dealloc_3d0
  have hN_lt63 : N * 112 < 2 ^ 63 := by dsimp only [N]; omega
  dsimp only [FromPbAfterRest]
  sym_open_inv as ⟨rb, sp0Bs, validPref, remSuffix, hsplit_len, hsp0Bs,
    hsp, hx29, hx23, hx0, hx20, hx11, hx19, hx27, hx24, hx22, hx21, hx25, hsimd⟩
  simp only [Nat.zero_add] at hx23 hx0 ⊢
  rw [show bufPtr + BitVec.ofNat 64 (0 * 112) = bufPtr by simp]
  have herrL := linksFromPb_err_eq_stateDecode hlinks; subst herrL
  have hfromPb_err : Chain.fromPb pb = .error .stateDecode := by
    simp [Chain.fromPb, hdir_ok, hlinks, Bind.bind, Except.bind]
  have hc_ne : cap ≠ 0 := by omega
  simp only [hc_ne, ite_false]
  refine reaches_join_fromPb_pairs spF bufPtr pb.nextRoot.length cap pb.currentEpoch
    (by sep_frame; exact Entails.rfl) ?_
  rw [show sp0Bs = leBytes64 (word64OfBytesLE sp0Bs 0) by
    rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]]
  let endPtr := bufPtr + BitVec.ofNat 64 (N * 112)
  let curAfter := bufPtr + BitVec.ofNat 64 ((validPref.length + 1) * 112)
  let curAt := bufPtr + BitVec.ofNat 64 (validPref.length * 112)
  have hrb : rb = { rb with
      sp := spF, x29 := spF + 0x60#64, x23 := curAt, x0 := curAfter,
      x20 := endPtr, x11 := bufPtr, x19 := 0#64, x27 := 0#64, x24 := sretPtr,
      x22 := nrBufPtr, x21 := BitVec.ofNat 64 nrCap, x25 := pbPtr } := by
    cases rb; dsimp only [endPtr, curAfter, curAt, N] at *
    simp only [hsp, hx29, hx23, hx0, hx20, hx11, hx19, hx27, hx24, hx22, hx21, hx25]
  conv in regsOwn rb => rw [hrb]
  dsimp only [spF]; sym_steps to 0x344
  have hx1_rem : ((endPtr - curAfter) >>> 4) * 0x6db6db6db6db6db7#64 = BitVec.ofNat 64 remSuffix.length := by
    simpa only [show N - (validPref.length + 1) = remSuffix.length by dsimp only [N] at *; omega] using
      sub_ofNat112_mul_inv7 (base := bufPtr) (a := validPref.length + 1) (b := N) (by dsimp only [N] at *; omega) hN_lt63
  have hx20_vp : ((curAt - bufPtr) >>> 4) * 0x6db6db6db6db6db7#64 = BitVec.ofNat 64 validPref.length := by
    simpa [curAt] using sub_ofNat112_mul_inv7 (base := bufPtr) (a := 0) (b := validPref.length) (Nat.zero_le _) (by dsimp only [N] at *; omega)
  conv in regsOwn _ => rw [hx1_rem, hx20_vp]
  have hrem_bnd : curAfter.toNat + remSuffix.length * 112 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := (validPref.length + 1) * 112) (n2 := remSuffix.length * 112) (by dsimp only [N] at *; omega)
  sym_call (drop_slice_epoch_pb_atom_ok m curAfter remSuffix physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
  sym_steps to 0x3ac
  have hvp_le : validPref.length ≤ cap := by dsimp only [N] at *; omega
  rw [csel_sub_lo_zero (k := validPref.length) (cap := cap) hvp_le (by omega),
    csel_min_lo_eq (k := validPref.length) (cap := cap) hvp_le (by omega),
    csel_eq_buf_count bufPtr (k := validPref.length) (by dsimp only [N] at *; omega),
    show (if (curAt == bufPtr) = true then (0#64 : BitVec 64) else 0#64) = 0#64 by simp]
  have hvp_bnd : bufPtr.toNat + validPref.length * 112 ≤ 2 ^ 64 := by dsimp only [N] at *; omega
  sym_call (drop_slice_chain_epoch_atom_ok m bufPtr validPref physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
  sym_steps to 0x3b8
  sym_call (drop_slice_chain_epoch_empty_atom_ok m bufPtr physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
  refine reaches_merge_uninit bufPtr (validPref.length * 112) 112 (by dsimp only [N] at *; omega)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show validPref.length * 112 + 112 = (validPref.length + 1) * 112 by omega]
  refine reaches_merge_uninit bufPtr ((validPref.length + 1) * 112) (remSuffix.length * 112)
    (by dsimp only [N] at *; omega) (by dsimp only [curAfter]; sep_frame; exact Entails.rfl) ?_
  rw [show (validPref.length + 1) * 112 + remSuffix.length * 112 = N * 112 by omega]
  refine reaches_merge_uninit bufPtr (N * 112) ((cap - N) * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [show N * 112 + (cap - N) * 112 = cap * 112 by omega]
  have hcbz_cap : (BitVec.ofNat 64 cap == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hc_ne ((ofNat64_eq_zero_iff (by omega)).mp h)
  sym_steps to 0x3d0; rw [lsl7_sub_lsl4 hcap_lt63]
  sym_call (dealloc_no_refund_ok m bufPtr (cap * 112) physAvail slotsAvail freeStackNeed hdealloc)
  sym_steps to 0x3e4
  refine reaches_pack_err_sret16 m.Block sretPtr (word64OfBytesLE sp0Bs 0) pb hsret_bnd hfromPb_err
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo pbPtr 80 (by sep_frame; exact Entails.rfl) (chainPBHdr80_length (by simp)) ?_
  refine reaches_forget_fromPb_stack96 (rb0.sp - 192#64)
    (b0 := leBytes64 (word64OfBytesLE sp0Bs 0)) (b8 := leBytes64 endPtr)
    (b16 := leBytes64 (BitVec.ofNat 64 pb.nextRoot.length) ++ leBytes64 pb.currentEpoch)
    (b32 := leBytes64 pb.sendEpoch) (b44 := leBytes32 pb.direction) (b48 := leBytes64 pbPtr)
    (b56 := leBytes64 sretPtr ++ (leBytes64 nrBufPtr ++ leBytes64 (BitVec.ofNat 64 nrCap)))
    (b80 := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb3e4
  exact Reaches.mono_pre (by sep_perm)
    (fromPb_finish_err_3e4 m pbPtr sretPtr nrBufPtr pb nrCap physAvail slotsAvail freeStackNeed
      rb0 rb3e4 hpl hcode hdealloc hsp0 hsp_ge hlnNr hnrCap hnrNe hnrBnd rfl rfl rfl (by by_cs_preserved))

set_option maxHeartbeats 400000 in
private theorem fromPb_after_318_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pbPtr sretPtr bufPtr nrBufPtr : BitVec 64)
    (pb : ChainPB) (dir : Direction) (ces : List ChainEpoch)
    (cap nrCap physAvail slotsAvail freeStackNeed : Nat) (pTailW : BitVec 64) (sp0Bs : List (BitVec 8))
    (rb0 rb350 : AtomSep.MachineRegs) (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hcode : ctx ⊢ CodeAtomLoaded chainFromPbAtom pl)
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : 192 ≤ rb0.sp.toNat)
    (_hpb_bnd : pbPtr.toNat + 0x50 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hdir_ok : Direction.fromI32? pb.direction = some dir) (hlinks : Chain.linksFromPb pb.links = .ok ces)
    (hces_len : ces.length = pb.links.length) (hparams : pb.params = none) (hsp0Bs : sp0Bs.length = 8)
    (hlen_le_cap : pb.links.length ≤ cap) (hcap_lt63 : cap * 112 < 2 ^ 63)
    (_hbuf_ne : bufPtr ≠ 0#64) (_hbuf_al : bufPtr.toNat % 8 = 0) (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hlnNr : pb.nextRoot.length ≤ nrCap) (hnrCap : nrCap < 2 ^ 63)
    (hnrNe : nrBufPtr ≠ 0#64) (hnrBnd : nrBufPtr.toNat + nrCap ≤ 2 ^ 64)
    (hsp : rb350.sp = rb0.sp - 192#64) (hx29 : rb350.x29 = rb0.sp - 192#64 + 0x60#64)
    (hx8 : rb350.x8 = 0#64) (hx20 : rb350.x20 = BitVec.ofNat 64 pb.links.length)
    (hx21 : rb350.x21 = BitVec.ofNat 64 nrCap) (hx22 : rb350.x22 = nrBufPtr)
    (hx23 : rb350.x23 = bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
    (hx24 : rb350.x24 = sretPtr) (hx25 : rb350.x25 = pbPtr) (hsimd : SimdPreserved rb0 rb350) :
    let spF := rb0.sp - 192#64
    let N := pb.links.length
    let endPtr := bufPtr + BitVec.ofNat 64 (N * 112)
    Reaches onExit (pl.atomAddr chainFromPbAtom.id + 0x350#64)
      (ctx ∗ regsOwn rb350 ∗ AtomSep.StackBelow spF (256 + freeStackNeed - 192) ∗
        FromPbJoinedStack m.Block spF pbPtr sretPtr bufPtr nrBufPtr pb cap nrCap 0#32 pTailW sp0Bs rb0 ∗
        ChainEpochSliceOwn m.Block bufPtr .full ces ∗
        (if cap = 0 then emp else ptsToUninit endPtr ((cap - N) * 112) ∗ m.Block bufPtr (cap * 112)) ∗
        ptsToUninit sretPtr 88 ∗ m.Heap physAvail slotsAvail)
      (exactAbiPost rb0
        (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail freeStackNeed)) := by
  intro spF N endPtr
  have hsp0_lt := rb0.sp.isLt; have hspF_toNat : spF.toNat = rb0.sp.toNat - 192 := sp192_toNat hsp_ge
  have hven_ce3 := hpl.ven_from_pb_drop_ce3; have hven_ce4 := hpl.ven_from_pb_drop_ce4
  have hven_46c := hpl.ven_from_pb_dealloc_46c
  have hfromPb_err : Chain.fromPb pb = .error .stateDecode := by
    simp [Chain.fromPb, hdir_ok, hlinks, hparams, Bind.bind, Except.bind]
  have hrb : rb350 = { rb350 with
      sp := spF, x29 := spF + 0x60#64, x8 := 0#64,
      x20 := BitVec.ofNat 64 N, x21 := BitVec.ofNat 64 nrCap, x22 := nrBufPtr,
      x23 := endPtr, x24 := sretPtr, x25 := pbPtr } := by
    cases rb350; dsimp only [spF, N, endPtr] at *
    simp only [hsp, hx29, hx8, hx20, hx21, hx22, hx23, hx24, hx25]
  conv in regsOwn rb350 => rw [hrb]
  dsimp only [FromPbJoinedStack, spF, endPtr]; sym_steps to 0x448
  rw [csel_sub_lo_zero (k := N) (cap := cap) hlen_le_cap (by omega),
    csel_min_lo_eq (k := N) (cap := cap) hlen_le_cap (by omega),
    csel_eq_buf_count bufPtr (k := N) (by dsimp only [N] at *; omega),
    show (if (bufPtr + BitVec.ofNat 64 (N * 112) == bufPtr) = true then (0#64 : BitVec 64) else 0#64) = 0#64 by simp]
  have hfinish470 : ∀ (rb470 : AtomSep.MachineRegs),
      rb470.sp = rb0.sp - 192#64 → rb470.x21 = BitVec.ofNat 64 nrCap → rb470.x22 = nrBufPtr →
      SimdPreserved rb0 rb470 →
      Reaches onExit (pl.atomAddr chainFromPbAtom.id + 0x470#64)
        (ctx ∗ regsOwn rb470 ∗ AtomSep.StackBelow (rb0.sp - 192#64) (256 + freeStackNeed - 192) ∗
          FromPbJoinedStack m.Block (rb0.sp - 192#64) pbPtr sretPtr bufPtr nrBufPtr pb cap nrCap 0#32 pTailW sp0Bs rb0 ∗
          AtomSep.ptsToU64 sretPtr .full LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord ∗
          ptsTo (sretPtr + 8#64) .full [0#8] ∗ ptsToUninit (sretPtr + 9#64) 79 ∗ m.Heap physAvail slotsAvail)
        (exactAbiPost rb0
          (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail freeStackNeed)) := by
    intro rb470 hsp4 hx21_4 hx22_4 hsimd4
    dsimp only [FromPbJoinedStack]
    refine reaches_pack_err_sret1 m.Block sretPtr pb hsret_bnd hfromPb_err (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo pbPtr 80 (by sep_frame; exact Entails.rfl) (chainPBHdr80_length (by simp)) ?_
    refine reaches_forget_fromPb_stack96 (rb0.sp - 192#64)
      (b0 := sp0Bs) (b8 := leBytes64 (bufPtr + BitVec.ofNat 64 (N * 112)))
      (b16 := leBytes64 (BitVec.ofNat 64 pb.nextRoot.length) ++ leBytes64 pb.currentEpoch)
      (b32 := leBytes64 pb.sendEpoch) (b44 := leBytes32 pb.direction) (b48 := leBytes64 pbPtr)
      (b56 := leBytes64 sretPtr ++ (leBytes64 nrBufPtr ++ leBytes64 (BitVec.ofNat 64 nrCap)))
      (b80 := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr)
      hsp0Bs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (fromPb_finish_err_470 m pbPtr sretPtr nrBufPtr pb nrCap physAvail slotsAvail
        freeStackNeed rb0 rb470 hpl hcode hdealloc hsp0 hsp_ge hlnNr hnrCap hnrNe hnrBnd
        hsp4 hx21_4 hx22_4 hsimd4)
  by_cases hc0 : cap = 0
  · subst hc0; have hN0 : N = 0 := by dsimp only [N] at *; omega
    have hces_nil : ces = [] := List.eq_nil_of_length_eq_zero (by omega); subst hces_nil
    simp only [hN0, ite_true, ChainEpochSliceOwn]
    sym_call (drop_slice_chain_epoch_empty_atom_ok m bufPtr physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
    sym_steps to 0x454
    sym_call (drop_slice_chain_epoch_empty_atom_ok m bufPtr physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
    sym_steps to 0x470; sym_bind_regs rb470
    exact Reaches.mono_pre (by dsimp only [FromPbJoinedStack]; dsimp only [N] at hN0; simp only [hN0]; sep_perm)
      (hfinish470 rb470 rfl rfl rfl (by by_cs_preserved))
  · simp only [hc0, ite_false]
    have hcbz_cap : (BitVec.ofNat 64 cap == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro h; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp h)
    dsimp only [N]; rw [← hces_len]
    sym_call (drop_slice_chain_epoch_atom_ok m bufPtr ces physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
    sym_steps to 0x454
    sym_call (drop_slice_chain_epoch_empty_atom_ok m bufPtr physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
    rw [hces_len]
    refine reaches_merge_uninit bufPtr (N * 112) ((cap - N) * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
    rw [show N * 112 + (cap - N) * 112 = cap * 112 by omega]
    sym_steps to 0x46c; rw [lsl7_sub_lsl4 hcap_lt63]
    sym_call (dealloc_no_refund_ok m bufPtr (cap * 112) physAvail slotsAvail freeStackNeed hdealloc)
    sym_bind_regs rb470
    exact Reaches.mono_pre (by dsimp only [FromPbJoinedStack]; sep_perm)
      (hfinish470 rb470 rfl rfl rfl (by by_cs_preserved))

set_option maxHeartbeats 400000 in
theorem fromPb_after_318 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (pbPtr sretPtr bufPtr nrBufPtr : BitVec 64)
    (pb : ChainPB) (dir : Direction)
    (cap nrCap physAvail slotsAvail freeStackNeed : Nat)
    (pTag : BitVec 32) (pTailW : BitVec 64)
    (rb0 : AtomSep.MachineRegs)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainFromPbAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_ge : 192 ≤ rb0.sp.toNat)
    (hpb_bnd : pbPtr.toNat + 0x50 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hdir_ok : Direction.fromI32? pb.direction = some dir)
    (hdir_i32 : dir.toI32 = pb.direction)
    (hlen_le_cap : pb.links.length ≤ cap)
    (hcap_lt63 : cap * 112 < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hlnNr : pb.nextRoot.length ≤ nrCap) (hnrCap : nrCap < 2 ^ 63)
    (hnrNe : nrBufPtr ≠ 0#64) (hnrBnd : nrBufPtr.toNat + nrCap ≤ 2 ^ 64)
    (hpMatch : match pb.params with
      | none => pTag = 0#32
      | some p => pTag = 1#32 ∧
          leBytes64 pTailW = leBytes32 p.maxJump ++ leBytes32 p.maxOooKeys) :
    let spF := rb0.sp - 192#64
    let N := pb.links.length
    Reaches onExit (pl.atomAddr chainFromPbAtom.id + 0x318#64)
      (ctx ∗
        AtomSep.StackBelow spF (256 + freeStackNeed - 192) ∗
        FromPbAt318 m.Heap m.Block spF pbPtr sretPtr bufPtr nrBufPtr
          nrCap 0 N physAvail slotsAvail pb.links rb0 ∗
        FromPbAfterRest m.Block spF pbPtr sretPtr bufPtr nrBufPtr pb cap nrCap pTag pTailW rb0)
      (exactAbiPost rb0
        (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail freeStackNeed)) := by
  intro spF N
  have hsp0_lt := rb0.sp.isLt; have hspF_toNat : spF.toNat = rb0.sp.toNat - 192 := sp192_toNat hsp_ge
  have hven_epb2 := hpl.ven_from_pb_drop_epb2; have hven_ce3 := hpl.ven_from_pb_drop_ce3
  have hven_ce4 := hpl.ven_from_pb_drop_ce4; have hven_46c := hpl.ven_from_pb_dealloc_46c
  have hN_lt63 : N * 112 < 2 ^ 63 := by dsimp only [N]; omega
  unfold FromPbAt318
  cases hlinks : Chain.linksFromPb pb.links with
  | ok ces =>
    dsimp only [FromPbAfterRest]
    sym_open_inv as ⟨rb, sp0Bs, hces_len, hsp0Bs, hsp, hx29, hx0, hx20, hx23,
      hx11, hx19, hx27, hx24, hx22, hx21, hx25, hsimd⟩
    have hsimd_cs : AtomSep.CalleeSavedPreserved rb0 { rb0 with simd := rb.simd } := hsimd
    rw [show bufPtr + BitVec.ofNat 64 (0 * 112) = bufPtr by simp]
    refine reaches_join_fromPb_pairs spF bufPtr pb.nextRoot.length cap pb.currentEpoch
      (by sep_frame; exact Entails.rfl) ?_
    let endPtr := bufPtr + BitVec.ofNat 64 (N * 112)
    have hrb : rb = { rb with
        sp := spF, x29 := spF + 0x60#64, x0 := endPtr, x20 := endPtr,
        x23 := endPtr, x11 := bufPtr, x19 := 1#64, x27 := 255#64, x24 := sretPtr,
        x22 := nrBufPtr, x21 := BitVec.ofNat 64 nrCap, x25 := pbPtr } := by
      cases rb; dsimp only [endPtr, N] at *
      simp only [hsp, hx29, hx0, hx20, hx23, hx11, hx19, hx27, hx24, hx22, hx21, hx25]
    conv in regsOwn rb => rw [hrb]
    sym_steps to 0x344
    have hx20_N : ((endPtr - bufPtr) >>> 4) * 0x6db6db6db6db6db7#64 = BitVec.ofNat 64 N := by
      simpa [endPtr] using sub_ofNat112_mul_inv7 (base := bufPtr) (a := 0) (b := N) (Nat.zero_le N) hN_lt63
    conv in regsOwn _ => rw [hx20_N]
    sym_call (drop_slice_epoch_pb_empty_atom_ok m endPtr physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
    have hpb_len : (chainPBHdr80 cap bufPtr pb.links.length nrCap nrBufPtr pb.nextRoot.length
        pb.currentEpoch pb.sendEpoch pTag (leBytes64 pTailW) pb.direction).length = 80 :=
      chainPBHdr80_length (by simp)
    sym_steps to 0x350
    conv in regsOwn _ => rw [chainPBHdr80_read64, AtomSep.Pure.word32OfBytesLE_leBytes32]
    cases hparams : pb.params with
    | some p =>
      rw [hparams] at hpMatch; rcases hpMatch with ⟨hpTag, hpTail⟩; subst hpTag
      have hfromPb_ok : Chain.fromPb pb = .ok
          { dir := dir, currentEpoch := pb.currentEpoch, sendEpoch := pb.sendEpoch,
            nextRoot := pb.nextRoot, links := ces, params := p } := by
        simp [Chain.fromPb, hdir_ok, hlinks, hparams, Bind.bind, Except.bind, Pure.pure, Except.pure]
      conv in ptsTo (spF + 0x2c#64) _ _ => rw [← hdir_i32]
      dsimp only [spF, CalleeSavedSlots192]; sym_steps to 0x474
      conv in Reaches _ _ _ _ => arg 3; simp only [BitVec.add_assoc]
      conv in ptsTo (sretPtr + 0x48#64) _ _ => rw [chainPBHdr80_read68 (by simp)]
      refine reaches_materialize_uninit (sretPtr + 0x54#64) 4 (by sep_frame; exact Entails.rfl) fun padSret hpadSret => ?_
      have hd0_bytes : leBytes64 (word64OfBytesLE (leBytes64 pTailW) 0) = leBytes32 p.maxJump ++ leBytes32 p.maxOooKeys := by
        rw [leBytes64_word64OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp), hpTail]
      conv in ptsTo (sretPtr + 0x48#64) _ _ => rw [hd0_bytes]
      rw [show (32#64 : BitVec 64) + 16#64 = 48#64 from rfl,
        ptsTo_append_u64 sretPtr, ptsTo_append_u64 (sretPtr + 0x10#64),
        ptsTo_append_u64 (sretPtr + 0x20#64), ptsTo_append_u64 (sretPtr + 0x30#64),
        ptsTo_append_u32 (sretPtr + 0x48#64),
        addr_add_nat_add sretPtr 16 8,
        addr_add_nat_add sretPtr 48 8, addr_add_nat_add sretPtr 72 4]
      refine reaches_forget_ptsTo pbPtr 80 (by sep_frame; exact Entails.rfl) (chainPBHdr80_length (by simp)) ?_
      refine reaches_forget_fromPb_stack96 (rb0.sp - 192#64) (b0 := sp0Bs) (b8 := leBytes64 endPtr)
        (b16 := leBytes64 (BitVec.ofNat 64 pb.nextRoot.length) ++ leBytes64 pb.currentEpoch)
        (b32 := leBytes64 pb.sendEpoch) (b44 := leBytes32 dir.toI32) (b48 := leBytes64 pbPtr)
        (b56 := leBytes64 sretPtr ++ (leBytes64 nrBufPtr ++ leBytes64 (BitVec.ofNat 64 nrCap)))
        (b80 := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr)
        hsp0Bs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x490; sym_stack_free
      have hnr_hdr_bnd : (sretPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 32) (n2 := 24) (by omega)
      have hces_eq_N : ces.length = N := hces_len
      unfold exactAbiPost; dsimp only [chainFromPbSpec]; rw [hfromPb_ok]; dsimp only [ChainResultOwn]
      sym_pack_post unfold [ChainOwn, VecDequeChainEpochOwn, SpqrByteVecOwn] [padSret, cap, 0, bufPtr, nrCap, nrBufPtr]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      have hN_le_cap : N ≤ cap := hlen_le_cap
      simp (config := { failIfUnchanged := false }) only [
        Nat.zero_mul, Nat.zero_add, ptsToUninit_zero, hces_eq_N, hN_le_cap, ite_true]
      by_cases hc0 : cap = 0
      · subst hc0; have hces_nil : ces = [] := List.eq_nil_of_length_eq_zero (by omega); subst hces_nil
        simp only [ite_true]
        by_cases hnr0 : nrCap = 0 <;> simp only [hnr0, ite_true, ite_false] <;> sep_cancel
      · simp only [hc0, ite_false, BitVec.add_zero]
        by_cases hnr0 : nrCap = 0 <;> simp only [hnr0, ite_true, ite_false] <;> sep_cancel
    | none =>
      rw [hparams] at hpMatch; subst hpMatch; sym_bind_regs rb350
      exact Reaches.mono_pre (by dsimp only [FromPbJoinedStack]; sep_perm)
        (fromPb_after_318_none m pbPtr sretPtr bufPtr nrBufPtr pb dir ces cap nrCap
          physAvail slotsAvail freeStackNeed pTailW sp0Bs rb0 rb350
          hpl hctx hcode hdealloc hsp0 hsp_ge hpb_bnd hsret_bnd hdir_ok hlinks hces_len
          hparams hsp0Bs hlen_le_cap hcap_lt63 hbuf_ne hbuf_al hbuf_bnd hlnNr hnrCap hnrNe hnrBnd
          rfl rfl rfl rfl rfl rfl rfl rfl rfl (by by_cs_preserved))
  | error errL =>
    dsimp only
    exact fromPb_after_318_err m pbPtr sretPtr bufPtr nrBufPtr pb dir cap nrCap
      physAvail slotsAvail freeStackNeed pTag pTailW errL rb0
      hpl hctx hcode hdealloc hsp0 hsp_ge hpb_bnd hsret_bnd hdir_ok hlinks
      hlen_le_cap hcap_lt63 hbuf_ne hbuf_al hbuf_bnd hlnNr hnrCap hnrNe hnrBnd

end LibsignalBinary.Proofs.Spqr.ChainFromPbAfter
