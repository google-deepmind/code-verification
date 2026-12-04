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
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainCodec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromVn -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure

/-!
# SPQR v1.6.0 `spqr::chain_from` (`LibsignalBinary.Proofs.Spqr.ChainNew`)

Proves the `0-sorry` `AbiCallOk` contract `chain_from_atom_ok` for `chainFromAtom`
(`spqr::chain_from(sret @ x0, optChainPb @ x1, optVn @ x2)`) and re-exports `ChainFromVn`
(`spqrChainFromVnSym`) and `ChainNewCore` (`chainNewAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainNew

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  sepExists_intro sepConj_mono_left sepConj_mono_right bupd_frame_r
  pure_sepConj_intro_left ptsTo_append
)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec
  rustReallocSym rdlReallocGrowSpec rustDeallocSym
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  Direction ChainPB VersionNegotiationPB
  Chain chainFromVersionNegotiation chainFrom spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn OptChainParamsPBOwn OptChainPBOwn VersionNegotiationPBOwn
  SpqrErrorOwn ChainResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainFromAtom hkdfToSliceAtom cst32Off0Atom
  SpqrChainPlacement SpqrChainCodeCtx hkdfToSliceCallSpec
  add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_materialize_uninit reaches_split_uninit reaches_join_ptsTo
)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbPure (
  leBytes128_w128_slice leBytes64_w64_slice
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbPure (fromI32_of_lt_two)
open LibsignalBinary.Proofs.Spqr.ChainCodec (chain_from_pb_sym_ok)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (
  chainNewPhysCost chainNewSlotsCost chain_new_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ChainFromVn (
  ofNat64_add_one_ne_zero fromI32_none_of_ge_two fromPb_err_eq_stateDecode reaches_pack_simple_err
  vnOwn_split_some detach_chainOwn_88 chainFromVnPhysCost chainFromVnSlotsCost
)

@[expose] def chainFromPhysCost (optPb : Option ChainPB) (optVn : Option VersionNegotiationPB) :
    Nat :=
  match optPb with
  | some _ => 0
  | none =>
    match optVn with
    | none => 0
    | some vn => chainFromVnPhysCost vn

/-- Slot heap budget required by `spqr::chain_from`. -/
@[expose] def chainFromSlotsCost (optPb : Option ChainPB) (optVn : Option VersionNegotiationPB) :
    Nat :=
  match optPb with
  | some _ => 0
  | none =>
    match optVn with
    | none => 0
    | some vn => chainFromVnSlotsCost vn

/-- Borrowed `Option<&VersionNegotiation>` spatial resource at `vnPtr`. -/
@[expose] def OptRefVnOwn (block : BitVec 64 → Nat → SepProp)
    (vnPtr : BitVec 64) (dqVn : Dfrac) (optVn : Option VersionNegotiationPB) : SepProp :=
  match optVn with
  | none => ⌜vnPtr = 0#64⌝
  | some vn =>
    ⌜vnPtr ≠ 0#64 ∧ vn.authKey.length < 2 ^ 60⌝ ∗
    VersionNegotiationPBOwn block vnPtr dqVn vn

/-- AAPCS64 contract for `chainFromAtom`
(`spqr::chain_from(sret @ x0, optChainPb @ x1, optVn @ x2)`). -/
@[expose] def chainFromSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqVn : Dfrac) (sretPtr optPbPtr vnPtr : BitVec 64)
    (optPb : Option ChainPB) (optVn : Option VersionNegotiationPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat) :
    AbiSpec where
  stackNeed := 400 + hkdfStackNeed + allocStackNeed + reallocStackNeed + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧
      rb.x1 = optPbPtr ∧
      rb.x2 = vnPtr ∧
      sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      chainFromPhysCost optPb optVn ≤ physAvail ∧
      chainFromSlotsCost optPb optVn ≤ slotsAvail⌝ ∗
    OptChainPBOwn block optPbPtr .full optPb ∗
    OptRefVnOwn block vnPtr dqVn optVn ∗
    ptsToUninit sretPtr 0x58 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ChainResultOwn block sretPtr .full
      (chainFrom (spqrHkdfWith F) optPb optVn) ∗
    ptsToUninit optPbPtr 80 ∗
    OptRefVnOwn block vnPtr dqVn optVn ∗
    heap (physAvail - chainFromPhysCost optPb optVn)
      (slotsAvail - chainFromSlotsCost optPb optVn)

theorem chainFromSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqVn : Dfrac) (sretPtr optPbPtr vnPtr : BitVec 64)
    (optPb : Option ChainPB) (optVn : Option VersionNegotiationPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat) :
    (chainFromSpec F heap block dqVn sretPtr optPbPtr vnPtr optPb optVn
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem chainFromSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqVn : Dfrac) (sretPtr optPbPtr vnPtr : BitVec 64)
    (optPb : Option ChainPB) (optVn : Option VersionNegotiationPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat) :
    (chainFromSpec F heap block dqVn sretPtr optPbPtr vnPtr optPb optVn
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

section ChainFromProof
attribute [local irreducible] spqrHkdfWith

private theorem drop_take_append_drop {bs : List (BitVec 8)} (k n : Nat) :
    (bs.drop k).take n ++ bs.drop (k + n) = bs.drop k := by
  rw [show bs.drop (k + n) = (bs.drop k).drop n by rw [List.drop_drop], List.take_append_drop]

private theorem reaches_forget_16_8_8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) {b0 b1 b2 : List (BitVec 8)}
    (hp : P ⊢ (ptsTo p .full b0 ∗ ptsTo (p + 16#64) .full b1 ∗ ptsTo (p + 24#64) .full b2) ∗ R)
    (h0 : b0.length = 16) (h1 : b1.length = 8) (h2 : b2.length = 8)
    (hk : Reaches onExit pc (ptsToUninit p 32 ∗ R) post) :
    Reaches onExit pc P post := by
  have heq : ptsTo p .full (b0 ++ (b1 ++ b2)) =
      (ptsTo p .full b0 ∗ ptsTo (p + 16#64) .full b1 ∗ ptsTo (p + 24#64) .full b2) := by
    rw [ptsTo_append (by simp [h0, h1, h2]), ptsTo_append (by simp [h1, h2]),
      h0, h1, addr_add_nat_add p 16 8]
  exact reaches_forget_ptsTo p 32 (by rw [heq]; exact hp) (by simp [h0, h1, h2]) hk

/-- Verified `AbiCallOk` contract for `chainFromAtom` (`spqr::chain_from`). -/
theorem chain_from_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (dqVn : Dfrac) (sretPtr optPbPtr vnPtr : BitVec 64)
    (optPb : Option ChainPB) (optVn : Option VersionNegotiationPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat)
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
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs)) :
    AbiCallOk onExit (pl.atomAddr chainFromAtom.id) ctx
      (chainFromSpec F m.Heap m.Block dqVn sretPtr optPbPtr vnPtr optPb optVn
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded chainFromAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven_fpb := hpl.ven_chain_from_pb; have hven_new := hpl.ven_chain_from_new
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [chainFromSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret_bnd, hphys, hslots⟩
  subst hx0 hx1 hx2
  sym_stack_alloc 144
  let spF := rb0.sp - 144#64
  have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 144 := by
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ rb0.sp.toNat; omega)]; rfl
  cases optPb with
  | some pb =>
    dsimp only [OptChainPBOwn, chainFrom, chainFromPhysCost, chainFromSlotsCost] at hphys hslots ⊢
    rw [Nat.sub_zero, Nat.sub_zero]
    sym_open_inv [Defs.ChainPBOwn] as
      ⟨pbCap, pbBuf, hpb_bnd, hpb_ln, hpb_cap63, hpb_ne, hpb_al, hpb_bbnd⟩
    have hcmn_pb : (BitVec.ofNat 64 pbCap + 1#64 == 0#64) = false :=
      ofNat64_add_one_ne_zero (by omega)
    sym_steps to 0x28
    have hrepack_pb :
        (ptsToU64 rb0.x1 .full (BitVec.ofNat 64 pbCap) ∗ ptsToU64 (rb0.x1 + 8#64) .full pbBuf ∗
          ptsToU64 (rb0.x1 + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
          (if pbCap = 0 then emp
           else Defs.ChainEpochPBSliceOwn m.Block pbBuf .full pb.links ∗
             (if Dfrac.full = .full then
                ptsToUninit (pbBuf + BitVec.ofNat 64 (pb.links.length * 112))
                  ((pbCap - pb.links.length) * 112) ∗ m.Block pbBuf (pbCap * 112)
              else emp)) ∗
          SpqrByteVecOwn m.Block (rb0.x1 + 0x18#64) .full pb.nextRoot ∗
          ptsToU64 (rb0.x1 + 0x30#64) .full pb.currentEpoch ∗
          ptsToU64 (rb0.x1 + 0x38#64) .full pb.sendEpoch ∗
          OptChainParamsPBOwn (rb0.x1 + 0x40#64) .full pb.params ∗
          ptsToU32 (rb0.x1 + 0x4c#64) .full pb.direction) ⊢
        Defs.ChainPBOwn m.Block rb0.x1 .full pb := by
      unfold Defs.ChainPBOwn
      apply Entails.trans _ (sepExists_intro _ pbCap); apply Entails.trans _ (sepExists_intro _ pbBuf)
      refine Entails.trans ?_
        (pure_sepConj_intro_left ⟨hpb_bnd, hpb_ln, hpb_cap63, hpb_ne, hpb_al, hpb_bbnd⟩ Entails.rfl)
      sep_perm
    sep_rw [hrepack_pb]
    refine reaches_split_uninit (rb0.sp - 144#64) 24 88 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have hsret_tmp_bnd : (rb0.sp - 144#64 + 0x18#64).toNat + 0x58 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 24) (n2 := 88) (by dsimp only [spF] at hspF_toNat; omega)
    sym_call (chain_from_pb_sym_ok m rb0.x1 (rb0.sp - 144#64 + 0x18#64) pb
      physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
    cases hfpb_res : Chain.fromPb pb with
    | ok ch =>
      dsimp only [ChainResultOwn]
      sep_rw [detach_chainOwn_88 m.Block (rb0.sp - 144#64 + 0x18#64) ch hsret_tmp_bnd]
      sym_open_inv as ⟨chCap, bs80, Hch, hchCap63, hbs80, hrec_ch⟩
      have hcmn_ok : (BitVec.ofNat 64 chCap + 1#64 == 0#64) = false := ofNat64_add_one_ne_zero hchCap63
      conv in Reaches _ _ _ _ => arg 3; simp only [BitVec.add_assoc]
      rw [show (0x18#64 : BitVec 64) + 8#64 = 0x20#64 by decide]
      sym_steps to 0x78
      refine reaches_forget_16_8_8 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl)
        (by simp) (by simp) (by simp) ?_
      refine reaches_forget_ptsTo (rb0.sp - 144#64 + 32#64) 80 (by sep_frame; exact Entails.rfl) hbs80 ?_
      refine reaches_merge_uninit (rb0.sp - 144#64) 32 80 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x84; sym_stack_free
      conv in Reaches _ _ _ _ => arg 3; simp only [BitVec.add_assoc]
      have hbs80_recon :
          leBytes128 (word128OfBytesLE (readSlice bs80 0 16) 0) ++
            (leBytes64 (word64OfBytesLE (readSlice bs80 16 8) 0) ++
              ((leBytes128 (word128OfBytesLE (readSlice bs80 24 16) 0) ++
                  leBytes128 (word128OfBytesLE (readSlice bs80 40 16) 0)) ++
                (leBytes128 (word128OfBytesLE (readSlice bs80 56 16) 0) ++
                  leBytes64 (word64OfBytesLE (readSlice bs80 72 8) 0)))) = bs80 := by
        rw [leBytes128_w128_slice (by omega) (by omega), leBytes64_w64_slice (by omega),
          leBytes128_w128_slice (by omega) (by omega), leBytes128_w128_slice (by omega) (by omega),
          leBytes128_w128_slice (by omega) (by omega), leBytes64_w64_slice (by omega)]
        unfold readSlice
        rw [show (bs80.drop 72).take 8 = bs80.drop 72 from List.take_of_length_le (by simp [hbs80]),
          drop_take_append_drop 56 16, List.append_assoc ((bs80.drop 24).take 16),
          drop_take_append_drop 40 16, drop_take_append_drop 24 16, drop_take_append_drop 16 8,
          List.drop_zero, List.take_append_drop]
      have hjoin_sret80 :
          (ptsTo (rb0.x0 + 8#64) .full (leBytes128 (word128OfBytesLE (readSlice bs80 0 16) 0)) ∗
            ptsTo (rb0.x0 + 24#64) .full (leBytes64 (word64OfBytesLE (readSlice bs80 16 8) 0)) ∗
            ptsTo (rb0.x0 + 32#64) .full
              (leBytes128 (word128OfBytesLE (readSlice bs80 24 16) 0) ++
                leBytes128 (word128OfBytesLE (readSlice bs80 40 16) 0)) ∗
            ptsTo (rb0.x0 + 64#64) .full (leBytes128 (word128OfBytesLE (readSlice bs80 56 16) 0)) ∗
            ptsTo (rb0.x0 + 80#64) .full (leBytes64 (word64OfBytesLE (readSlice bs80 72 8) 0))) =
          ptsTo (rb0.x0 + 8#64) .full bs80 := by
        conv_rhs =>
          rw [← hbs80_recon, ptsTo_append (by simp),
            show (leBytes128 (word128OfBytesLE (readSlice bs80 0 16) 0)).length = 16 by simp,
            addr_add_nat_add rb0.x0 8 16, ptsTo_append (by simp),
            show (leBytes64 (word64OfBytesLE (readSlice bs80 16 8) 0)).length = 8 by simp,
            addr_add_nat_add rb0.x0 24 8, ptsTo_append (by simp),
            show (leBytes128 (word128OfBytesLE (readSlice bs80 24 16) 0) ++
              leBytes128 (word128OfBytesLE (readSlice bs80 40 16) 0)).length = 32 by simp,
            addr_add_nat_add rb0.x0 32 32]
          conv in ptsTo (rb0.x0 + 64#64) .full _ =>
            rw [ptsTo_append (by simp),
              show (leBytes128 (word128OfBytesLE (readSlice bs80 56 16) 0)).length = 16 by simp,
              addr_add_nat_add rb0.x0 64 16]
      sep_rw [Entails.of_eq hjoin_sret80]; sep_rw [hrec_ch rb0.x0 hsret_bnd]
      sym_pack_post []
    | error err =>
      have herr_eq := fromPb_err_eq_stateDecode hfpb_res; subst herr_eq
      dsimp only [ChainResultOwn]
      sym_open_inv as ⟨resTailTmp, _, hresTailTmp⟩
      sym_open_inv [SpqrErrorOwn] as ⟨errBs, herrTmp_bnd, herrMatch⟩
      have herrBs_len : errBs.length = 24 := herrMatch.1
      conv in Reaches _ _ _ _ => arg 3; simp only [BitVec.add_assoc]
      rw [show (0x18#64 : BitVec 64) + 8#64 = 0x20#64 by decide,
        show (0x18#64 : BitVec 64) + 0x20#64 = 0x38#64 by decide]
      sym_steps to 0xc0
      refine reaches_forget_16_8_8 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl)
        (by simp) (by simp) (by simp) ?_
      refine reaches_forget_ptsTo (rb0.sp - 144#64 + 32#64) 24 (by sep_frame; exact Entails.rfl) herrBs_len ?_
      refine reaches_forget_ptsTo (rb0.sp - 144#64 + 56#64) 56 (by sep_frame; exact Entails.rfl) hresTailTmp ?_
      refine reaches_merge_uninit (rb0.sp - 144#64) 32 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.sp - 144#64) 56 56 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0xcc; sym_stack_free
      conv in Reaches _ _ _ _ => arg 3; simp only [BitVec.add_assoc]
      refine reaches_materialize_uninit (rb0.x0 + 0x20#64) 56 (by sep_frame; exact Entails.rfl)
        fun outTail56 hout56 => ?_
      have herr_recon :
          leBytes128 (word128OfBytesLE (readSlice errBs 0 16) 0) ++
            leBytes64 (word64OfBytesLE (readSlice errBs 16 8) 0) = errBs := by
        rw [leBytes128_w128_slice (by omega) (by omega), leBytes64_w64_slice (by omega)]
        unfold readSlice
        rw [List.drop_zero, show (errBs.drop 16).take 8 = errBs.drop 16 from
          List.take_of_length_le (by simp [herrBs_len]), List.take_append_drop]
      refine reaches_join_ptsTo (rb0.x0 + 8#64)
        (leBytes128 (word128OfBytesLE (readSlice errBs 0 16) 0))
        (leBytes64 (word64OfBytesLE (readSlice errBs 16 8) 0)) (by simp)
        (by rw [show (leBytes128 (word128OfBytesLE (readSlice errBs 0 16) 0)).length = 16 by simp,
              addr_add_nat_add rb0.x0 8 16]; sep_frame; exact Entails.rfl) ?_
      rw [herr_recon]
      have herr_sret_bnd : (rb0.x0 + 8#64).toNat + 0x18 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
      sym_pack_post unfold [ChainResultOwn, SpqrErrorOwn] [outTail56, errBs]
      dsimp only; sep_cancel
  | none =>
    dsimp only [OptChainPBOwn]
    sym_open_inv as ⟨optTail72, hopt_bnd, hoptTail⟩
    sym_steps to 0x88
    refine reaches_forget_ptsTo rb0.x1 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x1 + 8#64) 72 (by sep_frame; exact Entails.rfl) (by simp [hoptTail]) ?_
    refine reaches_merge_uninit rb0.x1 8 72 (by decide) (by sep_frame; exact Entails.rfl) ?_
    cases optVn with
    | none =>
      dsimp only [OptRefVnOwn, chainFrom, chainFromPhysCost, chainFromSlotsCost] at hphys hslots ⊢
      sym_open_inv as ⟨hvn0⟩
      have hcbz_vn0 : (rb0.x2 == 0#64) = true := beq_iff_eq.mpr hvn0
      rw [Nat.sub_zero, Nat.sub_zero]; sym_steps to 0xec; sym_stack_free
      refine reaches_pack_simple_err m.Block rb0.x0 .chainNotAvailable hsret_bnd (Or.inr rfl)
        (by sep_frame; exact Entails.rfl) ?_
      rw [hvn0]; sym_pack_post []
    | some vn =>
      dsimp only [OptRefVnOwn, chainFrom, chainFromPhysCost, chainFromSlotsCost] at hphys hslots ⊢
      sym_open_inv as ⟨hvn_ne0, hkey_lt60⟩
      have hcbz_vn : (rb0.x2 == 0#64) = false := beq_false_of_ne hvn_ne0
      by_cases hdir_ge2 : decide (2#32 ≤ vn.direction) = true
      · have hhi_vn : decide (BitVec.truncate 32 1#64 < vn.direction) = true := by
          rw [decide_eq_true_iff] at hdir_ge2 ⊢; bv_omega
        have hdir_none := fromI32_none_of_ge_two hdir_ge2
        have hvn_res : chainFromVersionNegotiation (spqrHkdfWith F) vn = .error .stateDecode := by
          simp [chainFromVersionNegotiation, hdir_none, Bind.bind, Except.bind]
        have hcp : chainFromVnPhysCost vn = 0 := by simp [chainFromVnPhysCost, hdir_none]
        have hcs : chainFromVnSlotsCost vn = 0 := by simp [chainFromVnSlotsCost, hdir_none]
        sym_open_inv [VersionNegotiationPBOwn] as ⟨pad, hvn_bnd, hpad⟩
        sym_steps to 0x10c; sym_stack_free
        refine reaches_pack_simple_err m.Block rb0.x0 .stateDecode hsret_bnd (Or.inl rfl)
          (by sep_frame; exact Entails.rfl) ?_
        rw [hvn_res, hcp, hcs, Nat.sub_zero, Nat.sub_zero]
        sym_pack_post unfold [OptRefVnOwn, VersionNegotiationPBOwn] [pad]
      · have hdir_lt2 : decide (2#32 ≤ vn.direction) = false := Bool.eq_false_iff.mpr hdir_ge2
        have hhi_vn : decide (BitVec.truncate 32 1#64 < vn.direction) = false := by
          rw [decide_eq_false_iff_not] at hdir_lt2 ⊢; bv_omega
        obtain ⟨dir, hdir_some, hdir_i32⟩ := fromI32_of_lt_two hdir_lt2
        cases hparams : vn.chainParams with
        | none =>
          have hvn_res : chainFromVersionNegotiation (spqrHkdfWith F) vn = .error .chainNotAvailable := by
            simp [chainFromVersionNegotiation, hdir_some, hparams, Bind.bind, Except.bind]
          have hcp : chainFromVnPhysCost vn = 0 := by simp [chainFromVnPhysCost, hparams]
          have hcs : chainFromVnSlotsCost vn = 0 := by simp [chainFromVnSlotsCost, hparams]
          sym_open_inv [VersionNegotiationPBOwn] as ⟨pad, hvn_bnd, hpad⟩
          rw [hparams]; dsimp only [OptChainParamsPBOwn]
          sym_open_inv as ⟨pTail, hp_bnd, hpTail⟩
          sym_steps to 0x10c; sym_stack_free
          refine reaches_pack_simple_err m.Block rb0.x0 .chainNotAvailable hsret_bnd (Or.inr rfl)
            (by sep_frame; exact Entails.rfl) ?_
          rw [hvn_res, hcp, hcs, Nat.sub_zero, Nat.sub_zero]
          conv in VersionNegotiationPBOwn _ _ _ _ =>
            unfold VersionNegotiationPBOwn; rw [hparams]; dsimp only [OptChainParamsPBOwn]
          sym_pack_post unfold [OptRefVnOwn] [pad, pTail]
        | some p =>
          have hvn_res : chainFromVersionNegotiation (spqrHkdfWith F) vn =
              Chain.new (spqrHkdfWith F) vn.authKey dir p := by
            simp [chainFromVersionNegotiation, hdir_some, hparams, Bind.bind, Except.bind]
          have hcp : chainFromVnPhysCost vn = chainNewPhysCost := by simp [chainFromVnPhysCost, hdir_some, hparams]
          have hcs : chainFromVnSlotsCost vn = chainNewSlotsCost := by simp [chainFromVnSlotsCost, hdir_some, hparams]
          rw [hcp] at hphys; rw [hcs] at hslots
          sep_rw [vnOwn_split_some m.Block rb0.x2 dqVn vn p hparams]
          sym_open_inv as ⟨bufPtr, Hvn, hvn_bnd, hkey_bnd, hrec_vn⟩
          sym_steps to 0x12c; sym_stack_free
          rw [hvn_res, hcp, hcs]
          refine Reaches.mono_post (fun pc' =>
            sepConj_mono_right _ (Carbon.sepExists_mono fun rb' =>
              sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hvn_ne0, hkey_lt60⟩ hrec_vn)))))))) ?_
          sym_call (chain_new_atom_ok F m dqVn rb0.x0 bufPtr vn.authKey dir p
            physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed
            hpl hctx hro_cst32 hhkdf hshim halloc hrealloc hmemcpy hmemmove)

end ChainFromProof

end LibsignalBinary.Proofs.Spqr.ChainNew
