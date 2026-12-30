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
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
import LibsignalBinary.Proofs.Spqr.ChainNewPure
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64ErasedSteps
import GeneratedLean.VDec.SpqrV5ChainAddEpochDecomp
import VerifiedLibraries.Mallocng.Proofs.V5Helpers
import LibsignalBinary.Proofs.Common.V4ShallowCompat
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `Chain::add_epoch` (`LibsignalBinary.Proofs.Spqr.ChainAddEpoch`)

Proves the `0-sorry` exported `AbiCallOk` contract `chain_add_epoch_sym_ok` for
`spqrChainAddEpochSym` (`Chain::add_epoch(&mut self @ x0, epochSecret @ x1)`) via
`ProofLib.Arm64.V5` (`GeneratedLean.VDec.SpqrV5ChainAddEpochDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainAddEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full
  ptsToUninit_add sepConj_mono_left sepConj_mono_right bupd_frame_r bupd_intro
  pure_sepConj_intro_left pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym
  rustReallocSym rdlReallocGrowSpec
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  Direction EpochSecret ChainEpochDirection ChainEpoch Chain
  chainAddEpochInfo spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrChainAddEpochSym SpqrByteVecOwn VecDequeChainEpochOwn ChainOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainAddEpochAtom hkdfToSliceAtom chainAddEpochInfoAtom cst16Offf0Atom cst16Off110Atom
  SpqrChainPlacement SpqrChainCodeCtx roDataAtomLoaded_ptsTo_bounds
  chainAddEpochInfoAtom_bytes cst16Offf0Atom_bytes128 spqrHkdfWith_length
  hkdfToSliceCallSpec EpochSecretOwn VecDequeChainEpochWithCapOwn
  vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  freeBlockNoRefundSpec dealloc_no_refund_ok ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  vecDequeGrowPhysCost vecDequeGrowSlotsCost vecDequeChainEpochGrowSpec
  vec_deque_chain_epoch_grow_sym_ok
)
open LibsignalBinary.Proofs.Spqr.ChainNewPure (split_bytes96_as_u128x6 pack_new_chainEpochOwn)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (
  chainAddEpochPhysCost chainAddEpochSlotsCost chainAddEpochSpec
  cmn1_false_of_ne_max VecTail spqrByteVec_body_eq ofNat64_add csel_slotIdx_madd
  pack_vecDequeWithCap pack_chain_after_addEpoch vecDeque_reserve_back_slot
)
open GeneratedLean.VDec.SpqrV5ChainAddEpochDecomp (
  spqrChainAddEpoch_cc spqrChainAddEpoch_ccEntries spqrChainAddEpoch_ccTable
  spqrChainAddEpoch_hints spqrChainAddEpoch_l1
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open scoped LibsignalBinary.Proofs.Common.FastSep

section ChainAddEpochProof
attribute [local irreducible] spqrHkdfWith

private def addEpochLiveAtom : AtomSep.ObjLink.CodeAtom :=
  { chainAddEpochAtom with
    bytes := chainAddEpochAtom.bytes.take 0x218
    relocs := chainAddEpochAtom.relocs.filter (fun r => decide (r.offset < 0x218)) }

private theorem codeAtomLoaded_addEpochLive {pl : LinkPlacement} :
    CodeAtomLoaded chainAddEpochAtom pl ⊢ CodeAtomLoaded addEpochLiveAtom pl :=
  Entails.trans
    (AtomSep.ObjLink.CodeAtomLoaded.rangeLoaded (startOff := 0) (endOff := 0x218) (by decide +kernel))
    (Entails.trans
      (AtomSep.ObjLink.CodeAtomRangeLoaded.of_slicedSubAtom (sub := addEpochLiveAtom) (by decide +kernel))
      (AtomSep.ObjLink.CodeAtomRangeLoaded.zero_to_full (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem veneers_addEpochLive {pl : LinkPlacement} (hpl : SpqrChainPlacement pl) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded addEpochLiveAtom pl := by
  apply AtomSep.ABI.V2.atomVeneersLoaded_of_relocs
  intro r hr hkind
  have hoff : r.offset = 0x78 ∨ r.offset = 0x80 ∨ r.offset = 0x8c ∨ r.offset = 0xb0 ∨
      r.offset = 0xc4 ∨ r.offset = 0xd0 ∨ r.offset = 0xdc ∨ r.offset = 0xe8 ∨
      r.offset = 0x110 ∨ r.offset = 0x11c ∨ r.offset = 0x128 ∨ r.offset = 0x134 ∨
      r.offset = 0x1d8 ∨ r.offset = 0x204 := by
    have hall : addEpochLiveAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) ||
        [0x78, 0x80, 0x8c, 0xb0, 0xc4, 0xd0, 0xdc, 0xe8,
         0x110, 0x11c, 0x128, 0x134, 0x1d8, 0x204].contains r.offset) = true := by
      decide +kernel
    have h := List.all_eq_true.mp hall r hr
    rcases hkind with hk | hk <;> simp [hk] at h <;> exact h
  rcases hoff with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_add_hkdf
  · exact hpl.ven_add_shim1
  · exact hpl.ven_add_alloc1
  · exact hpl.ven_add_dealloc1
  · exact hpl.ven_add_shim2
  · exact hpl.ven_add_alloc2
  · exact hpl.ven_add_shim3
  · exact hpl.ven_add_alloc3
  · exact hpl.ven_add_shim4
  · exact hpl.ven_add_alloc4
  · exact hpl.ven_add_shim5
  · exact hpl.ven_add_alloc5
  · exact hpl.ven_add_dealloc2
  · exact hpl.ven_add_grow

private def addEpochLiveHints : Arm64AtomHints :=
  { spqrChainAddEpoch_hints with
    callees := [
      { sym := 1, target := .atom hkdfToSliceAtom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 2, target := .sym rustNoAllocShimSym false, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv },
      { sym := 3, target := .sym rustAllocSym false, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv },
      { sym := 4, target := .sym rustDeallocSym false, addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv },
      { sym := 6, target := .sym LibsignalBinary.Proofs.Spqr.Defs.spqrVecDequeChainEpochGrowSym false, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv },
      { sym := 13, target := .sym rustDeallocSym false, addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv }
    ]
    blocks := spqrChainAddEpoch_hints.blocks.map fun b =>
      if b.off ≥ 0x218 then { b with dead := true } else b
    syms := [
      { sym := 0, target := .atom chainAddEpochInfoAtom.id 0, addend := 0 }
    ] }

private def addEpochPatchBlocks : Nat → List V4Block → List V4Block
  | _, [] => []
  | i, blk :: rest =>
    let blk' := if i == 11 then { blk with term := Term.tailCall 13 4 [2, 5, 0] }
      else if i ≥ 14 then { blk with ops := [], term := .unreachable }
      else blk
    blk' :: addEpochPatchBlocks (i + 1) rest

private def addEpochLiveL1 : V4Fn :=
  { spqrChainAddEpoch_l1 with
    blocks := addEpochPatchBlocks 0 spqrChainAddEpoch_l1.blocks }

private theorem addEpochLive_atom_noTpidr_fast_ok :
    checkArm64AtomNoTpidrFast addEpochLiveAtom spqrChainAddEpoch_ccTable addEpochLiveHints addEpochLiveL1 = true := by
  decide +kernel

private theorem addEpochLive_atom_ok :
    checkArm64Atom addEpochLiveAtom spqrChainAddEpoch_ccTable addEpochLiveHints addEpochLiveL1 = true :=
  checkArm64Atom_of_noTpidrFast addEpochLiveAtom spqrChainAddEpoch_ccTable addEpochLiveHints addEpochLiveL1
    addEpochLive_atom_noTpidr_fast_ok

private def addEpochSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr chainAddEpochInfoAtom.id
  | 1 => pl.atomAddr hkdfToSliceAtom.id
  | 2 => pl.symAddr rustNoAllocShimSym
  | 3 => pl.symAddr rustAllocSym
  | 4 => pl.symAddr rustDeallocSym
  | 5 => pl.atomAddr cst16Off110Atom.id
  | 6 => pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.spqrVecDequeChainEpochGrowSym
  | 13 => pl.symAddr rustDeallocSym
  | _ => 0#64

private def hkdfV4Spec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (pl : LinkPlacement)
    (ch : Chain) (es : EpochSecret)
    (pa sa : Nat) (saltPtr ikmPtr outPtr : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 8 1
    (fun xs =>
      |==>
        match xs with
        | [x0, x1, x2, x3, x4, x5, x6, x7] =>
          ⌜x0 = saltPtr ∧ x1 = BitVec.ofNat 64 ch.nextRoot.length ∧
            x2 = ikmPtr ∧ x3 = BitVec.ofNat 64 es.secret.length ∧
            x4 = pl.atomAddr chainAddEpochInfoAtom.id ∧ x5 = BitVec.ofNat 64 chainAddEpochInfo.length ∧
            x6 = outPtr ∧ x7 = BitVec.ofNat 64 96 ∧
            96 ≤ 8160 ∧
            ch.nextRoot.length < 2 ^ 60 ∧ es.secret.length < 2 ^ 60 ∧ chainAddEpochInfo.length < 2 ^ 60 ∧
            saltPtr.toNat + ch.nextRoot.length ≤ 2 ^ 64 ∧
            ikmPtr.toNat + es.secret.length ≤ 2 ^ 64 ∧
            (pl.atomAddr chainAddEpochInfoAtom.id).toNat + chainAddEpochInfo.length ≤ 2 ^ 64 ∧
            outPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
          heap pa sa ∗
          ptsTo saltPtr .full ch.nextRoot ∗
          ptsTo ikmPtr .full es.secret ∗
          ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗
          ptsToUninit outPtr 96
        | _ => ⌜False⌝)
    (fun _ _ =>
      heap pa sa ∗
      ptsTo saltPtr .full ch.nextRoot ∗
      ptsTo ikmPtr .full es.secret ∗
      ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗
      ptsTo outPtr .full (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96))

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1
    (fun xs =>
      match xs with
      | [x0, x1] =>
        let req := x0.toNat
        let align := x1.toNat
        ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
          mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
        heap pa sa
      | _ => ⌜False⌝)
    (fun xs rets =>
      match xs, rets with
      | [x0, _], [ptr] =>
        let req := x0.toNat
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ Arm64.USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗
        block ptr req ∗
        heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req)
      | _, _ => ⌜False⌝)

private def deallocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 3 1
    (fun xs =>
      |==>
        match xs with
        | [x0, _, _] =>
          ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
        | _ => ⌜False⌝)
    (fun _ _ => heap pa sa)

private def growV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (links : List ChainEpoch) (hdrPtr : BitVec 64) (cap0 pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 5 1 0
    (fun xs =>
      match xs with
      | [x0] =>
        let newCap := rawVecGrowOneCap cap0
        ⌜x0 = hdrPtr ∧ 112 * newCap ≤ MAX_MALLOC_REQ ∧
          vecDequeGrowPhysCost cap0 ≤ pa ∧ vecDequeGrowSlotsCost cap0 ≤ sa⌝ ∗
        VecDequeChainEpochWithCapOwn block hdrPtr .full cap0 links ∗
        heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      let newCap := rawVecGrowOneCap cap0
      VecDequeChainEpochWithCapOwn block hdrPtr .full newCap links ∗
      heap (pa - vecDequeGrowPhysCost cap0) (sa - vecDequeGrowSlotsCost cap0))

private def addEpochEnvCtx (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pl : LinkPlacement) (ch : Chain) (es : EpochSecret)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := addEpochSymAddr pl
  callConvs := spqrChainAddEpoch_ccTable
  calls := fun sym cc spec =>
    (sym = 1 ∧ cc = 1 ∧ ∃ p : Nat × Nat × BitVec 64 × BitVec 64 × BitVec 64,
      spec = hkdfV4Spec F heap pl ch es p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∨
    (sym = 2 ∧ cc = 2 ∧ spec = shimV4Spec) ∨
    (sym = 3 ∧ cc = 3 ∧ ∃ p : Nat × Nat, spec = allocV4Spec heap block p.1 p.2) ∨
    (sym = 4 ∧ cc = 4 ∧ ∃ p : BitVec 64 × Nat × Nat × Nat,
      spec = deallocV4Spec heap block p.1 p.2.1 p.2.2.1 p.2.2.2) ∨
    (sym = 6 ∧ cc = 5 ∧ ∃ p : BitVec 64 × Nat × Nat × Nat,
      spec = growV4Spec heap block ch.links p.1 p.2.1 p.2.2.1 p.2.2.2) ∨
    (sym = 13 ∧ cc = 4 ∧ ∃ p : BitVec 64 × Nat × Nat × Nat,
      spec = V4CallSpec.withTailAlloca addEpochLiveL1.allocas ab
        (deallocV4Spec heap block p.1 p.2.1 p.2.2.1 p.2.2.2))
  callsInd := fun _ _ _ => False

private theorem rodata_extract_2 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (a1 a2 : AtomSep.ObjLink.ObjDataAtom)
    (h1 : ctx ⊢ RODataAtomLoaded a1 pl) (h2 : ctx ⊢ RODataAtomLoaded a2 pl)
    (hr1 : a1.relocs = [] := by rfl) (hl1 : a1.bytes.length = a1.size := by decide)
    (hr2 : a2.relocs = [] := by rfl) (hl2 : a2.bytes.length = a2.size := by decide) :
    ctx ⊢ ctx ∗ ⌜(pl.atomAddr a1.id).toNat + a1.size ≤ 2 ^ 48 ∧ (pl.atomAddr a2.id).toNat + a2.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗ ptsTo (pl.atomAddr a2.id) .discarded a2.bytes := by
  have he1 := Entails.trans h1 (roDataAtomLoaded_ptsTo_bounds (atom := a1) (pl := pl) hr1 hl1)
  have he2 := Entails.trans h2 (roDataAtomLoaded_ptsTo_bounds (atom := a2) (pl := pl) hr2 hl2)
  have hdup : ctx ⊢ ctx ∗ ctx ∗ ctx :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.of_eq (pers_dup ctx)))
  refine Entails.trans hdup (Entails.trans (sepConj_mono_right ctx (AtomSep.sepConj_mono he1 he2)) ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pl.atomAddr a1.id).toNat % a1.align.max 1 = 0 ∧ (pl.atomAddr a1.id).toNat + a1.size ≤ 2 ^ 48⌝ ∗
    ⌜(pl.atomAddr a2.id).toNat % a2.align.max 1 = 0 ∧ (pl.atomAddr a2.id).toNat + a2.size ≤ 2 ^ 48⌝ ∗
    ctx ∗ ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗ ptsTo (pl.atomAddr a2.id) .discarded a2.bytes) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hb1⟩ => AtomSep.pure_sepConj_elim_left fun ⟨_, hb2⟩ =>
    Entails.trans
      (pure_sepConj_intro_left
        (φ := (pl.atomAddr a1.id).toNat + a1.size ≤ 2 ^ 48 ∧ (pl.atomAddr a2.id).toNat + a2.size ≤ 2 ^ 48)
        ⟨hb1, hb2⟩ Entails.rfl)
      (by sep_perm)

private theorem join_u64_pair (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) =
    ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) := by
  rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]; rfl

private theorem join_u128_copy (p : BitVec 64) (bs : List (BitVec 8)) (off : Nat) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE bs off)) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE bs (off + 16))) 0))) =
    ptsTo p .full (leBytes128 (word128OfBytesLE bs off) ++ leBytes128 (word128OfBytesLE bs (off + 16))) := by
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128,
    ptsTo_append (by simp), AtomSep.Pure.leBytes128_length]

private theorem uninit_of_vec_full (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    {cap : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) (hne : cap ≠ 0) :
    (ptsTo ptr .full bs ∗ VecTail block cap ptr bs.length) ⊢
      |==> (ptsToUninit ptr cap ∗ block ptr cap) := by
  dsimp only [VecTail]; simp only [hne, ite_false]
  have h1 : ptsTo ptr .full bs ⊢ |==> ptsToUninit ptr bs.length := ptsTo_uninit_of_full ptr bs
  have h2 : (ptsToUninit ptr bs.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) =
      ptsToUninit ptr cap := by
    rw [← ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]
  refine Entails.trans (sepConj_mono_left _ h1) (Entails.trans (bupd_frame_r _ _) ?_)
  refine AtomSep.bupd_mono ?_
  rw [← h2]; sep_perm

private theorem uninit_of_u64x4_bupd (p w0 w1 w2 w3 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) ⊢
      |==> ptsToUninit p 0x20 := by
  have heq :
      (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
        ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3) := by
    rw [List.append_assoc, List.append_assoc,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w0).length = 8#64 from rfl,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w1).length = 8#64 from rfl,
      show p + 8#64 + 8#64 = p + 0x10#64 from addr_add_nat_add p 8 8,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w2).length = 8#64 from rfl,
      show p + 0x10#64 + 8#64 = p + 0x18#64 from addr_add_nat_add p 16 8]
    rfl
  rw [heq]
  have hlen : (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3).length = 0x20 := by simp
  exact hlen ▸ ptsTo_uninit_of_full p _

private theorem bupd_sep_pair {A B A' B' : SepProp}
    (ha : A ⊢ |==> A') (hb : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') := by
  refine Entails.trans (AtomSep.sepConj_mono ha hb) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono (Entails.trans (by sep_perm : A' ∗ |==> B' ⊢ (|==> B') ∗ A') (bupd_frame_r _ _))) ?_
  rw [AtomSep.bupd_trans]
  exact AtomSep.bupd_mono (by sep_perm)

private theorem uninit_of_u128x6 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 : List (BitVec 8))
    (h0 : b0.length = 16) (h1 : b1.length = 16) (h2 : b2.length = 16)
    (h3 : b3.length = 16) (h4 : b4.length = 16) (h5 : b5.length = 16) :
    (ptsTo p .full b0 ∗ ptsTo (p + 16#64) .full b1 ∗ ptsTo (p + 32#64) .full b2 ∗
      ptsTo (p + 48#64) .full b3 ∗ ptsTo (p + 64#64) .full b4 ∗ ptsTo (p + 80#64) .full b5) ⊢
      |==> ptsToUninit p 96 := by
  have heq :
      (ptsTo p .full b0 ∗ ptsTo (p + 16#64) .full b1 ∗ ptsTo (p + 32#64) .full b2 ∗
        ptsTo (p + 48#64) .full b3 ∗ ptsTo (p + 64#64) .full b4 ∗ ptsTo (p + 80#64) .full b5) =
      ptsTo p .full (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp [h0, h1, h2, h3, h4, h5]),
      show BitVec.ofNat 64 b0.length = 16#64 by rw [h0],
      ptsTo_append (by simp [h1, h2, h3, h4, h5]),
      show BitVec.ofNat 64 b1.length = 16#64 by rw [h1],
      show p + 16#64 + 16#64 = p + 32#64 from addr_add_nat_add p 16 16,
      ptsTo_append (by simp [h2, h3, h4, h5]),
      show BitVec.ofNat 64 b2.length = 16#64 by rw [h2],
      show p + 32#64 + 16#64 = p + 48#64 from addr_add_nat_add p 32 16,
      ptsTo_append (by simp [h3, h4, h5]),
      show BitVec.ofNat 64 b3.length = 16#64 by rw [h3],
      show p + 48#64 + 16#64 = p + 64#64 from addr_add_nat_add p 48 16,
      ptsTo_append (by simp [h4, h5]),
      show BitVec.ofNat 64 b4.length = 16#64 by rw [h4],
      show p + 64#64 + 16#64 = p + 80#64 from addr_add_nat_add p 64 16]
  rw [heq]
  have hlen : (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5).length = 96 := by simp [h0, h1, h2, h3, h4, h5]
  exact hlen ▸ ptsTo_uninit_of_full p _

private theorem uninit_of_u128x6_split (p : BitVec 64) (b0 b1 b2 b3 b4 b5 : List (BitVec 8))
    (h0 : b0.length = 16) (h1 : b1.length = 16) (h2 : b2.length = 16)
    (h3 : b3.length = 16) (h4 : b4.length = 16) (h5 : b5.length = 16) :
    (ptsTo p .full b0 ∗ ptsTo (p + 16#64) .full b1 ∗ ptsTo (p + 32#64) .full b2 ∗
      ptsTo (p + 48#64) .full b3 ∗ ptsTo (p + 64#64) .full b4 ∗ ptsTo (p + 80#64) .full b5) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16) := by
  refine bupd_sep_pair (h0 ▸ ptsTo_uninit_of_full p b0)
    (bupd_sep_pair (h1 ▸ ptsTo_uninit_of_full (p + 16#64) b1)
      (bupd_sep_pair (h2 ▸ ptsTo_uninit_of_full (p + 32#64) b2)
        (bupd_sep_pair (h3 ▸ ptsTo_uninit_of_full (p + 48#64) b3)
          (bupd_sep_pair (h4 ▸ ptsTo_uninit_of_full (p + 64#64) b4)
            (h5 ▸ ptsTo_uninit_of_full (p + 80#64) b5)))))

private theorem wpOps_call0_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P F Q : SepProp}
    {spec : V4CallSpec SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rets, spec.post (envGetList env argVars) rets ⊢ ⌜rets = []⌝ ∗ Q)
    (hCont : (Q ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine Entails.trans hPre
    (wpOp_call_intro arm64V4Arch .erased envCtx cfg ab onExit sym cc argVars env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) spec hCall ?_)
  intro rets
  refine Entails.trans (by sep_perm : F ∗ spec.post (envGetList env argVars) rets ⊢
    spec.post (envGetList env argVars) rets ∗ F) ?_
  refine Entails.trans (sepConj_mono_left F (hPost rets)) ?_
  refine Entails.trans (by sep_perm : (⌜rets = []⌝ ∗ Q) ∗ F ⊢ ⌜rets = []⌝ ∗ (Q ∗ F)) ?_
  refine AtomSep.pure_sepConj_elim_left fun h => ?_
  subst h
  exact hCont

private theorem wpOps_call1_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P F : SepProp} {Q : BitVec 64 → SepProp}
    {spec : V4CallSpec SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rets, spec.post (envGetList env argVars) rets ⊢ ∃ₛ x : BitVec 64, ⌜rets = [.int .w64 x]⌝ ∗ Q x)
    (hCont : ∀ x : BitVec 64, (Q x ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 x :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine Entails.trans hPre
    (wpOp_call_intro arm64V4Arch .erased envCtx cfg ab onExit sym cc argVars env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) spec hCall ?_)
  intro rets
  refine Entails.trans (by sep_perm : F ∗ spec.post (envGetList env argVars) rets ⊢
    spec.post (envGetList env argVars) rets ∗ F) ?_
  refine Entails.trans (sepConj_mono_left F (hPost rets)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) ?_
  refine AtomSep.sepExists_elim fun x => ?_
  refine Entails.trans (by sep_perm : (⌜rets = [.int .w64 x]⌝ ∗ Q x) ∗ F ⊢ ⌜rets = [.int .w64 x]⌝ ∗ (Q x ∗ F)) ?_
  refine AtomSep.pure_sepConj_elim_left fun h => ?_
  subst h
  exact hCont x

private theorem elim_uninit_pre {P R Q : SepProp} [AtomSep.IPM.ElimUninit Q]
    (addr : BitVec 64) (len : Nat) (hPull : P ⊢ ptsToUninit addr len ∗ R)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ R) ⊢ Q) :
    P ⊢ Q :=
  Entails.trans hPull (AtomSep.IPM.ElimUninit.elim_uninit addr len R hCont)

private theorem split_slot112 (p : BitVec 64) :
    ptsToUninit p 112 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 16 ∗
        ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 8 ∗
        ptsToUninit (p + 0x30#64) 4 ∗ ptsToUninit (p + 0x34#64) 4 ∗
        ptsToUninit (p + 0x38#64) 8 ∗ ptsToUninit (p + 0x40#64) 8 ∗ ptsToUninit (p + 0x48#64) 16 ∗
        ptsToUninit (p + 0x58#64) 8 ∗ ptsToUninit (p + 0x60#64) 8 ∗
        ptsToUninit (p + 0x68#64) 4 ∗ ptsToUninit (p + 0x6c#64) 4) := by
  have sp : ∀ (q : BitVec 64) (a b c : Nat), a + b = c → c ≤ 2 ^ 64 →
      ptsToUninit q c = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) := by
    intro q a b c hc hle; subst hc; exact ptsToUninit_add hle
  rw [sp p 8 104 112 rfl (by omega),
      sp (p + 8#64) 8 96 104 rfl (by omega), addr_add_nat_add p 8 8,
      sp (p + 0x10#64) 16 80 96 rfl (by omega), addr_add_nat_add p 16 16,
      sp (p + 0x20#64) 8 72 80 rfl (by omega), addr_add_nat_add p 32 8,
      sp (p + 0x28#64) 8 64 72 rfl (by omega), addr_add_nat_add p 40 8,
      sp (p + 0x30#64) 4 60 64 rfl (by omega), addr_add_nat_add p 48 4,
      sp (p + 0x34#64) 4 56 60 rfl (by omega), addr_add_nat_add p 52 4,
      sp (p + 0x38#64) 8 48 56 rfl (by omega), addr_add_nat_add p 56 8,
      sp (p + 0x40#64) 8 40 48 rfl (by omega), addr_add_nat_add p 64 8,
      sp (p + 0x48#64) 16 24 40 rfl (by omega), addr_add_nat_add p 72 16,
      sp (p + 0x58#64) 8 16 24 rfl (by omega), addr_add_nat_add p 88 8,
      sp (p + 0x60#64) 8 8 16 rfl (by omega), addr_add_nat_add p 96 8,
      sp (p + 0x68#64) 4 4 8 rfl (by omega), addr_add_nat_add p 104 4]

private theorem pure_false_elim {Q : SepProp} : ⌜False⌝ ⊢ Q :=
  Entails.trans (by sep_perm : ⌜False⌝ ⊢ ⌜False⌝ ∗ emp) (AtomSep.pure_sepConj_elim_left False.elim)

private theorem matchGprList_1_elim (k : List (BitVec 64) → SepProp) (rets : List Val) :
    matchGprList 1 rets k ⊢ ∃ₛ x : BitVec 64, ⌜rets = [.int .w64 x]⌝ ∗ k [x] := by
  rcases rets with _ | ⟨v0, _ | _⟩
  · exact pure_false_elim
  · cases v0 with
    | int w x =>
      cases w with
      | w64 =>
        dsimp only [matchGprList]
        exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
          (AtomSep.sepExists_intro (fun y : BitVec 64 => ⌜[Val.int W.w64 x] = [Val.int W.w64 y]⌝ ∗ k [y]) x)
      | _ => exact pure_false_elim
    | _ => exact pure_false_elim
  · cases v0 with
    | int w _ =>
      cases w with
      | w64 => dsimp only [matchGprList]; exact pure_false_elim
      | _ => exact pure_false_elim
    | _ => exact pure_false_elim

private theorem step_hkdf
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {F : ShaState → List (BitVec 8) → ShaState} {heap : Nat → Nat → SepProp}
    {pl : LinkPlacement} {ch : Chain} {es : EpochSecret}
    {pa sa : Nat} {saltPtr ikmPtr outPtr : BitVec 64} {P Fr : SepProp}
    (hCall : envCtx.calls 1 1 (hkdfV4Spec F heap pl ch es pa sa saltPtr ikmPtr outPtr))
    (hArgs : envGetList env argVars =
      [.int .w64 saltPtr, .int .w64 (BitVec.ofNat 64 ch.nextRoot.length),
       .int .w64 ikmPtr, .int .w64 (BitVec.ofNat 64 es.secret.length),
       .int .w64 (pl.atomAddr chainAddEpochInfoAtom.id), .int .w64 36#64,
       .int .w64 outPtr, .int .w64 96#64])
    (hnr60 : ch.nextRoot.length < 2 ^ 60) (hes60 : es.secret.length < 2 ^ 60)
    (hsalt_bnd : saltPtr.toNat + ch.nextRoot.length ≤ 2 ^ 64)
    (hikm_bnd : ikmPtr.toNat + es.secret.length ≤ 2 ^ 64)
    (hinfo_bnd : (pl.atomAddr chainAddEpochInfoAtom.id).toNat + chainAddEpochInfoAtom.size ≤ 2 ^ 48)
    (hout_bnd : outPtr.toNat + 96 ≤ 2 ^ 64)
    (hPre : P ⊢ (|==> ptsToUninit outPtr 96) ∗ heap pa sa ∗ ptsTo saltPtr .full ch.nextRoot ∗
      ptsTo ikmPtr .full es.secret ∗
      ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗ Fr)
    (hCont : ∀ rv : BitVec 64,
      (heap pa sa ∗ ptsTo saltPtr .full ch.nextRoot ∗ ptsTo ikmPtr .full es.secret ∗
        ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗
        ptsTo outPtr .full (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96) ∗ Fr) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call 1 1 argVars :: rest) env k := by
  refine wpOps_call1_erased (F := Fr)
    (Q := fun _ => heap pa sa ∗ ptsTo saltPtr .full ch.nextRoot ∗ ptsTo ikmPtr .full es.secret ∗
      ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗
      ptsTo outPtr .full (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96))
    hCall ?_ ?_ (fun rv => Entails.trans (by sep_perm) (hCont rv))
  · refine Entails.trans hPre ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ((|==> ptsToUninit outPtr 96) ∗ heap pa sa ∗ ptsTo saltPtr .full ch.nextRoot ∗
        ptsTo ikmPtr .full es.secret ∗
        ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo) ∗ Fr) ?_
    refine sepConj_mono_left Fr ?_
    rw [hArgs]; dsimp only [hkdfV4Spec, mkV4GprSpec, matchGprList]
    have hinfo_len : chainAddEpochInfo.length = 36 := by decide
    have hinfo_sz : chainAddEpochInfoAtom.size = 36 := rfl
    refine Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    exact pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, rfl, rfl, by rw [hinfo_len], rfl, rfl, by decide, hnr60, hes60,
        by omega, hsalt_bnd, hikm_bnd, by omega, hout_bnd⟩
      (by sep_perm)
  · intro rets
    rw [hArgs]; dsimp only [hkdfV4Spec, mkV4GprSpec, matchGprList]
    exact matchGprList_1_elim _ rets

private theorem step_shim
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hCall : envCtx.calls 2 2 shimV4Spec)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call 2 2 [] :: rest) env k :=
  wpOps_call0_erased (F := P) (Q := emp) hCall
    (by dsimp only [shimV4Spec, mkV4GprSpec, matchGprList, envGetList, List.map]; sep_perm)
    (fun rets => by
      dsimp only [shimV4Spec, mkV4GprSpec, matchGprList, envGetList, List.map]
      cases rets with
      | nil => exact pure_sepConj_intro_left rfl Entails.rfl
      | cons _ _ => exact pure_false_elim)
    (Entails.trans (by sep_perm : emp ∗ P ⊢ P) hCont)

private theorem step_alloc
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa req align : Nat} {P F : SepProp}
    (hCall : envCtx.calls 3 3 (allocV4Spec heap block pa sa))
    (hArgs : envGetList env argVars = [.int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 align)])
    (hreq_lt : req < 2 ^ 64) (halign_lt : align < 2 ^ 64)
    (hpure : 1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa)
    (hPre : P ⊢ heap pa sa ∗ F)
    (hCont : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 16 = 0 → p.toNat + req ≤ Arm64.USER_VA_LIMIT →
      p.toNat + req ≤ 2 ^ 64 →
      (ptsToUninit p req ∗ block p req ∗ heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 p :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call 3 3 argVars :: rest) env k := by
  have hreq_nat : (BitVec.ofNat 64 req).toNat = req := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq_lt]
  have halign_nat : (BitVec.ofNat 64 align).toNat = align := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt halign_lt]
  refine wpOps_call1_erased (F := F)
    (Q := fun p => ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ Arm64.USER_VA_LIMIT ∧ p.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit p req ∗ block p req ∗ heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req))
    hCall ?_ ?_ ?_
  · refine Entails.trans hPre (sepConj_mono_left F ?_)
    rw [hArgs]; dsimp only [allocV4Spec, mkV4GprSpec, matchGprList]
    rw [hreq_nat, halign_nat]
    exact pure_sepConj_intro_left hpure Entails.rfl
  · intro rets
    rw [hArgs]; dsimp only [allocV4Spec, mkV4GprSpec, matchGprList]
    refine Entails.trans (matchGprList_1_elim _ rets) (AtomSep.sepExists_mono fun p => ?_)
    dsimp only []
    rw [hreq_nat]; exact Entails.rfl
  · intro p
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ Arm64.USER_VA_LIMIT ∧ p.toNat + req ≤ 2 ^ 64⌝ ∗
      (ptsToUninit p req ∗ block p req ∗ heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req) ∗ F)) ?_
    exact AtomSep.pure_sepConj_elim_left fun ⟨hne, hal, hva, hbnd⟩ => hCont p hne hal hva hbnd

private theorem step_dealloc
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr w1 w2 : BitVec 64} {req pa sa : Nat} {P F : SepProp}
    (hCall : envCtx.calls 4 4 (deallocV4Spec heap block ptr req pa sa))
    (hArgs : envGetList env argVars = [.int .w64 ptr, .int .w64 w1, .int .w64 w2])
    (hne : ptr ≠ 0#64)
    (hPre : P ⊢ (|==> (ptsToUninit ptr req ∗ block ptr req)) ∗ heap pa sa ∗ F)
    (hCont : ∀ rv : BitVec 64, (heap pa sa ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call 4 4 argVars :: rest) env k := by
  refine wpOps_call1_erased (F := F) (Q := fun _ => heap pa sa) hCall ?_ ?_ hCont
  · refine Entails.trans hPre ?_
    refine Entails.trans (by sep_perm : _ ⊢ ((|==> (ptsToUninit ptr req ∗ block ptr req)) ∗ heap pa sa) ∗ F) ?_
    refine sepConj_mono_left F ?_
    rw [hArgs]; dsimp only [deallocV4Spec, mkV4GprSpec, matchGprList]
    refine Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    exact pure_sepConj_intro_left ⟨rfl, hne⟩ (by sep_perm)
  · intro rets
    rw [hArgs]; dsimp only [deallocV4Spec, mkV4GprSpec, matchGprList]
    exact matchGprList_1_elim _ rets

private theorem step_grow
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {links : List ChainEpoch} {hdrPtr : BitVec 64} {cap0 pa sa : Nat} {P F : SepProp}
    (hCall : envCtx.calls 6 5 (growV4Spec heap block links hdrPtr cap0 pa sa))
    (hArgs : envGetList env argVars = [.int .w64 hdrPtr])
    (hmax : 112 * rawVecGrowOneCap cap0 ≤ MAX_MALLOC_REQ)
    (hpa : vecDequeGrowPhysCost cap0 ≤ pa) (hsa : vecDequeGrowSlotsCost cap0 ≤ sa)
    (hPre : P ⊢ VecDequeChainEpochWithCapOwn block hdrPtr .full cap0 links ∗ heap pa sa ∗ F)
    (hCont : (VecDequeChainEpochWithCapOwn block hdrPtr .full (rawVecGrowOneCap cap0) links ∗
      heap (pa - vecDequeGrowPhysCost cap0) (sa - vecDequeGrowSlotsCost cap0) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call 6 5 argVars :: rest) env k := by
  refine wpOps_call0_erased (F := F)
    (Q := VecDequeChainEpochWithCapOwn block hdrPtr .full (rawVecGrowOneCap cap0) links ∗
      heap (pa - vecDequeGrowPhysCost cap0) (sa - vecDequeGrowSlotsCost cap0))
    hCall ?_ ?_ (Entails.trans (by sep_perm) hCont)
  · refine Entails.trans hPre ?_
    refine Entails.trans (by sep_perm : _ ⊢ (VecDequeChainEpochWithCapOwn block hdrPtr .full cap0 links ∗ heap pa sa) ∗ F) ?_
    refine sepConj_mono_left F ?_
    rw [hArgs]; dsimp only [growV4Spec, mkV4GprSpec, matchGprList]
    exact pure_sepConj_intro_left ⟨rfl, hmax, hpa, hsa⟩ Entails.rfl
  · intro rets
    rw [hArgs]; dsimp only [growV4Spec, mkV4GprSpec, matchGprList]
    cases rets with
    | nil => exact pure_sepConj_intro_left rfl Entails.rfl
    | cons _ _ => exact pure_false_elim

private theorem unpack_chain_es (block : BitVec 64 → Nat → SepProp)
    (selfPtr esPtr : BitVec 64) (ch : Chain) (es : EpochSecret) (R Q : SepProp)
    (hk : ∀ (padChain : List (BitVec 8)) (capNR : Nat) (ptrNR : BitVec 64)
            (capES : Nat) (ptrES : BitVec 64),
      selfPtr.toNat + 0x58 ≤ 2 ^ 64 → padChain.length = 4 →
      (selfPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64 → ch.nextRoot.length ≤ capNR →
      capNR < 2 ^ 63 → ptrNR ≠ 0#64 → ptrNR.toNat + capNR ≤ 2 ^ 64 →
      esPtr.toNat + 0x20 ≤ 2 ^ 64 → es.secret.length ≤ capES →
      capES < 2 ^ 63 → ptrES ≠ 0#64 → ptrES.toNat + capES ≤ 2 ^ 64 →
      (VecDequeChainEpochOwn block selfPtr .full ch.links ∗
        ptsToU64 (selfPtr + 0x20#64) .full (BitVec.ofNat 64 capNR) ∗
        ptsToU64 (selfPtr + 0x28#64) .full ptrNR ∗
        ptsToU64 (selfPtr + 0x30#64) .full (BitVec.ofNat 64 ch.nextRoot.length) ∗
        ptsTo ptrNR .full ch.nextRoot ∗ VecTail block capNR ptrNR ch.nextRoot.length ∗
        ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
        ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (selfPtr + 0x54#64) .full padChain ∗
        ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗
        ptsToU64 (esPtr + 8#64) .full ptrES ∗
        ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
        ptsTo ptrES .full es.secret ∗ VecTail block capES ptrES es.secret.length ∗
        ptsToU64 (esPtr + 0x18#64) .full es.epoch ∗ R) ⊢ Q) :
    (ChainOwn block selfPtr .full ch ∗ EpochSecretOwn block esPtr .full es ∗ R) ⊢ Q := by
  dsimp only [ChainOwn, EpochSecretOwn, SpqrByteVecOwn]
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) ?_
  refine AtomSep.sepExists_elim fun padChain => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ padChain.length = 4⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hself_bnd, hpadChain⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜esPtr.toNat + 0x20 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun hes_bnd => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ capNR : Nat, ∃ₛ ptrNR : BitVec 64,
      ⌜(selfPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.nextRoot.length ≤ capNR ∧ capNR < 2 ^ 63 ∧
        ptrNR ≠ 0#64 ∧ ptrNR.toNat + capNR ≤ 2 ^ 64⌝ ∗
      ptsToU64 (selfPtr + 0x20#64) .full (BitVec.ofNat 64 capNR) ∗
      ptsToU64 (selfPtr + 0x20#64 + 8#64) .full ptrNR ∗
      ptsToU64 (selfPtr + 0x20#64 + 16#64) .full (BitVec.ofNat 64 ch.nextRoot.length) ∗
      (if capNR = 0 then emp else ptsTo ptrNR .full ch.nextRoot ∗
        (if Dfrac.full = .full then ptsToUninit (ptrNR + BitVec.ofNat 64 ch.nextRoot.length) (capNR - ch.nextRoot.length) ∗ block ptrNR capNR else emp))) ∗
    ((∃ₛ capES : Nat, ∃ₛ ptrES : BitVec 64,
      ⌜esPtr.toNat + 24 ≤ 2 ^ 64 ∧ es.secret.length ≤ capES ∧ capES < 2 ^ 63 ∧
        ptrES ≠ 0#64 ∧ ptrES.toNat + capES ≤ 2 ^ 64⌝ ∗
      ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗
      ptsToU64 (esPtr + 8#64) .full ptrES ∗
      ptsToU64 (esPtr + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      (if capES = 0 then emp else ptsTo ptrES .full es.secret ∗
        (if Dfrac.full = .full then ptsToUninit (ptrES + BitVec.ofNat 64 es.secret.length) (capES - es.secret.length) ∗ block ptrES capES else emp))) ∗
      VecDequeChainEpochOwn block selfPtr .full ch.links ∗
      ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
      ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
      ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
      ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
      ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
      ptsTo (selfPtr + 0x54#64) .full padChain ∗
      ptsToU64 (esPtr + 0x18#64) .full es.epoch ∗ R)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun capNR => ?_)
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun ptrNR => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(selfPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.nextRoot.length ≤ capNR ∧ capNR < 2 ^ 63 ∧ ptrNR ≠ 0#64 ∧ ptrNR.toNat + capNR ≤ 2 ^ 64⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hnr_hdr_bnd, hnr_le, hcapNR63, hptrNR_ne, hptrNR_bnd⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ capES : Nat, ∃ₛ ptrES : BitVec 64,
      ⌜esPtr.toNat + 24 ≤ 2 ^ 64 ∧ es.secret.length ≤ capES ∧ capES < 2 ^ 63 ∧
        ptrES ≠ 0#64 ∧ ptrES.toNat + capES ≤ 2 ^ 64⌝ ∗
      ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗
      ptsToU64 (esPtr + 8#64) .full ptrES ∗
      ptsToU64 (esPtr + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      (if capES = 0 then emp else ptsTo ptrES .full es.secret ∗
        (if Dfrac.full = .full then ptsToUninit (ptrES + BitVec.ofNat 64 es.secret.length) (capES - es.secret.length) ∗ block ptrES capES else emp))) ∗ _) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun capES => ?_)
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun ptrES => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜esPtr.toNat + 24 ≤ 2 ^ 64 ∧ es.secret.length ≤ capES ∧ capES < 2 ^ 63 ∧ ptrES ≠ 0#64 ∧ ptrES.toNat + capES ≤ 2 ^ 64⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hes_le, hcapES63, hptrES_ne, hptrES_bnd⟩ => ?_
  rw [spqrByteVec_body_eq block hnr_le, spqrByteVec_body_eq block hes_le,
      show selfPtr + 0x20#64 + 8#64 = selfPtr + 0x28#64 from addr_add_nat_add selfPtr 32 8,
      show selfPtr + 0x20#64 + 16#64 = selfPtr + 0x30#64 from addr_add_nat_add selfPtr 32 16]
  exact Entails.trans (by sep_perm)
    (hk padChain capNR ptrNR capES ptrES hself_bnd hpadChain hnr_hdr_bnd hnr_le hcapNR63
      hptrNR_ne hptrNR_bnd hes_bnd hes_le hcapES63 hptrES_ne hptrES_bnd)

private def addEpochGenCells (F : ShaState → List (BitVec 8) → ShaState)
    (ch : Chain) (es : EpochSecret) (ab : AllocaId → BitVec 64) : SepProp :=
  let genr8r := spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96
  ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
  ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16)) ∗
  ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE genr8r 32)) ∗
  ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE genr8r 48)) ∗
  ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE genr8r 64)) ∗
  ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE genr8r 80))

private theorem chain_add_epoch_b12 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (selfPtr esPtr : BitVec 64) (ch : Chain) (es : EpochSecret)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat)
    (tp : BitVec 64) (rb : AtomSep.MachineRegs) (ab : AllocaId → BitVec 64)
    (capES : Nat) (ptrES retVal : BitVec 64)
    (hno_ovf : ch.currentEpoch ≠ 0xffffffffffffffff#64)
    (hes_ep : es.epoch = ch.currentEpoch + 1#64)
    (hAb96 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    (hes_le : es.secret.length ≤ capES)
    (hcapES_z : capES = 0) :
    let genr8r := spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96
    let newLink : ChainEpoch :=
      { send := Chain.cedForDirection genr8r ch.dir
        recv := Chain.cedForDirection genr8r ch.dir.switch }
    let post : SepProp :=
      (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch es
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed).post rb rb
    (ChainOwn m.Block selfPtr .full
        { ch with currentEpoch := es.epoch, nextRoot := genr8r.take 32, links := ch.links ++ [newLink] } ∗
      addEpochGenCells F ch es ab ∗
      ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗
      ptsToU64 (esPtr + 8#64) .full ptrES ∗
      ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      ptsToU64 (esPtr + 0x18#64) .full es.epoch ∗
      ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length ∗
      m.Heap (physAvail - chainAddEpochPhysCost ch.links.length)
             (slotsAvail - chainAddEpochSlotsCost ch.links.length)) ⊢
    wpBlockTerm arm64V4Arch .erased (addEpochEnvCtx F m.Heap m.Block pl ch es ab) { tlsBase := tp }
      addEpochLiveL1 ab
      (fun _ => |==> ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
        ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
        ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16) ∗ post))
      (fun _ => |==> post) (fun out _ => onExit out) 12 [Val.int W.w64 retVal] := by
  intro genr8r newLink post
  have hadd_ok : ch.addEpoch (spqrHkdfWith F) es =
      .ok { ch with currentEpoch := es.epoch, nextRoot := genr8r.take 32, links := ch.links ++ [newLink] } := by
    simp [Chain.addEpoch, ChainAddEpochPure.beq_false_of_ne hno_ovf, hes_ep, newLink, genr8r]
  have hes_nil : es.secret = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hcapES_z ▸ hes_le))
  have hvtES : (ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length) = emp := by
    rw [hcapES_z, hes_nil]; dsimp only [VecTail]; simp [AtomSep.ptsTo_nil]
  prog_enter
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length) ∗
    addEpochGenCells F ch es ab ∗
    (ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗ ptsToU64 (esPtr + 8#64) .full ptrES ∗
      ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      ptsToU64 (esPtr + 0x18#64) .full es.epoch) ∗
    ChainOwn m.Block selfPtr .full { ch with currentEpoch := es.epoch, nextRoot := genr8r.take 32, links := ch.links ++ [newLink] } ∗
    m.Heap (physAvail - chainAddEpochPhysCost ch.links.length) (slotsAvail - chainAddEpochSlotsCost ch.links.length)) ?_
  rw [hvtES]
  have hun_ab := uninit_of_u128x6_split (ab 0)
    (leBytes128 (word128OfBytesLE genr8r 0)) (leBytes128 (word128OfBytesLE genr8r 16))
    (leBytes128 (word128OfBytesLE genr8r 32)) (leBytes128 (word128OfBytesLE genr8r 48))
    (leBytes128 (word128OfBytesLE genr8r 64)) (leBytes128 (word128OfBytesLE genr8r 80))
    (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)
    (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)
    (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)
  have hun_es := uninit_of_u64x4_bupd esPtr (BitVec.ofNat 64 capES) ptrES
    (BitVec.ofNat 64 es.secret.length) es.epoch
  have hpair := bupd_sep_pair hun_ab hun_es
  refine Entails.trans (by dsimp only [addEpochGenCells]; sep_perm : _ ⊢
    ((ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16)) ∗
      ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE genr8r 32)) ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE genr8r 48)) ∗
      ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE genr8r 64)) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE genr8r 80))) ∗
     (ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗ ptsToU64 (esPtr + 8#64) .full ptrES ∗
      ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      ptsToU64 (esPtr + 0x18#64) .full es.epoch)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hpair) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  dsimp only [post, chainAddEpochSpec]
  simp only [hadd_ok]
  refine Entails.trans (by sep_cancel : _ ⊢
    (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16) ∗
    (ChainOwn m.Block selfPtr .full _ ∗ ptsToUninit esPtr 0x20 ∗
      m.Heap (physAvail - chainAddEpochPhysCost ch.links.length) (slotsAvail - chainAddEpochSlotsCost ch.links.length))) ?_
  exact AtomSep.sepConj_mono
    (pure_sepConj_intro_left hAb96 Entails.rfl)
    (pure_sepConj_intro_left rfl Entails.rfl)

private theorem chain_add_epoch_b11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (selfPtr esPtr : BitVec 64) (ch : Chain) (es : EpochSecret)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat)
    (tp : BitVec 64) (rb : AtomSep.MachineRegs) (ab : AllocaId → BitVec 64)
    (capES : Nat) (ptrES : BitVec 64)
    (hno_ovf : ch.currentEpoch ≠ 0xffffffffffffffff#64)
    (hes_ep : es.epoch = ch.currentEpoch + 1#64)
    (hAb96 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    (hes_le : es.secret.length ≤ capES)
    (hcapES63 : capES < 2 ^ 63)
    (hptrES_ne : ptrES ≠ 0#64)
    (hcapES_ne : capES ≠ 0) :
    let genr8r := spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96
    let newLink : ChainEpoch :=
      { send := Chain.cedForDirection genr8r ch.dir
        recv := Chain.cedForDirection genr8r ch.dir.switch }
    let post : SepProp :=
      (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch es
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed).post rb rb
    (ChainOwn m.Block selfPtr .full
        { ch with currentEpoch := es.epoch, nextRoot := genr8r.take 32, links := ch.links ++ [newLink] } ∗
      addEpochGenCells F ch es ab ∗
      ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗
      ptsToU64 (esPtr + 8#64) .full ptrES ∗
      ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      ptsToU64 (esPtr + 0x18#64) .full es.epoch ∗
      ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length ∗
      m.Heap (physAvail - chainAddEpochPhysCost ch.links.length)
             (slotsAvail - chainAddEpochSlotsCost ch.links.length)) ⊢
    wpBlockTerm arm64V4Arch .erased (addEpochEnvCtx F m.Heap m.Block pl ch es ab) { tlsBase := tp }
      addEpochLiveL1 ab
      (fun _ => |==> ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
        ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
        ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16) ∗ post))
      (fun _ => |==> post) (fun out _ => onExit out) 11
      [Val.int W.w64 (BitVec.ofNat 64 capES), Val.int W.w64 ptrES] := by
  intro genr8r newLink post
  have hadd_ok : ch.addEpoch (spqrHkdfWith F) es =
      .ok { ch with currentEpoch := es.epoch, nextRoot := genr8r.take 32, links := ch.links ++ [newLink] } := by
    simp [Chain.addEpoch, ChainAddEpochPure.beq_false_of_ne hno_ovf, hes_ep, newLink, genr8r]
  prog_enter
  prog_steps_block
  let paEnd := physAvail - chainAddEpochPhysCost ch.links.length
  let saEnd := slotsAvail - chainAddEpochSlotsCost ch.links.length
  refine Entails.trans (Q :=
    (V4CallSpec.withTailAlloca addEpochLiveL1.allocas ab (deallocV4Spec m.Heap m.Block ptrES capES paEnd saEnd)).pre
      [.int .w64 ptrES, .int .w64 (BitVec.ofNat 64 capES), .int .w64 1#64] ∗
    (ChainOwn m.Block selfPtr .full { ch with currentEpoch := es.epoch, nextRoot := genr8r.take 32, links := ch.links ++ [newLink] } ∗
      ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗ ptsToU64 (esPtr + 8#64) .full ptrES ∗
      ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      ptsToU64 (esPtr + 0x18#64) .full es.epoch)) ?_ ?_
  · dsimp only [V4CallSpec.withTailAlloca, deallocV4Spec, mkV4GprSpec, matchGprList]
    have hAllocaL1 : allocaRes addEpochLiveL1.allocas ab =
        (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96) := by
      change (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96 ∗ emp) = _
      sep_perm
    rw [hAllocaL1]
    have hun_ab : addEpochGenCells F ch es ab ⊢ |==> (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96) := by
      dsimp only [addEpochGenCells]
      refine Entails.trans (uninit_of_u128x6 (ab 0) _ _ _ _ _ _
        (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)
        (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)
        (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)) ?_
      exact AtomSep.bupd_mono (pure_sepConj_intro_left hAb96 Entails.rfl)
    have hun_vec :
        (ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length ∗ m.Heap paEnd saEnd) ⊢
        |==> (⌜ptrES = ptrES ∧ ptrES ≠ 0#64⌝ ∗ ptsToUninit ptrES capES ∗ m.Block ptrES capES ∗ m.Heap paEnd saEnd) := by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length) ∗ m.Heap paEnd saEnd) ?_
      refine Entails.trans (sepConj_mono_left _ (uninit_of_vec_full m.Block ptrES hes_le
        (Nat.le_of_lt (Nat.lt_trans hcapES63 (by decide))) hcapES_ne)) ?_
      refine Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact pure_sepConj_intro_left ⟨rfl, hptrES_ne⟩ (by sep_perm)
    refine Entails.trans (by sep_cancel : _ ⊢
      (addEpochGenCells F ch es ab ∗ (ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length ∗ m.Heap paEnd saEnd)) ∗
      (ChainOwn m.Block selfPtr .full _ ∗
        ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗ ptsToU64 (esPtr + 8#64) .full ptrES ∗
        ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
        ptsToU64 (esPtr + 0x18#64) .full es.epoch)) ?_
    exact sepConj_mono_left _ (AtomSep.sepConj_mono hun_ab hun_vec)
  · have hCall13 : (addEpochEnvCtx F m.Heap m.Block pl ch es ab).calls 13 4
        (V4CallSpec.withTailAlloca addEpochLiveL1.allocas ab (deallocV4Spec m.Heap m.Block ptrES capES paEnd saEnd)) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ⟨ptrES, capES, paEnd, saEnd⟩, rfl⟩))))
    refine ProofLib.Arm64.V4.ErasedSteps.wpTerm_tailCall_erased _ _ _ _ _ 13 4 [2, 5, 0]
      [Val.int W.w64 1#64, Val.int W.w32 1#32, Val.int W.w64 ptrES, Val.int W.w64 0#64, Val.int W.w64 ptrES,
        Val.int W.w64 (BitVec.ofNat 64 capES)]
      (V4CallSpec.withTailAlloca addEpochLiveL1.allocas ab (deallocV4Spec m.Heap m.Block ptrES capES paEnd saEnd))
      _ hCall13 ?_
    intro retVals
    have hArgs13 : envGetList
        [Val.int W.w64 1#64, Val.int W.w32 1#32, Val.int W.w64 ptrES, Val.int W.w64 0#64, Val.int W.w64 ptrES,
          Val.int W.w64 (BitVec.ofNat 64 capES)] [2, 5, 0] =
        [Val.int W.w64 ptrES, Val.int W.w64 (BitVec.ofNat 64 capES), Val.int W.w64 1#64] := rfl
    rw [hArgs13]
    dsimp only [V4CallSpec.withTailAlloca, deallocV4Spec, mkV4GprSpec, matchGprList]
    refine Entails.trans (by sep_perm : _ ⊢ matchGprList 1 retVals (fun _ => m.Heap paEnd saEnd) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (matchGprList_1_elim (fun _ => m.Heap paEnd saEnd) retVals)) ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun x => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜retVals = [Val.int W.w64 x]⌝ ∗ _) (AtomSep.pure_sepConj_elim_left fun _ => ?_)
    have hun_es := uninit_of_u64x4_bupd esPtr (BitVec.ofNat 64 capES) ptrES
      (BitVec.ofNat 64 es.secret.length) es.epoch
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗ ptsToU64 (esPtr + 8#64) .full ptrES ∗
        ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
        ptsToU64 (esPtr + 0x18#64) .full es.epoch) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hun_es) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
    dsimp only [post, chainAddEpochSpec, paEnd, saEnd]
    simp only [hadd_ok]
    exact pure_sepConj_intro_left rfl (by sep_perm)

set_option maxHeartbeats 600000 in
private theorem chain_add_epoch_b10 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (selfPtr esPtr : BitVec 64) (ch : Chain) (es : EpochSecret)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat)
    (tp : BitVec 64) (rb : AtomSep.MachineRegs) (ab : AllocaId → BitVec 64)
    (padChain : List (BitVec 8)) (capES : Nat) (ptrES pRoot pPrevS pNextS pPrevR pNextR : BitVec 64)
    (cap1 : Nat)
    (hno_ovf : ch.currentEpoch ≠ 0xffffffffffffffff#64)
    (hes_ep : es.epoch = ch.currentEpoch + 1#64)
    (hAb96 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hpadChain : padChain.length = 4)
    (hnr_hdr_bnd : (selfPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64)
    (hes_le : es.secret.length ≤ capES)
    (hcapES63 : capES < 2 ^ 63)
    (hptrES_ne : ptrES ≠ 0#64)
    (hpRoot_ne : pRoot ≠ 0#64) (hpRoot_bnd : pRoot.toNat + 32 ≤ 2 ^ 64)
    (hpPrevS_ne : pPrevS ≠ 0#64) (hpPrevS_bnd : pPrevS.toNat + 72 ≤ 2 ^ 64)
    (hpNextS_ne : pNextS ≠ 0#64) (hpNextS_bnd : pNextS.toNat + 32 ≤ 2 ^ 64)
    (hpPrevR_ne : pPrevR ≠ 0#64) (hpPrevR_bnd : pPrevR.toNat + 72 ≤ 2 ^ 64)
    (hpNextR_ne : pNextR ≠ 0#64) (hpNextR_bnd : pNextR.toNat + 32 ≤ 2 ^ 64)
    (hcap1_gt : ch.links.length < cap1) :
    let genr8r := spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96
    let newLink : ChainEpoch :=
      { send := Chain.cedForDirection genr8r ch.dir
        recv := Chain.cedForDirection genr8r ch.dir.switch }
    let post : SepProp :=
      (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch es
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed).post rb rb
    (ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded
        (leBytes128 0x0000000000000048_0000000000000020#128) ∗
      addEpochGenCells F ch es ab ∗
      ptsTo pRoot .full (genr8r.take 32) ∗ m.Block pRoot 32 ∗
      ptsTo pNextS .full newLink.send.next ∗ m.Block pNextS 32 ∗
      ptsToUninit pPrevS 72 ∗ m.Block pPrevS 72 ∗
      ptsTo pNextR .full newLink.recv.next ∗ m.Block pNextR 32 ∗
      ptsToUninit pPrevR 72 ∗ m.Block pPrevR 72 ∗
      VecDequeChainEpochWithCapOwn m.Block selfPtr .full cap1 ch.links ∗
      ptsTo (selfPtr + 0x20#64) .full (leBytes64 32#64) ∗
      ptsTo (selfPtr + 0x28#64) .full (leBytes64 pRoot) ∗
      ptsTo (selfPtr + 0x30#64) .full (leBytes64 32#64) ∗
      ptsToU64 (selfPtr + 0x38#64) .full es.epoch ∗
      ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
      ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
      ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
      ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
      ptsTo (selfPtr + 0x54#64) .full padChain ∗
      ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗
      ptsToU64 (esPtr + 8#64) .full ptrES ∗
      ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      ptsToU64 (esPtr + 0x18#64) .full es.epoch ∗
      ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length ∗
      m.Heap (physAvail - chainAddEpochPhysCost ch.links.length)
             (slotsAvail - chainAddEpochSlotsCost ch.links.length)) ⊢
    wpBlockTerm arm64V4Arch .erased (addEpochEnvCtx F m.Heap m.Block pl ch es ab) { tlsBase := tp }
      addEpochLiveL1 ab
      (fun _ => |==> ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
        ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
        ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16) ∗ post))
      (fun _ => |==> post) (fun out _ => onExit out) 10
      [Val.int W.w64 pNextR, Val.int W.w64 (BitVec.ofNat 64 ch.links.length), Val.int W.w64 esPtr,
       Val.int W.w64 pNextS, Val.int W.w64 ptrES, Val.int W.w64 selfPtr, Val.int W.w64 pPrevS,
       Val.int W.w64 pPrevR, Val.int W.w64 (BitVec.ofNat 64 cap1)] := by
  intro genr8r newLink post
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  refine Entails.trans (by sep_perm : _ ⊢ VecDequeChainEpochWithCapOwn m.Block selfPtr .full cap1 ch.links ∗ _) ?_
  dsimp only [VecDequeChainEpochWithCapOwn]
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun head1 => ?_)
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun buf1 => ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜selfPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ ch.links.length ≤ cap1 ∧ cap1 * 112 < 2 ^ 63 ∧
      (cap1 = 0 → head1 = 0) ∧ (0 < cap1 → head1 < cap1) ∧
      buf1 ≠ 0#64 ∧ buf1.toNat % 8 = 0 ∧ buf1.toNat + cap1 * 112 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hhdr1_bnd, _, hcap1_63, _, hhd1_lt, hbuf1_ne, hbuf1_al, hbuf1_bnd⟩ => ?_
  have hhd1_lt1 : head1 < cap1 := hhd1_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hcap1_gt)
  rcases vecDeque_reserve_back_slot m.Block selfPtr buf1 cap1 head1 ch.links newLink
    hhdr1_bnd hcap1_gt hcap1_63 hhd1_lt1 hbuf1_ne hbuf1_al hbuf1_bnd with ⟨Rvd, hvd_ext, hvd_pack⟩
  simp only [↓reduceIte] at hvd_ext ⊢
  refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hvd_ext)) ?_
  rcases csel_slotIdx_madd (bufPtr := buf1) hhd1_lt1 hcap1_gt hcap1_63 with ⟨hslot_lt, hslot_eq⟩
  have hslot_le :
      (if head1 + ch.links.length < cap1 then head1 + ch.links.length else head1 + ch.links.length - cap1) * 112 + 112 ≤
        cap1 * 112 := by
    have h1 : (if head1 + ch.links.length < cap1 then head1 + ch.links.length else head1 + ch.links.length - cap1) + 1 ≤ cap1 := hslot_lt
    calc
      _ = ((if head1 + ch.links.length < cap1 then head1 + ch.links.length else head1 + ch.links.length - cap1) + 1) * 112 := by
            rw [Nat.add_mul, Nat.one_mul]
      _ ≤ cap1 * 112 := Nat.mul_le_mul_right 112 h1
  have hslot_bnd :
      (buf1 + BitVec.ofNat 64
        ((if head1 + ch.links.length < cap1 then head1 + ch.links.length else head1 + ch.links.length - cap1) * 112)).toNat + 0x70 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := (if head1 + ch.links.length < cap1 then head1 + ch.links.length else head1 + ch.links.length - cap1) * 112) (n2 := 112)
      (Nat.le_trans (Nat.add_le_add_left hslot_le buf1.toNat) hbuf1_bnd)
  generalize hslotPtr_def :
    (buf1 + BitVec.ofNat 64
      ((if head1 + ch.links.length < cap1 then head1 + ch.links.length else head1 + ch.links.length - cap1) * 112)) = slotPtr
    at hvd_pack hslot_eq hslot_bnd ⊢
  clear hslotPtr_def hslot_le hslot_lt hvd_ext hhd1_lt hhd1_lt1 hhdr1_bnd hcap1_63 hbuf1_ne hbuf1_al hbuf1_bnd
  rw [split_slot112 slotPtr]
  prog_enter
  repeat prog_pure
  refine elim_uninit_pre (slotPtr + 0x34#64) 4 (by sep_perm) fun padS hpadS => ?_
  refine elim_uninit_pre (slotPtr + 0x6c#64) 4 (by sep_perm) fun padR hpadR => ?_
  prog_steps 26
  have hult_cond :
      (if (!(BitVec.ofNat 64 cap1).ule (BitVec.ofNat 64 head1 + BitVec.ofNat 64 ch.links.length)) = true
       then 0#64 else BitVec.ofNat 64 cap1) =
      cond (decide (BitVec.ofNat 64 head1 + BitVec.ofNat 64 ch.links.length < BitVec.ofNat 64 cap1))
        0#64 (BitVec.ofNat 64 cap1) := by
    have hnot : (!(BitVec.ofNat 64 cap1).ule (BitVec.ofNat 64 head1 + BitVec.ofNat 64 ch.links.length)) =
        (BitVec.ofNat 64 head1 + BitVec.ofNat 64 ch.links.length).ult (BitVec.ofNat 64 cap1) := by
      simp only [BitVec.ule, BitVec.ult]
      by_cases h : (BitVec.ofNat 64 cap1).toNat ≤ (BitVec.ofNat 64 head1 + BitVec.ofNat 64 ch.links.length).toNat
      · simp only [h, decide_true, Bool.not_true]; symm; rw [decide_eq_false_iff_not]; omega
      · simp only [h, decide_false, Bool.not_false]; symm; rw [decide_eq_true_eq]; omega
    rw [hnot, BitVec.ult_eq_decide]
    cases decide (BitVec.ofNat 64 head1 + BitVec.ofNat 64 ch.links.length < BitVec.ofNat 64 cap1) <;> rfl
  rw [hult_cond, hslot_eq]
  clear hult_cond hslot_eq
  prog_steps_block
  have hlen1 : BitVec.ofNat 64 ch.links.length + 1#64 = BitVec.ofNat 64 (ch.links.length + 1) :=
    (BitVec.ofNat_add ch.links.length 1).symm
  rw [hlen1]
  have hjoin_s0 := join_u64_pair slotPtr 32#64 pNextS
  have hjoin_s2 := join_u64_pair (slotPtr + 0x20#64) pPrevS 0#64
  have hjoin_r0 := join_u64_pair (slotPtr + 0x38#64) 32#64 pNextR
  have hjoin_r2 := join_u64_pair (slotPtr + 0x58#64) pPrevR 0#64
  have hs0a : slotPtr + 0x20#64 + 8#64 = slotPtr + 0x28#64 := addr_add_nat_add slotPtr 32 8
  have hr0a : slotPtr + 0x38#64 + 8#64 = slotPtr + 0x40#64 := addr_add_nat_add slotPtr 56 8
  have hr2a : slotPtr + 0x58#64 + 8#64 = slotPtr + 0x60#64 := addr_add_nat_add slotPtr 88 8
  rw [hs0a] at hjoin_s2
  rw [hr0a] at hjoin_r0
  rw [hr2a] at hjoin_r2
  have hep_new := pack_new_chainEpochOwn m.Block slotPtr pNextS pPrevS pNextR pPrevR
    genr8r padS padR ch.dir hslot_bnd hgen_len hpadS hpadR
    hpNextS_ne hpNextS_bnd hpPrevS_ne hpPrevS_bnd hpNextR_ne hpNextR_bnd hpPrevR_ne hpPrevR_bnd
  have hchain_pack := pack_chain_after_addEpoch m.Block selfPtr pRoot ch es.epoch (genr8r.take 32)
    (ch.links ++ [newLink]) padChain hself_bnd hpadChain hnr_hdr_bnd (by simp [hgen_len]) hpRoot_ne hpRoot_bnd
  have hjoin_slots :
      (ptsTo slotPtr .full (leBytes64 32#64) ∗
        ptsTo (slotPtr + 8#64) .full (leBytes64 pNextS) ∗
        ptsTo (slotPtr + 0x10#64) .full (leBytes128 0x0000000000000048_0000000000000020#128) ∗
        ptsTo (slotPtr + 0x20#64) .full (leBytes64 pPrevS) ∗
        ptsTo (slotPtr + 0x28#64) .full (leBytes64 0#64) ∗
        ptsTo (slotPtr + 0x30#64) .full (leBytes32 0#32) ∗
        ptsTo (slotPtr + 0x34#64) .full padS ∗
        ptsTo (slotPtr + 0x38#64) .full (leBytes64 32#64) ∗
        ptsTo (slotPtr + 0x40#64) .full (leBytes64 pNextR) ∗
        ptsTo (slotPtr + 0x48#64) .full (leBytes128 0x0000000000000048_0000000000000020#128) ∗
        ptsTo (slotPtr + 0x58#64) .full (leBytes64 pPrevR) ∗
        ptsTo (slotPtr + 0x60#64) .full (leBytes64 0#64) ∗
        ptsTo (slotPtr + 0x68#64) .full (leBytes32 0#32) ∗
        ptsTo (slotPtr + 0x6c#64) .full padR ∗
        ptsTo pNextS .full newLink.send.next ∗ m.Block pNextS 32 ∗
        ptsToUninit pPrevS 72 ∗ m.Block pPrevS 72 ∗
        ptsTo pNextR .full newLink.recv.next ∗ m.Block pNextR 32 ∗
        ptsToUninit pPrevR 72 ∗ m.Block pPrevR 72) ⊢
      Defs.ChainEpochOwn m.Block slotPtr .full newLink := by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 slotPtr .full 32#64 ∗ ptsToU64 (slotPtr + 8#64) .full pNextS) ∗
      (ptsToU64 (slotPtr + 0x20#64) .full pPrevS ∗ ptsToU64 (slotPtr + 0x28#64) .full 0#64) ∗
      (ptsToU64 (slotPtr + 0x38#64) .full 32#64 ∗ ptsToU64 (slotPtr + 0x40#64) .full pNextR) ∗
      (ptsToU64 (slotPtr + 0x58#64) .full pPrevR ∗ ptsToU64 (slotPtr + 0x60#64) .full 0#64) ∗ _) ?_
    rw [hjoin_s0, hjoin_s2, hjoin_r0, hjoin_r2]
    exact Entails.trans (by sep_perm) hep_new
  have hval_u32 : Val.encodeLE MemW.w32 (Val.int W.w32 0#32) = leBytes32 0#32 := rfl
  rw [hval_u32]
  refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hjoin_slots)) ?_
  refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hvd_pack)) ?_
  refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hchain_pack)) ?_
  by_cases hcapES0 : (BitVec.ofNat 64 capES == 0#64) = true <;>
    simp only [hcapES0, ↓reduceIte]
  · have hcapES_z : capES = 0 :=
      (ofNat64_eq_zero_iff (Nat.lt_trans hcapES63 (by decide))).mp (beq_iff_eq.mp hcapES0)
    exact Entails.trans (by sep_cancel)
      (chain_add_epoch_b12 F m selfPtr esPtr ch es physAvail slotsAvail hkdfStackNeed allocStackNeed
        reallocStackNeed freeStackNeed tp rb ab capES ptrES pNextR hno_ovf hes_ep hAb96 hes_le hcapES_z)
  · have hcapES_ne : capES ≠ 0 := fun hz => by subst hz; exact hcapES0 (by decide)
    exact Entails.trans (by sep_cancel)
      (chain_add_epoch_b11 F m selfPtr esPtr ch es physAvail slotsAvail hkdfStackNeed allocStackNeed
        reallocStackNeed freeStackNeed tp rb ab capES ptrES hno_ovf hes_ep hAb96 hes_le hcapES63
        hptrES_ne hcapES_ne)

set_option maxHeartbeats 1200000 in
/-- Verified `AbiCallOk` contract for `spqrChainAddEpochSym` (`Chain::add_epoch`). -/
theorem chain_add_epoch_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (selfPtr esPtr : BitVec 64) (ch : Chain) (es : EpochSecret)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hhkdf : ∀ (pa sa : Nat) (dqSalt dqIkm dqInfo : Dfrac)
      (saltPtr ikmPtr infoPtr outPtr : BitVec 64)
      (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqSalt dqIkm dqInfo saltPtr ikmPtr infoPtr outPtr
          salt ikm info okmLen hkdfStackNeed))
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
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (hstk_pad : 80 ≤ hkdfStackNeed + freeStackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr spqrChainAddEpochSym) ctx
      (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch es
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed) := by
  rw [hpl.sym_chain_add_epoch]
  let mcs := 64 + hkdfStackNeed + allocStackNeed + reallocStackNeed + freeStackNeed
  have hcode0 : ctx ⊢ CodeAtomLoaded chainAddEpochAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hcode : ctx ⊢ CodeAtomLoaded addEpochLiveAtom pl :=
    Entails.trans hcode0 codeAtomLoaded_addEpochLive
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded addEpochLiveAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (veneers_addEpochLive hpl)
  have hno_call13 : addEpochLiveL1.blocks.all (fun b => b.ops.all fun op =>
      match op with | .call 13 _ _ => false | _ => true) = true := by decide +kernel
  have htail_only13 : addEpochLiveL1.blocks.all (fun b =>
      match b.term with | .tailCall s _ _ => s == 13 | _ => true) = true := by decide +kernel
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    match d.sym with
    | 1 => hkdfStackNeed
    | 2 => 0
    | 3 => allocStackNeed
    | 4 => freeStackNeed
    | 6 => 144 + allocStackNeed + reallocStackNeed
    | 13 => freeStackNeed
    | _ => 0
  have hLowerL1 : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit (pl.atomAddr addEpochLiveAtom.id) ctx
      (addEpochEnvCtx F m.Heap m.Block pl ch es)
      spqrChainAddEpoch_cc (addEpochLiveHints.frameSize + mcs) .sysv
      (FrameChunksAbLayout addEpochLiveHints.frameSize addEpochLiveHints.chunks) addEpochLiveL1 := by
    refine arm64AtomBridge_abiLowerSoundTermTpidrWithTailAlloca onExit addEpochLiveAtom pl ctx
      spqrChainAddEpoch_ccTable spqrChainAddEpoch_cc addEpochLiveHints addEpochLiveL1
      (addEpochEnvCtx F m.Heap m.Block pl ch es) mcs calleeStack (fun _ => 0)
      rfl (fun _ h => h) hcode hven addEpochLive_atom_ok ?_ ?_ (by intro _ h; cases h) ?_ ?_
      (hDataRefs := ?_) (hSyms := ?_)
    · intro d hd _
      dsimp only [addEpochLiveHints] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [calleeStack, mcs]; omega)
    · intro d hd _
      dsimp only [addEpochLiveHints] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [calleeStack, addEpochLiveHints, spqrChainAddEpoch_hints, mcs]; omega)
    · intro ab desc calleeCc sig spec _ hHasOp hMem hCc hSig hCall
      dsimp only [addEpochLiveHints] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
      · -- sym 1: hkdf_to_slice (8 -> 1)
        dsimp only [addEpochEnvCtx] at hCall
        rcases hCall with ⟨_, _, p, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (cases h)
        simp only [spqrChainAddEpoch_ccTable, spqrChainAddEpoch_ccEntries, List.find?,
          Option.map] at hCc
        cases hCc
        dsimp only [calleeStack] at hSig
        simp [callConvToCallSig?, callConvToCallSigAux, arm64LocToRegLoc?] at hSig
        subst hSig
        refine ⟨rfl, ?_⟩
        rw [LinkPlacement.resolveTarget_atom_zero]
        exact AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 1) (nArgs := 8) (nRets := 1)
          (stackNeed := hkdfStackNeed) (Nat.le_refl _)
          (fun rb => by
            dsimp only [aapcs64GprVals, hkdfToSliceCallSpec]
            exact Entails.rfl)
          (fun rb rb' => by
            dsimp only [aapcs64GprVals, hkdfToSliceCallSpec]
            exact Entails.rfl)
          (abiCallOk_bupd_pre (hhkdf p.1 p.2.1 .full .full .discarded p.2.2.1 p.2.2.2.1
            (pl.atomAddr chainAddEpochInfoAtom.id) p.2.2.2.2 ch.nextRoot es.secret chainAddEpochInfo 96))
      · -- sym 2: rust_no_alloc_shim (0 -> 0)
        dsimp only [addEpochEnvCtx] at hCall
        rcases hCall with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (cases h)
        simp only [spqrChainAddEpoch_ccTable, spqrChainAddEpoch_ccEntries, List.find?,
          Option.map] at hCc
        cases hCc
        dsimp only [calleeStack] at hSig
        simp [callConvToCallSig?, callConvToCallSigAux] at hSig
        subst hSig
        refine ⟨rfl, ?_⟩
        rw [LinkPlacement.resolveTarget_sym_zero]
        exact AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 2) (nArgs := 0) (nRets := 0)
          (stackNeed := 0) (Nat.le_refl _)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
      · -- sym 3: rust_alloc (2 -> 1)
        dsimp only [addEpochEnvCtx] at hCall
        rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, p, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (cases h)
        simp only [spqrChainAddEpoch_ccTable, spqrChainAddEpoch_ccEntries, List.find?,
          Option.map] at hCc
        cases hCc
        dsimp only [calleeStack] at hSig
        simp [callConvToCallSig?, callConvToCallSigAux, arm64LocToRegLoc?] at hSig
        subst hSig
        refine ⟨rfl, ?_⟩
        rw [LinkPlacement.resolveTarget_sym_zero]
        exact AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 3) (nArgs := 2) (nRets := 1)
          (stackNeed := allocStackNeed) (Nat.le_refl _)
          (fun rb => by dsimp only [aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
          (fun rb rb' => by dsimp only [aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
          (halloc p.1 p.2)
      · -- sym 4: rust_dealloc normal call (3 -> 1)
        dsimp only [addEpochEnvCtx] at hCall
        rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, p, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (cases h)
        simp only [spqrChainAddEpoch_ccTable, spqrChainAddEpoch_ccEntries, List.find?,
          Option.map] at hCc
        cases hCc
        dsimp only [calleeStack] at hSig
        simp [callConvToCallSig?, callConvToCallSigAux, arm64LocToRegLoc?] at hSig
        subst hSig
        refine ⟨rfl, ?_⟩
        rw [LinkPlacement.resolveTarget_sym_zero]
        exact AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 4) (nArgs := 3) (nRets := 1)
          (stackNeed := freeStackNeed) (Nat.le_refl _)
          (fun rb => by dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl)
          (fun rb rb' => by dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl)
          (abiCallOk_bupd_pre (dealloc_no_refund_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 freeStackNeed hdealloc))
      · -- sym 6: VecDeque::grow (1 -> 0)
        dsimp only [addEpochEnvCtx] at hCall
        rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, p, rfl⟩ | ⟨h, _⟩
        all_goals try (cases h)
        simp only [spqrChainAddEpoch_ccTable, spqrChainAddEpoch_ccEntries, List.find?,
          Option.map] at hCc
        cases hCc
        dsimp only [calleeStack] at hSig
        simp [callConvToCallSig?, callConvToCallSigAux, arm64LocToRegLoc?] at hSig
        subst hSig
        refine ⟨rfl, ?_⟩
        rw [LinkPlacement.resolveTarget_sym_zero]
        exact AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 5) (nArgs := 1) (nRets := 0)
          (stackNeed := 144 + allocStackNeed + reallocStackNeed) (Nat.le_refl _)
          (fun rb => by dsimp only [aapcs64GprVals, vecDequeChainEpochGrowSpec]; exact Entails.rfl)
          (fun rb rb' => by dsimp only [aapcs64GprVals, vecDequeChainEpochGrowSpec]; exact Entails.rfl)
          (vec_deque_chain_epoch_grow_sym_ok m p.1 p.2.1 ch.links p.2.2.1 p.2.2.2
            allocStackNeed reallocStackNeed hpl hctx hshim halloc hrealloc hmemcpy hmemmove)
      · -- sym 13: never appears as Op.call
        rcases hHasOp with ⟨b, hb, argVars, hop⟩
        have hb' := List.all_eq_true.mp hno_call13 b hb
        have hop' := List.all_eq_true.mp hb' (.call 13 4 argVars) hop
        cases hop'
    · intro ab desc calleeCc sig spec _ hHasTail hMem hCc hSig hCall
      dsimp only [addEpochLiveHints] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hHasTail with ⟨b, hb, _, ht⟩
        have hb' := List.all_eq_true.mp htail_only13 b hb; rw [ht] at hb'; cases hb'
      · rcases hHasTail with ⟨b, hb, _, ht⟩
        have hb' := List.all_eq_true.mp htail_only13 b hb; rw [ht] at hb'; cases hb'
      · rcases hHasTail with ⟨b, hb, _, ht⟩
        have hb' := List.all_eq_true.mp htail_only13 b hb; rw [ht] at hb'; cases hb'
      · rcases hHasTail with ⟨b, hb, _, ht⟩
        have hb' := List.all_eq_true.mp htail_only13 b hb; rw [ht] at hb'; cases hb'
      · rcases hHasTail with ⟨b, hb, _, ht⟩
        have hb' := List.all_eq_true.mp htail_only13 b hb; rw [ht] at hb'; cases hb'
      · -- sym 13: tail call to rust_dealloc
        dsimp only [addEpochEnvCtx] at hCall
        rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, p, rfl⟩
        all_goals try (cases h)
        simp only [spqrChainAddEpoch_ccTable, spqrChainAddEpoch_ccEntries, List.find?,
          Option.map] at hCc
        cases hCc
        dsimp only [calleeStack] at hSig
        simp [callConvToCallSig?, callConvToCallSigAux, arm64LocToRegLoc?] at hSig
        subst hSig
        refine ⟨deallocV4Spec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2, ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
        · intro args
          dsimp only [V4CallSpec.withTailAlloca]
          exact Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))
        · rw [LinkPlacement.resolveTarget_sym_zero]
          exact AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 4) (nArgs := 3) (nRets := 1)
            (stackNeed := freeStackNeed) (Nat.le_refl _)
            (fun rb => by dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl)
            (fun rb rb' => by dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl)
            (abiCallOk_bupd_pre (dealloc_no_refund_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 freeStackNeed hdealloc))
    · intro ab desc _ hd
      dsimp only [addEpochLiveHints, spqrChainAddEpoch_hints] at hd
      simp only [List.mem_singleton] at hd
      subst hd
      simp only [addEpochEnvCtx, addEpochSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        BitVec.add_zero]
      rfl
    · intro ab desc _ hd
      dsimp only [addEpochLiveHints] at hd
      simp only [List.mem_singleton] at hd
      subst hd
      simp only [addEpochEnvCtx, addEpochSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      exact (by rw [BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] :
        pl.atomAddr chainAddEpochInfoAtom.id + 0#64 + BitVec.ofInt 64 0 = pl.atomAddr chainAddEpochInfoAtom.id).symm
  refine AtomSep.AbiCallOk.congr_ctx (pers_dup ctx).symm (AtomSep.AbiCallOk.absorb_pers_ctx ?_)
  refine LibsignalBinary.Proofs.Common.V4ShallowCompat.abiCallOk_of_v4_tpidrWithTailAlloca
    (post := fun rb _ =>
      (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch es
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed).post rb rb)
    (by dsimp only [AtomSep.AbiSpec.withPersCtx, chainAddEpochSpec, addEpochLiveHints, spqrChainAddEpoch_hints, mcs]; omega)
    (fun rb => by
      dsimp only [AtomSep.AbiSpec.withPersCtx, chainAddEpochSpec]
      have htp : m.Heap physAvail slotsAvail ⊢ ∃ₛ tp : BitVec 64, AtomSep.tpidrOwn .discarded tp ∗ m.Heap physAvail slotsAvail := by
        refine Entails.trans (m.split_errno physAvail slotsAvail) ?_
        refine Entails.trans (sepConj_mono_left _ VerifiedLibraries.Mallocng.V5Helpers.errnoOwn_dup_tpidr) ?_
        refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) ?_
        refine AtomSep.sepExists_mono fun tp => ?_
        refine Entails.trans (by sep_perm : _ ⊢ AtomSep.tpidrOwn .discarded tp ∗ (VerifiedLibraries.MuslRust.ErrnoOwn ∗ m.HeapCore physAvail slotsAvail)) ?_
        exact sepConj_mono_right _ (m.join_errno physAvail slotsAvail)
      refine Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ htp)))) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ tp : BitVec 64, AtomSep.tpidrOwn .discarded tp ∗ m.Heap physAvail slotsAvail) ∗
        (ctx ∗ ⌜rb.x0 = selfPtr ∧ rb.x1 = esPtr ∧ ch.currentEpoch ≠ 0xffffffffffffffff#64 ∧
          es.epoch = ch.currentEpoch + 1#64 ∧ ch.nextRoot.length < 2 ^ 60 ∧
          es.secret.length < 2 ^ 60 ∧ 112 * rawVecGrowOneCap ch.links.length ≤ MAX_MALLOC_REQ ∧
          chainAddEpochPhysCost ch.links.length ≤ physAvail ∧
          chainAddEpochSlotsCost ch.links.length ≤ slotsAvail⌝ ∗
         ChainOwn m.Block selfPtr .full ch ∗ EpochSecretOwn m.Block esPtr .full es)) ?_
      refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) ?_
      exact AtomSep.sepExists_mono fun tp => by sep_perm)
    (fun rb rb' _ => by dsimp only [AtomSep.AbiSpec.withPersCtx, chainAddEpochSpec]; exact Entails.rfl)
    hLowerL1 ?_
  intro tp rb ab _
  set post : SepProp :=
    (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch es
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed).post rb rb
  dsimp only [AtomSep.AbiSpec.withPersCtx, chainAddEpochSpec, readCallConvArgs,
    spqrChainAddEpoch_cc, List.map, Arm64Loc.readMachineRegs]
  have hro_info : ctx ⊢ RODataAtomLoaded chainAddEpochInfoAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro_f0 : ctx ⊢ RODataAtomLoaded cst16Offf0Atom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro2 := rodata_extract_2 chainAddEpochInfoAtom cst16Offf0Atom hro_info hro_f0
  rw [chainAddEpochInfoAtom_bytes, cst16Offf0Atom_bytes128, ← hpl.alias_cst16_110_f0] at hro2
  have hAllocaEq : allocaRes addEpochLiveL1.allocas ab =
      (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96) := by
    change (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96 ∗ emp) = _
    sep_perm
  rw [hAllocaEq]
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hro2)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜rb.x0 = selfPtr ∧ rb.x1 = esPtr ∧ ch.currentEpoch ≠ 0xffffffffffffffff#64 ∧
      es.epoch = ch.currentEpoch + 1#64 ∧ ch.nextRoot.length < 2 ^ 60 ∧
      es.secret.length < 2 ^ 60 ∧ 112 * rawVecGrowOneCap ch.links.length ≤ MAX_MALLOC_REQ ∧
      chainAddEpochPhysCost ch.links.length ≤ physAvail ∧
      chainAddEpochSlotsCost ch.links.length ≤ slotsAvail⌝ ∗
    ⌜(pl.atomAddr chainAddEpochInfoAtom.id).toNat + chainAddEpochInfoAtom.size ≤ 2 ^ 48 ∧
      (pl.atomAddr cst16Off110Atom.id).toNat + cst16Offf0Atom.size ≤ 2 ^ 48⌝ ∗
    ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
    ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗
    ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded (leBytes128 0x0000000000000048_0000000000000020#128) ∗
    ChainOwn m.Block selfPtr .full ch ∗
    EpochSecretOwn m.Block esPtr .full es ∗
    m.Heap physAvail slotsAvail ∗
    ptsToUninit (ab 0) 96) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hno_ovf, hes_ep, hnr_len60, hes_len60, hgrow_max, hpa_all, hsa_all⟩ => ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hinfo_bnd48, hf0_bnd48⟩ => ?_
  refine AtomSep.pure_sepConj_elim_left fun hAb96 => ?_
  have hArgsEq : [Val.int W.w64 (rb.readGpr 0#5), Val.int W.w64 (rb.readGpr 1#5)] =
      [Val.int W.w64 selfPtr, Val.int W.w64 esPtr] :=
    congrArg₂ (fun a b => [Val.int W.w64 a, Val.int W.w64 b]) hx0 hx1
  refine Eq.ndrec (motive := fun xs => _ ⊢ wpFnTerm arm64V4Arch .erased
    (addEpochEnvCtx F m.Heap m.Block pl ch es ab) { tlsBase := tp } addEpochLiveL1 ab
    (fun _ => |==> ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96) ∗ post))
    (fun _ => |==> post) (fun out _ => onExit out) xs) ?_ hArgsEq.symm
  -- Unpack `ChainOwn` and `EpochSecretOwn` with named witnesses and `spqrByteVec_body_eq`
  refine Entails.trans (by sep_perm : _ ⊢
    ChainOwn m.Block selfPtr .full ch ∗ EpochSecretOwn m.Block esPtr .full es ∗
    (ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗
      ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded (leBytes128 0x0000000000000048_0000000000000020#128) ∗
      m.Heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 96)) ?_
  refine unpack_chain_es m.Block selfPtr esPtr ch es _ _
    fun padChain capNR ptrNR capES ptrES hself_bnd hpadChain hnr_hdr_bnd hnr_le hcapNR63
        hptrNR_ne hptrNR_bnd hes_bnd hes_le hcapES63 hptrES_ne hptrES_bnd => ?_
  -- Block 0: load `ch.currentEpoch`, check `+1` overflow (false by `hno_ovf`) -> Block 1
  prog_enter
  prog_steps_block
  prog_branch_false
  -- Block 1: load `es.epoch`, check `es.epoch ≠ ch.currentEpoch + 1` (false by `hes_ep`) -> Block 2
  prog_enter
  prog_steps_block
  prog_branch_false
  -- Block 2: zero `ab 0` [0..96) as 6×16B, then call hkdf
  let genr8r := spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  obtain ⟨hgen_split, hgen_01, hgen_23, hgen_45⟩ := split_bytes96_as_u128x6 hgen_len
  have hgen_pts6 : ptsTo (ab 0) .full genr8r =
      (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
       ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16)) ∗
       ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE genr8r 32)) ∗
       ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE genr8r 48)) ∗
       ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE genr8r 64)) ∗
       ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE genr8r 80))) := by
    conv_lhs =>
      rw [hgen_split]; simp only [List.append_assoc]
      rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
        ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]; rfl
  let pa1 := physAvail - mallocPhysCost 32; let sa1 := slotsAvail - mallocSlotsCost 32
  let pa2 := pa1 - mallocPhysCost 72; let sa2 := sa1 - mallocSlotsCost 72
  let pa3 := pa2 - mallocPhysCost 32; let sa3 := sa2 - mallocSlotsCost 32
  let pa4 := pa3 - mallocPhysCost 72; let sa4 := sa3 - mallocSlotsCost 72
  let pa5 := pa4 - mallocPhysCost 32; let sa5 := sa4 - mallocSlotsCost 32
  prog_alloca_split (ab 0) into [16, 16, 16, 16, 16, 16]
  prog_enter
  prog_steps_block
  -- Call 1: hkdf_to_slice
  refine step_hkdf (F := F) (heap := m.Heap) (pl := pl) (ch := ch) (es := es)
    (pa := physAvail) (sa := slotsAvail) (saltPtr := ptrNR) (ikmPtr := ptrES) (outPtr := ab 0)
    (Or.inl ⟨rfl, rfl, ⟨physAvail, slotsAvail, ptrNR, ptrES, ab 0⟩, rfl⟩)
    rfl hnr_len60 hes_len60 (by omega) (by omega) hinfo_bnd48 hAb96
    (Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
        ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
        ptsTo (ab 0 + 32#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
        ptsTo (ab 0 + 48#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
        ptsTo (ab 0 + 64#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) ∗
        ptsTo (ab 0 + 80#64) .full (Val.encodeLE MemW.w128 (Val.v128 0#128))) ∗
      m.Heap physAvail slotsAvail ∗ ptsTo ptrNR .full ch.nextRoot ∗
      ptsTo ptrES .full es.secret ∗
      ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗ _)
      (sepConj_mono_left _ (uninit_of_u128x6 (ab 0) _ _ _ _ _ _
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
    fun _rvHk => ?_
  change (m.Heap physAvail slotsAvail ∗ ptsTo ptrNR .full ch.nextRoot ∗ ptsTo ptrES .full es.secret ∗
    ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗
    ptsTo (ab 0) .full genr8r ∗ _) ⊢ _
  rw [hgen_pts6]
  prog_steps_block
  -- Call 2: rust_no_alloc_shim
  refine step_shim (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_
  prog_steps_block
  -- Call 3: rust_alloc(32, 1) -> pRoot
  refine step_alloc (pa := physAvail) (sa := slotsAvail) (req := 32) (align := 1)
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ⟨physAvail, slotsAvail⟩, rfl⟩)))
    rfl (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide,
      by dsimp only [chainAddEpochPhysCost] at hpa_all; omega,
      by dsimp only [chainAddEpochSlotsCost] at hsa_all; omega⟩
    (by sep_perm)
    fun pRoot hpRoot_ne _ _ hpRoot_bnd => ?_
  prog_steps_block
  prog_branch_false
  -- Block 3: copy genr8r[0..32) -> pRoot, then branch capNR == 0 -> Block 5 else Block 4
  prog_enter
  prog_steps_block
  have hpRoot_full :
      (ptsTo pRoot .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
        ptsTo (pRoot + 16#64) .full (Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE genr8r 16)))) =
      ptsTo pRoot .full (genr8r.take 32) := by
    change (ptsTo pRoot .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
      ptsTo (pRoot + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16))) = _
    rw [← hgen_01, ptsTo_append (by simp), AtomSep.Pure.leBytes128_length]
  have hcur_ep : ch.currentEpoch + 1#64 = es.epoch := hes_ep.symm
  rw [hcur_ep]
  let genCells : SepProp :=
    ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
    ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16)) ∗
    ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE genr8r 32)) ∗
    ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE genr8r 48)) ∗
    ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE genr8r 64)) ∗
    ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE genr8r 80))
  have hB5 :
      (ptsTo pRoot .full (genr8r.take 32) ∗ m.Block pRoot 32 ∗
        m.Heap pa1 sa1 ∗ genCells ∗
        VecDequeChainEpochOwn m.Block selfPtr .full ch.links ∗
        ptsToU64 (selfPtr + 0x20#64) .full (BitVec.ofNat 64 capNR) ∗
        ptsToU64 (selfPtr + 0x28#64) .full ptrNR ∗
        ptsToU64 (selfPtr + 0x30#64) .full (BitVec.ofNat 64 ch.nextRoot.length) ∗
        ptsToU64 (selfPtr + 0x38#64) .full es.epoch ∗
        ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (selfPtr + 0x54#64) .full padChain ∗
        ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗
        ptsToU64 (esPtr + 8#64) .full ptrES ∗
        ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
        ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length ∗
        ptsToU64 (esPtr + 0x18#64) .full es.epoch ∗
        ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded
          (leBytes128 0x0000000000000048_0000000000000020#128)) ⊢
      wpBlockTerm arm64V4Arch .erased (addEpochEnvCtx F m.Heap m.Block pl ch es ab) { tlsBase := tp }
        addEpochLiveL1 ab
        (fun _ => |==> ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
          ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
          ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16) ∗ post))
        (fun _ => |==> post) (fun out _ => onExit out) 5
        [Val.int W.w64 esPtr, Val.int W.w64 pRoot, Val.int W.w64 ptrES, Val.int W.w64 selfPtr] := by
    prog_enter
    prog_steps_block
    -- Call 2: shim
    refine step_shim (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_
    prog_steps_block
    -- Call 3: alloc(72, 1) -> pPrevS
    refine step_alloc (pa := pa1) (sa := sa1) (req := 72) (align := 1)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ⟨pa1, sa1⟩, rfl⟩)))
      rfl (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide,
        by dsimp only [pa1, chainAddEpochPhysCost] at hpa_all ⊢; omega,
        by dsimp only [sa1, chainAddEpochSlotsCost] at hsa_all ⊢; omega⟩
      (by sep_perm)
      fun pPrevS hpPrevS_ne _ _ hpPrevS_bnd => ?_
    prog_steps_block
    prog_branch_false
    -- Block 6: shim + alloc(32, 1) -> pNextS
    prog_enter
    prog_steps_block
    refine step_shim (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_
    prog_steps_block
    refine step_alloc (pa := pa2) (sa := sa2) (req := 32) (align := 1)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ⟨pa2, sa2⟩, rfl⟩)))
      rfl (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide,
        by dsimp only [pa2, pa1, chainAddEpochPhysCost] at hpa_all ⊢; omega,
        by dsimp only [sa2, sa1, chainAddEpochSlotsCost] at hsa_all ⊢; omega⟩
      (by sep_perm)
      fun pNextS hpNextS_ne _ _ hpNextS_bnd => ?_
    prog_steps_block
    prog_branch_false
    -- Block 7: copy send slice -> pNextS, alloc(72) -> pPrevR, Block 8: alloc(32) -> pNextR, Block 9: copy recv slice -> pNextR
    let newLink : ChainEpoch :=
      { send := Chain.cedForDirection genr8r ch.dir
        recv := Chain.cedForDirection genr8r ch.dir.switch }
    have hB10 := fun pPrevR pNextR hpPrevR_ne hpPrevR_bnd hpNextR_ne hpNextR_bnd cap1 hcap1_gt =>
      chain_add_epoch_b10 F m selfPtr esPtr ch es physAvail slotsAvail hkdfStackNeed allocStackNeed
        reallocStackNeed freeStackNeed tp rb ab padChain capES ptrES pRoot pPrevS pNextS pPrevR pNextR
        cap1 hno_ovf hes_ep hAb96 hself_bnd hpadChain hnr_hdr_bnd hes_le hcapES63 hptrES_ne
        hpRoot_ne hpRoot_bnd hpPrevS_ne hpPrevS_bnd hpNextS_ne hpNextS_bnd
        hpPrevR_ne hpPrevR_bnd hpNextR_ne hpNextR_bnd hcap1_gt
    prog_enter
    prog_steps_block
    have hdir0 : (!((0#32 : BitVec 32) == 0#32)) = false := by decide
    have hdir1 : (!((1#32 : BitVec 32) == 0#32)) = true := by decide
    cases hdir : ch.dir <;> (
      dsimp only [genCells]
      simp only [Direction.toI32, hdir0, hdir1, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      refine step_shim (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_
      prog_steps_block
      refine step_alloc (pa := pa3) (sa := sa3) (req := 72) (align := 1)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ⟨pa3, sa3⟩, rfl⟩)))
        rfl (by decide) (by decide)
        ⟨by decide, by decide, by decide, by decide,
          by dsimp only [pa3, pa2, pa1, chainAddEpochPhysCost] at hpa_all ⊢; omega,
          by dsimp only [sa3, sa2, sa1, chainAddEpochSlotsCost] at hsa_all ⊢; omega⟩
        (by sep_perm)
        fun pPrevR hpPrevR_ne _ _ hpPrevR_bnd => ?_
      prog_steps_block
      prog_branch_false
      -- Block 8: shim + alloc(32, 1) -> pNextR
      prog_enter
      prog_steps_block
      refine step_shim (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_
      prog_steps_block
      refine step_alloc (pa := pa4) (sa := sa4) (req := 32) (align := 1)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ⟨pa4, sa4⟩, rfl⟩)))
        rfl (by decide) (by decide)
        ⟨by decide, by decide, by decide, by decide,
          by dsimp only [pa4, pa3, pa2, pa1, chainAddEpochPhysCost] at hpa_all ⊢; omega,
          by dsimp only [sa4, sa3, sa2, sa1, chainAddEpochSlotsCost] at hsa_all ⊢; omega⟩
        (by sep_perm)
        fun pNextR hpNextR_ne _ _ hpNextR_bnd => ?_
      prog_steps_block
      prog_branch_false
      -- Block 9: unpack VecDequeChainEpochOwn, copy recv slice -> pNextR, branch on len == cap0
      rw [vecDequeChainEpochOwn_eq_exists_cap]
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ cap0, VecDequeChainEpochWithCapOwn m.Block selfPtr .full cap0 ch.links) ∗ _) ?_
      refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun cap0 => ?_)
      dsimp only [VecDequeChainEpochWithCapOwn]
      refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun head0 => ?_)
      refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun buf0 => ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜selfPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ ch.links.length ≤ cap0 ∧ cap0 * 112 < 2 ^ 63 ∧
          (cap0 = 0 → head0 = 0) ∧ (0 < cap0 → head0 < cap0) ∧
          buf0 ≠ 0#64 ∧ buf0.toNat % 8 = 0 ∧ buf0.toNat + cap0 * 112 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine AtomSep.pure_sepConj_elim_left fun ⟨hhdr0_bnd, hle0, hcap0_63, hhd0_z, hhd0_lt, hbuf0_ne, hbuf0_al, hbuf0_bnd⟩ => ?_
      have hpack_vd0 := pack_vecDequeWithCap m.Block selfPtr buf0 cap0 head0 ch.links
        hhdr0_bnd hle0 hcap0_63 hhd0_z hhd0_lt hbuf0_ne hbuf0_al hbuf0_bnd
      simp only [↓reduceIte] at hpack_vd0
      prog_enter
      prog_steps_block
      have hpNextS_eq :
          (ptsTo pNextS .full (leBytes128 (word128OfBytesLE genr8r (if ch.dir = .a2b then 32 else 64))) ∗
            ptsTo (pNextS + 16#64) .full (leBytes128 (word128OfBytesLE genr8r (if ch.dir = .a2b then 48 else 80)))) =
          ptsTo pNextS .full newLink.send.next := by
        dsimp only [newLink, Chain.cedForDirection, ChainEpochDirection.new]
        simp only [hdir, reduceCtorEq, ↓reduceIte]
        first
        | rw [← hgen_23, ptsTo_append (by simp), AtomSep.Pure.leBytes128_length]
        | rw [← hgen_45, ptsTo_append (by simp), AtomSep.Pure.leBytes128_length]
      have hpNextR_eq :
          (ptsTo pNextR .full (leBytes128 (word128OfBytesLE genr8r (if ch.dir = .a2b then 64 else 32))) ∗
            ptsTo (pNextR + 16#64) .full (Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE genr8r (if ch.dir = .a2b then 80 else 48))))) =
          ptsTo pNextR .full newLink.recv.next := by
        dsimp only [newLink, Direction.switch, Chain.cedForDirection, ChainEpochDirection.new]
        simp only [hdir, reduceCtorEq, ↓reduceIte]
        change (ptsTo pNextR .full _ ∗ ptsTo (pNextR + 16#64) .full (leBytes128 _)) = _
        first
        | rw [← hgen_45, ptsTo_append (by simp), AtomSep.Pure.leBytes128_length]
        | rw [← hgen_23, ptsTo_append (by simp), AtomSep.Pure.leBytes128_length]
      simp only [hdir, reduceCtorEq, ↓reduceIte] at hpNextS_eq hpNextR_eq
      simp only [↓reduceIte]
      have hpa5_ge : physAvail - chainAddEpochPhysCost ch.links.length ≤ pa5 - vecDequeGrowPhysCost ch.links.length := by
        dsimp only [pa5, pa4, pa3, pa2, pa1, chainAddEpochPhysCost]; omega
      have hsa5_ge : slotsAvail - chainAddEpochSlotsCost ch.links.length ≤ sa5 - vecDequeGrowSlotsCost ch.links.length := by
        dsimp only [sa5, sa4, sa3, sa2, sa1, chainAddEpochSlotsCost]; omega
      have hsub_eq : ∀ a b : BitVec 64, (a - b == 0#64) = (a == b) := fun a b => by
        by_cases h : a = b
        · subst h; simp
        · have hne : a - b ≠ 0#64 := fun hs => by
            have h' := congrArg (· + b) hs
            rw [BitVec.sub_add_cancel, BitVec.zero_add] at h'
            exact h h'
          simp [beq_false_of_ne h, beq_false_of_ne hne]
      rw [hsub_eq]
      by_cases heq_cap : (BitVec.ofNat 64 ch.links.length == BitVec.ofNat 64 cap0) = true <;>
        simp only [heq_cap, ↓reduceIte]
      · -- Block 13: ch.links.length == cap0 -> call grow!
        have hlen_eq : ch.links.length = cap0 := by
          have hsub : BitVec.ofNat 64 ch.links.length = BitVec.ofNat 64 cap0 := beq_iff_eq.mp heq_cap
          have ht := congrArg BitVec.toNat hsub
          simp only [BitVec.toNat_ofNat] at ht; omega
        refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hpack_vd0)) ?_
        prog_enter
        prog_steps_block
        refine step_grow (heap := m.Heap) (block := m.Block) (links := ch.links) (hdrPtr := selfPtr)
          (cap0 := cap0) (pa := pa5) (sa := sa5)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ⟨selfPtr, cap0, pa5, sa5⟩, rfl⟩)))))
          rfl (by rw [← hlen_eq]; exact hgrow_max)
          (by dsimp only [pa5, pa4, pa3, pa2, pa1, chainAddEpochPhysCost] at hpa_all ⊢; rw [← hlen_eq]; omega)
          (by dsimp only [sa5, sa4, sa3, sa2, sa1, chainAddEpochSlotsCost] at hsa_all ⊢; rw [← hlen_eq]; omega)
          (by dsimp only [pa5, sa5]; sep_perm) ?_
        dsimp only [VecDequeChainEpochWithCapOwn]
        refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun headG => ?_)
        refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (AtomSep.sepExists_elim fun bufG => ?_)
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜selfPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ ch.links.length ≤ rawVecGrowOneCap cap0 ∧
            rawVecGrowOneCap cap0 * 112 < 2 ^ 63 ∧
            (rawVecGrowOneCap cap0 = 0 → headG = 0) ∧ (0 < rawVecGrowOneCap cap0 → headG < rawVecGrowOneCap cap0) ∧
            bufG ≠ 0#64 ∧ bufG.toNat % 8 = 0 ∧ bufG.toNat + rawVecGrowOneCap cap0 * 112 ≤ 2 ^ 64⌝ ∗ _) ?_
        refine AtomSep.pure_sepConj_elim_left fun ⟨hhdrG_bnd, hleG, hcapG_63, hhdG_z, hhdG_lt, hbufG_ne, hbufG_al, hbufG_bnd⟩ => ?_
        have hpack_vdG := pack_vecDequeWithCap m.Block selfPtr bufG (rawVecGrowOneCap cap0) headG ch.links
          hhdrG_bnd hleG hcapG_63 hhdG_z hhdG_lt hbufG_ne hbufG_al hbufG_bnd
        simp only [↓reduceIte] at hpack_vdG ⊢
        prog_steps_block
        have hgt_grow : ch.links.length < rawVecGrowOneCap cap0 := by
          rw [← hlen_eq]; dsimp only [rawVecGrowOneCap]; simp only [Nat.max_def]; split <;> omega
        have hgrow_eq : vecDequeGrowPhysCost cap0 = vecDequeGrowPhysCost ch.links.length ∧
            vecDequeGrowSlotsCost cap0 = vecDequeGrowSlotsCost ch.links.length := by
          rw [hlen_eq]; exact ⟨rfl, rfl⟩
        have hhm := m.Heap_mono (hgrow_eq.1 ▸ hpa5_ge) (hgrow_eq.2 ▸ hsa5_ge)
        refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hpack_vdG)) ?_
        refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hhm)) ?_
        refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ (Entails.of_eq hpNextS_eq))) ?_
        refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ (Entails.of_eq hpNextR_eq))) ?_
        have hB10' := hB10 pPrevR pNextR hpPrevR_ne hpPrevR_bnd hpNextR_ne hpNextR_bnd (rawVecGrowOneCap cap0) hgt_grow
        dsimp only [newLink, addEpochGenCells] at hB10' ⊢
        simp only [hdir, Direction.toI32] at hB10' ⊢
        exact Entails.trans (by sep_cancel) hB10'
      · -- Direct to Block 10: ch.links.length < cap0
        have hlt_cap : ch.links.length < cap0 := by
          by_contra hge
          have heq : ch.links.length = cap0 := by omega
          exact heq_cap (by simp [heq])
        have hhm := m.Heap_mono (by omega : physAvail - chainAddEpochPhysCost ch.links.length ≤ pa5)
          (by omega : slotsAvail - chainAddEpochSlotsCost ch.links.length ≤ sa5)
        refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hpack_vd0)) ?_
        refine Entails.trans (Entails.trans (by dsimp only [pa5, sa5]; sep_perm) (sepConj_mono_left _ hhm)) ?_
        refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ (Entails.of_eq hpNextS_eq))) ?_
        refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ (Entails.of_eq hpNextR_eq))) ?_
        have hB10' := hB10 pPrevR pNextR hpPrevR_ne hpPrevR_bnd hpNextR_ne hpNextR_bnd cap0 hlt_cap
        dsimp only [newLink, addEpochGenCells] at hB10' ⊢
        simp only [hdir, Direction.toI32] at hB10' ⊢
        exact Entails.trans (by sep_cancel) hB10')
  split_ifs with hcapNR0
  · have hcapNR_z : capNR = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcapNR0)
    have hnr_nil : ch.nextRoot = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hvt0 : (ptsTo ptrNR .full ch.nextRoot ∗ VecTail m.Block capNR ptrNR ch.nextRoot.length) = emp := by
      rw [hcapNR_z, hnr_nil]; dsimp only [VecTail]; simp [AtomSep.ptsTo_nil]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo pRoot .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
        ptsTo (pRoot + 16#64) .full (Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE genr8r 16)))) ∗
      (ptsTo ptrNR .full ch.nextRoot ∗ VecTail m.Block capNR ptrNR ch.nextRoot.length) ∗ _) ?_
    rw [hpRoot_full, hvt0]
    exact Entails.trans (by dsimp only [genCells, pa1, sa1]; sep_cancel) hB5
  · have hcapNR_ne : capNR ≠ 0 := fun hz => by subst hz; simp at hcapNR0
    prog_enter
    prog_steps_block
    refine step_dealloc (heap := m.Heap) (block := m.Block) (ptr := ptrNR) (req := capNR) (pa := pa1) (sa := sa1)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ⟨ptrNR, capNR, pa1, sa1⟩, rfl⟩))))
      rfl hptrNR_ne
      (Entails.trans (by sep_perm : _ ⊢
        (ptsTo ptrNR .full ch.nextRoot ∗ VecTail m.Block capNR ptrNR ch.nextRoot.length) ∗
        m.Heap pa1 sa1 ∗ _)
        (sepConj_mono_left _ (uninit_of_vec_full m.Block ptrNR hnr_le (by omega) hcapNR_ne)))
      fun _rvD0 => ?_
    apply ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased
    apply ProofLib.Arm64.V4.wpTerm_br_erased
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo pRoot .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
        ptsTo (pRoot + 16#64) .full (Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE genr8r 16)))) ∗ _) ?_
    rw [hpRoot_full]
    exact Entails.trans (by dsimp only [genCells]; sep_cancel) hB5

end ChainAddEpochProof

end LibsignalBinary.Proofs.Spqr.ChainAddEpoch
