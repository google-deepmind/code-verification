/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import Lean
meta import ProofLib.Arm64
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# Shared Stack Helpers & Initial Spill Segments (`+0x0044 .. +0x0224`) for `neon::kyber_encapsulate` (`KyberEncapsGlueInit0`)

Provides reusable stack split/merge/demote helpers and proves the straight-line segments `A` and
`B0..B3` (`+0x0044 .. +0x0224`) of `neon::kyber_encapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0

open Arm64 (leBytes32 leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep.Pure (leBytes128_word128OfBytesLE)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp ptsTo ptsTo_append ptsTo_uninit_of_full
  ptsToUninit ptsToUninit_add regsOwn sepConj sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (bind_regs)

/-! ## 1. Reusable Stack Split / Merge / Demote & Byte-Slice Helpers -/

theorem bv64_add_sub (a b c : BitVec 64) : (a + b) - c = a + (b - c) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem uninit_split_at (base : BitVec 64) (off m n : Nat)
    (hbnd : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit (base + BitVec.ofNat 64 off) (m + n) =
      (ptsToUninit (base + BitVec.ofNat 64 off) m ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + m)) n) := by
  rw [ptsToUninit_add hbnd, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptsTo_merge_at {base : BitVec 64} {off : Nat} {dq : Dfrac}
    {bs1 bs2 : List (BitVec 8)} (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 off) dq bs1 ∗
      ptsTo (base + BitVec.ofNat 64 (off + bs1.length)) dq bs2) =
    ptsTo (base + BitVec.ofNat 64 off) dq (bs1 ++ bs2) := by
  have h := (ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := dq)
    (bs1 := bs1) (bs2 := bs2) hbnd).symm
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

theorem ptsTo_byte_merge {base : BitVec 64} {off off2 : Nat}
    {b : BitVec 8} {bs : List (BitVec 8)}
    (hoff2 : off + 1 = off2 := by rfl)
    (hbnd : 1 + bs.length ≤ 2 ^ 64 := by simp) :
    (ptsTo (base + BitVec.ofNat 64 off) .full [b] ∗
      ptsTo (base + BitVec.ofNat 64 off2) .full bs) =
    ptsTo (base + BitVec.ofNat 64 off) .full (b :: bs) := by
  subst hoff2
  exact ptsTo_merge_at (base := base) (off := off) (dq := .full) (bs1 := [b]) (bs2 := bs) hbnd

theorem bupd_step_left {A A' B : SepProp} (h : A ⊢ |==> A') : (A ∗ B) ⊢ |==> (A' ∗ B) :=
  Entails.trans (sepConj_mono_left B h) (AtomSep.bupd_frame_r A' B)

theorem bupd_step_right {A B B' : SepProp} (h : B ⊢ |==> B') : (A ∗ B) ⊢ |==> (A ∗ B') :=
  Entails.trans (sepConj_mono_right A h) (AtomSep.bupd_frame_l A B')

theorem ptsTo_uninit_of_full_len (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hlen : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  rw [← hlen]; exact ptsTo_uninit_of_full addr bs

open Lean Meta Elab Tactic in
meta partial def findAndDemotePtsTo (P addrExpr nExpr : Expr) :
    MetaM (Option (Expr × Expr × Expr × MVarId)) := do
  let pC := P.cleanupAnnotations
  if pC.isAppOfArity ``ptsTo 3 then
    let a := pC.getArg! 0
    let dq := (pC.getArg! 1).cleanupAnnotations
    let bs := pC.getArg! 2
    if dq.isConstOf ``Dfrac.full then
      if ← withReducible (isDefEq a addrExpr) then
        let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
        let lenExpr := mkApp2 (mkConst ``List.length [0]) bv8Ty bs
        let eqTy := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) lenExpr nExpr
        let mLen ← mkFreshExprMVar eqTy
        let pNew := mkApp2 (mkConst ``ptsToUninit) a nExpr
        let prf := mkApp4 (mkConst ``ptsTo_uninit_of_full_len) a bs nExpr mLen
        return some (pNew, prf, bs, mLen.mvarId!)
    return none
  if pC.isAppOfArity ``sepConj 2 then
    let L := pC.getArg! 0
    let R := pC.getArg! 1
    if let some (L', prfL, bs, mLen) ← findAndDemotePtsTo L addrExpr nExpr then
      let pNew := mkApp2 (mkConst ``sepConj) L' R
      let prf := mkApp4 (mkConst ``bupd_step_left) L L' R prfL
      return some (pNew, prf, bs, mLen)
    if let some (R', prfR, bs, mLen) ← findAndDemotePtsTo R addrExpr nExpr then
      let pNew := mkApp2 (mkConst ``sepConj) L R'
      let prf := mkApp4 (mkConst ``bupd_step_right) L R R' prfR
      return some (pNew, prf, bs, mLen)
  return none

open Lean Meta Elab Tactic in
elab "demote_ptsTo" ppSpace addrStx:term:max ppSpace nStx:num
    ppSpace hlenStx:term:max : tactic => do
  let g ← getMainGoal
  let mNextId ← g.withContext do
    let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless ty.isAppOfArity ``Reaches 4 do
      throwError "demote_ptsTo: expected `Reaches` goal"
    let (onExit, pc, P, post) := (ty.getArg! 0, ty.getArg! 1, ty.getArg! 2, ty.getArg! 3)
    let addrExpr ← elabTerm addrStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
    let nExpr := mkNatLit nStx.getNat
    let some (P', prf, _, mLen) ← findAndDemotePtsTo P addrExpr nExpr
      | throwError "demote_ptsTo: no matching `ptsTo {addrExpr} .full _` in precondition"
    let lenPrf ← elabTermEnsuringType hlenStx (some (← mLen.getType))
    mLen.assign lenPrf
    let nextGoalTy := mkApp4 (mkConst ``Reaches) onExit pc P' post
    let mNext ← mkFreshExprSyntheticOpaqueMVar nextGoalTy
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.bupd_left) #[onExit, pc, P, P', post, prf, mNext])
    return mNext.mvarId!
  replaceMainGoal [mNextId]

theorem reaches_demote_ptsTo {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} {n : Nat} {post : BitVec 64 → SepProp}
    (hlen : bs.length = n)
    (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hcont : Reaches onExit pc (ptsToUninit addr n ∗ R) post) :
    Reaches onExit pc P post := by
  refine AtomSep.Reaches.bupd_left (Q := ptsToUninit addr n ∗ R) ?_ hcont
  refine Entails.trans hperm ?_
  rw [← hlen]
  exact Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full addr bs))
    (AtomSep.bupd_frame_r _ R)

theorem keccak_desc_merge (base : BitVec 64) (off : Nat)
    (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 : Nat) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 p0) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (leBytes64 (BitVec.ofNat 64 len0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes64 p1) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 24)) .full (leBytes64 (BitVec.ofNat 64 len1))) =
    ptsTo (base + BitVec.ofNat 64 off) .full (keccakSlicePairBytes p0 len0 p1 len1) := by
  dsimp only [keccakSlicePairBytes]
  have h1 := ptsTo_merge_at (base := base) (off := off + 16) (dq := .full)
    (bs1 := leBytes64 p1) (bs2 := leBytes64 (BitVec.ofNat 64 len1)) (by simp)
  simp only [AtomSep.Pure.leBytes64_length, show off + 16 + 8 = off + 24 by omega] at h1
  have h2 := ptsTo_merge_at (base := base) (off := off + 8) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 len0))
    (bs2 := leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1)) (by simp)
  simp only [AtomSep.Pure.leBytes64_length, show off + 8 + 8 = off + 16 by omega] at h2
  have h3 := ptsTo_merge_at (base := base) (off := off) (dq := .full)
    (bs1 := leBytes64 p0)
    (bs2 := leBytes64 (BitVec.ofNat 64 len0) ++
      (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1))) (by simp)
  simp only [AtomSep.Pure.leBytes64_length] at h3
  rw [h1, h2, h3]
  simp only [List.append_assoc]

@[simp] theorem readSlice1_getD0 (bs : List (BitVec 8)) (k : Nat) :
    (AtomSep.Pure.readSlice bs k 1).getD 0 0#8 = bs.getD k 0#8 := by
  simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD]

@[simp] theorem readSlice1_elem0 (bs : List (BitVec 8)) (k : Nat) :
    (AtomSep.Pure.readSlice bs k 1)[0]?.getD 0#8 = bs.getD k 0#8 := by
  simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD]

theorem zext64_trunc32_eq (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32) = b.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.zeroExtend, BitVec.truncate_eq_setWidth, hi]

theorem zext64_trunc8_eq (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 8) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.zeroExtend, BitVec.truncate_eq_setWidth, hi]

theorem leBytes128_pair_32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 32) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 32) 16) = bs := by
  have hs : AtomSep.Pure.readSlice bs 0 32 = bs := by
    unfold AtomSep.Pure.readSlice; rw [List.drop_zero]; exact List.take_of_length_le (by omega)
  rw [hs, leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      List.drop_zero,
      show (bs.drop 16).take 16 = bs.drop 16 by
        apply List.take_of_length_le; rw [List.length_drop, hlen],
      List.take_append_drop]

theorem leBytes128_slice16_pair_32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) = bs := by
  have hr0 : (AtomSep.Pure.readSlice bs 0 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
  have hr1 : (AtomSep.Pure.readSlice bs 16 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
  rw [leBytes128_word128OfBytesLE (xs := AtomSep.Pure.readSlice bs 0 16) (off := 0) (by omega),
      leBytes128_word128OfBytesLE (xs := AtomSep.Pure.readSlice bs 16 16) (off := 0) (by omega),
      List.drop_zero, List.drop_zero,
      List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  unfold AtomSep.Pure.readSlice
  rw [List.drop_zero,
      show (bs.drop 16).take 16 = bs.drop 16 by
        apply List.take_of_length_le; rw [List.length_drop, hlen],
      List.take_append_drop]

theorem leBytes128_slice16_pair_take32 {bs : List (BitVec 8)} (hlen : bs.length = 64) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) = bs.take 32 := by
  have ht : (bs.take 32).length = 32 := by rw [List.length_take, hlen]; rfl
  have h0 : AtomSep.Pure.readSlice bs 0 16 = AtomSep.Pure.readSlice (bs.take 32) 0 16 := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_zero, List.drop_zero, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32)]
  have h1 : AtomSep.Pure.readSlice bs 16 16 = AtomSep.Pure.readSlice (bs.take 32) 16 16 := by
    unfold AtomSep.Pure.readSlice; rw [List.drop_take, List.take_take, Nat.min_self]
  rw [h0, h1, leBytes128_slice16_pair_32 ht]

theorem leBytes128_slice16_pair_drop32 {bs : List (BitVec 8)} (hlen : bs.length = 64) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 16) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 48 16) 0) = (bs.drop 32).take 32 := by
  have hd : ((bs.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hlen]; rfl
  have h0 : AtomSep.Pure.readSlice bs 32 16 = AtomSep.Pure.readSlice ((bs.drop 32).take 32) 0 16 := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_zero, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32)]
  have h1 : AtomSep.Pure.readSlice bs 48 16 = AtomSep.Pure.readSlice ((bs.drop 32).take 32) 16 16 := by
    unfold AtomSep.Pure.readSlice; rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_self]
  rw [h0, h1, leBytes128_slice16_pair_32 hd]

/-- 4-byte little-endian `u32` representation of `m[idx]` zero-extended to 32 bits. -/
@[expose] def msgByteWord32 (m : List (BitVec 8)) (idx : Nat) : List (BitVec 8) :=
  leBytes32 ((m.getD idx 0#8).zeroExtend 32)

@[simp] theorem msgByteWord32_length (m : List (BitVec 8)) (idx : Nat) :
    (msgByteWord32 m idx).length = 4 := by
  simp [msgByteWord32]

/-- Exact 32-word permutation of `m` spilled at `[spF + 0x10 .. spF + 0x90)` in `kyber_encapsulate`. -/
@[expose] def encMsgSpillIdx : List Nat :=
  [3, 0, 1, 4, 5, 7, 6, 2, 8, 9, 11, 10, 12, 13, 14, 15,
   17, 16, 18, 19, 21, 20, 22, 23, 25, 24, 26, 29, 27, 30, 28, 31]

/-- 128-byte buffer at `[spF + 0x10 .. spF + 0x90)` read by `decompress_1` at `+0x869c`. -/
@[expose] def encMsgSpillBytes (m : List (BitVec 8)) : List (BitVec 8) :=
  (encMsgSpillIdx.map (msgByteWord32 m)).flatten

@[simp] theorem encMsgSpillBytes_length (m : List (BitVec 8)) :
    (encMsgSpillBytes m).length = 128 := by
  simp [encMsgSpillBytes, encMsgSpillIdx, msgByteWord32]

@[expose] def encSpillB0 (m : List (BitVec 8)) : List (BitVec 8) :=
  msgByteWord32 m 3 ++ msgByteWord32 m 0 ++ msgByteWord32 m 1 ++
  msgByteWord32 m 4 ++ msgByteWord32 m 5 ++ msgByteWord32 m 7 ++
  msgByteWord32 m 6 ++ msgByteWord32 m 2

@[expose] def encSpillB1 (m : List (BitVec 8)) : List (BitVec 8) :=
  msgByteWord32 m 8 ++ msgByteWord32 m 9 ++ msgByteWord32 m 11 ++
  msgByteWord32 m 10 ++ msgByteWord32 m 12 ++ msgByteWord32 m 13

@[expose] def encSpillB2 (m : List (BitVec 8)) : List (BitVec 8) :=
  msgByteWord32 m 14 ++ msgByteWord32 m 15 ++ msgByteWord32 m 17 ++
  msgByteWord32 m 16 ++ msgByteWord32 m 18 ++ msgByteWord32 m 19 ++
  msgByteWord32 m 21 ++ msgByteWord32 m 20

@[expose] def encSpillB3 (m : List (BitVec 8)) : List (BitVec 8) :=
  msgByteWord32 m 22 ++ msgByteWord32 m 23 ++ msgByteWord32 m 25 ++
  msgByteWord32 m 24 ++ msgByteWord32 m 26 ++ msgByteWord32 m 29 ++
  msgByteWord32 m 27 ++ msgByteWord32 m 30 ++ msgByteWord32 m 28 ++
  msgByteWord32 m 31

@[expose] def encU8B0 (m : List (BitVec 8)) : List (BitVec 8) :=
  [m.getD 0 0#8, m.getD 1 0#8, m.getD 2 0#8, m.getD 3 0#8,
   m.getD 4 0#8, m.getD 5 0#8, m.getD 6 0#8]

@[expose] def encU8B1 (m : List (BitVec 8)) : List (BitVec 8) :=
  [m.getD 7 0#8, m.getD 8 0#8, m.getD 9 0#8, m.getD 10 0#8,
   m.getD 11 0#8, m.getD 12 0#8, m.getD 13 0#8]

@[expose] def encU8B2 (m : List (BitVec 8)) : List (BitVec 8) :=
  [m.getD 14 0#8, m.getD 15 0#8, m.getD 16 0#8, m.getD 17 0#8,
   m.getD 18 0#8, m.getD 19 0#8, m.getD 20 0#8, m.getD 21 0#8]

@[expose] def encU8B3 (m : List (BitVec 8)) : List (BitVec 8) :=
  [m.getD 22 0#8, m.getD 23 0#8, m.getD 24 0#8, m.getD 25 0#8,
   m.getD 26 0#8, m.getD 27 0#8, m.getD 28 0#8, m.getD 29 0#8,
   m.getD 30 0#8, m.getD 31 0#8]

theorem list32_getD_eq {m : List (BitVec 8)} (hm : m.length = 32) :
    encU8B0 m ++ encU8B1 m ++ encU8B2 m ++ encU8B3 m = m := by
  apply List.ext_getElem
  · simp [encU8B0, encU8B1, encU8B2, encU8B3, hm]
  · intro i h1 h2
    dsimp only [encU8B0, encU8B1, encU8B2, encU8B3, List.cons_append, List.nil_append]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i32
    all_goals first | omega | simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-! ## 2. Sub-Atom Slices (`+0x0044 .. +0x02bc`) -/

@[expose] def segEncInitA  : CodeAtom := subAtom 5010 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0044 0x0064)
@[expose] def segEncInitB0 : CodeAtom := subAtom 5011 (kyber_slice_bytes% kyberEncapsNeonAtom 0x00ac 0x006c)
@[expose] def segEncInitB1 : CodeAtom := subAtom 5012 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0118 0x0048)
@[expose] def segEncInitB2 : CodeAtom := subAtom 5013 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0160 0x0050)
@[expose] def segEncInitB3 : CodeAtom := subAtom 5014 (kyber_slice_bytes% kyberEncapsNeonAtom 0x01b0 0x0074)
@[expose] def segEncInitC  : CodeAtom := subAtom 5015 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0228 0x0054)
@[expose] def segEncInitD  : CodeAtom := subAtom 5016 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0280 0x003c)

theorem segEncInitA_len : segEncInitA.bytes.length = 0x0064 := rfl
theorem segEncInitA_norel : segEncInitA.relocs = [] := rfl
theorem segEncInitA_al : Nat.max segEncInitA.align 4 % 4 = 0 := rfl

theorem segEncInitB0_len : segEncInitB0.bytes.length = 0x006c := rfl
theorem segEncInitB0_norel : segEncInitB0.relocs = [] := rfl
theorem segEncInitB0_al : Nat.max segEncInitB0.align 4 % 4 = 0 := rfl

theorem segEncInitB1_len : segEncInitB1.bytes.length = 0x0048 := rfl
theorem segEncInitB1_norel : segEncInitB1.relocs = [] := rfl
theorem segEncInitB1_al : Nat.max segEncInitB1.align 4 % 4 = 0 := rfl

theorem segEncInitB2_len : segEncInitB2.bytes.length = 0x0050 := rfl
theorem segEncInitB2_norel : segEncInitB2.relocs = [] := rfl
theorem segEncInitB2_al : Nat.max segEncInitB2.align 4 % 4 = 0 := rfl

theorem segEncInitB3_len : segEncInitB3.bytes.length = 0x0074 := rfl
theorem segEncInitB3_norel : segEncInitB3.relocs = [] := rfl
theorem segEncInitB3_al : Nat.max segEncInitB3.align 4 % 4 = 0 := rfl

theorem segEncInitC_len : segEncInitC.bytes.length = 0x0054 := rfl
theorem segEncInitC_norel : segEncInitC.relocs = [] := rfl
theorem segEncInitC_al : Nat.max segEncInitC.align 4 % 4 = 0 := rfl

theorem segEncInitD_len : segEncInitD.bytes.length = 0x003c := rfl
theorem segEncInitD_norel : segEncInitD.relocs = [] := rfl
theorem segEncInitD_al : Nat.max segEncInitD.align 4 % 4 = 0 := rfl

theorem subslice_initA (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncInitA (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0044#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0044) (len := 0x0064)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

theorem subslice_initB0 (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncInitB0 (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x00ac#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x00ac) (len := 0x006c)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

theorem subslice_initB1 (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncInitB1 (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0118#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0118) (len := 0x0048)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

theorem subslice_initB2 (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncInitB2 (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0160#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0160) (len := 0x0050)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

theorem subslice_initB3 (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncInitB3 (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x01b0#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x01b0) (len := 0x0074)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

theorem subslice_initC (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncInitC (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0228#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0228) (len := 0x0054)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

theorem subslice_initD (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncInitD (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0280#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0280) (len := 0x003c)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

/-! ## 3. Segments `A` & `B0..B3` (`+0x0044 .. +0x0224`) -/

theorem step_initA {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF sretPtr pkPtr randPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = pkPtr) (hx2 : rb.x2 = randPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x3250#64 → rb1.x1 = spF + 0x70e0#64 → rb1.x2 = spF + 0xa30#64 →
      rb1.x19 = pkPtr + 0x180#64 → rb1.x20 = pkPtr → rb1.x21 = pkPtr + 0x180#64 →
      rb1.x22 = spF + 0x68c0#64 → rb1.x23 = spF + 0xa30#64 → rb1.x24 = spF + 0x69c8#64 →
      Reaches onExit (pl.atomAddr segEncInitA.id + 0x0064#64)
        (CodeAtomLoaded segEncInitA pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
          ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes randPtr 32 randPtr 32) ∗
          ptsToUninit (spF + 0x70e0#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncInitA.id + 0#64)
      (CodeAtomLoaded segEncInitA pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x08#64) 8 ∗
        ptsToUninit (spF + 0xe8#64) 8 ∗
        uninitSlots spF 0x3250 8 4 ∗
        uninitSlots spF 0x70e0 16 2 ∗ R) post := by
  subst hsp hx0 hx1 hx2
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segEncInitA segEncInitA_len segEncInitA_norel segEncInitA_al to 0x0064
  apply bind_regs; intro rb1 hrb1
  have hdesc := keccak_desc_merge rb.sp 0x3250 rb.x2 32 rb.x2 32
  simp only [Nat.reduceAdd] at hdesc
  demote_ptsTo (rb.sp + 0x70e0#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x70f0#64) 16 (by simp)
  have hm70 : (ptsToUninit (rb.sp + 0x70e0#64) 16 ∗ ptsToUninit (rb.sp + 0x70f0#64) 16) =
      ptsToUninit (rb.sp + 0x70e0#64) 32 :=
    (uninit_split_at rb.sp 0x70e0 16 16).symm
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_rw [hdesc]; sep_rw [hm70]; sep_frame

theorem step_initB0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : List (BitVec 8)} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hm : m.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx22 : rb.x22 = spF + 0x68c0#64) (hx29 : rb.x29 = spF + 0x8120#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = spF + 0x8120#64 →
      rb1.x0 = spF + 0x3250#64 → rb1.x1 = spF + 0x80b0#64 → rb1.x2 = spF + 0xa30#64 →
      rb1.x8 = (m.getD 6 0#8).zeroExtend 64 →
      rb1.x9 = (m.getD 9 0#8).zeroExtend 64 →
      rb1.x10 = (m.getD 8 0#8).zeroExtend 64 →
      rb1.x11 = (m.getD 7 0#8).zeroExtend 64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x22 = spF + 0x68c0#64 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 →
      rb1.simd.v0 = 0#128 →
      Reaches onExit (pl.atomAddr segEncInitB0.id + 0x006c#64)
        (CodeAtomLoaded segEncInitB0 pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x70e0#64) .full m ∗
          ptsTo (spF + 0x10#64) .full (encSpillB0 m) ∗
          ptsTo (spF + 0x9b0#64) .full (encU8B0 m) ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncInitB0.id + 0#64)
      (CodeAtomLoaded segEncInitB0 pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x70e0#64) .full m ∗
        ptsToUninit (spF + 0x10#64) 32 ∗
        uninitSlots spF 0x9b0 1 7 ∗ R) post := by
  subst hsp
  have hsplit32 :
      ptsToUninit (rb.sp + 0x10#64) 32 =
        (ptsToUninit (rb.sp + 0x10#64) 4 ∗ ptsToUninit (rb.sp + 0x14#64) 8 ∗
         ptsToUninit (rb.sp + 0x1c#64) 8 ∗ ptsToUninit (rb.sp + 0x24#64) 8 ∗
         ptsToUninit (rb.sp + 0x2c#64) 4) := by
    rw [uninit_split_at rb.sp 0x10 4 28, uninit_split_at rb.sp 0x14 8 20,
        uninit_split_at rb.sp 0x1c 8 12, uninit_split_at rb.sp 0x24 8 4]
  sep_rw [hsplit32]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segEncInitB0 segEncInitB0_len segEncInitB0_norel segEncInitB0_al to 0x006c
  apply bind_regs; intro rb1 hrb1
  have hm_u32 :
      (ptsTo (rb.sp + 0x10#64) .full (msgByteWord32 m 3) ∗
       ptsTo (rb.sp + 0x14#64) .full (msgByteWord32 m 0 ++ msgByteWord32 m 1) ∗
       ptsTo (rb.sp + 0x1c#64) .full (msgByteWord32 m 4 ++ msgByteWord32 m 5) ∗
       ptsTo (rb.sp + 0x24#64) .full (msgByteWord32 m 7 ++ msgByteWord32 m 6) ∗
       ptsTo (rb.sp + 0x2c#64) .full (msgByteWord32 m 2)) =
      ptsTo (rb.sp + 0x10#64) .full (encSpillB0 m) := by
    dsimp only [encSpillB0]
    have m4 := ptsTo_merge_at (base := rb.sp) (off := 0x24) (dq := .full)
      (bs1 := msgByteWord32 m 7 ++ msgByteWord32 m 6) (bs2 := msgByteWord32 m 2) (by simp)
    have m3 := ptsTo_merge_at (base := rb.sp) (off := 0x1c) (dq := .full)
      (bs1 := msgByteWord32 m 4 ++ msgByteWord32 m 5)
      (bs2 := (msgByteWord32 m 7 ++ msgByteWord32 m 6) ++ msgByteWord32 m 2) (by simp)
    have m2 := ptsTo_merge_at (base := rb.sp) (off := 0x14) (dq := .full)
      (bs1 := msgByteWord32 m 0 ++ msgByteWord32 m 1)
      (bs2 := (msgByteWord32 m 4 ++ msgByteWord32 m 5) ++
        ((msgByteWord32 m 7 ++ msgByteWord32 m 6) ++ msgByteWord32 m 2)) (by simp)
    have m1 := ptsTo_merge_at (base := rb.sp) (off := 0x10) (dq := .full)
      (bs1 := msgByteWord32 m 3)
      (bs2 := (msgByteWord32 m 0 ++ msgByteWord32 m 1) ++
        ((msgByteWord32 m 4 ++ msgByteWord32 m 5) ++
         ((msgByteWord32 m 7 ++ msgByteWord32 m 6) ++ msgByteWord32 m 2))) (by simp)
    simp only [List.length_append, msgByteWord32_length, Nat.reduceAdd] at m4 m3 m2 m1
    rw [m4, m3, m2, m1]
    simp only [List.append_assoc]
  have hm_u8 :
      (ptsTo (rb.sp + 0x9b0#64) .full [m.getD 0 0#8] ∗
       ptsTo (rb.sp + 0x9b1#64) .full [m.getD 1 0#8] ∗
       ptsTo (rb.sp + 0x9b2#64) .full [m.getD 2 0#8] ∗
       ptsTo (rb.sp + 0x9b3#64) .full [m.getD 3 0#8] ∗
       ptsTo (rb.sp + 0x9b4#64) .full [m.getD 4 0#8] ∗
       ptsTo (rb.sp + 0x9b5#64) .full [m.getD 5 0#8] ∗
       ptsTo (rb.sp + 0x9b6#64) .full [m.getD 6 0#8]) =
      ptsTo (rb.sp + 0x9b0#64) .full (encU8B0 m) := by
    rw [ptsTo_byte_merge (base := rb.sp) (off := 0x9b5) (off2 := 0x9b6),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9b4) (off2 := 0x9b5),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9b3) (off2 := 0x9b4),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9b2) (off2 := 0x9b3),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9b1) (off2 := 0x9b2),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9b0) (off2 := 0x9b1)]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; exact hx29)
      (by subst hrb1; rfl)
      (by subst hrb1; rw [hx29, bv64_add_sub]; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; exact ⟨rfl, rfl, rfl, hx22, rfl, rfl⟩)
      (by subst hrb1; rfl))
  simp +zetaDelta only [readSlice1_elem0, zext64_trunc8_eq,
    List.getD_eq_getElem?_getD, msgByteWord32] at hm_u32 hm_u8 ⊢
  sep_rw [hm_u32]; sep_rw [hm_u8]; sep_frame

theorem step_initB1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : List (BitVec 8)} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hm : m.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx22 : rb.x22 = spF + 0x68c0#64)
    (_hx8 : rb.x8 = (m.getD 6 0#8).zeroExtend 64)
    (hx9 : rb.x9 = (m.getD 9 0#8).zeroExtend 64)
    (hx10 : rb.x10 = (m.getD 8 0#8).zeroExtend 64)
    (hx11 : rb.x11 = (m.getD 7 0#8).zeroExtend 64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = rb.x0 → rb1.x1 = rb.x1 → rb1.x2 = rb.x2 →
      rb1.x8 = (m.getD 16 0#8).zeroExtend 64 →
      rb1.x9 = (m.getD 15 0#8).zeroExtend 64 →
      rb1.x10 = (m.getD 14 0#8).zeroExtend 64 →
      rb1.x11 = (m.getD 17 0#8).zeroExtend 64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x22 = spF + 0x68c0#64 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 →
      rb1.simd.v0 = rb.simd.v0 →
      Reaches onExit (pl.atomAddr segEncInitB1.id + 0x0048#64)
        (CodeAtomLoaded segEncInitB1 pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x70e0#64) .full m ∗
          ptsTo (spF + 0x30#64) .full (encSpillB1 m) ∗
          ptsTo (spF + 0x9b7#64) .full (encU8B1 m) ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncInitB1.id + 0#64)
      (CodeAtomLoaded segEncInitB1 pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x70e0#64) .full m ∗
        uninitSlots spF 0x30 8 3 ∗
        uninitSlots spF 0x9b7 1 7 ∗ R) post := by
  subst hsp
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segEncInitB1 segEncInitB1_len segEncInitB1_norel segEncInitB1_al to 0x0048
  apply bind_regs; intro rb1 hrb1
  have hm_u32 :
      (ptsTo (rb.sp + 0x30#64) .full (msgByteWord32 m 8 ++ msgByteWord32 m 9) ∗
       ptsTo (rb.sp + 0x38#64) .full (msgByteWord32 m 11 ++ msgByteWord32 m 10) ∗
       ptsTo (rb.sp + 0x40#64) .full (msgByteWord32 m 12 ++ msgByteWord32 m 13)) =
      ptsTo (rb.sp + 0x30#64) .full (encSpillB1 m) := by
    dsimp only [encSpillB1]
    have m2 := ptsTo_merge_at (base := rb.sp) (off := 0x38) (dq := .full)
      (bs1 := msgByteWord32 m 11 ++ msgByteWord32 m 10)
      (bs2 := msgByteWord32 m 12 ++ msgByteWord32 m 13) (by simp)
    have m1 := ptsTo_merge_at (base := rb.sp) (off := 0x30) (dq := .full)
      (bs1 := msgByteWord32 m 8 ++ msgByteWord32 m 9)
      (bs2 := (msgByteWord32 m 11 ++ msgByteWord32 m 10) ++
        (msgByteWord32 m 12 ++ msgByteWord32 m 13)) (by simp)
    simp only [List.length_append, msgByteWord32_length, Nat.reduceAdd] at m2 m1
    rw [m2, m1]; simp only [List.append_assoc]
  have hm_u8 :
      (ptsTo (rb.sp + 0x9b7#64) .full [m.getD 7 0#8] ∗
       ptsTo (rb.sp + 0x9b8#64) .full [m.getD 8 0#8] ∗
       ptsTo (rb.sp + 0x9b9#64) .full [m.getD 9 0#8] ∗
       ptsTo (rb.sp + 0x9ba#64) .full [m.getD 10 0#8] ∗
       ptsTo (rb.sp + 0x9bb#64) .full [m.getD 11 0#8] ∗
       ptsTo (rb.sp + 0x9bc#64) .full [m.getD 12 0#8] ∗
       ptsTo (rb.sp + 0x9bd#64) .full [m.getD 13 0#8]) =
      ptsTo (rb.sp + 0x9b7#64) .full (encU8B1 m) := by
    rw [ptsTo_byte_merge (base := rb.sp) (off := 0x9bc) (off2 := 0x9bd),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9bb) (off2 := 0x9bc),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9ba) (off2 := 0x9bb),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9b9) (off2 := 0x9ba),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9b8) (off2 := 0x9b9),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9b7) (off2 := 0x9b8)]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; exact ⟨rfl, rfl, rfl, hx22, rfl, rfl⟩)
      (by subst hrb1; rfl))
  simp +zetaDelta only [hx9, hx10, hx11,
    readSlice1_elem0, zext64_trunc32_eq, zext64_trunc8_eq,
    List.getD_eq_getElem?_getD, msgByteWord32] at hm_u32 hm_u8 ⊢
  sep_rw [hm_u32]; sep_rw [hm_u8]; sep_frame

theorem step_initB2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : List (BitVec 8)} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hm : m.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx22 : rb.x22 = spF + 0x68c0#64)
    (hx8 : rb.x8 = (m.getD 16 0#8).zeroExtend 64)
    (hx9 : rb.x9 = (m.getD 15 0#8).zeroExtend 64)
    (hx10 : rb.x10 = (m.getD 14 0#8).zeroExtend 64)
    (hx11 : rb.x11 = (m.getD 17 0#8).zeroExtend 64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = rb.x0 → rb1.x1 = rb.x1 → rb1.x2 = rb.x2 →
      rb1.x8 = (m.getD 24 0#8).zeroExtend 64 →
      rb1.x9 = (m.getD 23 0#8).zeroExtend 64 →
      rb1.x10 = (m.getD 22 0#8).zeroExtend 64 →
      rb1.x11 = (m.getD 25 0#8).zeroExtend 64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x22 = spF + 0x68c0#64 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 →
      rb1.simd.v0 = rb.simd.v0 →
      Reaches onExit (pl.atomAddr segEncInitB2.id + 0x0050#64)
        (CodeAtomLoaded segEncInitB2 pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x70e0#64) .full m ∗
          ptsTo (spF + 0x48#64) .full (encSpillB2 m) ∗
          ptsTo (spF + 0x9be#64) .full (encU8B2 m) ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncInitB2.id + 0#64)
      (CodeAtomLoaded segEncInitB2 pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x70e0#64) .full m ∗
        uninitSlots spF 0x48 8 4 ∗
        uninitSlots spF 0x9be 1 8 ∗ R) post := by
  subst hsp
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segEncInitB2 segEncInitB2_len segEncInitB2_norel segEncInitB2_al to 0x0050
  apply bind_regs; intro rb1 hrb1
  have hm_u32 :
      (ptsTo (rb.sp + 0x48#64) .full (msgByteWord32 m 14 ++ msgByteWord32 m 15) ∗
       ptsTo (rb.sp + 0x50#64) .full (msgByteWord32 m 17 ++ msgByteWord32 m 16) ∗
       ptsTo (rb.sp + 0x58#64) .full (msgByteWord32 m 18 ++ msgByteWord32 m 19) ∗
       ptsTo (rb.sp + 0x60#64) .full (msgByteWord32 m 21 ++ msgByteWord32 m 20)) =
      ptsTo (rb.sp + 0x48#64) .full (encSpillB2 m) := by
    dsimp only [encSpillB2]
    have m3 := ptsTo_merge_at (base := rb.sp) (off := 0x58) (dq := .full)
      (bs1 := msgByteWord32 m 18 ++ msgByteWord32 m 19)
      (bs2 := msgByteWord32 m 21 ++ msgByteWord32 m 20) (by simp)
    have m2 := ptsTo_merge_at (base := rb.sp) (off := 0x50) (dq := .full)
      (bs1 := msgByteWord32 m 17 ++ msgByteWord32 m 16)
      (bs2 := (msgByteWord32 m 18 ++ msgByteWord32 m 19) ++
        (msgByteWord32 m 21 ++ msgByteWord32 m 20)) (by simp)
    have m1 := ptsTo_merge_at (base := rb.sp) (off := 0x48) (dq := .full)
      (bs1 := msgByteWord32 m 14 ++ msgByteWord32 m 15)
      (bs2 := (msgByteWord32 m 17 ++ msgByteWord32 m 16) ++
        ((msgByteWord32 m 18 ++ msgByteWord32 m 19) ++
         (msgByteWord32 m 21 ++ msgByteWord32 m 20))) (by simp)
    simp only [List.length_append, msgByteWord32_length, Nat.reduceAdd] at m3 m2 m1
    rw [m3, m2, m1]
    simp only [List.append_assoc]
  have hm_u8 :
      (ptsTo (rb.sp + 0x9be#64) .full [m.getD 14 0#8] ∗
       ptsTo (rb.sp + 0x9bf#64) .full [m.getD 15 0#8] ∗
       ptsTo (rb.sp + 0x9c0#64) .full [m.getD 16 0#8] ∗
       ptsTo (rb.sp + 0x9c1#64) .full [m.getD 17 0#8] ∗
       ptsTo (rb.sp + 0x9c2#64) .full [m.getD 18 0#8] ∗
       ptsTo (rb.sp + 0x9c3#64) .full [m.getD 19 0#8] ∗
       ptsTo (rb.sp + 0x9c4#64) .full [m.getD 20 0#8] ∗
       ptsTo (rb.sp + 0x9c5#64) .full [m.getD 21 0#8]) =
      ptsTo (rb.sp + 0x9be#64) .full (encU8B2 m) := by
    rw [ptsTo_byte_merge (base := rb.sp) (off := 0x9c4) (off2 := 0x9c5),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9c3) (off2 := 0x9c4),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9c2) (off2 := 0x9c3),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9c1) (off2 := 0x9c2),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9c0) (off2 := 0x9c1),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9bf) (off2 := 0x9c0),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9be) (off2 := 0x9bf)]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; exact ⟨rfl, rfl, rfl, hx22, rfl, rfl⟩)
      (by subst hrb1; rfl))
  simp +zetaDelta only [hx8, hx9, hx10, hx11,
    readSlice1_elem0, zext64_trunc32_eq, zext64_trunc8_eq,
    List.getD_eq_getElem?_getD, msgByteWord32] at hm_u32 hm_u8 ⊢
  sep_rw [hm_u32]; sep_rw [hm_u8]; sep_frame

theorem step_initB3 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m oldDesc : List (BitVec 8)}
    {rb : MachineRegs} {spF pkPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hm : m.length = 32) (holdDesc : oldDesc.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx20 : rb.x20 = pkPtr) (hx22 : rb.x22 = spF + 0x68c0#64) (hx29 : rb.x29 = spF + 0x8120#64)
    (hx8 : rb.x8 = (m.getD 24 0#8).zeroExtend 64)
    (hx9 : rb.x9 = (m.getD 23 0#8).zeroExtend 64)
    (hx10 : rb.x10 = (m.getD 22 0#8).zeroExtend 64)
    (hx11 : rb.x11 = (m.getD 25 0#8).zeroExtend 64)
    (_hv0 : rb.simd.v0 = 0#128)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = spF + 0x8120#64 →
      rb1.x0 = rb.x0 → rb1.x1 = rb.x1 → rb1.x2 = rb.x2 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = pkPtr ∧ rb1.x21 = rb.x21 ∧
      rb1.x22 = spF + 0x68c0#64 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 →
      Reaches onExit (pl.atomAddr segEncInitB3.id + 0x0074#64)
        (CodeAtomLoaded segEncInitB3 pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x70e0#64) .full m ∗
          ptsTo (spF + 0x68#64) .full (encSpillB3 m) ∗
          ptsTo (spF + 0x9c6#64) .full (encU8B3 m) ∗
          ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes pkPtr 1568 pkPtr 1568) ∗
          ptsToUninit (spF + 0x80b0#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncInitB3.id + 0#64)
      (CodeAtomLoaded segEncInitB3 pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x70e0#64) .full m ∗
        ptsToUninit (spF + 0x68#64) 40 ∗
        uninitSlots spF 0x9c6 1 10 ∗
        ptsTo (spF + 0x3250#64) .full oldDesc ∗
        ptsToUninit (spF + 0x80b0#64) 32 ∗ R) post := by
  subst hsp
  demote_ptsTo (rb.sp + 0x3250#64) 32 holdDesc
  have hdesc_split : ptsToUninit (rb.sp + 0x3250#64) 32 = uninitSlots rb.sp 0x3250 8 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x3250 8 4 (by decide)
  have hsplit40 :
      ptsToUninit (rb.sp + 0x68#64) 40 =
        (ptsToUninit (rb.sp + 0x68#64) 8 ∗ ptsToUninit (rb.sp + 0x70#64) 8 ∗
         ptsToUninit (rb.sp + 0x78#64) 4 ∗ ptsToUninit (rb.sp + 0x7c#64) 8 ∗
         ptsToUninit (rb.sp + 0x84#64) 4 ∗ ptsToUninit (rb.sp + 0x88#64) 4 ∗
         ptsToUninit (rb.sp + 0x8c#64) 4) := by
    rw [uninit_split_at rb.sp 0x68 8 32, uninit_split_at rb.sp 0x70 8 24,
        uninit_split_at rb.sp 0x78 4 20, uninit_split_at rb.sp 0x7c 8 12,
        uninit_split_at rb.sp 0x84 4 8, uninit_split_at rb.sp 0x88 4 4]
  have h80b0_to_x29 : rb.sp + 0x80b0#64 = rb.x29 - 112#64 := by
    rw [hx29, bv64_add_sub]; rfl
  have h80b0_from_x29 : (rb.sp + 0x8120#64) - 112#64 = rb.sp + 0x80b0#64 := by
    rw [bv64_add_sub]; rfl
  have h80b0_pre : ptsToUninit (rb.sp + 0x80b0#64) 32 = ptsToUninit (rb.x29 - 112#64) 32 := by
    rw [h80b0_to_x29]
  sep_rw [hdesc_split]; sep_rw [hsplit40]; sep_rw [h80b0_pre]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segEncInitB3 segEncInitB3_len segEncInitB3_norel segEncInitB3_al to 0x0074
  apply bind_regs; intro rb1 hrb1
  simp only [hx29, h80b0_from_x29] at hrb1 ⊢
  demote_ptsTo (rb.sp + 0x80b0#64) 32 (by simp)
  have hdesc := keccak_desc_merge rb.sp 0x3250 pkPtr 1568 pkPtr 1568
  simp only [Nat.reduceAdd] at hdesc
  have hm_u32 :
      (ptsTo (rb.sp + 0x68#64) .full (msgByteWord32 m 22 ++ msgByteWord32 m 23) ∗
       ptsTo (rb.sp + 0x70#64) .full (msgByteWord32 m 25 ++ msgByteWord32 m 24) ∗
       ptsTo (rb.sp + 0x78#64) .full (msgByteWord32 m 26) ∗
       ptsTo (rb.sp + 0x7c#64) .full (msgByteWord32 m 29 ++ msgByteWord32 m 27) ∗
       ptsTo (rb.sp + 0x84#64) .full (msgByteWord32 m 30) ∗
       ptsTo (rb.sp + 0x88#64) .full (msgByteWord32 m 28) ∗
       ptsTo (rb.sp + 0x8c#64) .full (msgByteWord32 m 31)) =
      ptsTo (rb.sp + 0x68#64) .full (encSpillB3 m) := by
    dsimp only [encSpillB3]
    have m6 := ptsTo_merge_at (base := rb.sp) (off := 0x88) (dq := .full)
      (bs1 := msgByteWord32 m 28) (bs2 := msgByteWord32 m 31) (by simp)
    have m5 := ptsTo_merge_at (base := rb.sp) (off := 0x84) (dq := .full)
      (bs1 := msgByteWord32 m 30) (bs2 := msgByteWord32 m 28 ++ msgByteWord32 m 31) (by simp)
    have m4 := ptsTo_merge_at (base := rb.sp) (off := 0x7c) (dq := .full)
      (bs1 := msgByteWord32 m 29 ++ msgByteWord32 m 27)
      (bs2 := msgByteWord32 m 30 ++ (msgByteWord32 m 28 ++ msgByteWord32 m 31)) (by simp)
    have m3 := ptsTo_merge_at (base := rb.sp) (off := 0x78) (dq := .full)
      (bs1 := msgByteWord32 m 26)
      (bs2 := (msgByteWord32 m 29 ++ msgByteWord32 m 27) ++
        (msgByteWord32 m 30 ++ (msgByteWord32 m 28 ++ msgByteWord32 m 31))) (by simp)
    have m2 := ptsTo_merge_at (base := rb.sp) (off := 0x70) (dq := .full)
      (bs1 := msgByteWord32 m 25 ++ msgByteWord32 m 24)
      (bs2 := msgByteWord32 m 26 ++ ((msgByteWord32 m 29 ++ msgByteWord32 m 27) ++
        (msgByteWord32 m 30 ++ (msgByteWord32 m 28 ++ msgByteWord32 m 31)))) (by simp)
    have m1 := ptsTo_merge_at (base := rb.sp) (off := 0x68) (dq := .full)
      (bs1 := msgByteWord32 m 22 ++ msgByteWord32 m 23)
      (bs2 := (msgByteWord32 m 25 ++ msgByteWord32 m 24) ++
        (msgByteWord32 m 26 ++ ((msgByteWord32 m 29 ++ msgByteWord32 m 27) ++
         (msgByteWord32 m 30 ++ (msgByteWord32 m 28 ++ msgByteWord32 m 31))))) (by simp)
    simp only [List.length_append, msgByteWord32_length, Nat.reduceAdd] at m6 m5 m4 m3 m2 m1
    rw [m6, m5, m4, m3, m2, m1]
    simp only [List.append_assoc]
  have hm_u8 :
      (ptsTo (rb.sp + 0x9c6#64) .full [m.getD 22 0#8] ∗
       ptsTo (rb.sp + 0x9c7#64) .full [m.getD 23 0#8] ∗
       ptsTo (rb.sp + 0x9c8#64) .full [m.getD 24 0#8] ∗
       ptsTo (rb.sp + 0x9c9#64) .full [m.getD 25 0#8] ∗
       ptsTo (rb.sp + 0x9ca#64) .full [m.getD 26 0#8] ∗
       ptsTo (rb.sp + 0x9cb#64) .full [m.getD 27 0#8] ∗
       ptsTo (rb.sp + 0x9cc#64) .full [m.getD 28 0#8] ∗
       ptsTo (rb.sp + 0x9cd#64) .full [m.getD 29 0#8] ∗
       ptsTo (rb.sp + 0x9ce#64) .full [m.getD 30 0#8] ∗
       ptsTo (rb.sp + 0x9cf#64) .full [m.getD 31 0#8]) =
      ptsTo (rb.sp + 0x9c6#64) .full (encU8B3 m) := by
    rw [ptsTo_byte_merge (base := rb.sp) (off := 0x9ce) (off2 := 0x9cf),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9cd) (off2 := 0x9ce),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9cc) (off2 := 0x9cd),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9cb) (off2 := 0x9cc),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9ca) (off2 := 0x9cb),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9c9) (off2 := 0x9ca),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9c8) (off2 := 0x9c9),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9c7) (off2 := 0x9c8),
        ptsTo_byte_merge (base := rb.sp) (off := 0x9c6) (off2 := 0x9c7)]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, hx20, rfl, hx22, rfl, rfl⟩))
  simp +zetaDelta only [hx20, hx8, hx9, hx10, hx11,
    readSlice1_elem0, zext64_trunc32_eq, zext64_trunc8_eq,
    List.getD_eq_getElem?_getD, msgByteWord32] at hm_u32 hm_u8 ⊢
  sep_rw [hdesc]; sep_rw [hm_u32]; sep_rw [hm_u8]; sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
