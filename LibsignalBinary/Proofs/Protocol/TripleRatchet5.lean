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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `OutgoingTripleRatchet::from_session_state` Byte Lemmas & Error Seams (`Protocol.TripleRatchet5`, `P118`)

Proves the byte-assembly normalization lemmas, post-take `PublicKey::try_from` error-exit seam,
post-`remote_identity_key` `.ok none` error seam, and `OtrSpillStack` layout for `P118`
(`OutgoingTripleRatchet::from_session_state`, `0x263f50`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet5

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsToUninit_add ptsTo_append sepConj_assoc)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (InvalidSessionReason)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord isSpeCopyTag
  ProtoSessionData SessionStructureOwn OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq SimdCsEq simdCsEq_v8_15
  simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (dropGlueSpeCopySpec_frameX16
  dropGlueSpeCopySpec_frameX30 drop_glue_spe_copy_le27_atom_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (RemoteIkExactResultOwn OtrSavedStack
  reaches_forget_ptsTo_merge otr_err_dealloc_50c)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off120AtomId)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeCopySpec_frameX16 dropGlueSpeCopySpec_frameX30

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n
      (by bv_omega) (by decide) ?_ (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

/-! ## 1. Byte-Shuffling & Clamping Normalization Lemmas -/

local macro "bv8_eq" : tactic => `(tactic| (
  (try dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    h | h | h | h | h | h | h | h <;> (
      subst h
      clear hi
      repeat (first
        | rw [BitVec.getLsbD_append]
        | simp [-BitVec.getLsbD_eq_getElem,
            BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
            BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
            BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
            BitVec.getLsbD_setWidth]))))

theorem list_len14_expand {bs : List (BitVec 8)} (h : bs.length = 14) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6,
    _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, rfl⟩

theorem le32_zext8 (b : BitVec 8) :
    leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = [b, 0#8, 0#8, 0#8] := by
  dsimp only [leBytes32]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))

theorem le32_zext16_w16 (b0 b1 : BitVec 8) (rest : List (BitVec 8)) :
    leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word16OfBytesLE (b0 :: b1 :: rest) 0))) =
      [b0, b1, 0#8, 0#8] := by
  dsimp only [leBytes32, word16OfBytesLE, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))

theorem le64_zext8 (b : BitVec 8) :
    leBytes64 (BitVec.zeroExtend 64 b) = [b, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
  dsimp only [leBytes64]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

theorem le64_zext16_w16 (b0 b1 : BitVec 8) (rest : List (BitVec 8)) :
    leBytes64 (BitVec.zeroExtend 64 (word16OfBytesLE (b0 :: b1 :: rest) 0)) =
      [b0, b1, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
  dsimp only [leBytes64, word16OfBytesLE, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

theorem le64_zext32_w32 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) :
    leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0)) =
      [b0, b1, b2, b3, 0#8, 0#8, 0#8, 0#8] := by
  dsimp only [leBytes64, word32OfBytesLE, word16OfBytesLE, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

theorem le32_trunc32_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    leBytes32 (BitVec.truncate 32 (word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0)) =
      [b0, b1, b2, b3] := by
  dsimp only [leBytes32, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))

theorem le16_lsr32_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    leBytes16 (BitVec.truncate 16
      ((word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) >>> 32)) =
      [b4, b5] := by
  dsimp only [leBytes16, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)

theorem trunc8_lsr32_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    BitVec.truncate 8
      ((word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) >>> 32) = b4 := by
  dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  bv8_eq

theorem trunc8_lsr48_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    BitVec.truncate 8
      ((word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) >>> 48) = b6 := by
  dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  bv8_eq

theorem le16_lsr40_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    leBytes16 (BitVec.truncate 16
      ((word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) >>> 40)) =
      [b5, b6] := by
  dsimp only [leBytes16, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)

theorem trunc8_lsr16_lsr40_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32
        ((word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) >>> 40) >>> 16)) =
      b7 := by
  dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  bv8_eq

theorem clamp_lo_w32 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) &&& 0xfffffff8#32)) =
      b &&& 0xf8#8 := by
  revert b; decide

theorem trunc8_w32 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0)) = b0 := by
  bv8_eq

theorem le32_clamp_hi (b : BitVec 8) :
    leBytes32 (BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&&
              ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
            BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1))))) =
      [(b &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] := by
  revert b; decide

theorem pack_lk0_6 (lk0 lk1 lk2 lk3 lk4 lk5 lk6 : BitVec 8) :
    leBytes64 (word64OfBytesLE [lk0, lk1, lk2, lk3, 0#8, 0#8, 0#8, 0#8] 0 |||
      (BitVec.zeroExtend 64 (word32OfBytesLE [lk4, lk5, 0#8, 0#8] 0 |||
        (word32OfBytesLE [lk6, 0#8, 0#8, 0#8] 0 <<< 16)) <<< 32)) =
      [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] := by
  dsimp only [leBytes64, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

theorem pack_lk7_14 (lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14 : BitVec 8) :
    leBytes64 ((word64OfBytesLE [lk7, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] 0 |||
        (word64OfBytesLE [lk8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] 0 <<< 8)) |||
      ((word64OfBytesLE [lk9, lk10, lk11, lk12, 0#8, 0#8, 0#8, 0#8] 0 <<< 16) |||
        (word64OfBytesLE [lk13, lk14, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] 0 <<< 48))) =
      [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] := by
  dsimp only [leBytes64, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

/-! ## 2. Post-Take `PublicKey::try_from` Error Tail (`+0x4dc .. +0x508 -> +0x50c`) -/

set_option maxHeartbeats 400000 in
/-- Post-take `PublicKey::try_from` error exit `+0x4dc .. +0x508` -> `otr_err_dealloc_50c`. -/
theorem otr_try_local_err_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (tag pqCap : Nat) (pqBuf : BitVec 64) (pqBs mid24 : List (BitVec 8))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (htag : tag ≤ 27 ∧ isSpeCopyTag tag = true) (hmid24 : mid24.length = 24)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : 384 + max 32 m.freeStackNeed ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (e_9 : rb.x9 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x4dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsToUninit (rb0.sp - 384#64) 112 ∗
        ptsTo (rb0.sp - 384#64 + 0x70#64) .full
          (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
        ptsToUninit (rb0.sp - 384#64 + 0x80#64) 104 ∗
        ptsToUninit (rb0.sp - 384#64 + 0xe8#64) 16 ∗
        ptsTo (rb0.sp - 384#64 + 0xf8#64) .full mid24 ∗
        ptsToUninit (rb0.sp - 384#64 + 0x110#64) 16 ∗
        OtrSavedStack (rb0.sp - 384#64) rb0 ∗
        ptsToUninit rb0.x8 200 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full
            (.error (.invalidSessionStructure .missingSenderChain)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  obtain ⟨htag_le, htag_copy⟩ := htag
  have hv4ec := hpl.no_veneers otrFromSessionStateAtom.id 0x4ec
  have hr : rb =
      { rb with
        sp := rb0.sp - 384#64
        x29 := rb0.sp - 384#64 + 0x120#64
        x19 := rb0.x8
        x9 := speTagBaseWord + BitVec.ofNat 64 tag } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_9 ⊢; rw [e_sp, e_29, e_19, e_9]
  rw [hr]
  have hsplit16 : ptsToUninit (rb0.sp - 384#64 + 0x110#64) 16 =
      (ptsToUninit (rb0.sp - 384#64 + 0x110#64) 8 ∗
        ptsToUninit (rb0.sp - 384#64 + 0x118#64) 8) := by
    rw [ptsToUninit_add (addr := rb0.sp - 384#64 + 0x110#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsplit200 : ptsToUninit rb0.x8 200 =
      (ptsToUninit rb0.x8 16 ∗ ptsToUninit (rb0.x8 + 0x10#64) 40 ∗
        ptsToUninit (rb0.x8 + 0x38#64) 144) := by
    rw [ptsToUninit_add (addr := rb0.x8) (m := 16) (n := 184) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 16#64) (m := 40) (n := 144) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit16, hsplit200]
  refine reaches_mat_uninit (rb0.sp - 384#64 + 0x110#64) 8 (by sep_frame; exact Entails.rfl)
    fun tail8 htail8 => ?_
  sym_steps to 0x4ec
  have hsub38 : rb0.sp - 384#64 + 0x120#64 - 0x38#64 = rb0.sp - 384#64 + 0xe8#64 := by bv_omega
  rw [hsub38]
  let w8 := rb.x8 ||| (rb.x10 &&& 255#64)
  have hjoin40 :
      (ptsTo (rb0.sp - 384#64 + 0xe8#64) .full
          (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w8) ∗
        ptsTo (rb0.sp - 384#64 + 0xf8#64) .full mid24 ∗
        ptsTo (rb0.sp - 384#64 + 0x110#64) .full tail8) =
      (ptsToU64 (rb0.sp - 384#64 + 0xe8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsTo (rb0.sp - 384#64 + 0xf0#64) .full (leBytes64 w8 ++ (mid24 ++ tail8))) := by
    have hpair : ptsTo (rb0.sp - 384#64 + 0xe8#64) .full
        (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w8) =
        (ptsToU64 (rb0.sp - 384#64 + 0xe8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
          ptsToU64 (rb0.sp - 384#64 + 0xf0#64) .full w8) := by
      have hp := (ptsToU64_pair_eq (rb0.sp - 384#64 + 0xe8#64)
        (speTagBaseWord + BitVec.ofNat 64 tag) w8).symm
      rwa [show (rb0.sp - 384#64 + 0xe8#64) + 8#64 = rb0.sp - 384#64 + 0xf0#64 by bv_omega] at hp
    have h2 : (ptsTo (rb0.sp - 384#64 + 0xf8#64) .full mid24 ∗
        ptsTo (rb0.sp - 384#64 + 0x110#64) .full tail8) =
        ptsTo (rb0.sp - 384#64 + 0xf8#64) .full (mid24 ++ tail8) := by
      have hp := (ptsTo_append (addr := rb0.sp - 384#64 + 0xf8#64) (dq := .full)
        (bs1 := mid24) (bs2 := tail8) (by simp [hmid24, htail8])).symm
      rwa [show mid24.length = 24 from hmid24,
        show (rb0.sp - 384#64 + 0xf8#64) + 24#64 = rb0.sp - 384#64 + 0x110#64 by bv_omega] at hp
    have h1 : (ptsToU64 (rb0.sp - 384#64 + 0xf0#64) .full w8 ∗
        ptsTo (rb0.sp - 384#64 + 0xf8#64) .full (mid24 ++ tail8)) =
        ptsTo (rb0.sp - 384#64 + 0xf0#64) .full (leBytes64 w8 ++ (mid24 ++ tail8)) := by
      dsimp only [ptsToU64]
      have hp := (ptsTo_append (addr := rb0.sp - 384#64 + 0xf0#64) (dq := .full)
        (bs1 := leBytes64 w8) (bs2 := mid24 ++ tail8) (by simp [hmid24, htail8])).symm
      rwa [show (leBytes64 w8).length = 8 by simp,
        show (rb0.sp - 384#64 + 0xf0#64) + 8#64 = rb0.sp - 384#64 + 0xf8#64 by bv_omega] at hp
    rw [hpair, sepConj_assoc, h2, h1]
  sep_rw [Entails.of_eq hjoin40]
  have hbnd48 : (rb0.sp - 384#64 + 0xe8#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hpl40 : (leBytes64 w8 ++ (mid24 ++ tail8)).length = 40 := by simp [hmid24, htail8]
  sym_bind_regs rPre
  have hsPre : SimdCsEq rb0 rPre := simdCsEq_v8_15 hsimd
  sym_call (drop_glue_spe_copy_le27_atom_ok (rb0.sp - 384#64 + 0xe8#64) tag
    (leBytes64 w8 ++ (mid24 ++ tail8)) hdrop)
  have hcs_dr := ‹CalleeSavedPreserved _ _›
  have hsimd1 := simdCsEq_step hsPre hcs_dr
  sym_steps to 0x500
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst120
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps to 0x50c
  forget_ptsTo_merge (rb0.x8 + 0x10#64) (rb0.x8 + 0x20#64) 16 24
  refine reaches_merge_uninit (rb0.sp - 384#64 + 0xe8#64) 48 8 (by decide)
    (by rw [show (rb0.sp - 384#64 + 0xe8#64) + BitVec.ofNat 64 48 = rb0.sp - 384#64 + 0x118#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 384#64 + 0x80#64) 104 56 (by decide)
    (by rw [show (rb0.sp - 384#64 + 0x80#64) + BitVec.ofNat 64 104 = rb0.sp - 384#64 + 0xe8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  forget_ptsTo_merge (rb0.sp - 384#64 + 0x70#64) (rb0.sp - 384#64 + 0x80#64) 16 160
  refine reaches_merge_uninit (rb0.sp - 384#64) 112 176 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rEnd
  exact Reaches.mono_pre (by sep_frame)
    (otr_err_dealloc_50c m sdAfter .missingSenderChain pqCap pqBuf pqBs
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 rEnd
      hpl hcode hrt hm hsret200 hpqLe hpq63 hpqNe hsp_al hsp_bound (by omega)
      rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd1))

/-! ## 3. Post-`remote_identity_key` `.ok none` Seam & `OtrSpillStack` -/

theorem join_ptsTo_u8_u8_tail (p : BitVec 64) (b0 b1 : BitVec 8)
    (tail : List (BitVec 8)) (hb : p.toNat + (tail.length + 2) ≤ 2 ^ 64) :
    (ptsToU8 p .full b0 ∗ ptsToU8 (p + 1#64) .full b1 ∗ ptsTo (p + 2#64) .full tail) =
      ptsTo p .full (b0 :: b1 :: tail) := by
  dsimp only [ptsToU8]
  have h1 : (ptsTo (p + 1#64) .full [b1] ∗ ptsTo (p + 2#64) .full tail) =
      ptsTo (p + 1#64) .full (b1 :: tail) := by
    have hp := (ptsTo_append (addr := p + 1#64) (dq := .full)
      (bs1 := [b1]) (bs2 := tail) (by simp; bv_omega)).symm
    rwa [show ([b1] : List (BitVec 8)).length = 1 from rfl,
      show (p + 1#64) + 1#64 = p + 2#64 by bv_omega] at hp
  have h0 : (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full (b1 :: tail)) =
      ptsTo p .full (b0 :: b1 :: tail) := by
    have hp := (ptsTo_append (addr := p) (dq := .full)
      (bs1 := [b0]) (bs2 := b1 :: tail) (by simp; omega)).symm
    rwa [show ([b0] : List (BitVec 8)).length = 1 from rfl] at hp
  rw [h1, h0]

private theorem reaches_add_ws_len {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P R : SepProp} {off : Nat} {val bs : List (BitVec 8)} {n : Nat}
    {post : BitVec 64 → SepProp}
    (_hperm : P ⊢ ptsTo addr .full (Carbon.Pure.writeSlice bs off val) ∗ R)
    (hlen : bs.length = n) (hbnd : off + val.length ≤ n)
    (hk : (Carbon.Pure.writeSlice bs off val).length = n → Reaches onExit pc P post) :
    Reaches onExit pc P post :=
  hk (by rw [Carbon.Pure.writeSlice_length (by omega)]; exact hlen)

set_option maxHeartbeats 400000 in
/-- Post-`remote_identity_key` `.ok none` error seam `+0x2d8 .. +0x320 -> +0x520 .. +0x558 -> +0x508`. -/
theorem otr_remote_none_2d8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData) (r : InvalidSessionReason)
    (pqCap : Nat) (pqBuf : BitVec 64) (pqBs : List (BitVec 8))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : 384 + m.freeStackNeed ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x2d8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsToUninit (rb0.sp - 384#64) 112 ∗
        ptsTo (rb0.sp - 384#64 + 0x70#64) .full
          (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
        ptsToUninit (rb0.sp - 384#64 + 0x80#64) 104 ∗
        RemoteIkExactResultOwn pl (rb0.sp - 384#64 + 0xe8#64) .full (.ok none) ∗
        OtrSavedStack (rb0.sp - 384#64) rb0 ∗
        ptsToUninit rb0.x8 200 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (.error (.invalidSessionStructure r)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  have hr : rb = { rb with sp := rb0.sp - 384#64, x29 := rb0.sp - 384#64 + 0x120#64, x19 := rb0.x8 } := by
    cases rb; dsimp only at e_sp e_29 e_19 ⊢; rw [e_sp, e_29, e_19]
  rw [hr]
  dsimp only [RemoteIkExactResultOwn]
  sym_open_inv as ⟨pad54, hb56, hpad54⟩
  have hjoin56 := join_ptsTo_u8_u8_tail (rb0.sp - 384#64 + 0xe8#64) 0#8 0#8 pad54
    (by omega)
  have h56_0 : (0#8 :: 0#8 :: pad54).length = 56 := by simp [hpad54]
  sep_rw [Entails.of_eq hjoin56]
  have hsplit200 : ptsToUninit rb0.x8 200 =
      (ptsToUninit rb0.x8 16 ∗ ptsToUninit (rb0.x8 + 0x10#64) 40 ∗
        ptsToUninit (rb0.x8 + 0x38#64) 144) := by
    rw [ptsToUninit_add (addr := rb0.x8) (m := 16) (n := 184) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 16#64) (m := 40) (n := 144) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit200]
  sym_steps to 0x308
  refine reaches_add_ws_len (addr := rb0.sp - 384#64 + 0xe8#64)
    (by sep_frame; exact Entails.rfl) h56_0 (by simp) fun h56_1 => ?_
  sym_steps to 0x320
  refine reaches_add_ws_len (addr := rb0.sp - 384#64 + 0xe8#64)
    (by sep_frame; exact Entails.rfl) h56_1 (by simp) fun h56_2 => ?_
  sym_branch htbz
  sym_steps to 0x550
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst120
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps to 0x50c
  -- Collapse sret [0x10 .. 0x38) (40 B: 0x10(4), 0x14(2), 0x16(8), 0x1e(8), 0x26(18 uninit))
  forget_ptsTo_merge (rb0.x8 + 0x1e#64) (rb0.x8 + 0x26#64) 8 18
  forget_ptsTo_merge (rb0.x8 + 0x16#64) (rb0.x8 + 0x1e#64) 8 26
  forget_ptsTo_merge (rb0.x8 + 0x14#64) (rb0.x8 + 0x16#64) 2 34
  forget_ptsTo_merge (rb0.x8 + 0x10#64) (rb0.x8 + 0x14#64) 4 36
  -- Collapse stack [sp + 0x80 .. sp + 0x120) (160 B)
  refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64) 56 (by sep_frame; exact Entails.rfl)
    h56_2 ?_
  refine reaches_merge_uninit (rb0.sp - 384#64 + 0xd6#64) 18 56 (by decide)
    (by rw [show (rb0.sp - 384#64 + 0xd6#64) + BitVec.ofNat 64 18 = rb0.sp - 384#64 + 0xe8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  forget_ptsTo_merge (rb0.sp - 384#64 + 0xd4#64) (rb0.sp - 384#64 + 0xd6#64) 2 74
  forget_ptsTo_merge (rb0.sp - 384#64 + 0xd0#64) (rb0.sp - 384#64 + 0xd4#64) 4 76
  refine reaches_merge_uninit (rb0.sp - 384#64 + 0xca#64) 6 80 (by decide)
    (by rw [show (rb0.sp - 384#64 + 0xca#64) + BitVec.ofNat 64 6 = rb0.sp - 384#64 + 0xd0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  forget_ptsTo_merge (rb0.sp - 384#64 + 0xc8#64) (rb0.sp - 384#64 + 0xca#64) 2 86
  forget_ptsTo_merge (rb0.sp - 384#64 + 0xc0#64) (rb0.sp - 384#64 + 0xc8#64) 8 88
  refine reaches_merge_uninit (rb0.sp - 384#64 + 0xbc#64) 4 96 (by decide)
    (by rw [show (rb0.sp - 384#64 + 0xbc#64) + BitVec.ofNat 64 4 = rb0.sp - 384#64 + 0xc0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  forget_ptsTo_merge (rb0.sp - 384#64 + 0xb8#64) (rb0.sp - 384#64 + 0xbc#64) 4 100
  refine reaches_merge_uninit (rb0.sp - 384#64 + 0xb6#64) 2 104 (by decide)
    (by rw [show (rb0.sp - 384#64 + 0xb6#64) + BitVec.ofNat 64 2 = rb0.sp - 384#64 + 0xb8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  forget_ptsTo_merge (rb0.sp - 384#64 + 0xb4#64) (rb0.sp - 384#64 + 0xb6#64) 2 106
  forget_ptsTo_merge (rb0.sp - 384#64 + 0xb0#64) (rb0.sp - 384#64 + 0xb4#64) 4 108
  refine reaches_merge_uninit (rb0.sp - 384#64 + 0x80#64) 48 112 (by decide)
    (by rw [show (rb0.sp - 384#64 + 0x80#64) + BitVec.ofNat 64 48 = rb0.sp - 384#64 + 0xb0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  forget_ptsTo_merge (rb0.sp - 384#64 + 0x70#64) (rb0.sp - 384#64 + 0x80#64) 16 160
  refine reaches_merge_uninit (rb0.sp - 384#64) 112 176 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rEnd
  exact Reaches.mono_pre (by sep_frame)
    (otr_err_dealloc_50c m sdAfter r pqCap pqBuf pqBs
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 rEnd
      hpl hcode hrt hm hsret200 hpqLe hpq63 hpqNe hsp_al hsp_bound hstack_req
      rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

/-- Stack spill frame `[sp + 0x00 .. sp + 0xe8)` (`232` B) entering `+0x2d8` in `P118`. -/
@[expose] def OtrSpillStack (sp : BitVec 64) (sr sk lk ck : List (BitVec 8))
    (pqBuf : BitVec 64) (pqLen pqCap : Nat) (ckIdx : BitVec 32)
    (verByte pad9f : BitVec 8) : SepProp :=
  ptsToUninit sp 8 ∗
  ptsTo (sp + 0x08#64) .full ((lk.drop 9 |>.take 4) ++ [0#8, 0#8, 0#8, 0#8]) ∗
  ptsTo (sp + 0x10#64) .full ((lk.drop 13 |>.take 2) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
  ptsTo (sp + 0x18#64) .full ((lk.drop 7 |>.take 1) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
  ptsTo (sp + 0x20#64) .full ((lk.take 4) ++ [0#8, 0#8, 0#8, 0#8]) ∗
  ptsTo (sp + 0x28#64) .full ((lk.drop 4 |>.take 2) ++ [0#8, 0#8]) ∗
  ptsToUninit (sp + 0x2c#64) 4 ∗
  ptsTo (sp + 0x30#64) .full ((lk.drop 6 |>.take 1) ++ [0#8, 0#8, 0#8]) ∗
  ptsToUninit (sp + 0x34#64) 4 ∗
  ptsTo (sp + 0x38#64) .full ((lk.drop 8 |>.take 1) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
  ptsTo (sp + 0x40#64) .full (lk.drop 15 |>.take 8) ∗
  ptsTo (sp + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqLen)) ∗
  ptsTo (sp + 0x50#64) .full (ck.drop 4 |>.take 8) ∗
  ptsToUninit (sp + 0x58#64) 4 ∗
  ptsTo (sp + 0x5c#64) .full (ck.take 4) ∗
  ptsTo (sp + 0x60#64) .full [verByte, 0#8, 0#8, 0#8] ∗
  ptsTo (sp + 0x64#64) .full (leBytes32 ckIdx) ∗
  ptsTo (sp + 0x68#64) .full (ck.drop 15 |>.take 8) ∗
  ptsTo (sp + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
  ptsTo (sp + 0x80#64) .full (sk.drop 1 |>.take 4) ∗
  ptsTo (sp + 0x84#64) .full (sk.drop 5 |>.take 2) ∗
  ptsToUninit (sp + 0x86#64) 2 ∗
  ptsTo (sp + 0x88#64) .full (sr.drop 23 |>.take 8) ∗
  ptsTo (sp + 0x90#64) .full (sr.drop 31 |>.take 1) ∗
  ptsToUninit (sp + 0x91#64) 7 ∗
  ptsTo (sp + 0x98#64) .full ((sr.take 7) ++ [pad9f]) ∗
  ptsTo (sp + 0xa0#64) .full (lk.drop 23 |>.take 8) ∗
  ptsTo (sp + 0xa8#64) .full (lk.drop 31 |>.take 1) ∗
  ptsToUninit (sp + 0xa9#64) 7 ∗
  ptsToUninit (sp + 0xb0#64) 16 ∗
  ptsToUninit (sp + 0xc0#64) 24 ∗
  ptsTo (sp + 0xd8#64) .full (ck.drop 23 |>.take 8) ∗
  ptsTo (sp + 0xe0#64) .full (ck.drop 31 |>.take 1) ∗
  ptsToUninit (sp + 0xe1#64) 7

end LibsignalBinary.Proofs.Protocol.TripleRatchet5
