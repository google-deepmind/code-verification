/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `RatchetState::consume_message_key` `take_skipped_key` Dealloc & `sret` Tail (`Protocol.DoubleRatchet2c`)

Proves the matched-key deallocation steps (`+0x6a0 .. +0x718`) and `Ok(.seed k)` `sret`
materialization (`+0x718 .. +0x7ac` -> `+0x7b0`) of `P109` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add sepExists_intro
  emp_sepConj sepConj_assoc
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (MessageKeyGenerator)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo ptsToU64_pair_eq ofNat64_eq_zero_iff
  SimdCsEq simdCsEq_upd simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (MessageKeyGenValOwn)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  ratchetConsumeMessageKeyAtom ConsumeMessageKeyResultOwn
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ConsumeSavedRegs OptVecBlock consume_epilogue_7b0
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Bit-Reassembly & Stack-Slice Helpers -/

private theorem eq64_of_leBytes64 {a b : BitVec 64} (h : leBytes64 a = leBytes64 b) : a = b := by
  have := congrArg (fun bs => word64OfBytesLE bs 0) h
  simpa only [Carbon.word64OfBytesLE_leBytes64] using this

private theorem reassemble_seed_len_bytes (wLen : BitVec 64) :
    let x11 := (wLen <<< 40) >>> 40
    let x23 := wLen >>> 24
    leBytes16 (BitVec.truncate 16 x11) ++
      [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 x11) >>> 16)] ++
      leBytes32 (BitVec.truncate 32 x23) ++ [BitVec.truncate 8 (x23 >>> 32)] = leBytes64 wLen := by
  dsimp only; unfold leBytes64 leBytes32 leBytes16
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    ext i hi
    have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  }

/-- Reassembles `wCap` and `wPtr` from the 3-byte-shifted stack copy in `+0x680..+0x724`. -/
theorem reassemble_seed_cap_ptr (wCap wPtr : BitVec 64) :
    let q16 := leBytes64 wCap ++ leBytes64 wPtr
    let w8_16 := BitVec.truncate 16 (BitVec.zeroExtend 64
      (word16OfBytesLE (Carbon.Pure.readSlice q16 0 2) 0))
    let w9_8 := BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64
        ((Carbon.Pure.readSlice q16 2 1).getD 0 0#8))))
    let x22_64 := word64OfBytesLE (Carbon.Pure.readSlice q16 3 8) 0
    let x23_64 := BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64
        (word32OfBytesLE (Carbon.Pure.readSlice q16 11 4) 0)))
    let x19_64 := BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64
        ((Carbon.Pure.readSlice q16 15 1).getD 0 0#8)))
    let sp11 := leBytes16 w8_16 ++ [w9_8] ++ leBytes64 x22_64
    word64OfBytesLE (Carbon.Pure.readSlice sp11 0 8) 0 = wCap ∧
      ((x22_64 >>> 40) ||| ((x23_64 ||| (x19_64 <<< 32)) <<< 24)) = wPtr := by
  have hbyte : ∀ (a b : BitVec 8), (∀ i (hi : i < 8), a[i] = b[i]) → a = b := fun _ _ h => BitVec.eq_of_getElem_eq h
  have hx22_bs : leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 wCap ++ leBytes64 wPtr) 3 8) 0) =
      leBytes64 ((wCap >>> 24) ||| (wPtr <<< 40)) := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (off := 0) (by simp [Carbon.Pure.readSlice])]
    dsimp only [Carbon.Pure.readSlice]; unfold leBytes64
    simp only [List.drop, List.take, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
      apply hbyte; intro i hi
      have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    }
  have hx22_eq : word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 wCap ++ leBytes64 wPtr) 3 8) 0 =
      (wCap >>> 24) ||| (wPtr <<< 40) := eq64_of_leBytes64 hx22_bs
  have hw8_eq : word16OfBytesLE (Carbon.Pure.readSlice (leBytes64 wCap ++ leBytes64 wPtr) 0 2) 0 = wCap.truncate 16 := by
    have hbs : leBytes16 (word16OfBytesLE (Carbon.Pure.readSlice (leBytes64 wCap ++ leBytes64 wPtr) 0 2) 0) =
        leBytes16 (wCap.truncate 16) := by
      rw [Carbon.Pure.leBytes16_word16OfBytesLE (off := 0) (by simp [Carbon.Pure.readSlice])]
      dsimp only [Carbon.Pure.readSlice]; unfold leBytes64 leBytes16
      simp only [List.drop, List.take, List.cons_append, List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩ <;> {
        apply hbyte; intro i hi
        have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      }
    simpa only [Carbon.word16OfBytesLE_leBytes16] using congrArg (fun bs => word16OfBytesLE bs 0) hbs
  have hx23_eq : word32OfBytesLE (Carbon.Pure.readSlice (leBytes64 wCap ++ leBytes64 wPtr) 11 4) 0 =
      (wPtr >>> 24).truncate 32 := by
    have hbs : leBytes32 (word32OfBytesLE (Carbon.Pure.readSlice (leBytes64 wCap ++ leBytes64 wPtr) 11 4) 0) =
        leBytes32 ((wPtr >>> 24).truncate 32) := by
      rw [Carbon.Pure.leBytes32_word32OfBytesLE (off := 0) (by simp [Carbon.Pure.readSlice])]
      dsimp only [Carbon.Pure.readSlice]; unfold leBytes64 leBytes32
      simp only [List.drop, List.take, List.cons_append, List.nil_append, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> {
        apply hbyte; intro i hi
        have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      }
    simpa only [Carbon.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) hbs
  have hb2 : (Carbon.Pure.readSlice (leBytes64 wCap ++ leBytes64 wPtr) 2 1).getD 0 0#8 = wCap.extractLsb' 16 8 := by
    dsimp only [Carbon.Pure.readSlice]; unfold leBytes64; simp only [List.drop, List.take, List.cons_append, List.getD_cons_zero]
  have hb15 : (Carbon.Pure.readSlice (leBytes64 wCap ++ leBytes64 wPtr) 15 1).getD 0 0#8 = wPtr.extractLsb' 56 8 := by
    dsimp only [Carbon.Pure.readSlice]; unfold leBytes64; simp only [List.drop, List.take, List.cons_append, List.nil_append, List.getD_cons_zero]
  dsimp only; rw [hx22_eq, hw8_eq, hx23_eq, hb2, hb15]
  refine ⟨?_, ?_⟩
  · have hsl : Carbon.Pure.readSlice
        (leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (wCap.truncate 16))) ++
          [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (wCap.extractLsb' 16 8))))] ++
          leBytes64 ((wCap >>> 24) ||| (wPtr <<< 40))) 0 8 = leBytes64 wCap := by
      dsimp only [Carbon.Pure.readSlice]; unfold leBytes64 leBytes16
      simp only [List.drop, List.take, List.cons_append, List.nil_append, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
        apply hbyte; intro i hi
        have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      }
    rw [hsl, Carbon.word64OfBytesLE_leBytes64]
  · have hlo : (((wCap >>> 24) ||| (wPtr <<< 40)) >>> 40) = (wPtr <<< 40) >>> 40 := by
      apply eq64_of_leBytes64; unfold leBytes64; simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
        apply hbyte; intro i hi
        have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      }
    have hz1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 ((wPtr >>> 24).truncate 32))) =
        BitVec.zeroExtend 64 ((wPtr >>> 24).truncate 32) := by bv_omega
    have hz2 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (wPtr.extractLsb' 56 8))) =
        BitVec.zeroExtend 64 ((wPtr >>> 56).truncate 8) := by
      apply eq64_of_leBytes64; unfold leBytes64; simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
        apply hbyte; intro i hi
        have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      }
    have hhi : (BitVec.zeroExtend 64 ((wPtr >>> 24).truncate 32) |||
        (BitVec.zeroExtend 64 ((wPtr >>> 56).truncate 8) <<< 32)) = wPtr >>> 24 := by
      apply eq64_of_leBytes64; unfold leBytes64; simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
        apply hbyte; intro i hi
        have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      }
    rw [hlo, hz1, hz2, hhi]
    apply eq64_of_leBytes64; unfold leBytes64; simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
      apply hbyte; intro i hi
      have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    }

theorem merge_sp_0_2_3 (sp : BitVec 64) (w16 : BitVec 16) (b : BitVec 8) (w64 : BitVec 64)
    (_hbnd : sp.toNat + 11 ≤ 2 ^ 64) :
    (ptsTo sp .full (leBytes16 w16) ∗ ptsTo (sp + 2#64) .full [b] ∗ ptsTo (sp + 3#64) .full (leBytes64 w64)) =
      ptsTo sp .full (leBytes16 w16 ++ [b] ++ leBytes64 w64) := by
  have h1 := ptsTo_append (addr := sp) (dq := .full) (bs1 := leBytes16 w16) (bs2 := [b]) (by simp)
  rw [show (leBytes16 w16).length = 2 by simp] at h1
  have h2 := ptsTo_append (addr := sp) (dq := .full) (bs1 := leBytes16 w16 ++ [b]) (bs2 := leBytes64 w64) (by simp)
  rw [show (leBytes16 w16 ++ [b]).length = 3 by simp] at h2
  rw [← sepConj_assoc, ← h1, ← h2]

private theorem reaches_at_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp} (h : P ⊢ Q) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ Q) :=
  Reaches.mono_pre h (Reaches.refl onExit pc Q)

/-! ## 2. `+0x6a0 .. +0x718`: Optional `cipher_key`, `mac_key`, `iv` Deallocations -/

theorem dealloc_c_6a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs) (spF cBuf : BitVec 64) (cCap pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (_hf_bnd : spF.toNat + 0x180 ≤ 2 ^ 64)
    (hstack : m.freeStackNeed ≤ stackRem) (hc63 : cCap < 2 ^ 63) (hcNe : cBuf ≠ 0#64)
    (hsp : rIn.sp = spF) (hx26 : rIn.x26 = BitVec.ofNat 64 cCap) (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x6a0#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x6b4#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗ ptsToU64 (spF + 0x30#64) .full cBuf ∗
        OptVecBlock m.Block cCap cBuf ∗ m.Heap pa sa)
      (∃ₛ rOut : MachineRegs,
        ⌜rOut.sp = spF ∧ rOut.x29 = rIn.x29 ∧ rOut.x19 = rIn.x19 ∧ rOut.x21 = rIn.x21 ∧
          rOut.x22 = rIn.x22 ∧ rOut.x23 = rIn.x23 ∧ SimdCsEq rb0 rOut⌝ ∗
        regsOwn rOut ∗ StackBelow spF stackRem ∗ ptsToU64 (spF + 0x30#64) .full cBuf ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have hven := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x6b0
  have hsp_in_al : rIn.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  have h30_al : (rIn.sp + 0x30#64).toNat % 8 = 0 := by rw [hsp]; bv_omega
  rw [hsp.symm]
  by_cases hc0 : cCap = 0
  · subst hc0; dsimp only [OptVecBlock, ↓reduceIte]
    sym_branch hcbz
    · sym_bind_regs rEnd
      refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rEnd))
      dsimp only [rEnd]; rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_upd hsimd rfl⟩, emp_sepConj]; sep_frame
    · exfalso; rw [hx26] at hcbz; cases hcbz
  · dsimp only [OptVecBlock]; simp only [hc0, ↓reduceIte]
    sym_branch hcbz
    · exfalso; rw [hx26] at hcbz; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz)
    · sym_steps to 0x6b0
      sym_call (dealloc_no_refund_in_runtime_ctx m cBuf cCap pa sa hpl hrt hm)
      rcases ‹CalleeSavedPreserved _ _› with ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩
      have hsOut : SimdCsEq rb0 rb_ret :=
        ⟨d8.trans hsimd.1, d9.trans hsimd.2.1, d10.trans hsimd.2.2.1, d11.trans hsimd.2.2.2.1,
         d12.trans hsimd.2.2.2.2.1, d13.trans hsimd.2.2.2.2.2.1,
         d14.trans hsimd.2.2.2.2.2.2.1, d15.trans hsimd.2.2.2.2.2.2.2⟩
      sym_bind_regs rEnd
      refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rEnd))
      dsimp only [rEnd]; rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hsOut⟩, emp_sepConj]; sep_frame

theorem dealloc_m_6b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs) (spF mBuf : BitVec 64) (mCap pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (_hf_bnd : spF.toNat + 0x180 ≤ 2 ^ 64)
    (hstack : m.freeStackNeed ≤ stackRem) (hm63 : mCap < 2 ^ 63) (hmNe : mBuf ≠ 0#64)
    (hsp : rIn.sp = spF) (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x6b4#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x6d4#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗
        ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 mCap) ∗ ptsToU64 (spF + 0x38#64) .full mBuf ∗
        OptVecBlock m.Block mCap mBuf ∗ m.Heap pa sa)
      (∃ₛ rOut : MachineRegs,
        ⌜rOut.sp = spF ∧ rOut.x29 = rIn.x29 ∧ rOut.x19 = rIn.x22 >>> 40 ∧ rOut.x21 = rIn.x21 ∧
          rOut.x24 = rIn.x23 ||| (rIn.x19 <<< 32) ∧ rOut.x26 = rIn.x21 <<< 40 ∧ SimdCsEq rb0 rOut⌝ ∗
        regsOwn rOut ∗ StackBelow spF stackRem ∗
        ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 mCap) ∗ ptsToU64 (spF + 0x38#64) .full mBuf ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have hven := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x6d0
  have hsp_in_al : rIn.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  have h60_al : (rIn.sp + 0x60#64).toNat % 8 = 0 := by rw [hsp]; bv_omega
  have h38_al : (rIn.sp + 0x38#64).toNat % 8 = 0 := by rw [hsp]; bv_omega
  rw [hsp.symm]; sym_steps to 0x6c4
  by_cases hm0 : mCap = 0
  · subst hm0; dsimp only [OptVecBlock, ↓reduceIte]; sym_steps to 0x6d4; sym_bind_regs rEnd
    refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rEnd))
    dsimp only [rEnd]; rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_upd hsimd rfl⟩, emp_sepConj]; sep_frame
  · dsimp only [OptVecBlock]; simp only [hm0, ↓reduceIte]
    sym_branch hcbz
    · exfalso; exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz)
    · sym_steps to 0x6d0
      sym_call (dealloc_no_refund_in_runtime_ctx m mBuf mCap pa sa hpl hrt hm)
      rcases ‹CalleeSavedPreserved _ _› with ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩
      have hsOut : SimdCsEq rb0 rb_ret :=
        ⟨d8.trans hsimd.1, d9.trans hsimd.2.1, d10.trans hsimd.2.2.1, d11.trans hsimd.2.2.2.1,
         d12.trans hsimd.2.2.2.2.1, d13.trans hsimd.2.2.2.2.2.1,
         d14.trans hsimd.2.2.2.2.2.2.1, d15.trans hsimd.2.2.2.2.2.2.2⟩
      sym_bind_regs rEnd
      refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rEnd))
      dsimp only [rEnd]; rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hsOut⟩, emp_sepConj]; sep_frame

theorem dealloc_i_6d4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs) (spF sretPtr iBuf : BitVec 64)
    (kCtr : BitVec 32) (iCap pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (_hf_bnd : spF.toNat + 0x180 ≤ 2 ^ 64)
    (hstack : m.freeStackNeed ≤ stackRem) (hi63 : iCap < 2 ^ 63) (hiNe : iBuf ≠ 0#64)
    (hsp : rIn.sp = spF) (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x6d4#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x718#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗
        ptsToU32 (spF + 0x4c#64) .full kCtr ∗
        ptsTo (spF + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 iCap) ++ leBytes64 sretPtr) ∗
        ptsToU64 (spF + 0x40#64) .full iBuf ∗ OptVecBlock m.Block iCap iBuf ∗ m.Heap pa sa)
      (∃ₛ rOut : MachineRegs,
        ⌜rOut.sp = spF ∧ rOut.x29 = rIn.x29 ∧ rOut.x19 = rIn.x19 ∧ rOut.x22 = sretPtr ∧
          rOut.x23 = rIn.x21 >>> 24 ∧ rOut.x24 = rIn.x24 ∧ rOut.x25 = 1#64 ∧ rOut.x26 = rIn.x26 ∧
          rOut.x14.truncate 32 = kCtr ∧ SimdCsEq rb0 rOut⌝ ∗
        regsOwn rOut ∗ StackBelow spF stackRem ∗ ptsToU32 (spF + 0x4c#64) .full kCtr ∗
        ptsTo (spF + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 iCap) ++ leBytes64 sretPtr) ∗
        ptsToU64 (spF + 0x40#64) .full iBuf ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have hven := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x704
  have hsp_in_al : rIn.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  have h4c_al : (rIn.sp + 0x4c#64).toNat % 4 = 0 := by rw [hsp]; bv_omega
  have h50_al : (rIn.sp + 0x50#64).toNat % 8 = 0 := by rw [hsp]; bv_omega
  have h40_al : (rIn.sp + 0x40#64).toNat % 8 = 0 := by rw [hsp]; bv_omega
  have htr_kctr : (BitVec.zeroExtend 64 kCtr).truncate 32 = kCtr := by bv_omega
  rw [hsp.symm]; sym_steps to 0x6e8
  by_cases hi0 : iCap = 0
  · subst hi0; dsimp only [OptVecBlock, ↓reduceIte]; sym_steps to 0x718; sym_bind_regs rEnd
    refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rEnd))
    dsimp only [rEnd]
    rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, htr_kctr, simdCsEq_upd hsimd rfl⟩, emp_sepConj]; sep_frame
  · dsimp only [OptVecBlock]; simp only [hi0, ↓reduceIte]
    sym_branch hcbz
    · exfalso; exact hi0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz)
    · sym_steps to 0x704
      sym_call (dealloc_no_refund_in_runtime_ctx m iBuf iCap pa sa hpl hrt hm)
      rcases ‹CalleeSavedPreserved _ _› with ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩
      have hs1 : SimdCsEq rb0 rb_ret :=
        ⟨d8.trans hsimd.1, d9.trans hsimd.2.1, d10.trans hsimd.2.2.1, d11.trans hsimd.2.2.2.1,
         d12.trans hsimd.2.2.2.2.1, d13.trans hsimd.2.2.2.2.2.1,
         d14.trans hsimd.2.2.2.2.2.2.1, d15.trans hsimd.2.2.2.2.2.2.2⟩
      sym_steps to 0x718; sym_bind_regs rEnd
      refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rEnd))
      have he14 : rEnd.x14.truncate 32 = kCtr := by
        dsimp only [rEnd]
        simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]; bv_omega
      dsimp only [rEnd]
      rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, he14, simdCsEq_upd hs1 rfl⟩, emp_sepConj]; sep_frame

/-! ## 3. `+0x718 .. +0x7ac`: `Ok(.seed k)` `sret` Materialization -/

private theorem sret_split_88 (p : BitVec 64) :
    ptsToUninit p 0x58 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 2 ∗
        ptsToUninit (p + 26#64) 1 ∗ ptsToUninit (p + 27#64) 4 ∗ ptsToUninit (p + 31#64) 1 ∗
        ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 2 ∗ ptsToUninit (p + 42#64) 1 ∗
        ptsToUninit (p + 43#64) 8 ∗ ptsToUninit (p + 51#64) 8 ∗ ptsToUninit (p + 59#64) 8 ∗
        ptsToUninit (p + 67#64) 1 ∗ ptsToUninit (p + 68#64) 4 ∗ ptsToUninit (p + 72#64) 3 ∗
        ptsToUninit (p + 75#64) 8 ∗ ptsToUninit (p + 83#64) 1 ∗ ptsToUninit (p + 84#64) 4) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 80) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 16) (n := 64) (by decide),
      ptsToUninit_add (addr := (p + 8#64) + 16#64) (m := 2) (n := 62) (by decide),
      ptsToUninit_add (addr := ((p + 8#64) + 16#64) + 2#64) (m := 1) (n := 61) (by decide),
      ptsToUninit_add (addr := (((p + 8#64) + 16#64) + 2#64) + 1#64) (m := 4) (n := 57) (by decide),
      ptsToUninit_add (addr := ((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) (m := 1) (n := 56) (by decide),
      ptsToUninit_add (addr := (((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := ((((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) + 8#64) (m := 2) (n := 46) (by decide),
      ptsToUninit_add (addr := (((((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) + 8#64) + 2#64) (m := 1) (n := 45) (by decide),
      ptsToUninit_add (addr := ((((((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) + 8#64) + 2#64) + 1#64) (m := 8) (n := 37) (by decide),
      ptsToUninit_add (addr := (((((((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) + 8#64) + 2#64) + 1#64) + 8#64) (m := 8) (n := 29) (by decide),
      ptsToUninit_add (addr := ((((((((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) + 8#64) + 2#64) + 1#64) + 8#64) + 8#64) (m := 8) (n := 21) (by decide),
      ptsToUninit_add (addr := (((((((((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) + 8#64) + 2#64) + 1#64) + 8#64) + 8#64) + 8#64) (m := 1) (n := 20) (by decide),
      ptsToUninit_add (addr := ((((((((((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) + 8#64) + 2#64) + 1#64) + 8#64) + 8#64) + 8#64) + 1#64) (m := 4) (n := 16) (by decide),
      ptsToUninit_add (addr := (((((((((((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) + 8#64) + 2#64) + 1#64) + 8#64) + 8#64) + 8#64) + 1#64) + 4#64) (m := 3) (n := 13) (by decide),
      ptsToUninit_add (addr := ((((((((((((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) + 8#64) + 2#64) + 1#64) + 8#64) + 8#64) + 8#64) + 1#64) + 4#64) + 3#64) (m := 8) (n := 5) (by decide),
      ptsToUninit_add (addr := (((((((((((((((p + 8#64) + 16#64) + 2#64) + 1#64) + 4#64) + 1#64) + 8#64) + 2#64) + 1#64) + 8#64) + 8#64) + 8#64) + 1#64) + 4#64) + 3#64) + 8#64) (m := 1) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem sret_join_52 (p : BitVec 64) :
    (ptsToUninit (p + 36#64) 4 ∗ ptsToUninit (p + 40#64) 2 ∗ ptsToUninit (p + 42#64) 1 ∗
      ptsToUninit (p + 43#64) 8 ∗ ptsToUninit (p + 51#64) 8 ∗ ptsToUninit (p + 59#64) 8 ∗
      ptsToUninit (p + 67#64) 1 ∗ ptsToUninit (p + 68#64) 7 ∗ ptsToUninit (p + 75#64) 8 ∗
      ptsToUninit (p + 83#64) 1 ∗ ptsToUninit (p + 84#64) 4) =
    ptsToUninit (p + 36#64) 52 := by
  have u1 := ptsToUninit_add (addr := p + 83#64) (m := 1) (n := 4) (by decide)
  have u2 := ptsToUninit_add (addr := p + 75#64) (m := 8) (n := 5) (by decide)
  have u3 := ptsToUninit_add (addr := p + 68#64) (m := 7) (n := 13) (by decide)
  have u4 := ptsToUninit_add (addr := p + 67#64) (m := 1) (n := 20) (by decide)
  have u5 := ptsToUninit_add (addr := p + 59#64) (m := 8) (n := 21) (by decide)
  have u6 := ptsToUninit_add (addr := p + 51#64) (m := 8) (n := 29) (by decide)
  have u7 := ptsToUninit_add (addr := p + 43#64) (m := 8) (n := 37) (by decide)
  have u8 := ptsToUninit_add (addr := p + 42#64) (m := 1) (n := 45) (by decide)
  have u9 := ptsToUninit_add (addr := p + 40#64) (m := 2) (n := 46) (by decide)
  have u10 := ptsToUninit_add (addr := p + 36#64) (m := 4) (n := 48) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  rw [← u1, ← u2, ← u3, ← u4, ← u5, ← u6, ← u7, ← u8, ← u9, ← u10]

private theorem sret_seed_len_merge (sretPtr wLen : BitVec 64)
    (_hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64) :
    (ptsTo (sretPtr + 24#64) .full (leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40))) ∗
      ptsTo (sretPtr + 26#64) .full
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 ((wLen <<< 40) >>> 40)) >>> 16)] ∗
      ptsTo (sretPtr + 27#64) .full (leBytes32 (BitVec.truncate 32 (wLen >>> 24))) ∗
      ptsTo (sretPtr + 31#64) .full [BitVec.truncate 8 ((wLen >>> 24) >>> 32)]) =
    ptsTo (sretPtr + 24#64) .full (leBytes64 wLen) := by
  have a1 := ptsTo_append (addr := sretPtr + 24#64) (dq := .full)
    (bs1 := leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)))
    (bs2 := [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 ((wLen <<< 40) >>> 40)) >>> 16)]) (by simp)
  rw [show (leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40))).length = 2 by simp,
      show (sretPtr + 24#64) + 2#64 = sretPtr + 26#64 by bv_omega] at a1
  have a2 := ptsTo_append (addr := sretPtr + 24#64) (dq := .full)
    (bs1 := leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ++
      [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 ((wLen <<< 40) >>> 40)) >>> 16)])
    (bs2 := leBytes32 (BitVec.truncate 32 (wLen >>> 24))) (by simp)
  rw [show (leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ++
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 ((wLen <<< 40) >>> 40)) >>> 16)]).length = 3 by simp,
      show (sretPtr + 24#64) + 3#64 = sretPtr + 27#64 by bv_omega] at a2
  have a3 := ptsTo_append (addr := sretPtr + 24#64) (dq := .full)
    (bs1 := leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ++
      [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 ((wLen <<< 40) >>> 40)) >>> 16)] ++
      leBytes32 (BitVec.truncate 32 (wLen >>> 24)))
    (bs2 := [BitVec.truncate 8 ((wLen >>> 24) >>> 32)]) (by simp)
  rw [show (leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ++
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 ((wLen <<< 40) >>> 40)) >>> 16)] ++
        leBytes32 (BitVec.truncate 32 (wLen >>> 24))).length = 7 by simp,
      show (sretPtr + 24#64) + 7#64 = sretPtr + 31#64 by bv_omega] at a3
  rw [← sepConj_assoc, ← sepConj_assoc, ← a1, ← a2, ← a3, reassemble_seed_len_bytes wLen]

theorem pack_mk_hdr104 (curPtr : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) (q16 : List (BitVec 8))
    (w11 : BitVec 64) (kCtr : BitVec 32) (padMk : List (BitVec 8))
    (_hbnd : curPtr.toNat + 104 ≤ 2 ^ 64) (hq16 : q16.length = 16) (hpad : padMk.length = 4) :
    ∃ hdr104 : List (BitVec 8), hdr104.length = 104 ∧
      (ptsToU64 curPtr .full w0 ∗ ptsToU64 (curPtr + 8#64) .full w1 ∗
        ptsToU64 (curPtr + 16#64) .full w2 ∗ ptsToU64 (curPtr + 24#64) .full w3 ∗
        ptsToU64 (curPtr + 32#64) .full w4 ∗ ptsToU64 (curPtr + 40#64) .full w5 ∗
        ptsToU64 (curPtr + 48#64) .full w6 ∗ ptsToU64 (curPtr + 56#64) .full w7 ∗
        ptsToU64 (curPtr + 64#64) .full w8 ∗ ptsTo (curPtr + 72#64) .full q16 ∗
        ptsToU64 (curPtr + 88#64) .full w11 ∗ ptsToU32 (curPtr + 96#64) .full kCtr ∗
        ptsTo (curPtr + 100#64) .full padMk) =
      ptsTo curPtr .full hdr104 := by
  have m (p1 p2 : BitVec 64) (b1 b2 : List (BitVec 8))
      (hp : p1 + BitVec.ofNat 64 b1.length = p2) (hl : b1.length + b2.length ≤ 104) :
      (ptsTo p1 .full b1 ∗ ptsTo p2 .full b2) = ptsTo p1 .full (b1 ++ b2) := by
    have ha := ptsTo_append (addr := p1) (dq := .full) (bs1 := b1) (bs2 := b2) (by omega)
    rw [hp] at ha; exact ha.symm
  dsimp only [ptsToU64, ptsToU32]
  refine ⟨leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
    (leBytes64 w4 ++ (leBytes64 w5 ++ (leBytes64 w6 ++ (leBytes64 w7 ++
      (leBytes64 w8 ++ (q16 ++ (leBytes64 w11 ++ (leBytes32 kCtr ++ padMk))))))))))),
    by simp [hq16, hpad], ?_⟩
  rw [m (curPtr + 96#64) (curPtr + 100#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hpad]),
      m (curPtr + 88#64) (curPtr + 96#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hpad]),
      m (curPtr + 72#64) (curPtr + 88#64) _ _ (by simp [hq16, BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 64#64) (curPtr + 72#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 56#64) (curPtr + 64#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 48#64) (curPtr + 56#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 40#64) (curPtr + 48#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 32#64) (curPtr + 40#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 24#64) (curPtr + 32#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 16#64) (curPtr + 24#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 8#64) (curPtr + 16#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m curPtr (curPtr + 8#64) _ _ (by simp) (by simp [hq16, hpad])]

/-! ## 3. `+0x614 .. +0x718`: `take_skipped_key` Match Removal & Deallocation -/

set_option maxHeartbeats 400000 in
/-- `+0x718 .. +0x7ac` -> `+0x7b0`: writes `Ok(.seed k)` to `sretPtr`, forgets stack scratch back
to `ptsToUninit (rb0.sp - 480#64) 0x180`, and returns via `consume_epilogue_7b0`. -/
theorem sret_write_ok_718 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (rb0 r718 : MachineRegs) (sretPtr sBuf : BitVec 64)
    (k : MessageKeyGenerator) (sCap stackRem : Nat) (sLow44 sMid32 sp11 : List (BitVec 8)) (R : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hsp_bound : 480 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 480#64).toNat % 16 = 0)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hsCap_ne0 : ¬ sCap = 0) (hsLe : k.seed.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hsLow44 : sLow44.length = 44) (hsMid32 : sMid32.length = 32) (hsp11 : sp11.length = 11)
    (hcap_sp11 : word64OfBytesLE (Carbon.Pure.readSlice sp11 0 8) 0 = BitVec.ofNat 64 sCap)
    (hptr_orr : r718.x19 ||| (r718.x24 <<< 24) = sBuf)
    (hsp_718 : r718.sp = rb0.sp - 480#64) (hx29_718 : r718.x29 = (rb0.sp - 480#64) + 384#64)
    (hx22_718 : r718.x22 = sretPtr) (hx25_718 : r718.x25 = 1#64)
    (hw14_718 : r718.x14.truncate 32 = k.counter)
    (hx26_718 : r718.x26 = (BitVec.ofNat 64 k.seed.length) <<< 40)
    (hx23_718 : r718.x23 = (BitVec.ofNat 64 k.seed.length) >>> 24) (hsimd_718 : SimdCsEq rb0 r718) :
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x718#64)
      (ctx ∗ regsOwn r718 ∗ StackBelow (rb0.sp - 480#64) stackRem ∗
        ptsToUninit sretPtr 0x58 ∗ ptsToUninit (rb0.sp - 480#64) 4 ∗
        ptsTo ((rb0.sp - 480#64) + 4#64) .full sLow44 ∗ ptsToUninit ((rb0.sp - 480#64) + 48#64) 176 ∗
        ptsTo ((rb0.sp - 480#64) + 224#64) .full sMid32 ∗ ptsTo ((rb0.sp - 480#64) + 256#64) .full sp11 ∗
        ptsToUninit ((rb0.sp - 480#64) + 267#64) 117 ∗ ConsumeSavedRegs (rb0.sp - 480#64) rb0 ∗
        ptsTo sBuf .full k.seed ∗
        ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗
        block sBuf sCap ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (480 + stackRem) ∗
          (ConsumeMessageKeyResultOwn block sretPtr .full (.ok (.seed k)) ∗ R)) := by
  let spF := rb0.sp - 480#64
  have hsp_lt := rb0.sp.isLt
  have hspF_bnd : spF.toNat + 480 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  rw [sret_split_88 sretPtr]
  refine reaches_mat_uninit (sretPtr + 72#64) 3 (by sep_frame; exact Entails.rfl) fun b72 hb72 => ?_
  have hsp_in_al : r718.sp.toNat % 16 = 0 := hsp_718 ▸ hsp_al
  have hx9_sp256 : r718.x29 - 128#64 = spF + 256#64 := by rw [hx29_718]; dsimp only [spF]; bv_omega
  have hx29_88 : r718.x29 - 136#64 = spF + 248#64 := by rw [hx29_718]; dsimp only [spF]; bv_omega
  have hx29_86 : r718.x29 - 134#64 = spF + 250#64 := by rw [hx29_718]; dsimp only [spF]; bv_omega
  have hx29_90 : r718.x29 - 144#64 = spF + 240#64 := by rw [hx29_718]; dsimp only [spF]; bv_omega
  have hx29_a0 : r718.x29 - 160#64 = spF + 224#64 := by rw [hx29_718]; dsimp only [spF]; bv_omega
  have hx29_9d : r718.x29 - 157#64 = spF + 227#64 := by rw [hx29_718]; dsimp only [spF]; bv_omega
  have hx29_98 : r718.x29 - 152#64 = spF + 232#64 := by rw [hx29_718]; dsimp only [spF]; bv_omega
  have hsp256_al : (spF + 256#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hsp40_al : (r718.sp + 40#64).toNat % 8 = 0 := by rw [hsp_718]; bv_omega
  have hsp36_al : (r718.sp + 36#64).toNat % 4 = 0 := by rw [hsp_718]; bv_omega
  have hsp24_al : (r718.sp + 24#64).toNat % 8 = 0 := by rw [hsp_718]; bv_omega
  have hsp20_al : (r718.sp + 20#64).toNat % 4 = 0 := by rw [hsp_718]; bv_omega
  have hsp8_al : (r718.sp + 8#64).toNat % 8 = 0 := by rw [hsp_718]; bv_omega
  have hsp4_al : (r718.sp + 4#64).toNat % 4 = 0 := by rw [hsp_718]; bv_omega
  have hsret_al4 : sretPtr.toNat % 4 = 0 := by omega
  have hsret8_al8 : (sretPtr + 8#64).toNat % 8 = 0 := by bv_omega
  have hsret24_al2 : (sretPtr + 24#64).toNat % 2 = 0 := by bv_omega
  have hsret32_al4 : (sretPtr + 32#64).toNat % 4 = 0 := by bv_omega
  have hsret40_al2 : (sretPtr + 40#64).toNat % 2 = 0 := by bv_omega
  have hsret68_al4 : (sretPtr + 68#64).toNat % 4 = 0 := by bv_omega
  have hsret84_al4 : (sretPtr + 84#64).toNat % 4 = 0 := by bv_omega
  dsimp only [spF] at *
  rw [hsp_718.symm] at hx9_sp256 hx29_88 hx29_86 hx29_90 hx29_a0 hx29_9d hx29_98 hsp256_al hspF_bnd ⊢
  sym_steps to 0x744
  sym_branch hcmp25
  · exfalso; rw [hx25_718] at hcmp25; cases hcmp25
  · rw [hx22_718.symm] at hsret_al hsret_bnd hsret_al4 hsret8_al8 hsret24_al2 ⊢
    rw [hx22_718.symm] at hsret32_al4 hsret40_al2 hsret68_al4 hsret84_al4
    sym_steps to 0x784
    have hm68 : ∀ w : BitVec 32,
        (ptsTo (r718.x22 + 68#64) .full (leBytes32 w) ∗ ptsTo (r718.x22 + 72#64) .full b72) =
        ptsTo (r718.x22 + 68#64) .full (leBytes32 w ++ b72) := by
      intro w
      have ha := ptsTo_append (addr := r718.x22 + 68#64) (dq := .full) (bs1 := leBytes32 w) (bs2 := b72) (by simp [hb72])
      rw [show (leBytes32 w).length = 4 by simp, show (r718.x22 + 68#64) + 4#64 = r718.x22 + 72#64 by bv_omega] at ha
      exact ha.symm
    sep_rw [Entails.of_eq (hm68 (word32OfBytesLE (Carbon.Pure.readSlice sMid32 0 4) 0))]
    sym_steps to 0x7b0; sym_bind_regs rbE
    rw [hsp_718]; rw [hx22_718] at hsret_al hsret_bnd ⊢
    refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 4#64) 44 (by sep_frame; exact Entails.rfl) hsLow44 ?_
    refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 224#64) 32 (by sep_frame; exact Entails.rfl) hsMid32 ?_
    refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 256#64) 11 (by sep_frame; exact Entails.rfl) hsp11 ?_
    have hsp_rejoin :
        (ptsToUninit (rb0.sp - 480#64) 4 ∗ ptsToUninit ((rb0.sp - 480#64) + 4#64) 44 ∗
          ptsToUninit ((rb0.sp - 480#64) + 48#64) 176 ∗ ptsToUninit ((rb0.sp - 480#64) + 224#64) 32 ∗
          ptsToUninit ((rb0.sp - 480#64) + 256#64) 11 ∗ ptsToUninit ((rb0.sp - 480#64) + 267#64) 117) =
        ptsToUninit (rb0.sp - 480#64) 0x180 := by
      have j1 := ptsToUninit_add (addr := (rb0.sp - 480#64) + 256#64) (m := 11) (n := 117) (by decide)
      have j2 := ptsToUninit_add (addr := (rb0.sp - 480#64) + 224#64) (m := 32) (n := 128) (by decide)
      have j3 := ptsToUninit_add (addr := (rb0.sp - 480#64) + 48#64) (m := 176) (n := 160) (by decide)
      have j4 := ptsToUninit_add (addr := (rb0.sp - 480#64) + 4#64) (m := 44) (n := 336) (by decide)
      have j5 := ptsToUninit_add (addr := rb0.sp - 480#64) (m := 4) (n := 380) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at j1 j2 j3 j4 j5
      rw [← j1, ← j2, ← j3, ← j4, ← j5]
    sep_rw [Entails.of_eq hsp_rejoin]
    have htr8 : ∀ u : BitVec 64,
        BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 u)) = BitVec.truncate 8 u := fun _ => by bv_omega
    rw [hx26_718, hx23_718, hcap_sp11, hptr_orr, hx25_718, hw14_718]; simp only [htr8]
    sep_rw [Entails.of_eq (sret_seed_len_merge sretPtr (BitVec.ofNat 64 k.seed.length) hsret_bnd)]
    have h0_split :
        ptsTo sretPtr .full (leBytes32 (BitVec.truncate 32 1#64) ++
          leBytes32 (word32OfBytesLE (Carbon.Pure.readSlice sLow44 32 4) 0)) =
        (ptsToU32 sretPtr .full 1#32 ∗
          ptsTo (sretPtr + 4#64) .full (leBytes32 (word32OfBytesLE (Carbon.Pure.readSlice sLow44 32 4) 0))) := by
      have ha := ptsTo_append (addr := sretPtr) (dq := .full)
        (bs1 := leBytes32 1#32) (bs2 := leBytes32 (word32OfBytesLE (Carbon.Pure.readSlice sLow44 32 4) 0)) (by simp)
      simpa [ptsToU32] using ha
    have h32_split :
        ptsTo (sretPtr + 32#64) .full (leBytes32 k.counter ++
          leBytes32 (word32OfBytesLE (Carbon.Pure.readSlice sLow44 16 4) 0)) =
        (ptsToU32 (sretPtr + 0x20#64) .full k.counter ∗
          ptsTo (sretPtr + 36#64) .full (leBytes32 (word32OfBytesLE (Carbon.Pure.readSlice sLow44 16 4) 0))) := by
      have ha := ptsTo_append (addr := sretPtr + 32#64) (dq := .full)
        (bs1 := leBytes32 k.counter) (bs2 := leBytes32 (word32OfBytesLE (Carbon.Pure.readSlice sLow44 16 4) 0)) (by simp)
      rw [show (leBytes32 k.counter).length = 4 by simp, show (sretPtr + 32#64) + 4#64 = sretPtr + 36#64 by bv_omega] at ha
      exact ha
    sep_rw [Entails.of_eq h0_split, Entails.of_eq h32_split,
      Entails.of_eq (ptsToU64_pair_eq (sretPtr + 8#64) (BitVec.ofNat 64 sCap) sBuf).symm]
    refine reaches_forget_ptsTo (sretPtr + 36#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sretPtr + 40#64) 2 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sretPtr + 42#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sretPtr + 43#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sretPtr + 51#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sretPtr + 59#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sretPtr + 67#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sretPtr + 68#64) 7 (by sep_frame; exact Entails.rfl)
      (by unfold Carbon.Pure.writeSlice Carbon.Pure.readSlice; simp [hb72]) ?_
    refine reaches_forget_ptsTo (sretPtr + 75#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sretPtr + 83#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sretPtr + 84#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
    sep_rw [Entails.of_eq (sret_join_52 sretPtr)]
    refine reaches_mat_uninit (sretPtr + 36#64) 52 (by sep_frame; exact Entails.rfl) fun tail52 htail52 => ?_
    have hvec_pack :
        (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 ((sretPtr + 8#64) + 8#64) .full sBuf ∗
          ptsTo (sretPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 k.seed.length)) ∗
          ptsTo sBuf .full k.seed ∗
          ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗
          block sBuf sCap) ⊢ RustVecU8Own block (sretPtr + 8#64) .full k.seed := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ sCap); refine Entails.trans ?_ (sepExists_intro _ sBuf)
      have hv24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
      simp only [hsCap_ne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd, Carbon.ptsToU64]
      rw [pure_eq_emp ⟨by simpa [BitVec.add_assoc] using hv24, hsLe, hs63, hsNe, hsBnd⟩, emp_sepConj]; sep_frame
    have hmkg_pack :
        (ptsToU32 sretPtr .full 1#32 ∗
          ptsTo (sretPtr + 4#64) .full (leBytes32 (word32OfBytesLE (Carbon.Pure.readSlice sLow44 32 4) 0)) ∗
          RustVecU8Own block (sretPtr + 8#64) .full k.seed ∗
          ptsToU32 (sretPtr + 0x20#64) .full k.counter ∗ ptsTo (sretPtr + 0x24#64) .full tail52) ⊢
        ConsumeMessageKeyResultOwn block sretPtr .full (.ok (.seed k)) := by
      dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
      refine Entails.trans ?_ (sepExists_intro _ (leBytes32 (word32OfBytesLE (Carbon.Pure.readSlice sLow44 32 4) 0)))
      refine Entails.trans ?_ (sepExists_intro _ tail52)
      rw [pure_eq_emp ⟨hsret_al, hsret_bnd, by simp, htail52⟩, emp_sepConj]; sep_frame
    have hepi := consume_epilogue_7b0 (onExit := onExit) rb0 rbE stackRem
      (ConsumeMessageKeyResultOwn block sretPtr .full (.ok (.seed k)) ∗ R)
      hcode hsp_bound hsp_al (by simpa [rbE] using hsp_718) (simdCsEq_v8_15 (simdCsEq_upd hsimd_718 rfl))
    refine Reaches.mono_pre ?_ hepi; sep_rw [hvec_pack, hmkg_pack]; sep_frame

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2c
