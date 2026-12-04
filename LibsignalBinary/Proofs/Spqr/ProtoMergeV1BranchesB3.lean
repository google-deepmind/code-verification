/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeBase

/-!
# SPQR v1.6.0 `V1State::merge` Branches B Shared Helpers (`ProtoMergeV1BranchesB3`)

Shared closed-form `160`-byte / `96`-byte SIMD & `ptsToUninit` chunk-splitting lemmas, loop-register
normalizers, `V1State.mergeField` tag reductions, and `V1Word0Spec` dichotomies for tags `2`, `4`,
`6`, and `8` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesB3

open Arm64
open Carbon (MachineRegs ptsTo ptsToUninit sepConj_emp sepConj_assoc)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType mergeMessage)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateJtAtom)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (V1Word0Spec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (trunc64 V1LoopRegs v1Regs_norm)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (qChunk stp128_split ptsToQ ptsTo_eq_ptsToQ
  uninitChunks ptsToUninit_eq_chunks)

/-! ## 1. Loop-Register Normalization & `WireType` Truncation Helpers -/

theorem wt_setWidth64_tr8 (wt : WireType) :
    (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by
  cases wt <;> rfl

theorem v1Regs_x21 {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat} {v21 : BitVec 64}
    (sp : BitVec 64) (hsp_def : sp = rb0.sp - 0x330#64)
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (hx21 : rb.x21 = v21) :
    rb =
      { rb with
        sp := sp, x29 := sp + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := v21, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := sp + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 endLen } := by
  subst hsp_def; have hn := v1Regs_norm h; (conv_lhs => rw [hn]); cases rb; subst hx21; rfl

theorem v1Regs_x0 {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat} {v0 : BitVec 64}
    (sp : BitVec 64) (hsp_def : sp = rb0.sp - 0x330#64)
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (hx0 : rb.x0 = v0) :
    rb =
      { rb with
        sp := sp, x0 := v0, x29 := sp + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := sp + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 endLen } := by
  subst hsp_def; have hn := v1Regs_norm h; (conv_lhs => rw [hn]); cases rb; subst hx0; rfl

theorem v1Regs_x0_x9 {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat} {v0 v9 : BitVec 64}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (hx0 : rb.x0 = v0) (hx9 : rb.x9 = v9) :
    rb =
      { rb with
        sp := rb0.sp - 0x330#64, x0 := v0, x9 := v9,
        x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 endLen } := by
  have hn := v1Regs_norm h; (conv_lhs => rw [hn]); cases rb; subst hx0 hx9; rfl

theorem v1Regs_after_step {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (rb' : MachineRegs)
    (hsp : rb'.sp = rb0.sp - 0x330#64 := by rfl)
    (hx29 : rb'.x29 = (rb0.sp - 0x330#64) + 0x2d0#64 := by rfl)
    (hx19 : rb'.x19 = bufPtrPtr := by rfl) (hx20 : rb'.x20 = msgPtr := by rfl)
    (hx22 : rb'.x22 = 0x8000000000000000#64 := by rfl) (hx23 : rb'.x23 = vecNoneNicheWord := by rfl)
    (hx24 : rb'.x24 = pl.atomAddr mergeV1StateJtAtom.id := by rfl)
    (hx25 : rb'.x25 = (rb0.sp - 0x330#64) + 0xf0#64 := by rfl)
    (hx26 : rb'.x26 = slicePtr := by rfl) (hx27 : rb'.x27 = nicheMinus2Word := by rfl)
    (hx28 : rb'.x28 = BitVec.ofNat 64 endLen := by rfl)
    (hd8 : trunc64 rb'.simd.v8 = trunc64 rb.simd.v8 := by rfl)
    (hd9 : trunc64 rb'.simd.v9 = trunc64 rb.simd.v9 := by rfl)
    (hd10 : trunc64 rb'.simd.v10 = trunc64 rb.simd.v10 := by rfl)
    (hd11 : trunc64 rb'.simd.v11 = trunc64 rb.simd.v11 := by rfl)
    (hd12 : trunc64 rb'.simd.v12 = trunc64 rb.simd.v12 := by rfl)
    (hd13 : trunc64 rb'.simd.v13 = trunc64 rb.simd.v13 := by rfl)
    (hd14 : trunc64 rb'.simd.v14 = trunc64 rb.simd.v14 := by rfl)
    (hd15 : trunc64 rb'.simd.v15 = trunc64 rb.simd.v15 := by rfl) :
    V1LoopRegs rb0 rb' pl msgPtr bufPtrPtr slicePtr endLen :=
  ⟨hsp, hx29, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
   h.2.2.2.2.2.2.2.2.2.2.2.of_step rb' hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15⟩

/-! ## 2. Closed-Form `160`-Byte, `96`-Byte, & `224`-Byte SIMD / `ptsToUninit` Splits -/

theorem ptsTo_160_q128 (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 160) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (qChunk bs 0)) ∗
       ptsTo (p + 0x10#64) .full (leBytes128 (qChunk bs 1)) ∗
       ptsTo (p + 0x20#64) .full (leBytes128 (qChunk bs 2)) ∗
       ptsTo (p + 0x30#64) .full (leBytes128 (qChunk bs 3)) ∗
       ptsTo (p + 0x40#64) .full (leBytes128 (qChunk bs 4)) ∗
       ptsTo (p + 0x50#64) .full (leBytes128 (qChunk bs 5)) ∗
       ptsTo (p + 0x60#64) .full (leBytes128 (qChunk bs 6)) ∗
       ptsTo (p + 0x70#64) .full (leBytes128 (qChunk bs 7)) ∗
       ptsTo (p + 0x80#64) .full (leBytes128 (qChunk bs 8)) ∗
       ptsTo (p + 0x90#64) .full (leBytes128 (qChunk bs 9))) := by
  have h := ptsTo_eq_ptsToQ p bs 10 (by decide) hbs
  dsimp only [ptsToQ] at h
  simp only [Nat.reduceAdd, Nat.reduceMul, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem ptsTo_160_of_stp (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 160) :
    (ptsTo p .full (leBytes128 (qChunk bs 0) ++ leBytes128 (qChunk bs 1)) ∗
     ptsTo (p + 0x20#64) .full (leBytes128 (qChunk bs 2) ++ leBytes128 (qChunk bs 3)) ∗
     ptsTo (p + 0x40#64) .full (leBytes128 (qChunk bs 4) ++ leBytes128 (qChunk bs 5)) ∗
     ptsTo (p + 0x60#64) .full (leBytes128 (qChunk bs 6) ++ leBytes128 (qChunk bs 7)) ∗
     ptsTo (p + 0x80#64) .full (leBytes128 (qChunk bs 8) ++ leBytes128 (qChunk bs 9))) =
    ptsTo p .full bs := by
  rw [stp128_split p, stp128_split (p + 0x20#64), stp128_split (p + 0x40#64),
      stp128_split (p + 0x60#64), stp128_split (p + 0x80#64)]
  simp only [BitVec.add_assoc, sepConj_assoc]
  exact (ptsTo_160_q128 p bs hbs).symm

theorem ptsTo_96_q128 (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 96) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (qChunk bs 0)) ∗
       ptsTo (p + 0x10#64) .full (leBytes128 (qChunk bs 1)) ∗
       ptsTo (p + 0x20#64) .full (leBytes128 (qChunk bs 2)) ∗
       ptsTo (p + 0x30#64) .full (leBytes128 (qChunk bs 3)) ∗
       ptsTo (p + 0x40#64) .full (leBytes128 (qChunk bs 4)) ∗
       ptsTo (p + 0x50#64) .full (leBytes128 (qChunk bs 5))) := by
  have h := ptsTo_eq_ptsToQ p bs 6 (by decide) hbs
  dsimp only [ptsToQ] at h
  simp only [Nat.reduceAdd, Nat.reduceMul, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem ptsTo_96_of_stp (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 96) :
    (ptsTo p .full (leBytes128 (qChunk bs 0) ++ leBytes128 (qChunk bs 1)) ∗
     ptsTo (p + 0x20#64) .full (leBytes128 (qChunk bs 2) ++ leBytes128 (qChunk bs 3)) ∗
     ptsTo (p + 0x40#64) .full (leBytes128 (qChunk bs 4) ++ leBytes128 (qChunk bs 5))) =
    ptsTo p .full bs := by
  rw [stp128_split p, stp128_split (p + 0x20#64), stp128_split (p + 0x40#64)]
  simp only [BitVec.add_assoc, sepConj_assoc]
  exact (ptsTo_96_q128 p bs hbs).symm

theorem split_160_init (p : BitVec 64) :
    ptsToUninit p 0xe0 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 96 ∗
       ptsToUninit (p + 0x68#64) 8 ∗ ptsToUninit (p + 0x70#64) 48 ∗
       ptsToUninit (p + 0xa0#64) 64) := by
  have h := ptsToUninit_eq_chunks p [8, 96, 8, 48, 64] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem split_160_copy1 (p : BitVec 64) :
    ptsToUninit p 0xf0 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 0x20#64) 32 ∗ ptsToUninit (p + 0x40#64) 32 ∗
       ptsToUninit (p + 0x60#64) 32 ∗ ptsToUninit (p + 0x80#64) 32 ∗
       ptsToUninit (p + 0xa0#64) 8 ∗ ptsToUninit (p + 0xa8#64) 72) := by
  have h := ptsToUninit_eq_chunks p [32, 32, 32, 32, 32, 8, 72] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem split_160_copy2 (p : BitVec 64) :
    ptsToUninit p 0xf0 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 0x20#64) 32 ∗ ptsToUninit (p + 0x40#64) 32 ∗
       ptsToUninit (p + 0x60#64) 32 ∗ ptsToUninit (p + 0x80#64) 32 ∗
       ptsToUninit (p + 0xa0#64) 80) := by
  have h := ptsToUninit_eq_chunks p [32, 32, 32, 32, 32, 80] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem split_msg_160 (p : BitVec 64) :
    ptsToUninit p 0xe0 =
      (ptsToUninit p 8 ∗
       ptsToUninit (p + 0x08#64) 16 ∗ ptsToUninit (p + 0x18#64) 16 ∗
       ptsToUninit (p + 0x28#64) 16 ∗ ptsToUninit (p + 0x38#64) 16 ∗
       ptsToUninit (p + 0x48#64) 16 ∗ ptsToUninit (p + 0x58#64) 16 ∗
       ptsToUninit (p + 0x68#64) 16 ∗ ptsToUninit (p + 0x78#64) 16 ∗
       ptsToUninit (p + 0x88#64) 16 ∗ ptsToUninit (p + 0x98#64) 16 ∗
       ptsToUninit (p + 0xa8#64) 56) := by
  have h := ptsToUninit_eq_chunks p [8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 56] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem split_cs_init (p : BitVec 64) :
    ptsToUninit p 0xe0 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 120 ∗
       ptsToUninit (p + 0x80#64) 8 ∗ ptsToUninit (p + 0x88#64) 48 ∗
       ptsToUninit (p + 0xb8#64) 8 ∗ ptsToUninit (p + 0xc0#64) 32) := by
  have h := ptsToUninit_eq_chunks p [8, 120, 8, 48, 8, 32] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem split_cs_copy1 (p : BitVec 64) :
    ptsToUninit p 0xf0 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 0x20#64) 32 ∗ ptsToUninit (p + 0x40#64) 32 ∗
       ptsToUninit (p + 0x60#64) 32 ∗ ptsToUninit (p + 0x80#64) 32 ∗
       ptsToUninit (p + 0xa0#64) 32 ∗ ptsToUninit (p + 0xc0#64) 32 ∗
       ptsToUninit (p + 0xe0#64) 8 ∗ ptsToUninit (p + 0xe8#64) 8) := by
  have h := ptsToUninit_eq_chunks p [32, 32, 32, 32, 32, 32, 32, 8, 8] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem split_cs_copy2 (p : BitVec 64) :
    ptsToUninit p 0xf0 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 0x20#64) 32 ∗ ptsToUninit (p + 0x40#64) 32 ∗
       ptsToUninit (p + 0x60#64) 32 ∗ ptsToUninit (p + 0x80#64) 32 ∗
       ptsToUninit (p + 0xa0#64) 32 ∗ ptsToUninit (p + 0xc0#64) 32 ∗
       ptsToUninit (p + 0xe0#64) 16) := by
  have h := ptsToUninit_eq_chunks p [32, 32, 32, 32, 32, 32, 32, 16] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem split_nhr_init (p : BitVec 64) :
    ptsToUninit p 0xe0 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 32 ∗
       ptsToUninit (p + 0x28#64) 8 ∗ ptsToUninit (p + 0x30#64) 48 ∗
       ptsToUninit (p + 0x60#64) 128) := by
  have h := ptsToUninit_eq_chunks p [8, 32, 8, 48, 128] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem split_nhr_copy1 (p : BitVec 64) :
    ptsToUninit p 0xf0 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 0x20#64) 32 ∗ ptsToUninit (p + 0x40#64) 32 ∗
       ptsToUninit (p + 0x60#64) 8 ∗ ptsToUninit (p + 0x68#64) 136) := by
  have h := ptsToUninit_eq_chunks p [32, 32, 32, 8, 136] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem split_nhr_copy2 (p : BitVec 64) :
    ptsToUninit p 0xf0 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 0x20#64) 32 ∗ ptsToUninit (p + 0x40#64) 32 ∗
       ptsToUninit (p + 0x60#64) 144) := by
  have h := ptsToUninit_eq_chunks p [32, 32, 32, 144] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

theorem split_msg_96 (p : BitVec 64) :
    ptsToUninit p 0xe0 =
      (ptsToUninit p 8 ∗
       ptsToUninit (p + 0x08#64) 16 ∗ ptsToUninit (p + 0x18#64) 16 ∗
       ptsToUninit (p + 0x28#64) 16 ∗ ptsToUninit (p + 0x38#64) 16 ∗
       ptsToUninit (p + 0x48#64) 16 ∗ ptsToUninit (p + 0x58#64) 16 ∗
       ptsToUninit (p + 0x68#64) 120) := by
  have h := ptsToUninit_eq_chunks p [8, 16, 16, 16, 16, 16, 16, 120] (by decide)
  dsimp only [List.sum, uninitChunks] at h
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp] at h
  exact h

/-! ## 3. Pure `V1State.mergeField` & `V1Word0Spec` Dichotomies (Tags 2, 4, 6, 8) -/

private theorem except_bind_pair {ε α β γ δ : Type} (x : Except ε (α × β))
    (f : α → γ) (g : γ → δ) :
    ((x >>= fun p => Except.ok (f p.1, p.2)) >>= fun q => Except.ok (g q.1, q.2)) =
      (x >>= fun (a, b) => Except.ok (g (f a), b)) := by
  rcases x with _ | ⟨_, _⟩ <;> rfl

theorem v1_mf_tag2 (curM : V1State) (wt : WireType) (rest : List (BitVec 8)) (d : Nat) :
    V1State.mergeField curM 2#32 wt rest d =
      (mergeMessage V1State.Chunked.KeysSampled.mergeField wt
        (match curM.innerState with | some (.keysSampled v) => v | _ => default) rest d >>=
        fun (v', rest') => .ok ({ curM with innerState := some (.keysSampled v') }, rest')) := by
  unfold V1State.mergeField V1State.InnerState.merge
  simp only [show (decide (2#32 ≥ 1#32) && decide (2#32 ≤ 11#32)) = true from rfl,
    show (2#32 == 1#32) = false from rfl, show (2#32 == 2#32) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  exact except_bind_pair _ (fun v => some (.keysSampled v)) (fun is' => { curM with innerState := is' })

theorem v1_mf_tag4 (curM : V1State) (wt : WireType) (rest : List (BitVec 8)) (d : Nat) :
    V1State.mergeField curM 4#32 wt rest d =
      (mergeMessage V1State.Chunked.Ct1Received.mergeField wt
        (match curM.innerState with | some (.ct1Received v) => v | _ => default) rest d >>=
        fun (v', rest') => .ok ({ curM with innerState := some (.ct1Received v') }, rest')) := by
  unfold V1State.mergeField V1State.InnerState.merge
  simp only [show (decide (4#32 ≥ 1#32) && decide (4#32 ≤ 11#32)) = true from rfl,
    show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
    show (4#32 == 3#32) = false from rfl, show (4#32 == 4#32) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  exact except_bind_pair _ (fun v => some (.ct1Received v)) (fun is' => { curM with innerState := is' })

theorem v1_mf_tag6 (curM : V1State) (wt : WireType) (rest : List (BitVec 8)) (d : Nat) :
    V1State.mergeField curM 6#32 wt rest d =
      (mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt
        (match curM.innerState with | some (.noHeaderReceived v) => v | _ => default) rest d >>=
        fun (v', rest') => .ok ({ curM with innerState := some (.noHeaderReceived v') }, rest')) := by
  unfold V1State.mergeField V1State.InnerState.merge
  simp only [show (decide (6#32 ≥ 1#32) && decide (6#32 ≤ 11#32)) = true from rfl,
    show (6#32 == 1#32) = false from rfl, show (6#32 == 2#32) = false from rfl,
    show (6#32 == 3#32) = false from rfl, show (6#32 == 4#32) = false from rfl,
    show (6#32 == 5#32) = false from rfl, show (6#32 == 6#32) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  exact except_bind_pair _ (fun v => some (.noHeaderReceived v)) (fun is' => { curM with innerState := is' })

theorem v1_mf_tag8 (curM : V1State) (wt : WireType) (rest : List (BitVec 8)) (d : Nat) :
    V1State.mergeField curM 8#32 wt rest d =
      (mergeMessage V1State.Chunked.Ct1Sampled.mergeField wt
        (match curM.innerState with | some (.ct1Sampled v) => v | _ => default) rest d >>=
        fun (v', rest') => .ok ({ curM with innerState := some (.ct1Sampled v') }, rest')) := by
  unfold V1State.mergeField V1State.InnerState.merge
  simp only [show (decide (8#32 ≥ 1#32) && decide (8#32 ≤ 11#32)) = true from rfl,
    show (8#32 == 1#32) = false from rfl, show (8#32 == 2#32) = false from rfl,
    show (8#32 == 3#32) = false from rfl, show (8#32 == 4#32) = false from rfl,
    show (8#32 == 5#32) = false from rfl, show (8#32 == 6#32) = false from rfl,
    show (8#32 == 7#32) = false from rfl, show (8#32 == 8#32) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  exact except_bind_pair _ (fun v => some (.ct1Sampled v)) (fun is' => { curM with innerState := is' })

theorem v1_tag2_word0_dichotomy (is : Option V1State.InnerState) (w0 : BitVec 64)
    (hw0 : V1Word0Spec is w0) :
    (∃ v0, is = some (.keysSampled v0) ∧ w0 = 0x8000000000000001#64) ∨
    ((match is with | some (.keysSampled v) => v | _ => default) = default ∧
      (w0 + 2#64 = 0#64 ∨ w0 ≠ 0x8000000000000001#64)) := by
  cases is with
  | none => exact Or.inr ⟨rfl, Or.inl (by rw [hw0]; decide)⟩
  | some st =>
    cases st with
    | keysSampled v0 => exact Or.inl ⟨v0, rfl, hw0⟩
    | ct1Sampled _ =>
      refine Or.inr ⟨rfl, Or.inr fun heq => ?_⟩
      rw [heq] at hw0; exact absurd hw0.2 (by decide)
    | _ => exact Or.inr ⟨rfl, Or.inr (by rw [hw0]; decide)⟩

theorem v1_tag4_word0_dichotomy (is : Option V1State.InnerState) (w0 : BitVec 64)
    (hw0 : V1Word0Spec is w0) :
    (∃ v0, is = some (.ct1Received v0) ∧ w0 = 0x8000000000000003#64) ∨
    ((match is with | some (.ct1Received v) => v | _ => default) = default ∧
      (w0 + 2#64 = 0#64 ∨ w0 ≠ 0x8000000000000003#64)) := by
  cases is with
  | none => exact Or.inr ⟨rfl, Or.inl (by rw [hw0]; decide)⟩
  | some st =>
    cases st with
    | ct1Received v0 => exact Or.inl ⟨v0, rfl, hw0⟩
    | ct1Sampled _ =>
      refine Or.inr ⟨rfl, Or.inr fun heq => ?_⟩
      rw [heq] at hw0; exact absurd hw0.2 (by decide)
    | _ => exact Or.inr ⟨rfl, Or.inr (by rw [hw0]; decide)⟩

theorem v1_tag6_word0_dichotomy (is : Option V1State.InnerState) (w0 : BitVec 64)
    (hw0 : V1Word0Spec is w0) :
    (∃ v0, is = some (.noHeaderReceived v0) ∧ w0 = 0x8000000000000005#64) ∨
    ((match is with | some (.noHeaderReceived v) => v | _ => default) = default ∧
      (w0 + 2#64 = 0#64 ∨ w0 ≠ 0x8000000000000005#64)) := by
  cases is with
  | none => exact Or.inr ⟨rfl, Or.inl (by rw [hw0]; decide)⟩
  | some st =>
    cases st with
    | noHeaderReceived v0 => exact Or.inl ⟨v0, rfl, hw0⟩
    | ct1Sampled _ =>
      refine Or.inr ⟨rfl, Or.inr fun heq => ?_⟩
      rw [heq] at hw0; exact absurd hw0.2 (by decide)
    | _ => exact Or.inr ⟨rfl, Or.inr (by rw [hw0]; decide)⟩

theorem v1_tag8_word0_dichotomy (is : Option V1State.InnerState) (w0 : BitVec 64)
    (hw0 : V1Word0Spec is w0) :
    (∃ v0, is = some (.ct1Sampled v0) ∧
      w0 + 2#64 ≠ 0#64 ∧ w0.sle 0x800000000000000a#64 = false) ∨
    ((match is with | some (.ct1Sampled v) => v | _ => default) = default ∧
      (w0 + 2#64 = 0#64 ∨ w0.sle 0x800000000000000a#64 = true)) := by
  cases is with
  | none => exact Or.inr ⟨rfl, Or.inl (by rw [hw0]; decide)⟩
  | some st =>
    cases st with
    | ct1Sampled v0 => exact Or.inl ⟨v0, rfl, hw0⟩
    | _ => exact Or.inr ⟨rfl, Or.inr (by rw [hw0]; decide)⟩

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesB3
