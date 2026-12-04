/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `Ct1SentEkReceived::send_ct2` NEON `rev16` Flip Loop (`ChunkedRecvSendCt2Flip`)

Proves the 32-iteration 64-byte NEON `rev16 v0..v3.16b` loop (`+0x21c..+0x250`) of
`Ct1SentEkReceived::send_ct2` (`ct1SentEkRecvSendCt2Atom`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 32768

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Flip

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo regsOwn Reaches ptsTo_append word128OfBytesLE_append_leBytes128_sixteen
)
open Carbon.Pure (word128OfBytesLE_leBytes128)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (swapAdjacentPairs)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (ct1SentEkRecvSendCt2Atom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure (
  swapAdjacentPairs_length swapAdjacentPairs_append_even
  rev16_128 ptsTo_64_split join_swap64
)

attribute [local simp]
  word128OfBytesLE_leBytes128 word128OfBytesLE_append_leBytes128_sixteen

/-- Extracts the current `MachineRegs` record from `regsOwn rb'` into a local variable `r`
so continuation calls and `sep_perm` never unify across 60-field `MachineRegs` literals. -/
theorem reaches_let_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (k : ∀ r : MachineRegs, r = rb' → Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb' ∗ rest) post :=
  k rb' rfl

/-- Transfers `CalleeSavedPreserved pre t` along `r = t` via field projections (`O(1)` term size,
never running `subst` or `Eq.ndrec` across 60-field SIMD records). -/
theorem cs_of_eq {pre r t : MachineRegs} (hr : r = t)
    (h : CalleeSavedPreserved pre t) : CalleeSavedPreserved pre r :=
  ⟨(congrArg MachineRegs.x19 hr).trans h.x19_eq,
   (congrArg MachineRegs.x20 hr).trans h.x20_eq,
   (congrArg MachineRegs.x21 hr).trans h.x21_eq,
   (congrArg MachineRegs.x22 hr).trans h.x22_eq,
   (congrArg MachineRegs.x23 hr).trans h.x23_eq,
   (congrArg MachineRegs.x24 hr).trans h.x24_eq,
   (congrArg MachineRegs.x25 hr).trans h.x25_eq,
   (congrArg MachineRegs.x26 hr).trans h.x26_eq,
   (congrArg MachineRegs.x27 hr).trans h.x27_eq,
   (congrArg MachineRegs.x28 hr).trans h.x28_eq,
   (congrArg MachineRegs.x29 hr).trans h.x29_eq,
   (congrArg MachineRegs.sp hr).trans h.sp_eq,
   (congrArg (fun m => m.simd.v8.truncate 64) hr).trans h.d8_eq,
   (congrArg (fun m => m.simd.v9.truncate 64) hr).trans h.d9_eq,
   (congrArg (fun m => m.simd.v10.truncate 64) hr).trans h.d10_eq,
   (congrArg (fun m => m.simd.v11.truncate 64) hr).trans h.d11_eq,
   (congrArg (fun m => m.simd.v12.truncate 64) hr).trans h.d12_eq,
   (congrArg (fun m => m.simd.v13.truncate 64) hr).trans h.d13_eq,
   (congrArg (fun m => m.simd.v14.truncate 64) hr).trans h.d14_eq,
   (congrArg (fun m => m.simd.v15.truncate 64) hr).trans h.d15_eq⟩

private theorem cs_patch_21 {a b c : MachineRegs} {v21 : BitVec 64}
    (h1 : CalleeSavedPreserved a b)
    (h2 : CalleeSavedPreserved { b with x21 := v21 } c) :
    CalleeSavedPreserved { a with x21 := v21 } c := by
  rcases h1 with ⟨g19, g20, _, g22, g23, g24, g25, g26, g27, g28, g29, gsp,
    d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases h2 with ⟨f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, fsp,
    e8, e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨f19.trans g19, f20.trans g20, f21, f22.trans g22, f23.trans g23, f24.trans g24,
    f25.trans g25, f26.trans g26, f27.trans g27, f28.trans g28, f29.trans g29, fsp.trans gsp,
    e8.trans d8, e9.trans d9, e10.trans d10, e11.trans d11,
    e12.trans d12, e13.trans d13, e14.trans d14, e15.trans d15⟩

/-! ## 1. Register Normalization Helper -/

private theorem regs_simd_eq (rb : MachineRegs) (bufPtr v8 : BitVec 64)
    (hx22 : rb.x22 = bufPtr) (hx8 : rb.x8 = v8) :
    rb = { rb with x22 := bufPtr, x8 := v8 } := by
  cases rb; dsimp only at hx22 hx8; subst hx22 hx8; rfl

/-! ## 2. 64-Byte Body & 32-Iteration Loop (`+0x21c..+0x250`) -/

/-- Single 64-byte NEON `rev16` body (`+0x21c..+0x248`) at `curPtr = bufPtr + BitVec.ofNat 64 off`. -/
private theorem flip_es_simd_step_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl)
    (off : Nat) (bufPtr curPtr : BitVec 64) (head64 : List (BitVec 8))
    (rb : MachineRegs) (R : SepProp) {post : BitVec 64 → SepProp}
    (hoff_lt : off + 64 ≤ 2048)
    (hcur : bufPtr + BitVec.ofNat 64 off = curPtr)
    (_hcur_bnd : curPtr.toNat + 64 ≤ 2 ^ 64)
    (hhead_len : head64.length = 64)
    (hx22 : rb.x22 = bufPtr)
    (hx8 : rb.x8 = BitVec.ofNat 64 off)
    (hdone : off + 64 = 2048 →
      ∀ rb' : MachineRegs,
        CalleeSavedPreserved { rb with x21 := 1#64 } rb' →
        Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x250#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo curPtr .full (swapAdjacentPairs head64) ∗ R) post)
    (hmore : off + 64 < 2048 →
      ∀ rb' : MachineRegs,
        CalleeSavedPreserved rb rb' →
        rb'.x22 = bufPtr →
        rb'.x8 = BitVec.ofNat 64 (off + 64) →
        Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x21c#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo curPtr .full (swapAdjacentPairs head64) ∗ R) post) :
    Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x21c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo curPtr .full head64 ∗ R) post := by
  have hoff_add64 : BitVec.ofNat 64 off + 64#64 = BitVec.ofNat 64 (off + 64) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h2 : (64#64).toNat = 64 := rfl
    rw [BitVec.toNat_add, h1, h2, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ptsTo_64_split curPtr hhead_len, regs_simd_eq rb bufPtr _ hx22 hx8]
  sym_step
  sym_step
  rw [hcur, hoff_add64]
  sym_steps
  apply reaches_let_regs; intro rb_pre hrb_pre
  have hcs_pre : CalleeSavedPreserved rb rb_pre :=
    cs_of_eq hrb_pre (by constructor <;> first | rfl | exact hx22.symm)
  have hx22_pre : rb_pre.x22 = bufPtr := congrArg MachineRegs.x22 hrb_pre
  have hx8_pre : rb_pre.x8 = BitVec.ofNat 64 (off + 64) := congrArg MachineRegs.x8 hrb_pre
  have hpstate_pre : rb_pre.pstate = Carbon.subPState (BitVec.ofNat 64 (off + 64)) 0x800#64 :=
    congrArg MachineRegs.pstate hrb_pre
  have hrb_pre_p : rb_pre = { rb_pre with pstate := Carbon.subPState (BitVec.ofNat 64 (off + 64)) 0x800#64 } := by
    cases rb_pre; dsimp only at hpstate_pre; subst hpstate_pre; rfl
  rw [hrb_pre_p]
  sym_branch hbr_ne
  · have hlt2048 : off + 64 < 2048 := by
      by_contra hge
      have heq2048 : off + 64 = 2048 := by omega
      rw [heq2048] at hbr_ne; simp at hbr_ne
    rw [← hrb_pre_p]
    refine Reaches.mono_pre ?_ (hmore hlt2048 rb_pre hcs_pre hx22_pre hx8_pre)
    rw [← join_swap64 curPtr hhead_len]; sep_perm
  · have heq2048 : off + 64 = 2048 := by
      have hbv : BitVec.ofNat 64 (off + 64) = 0x800#64 := by
        simpa [bne_eq_false_iff_eq] using hbr_ne
      have ht := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      exact ht
    rw [← hrb_pre_p]
    sym_step
    apply reaches_let_regs; intro rb_cur hrb_cur
    refine Reaches.mono_pre ?_
      (hdone heq2048 rb_cur
        (cs_patch_21 hcs_pre (cs_of_eq hrb_cur (by constructor <;> rfl))))
    rw [← join_swap64 curPtr hhead_len]; sep_perm

/-- NEON byte-pair swap loop (`+0x21c..+0x250`) over `64 * (rem + 1)` bytes at `bufPtr + off`. -/
theorem flip_es_simd_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl) :
    ∀ (rem off : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8))
      (rb : MachineRegs) (R : SepProp) {post : BitVec 64 → SepProp},
      off + 64 * (rem + 1) = 2048 →
      bs.length = 64 * (rem + 1) →
      bufPtr.toNat + 2048 ≤ 2 ^ 64 →
      rb.x22 = bufPtr →
      rb.x8 = BitVec.ofNat 64 off →
      (∀ rb' : MachineRegs,
        CalleeSavedPreserved { rb with x21 := 1#64 } rb' →
        Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x250#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo (bufPtr + BitVec.ofNat 64 off) .full (swapAdjacentPairs bs) ∗ R)
          post) →
      Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x21c#64)
        (ctx ∗ regsOwn rb ∗ ptsTo (bufPtr + BitVec.ofNat 64 off) .full bs ∗ R) post := by
  intro rem
  induction rem with
  | zero =>
    intro off bufPtr bs rb R post hoff hlen hbnd hx22 hx8 hcont
    have hbs64 : bs.length = 64 := by omega
    have hp_bnd : (bufPtr + BitVec.ofNat 64 off).toNat + 64 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := off) (n2 := 64) (by omega)
    exact flip_es_simd_step_ok hcode off bufPtr (bufPtr + BitVec.ofNat 64 off) bs rb R
      (by omega) rfl hp_bnd hbs64 hx22 hx8
      (fun _ rb' hcs => hcont rb' hcs)
      (fun hlt => by omega)
  | succ rem ih =>
    intro off bufPtr bs rb R post hoff hlen hbnd hx22 hx8 hcont
    set head64 := bs.take 64; set rest := bs.drop 64
    have hhead_len : head64.length = 64 := by simp [head64, hlen]
    have hrest_len : rest.length = 64 * (rem + 1) := by simp [rest, hlen]; omega
    set curPtr := bufPtr + BitVec.ofNat 64 off
    have hp_bnd : curPtr.toNat + 64 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := off) (n2 := 64) (by omega)
    have hp_next : curPtr + 64#64 = bufPtr + BitVec.ofNat 64 (off + 64) := by
      dsimp only [curPtr]; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofNat 64 off).toNat = off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h2 : (64#64).toNat = 64 := rfl
      rw [BitVec.toNat_add, h1, h2, Nat.mod_eq_of_lt (by omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbs_split : ptsTo curPtr .full bs =
        (ptsTo curPtr .full head64 ∗ ptsTo (curPtr + 64#64) .full rest) := by
      conv_lhs => rw [← List.take_append_drop 64 bs]
      change ptsTo curPtr .full (head64 ++ rest) = _
      rw [ptsTo_append (by rw [hhead_len, hrest_len]; omega), hhead_len]
    rw [hbs_split]
    refine Reaches.mono_pre
      (by sep_perm :
        (ctx ∗ regsOwn rb ∗ (ptsTo curPtr .full head64 ∗ ptsTo (curPtr + 64#64) .full rest) ∗ R) ⊢
        (ctx ∗ regsOwn rb ∗ ptsTo curPtr .full head64 ∗ (ptsTo (curPtr + 64#64) .full rest ∗ R))) ?_
    refine flip_es_simd_step_ok hcode off bufPtr curPtr head64 rb
      (ptsTo (curPtr + 64#64) .full rest ∗ R)
      (by omega) rfl hp_bnd hhead_len hx22 hx8
      (fun heq => by omega) ?_
    intro _ rb_mid hcs_mid hx22_mid hx8_mid
    rw [hp_next]
    refine Reaches.mono_pre ?_
      (ih (off + 64) bufPtr rest rb_mid (ptsTo curPtr .full (swapAdjacentPairs head64) ∗ R)
        (by omega) hrest_len hbnd hx22_mid hx8_mid ?_)
    · sep_perm
    · intro rb' hcs_rec
      have hcs0 : CalleeSavedPreserved { rb with x21 := 1#64 } rb' :=
        cs_patch_21 hcs_mid hcs_rec
      have hjoin_all :
          (ptsTo curPtr .full (swapAdjacentPairs head64) ∗
           ptsTo (bufPtr + BitVec.ofNat 64 (off + 64)) .full (swapAdjacentPairs rest)) =
          ptsTo curPtr .full (swapAdjacentPairs bs) := by
        rw [← hp_next]
        have hbs_eq : bs = head64 ++ rest := (List.take_append_drop 64 bs).symm
        conv_rhs => rw [hbs_eq, swapAdjacentPairs_append_even head64 rest (by rw [hhead_len])]
        have shl : (swapAdjacentPairs head64).length = 64 := by
          rw [swapAdjacentPairs_length, hhead_len]
        have srl : (swapAdjacentPairs rest).length = 64 * (rem + 1) := by
          rw [swapAdjacentPairs_length, hrest_len]
        rw [ptsTo_append (by rw [shl, srl]; omega), shl]
      refine Reaches.mono_pre ?_ (hcont rb' hcs0)
      rw [← hjoin_all]; sep_perm

end LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Flip
