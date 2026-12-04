/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase

/-!
# SPQR v1.6.0 `States::from_pb` Framing, Branch, & Unpacking Combinators (`StatesFromPbUtil`)

Shared `CsAboveX22` join-point register invariants, `sym_branch` boolean condition lemmas,
and position-independent `Reaches` sub-resource rewrite/materialization helpers for
`StatesFromPb*` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbUtil

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (Authenticator ProtoAuthenticator)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  DropVecSlot leBytes64_length leBytes128_pair64 ptsTo_leBytes64_pair
  ofNat64_eq_iff_of_lt ofNat64_eq_zero_iff_of_lt add_ofNat_bound
  bupd_rest cmn_minus1_iff pack_byteVec_hdr
)

/-! ## 1. `CsAboveX22` Register Preservation & `sym_branch` Decoders -/

/-- `x23..x28` and `d8..d15` preserved relative to `rb0` (for frames saving `x19..x22, x29, x30`). -/
@[expose] def CsAboveX22 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x29 := rb.x29, sp := rb.sp } rb

theorem regs_with_sp_x19 {rb : MachineRegs} {sp x19 : BitVec 64}
    (hsp : rb.sp = sp) (hx19 : rb.x19 = x19) :
    rb = { rb with sp := sp, x19 := x19 } := by
  cases rb; subst hsp hx19; rfl

theorem regs_with_sp_x19_x0 {rb : MachineRegs} {sp x19 x0 : BitVec 64}
    (hsp : rb.sp = sp) (hx19 : rb.x19 = x19) (hx0 : rb.x0 = x0) :
    rb = { rb with sp := sp, x19 := x19, x0 := x0 } := by
  cases rb; subst hsp hx19 hx0; rfl

theorem csAboveX22_step {rb0 rb : MachineRegs} (h : CsAboveX22 rb0 rb) (rb' : MachineRegs)
    (h23 : rb'.x23 = rb.x23 := by rfl) (h24 : rb'.x24 = rb.x24 := by rfl)
    (h25 : rb'.x25 = rb.x25 := by rfl) (h26 : rb'.x26 = rb.x26 := by rfl)
    (h27 : rb'.x27 = rb.x27 := by rfl) (h28 : rb'.x28 = rb.x28 := by rfl)
    (hd8 : rb'.simd.v8.truncate 64 = rb.simd.v8.truncate 64 := by rfl)
    (hd9 : rb'.simd.v9.truncate 64 = rb.simd.v9.truncate 64 := by rfl)
    (hd10 : rb'.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl)
    (hd11 : rb'.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl)
    (hd12 : rb'.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl)
    (hd13 : rb'.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl)
    (hd14 : rb'.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl)
    (hd15 : rb'.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl) :
    CsAboveX22 rb0 rb' :=
  { x23_eq := h23.trans h.x23_eq, x24_eq := h24.trans h.x24_eq
    x25_eq := h25.trans h.x25_eq, x26_eq := h26.trans h.x26_eq
    x27_eq := h27.trans h.x27_eq, x28_eq := h28.trans h.x28_eq
    d8_eq := hd8.trans h.d8_eq, d9_eq := hd9.trans h.d9_eq
    d10_eq := hd10.trans h.d10_eq, d11_eq := hd11.trans h.d11_eq
    d12_eq := hd12.trans h.d12_eq, d13_eq := hd13.trans h.d13_eq
    d14_eq := hd14.trans h.d14_eq, d15_eq := hd15.trans h.d15_eq }

theorem csAboveX22_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX22 rb0 rb) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX22 rb rb_call := by exact {}) :
    CsAboveX22 rb0 rb_ret :=
  csAboveX22_step
    (csAboveX22_step h rb_call hpre.x23_eq hpre.x24_eq hpre.x25_eq hpre.x26_eq
      hpre.x27_eq hpre.x28_eq hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq
      hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq)
    rb_ret hcs.x23_eq hcs.x24_eq hcs.x25_eq hcs.x26_eq hcs.x27_eq hcs.x28_eq
    hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq

theorem csAboveX22_after_call {rb0 rb rb_pre rb_ret rb_post : MachineRegs}
    (h : CsAboveX22 rb0 rb) (hcs : CalleeSavedPreserved rb_pre rb_ret)
    (hp23 : rb_pre.x23 = rb.x23 := by rfl) (hp24 : rb_pre.x24 = rb.x24 := by rfl)
    (hp25 : rb_pre.x25 = rb.x25 := by rfl) (hp26 : rb_pre.x26 = rb.x26 := by rfl)
    (hp27 : rb_pre.x27 = rb.x27 := by rfl) (hp28 : rb_pre.x28 = rb.x28 := by rfl)
    (hpd8 : rb_pre.simd.v8.truncate 64 = rb.simd.v8.truncate 64 := by rfl)
    (hpd9 : rb_pre.simd.v9.truncate 64 = rb.simd.v9.truncate 64 := by rfl)
    (hpd10 : rb_pre.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl)
    (hpd11 : rb_pre.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl)
    (hpd12 : rb_pre.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl)
    (hpd13 : rb_pre.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl)
    (hpd14 : rb_pre.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl)
    (hpd15 : rb_pre.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl)
    (hq23 : rb_post.x23 = rb_pre.x23 := by rfl) (hq24 : rb_post.x24 = rb_pre.x24 := by rfl)
    (hq25 : rb_post.x25 = rb_pre.x25 := by rfl) (hq26 : rb_post.x26 = rb_pre.x26 := by rfl)
    (hq27 : rb_post.x27 = rb_pre.x27 := by rfl) (hq28 : rb_post.x28 = rb_pre.x28 := by rfl)
    (hqd8 : rb_post.simd.v8 = rb_ret.simd.v8 := by rfl)
    (hqd9 : rb_post.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hqd10 : rb_post.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hqd11 : rb_post.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hqd12 : rb_post.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hqd13 : rb_post.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hqd14 : rb_post.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hqd15 : rb_post.simd.v15 = rb_ret.simd.v15 := by rfl) :
    CsAboveX22 rb0 rb_post :=
  csAboveX22_step
    (csAboveX22_step h rb_pre hp23 hp24 hp25 hp26 hp27 hp28
      hpd8 hpd9 hpd10 hpd11 hpd12 hpd13 hpd14 hpd15)
    rb_post hq23 hq24 hq25 hq26 hq27 hq28
    (by rw [hqd8]; exact hcs.d8_eq) (by rw [hqd9]; exact hcs.d9_eq)
    (by rw [hqd10]; exact hcs.d10_eq) (by rw [hqd11]; exact hcs.d11_eq)
    (by rw [hqd12]; exact hcs.d12_eq) (by rw [hqd13]; exact hcs.d13_eq)
    (by rw [hqd14]; exact hcs.d14_eq) (by rw [hqd15]; exact hcs.d15_eq)

theorem jump_join {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q) post) (h : P ⊢ Q) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) h)) hk

theorem cbz_zero_of_lt {n : Nat} (hn : n < 2 ^ 63)
    (h : (BitVec.ofNat 64 n == 0#64) = true) : n = 0 :=
  (ofNat64_eq_zero_iff_of_lt hn).mp (beq_iff_eq.mp h)

theorem cbz_ne_zero {n : Nat} (h : (BitVec.ofNat 64 n == 0#64) = false) : n ≠ 0 := by
  rintro rfl; simp at h

theorem cbnz_ne_zero {n : Nat} (h : (BitVec.ofNat 64 n != 0#64) = true) : n ≠ 0 := by
  rintro rfl; simp at h

theorem cbnz_zero_of_lt {n : Nat} (hn : n < 2 ^ 63)
    (h : (BitVec.ofNat 64 n != 0#64) = false) : n = 0 := by
  simp only [bne_eq_false_iff_eq] at h
  exact (ofNat64_eq_zero_iff_of_lt hn).mp h

theorem cmp_bne_ne {n k : Nat} {imm : BitVec 64}
    (h : (BitVec.ofNat 64 n != imm) = true)
    (himm : imm = BitVec.ofNat 64 k := by rfl) : n ≠ k := by
  rintro rfl; subst himm; simp at h

theorem cmp_bne_eq_of_lt {n k : Nat} {imm : BitVec 64}
    (hn : n < 2 ^ 63) (hk : k < 2 ^ 63)
    (h : (BitVec.ofNat 64 n != imm) = false)
    (himm : imm = BitVec.ofNat 64 k := by rfl) : n = k := by
  subst himm
  simp only [bne_eq_false_iff_eq] at h
  exact (ofNat64_eq_iff_of_lt hn hk).mp h

theorem cmn_minus1_beq_iff (w : BitVec 64) :
    (w + 1#64 == 0#64) = true ↔ w = vecNoneNicheWord :=
  (beq_iff_eq (a := w + 1#64) (b := 0#64)).trans (cmn_minus1_iff w)

/-! ## 2. Position-Independent `Reaches` Sub-Resource Combinators -/

theorem pure_sepConj_eq_exists (φ : Prop) (Q : SepProp) :
    (⌜φ⌝ ∗ Q) = (∃ₛ _ : φ, Q) :=
  Entails.antisymm
    (pure_sepConj_elim_left fun h => sepExists_intro (fun _ : φ => Q) h)
    (sepExists_elim fun h => pure_sepConj_intro_left h Entails.rfl)

theorem reaches_bupd_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hsub : A ⊢ |==> B) (hperm : P ⊢ A ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ B ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  bupd_rest (B ∗ R)
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R hsub) (bupd_frame_r B R)))
    hk

theorem reaches_rw_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hsub : A ⊢ B) (hperm : P ⊢ A ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ B ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb)
      (Entails.trans hperm (sepConj_mono_left R hsub))))
    hk

theorem reaches_merge_uninit_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P R : SepProp}
    (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr (m + n) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  reaches_rw_in (Entails.of_eq (ptsToUninit_add h).symm) hperm hk

theorem open_dropVecSlot_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64)
    (hperm : P ⊢ DropVecSlot m hdrPtr ∗ R)
    (hk : ∀ (cap : Nat) (bufPtr lenWord : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
            ptsToU64 (hdrPtr + 16#64) .full lenWord ∗
            (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ m.Block bufPtr cap)) ∗
          R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  unfold DropVecSlot
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun cap => ?_
  refine Reaches.exists_left fun bufPtr => ?_
  refine Reaches.exists_left fun lenWord => ?_
  refine Reaches.exists_left fun ⟨h24, h63, hne, hbnd⟩ => ?_
  exact hk cap bufPtr lenWord h24 h63 hne hbnd

theorem open_byteVec_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ SpqrByteVecOwn m.Block hdrPtr .full bs ∗ R)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
            ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
            (if cap = 0 then emp
             else ptsTo bufPtr .full bs ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
               m.Block bufPtr cap)) ∗
          R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  unfold SpqrByteVecOwn
  simp only [↓reduceIte, pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun cap => ?_
  refine Reaches.exists_left fun bufPtr => ?_
  refine Reaches.exists_left fun ⟨h24, hle, h63, hne, hbnd⟩ => ?_
  exact hk cap bufPtr h24 hle h63 hne hbnd

theorem split_out_err (outPtr : BitVec 64) (total tailLen : Nat)
    (htot : total ≤ 2 ^ 64) (heq : 32 + tailLen = total) :
    ptsToUninit outPtr total =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        ptsToUninit (outPtr + 9#64) 23 ∗ ptsToUninit (outPtr + 0x20#64) tailLen) := by
  subst heq
  rw [ptsToUninit_add (m := 32) (n := tailLen) htot,
    ptsToUninit_add (addr := outPtr) (m := 8) (n := 24) (by omega),
    ptsToUninit_add (addr := outPtr + 8#64) (m := 1) (n := 23) (by omega)]
  have h9 : (outPtr + 8#64) + 1#64 = outPtr + 9#64 := by rw [BitVec.add_assoc]; rfl
  rw [h9]; simp only [sepConj_assoc]

theorem materialize_err_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (outPtr : BitVec 64) (total tailLen : Nat)
    (htot : total ≤ 2 ^ 64) (heq : 32 + tailLen = total)
    (hperm : P ⊢ ptsToUninit outPtr total ∗ R)
    (hk : ∀ (bs23 tail : List (BitVec 8)), bs23.length = 23 → tail.length = tailLen →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
            ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ∗
          R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine reaches_rw_in (Entails.of_eq (split_out_err outPtr total tailLen htot heq)) hperm ?_
  have hp1 : (ctx ∗ regsOwn rb ∗
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        ptsToUninit (outPtr + 9#64) 23 ∗ ptsToUninit (outPtr + 0x20#64) tailLen) ∗ R) =
      (ptsToUninit (outPtr + 9#64) 23 ∗ (ptsToUninit (outPtr + 0x20#64) tailLen ∗
        (ctx ∗ regsOwn rb ∗ ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ R))) := by
    sep_perm
  rw [hp1]
  refine Reaches.materialize_uninit (outPtr + 9#64) 23 fun bs23 h23 => ?_
  have hp2 : (ptsTo (outPtr + 9#64) .full bs23 ∗ (ptsToUninit (outPtr + 0x20#64) tailLen ∗
      (ctx ∗ regsOwn rb ∗ ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ R))) =
      (ptsToUninit (outPtr + 0x20#64) tailLen ∗ (ptsTo (outPtr + 9#64) .full bs23 ∗
        (ctx ∗ regsOwn rb ∗ ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ R))) := by
    sep_perm
  rw [hp2]
  refine Reaches.materialize_uninit (outPtr + 0x20#64) tailLen fun tail htail => ?_
  have hp3 : (ptsTo (outPtr + 0x20#64) .full tail ∗ (ptsTo (outPtr + 9#64) .full bs23 ∗
      (ctx ∗ regsOwn rb ∗ ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ R))) =
      (ctx ∗ regsOwn rb ∗
        (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
          ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ∗
        R) := by sep_perm
  rw [hp3]; exact hk bs23 tail h23 htail

theorem open_optProtoAuth_none_in {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hperm : P ⊢ OptProtoAuthenticatorOwn block ptr .full none ∗ R)
    (hk : ∀ tail : List (BitVec 8),
      ptr.toNat + 0x30 ≤ 2 ^ 64 → tail.length = 40 →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ∗
          R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  unfold OptProtoAuthenticatorOwn
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun tail => ?_
  refine Reaches.exists_left fun ⟨hbnd, hlen⟩ => ?_
  exact hk tail hbnd hlen

theorem open_protoAuth_in {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (a : ProtoAuthenticator)
    (hperm : P ⊢ ProtoAuthenticatorOwn block ptr .full a ∗ R)
    (hk : ptr.toNat + 0x30 ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (SpqrByteVecOwn block ptr .full a.rootKey ∗
            SpqrByteVecOwn block (ptr + 24#64) .full a.macKey) ∗
          R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  unfold ProtoAuthenticatorOwn
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun hbnd => ?_
  exact hk hbnd

theorem open_auth_in {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (auth : Authenticator)
    (hperm : P ⊢ AuthenticatorOwn block ptr .full auth ∗ R)
    (hk : ptr.toNat + 0x30 ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (SpqrByteVecOwn block ptr .full auth.rootKey ∗
            SpqrByteVecOwn block (ptr + 24#64) .full auth.macKey) ∗
          R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  unfold AuthenticatorOwn
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun hbnd => ?_
  exact hk hbnd

theorem open_authCall_post_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64) (dq : Dfrac) (a : ProtoAuthenticator)
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (hperm : P ⊢
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        AuthenticatorOwn m.Block outPtr .full (Authenticator.fromPb a) ∗
        ProtoAuthenticatorOwn m.Block pbPtr dq a ∗
        m.Heap physAfter slotsAfter) ∗ R)
    (hk : ∀ pa1 sa1 : Nat,
      physAvail - physNeed ≤ pa1 → slotsAvail - slotsNeed ≤ sa1 →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (AuthenticatorOwn m.Block outPtr .full (Authenticator.fromPb a) ∗
            ProtoAuthenticatorOwn m.Block pbPtr dq a ∗
            m.Heap pa1 sa1) ∗
          R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa1 => ?_
  refine Reaches.exists_left fun sa1 => ?_
  refine Reaches.exists_left fun ⟨hpa1, hsa1⟩ => ?_
  exact hk pa1 sa1 hpa1 hsa1

theorem forget_optNiche_none (ptr w : BitVec 64) (tail : List (BitVec 8)) (sz : Nat)
    (hsz : sz ≤ 2 ^ 64) (heq : 8 + tail.length = sz) :
    (ptsToU64 ptr .full w ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> ptsToUninit ptr sz := by
  have hm : ptsTo ptr .full (leBytes64 w ++ tail) =
      (ptsToU64 ptr .full w ∗ ptsTo (ptr + 8#64) .full tail) := by
    rw [ptsTo_append (by simp; omega), leBytes64_length]; rfl
  have hlen : (leBytes64 w ++ tail).length = sz := by simp [heq]
  rw [← hm]; simpa [hlen] using ptsTo_uninit_of_full ptr (leBytes64 w ++ tail)

theorem forget_optProtoAuth_none (ptr : BitVec 64) (tail : List (BitVec 8))
    (hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) (htail : tail.length = 40) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> ptsToUninit ptr 0x30 := by
  have _ := hbnd
  exact forget_optNiche_none ptr vecNoneNicheWord tail 0x30 (by decide) (by omega)

theorem forget_u64 (addr : BitVec 64) (w : BitVec 64) :
    ptsToU64 addr .full w ⊢ |==> ptsToUninit addr 8 :=
  ptsTo_uninit_of_full addr (leBytes64 w)

theorem forget_merge_u64_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (base : BitVec 64) (m : Nat) (w : BitVec 64) (h : m + 8 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToUninit base m ∗ ptsToU64 (base + BitVec.ofNat 64 m) .full w) ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit base (m + 8) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine reaches_bupd_in
    (Entails.trans
      (sepConj_mono_right (ptsToUninit base m) (forget_u64 (base + BitVec.ofNat 64 m) w))
      (Carbon.bupd_frame_l (ptsToUninit base m) _))
    hperm ?_
  rw [← ptsToUninit_add h]
  exact hk

theorem split_ptsTo128 (addr : BitVec 64) (hi lo : BitVec 64) :
    ptsTo addr .full (leBytes128 (hi ++ lo)) =
      (ptsToU64 addr .full lo ∗ ptsToU64 (addr + 8#64) .full hi) := by
  rw [leBytes128_pair64, ptsTo_leBytes64_pair]

theorem split_ptsTo256 (addr : BitVec 64) (q0 q1 : BitVec 128) :
    ptsTo addr .full (leBytes128 q0 ++ leBytes128 q1) =
      (ptsTo addr .full (leBytes128 q0) ∗ ptsTo (addr + 16#64) .full (leBytes128 q1)) := by
  have h128 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := fun _ => by simp [leBytes128]
  rw [ptsTo_append (by rw [h128, h128]; decide), h128]

theorem split_ptsTo64_pair (addr : BitVec 64) (w0 w1 : BitVec 64) :
    ptsTo addr .full (leBytes64 w0 ++ leBytes64 w1) =
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) :=
  ptsTo_leBytes64_pair addr .full w0 w1

theorem merge_4u64 (addr : BitVec 64) (w0 w1 w2 w3 : BitVec 64) :
    (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗
      ptsToU64 (addr + 16#64) .full w2 ∗ ptsToU64 (addr + 24#64) .full w3) ⊢
      ptsTo addr .full (leBytes128 (w1 ++ w0) ++ leBytes128 (w3 ++ w2)) := by
  simp only [split_ptsTo256, split_ptsTo128, BitVec.add_assoc]
  sep_perm

theorem pack_auth_hdrs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (auth : Authenticator)
    (capOrk : Nat) (bufOrk : BitVec 64) (capOmk : Nat) (bufOmk : BitVec 64)
    (ho48 : outPtr.toNat + 48 ≤ 2 ^ 64)
    (hork_le : auth.rootKey.length ≤ capOrk) (hork63 : capOrk < 2 ^ 63)
    (hork_ne : bufOrk ≠ 0#64) (hork_bnd : bufOrk.toNat + capOrk ≤ 2 ^ 64)
    (homk_le : auth.macKey.length ≤ capOmk) (homk63 : capOmk < 2 ^ 63)
    (homk_ne : bufOmk ≠ 0#64) (homk_bnd : bufOmk.toNat + capOmk ≤ 2 ^ 64) :
    (ptsToU64 outPtr .full (BitVec.ofNat 64 capOrk) ∗
      ptsToU64 (outPtr + 8#64) .full bufOrk ∗
      ptsToU64 (outPtr + 0x10#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
      (if capOrk = 0 then emp
       else ptsTo bufOrk .full auth.rootKey ∗
         ptsToUninit (bufOrk + BitVec.ofNat 64 auth.rootKey.length) (capOrk - auth.rootKey.length) ∗
         m.Block bufOrk capOrk) ∗
      ptsToU64 (outPtr + 0x18#64) .full (BitVec.ofNat 64 capOmk) ∗
      ptsToU64 (outPtr + 0x20#64) .full bufOmk ∗
      ptsToU64 (outPtr + 0x28#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
      (if capOmk = 0 then emp
       else ptsTo bufOmk .full auth.macKey ∗
         ptsToUninit (bufOmk + BitVec.ofNat 64 auth.macKey.length) (capOmk - auth.macKey.length) ∗
         m.Block bufOmk capOmk)) ⊢
      AuthenticatorOwn m.Block outPtr .full auth := by
  have hp_rk := pack_byteVec_hdr m outPtr auth.rootKey capOrk bufOrk
    (by omega) hork_le hork63 hork_ne hork_bnd
  have hp_mk := pack_byteVec_hdr m (outPtr + 24#64) auth.macKey capOmk bufOmk
    (add_ofNat_bound ho48 (by decide)) homk_le homk63 homk_ne homk_bnd
  simp only [BitVec.add_assoc] at hp_rk hp_mk
  unfold AuthenticatorOwn
  refine pure_sepConj_intro_left ho48 ?_
  sep_rw [hp_rk]; sep_rw [hp_mk]; sep_perm

theorem reclaim_ite_buf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block bufPtr cap) ⊢
      |==> (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
  by_cases hc : cap = 0
  · simp only [hc, ↓reduceIte]; exact bupd_intro _
  · simp only [hc, ↓reduceIte]; exact m.reclaim_vec_prefix hle hcap

end LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
