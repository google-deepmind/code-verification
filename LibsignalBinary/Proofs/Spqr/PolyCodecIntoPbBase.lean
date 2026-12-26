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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Shared `into_pb` Helpers (`LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase`)

Shared `Mallocng` budget folds, `REV32`/`REV16` byte-serialization lemmas, stack-scratch reclamation
and separation-logic framing combinators, and the inner `Pt` serialization loop for
`PolyDecoder::into_pb` and `PolyEncoder::into_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU16 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left bupd_frame_l bupd_frame_r
  ptsTo_append ptsToUninit_add ptsToUninit_zero false_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt SortedSetPt u16ToBeBytes
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn
  gf16ListLeBytes ptListLeBytes ptListLeBytes_length
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyDecoderIntoPbAtom ptListLeBytes_cons ptListLeBytes_nil
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropPlacement hdr24_to_uninit cap_ofNat64_eq_zero_iff
)

/-! ## 1. Heap Budget, Framing Combinators, & Shared `d8..d15` Helpers -/

/-- Generic total cost across a sequence of `Vec<u8>` allocations (`0` for empty). -/
@[expose] def intoPbCostGen (cost : Nat → Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => (if r = 0 then 0 else cost r) + intoPbCostGen cost rs

/-- Total `Mallocng` physical-byte cost across a sequence of `Vec<u8>` allocations (`0` for empty). -/
@[expose] def intoPbPhysCost : List Nat → Nat
  | [] => 0
  | r :: rs => (if r = 0 then 0 else mallocPhysCost r) + intoPbPhysCost rs

/-- Total `Mallocng` VA-slot cost across a sequence of `Vec<u8>` allocations (`0` for empty). -/
@[expose] def intoPbSlotsCost : List Nat → Nat
  | [] => 0
  | r :: rs => (if r = 0 then 0 else mallocSlotsCost r) + intoPbSlotsCost rs

theorem intoPbPhysCost_eq_gen : ∀ rs : List Nat, intoPbPhysCost rs = intoPbCostGen mallocPhysCost rs
  | [] => rfl
  | r :: rs => by simp [intoPbPhysCost, intoPbCostGen, intoPbPhysCost_eq_gen rs]

theorem intoPbSlotsCost_eq_gen : ∀ rs : List Nat, intoPbSlotsCost rs = intoPbCostGen mallocSlotsCost rs
  | [] => rfl
  | r :: rs => by simp [intoPbSlotsCost, intoPbCostGen, intoPbSlotsCost_eq_gen rs]

/-- Byte lengths `4 * s.vec.length` allocated by `PolyDecoder::into_pb` for each `SortedSet<Pt>`. -/
@[expose] def decIntoPbReqs (pts : List SortedSetPt) : List Nat :=
  pts.map (fun s => s.vec.length * 4)

/-- Placement obligations for `PolyDecoder::into_pb` (all `by decide` on `LibsignalCliBinPlacement`). -/
structure DecIntoPbPlacement (pl : LinkPlacement) : Prop extends SpqrDropPlacement pl where
  ven_dec_into_pb : ∀ off ∈ ([0x30, 0x3c, 0xa4, 0xb0, 0x15c] : List Nat),
    pl.veneerAt polyDecoderIntoPbAtom.id off = none := by decide

theorem mono_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest Q_rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post)
    (hmono : P_rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hmono)) hreach

/-- Apply a bupd `hb : P ⊢ |==> Q` anywhere beneath `ctx ∗ regsOwn rb`, inferring residual `Rest`. -/
theorem reaches_bupd_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {Pre P Q Rest : SepProp} {post : BitVec 64 → SepProp}
    (hb : P ⊢ |==> Q) (hpre : Pre ⊢ P ∗ Rest)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ Pre) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hpre))
    (Reaches.bupd_left
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
        (Entails.trans (sepConj_mono_left Rest hb) (bupd_frame_r Q Rest))))
        (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))) hk)

/-- Materialize `ptsToUninit addr n` anywhere beneath `ctx ∗ regsOwn rb`, inferring residual `Rest`. -/
theorem reaches_materialize_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {Pre Rest : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (n : Nat) (hpre : Pre ⊢ ptsToUninit addr n ∗ Rest)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr .full bs ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ Pre) post :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpre)) (by sep_perm))
    (Reaches.materialize_uninit addr n fun bs hbs =>
      Reaches.mono_pre (by sep_perm) (hk bs hbs))

/-- Unpack `SpqrFlatVecOwn block elemSize align hdrPtr .full data` anywhere beneath `ctx ∗ regsOwn rb`. -/
theorem reaches_unpack_flatVec_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {Pre Rest : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (elemSize align : Nat) (hdrPtr : BitVec 64)
    (data : List (BitVec 8))
    (hpre : Pre ⊢ SpqrFlatVecOwn block elemSize align hdrPtr .full data ∗ Rest)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 →
      data.length = (data.length / elemSize) * elemSize →
      data.length / elemSize ≤ cap →
      cap < 2 ^ 63 → cap * elemSize < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat % align = 0 →
      bufPtr.toNat + cap * elemSize ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 (data.length / elemSize)) ∗
          (if cap = 0 then emp
           else ptsTo bufPtr .full data ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 ((data.length / elemSize) * elemSize))
               ((cap - data.length / elemSize) * elemSize) ∗
             block bufPtr (cap * elemSize)) ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ Pre) post := by
  have hpulled : (ctx ∗ regsOwn rb ∗ Pre) ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
          data.length = (data.length / elemSize) * elemSize ∧
          data.length / elemSize ≤ cap ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % align = 0 ∧
          bufPtr.toNat + cap * elemSize ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗
          ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 (data.length / elemSize)) ∗
          (if cap = 0 then emp
           else ptsTo bufPtr .full data ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 ((data.length / elemSize) * elemSize))
               ((cap - data.length / elemSize) * elemSize) ∗
             block bufPtr (cap * elemSize)) ∗ Rest) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpre)) ?_
    unfold SpqrFlatVecOwn
    simp only [↓reduceIte, sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr); sep_perm
  exact Reaches.mono_pre hpulled
    (Reaches.exists_left fun cap => Reaches.exists_left fun bufPtr =>
      Reaches.pure_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => hk cap bufPtr h1 h2 h3 h4 h5 h6 h7 h8)

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

abbrev ptrOfNeZero {p : BitVec 64} (_ : p ≠ 0#64) : BitVec 64 := p

/-- Callee-saved SIMD low-64-bit tuple `d8 .. d15`, insensitive to GPR and `v0 .. v7` updates. -/
abbrev d8To15 (r : MachineRegs) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (r.simd.v8.truncate 64, r.simd.v9.truncate 64, r.simd.v10.truncate 64, r.simd.v11.truncate 64,
   r.simd.v12.truncate 64, r.simd.v13.truncate 64, r.simd.v14.truncate 64, r.simd.v15.truncate 64)

theorem d8To15_of_cs {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    d8To15 post = d8To15 pre :=
  Prod.ext h.d8_eq (Prod.ext h.d9_eq (Prod.ext h.d10_eq (Prod.ext h.d11_eq
    (Prod.ext h.d12_eq (Prod.ext h.d13_eq (Prod.ext h.d14_eq h.d15_eq))))))

theorem cs_of_d8To15 {pre post : MachineRegs} (hd : d8To15 post = d8To15 pre)
    (hx19 : post.x19 = pre.x19 := by rfl) (hx20 : post.x20 = pre.x20 := by rfl)
    (hx21 : post.x21 = pre.x21 := by rfl) (hx22 : post.x22 = pre.x22 := by rfl)
    (hx23 : post.x23 = pre.x23 := by rfl) (hx24 : post.x24 = pre.x24 := by rfl)
    (hx25 : post.x25 = pre.x25 := by rfl) (hx26 : post.x26 = pre.x26 := by rfl)
    (hx27 : post.x27 = pre.x27 := by rfl) (hx28 : post.x28 = pre.x28 := by rfl)
    (hx29 : post.x29 = pre.x29 := by rfl) (hsp : post.sp = pre.sp := by rfl) :
    CalleeSavedPreserved pre post :=
  ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
   congrArg (·.1) hd, congrArg (·.2.1) hd, congrArg (·.2.2.1) hd, congrArg (·.2.2.2.1) hd,
   congrArg (·.2.2.2.2.1) hd, congrArg (·.2.2.2.2.2.1) hd,
   congrArg (·.2.2.2.2.2.2.1) hd, congrArg (·.2.2.2.2.2.2.2) hd⟩

theorem spqrByteVecSliceOwn_cons (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : AtomSep.Dfrac) (v : List (BitVec 8))
    (vs : List (List (BitVec 8))) :
    SpqrByteVecSliceOwn block basePtr dq (v :: vs) =
      (SpqrByteVecOwn block basePtr dq v ∗ SpqrByteVecSliceOwn block (basePtr + 24#64) dq vs) :=
  rfl

theorem ubfm_ite_true (a b : BitVec 64) :
    (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true then a else b) = a :=
  rfl

theorem off24_add8 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (k * 24)) + 8#64 = base + BitVec.ofNat 64 (k * 24 + 8) := by
  rw [BitVec.add_assoc]; congr 1; simp [BitVec.ofNat_add]

theorem off24_add16 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (k * 24)) + 16#64 = base + BitVec.ofNat 64 (k * 24 + 16) := by
  rw [BitVec.add_assoc]; congr 1; simp [BitVec.ofNat_add]

theorem uninit24_split_slot (outerBuf : BitVec 64) (k : Nat) :
    ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 =
      (ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 16 ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24 + 16)) 8) := by
  rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
    show BitVec.ofNat 64 16 = 16#64 from rfl, off24_add16 outerBuf k]

theorem fold_out_byteVec_empty_gen (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64)
    (hbnd : slotPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full 0#64 ∗ ptsToU64 (slotPtr + 8#64) .full 1#64 ∗
      ptsToU64 (slotPtr + 16#64) .full 0#64) ⊢ SpqrByteVecOwn block slotPtr .full [] := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [List.length_nil, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hbnd, Nat.le_refl 0, by decide, by decide, by change 1 + 0 ≤ 2 ^ 64; decide⟩ (by sep_perm)

theorem fold_out_byteVec_nonempty_gen (block : BitVec 64 → Nat → SepProp)
    (slotPtr innerBuf : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hlen : bs.length = n) (hbnd : slotPtr.toNat + 24 ≤ 2 ^ 64)
    (hne0 : n ≠ 0) (hlt63 : n < 2 ^ 63) (hne_in : innerBuf ≠ 0#64)
    (hbnd_in : innerBuf.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 n) ∗ ptsToU64 (slotPtr + 8#64) .full innerBuf ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
      ptsTo innerBuf .full bs ∗ block innerBuf n) ⊢ SpqrByteVecOwn block slotPtr .full bs := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ n)
  refine Entails.trans ?_ (sepExists_intro _ innerBuf)
  rw [hlen]; simp only [hne0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]
  exact pure_sepConj_intro_left ⟨hbnd, Nat.le_refl _, hlt63, hne_in, hbnd_in⟩ (by sep_perm)

theorem fold_src_flatVec_empty_gen (block : BitVec 64 → Nat → SepProp)
    (elemSize align : Nat) (slotPtr srcBuf : BitVec 64) (cap_s : Nat) (data : List (BitVec 8))
    (hdata0 : data.length = 0) (hhdr : slotPtr.toNat + 24 ≤ 2 ^ 64)
    (hcap63 : cap_s < 2 ^ 63) (hreq63 : cap_s * elemSize < 2 ^ 63)
    (hne : srcBuf ≠ 0#64) (hal : srcBuf.toNat % align = 0)
    (hbnd : srcBuf.toNat + cap_s * elemSize ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap_s) ∗ ptsToU64 (slotPtr + 8#64) .full srcBuf ∗
      ptsToU64 (slotPtr + 16#64) .full 0#64 ∗
      (if cap_s = 0 then emp
       else ptsTo srcBuf .full data ∗
         ptsToUninit (srcBuf + BitVec.ofNat 64 (0 * elemSize)) ((cap_s - 0) * elemSize) ∗
         block srcBuf (cap_s * elemSize))) ⊢ SpqrFlatVecOwn block elemSize align slotPtr .full data := by
  unfold SpqrFlatVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap_s)
  refine Entails.trans ?_ (sepExists_intro _ srcBuf)
  rw [hdata0]; simp only [Nat.zero_div, Nat.zero_mul, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hhdr, trivial, Nat.zero_le _, hcap63, hreq63, hne, hal, hbnd⟩ (by sep_perm)

theorem fold_src_flatVec_nonempty_gen (block : BitVec 64 → Nat → SepProp)
    (elemSize align : Nat) (slotPtr srcBuf : BitVec 64) (cap_s len : Nat) (data : List (BitVec 8))
    (hdata_len : data.length = len * elemSize) (helem_pos : 0 < elemSize)
    (hhdr : slotPtr.toNat + 24 ≤ 2 ^ 64) (hcap_ne : cap_s ≠ 0) (hle : len ≤ cap_s)
    (hcap63 : cap_s < 2 ^ 63) (hreq63 : cap_s * elemSize < 2 ^ 63)
    (hne : srcBuf ≠ 0#64) (hal : srcBuf.toNat % align = 0)
    (hbnd : srcBuf.toNat + cap_s * elemSize ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap_s) ∗ ptsToU64 (slotPtr + 8#64) .full srcBuf ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 len) ∗
      ptsTo srcBuf .full data ∗
      ptsToUninit (srcBuf + BitVec.ofNat 64 (len * elemSize)) ((cap_s - len) * elemSize) ∗
      block srcBuf (cap_s * elemSize)) ⊢ SpqrFlatVecOwn block elemSize align slotPtr .full data := by
  unfold SpqrFlatVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap_s)
  refine Entails.trans ?_ (sepExists_intro _ srcBuf)
  have hdiv : data.length / elemSize = len := by rw [hdata_len, Nat.mul_div_cancel _ helem_pos]
  rw [hdiv]; simp only [hcap_ne, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hhdr, hdata_len, hle, hcap63, hreq63, hne, hal, hbnd⟩ (by sep_perm)

/-! ## 2. Pure Byte-Serialization & Layout Helpers -/

/-- `orr w8, w_y, w_x, lsl #16` followed by `rev w8, w8` and `str w8` serializes `Pt` in big-endian
`[x_hi, x_lo, y_hi, y_lo]` (`Pt.serialize`), matching `Stepper`'s exact 32-bit zero-extended term. -/
theorem leBytes32_rev32_orr_eq_pt_serialize (p : Pt) :
    leBytes32
      ((Arm64.rev32_64
          (((p.y.value.zeroExtend 64 |||
              (p.x.value.zeroExtend 32 <<< 16).zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32) =
      Pt.serialize p := by
  have hinner :
      (p.y.value.zeroExtend 64 ||| (p.x.value.zeroExtend 32 <<< 16).zeroExtend 64).truncate 32 =
        (p.y.value.zeroExtend 32 ||| (p.x.value.zeroExtend 32 <<< 16)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32; simp [BitVec.truncate_eq_setWidth, hi32]
  rw [hinner]; unfold leBytes32 Arm64.rev32_64 Pt.serialize u16ToBeBytes
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb']
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      Nat.zero_add, hi8, show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
      decide_true, Bool.true_and]
    repeat rw [BitVec.getLsbD_append]
    simp only [hi8, show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega,
      show ¬ (16 + i < 8) by omega, show ¬ (16 + i - 8 < 8) by omega, show 16 + i - 8 - 8 = i by omega,
      show ¬ (24 + i < 8) by omega, show ¬ (24 + i - 8 < 8) by omega, show ¬ (24 + i - 8 - 8 < 8) by omega,
      show 24 + i - 8 - 8 - 8 = i by omega, ↓reduceIte,
      BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show i < 64 by omega, show i < 32 by omega, show i < 16 by omega,
      show 8 + i < 64 by omega, show 8 + i < 32 by omega, show 8 + i < 16 by omega,
      show 16 + i < 64 by omega, show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega, show 16 + i - 16 = i by omega,
      show 24 + i < 64 by omega, show 24 + i < 32 by omega, show ¬ (24 + i < 16) by omega, show 24 + i - 16 = 8 + i by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false,
      BitVec.getLsbD_of_ge p.y.value (16 + i) (by omega), BitVec.getLsbD_of_ge p.y.value (24 + i) (by omega),
      Bool.false_or])

theorem ptSerialize_length (p : Pt) : (Pt.serialize p).length = 4 := rfl

theorem flatMap_ptSerialize_length : ∀ xs : List Pt, (xs.flatMap Pt.serialize).length = xs.length * 4
  | [] => rfl
  | _ :: rest => by simp only [List.flatMap_cons, List.length_append, ptSerialize_length, List.length_cons, flatMap_ptSerialize_length rest]; omega

theorem flatMap_u16ToBeBytes_length : ∀ xs : List GF16, (xs.flatMap (fun g => u16ToBeBytes g.value)).length = xs.length * 2
  | [] => rfl
  | g :: rest => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      show (u16ToBeBytes g.value).length = 2 from rfl, flatMap_u16ToBeBytes_length rest]; omega

theorem leBytes128_pair64 (lo hi : BitVec 64) : leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64; rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  unfold leBytes128; rw [hlo, hhi]

theorem out_q0_split (addr w0 w1 : BitVec 64) :
    ptsTo addr .full (leBytes128 (w1 ++ w0)) = (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) := by
  rw [leBytes128_pair64]; unfold ptsToU64; rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; rfl

theorem leBytes64_pair32 (lo hi : BitVec 32) : leBytes64 (hi ++ lo) = leBytes32 lo ++ leBytes32 hi := by
  have hlo (k : Nat) (hk : k < 4) : (hi ++ lo).extractLsb' (k * 8) 8 = lo.extractLsb' (k * 8) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [show k * 8 + i < 32 by omega]
  have hhi (k : Nat) (hk : k < 4) : (hi ++ lo).extractLsb' (32 + k * 8) 8 = hi.extractLsb' (k * 8) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [show ¬ (32 + k * 8 + i < 32) by omega, show 32 + k * 8 + i - 32 = k * 8 + i by omega]
  unfold leBytes64 leBytes32; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨hlo 0 (by decide), hlo 1 (by decide), hlo 2 (by decide), hlo 3 (by decide),
    hhi 0 (by decide), hhi 1 (by decide), hhi 2 (by decide), hhi 3 (by decide)⟩

theorem leBytes64_u8_pad7 (b0 : BitVec 8) (pad : List (BitVec 8)) (hpad : pad.length = 7) :
    ∃ w : BitVec 64, b0 :: pad = leBytes64 w := by
  rcases pad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩⟩
  any_goals simp at hpad
  refine ⟨p6 ++ p5 ++ p4 ++ p3 ++ p2 ++ p1 ++ p0 ++ b0, ?_⟩
  unfold leBytes64; simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb']; repeat rw [BitVec.getLsbD_append]
    simp [hi8, show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega,
      show ¬ (16 + i < 8) by omega, show 16 + i - 8 = 8 + i by omega,
      show ¬ (24 + i < 8) by omega, show 24 + i - 8 = 16 + i by omega,
      show ¬ (32 + i < 8) by omega, show 32 + i - 8 = 24 + i by omega,
      show ¬ (40 + i < 8) by omega, show 40 + i - 8 = 32 + i by omega,
      show ¬ (48 + i < 8) by omega, show 48 + i - 8 = 40 + i by omega,
      show ¬ (56 + i < 8) by omega, show 56 + i - 8 = 48 + i by omega])

theorem leBytes64_u32_pad4 (w32 : BitVec 32) (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    ∃ w : BitVec 64, leBytes32 w32 ++ pad = leBytes64 w := by
  rcases pad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩
  any_goals simp at hpad
  let hi32 : BitVec 32 := p3 ++ p2 ++ p1 ++ p0
  have hhi : leBytes32 hi32 = [p0, p1, p2, p3] := by
    unfold leBytes32; dsimp only [hi32]; simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      apply BitVec.eq_of_getLsbD_eq; intro i hi8
      rw [BitVec.getLsbD_extractLsb']; repeat rw [BitVec.getLsbD_append]
      simp [hi8, show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega,
        show ¬ (16 + i < 8) by omega, show 16 + i - 8 = 8 + i by omega,
        show ¬ (24 + i < 8) by omega, show 24 + i - 8 = 16 + i by omega])
  exact ⟨hi32 ++ w32, by rw [leBytes64_pair32 w32 hi32, hhi]⟩

/-! ## 3. Shared Outer-Loop Arithmetic & Stack Scratch Reclamation -/

theorem bv_mul24_eq (k : Nat) : BitVec.ofNat 64 k * 24#64 = BitVec.ofNat 64 (k * 24) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

theorem bv_lsl2_eq {n : Nat} (_hlt : n * 4 < 2 ^ 63) : BitVec.ofNat 64 n <<< (2 : Nat) = BitVec.ofNat 64 (n * 4) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod]

theorem bv_lsl2_toNat {n : Nat} (hlt : n * 4 < 2 ^ 63) : (BitVec.ofNat 64 (n * 4)).toNat = n * 4 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n * 4 < 2 ^ 64)]

theorem bv_lsl1_eq {n : Nat} (_hlt : n * 2 < 2 ^ 63) : BitVec.ofNat 64 n <<< (1 : Nat) = BitVec.ofNat 64 (n * 2) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod]

theorem bv_lsl1_toNat {n : Nat} (hlt : n * 2 < 2 ^ 63) : (BitVec.ofNat 64 (n * 2)).toNat = n * 2 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n * 2 < 2 ^ 64)]

theorem slot_off24_next (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (k * 24) + 24#64 = base + BitVec.ofNat 64 ((k + 1) * 24) := by
  rw [BitVec.add_assoc, show (k + 1) * 24 = k * 24 + 24 by omega, BitVec.ofNat_add]

theorem outer_split24 {outerBuf : BitVec 64} {k rem : Nat}
    (_hbnd : outerBuf.toNat + 384 ≤ 2 ^ 64) (hk16 : k + rem + 1 = 16) :
    ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) ((rem + 1) * 24) =
      (ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) (rem * 24)) := by
  rw [show (rem + 1) * 24 = 24 + rem * 24 by omega, ptsToUninit_add (by omega),
    show BitVec.ofNat 64 24 = 24#64 from rfl, slot_off24_next outerBuf k]

theorem outer_slot_bnd24 {outerBuf : BitVec 64} {k : Nat}
    (hbnd : outerBuf.toNat + 384 ≤ 2 ^ 64) (hk : k < 16) :
    (outerBuf + BitVec.ofNat 64 (k * 24)).toNat + 24 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k * 24 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : outerBuf.toNat + k * 24 < 2 ^ 64)]; omega

theorem k_ne_16_of_lt {k : Nat} (hk : k < 16) : (BitVec.ofNat 64 k == 16#64) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at ht; change k = 16 at ht; omega

theorem k_succ_eq (k : Nat) : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by rw [BitVec.ofNat_add]

theorem reclaim_hdr24_at (hdrPtr w0 w1 w2 : BitVec 64) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 w0 ++ leBytes64 w1) ∗ ptsToU64 (hdrPtr + 16#64) .full w2) ⊢
      |==> ptsToUninit hdrPtr 24 := by
  have hpair : ptsTo hdrPtr .full (leBytes64 w0 ++ leBytes64 w1) = (ptsToU64 hdrPtr .full w0 ∗ ptsToU64 (hdrPtr + 8#64) .full w1) := by
    unfold ptsToU64; rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; rfl
  rw [hpair]; exact Entails.trans (by sep_perm) (hdr24_to_uninit hdrPtr w0 w1 w2 hbnd)

/-! ## 4. Inner `Pt` Serialization Loop for `PolyDecoder::into_pb` (`0xcc .. 0x104 -> 0x12c`) -/

private theorem pt_rem_not_le_three {j rem : Nat} (hlt : (j + rem + 1) * 4 < 2 ^ 63) :
    ¬ (BitVec.ofNat 64 ((j + rem + 1) * 4) - BitVec.ofNat 64 (j * 4) ≤ 3#64) := by
  have heq : BitVec.ofNat 64 ((j + rem + 1) * 4) - BitVec.ofNat 64 (j * 4) = BitVec.ofNat 64 ((rem + 1) * 4) := by
    rw [show (j + rem + 1) * 4 = j * 4 + (rem + 1) * 4 by omega, BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 (j * 4)), BitVec.add_sub_cancel]
  rw [heq, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (rem + 1) * 4 < 2 ^ 64)]
  change ¬ ((rem + 1) * 4 ≤ 3); omega

private theorem pt_off_add4 (base : BitVec 64) (j : Nat) :
    base + BitVec.ofNat 64 (j * 4) + 4#64 = base + BitVec.ofNat 64 ((j + 1) * 4) := by
  rw [BitVec.add_assoc, show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add]

private theorem pt_x1_next (j : Nat) : BitVec.ofNat 64 (j * 4) + 4#64 = BitVec.ofNat 64 ((j + 1) * 4) := by
  rw [show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add]

set_option maxHeartbeats 300000 in
/-- Inner `Pt` big-endian serialization loop (`0xcc .. 0x104 -> 0x12c`) of `PolyDecoder::into_pb`. -/
theorem dec_inner_pt_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr outPtr srcBuf innerBuf spFrame : BitVec 64) (k : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hsp_frame : spFrame.toNat % 16 = 0) :
    ∀ (rest : List Pt) (p : Pt) (j : Nat) (frameR : SepProp) (rb_cur : MachineRegs),
      ((j + rest.length + 1) * 4) < 2 ^ 63 →
      srcBuf.toNat + (j + rest.length + 1) * 4 ≤ 2 ^ 64 →
      innerBuf.toNat + (j + rest.length + 1) * 4 ≤ 2 ^ 64 →
      rb_cur.x0 = innerBuf → rb_cur.x1 = BitVec.ofNat 64 (j * 4) →
      rb_cur.x19 = selfPtr → rb_cur.x20 = outPtr →
      rb_cur.x21 = srcBuf + BitVec.ofNat 64 (j * 4) + 2#64 →
      rb_cur.x22 = BitVec.ofNat 64 k → rb_cur.x23 = 24#64 → rb_cur.x24 = 1#64 →
      rb_cur.x25 = BitVec.ofNat 64 (rest.length + 1) →
      rb_cur.x29 = spFrame + 0x40#64 → rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          ({ rb_cur with
            x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21, x22 := BitVec.ofNat 64 k,
            x23 := 24#64, x24 := 1#64, x25 := rb_done.x25, x26 := rb_done.x26, x27 := rb_done.x27,
            x29 := spFrame + 0x40#64, sp := spFrame } : MachineRegs) rb_done →
        Reaches onExit (pl.atomAddr polyDecoderIntoPbAtom.id + BitVec.ofNat 64 0x12c)
          (ctx ∗ regsOwn rb_done ∗
            ptsTo (spFrame + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) ++ leBytes64 innerBuf) ∗
            ptsToU64 (spFrame + 0x38#64) .full (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) ∗
            ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: rest)) ∗
            ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full ((p :: rest).flatMap Pt.serialize) ∗ frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderIntoPbAtom.id + BitVec.ofNat 64 0xcc)
        (ctx ∗ regsOwn rb_cur ∗
          ptsTo (spFrame + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (spFrame + 0x38#64) .full (BitVec.ofNat 64 (j * 4)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: rest)) ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) ((rest.length + 1) * 4) ∗ frameR)
        postGoal := by
  intro rest; induction rest with
  | nil =>
    intro p j frameR rb_cur hlt63 _ _ hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq hdone
    dsimp only [List.length_nil, Nat.add_zero] at *
    have hrb : rb_cur = 
      { rb_cur with 
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 4), x19 := selfPtr, x20 := outPtr,
        x21 := srcBuf + BitVec.ofNat 64 (j * 4) + 2#64, x22 := BitVec.ofNat 64 k, x23 := 24#64, x24 := 1#64,
        x25 := 1#64, x29 := spFrame + 0x40#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *; subst hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq; rfl
    rw [hrb]; clear hrb hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq
    have hsrc : ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes [p]) =
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗ ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value) := by
      rw [ptListLeBytes_cons, ptListLeBytes_nil, List.append_nil]; unfold ptsToU16; rw [ptsTo_append (by simp [leBytes16])]; rfl
    rw [hsrc, show (0 + 1) * 4 = 4 from rfl]
    generalize hps : srcBuf + BitVec.ofNat 64 (j * 4) = ptSlot
    generalize hds : innerBuf + BitVec.ofNat 64 (j * 4) = dstSlot
    sym_steps; sym_branch hls
    · exfalso; simp at hls; exact pt_rem_not_le_three (j := j) (rem := 0) hlt63 hls
    · sym_steps to 0x12c; subst hps hds
      refine mono_rest (hdone _ (by constructor <;> rfl)) ?_
      rw [leBytes32_rev32_orr_eq_pt_serialize p, pt_x1_next j, hsrc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; sep_perm
  | cons p' rest' ih =>
    intro p j frameR rb_cur hlt63 hsrc_bnd hdst_bnd hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq hdone
    dsimp only [List.length_cons] at *
    have hrb : rb_cur = 
      { rb_cur with 
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 4), x19 := selfPtr, x20 := outPtr,
        x21 := srcBuf + BitVec.ofNat 64 (j * 4) + 2#64, x22 := BitVec.ofNat 64 k, x23 := 24#64, x24 := 1#64,
        x25 := BitVec.ofNat 64 (rest'.length + 2), x29 := spFrame + 0x40#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *; subst hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq; rfl
    rw [hrb]; clear hrb hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq
    have hsrc : ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: p' :: rest')) =
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
          ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value ∗
          ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 4)) .full (ptListLeBytes (p' :: rest'))) := by
      rw [ptListLeBytes_cons]
      have hlen_rest := ptListLeBytes_length (p' :: rest'); simp only [List.length_cons] at hlen_rest
      rw [ptsTo_append (by change 4 + _ ≤ _; rw [hlen_rest]; clear hdone ih; omega),
        show (leBytes16 p.x.value ++ leBytes16 p.y.value).length = 4 from rfl, show BitVec.ofNat 64 4 = 4#64 from rfl, pt_off_add4 srcBuf j]
      unfold ptsToU16; rw [ptsTo_append (by simp [leBytes16]), sepConj_assoc]; rfl
    have hdst : ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) ((rest'.length + 1 + 1) * 4) =
        (ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) 4 ∗ ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 4)) ((rest'.length + 1) * 4)) := by
      rw [show (rest'.length + 1 + 1) * 4 = 4 + (rest'.length + 1) * 4 by clear hdone ih; omega,
        ptsToUninit_add (by clear hdone ih; omega), show BitVec.ofNat 64 4 = 4#64 from rfl, pt_off_add4 innerBuf j]
    have hsub1 : BitVec.ofNat 64 (rest'.length + 2) - 1#64 = BitVec.ofNat 64 (rest'.length + 1) := by
      change BitVec.ofNat 64 ((rest'.length + 1) + 1) - BitVec.ofNat 64 1 = _; rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    have hx21_n : srcBuf + BitVec.ofNat 64 (j * 4) + 6#64 = srcBuf + BitVec.ofNat 64 ((j + 1) * 4) + 2#64 := by
      rw [← pt_off_add4 srcBuf j, BitVec.add_assoc (srcBuf + BitVec.ofNat 64 (j * 4))]; rfl
    have hidx : (j + 1) + rest'.length + 1 = j + (rest'.length + 1) + 1 := by omega
    rw [hsrc, hdst]
    generalize hps : srcBuf + BitVec.ofNat 64 (j * 4) = ptSlot
    generalize hcnt : BitVec.ofNat 64 (rest'.length + 2) = cnt
    sym_steps; sym_branch hls
    · exfalso; simp at hls; exact pt_rem_not_le_three (j := j) (rem := rest'.length + 1) hlt63 hls
    · sym_steps; sym_branch hbne
      · subst hcnt hps
        refine mono_rest (ih p' (j + 1)
            (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
              ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value ∗
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full (Pt.serialize p) ∗ frameR)
            _ (by rwa [hidx]) (by rwa [hidx]) (by rwa [hidx])
            rfl (pt_x1_next j) rfl rfl hx21_n rfl rfl rfl hsub1 rfl rfl ?_)
          (by rw [hidx, pt_x1_next j, leBytes32_rev32_orr_eq_pt_serialize p]; sep_perm)
        intro rb_done hcs_done
        refine mono_rest (hdone rb_done (by cases hcs_done; constructor <;> first | rfl | simp only [*])) ?_
        have hdst_m : (ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full (Pt.serialize p) ∗
            ptsTo (innerBuf + BitVec.ofNat 64 ((j + 1) * 4)) .full ((p' :: rest').flatMap Pt.serialize)) =
            ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full ((p :: p' :: rest').flatMap Pt.serialize) := by
          rw [List.flatMap_cons (x := p)]
          have hl2 := flatMap_ptSerialize_length (p' :: rest'); simp only [List.length_cons] at hl2
          rw [ptsTo_append (by rw [ptSerialize_length, hl2]; clear hdone ih; omega),
            ptSerialize_length, show BitVec.ofNat 64 4 = 4#64 from rfl, pt_off_add4 innerBuf j]
        rw [hidx, hsrc]; sep_rw [Entails.of_eq hdst_m]; sep_perm
      · exfalso; subst hcnt
        have hne0 : BitVec.ofNat 64 (rest'.length + 1) ≠ 0#64 := fun h0 => by
          have := (cap_ofNat64_eq_zero_iff (by clear hdone ih; omega : rest'.length + 1 < 2 ^ 63)).mp (beq_iff_eq.mpr h0)
          clear hdone ih; omega
        simp only [bne_eq_false_iff_eq] at hbne
        exact hne0 (by rw [← hsub1, hbne]; rfl)

end LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase
