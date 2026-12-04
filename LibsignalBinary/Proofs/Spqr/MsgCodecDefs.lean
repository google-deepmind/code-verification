/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgVarint -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Message::{serialize, deserialize}` Shared Contracts & Helpers (`MsgCodecDefs`)

Packages `SpqrMsgFmtPlacement`, `SpqrMsgFmtCodeCtx`, `Message::deserialize` `AbiSpec` contracts
(matching `TopApiSpecs.messageDeserializeSpec` plus the tightened `.ct1Ack` `[ptr + 9]` variant),
and shared register/frame/varint helpers for `MsgSerialize` and `MsgDeserialize` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.MsgCodecDefs

open Arm64 (BitfieldOp leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepExists_intro
  bupd_intro bupd_frame_l bupd_frame_r goal_bupd_trans sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  CodeAtomLoaded RODataAtomLoaded)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.RustStd (rawVecMinNonZeroCap rawVecGrowCapGen)
open CryptoVerification.LibsignalSpqrV1 (Epoch Error Message spqrPolyApi
  MAX_VARINT_BYTES_LEN decodeVarintLoop)
open LibsignalBinary.Proofs.Spqr.Defs (spqrMessageSerializeSym extDisplayU8Sym
  SpqrByteVecOwn MessageOwn SpqrErrorOwn)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrFinishGrowAtom spqrDoReserveAtom)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (SpqrErrorFmtPlacement SpqrErrorFmtCodeCtx)
open LibsignalBinary.Proofs.Spqr.MsgVarint (spqrEncodeVarintAtom SpqrMsgVarintPlacement)
open LibsignalBinary.Generated.Spqr (
  rNvMs2_NtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB7_7Message9serializeAtom
  rNvMs2_NtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB7_7Message11deserializeAtom
  str1_1_offad3Atom)

abbrev spqrMessageSerializeAtom := rNvMs2_NtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB7_7Message9serializeAtom
abbrev spqrMessageDeserializeAtom := rNvMs2_NtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB7_7Message11deserializeAtom

structure SpqrMsgFmtPlacement (pl : LinkPlacement) : Prop extends SpqrErrorFmtPlacement pl, SpqrMsgVarintPlacement pl where
  sym_msg_ser : pl.symAddr spqrMessageSerializeSym = pl.atomAddr spqrMessageSerializeAtom.id := by decide
  ven_mser_20 : pl.veneerAt spqrMessageSerializeAtom.id 0x20 = none := by decide
  ven_mser_30 : pl.veneerAt spqrMessageSerializeAtom.id 0x30 = none := by decide
  ven_mser_50 : pl.veneerAt spqrMessageSerializeAtom.id 0x50 = none := by decide
  ven_mser_5c : pl.veneerAt spqrMessageSerializeAtom.id 0x5c = none := by decide
  ven_mser_f4 : pl.veneerAt spqrMessageSerializeAtom.id 0xf4 = none := by decide
  ven_mser_108 : pl.veneerAt spqrMessageSerializeAtom.id 0x108 = none := by decide
  ven_mser_124 : pl.veneerAt spqrMessageSerializeAtom.id 0x124 = none := by decide
  ven_mser_1a0 : pl.veneerAt spqrMessageSerializeAtom.id 0x1a0 = none := by decide
  ven_do_res_54 : pl.veneerAt spqrDoReserveAtom.id 0x54 = none := by decide
  ven_fg_58 : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none := by decide
  ven_mdes_2ec : pl.veneerAt spqrMessageDeserializeAtom.id 0x2ec = none := by decide
  ven_mdes_328 : pl.veneerAt spqrMessageDeserializeAtom.id 0x328 = none := by decide

@[expose] def SpqrMsgFmtCodeCtx (pl : LinkPlacement) : SepProp :=
  SpqrErrorFmtCodeCtx pl ∗ CodeAtomLoaded spqrEncodeVarintAtom pl ∗ CodeAtomLoaded spqrDoReserveAtom pl ∗
  CodeAtomLoaded spqrFinishGrowAtom pl ∗ CodeAtomLoaded spqrMessageSerializeAtom pl ∗
  CodeAtomLoaded spqrMessageDeserializeAtom pl ∗ RODataAtomLoaded str1_1_offad3Atom pl

instance instSepPersistentSpqrMsgFmtCodeCtx (pl : LinkPlacement) : SepPersistent (SpqrMsgFmtCodeCtx pl) := by
  unfold SpqrMsgFmtCodeCtx; infer_instance

/-! ## 1. Shared Register, `Reaches`/`bupd`, & Pure Slice Helpers -/

structure NonFrameCS22 (rb rb1 : MachineRegs) : Prop where
  x23_eq : rb1.x23 = rb.x23 := by rfl
  x24_eq : rb1.x24 = rb.x24 := by rfl
  x25_eq : rb1.x25 = rb.x25 := by rfl
  x26_eq : rb1.x26 = rb.x26 := by rfl
  x27_eq : rb1.x27 = rb.x27 := by rfl
  x28_eq : rb1.x28 = rb.x28 := by rfl
  d8_eq : rb1.simd.v8.truncate 64 = rb.simd.v8.truncate 64 := by rfl
  d9_eq : rb1.simd.v9.truncate 64 = rb.simd.v9.truncate 64 := by rfl
  d10_eq : rb1.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl
  d11_eq : rb1.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl
  d12_eq : rb1.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl
  d13_eq : rb1.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl
  d14_eq : rb1.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl
  d15_eq : rb1.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl

theorem nonFrameCS22_step {rb rCur rNext : MachineRegs} (h : NonFrameCS22 rb rCur)
    (hn : NonFrameCS22 rCur rNext := by exact {}) : NonFrameCS22 rb rNext :=
  { x23_eq := hn.x23_eq.trans h.x23_eq, x24_eq := hn.x24_eq.trans h.x24_eq, x25_eq := hn.x25_eq.trans h.x25_eq,
    x26_eq := hn.x26_eq.trans h.x26_eq, x27_eq := hn.x27_eq.trans h.x27_eq, x28_eq := hn.x28_eq.trans h.x28_eq,
    d8_eq := hn.d8_eq.trans h.d8_eq, d9_eq := hn.d9_eq.trans h.d9_eq, d10_eq := hn.d10_eq.trans h.d10_eq,
    d11_eq := hn.d11_eq.trans h.d11_eq, d12_eq := hn.d12_eq.trans h.d12_eq, d13_eq := hn.d13_eq.trans h.d13_eq,
    d14_eq := hn.d14_eq.trans h.d14_eq, d15_eq := hn.d15_eq.trans h.d15_eq }

theorem nonFrameCS22_call {rb rCur rCall rbRet rNorm : MachineRegs}
    (h : NonFrameCS22 rb rCur) (hcs : CalleeSavedPreserved rCall rbRet)
    (hx23 : rNorm.x23 = rCur.x23 := by rfl) (hx24 : rNorm.x24 = rCur.x24 := by rfl) (hx25 : rNorm.x25 = rCur.x25 := by rfl)
    (hx26 : rNorm.x26 = rCur.x26 := by rfl) (hx27 : rNorm.x27 = rCur.x27 := by rfl) (hx28 : rNorm.x28 = rCur.x28 := by rfl)
    (hc8 : rCall.simd.v8.truncate 64 = rCur.simd.v8.truncate 64 := by rfl) (hc9 : rCall.simd.v9.truncate 64 = rCur.simd.v9.truncate 64 := by rfl)
    (hc10 : rCall.simd.v10.truncate 64 = rCur.simd.v10.truncate 64 := by rfl) (hc11 : rCall.simd.v11.truncate 64 = rCur.simd.v11.truncate 64 := by rfl)
    (hc12 : rCall.simd.v12.truncate 64 = rCur.simd.v12.truncate 64 := by rfl) (hc13 : rCall.simd.v13.truncate 64 = rCur.simd.v13.truncate 64 := by rfl)
    (hc14 : rCall.simd.v14.truncate 64 = rCur.simd.v14.truncate 64 := by rfl) (hc15 : rCall.simd.v15.truncate 64 = rCur.simd.v15.truncate 64 := by rfl)
    (hd8 : rNorm.simd.v8.truncate 64 = rbRet.simd.v8.truncate 64 := by rfl) (hd9 : rNorm.simd.v9.truncate 64 = rbRet.simd.v9.truncate 64 := by rfl)
    (hd10 : rNorm.simd.v10.truncate 64 = rbRet.simd.v10.truncate 64 := by rfl) (hd11 : rNorm.simd.v11.truncate 64 = rbRet.simd.v11.truncate 64 := by rfl)
    (hd12 : rNorm.simd.v12.truncate 64 = rbRet.simd.v12.truncate 64 := by rfl) (hd13 : rNorm.simd.v13.truncate 64 = rbRet.simd.v13.truncate 64 := by rfl)
    (hd14 : rNorm.simd.v14.truncate 64 = rbRet.simd.v14.truncate 64 := by rfl) (hd15 : rNorm.simd.v15.truncate 64 = rbRet.simd.v15.truncate 64 := by rfl) :
    NonFrameCS22 rb rNorm :=
  { x23_eq := hx23.trans h.x23_eq, x24_eq := hx24.trans h.x24_eq, x25_eq := hx25.trans h.x25_eq,
    x26_eq := hx26.trans h.x26_eq, x27_eq := hx27.trans h.x27_eq, x28_eq := hx28.trans h.x28_eq,
    d8_eq := hd8.trans (hcs.d8_eq.trans (hc8.trans h.d8_eq)), d9_eq := hd9.trans (hcs.d9_eq.trans (hc9.trans h.d9_eq)),
    d10_eq := hd10.trans (hcs.d10_eq.trans (hc10.trans h.d10_eq)), d11_eq := hd11.trans (hcs.d11_eq.trans (hc11.trans h.d11_eq)),
    d12_eq := hd12.trans (hcs.d12_eq.trans (hc12.trans h.d12_eq)), d13_eq := hd13.trans (hcs.d13_eq.trans (hc13.trans h.d13_eq)),
    d14_eq := hd14.trans (hcs.d14_eq.trans (hc14.trans h.d14_eq)), d15_eq := hd15.trans (hcs.d15_eq.trans (hc15.trans h.d15_eq)) }

theorem nonFrameCS22_to_cs {rb rb1 : MachineRegs} (h : NonFrameCS22 rb rb1) :
    CalleeSavedPreserved rb (MachineRegs.mk rb1.x0 rb1.x1 rb1.x2 rb1.x3 rb1.x4 rb1.x5 rb1.x6 rb1.x7 rb1.x8 rb1.x9
      rb1.x10 rb1.x11 rb1.x12 rb1.x13 rb1.x14 rb1.x15 rb1.x16 rb1.x17 rb1.x18 rb.x19 rb.x20 rb.x21 rb.x22
      rb1.x23 rb1.x24 rb1.x25 rb1.x26 rb1.x27 rb1.x28 rb.x29 rb.x30 rb.sp rb1.pstate rb1.fpsr rb1.simd) :=
  { x23_eq := h.x23_eq, x24_eq := h.x24_eq, x25_eq := h.x25_eq, x26_eq := h.x26_eq, x27_eq := h.x27_eq, x28_eq := h.x28_eq,
    d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq,
    d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }

theorem regs_eta_sp {r : MachineRegs} {x0v x1v x2v x3v x8v x9v x10v x11v x12v x13v x19v x20v x21v x29v spv : BitVec 64}
    (h0 : r.x0 = x0v := by rfl) (h1 : r.x1 = x1v := by rfl) (h2 : r.x2 = x2v := by rfl) (h3 : r.x3 = x3v := by rfl)
    (h8 : r.x8 = x8v := by rfl) (h9 : r.x9 = x9v := by rfl) (h10 : r.x10 = x10v := by rfl) (h11 : r.x11 = x11v := by rfl)
    (h12 : r.x12 = x12v := by rfl) (h13 : r.x13 = x13v := by rfl) (h19 : r.x19 = x19v := by rfl)
    (h20 : r.x20 = x20v := by rfl) (h21 : r.x21 = x21v := by rfl) (h29 : r.x29 = x29v := by rfl) (hsp : r.sp = spv := by rfl) :
    r = MachineRegs.mk x0v x1v x2v x3v r.x4 r.x5 r.x6 r.x7 x8v x9v x10v x11v x12v x13v r.x14 r.x15
      r.x16 r.x17 r.x18 x19v x20v x21v r.x22 r.x23 r.x24 r.x25 r.x26 r.x27 r.x28 x29v r.x30 spv r.pstate r.fpsr r.simd := by
  cases r; dsimp at *; subst_vars; rfl

theorem reaches_of_perm {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp}
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc Q post) (hp : P ⊢ Q) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp hk

theorem reaches_pull_pure_5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C D rest : SepProp}
    {P : Prop} {post : BitVec 64 → SepProp} (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_bupd_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest rest' : SepProp} {post : BitVec 64 → SepProp}
    (hb : rest ⊢ |==> rest') (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ rest') post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.bupd_left (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hb))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))) hk

theorem reaches_materialize_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ptsToUninit addr len ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : A ∗ B ∗ C ∗ ptsToUninit addr len ∗ rest ⊢ ptsToUninit addr len ∗ (A ∗ B ∗ C ∗ rest))
    (Reaches.materialize_uninit addr len fun bs hbs => Reaches.mono_pre (by sep_perm) (hk bs hbs))

theorem reaches_materialize_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsToUninit addr len ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : A ∗ B ∗ C ∗ D ∗ ptsToUninit addr len ∗ rest ⊢ ptsToUninit addr len ∗ (A ∗ B ∗ C ∗ D ∗ rest))
    (Reaches.materialize_uninit addr len fun bs hbs => Reaches.mono_pre (by sep_perm) (hk bs hbs))

theorem with_nf22 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx rest : SepProp}
    {rb r : MachineRegs} {post : BitVec 64 → SepProp} (h : NonFrameCS22 rb r)
    (hk : NonFrameCS22 rb r → Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := hk h

theorem bupd_sepConj {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  goal_bupd_trans _ (Q1 ∗ P2) _ (Entails.trans (sepConj_mono_left P2 h1) (bupd_frame_r Q1 P2))
    (Entails.trans (sepConj_mono_right Q1 h2) (bupd_frame_l Q1 Q2))

theorem forget_ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) {n : Nat} (h : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by subst h; exact ptsTo_uninit_of_full addr bs

theorem bupd_with_frame {P A B frame Q : SepProp} (hab : A ⊢ |==> B) (h1 : P ⊢ A ∗ frame) (h2 : B ∗ frame ⊢ Q) :
    P ⊢ |==> Q :=
  Entails.trans h1 (Entails.trans (Entails.trans (sepConj_mono_left frame hab) (bupd_frame_r B frame)) (Carbon.bupd_mono h2))

theorem with_cur_regs1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rest : SepProp}
    {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (let rNow := r; Reaches onExit pc (regsOwn rNow ∗ rest) post)) :
    Reaches onExit pc (regsOwn r ∗ rest) post := hk

theorem with_cur_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A rest : SepProp}
    {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (let rNow := r; Reaches onExit pc (A ∗ regsOwn rNow ∗ rest) post)) :
    Reaches onExit pc (A ∗ regsOwn r ∗ rest) post := hk

theorem with_cur_regs3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B rest : SepProp}
    {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (let rNow := r; Reaches onExit pc (A ∗ B ∗ regsOwn rNow ∗ rest) post)) :
    Reaches onExit pc (A ∗ B ∗ regsOwn r ∗ rest) post := hk

theorem with_cur_regs4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C rest : SepProp}
    {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (let rNow := r; Reaches onExit pc (A ∗ B ∗ C ∗ regsOwn rNow ∗ rest) post)) :
    Reaches onExit pc (A ∗ B ∗ C ∗ regsOwn r ∗ rest) post := hk

theorem with_cur_regs5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C D rest : SepProp}
    {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (let rNow := r; Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ regsOwn rNow ∗ rest) post)) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ regsOwn r ∗ rest) post := hk

theorem trunc16_zext64 (x : BitVec 16) : (x.zeroExtend 64).truncate 16 = x := by ext i hi; simp
theorem trunc32_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by ext i hi; simp

theorem take1_getD_eq_head : ∀ (l : List (BitVec 8)) (h : l ≠ []), (l.take 1).getD 0 0#8 = l.head h
  | [], h => (h rfl).elim
  | _ :: _, _ => rfl

theorem writeSlice_exact_eq {old xs : List (BitVec 8)} (h : old.length = xs.length) :
    Carbon.Pure.writeSlice old 0 xs = xs := by
  unfold Carbon.Pure.writeSlice
  rw [List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by omega), List.append_nil]

theorem writeSlice25_pair {old q0 q1 : List (BitVec 8)} (hold : old.length = 25) (hq0 : q0.length = 16) (hq1 : q1.length = 16) :
    Carbon.Pure.writeSlice (Carbon.Pure.writeSlice old 0 q0) 9 q1 = q0.take 9 ++ q1 := by
  unfold Carbon.Pure.writeSlice
  rw [List.take_zero, List.nil_append, List.take_append_of_le_length (by omega), List.drop_eq_nil_of_le (by simp [hold, hq0, hq1]), List.append_nil]

theorem lsr64_ubfm_eq_16 (v : BitVec 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then v >>> 16 else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then v.sshiftRight 16 else v >>> 16 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 48 - 1)) = v >>> 16 := rfl

theorem bv_add_ofNat_eq {n k : Nat} (_h : n + k < 2 ^ 64) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem bv_add_ofNat_assoc (p : BitVec 64) (a b : Nat) (hab : a + b < 2 ^ 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by rw [BitVec.add_assoc, bv_add_ofNat_eq hab]

theorem uninit_split_at (p : BitVec 64) (used k cap : Nat) (hk : used + k ≤ cap) (hc : cap < 2 ^ 63) :
    ptsToUninit (p + BitVec.ofNat 64 used) (cap - used) =
      (ptsToUninit (p + BitVec.ofNat 64 used) k ∗ ptsToUninit (p + BitVec.ofNat 64 (used + k)) (cap - (used + k))) := by
  rw [show cap - used = k + (cap - (used + k)) by omega, ptsToUninit_add (by omega), bv_add_ofNat_assoc p used k (by omega)]

theorem rawVecGrowCapGen_40_to_80 (req : Nat) (hreq : req ≤ 80) : rawVecGrowCapGen 1 40 req = 80 := by
  simp only [rawVecGrowCapGen, rawVecMinNonZeroCap, Nat.max_def, ↓reduceIte]; split <;> [split <;> omega; split <;> omega]

theorem bv64_eq_40_contradict {n : Nat} (hlt : n < 40) (heq : (BitVec.ofNat 64 n == 40#64) = true) : False := by
  have ht := congrArg BitVec.toNat (LawfulBEq.eq_of_beq heq)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change n = 40 at ht; omega

theorem sp_sub_aligned {sp : BitVec 64} {n : Nat} (hsp : sp.toNat % 16 = 0) (hb : n ≤ sp.toNat) (hn16 : n % 16 = 0) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 ∧ (sp - BitVec.ofNat 64 n).toNat + n ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hb),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]; omega

theorem take_drop_split {α : Type} (l : List α) (a b : Nat) : l.drop a = (l.drop a).take b ++ l.drop (a + b) := by
  rw [← List.drop_drop, List.take_append_drop]

theorem singleton_head_eq_take1 : ∀ (l : List (BitVec 8)) (h : l ≠ []), [l.head h] = l.take 1
  | [], h => (h rfl).elim
  | _ :: _, _ => rfl

theorem readSlice_pair25_0 {q0 q1 : List (BitVec 8)} (hq0 : q0.length = 16) (_hq1 : q1.length = 16)
    (hov : q0.drop 9 = q1.take 7) : Carbon.Pure.readSlice (q0.take 9 ++ q1) 0 16 = q0 := by
  unfold Carbon.Pure.readSlice; rw [List.drop_zero]; have hlen9 : (q0.take 9).length = 9 := by simp [hq0]
  rw [show (16 : Nat) = 9 + 7 from rfl, List.take_append, hlen9, show 9 + 7 - 9 = 7 by decide, List.take_of_length_le (by omega), ← hov, List.take_append_drop]

theorem readSlice_pair25_9 {p9 q1 : List (BitVec 8)} (hp9 : p9.length = 9) (hq1 : q1.length = 16) :
    Carbon.Pure.readSlice (p9 ++ q1) 9 16 = q1 := by
  unfold Carbon.Pure.readSlice; rw [List.drop_append, hp9, Nat.sub_self, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_zero, List.take_of_length_le (by omega)]

theorem chunk32_reassemble {c32 : List (BitVec 8)} (h32 : c32.length = 32) :
    let q0 := (c32.drop 7).take 16; let q1 := (c32.drop 16).take 16
    q0.drop 9 = q1.take 7 ∧ (c32.drop 0).take 4 ++ ((c32.drop 4).take 2 ++ ([(c32.drop 6).head (by simp [h32])] ++ (q0.take 9 ++ q1))) = c32 := by
  intro q0 q1; refine ⟨by simp only [q0, q1, List.drop_take, List.drop_drop, List.take_take]; rfl, ?_⟩
  have hq : q0.take 9 ++ q1 = c32.drop 7 := by
    simp only [q0, q1, List.take_take]
    have h16 : (c32.drop 16).take 16 = (c32.drop 7).drop 9 := by rw [List.drop_drop, show 7 + 9 = 16 from rfl, List.take_of_length_le (by simp [h32])]
    rw [show min 9 16 = 9 from rfl, h16, List.take_append_drop]
  rw [hq, singleton_head_eq_take1 (c32.drop 6) (by simp [h32]), ← List.append_assoc, ← List.append_assoc,
      show (c32.drop 0).take 4 ++ (c32.drop 4).take 2 = c32.take 6 by simpa using (List.take_add (l := c32) (i := 4) (j := 2)).symm,
      List.append_assoc (c32.take 6), ← List.append_assoc (c32.take 6), (List.take_add (l := c32) (i := 6) (j := 1)).symm, List.take_append_drop]

/-! ## 2. `Message::deserialize` Contracts, Frame Helpers, & Pure LEB128 Helpers -/

/-- Refined `MessageOwn` recording `[ptr + 9] = (if b then 1#8 else 0#8)` in `.ct1Ack b`. -/
@[expose] def MessageOwnCt1AckByte (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi) : SepProp :=
  match msg.payload with
  | .ct1Ack b =>
    ⌜ptr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr dq msg.epoch ∗
    (∃ₛ tail38 : List (BitVec 8),
      ⌜tail38.length = 38⌝ ∗
      ptsToU8 (ptr + 8#64) dq 4#8 ∗
      ptsToU8 (ptr + 9#64) dq (if b then 1#8 else 0#8) ∗
      ptsTo (ptr + 0x0a#64) dq tail38)
  | _ => MessageOwn ptr dq msg

theorem messageOwnCt1AckByte_to_MessageOwn (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi) :
    MessageOwnCt1AckByte ptr dq msg ⊢ MessageOwn ptr dq msg := by
  unfold MessageOwnCt1AckByte
  rcases hpay : msg.payload with _ | _ | _ | _ | ⟨b⟩ | _ | _ <;> try exact Entails.rfl
  unfold MessageOwn; rw [hpay]
  apply pure_sepConj_elim_left; intro h48; refine pure_sepConj_intro_left h48 (sepConj_mono_right _ ?_)
  refine Carbon.sepExists_elim fun tail38 => pure_sepConj_elim_left fun h38 => ?_
  have hm : (ptsToU8 (ptr + 9#64) dq (if b then 1#8 else 0#8) ∗ ptsTo (ptr + 0x0a#64) dq tail38) =
      ptsTo (ptr + 9#64) dq ((if b then 1#8 else 0#8) :: tail38) := by
    dsimp [ptsToU8]
    rw [show ptr + 0x0a#64 = (ptr + 9#64) + 1#64 by rw [BitVec.add_assoc]; rfl]
    exact (ptsTo_append (by simp [h38])).symm
  refine Entails.trans ?_ (sepExists_intro _ ((if b then 1#8 else 0#8) :: tail38))
  refine Entails.trans ?_ (pure_sepConj_intro_left (by simp [h38]) Entails.rfl)
  sep_rw [Entails.of_eq hm]; sep_perm

@[expose] def MessageDeserializeOutOwn (outPtr : BitVec 64) (dq : Dfrac)
    (res : Except Error (Message spqrPolyApi)) : SepProp :=
  match res with
  | .ok msg => MessageOwn outPtr dq msg
  | .error err =>
    ∃ₛ p0 p1 p2 : List (BitVec 8),
      ⌜outPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ p0.length = 8 ∧ p1.length = 7 ∧ p2.length = 8⌝ ∗
      ptsTo outPtr dq p0 ∗ ptsToU8 (outPtr + 8#64) dq 0xff#8 ∗
      ptsTo (outPtr + 9#64) dq p1 ∗ SpqrErrorOwn (outPtr + 0x10#64) dq err ∗ ptsTo (outPtr + 0x28#64) dq p2

@[expose] def MessageDeserializeOutOwnCt1AckByte (outPtr : BitVec 64) (dq : Dfrac)
    (res : Except Error (Message spqrPolyApi)) : SepProp :=
  match res with
  | .ok msg => MessageOwnCt1AckByte outPtr dq msg
  | .error err =>
    ∃ₛ p0 p1 p2 : List (BitVec 8),
      ⌜outPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ p0.length = 8 ∧ p1.length = 7 ∧ p2.length = 8⌝ ∗
      ptsTo outPtr dq p0 ∗ ptsToU8 (outPtr + 8#64) dq 0xff#8 ∗
      ptsTo (outPtr + 9#64) dq p1 ∗ SpqrErrorOwn (outPtr + 0x10#64) dq err ∗ ptsTo (outPtr + 0x28#64) dq p2

theorem messageDeserializeOutOwnCt1AckByte_to_outOwn (outPtr : BitVec 64) (dq : Dfrac)
    (res : Except Error (Message spqrPolyApi)) :
    MessageDeserializeOutOwnCt1AckByte outPtr dq res ⊢ MessageDeserializeOutOwn outPtr dq res := by
  cases res with
  | ok msg => exact messageOwnCt1AckByte_to_MessageOwn outPtr dq msg
  | error _ => exact Entails.rfl

@[expose] def allocFmtFormatInnerU8Spec (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (piecesPtr argsPtr valPtr sretPtr : BitVec 64) (dqVal : Dfrac) (val : BitVec 8)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = piecesPtr ∧ rb.x1 = argsPtr ∧ rb.x8 = sretPtr ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ valPtr.toNat + 1 ≤ 2 ^ 64 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr extDisplayU8Sym)) ∗
    ptsToU8 valPtr dqVal val ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ fmtBytes : List (BitVec 8), ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block sretPtr .full fmtBytes ∗
      ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr extDisplayU8Sym)) ∗
      ptsToU8 valPtr dqVal val ∗ heap physAfter slotsAfter

@[simp] theorem allocFmtFormatInnerU8Spec_frameX16 (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (piecesPtr argsPtr valPtr sretPtr : BitVec 64) (dqVal : Dfrac) (val : BitVec 8) (pa sa pn sln sn : Nat) :
    (allocFmtFormatInnerU8Spec pl heap block piecesPtr argsPtr valPtr sretPtr dqVal val pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem allocFmtFormatInnerU8Spec_frameX30 (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (piecesPtr argsPtr valPtr sretPtr : BitVec 64) (dqVal : Dfrac) (val : BitVec 8) (pa sa pn sln sn : Nat) :
    (allocFmtFormatInnerU8Spec pl heap block piecesPtr argsPtr valPtr sretPtr dqVal val pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def messageDeserializeSpec (heap : Nat → Nat → SepProp)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = epoch ∧ rb.x2 = remPtr ∧ rb.x3 = BitVec.ofNat 64 rem.length ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      rem.length < 2 ^ 63 ∧
      (rem ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + rem.length ≤ 2 ^ 64) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem rem ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      MessageDeserializeOutOwn outPtr .full (Message.deserialize spqrPolyApi epoch rem) ∗
      ptsTo remPtr dqRem rem ∗ heap physAfter slotsAfter

@[simp] theorem messageDeserializeSpec_frameX16 (heap : Nat → Nat → SepProp)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8)) (pa sa pn sn stn : Nat) :
    (messageDeserializeSpec heap outPtr remPtr dqRem epoch rem pa sa pn sn stn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem messageDeserializeSpec_frameX30 (heap : Nat → Nat → SepProp)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8)) (pa sa pn sn stn : Nat) :
    (messageDeserializeSpec heap outPtr remPtr dqRem epoch rem pa sa pn sn stn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def messageDeserializeCt1AckByteSpec (heap : Nat → Nat → SepProp)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = epoch ∧ rb.x2 = remPtr ∧ rb.x3 = BitVec.ofNat 64 rem.length ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      rem.length < 2 ^ 63 ∧
      (rem ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + rem.length ≤ 2 ^ 64) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem rem ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      MessageDeserializeOutOwnCt1AckByte outPtr .full (Message.deserialize spqrPolyApi epoch rem) ∗
      ptsTo remPtr dqRem rem ∗ heap physAfter slotsAfter

abbrev DeserPost (heap : Nat → Nat → SepProp) (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (epoch : Epoch) (rem : List (BitVec 8)) (pa0 sa0 pn sn stn : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stn ∗
    (∃ₛ pa' sa' : Nat, ⌜pa0 - pn ≤ pa' ∧ sa0 - sn ≤ sa'⌝ ∗
      MessageDeserializeOutOwnCt1AckByte outPtr .full (Message.deserialize spqrPolyApi epoch rem) ∗
      ptsTo remPtr dqRem rem ∗ heap pa' sa')

@[expose] def DeserFrame (rb : MachineRegs) (stn : Nat) (s24 s25 s11 s4 s2 s2b : List (BitVec 8))
    (b0 : BitVec 8) (s3 s16 : List (BitVec 8)) : SepProp :=
  StackBelow (rb.sp - 144#64) (stn - 144) ∗ ptsToUninit (rb.sp - 144#64) 8 ∗
  ptsTo (rb.sp - 144#64 + 8#64) .full s24 ∗ ptsTo (rb.sp - 144#64 + 0x20#64) .full s25 ∗
  ptsTo (rb.sp - 144#64 + 0x39#64) .full s11 ∗ ptsTo (rb.sp - 144#64 + 0x44#64) .full s4 ∗
  ptsTo (rb.sp - 144#64 + 0x48#64) .full s2 ∗ ptsTo (rb.sp - 144#64 + 0x4a#64) .full s2b ∗
  ptsTo (rb.sp - 144#64 + 0x4c#64) .full [b0] ∗ ptsTo (rb.sp - 144#64 + 0x4d#64) .full s3 ∗
  ptsTo (rb.sp - 144#64 + 0x50#64) .full s16 ∗
  ptsTo (rb.sp - 144#64 + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 144#64 + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 144#64 + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

structure DeserLens (s24 s25 s11 s4 s2 s2b s3 s16 : List (BitVec 8)) : Prop where
  h24 : s24.length = 24
  h25 : s25.length = 25
  h11 : s11.length = 11
  h4 : s4.length = 4
  h2 : s2.length = 2
  h2b : s2b.length = 2
  h3 : s3.length = 3
  h16 : s16.length = 16

theorem deserFrame_to_uninit {rb : MachineRegs} {stn : Nat} (_hsp0 : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    {s24 s25 s11 s4 s2 s2b : List (BitVec 8)} {b0 : BitVec 8} {s3 s16 : List (BitVec 8)}
    (hl : DeserLens s24 s25 s11 s4 s2 s2b s3 s16) :
    DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ⊢ |==>
      (StackBelow (rb.sp - 144#64) (stn - 144) ∗ ptsToUninit (rb.sp - 144#64) 96 ∗
        ptsTo (rb.sp - 144#64 + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 144#64 + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 144#64 + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)) := by
  rcases hl with ⟨h24, h25, h11, h4, h2, h2b, h3, h16⟩; unfold DeserFrame
  let sp0 := rb.sp - 144#64
  have hm88 : (ptsTo (sp0 + 8#64) .full s24 ∗ ptsTo (sp0 + 0x20#64) .full s25 ∗ ptsTo (sp0 + 0x39#64) .full s11 ∗
      ptsTo (sp0 + 0x44#64) .full s4 ∗ ptsTo (sp0 + 0x48#64) .full s2 ∗ ptsTo (sp0 + 0x4a#64) .full s2b ∗
      ptsTo (sp0 + 0x4c#64) .full [b0] ∗ ptsTo (sp0 + 0x4d#64) .full s3 ∗ ptsTo (sp0 + 0x50#64) .full s16) =
      ptsTo (sp0 + 8#64) .full (s24 ++ s25 ++ s11 ++ s4 ++ s2 ++ s2b ++ [b0] ++ s3 ++ s16) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp [h24, h25, h11, h4, h2, h2b, h3, h16]), h24, BitVec.add_assoc, show (8#64 : BitVec 64) + 24#64 = 0x20#64 from rfl,
        ptsTo_append (by simp [h25, h11, h4, h2, h2b, h3, h16]), h25, BitVec.add_assoc, show (0x20#64 : BitVec 64) + 25#64 = 0x39#64 from rfl,
        ptsTo_append (by simp [h11, h4, h2, h2b, h3, h16]), h11, BitVec.add_assoc, show (0x39#64 : BitVec 64) + 11#64 = 0x44#64 from rfl,
        ptsTo_append (by simp [h4, h2, h2b, h3, h16]), h4, BitVec.add_assoc, show (0x44#64 : BitVec 64) + 4#64 = 0x48#64 from rfl,
        ptsTo_append (by simp [h2, h2b, h3, h16]), h2, BitVec.add_assoc, show (0x48#64 : BitVec 64) + 2#64 = 0x4a#64 from rfl,
        ptsTo_append (by simp [h2b, h3, h16]), h2b, BitVec.add_assoc, show (0x4a#64 : BitVec 64) + 2#64 = 0x4c#64 from rfl,
        ptsTo_append (by simp [h3, h16]), List.length_singleton, BitVec.add_assoc, show (0x4c#64 : BitVec 64) + 1#64 = 0x4d#64 from rfl,
        ptsTo_append (by simp [h3, h16]), h3, BitVec.add_assoc, show (0x4d#64 : BitVec 64) + 3#64 = 0x50#64 from rfl]
  have hf96 : (ptsToUninit sp0 8 ∗ ptsTo (sp0 + 8#64) .full (s24 ++ s25 ++ s11 ++ s4 ++ s2 ++ s2b ++ [b0] ++ s3 ++ s16)) ⊢ |==> ptsToUninit sp0 96 := by
    refine Entails.trans (Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (bupd_frame_l _ _)) (Carbon.bupd_mono ?_)
    simp only [List.length_append, List.length_singleton, h24, h25, h11, h4, h2, h2b, h3, h16]
    rw [← ptsToUninit_add (m := 8) (n := 88) (by omega)]; exact Entails.rfl
  dsimp only [sp0] at hm88 hf96
  have hf_mid : (ptsToUninit (rb.sp - 144#64) 8 ∗
      (ptsTo (rb.sp - 144#64 + 8#64) .full s24 ∗ ptsTo (rb.sp - 144#64 + 0x20#64) .full s25 ∗
        ptsTo (rb.sp - 144#64 + 0x39#64) .full s11 ∗ ptsTo (rb.sp - 144#64 + 0x44#64) .full s4 ∗
        ptsTo (rb.sp - 144#64 + 0x48#64) .full s2 ∗ ptsTo (rb.sp - 144#64 + 0x4a#64) .full s2b ∗
        ptsTo (rb.sp - 144#64 + 0x4c#64) .full [b0] ∗ ptsTo (rb.sp - 144#64 + 0x4d#64) .full s3 ∗
        ptsTo (rb.sp - 144#64 + 0x50#64) .full s16)) ⊢ |==> ptsToUninit (rb.sp - 144#64) 96 := by
    rw [hm88]; exact hf96
  exact bupd_with_frame (frame := StackBelow (rb.sp - 144#64) (stn - 144) ∗
      ptsTo (rb.sp - 144#64 + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 144#64 + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (rb.sp - 144#64 + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19))
    hf_mid (by sep_perm) (by sep_perm)

theorem uninit48_split_err (outPtr : BitVec 64) (sInit : List (BitVec 8)) (hs48 : sInit.length = 48) (_hout48 : outPtr.toNat + 0x30 ≤ 2 ^ 64) :
    ptsTo outPtr .full sInit ⊢ |==>
      (ptsTo outPtr .full (sInit.take 8) ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsTo (outPtr + 9#64) .full ((sInit.drop 9).take 7) ∗
        ptsToUninit (outPtr + 0x10#64) 1 ∗ ptsTo (outPtr + 0x11#64) .full ((sInit.drop 17).take 23) ∗ ptsTo (outPtr + 0x28#64) .full (sInit.drop 40)) := by
  let b8 := (sInit.drop 8).take 1; let b16 := (sInit.drop 16).take 1
  have hcat : sInit = sInit.take 8 ++ (b8 ++ ((sInit.drop 9).take 7 ++ (b16 ++ ((sInit.drop 17).take 23 ++ sInit.drop 40)))) := by
    conv => lhs; rw [← List.take_append_drop 8 sInit, take_drop_split sInit 8 1, take_drop_split sInit 9 7, take_drop_split sInit 16 1, take_drop_split sInit 17 23]
  conv => lhs; rw [hcat]
  rw [ptsTo_append (by simp [b8, b16, hs48]), show (sInit.take 8).length = 8 by simp [hs48],
      ptsTo_append (by simp [b8, b16, hs48]), show b8.length = 1 by simp [b8, hs48], BitVec.add_assoc, show (8#64 : BitVec 64) + 1#64 = 9#64 from rfl,
      ptsTo_append (by simp [b16, hs48]), show ((sInit.drop 9).take 7).length = 7 by simp [hs48], BitVec.add_assoc, show (9#64 : BitVec 64) + 7#64 = 0x10#64 from rfl,
      ptsTo_append (by simp [b16, hs48]), show b16.length = 1 by simp [b16, hs48], BitVec.add_assoc, show (0x10#64 : BitVec 64) + 1#64 = 0x11#64 from rfl,
      ptsTo_append (by simp [hs48]), show ((sInit.drop 17).take 23).length = 23 by simp [hs48], BitVec.add_assoc, show (0x11#64 : BitVec 64) + 23#64 = 0x28#64 from rfl]
  exact bupd_sepConj (bupd_intro _) (bupd_sepConj (forget_ptsTo _ _ (by simp [b8, hs48]))
    (bupd_sepConj (bupd_intro _) (bupd_sepConj (forget_ptsTo _ _ (by simp [b16, hs48])) (bupd_intro _))))

theorem pack_msgDecode_err (outPtr : BitVec 64) (hout48 : outPtr.toNat + 0x30 ≤ 2 ^ 64)
    (p0 p1 e23 p2 : List (BitVec 8)) (hp0 : p0.length = 8) (hp1 : p1.length = 7) (he23 : e23.length = 23) (hp2 : p2.length = 8) :
    (ptsTo outPtr .full p0 ∗ ptsTo (outPtr + 8#64) .full [0xff#8] ∗ ptsTo (outPtr + 9#64) .full p1 ∗
      ptsTo (outPtr + 0x10#64) .full [2#8] ∗ ptsTo (outPtr + 0x11#64) .full e23 ∗ ptsTo (outPtr + 0x28#64) .full p2) ⊢
      MessageDeserializeOutOwnCt1AckByte outPtr .full (.error .msgDecode) := by
  have hm : (ptsTo (outPtr + 0x10#64) .full [2#8] ∗ ptsTo (outPtr + 0x11#64) .full e23) = ptsTo (outPtr + 0x10#64) .full (2#8 :: e23) := by
    rw [show outPtr + 0x11#64 = (outPtr + 0x10#64) + 1#64 by rw [BitVec.add_assoc]; rfl]; exact (ptsTo_append (by simp [he23])).symm
  sep_rw [Entails.of_eq hm]
  have herr : ptsTo (outPtr + 0x10#64) .full (2#8 :: e23) ⊢ SpqrErrorOwn (outPtr + 0x10#64) .full .msgDecode := by
    unfold SpqrErrorOwn
    have hbd16 : (outPtr + 0x10#64).toNat + 0x18 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x10#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    refine Entails.trans ?_ (sepExists_intro _ (2#8 :: e23))
    exact pure_sepConj_intro_left ⟨hbd16, by simp only [List.length_cons, he23], rfl, trivial⟩ (by dsimp only; sep_cancel)
  sep_rw [herr]; unfold MessageDeserializeOutOwnCt1AckByte
  refine Entails.trans ?_ (sepExists_intro _ p0); refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2)
  exact pure_sepConj_intro_left ⟨hout48, hp0, hp1, hp2⟩ (by dsimp [ptsToU8]; sep_perm)

theorem mdes_err_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {rb rCur : MachineRegs} {outPtr remPtr pcOff : BitVec 64} {dqRem : Dfrac} {epoch : Epoch}
    {rem : List (BitVec 8)} {pa0 sa0 paF saF pn sn stn : Nat}
    {s24 s25 s11 s4 s2 s2b : List (BitVec 8)} {b0 : BitVec 8} {s3 s16 : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp144 : 144 ≤ rb.sp.toNat) (hstn : 144 ≤ stn) (hout48 : outPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hoff : pcOff = 0x298#64 ∧ rCur.x0 = outPtr ∨ pcOff = 0x32c#64 ∧ rCur.x19 = outPtr)
    (hnf : NonFrameCS22 rb rCur) (hrsp : rCur.sp = rb.sp - 144#64) (hpa : pa0 - pn ≤ paF) (hsa : sa0 - sn ≤ saF)
    (hl : DeserLens s24 s25 s11 s4 s2 s2b s3 s16) (hdes : Message.deserialize spqrPolyApi epoch rem = .error .msgDecode) :
    Reaches onExit (pl.atomAddr spqrMessageDeserializeAtom.id + pcOff)
      (ctx ∗ regsOwn rCur ∗ DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ∗
        ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem rem ∗ heap paF saF)
      (DeserPost heap outPtr remPtr dqRem epoch rem pa0 sa0 pn sn stn rb) := by
  have hcs_base := nonFrameCS22_to_cs hnf; have ⟨_, hsp0_nw⟩ := sp_sub_aligned hsp hsp144 (by decide)
  refine reaches_materialize_4th outPtr 48 fun sInit hs48 => ?_
  have hf_all : (DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ∗ ptsTo outPtr .full sInit ∗ ptsTo remPtr dqRem rem ∗ heap paF saF) ⊢ |==>
      (StackBelow (rb.sp - 144#64) (stn - 144) ∗ ptsToUninit (rb.sp - 144#64) 96 ∗
        ptsTo (rb.sp - 144#64 + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 144#64 + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 144#64 + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsTo outPtr .full (sInit.take 8) ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsTo (outPtr + 9#64) .full ((sInit.drop 9).take 7) ∗
        ptsToUninit (outPtr + 0x10#64) 1 ∗ ptsTo (outPtr + 0x11#64) .full ((sInit.drop 17).take 23) ∗
        ptsTo (outPtr + 0x28#64) .full (sInit.drop 40) ∗ ptsTo remPtr dqRem rem ∗ heap paF saF) :=
    goal_bupd_trans _ _ _ (Entails.trans (sepConj_mono_left _ (deserFrame_to_uninit hsp0_nw hl)) (bupd_frame_r _ _))
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ (uninit48_split_err outPtr sInit hs48 hout48)) (bupd_frame_r _ _)))
        (Entails.trans (bupd_frame_l _ _) (Carbon.bupd_mono (by sep_perm))))
  refine reaches_bupd_from_2nd hf_all ?_
  have hpack := pack_msgDecode_err outPtr hout48 (sInit.take 8) ((sInit.drop 9).take 7) ((sInit.drop 17).take 23) (sInit.drop 40)
    (by simp [hs48]) (by simp [hs48]) (by simp [hs48]) (by simp [hs48])
  rcases hoff with ⟨rfl, hx0⟩ | ⟨rfl, hx19⟩
  · (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h0 := hx0) (hsp := hrsp)])
    sym_steps; sym_stack_free; sym_ret; rw [hdes]; refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro (fun pa' => ∃ₛ sa', ⌜pa0 - pn ≤ pa' ∧ sa0 - sn ≤ sa'⌝ ∗ MessageDeserializeOutOwnCt1AckByte outPtr .full (.error .msgDecode) ∗ ptsTo remPtr dqRem rem ∗ heap pa' sa') paF)
    refine Entails.trans ?_ (sepExists_intro (fun sa' => ⌜pa0 - pn ≤ paF ∧ sa0 - sn ≤ sa'⌝ ∗ MessageDeserializeOutOwnCt1AckByte outPtr .full (.error .msgDecode) ∗ ptsTo remPtr dqRem rem ∗ heap paF sa') saF)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl); sep_rw [hpack]; sep_cancel
  · (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h19 := hx19) (hsp := hrsp)])
    sym_steps; sym_stack_free; sym_ret; rw [hdes]; refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro (fun pa' => ∃ₛ sa', ⌜pa0 - pn ≤ pa' ∧ sa0 - sn ≤ sa'⌝ ∗ MessageDeserializeOutOwnCt1AckByte outPtr .full (.error .msgDecode) ∗ ptsTo remPtr dqRem rem ∗ heap pa' sa') paF)
    refine Entails.trans ?_ (sepExists_intro (fun sa' => ⌜pa0 - pn ≤ paF ∧ sa0 - sn ≤ sa'⌝ ∗ MessageDeserializeOutOwnCt1AckByte outPtr .full (.error .msgDecode) ∗ ptsTo remPtr dqRem rem ∗ heap paF sa') saF)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl); sep_rw [hpack]; sep_cancel

theorem sbfm_sxtb_bit31 (b : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (if (BitfieldOp.SBFM == BitfieldOp.UBFM) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) &&& 255#64
       else if (BitfieldOp.SBFM == BitfieldOp.SBFM) = true then
         BitVec.signExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b))))
       else BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) &&& 255#64)))[31] = b[7] := by
  have h1 : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false := rfl; have h2 : (BitfieldOp.SBFM == BitfieldOp.SBFM) = true := rfl
  rw [h1, h2]; simp [BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last]

theorem byte_and80_zero_iff (b : BitVec 8) : (b &&& 0x80#8 = 0#8) ↔ b[7] = false := by
  refine ⟨fun h => by simpa using congrArg (fun x : BitVec 8 => x[7]) h, fun h => ?_⟩
  ext i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h]

theorem varint_step_acc_eq (acc : BitVec 64) (bi : BitVec 8) (i : Nat) (hi : i < 10) :
    ((BitVec.zeroExtend 64 bi &&& 0x7f#64) <<< ((BitVec.ofNat 64 (7 * i)).toNat % 64)) ||| acc =
      acc ||| ((bi &&& 0x7f#8).zeroExtend 64 <<< (7 * i)) := by
  have h64 : 7 * i < 64 := by omega
  have h264 : 7 * i < 2 ^ 64 := Nat.lt_trans h64 (by decide)
  have hmod : (BitVec.ofNat 64 (7 * i)).toNat % 64 = 7 * i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h264, Nat.mod_eq_of_lt h64]
  have hand : (BitVec.zeroExtend 64 bi &&& 0x7f#64) = (bi &&& 0x7f#8).zeroExtend 64 := by ext j hj; by_cases h8 : j < 8 <;> simp [h8]
  rw [hmod, hand, BitVec.or_comm]

theorem min10_bv_eq {n : Nat} (hn : n < 2 ^ 63) :
    (if BitVec.ofNat 64 n < 10#64 then BitVec.ofNat 64 n else 10#64) = BitVec.ofNat 64 (Nat.min n 10) := by
  have hiff : (BitVec.ofNat 64 n < 10#64) ↔ n < 10 := by rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  simp only [Nat.min_def]; by_cases h : n < 10
  · have hb := hiff.mpr h; have hle : n ≤ 10 := by omega
    simp only [hb, hle, ↓reduceIte]
  · have hnb : ¬ BitVec.ofNat 64 n < 10#64 := mt hiff.mp h
    by_cases h10 : n = 10
    · subst h10; simp [hnb]
    · have hnle : ¬ n ≤ 10 := by omega
      simp only [hnb, hnle, ↓reduceIte]

theorem decodeVarintLoop_at_limit {i : Nat} {acc : BitVec 64} {bi : BitVec 8} {tl : List (BitVec 8)}
    {restLen : Nat} (hlim : i + 1 = Nat.min restLen 10) (htl : tl.length = restLen - (i + 1)) :
    let acc' := acc ||| ((bi &&& 0x7f#8).zeroExtend 64 <<< (7 * i))
    if bi[7] = true then decodeVarintLoop i acc (bi :: tl) = none
    else decodeVarintLoop i acc (bi :: tl) = some (acc', tl) := by
  intro acc'; simp only [Nat.min_def] at hlim
  by_cases hb7 : bi[7] = true
  · simp only [hb7, ↓reduceIte]; have hnz : ¬ (bi &&& 0x80#8 = 0#8) := by rw [byte_and80_zero_iff, hb7]; decide
    unfold decodeVarintLoop; simp only [hnz, ↓reduceIte, MAX_VARINT_BYTES_LEN]
    by_cases h10 : i + 1 = 10
    · simp only [h10, ↓reduceIte]
    · simp only [h10, ↓reduceIte]; rw [List.eq_nil_of_length_eq_zero (by split at hlim <;> omega : tl.length = 0)]; rfl
  · have hf7 : bi[7] = false := Bool.eq_false_iff.mpr hb7
    simp only [hb7, Bool.false_eq_true, ↓reduceIte]; unfold decodeVarintLoop; simp [(byte_and80_zero_iff bi).mpr hf7, acc']

theorem cap_ne_niche {cap : Nat} (hc : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 ∧ BitVec.ofNat 64 cap ≠ 0xffffffffffffffff#64 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have ht := congrArg BitVec.toNat h; have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    change cap + 1 = 0 at ht; omega
  · have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change cap = 18446744073709551615 at ht; omega

end LibsignalBinary.Proofs.Spqr.MsgCodecDefs
