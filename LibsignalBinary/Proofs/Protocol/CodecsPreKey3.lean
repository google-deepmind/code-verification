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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `P043` `PreKeyRecord::deserialize` Frame Invariants, Error Cleanup, & Epilogues (`Protocol.CodecsPreKey3`)

Proves stack-frame invariants, saved-register tracking, error cleanup (`+0x220`/`+0x204`/`+0x1e0`),
`DecodeError::push` (`+0x2dc`/`+0x274`/`+0x298`/`+0x2bc`), `DecodeError::from` (`+0x1dc`/`+0x1ac`/`+0x1bc`/`+0x1c8`),
and `Ok` epilogues (`+0x24c`, `+0x168`) for `PreKeyRecord::deserialize` (`P043`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPreKey3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  StackBelow regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit Reaches
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists_intro pure_sepConj_intro_left
  pers_dup bupd_intro bupd_mono bupd_frame_l bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded ObjDataAtom)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (SignalProtocolError)
open CryptoVerification.RecordCodecs (PreKeyRecord PreKeyRecordStructure)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCodecsCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord RustVecU8Own PreKeyRecordOwn
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
  SignalProtocolErrorValOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30
  drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (PreKeyRecordResultOwn)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  prostDecodeSubStack prostDecodeSubStack_bounds ptsToU64_pair_eq
  prostCost72_bounds prostPush0_facts prostKindNonOwning_of_word prostDecodeErrInner_to_box4
)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserializeAtom
  cst16_off3e0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_82Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_126Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_127Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_128Atom
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30

attribute [local irreducible]
  prostDecodeSubStack PreKeyRecordResultOwn
  ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn

abbrev preKeyRecordDeserializeAtom :=
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserializeAtom

/-! ## 1. Stack-Frame Predicates, Saved-Register Tracking, & Framing Helpers -/

@[expose] def PkrSavedRegsX19 (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 208#64 ∧ r.x29 = (rb.sp - 208#64) + 160#64 ∧ r.x19 = rb.x8 ∧
  CalleeSavedPreserved rb
    { r with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp }

@[expose] def PkrSavedRegs (rb r : MachineRegs) : Prop :=
  r.x20 = (rb.sp - 208#64) + 48#64 ∧ PkrSavedRegsX19 rb r

theorem pkrSavedRegsX19_step {rb r1 r2 : MachineRegs} (hs : PkrSavedRegsX19 rb r1)
    (hsp : r2.sp = rb.sp - 208#64 := by rfl) (hx29 : r2.x29 = (rb.sp - 208#64) + 160#64 := by rfl)
    (hx19 : r2.x19 = rb.x8 := by rfl)
    (hnext : CalleeSavedPreserved
      { r1 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp }
      { r2 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp } := by exact {}) :
    PkrSavedRegsX19 rb r2 :=
  ⟨hsp, hx29, hx19, CalleeSavedPreserved.trans hs.2.2.2 hnext⟩

theorem pkrSavedRegs_step {rb r1 r2 : MachineRegs} (hs : PkrSavedRegs rb r1)
    (hx20 : r2.x20 = (rb.sp - 208#64) + 48#64 := by rfl) (hsp : r2.sp = rb.sp - 208#64 := by rfl)
    (hx29 : r2.x29 = (rb.sp - 208#64) + 160#64 := by rfl) (hx19 : r2.x19 = rb.x8 := by rfl)
    (hnext : CalleeSavedPreserved
      { r1 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp }
      { r2 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp } := by exact {}) :
    PkrSavedRegs rb r2 :=
  ⟨hx20, pkrSavedRegsX19_step hs.2 hsp hx29 hx19 hnext⟩

theorem pkrSavedRegsX19_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : PkrSavedRegsX19 rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 208#64 := by rfl) (hx29 : rMid.x29 = (rb.sp - 208#64) + 160#64 := by rfl)
    (hx19 : rMid.x19 = rb.x8 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22, x29 := rMid.x29, sp := rMid.sp }
      rMid := by exact {}) :
    PkrSavedRegsX19 rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, _, _, hcs⟩
  exact ⟨hsp, hx29, hx19, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl, sp_eq := rfl,
    x23_eq := hmid.x23_eq.trans hcs.x23_eq, x24_eq := hmid.x24_eq.trans hcs.x24_eq,
    x25_eq := hmid.x25_eq.trans hcs.x25_eq, x26_eq := hmid.x26_eq.trans hcs.x26_eq,
    x27_eq := hmid.x27_eq.trans hcs.x27_eq, x28_eq := hmid.x28_eq.trans hcs.x28_eq,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq), d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq), d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq), d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq), d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

theorem pkrSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : PkrSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hx20 : rMid.x20 = (rb.sp - 208#64) + 48#64 := by rfl) (hsp : rMid.sp = rb.sp - 208#64 := by rfl)
    (hx29 : rMid.x29 = (rb.sp - 208#64) + 160#64 := by rfl) (hx19 : rMid.x19 = rb.x8 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22, x29 := rMid.x29, sp := rMid.sp }
      rMid := by exact {}) :
    PkrSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } :=
  ⟨hx20, pkrSavedRegsX19_after_call hs.2 hcall hsp hx29 hx19 hmid⟩

theorem pkr_csp_of_epilogue {rb rMid rEnd : MachineRegs} (hs : PkrSavedRegsX19 rb rMid)
    (hx19 : rEnd.x19 = rb.x19 := by rfl) (hx20 : rEnd.x20 = rb.x20 := by rfl)
    (hx21 : rEnd.x21 = rb.x21 := by rfl) (hx22 : rEnd.x22 = rb.x22 := by rfl)
    (hx23 : rEnd.x23 = rMid.x23 := by rfl) (hx24 : rEnd.x24 = rMid.x24 := by rfl)
    (hx25 : rEnd.x25 = rMid.x25 := by rfl) (hx26 : rEnd.x26 = rMid.x26 := by rfl)
    (hx27 : rEnd.x27 = rMid.x27 := by rfl) (hx28 : rEnd.x28 = rMid.x28 := by rfl)
    (hx29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl)
    (hsimd : rEnd.simd.v8.truncate 64 = rMid.simd.v8.truncate 64 ∧ rEnd.simd.v9.truncate 64 = rMid.simd.v9.truncate 64 ∧
      rEnd.simd.v10.truncate 64 = rMid.simd.v10.truncate 64 ∧ rEnd.simd.v11.truncate 64 = rMid.simd.v11.truncate 64 ∧
      rEnd.simd.v12.truncate 64 = rMid.simd.v12.truncate 64 ∧ rEnd.simd.v13.truncate 64 = rMid.simd.v13.truncate 64 ∧
      rEnd.simd.v14.truncate 64 = rMid.simd.v14.truncate 64 ∧ rEnd.simd.v15.truncate 64 = rMid.simd.v15.truncate 64 :=
      by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    CalleeSavedPreserved rb rEnd := by
  rcases hs with ⟨_, _, _, hcs⟩; rcases hsimd with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22, x29_eq := hx29, sp_eq := hsp,
    x23_eq := hx23.trans hcs.x23_eq, x24_eq := hx24.trans hcs.x24_eq, x25_eq := hx25.trans hcs.x25_eq,
    x26_eq := hx26.trans hcs.x26_eq, x27_eq := hx27.trans hcs.x27_eq, x28_eq := hx28.trans hcs.x28_eq,
    d8_eq := s8.trans hcs.d8_eq, d9_eq := s9.trans hcs.d9_eq, d10_eq := s10.trans hcs.d10_eq,
    d11_eq := s11.trans hcs.d11_eq, d12_eq := s12.trans hcs.d12_eq, d13_eq := s13.trans hcs.d13_eq,
    d14_eq := s14.trans hcs.d14_eq, d15_eq := s15.trans hcs.d15_eq }

@[expose] def PkrSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 208#64) subStack ∗
  ptsTo (rb.sp - 208#64 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 208#64 + 176#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 208#64 + 192#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

@[expose] def PkrFieldsStackOwn (block : BitVec 64 → Nat → SepProp)
    (sp0 : BitVec 64) (st : PreKeyRecordStructure) : SepProp :=
  RustVecU8Own block (sp0 + 48#64) .full st.publicKey ∗
  RustVecU8Own block (sp0 + 72#64) .full st.privateKey ∗
  ptsToU32 (sp0 + 96#64) .full st.id ∗ ptsToUninit (sp0 + 100#64) 4

attribute [local irreducible] PkrFieldsStackOwn

@[expose] def PkrDeserPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (res : Except SignalProtocolError PreKeyRecord)
    (physMin slotsMin stackCap : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stackCap ∗
      (∃ₛ pa sa : Nat, ⌜physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
        PreKeyRecordResultOwn m.Block sretPtr res ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa)

theorem pkr_sub208_bound {rb : MachineRegs} {n : Nat} (hsp208 : 208 + n ≤ rb.sp.toNat) :
    (rb.sp - 208#64).toNat + 208 ≤ 2 ^ 64 := by
  have hle : (208#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 208 ≤ rb.sp.toNat; omega
  have hlt := rb.sp.isLt; rw [BitVec.toNat_sub_of_le hle]; change rb.sp.toNat - 208 + 208 ≤ 2 ^ 64; omega

theorem pkr_sub208_align16 {rb : MachineRegs} {n : Nat}
    (hal : rb.sp.toNat % 16 = 0) (hsp208 : 208 + n ≤ rb.sp.toNat) :
    (rb.sp - 208#64).toNat % 16 = 0 := by
  have hle : (208#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 208 ≤ rb.sp.toNat; omega
  rw [BitVec.toNat_sub_of_le hle]; change (rb.sp.toNat - 208) % 16 = 0; omega

theorem pkr_off_eq (sp0 : BitVec 64) :
    (sp0 + 160#64) - 56#64 = sp0 + 104#64 ∧ (sp0 + 160#64) - 48#64 = sp0 + 112#64 ∧
    (sp0 + 160#64) - 40#64 = sp0 + 120#64 ∧ (sp0 + 160#64) - 32#64 = sp0 + 128#64 ∧
    (sp0 + 48#64) + 24#64 = sp0 + 72#64 ∧ (sp0 + 48#64) + 40#64 = sp0 + 88#64 ∧
    (sp0 + 48#64) + 48#64 = sp0 + 96#64 ∧ (sp0 + 48#64) + 8#64 = sp0 + 56#64 ∧
    (sp0 + 48#64) + 16#64 = sp0 + 64#64 ∧ (sp0 + 72#64) + 8#64 = sp0 + 80#64 ∧
    (sp0 + 72#64) + 16#64 = sp0 + 88#64 ∧ (sp0 + 32#64) + 8#64 = sp0 + 40#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem pkr_sp0_off_bd {sp0 : BitVec 64} {off sz : Nat}
    (hbd : sp0.toNat + 208 ≤ 2 ^ 64) (hle : off + sz ≤ 208) (hpos : 1 ≤ sz := by decide) :
    (sp0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : sp0.toNat + off < 2 ^ 64)]; omega

theorem pkr_regs_x19 {rb r : MachineRegs} (hs : PkrSavedRegsX19 rb r) :
    r = { r with
      x19 := rb.x8, x29 := (rb.sp - 208#64) + 160#64, sp := rb.sp - 208#64 } := by
  rcases hs with ⟨hsp, h29, h19, _⟩; cases r; dsimp at *; subst hsp h29 h19; rfl

theorem pkr_regs_x19_x0 {rb r : MachineRegs} (hs : PkrSavedRegsX19 rb r) {v0 : BitVec 64} (hx0 : r.x0 = v0) :
    r = { r with
      x0 := v0, x19 := rb.x8, x29 := (rb.sp - 208#64) + 160#64, sp := rb.sp - 208#64 } := by
  rcases hs with ⟨hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx0 hsp h29 h19; rfl

theorem pkr_regs_full {rb r : MachineRegs} (hs : PkrSavedRegs rb r) :
    r = { r with
      x19 := rb.x8, x20 := (rb.sp - 208#64) + 48#64,
      x29 := (rb.sp - 208#64) + 160#64, sp := rb.sp - 208#64 } := by
  rcases hs with ⟨h20, hsp, h29, h19, _⟩; cases r; dsimp at *; subst h20 hsp h29 h19; rfl

theorem pkr_uninit_split (base : BitVec 64) (a b total : Nat)
    (hle : a + b ≤ total) (hbd : base.toNat + total ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 a) (total - a) =
      (ptsToUninit (base + BitVec.ofNat 64 a) b ∗ ptsToUninit (base + BitVec.ofNat 64 (a + b)) (total - (a + b))) := by
  have h2 : (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [show total - a = b + (total - (a + b)) by omega, ptsToUninit_add (by omega), h2]

theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post) (hperm : rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) h

theorem pkr_reaches_mat {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest R : SepProp} {r : MachineRegs} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : rest ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo addr .full bs ∗ R)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hperm)) (by sep_perm))
    (Reaches.materialize_uninit addr len fun bs hbs => Reaches.mono_pre (by sep_perm) (hk bs hbs))

theorem pkr_reaches_forget {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest R : SepProp} {r : MachineRegs} (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    {post : BitVec 64 → SepProp} (hlen : bs.length = len) (hperm : rest ⊢ ptsTo addr .full bs ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr len ∗ R)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  subst hlen
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hperm)) ?_
  have hb := Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R)
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn r) hb) (bupd_frame_l (regsOwn r) _)))
      (bupd_frame_l ctx _)) hk

theorem le128_roundtrip {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h; done)
  exact Carbon.Pure.leBytes128_word128OfBytesLE
    (xs := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) (off := 0) (by simp)

theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]
  refine ⟨fun heq => ?_, fun h0 => h0 ▸ rfl⟩
  have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht

private theorem ofNat64_ne_zero_of_lt63 {n : Nat} (hne : n ≠ 0) (h63 : n < 2 ^ 63) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro hz
  exact hne ((ofNat64_eq_zero_iff (Nat.lt_trans h63 (by decide))).mp hz)

private theorem pkr_ptsTo_append8 (base : BitVec 64) (w : BitVec 64) (tail : List (BitVec 8))
    (hlen : 8 + tail.length ≤ 2 ^ 64) :
    (ptsTo base .full (leBytes64 w) ∗ ptsTo (base + 8#64) .full tail) =
      ptsTo base .full (leBytes64 w ++ tail) := by
  have h := ptsTo_append (addr := base) (dq := .full) (bs1 := leBytes64 w) (bs2 := tail)
    (by rw [Carbon.Pure.leBytes64_length]; exact hlen)
  rw [Carbon.Pure.leBytes64_length] at h; exact h.symm

private theorem pkr_ptsTo_append16 (base : BitVec 64) (w1 w2 : BitVec 64) (tail : List (BitVec 8))
    (hlen : 16 + tail.length ≤ 2 ^ 64) :
    (ptsTo base .full (leBytes64 w1 ++ leBytes64 w2) ∗ ptsTo (base + 16#64) .full tail) =
      ptsTo base .full (leBytes64 w1 ++ (leBytes64 w2 ++ tail)) := by
  have h := ptsTo_append (addr := base) (dq := .full) (bs1 := leBytes64 w1 ++ leBytes64 w2) (bs2 := tail)
    (by rw [show (leBytes64 w1 ++ leBytes64 w2).length = 16 from rfl]; exact hlen)
  rw [show (leBytes64 w1 ++ leBytes64 w2).length = 16 from rfl, List.append_assoc] at h; exact h.symm

private def callRetRegs {r1 r2 : MachineRegs} (_ : CalleeSavedPreserved r1 r2) : MachineRegs := r2

/-- Shared environment bundle for `P043` `PreKeyRecord::deserialize` epilogues and error paths. -/
structure PkrBaseEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] where
  m : MallocngIface onExit pl
  slicePtr : BitVec 64
  dqSlice : Dfrac
  bs : List (BitVec 8)
  physMin : Nat
  slotsMin : Nat
  stackCap : Nat
  rb : MachineRegs
  hsp : rb.sp.toNat % 16 = 0
  hsp_cap : stackCap ≤ rb.sp.toNat
  hstack_sub : 208 + prostDecodeSubStack m ≤ stackCap
  hsret_bd : rb.x8.toNat + 56 ≤ 2 ^ 64
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hcodecs : ctx ⊢ ProtocolCodecsCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hwire : ProtocolExtWire onExit pl ctx m

section BaseEnvHelpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

theorem PkrBaseEnv.hcode (E : PkrBaseEnv (onExit := onExit) (pl := pl) ctx) :
    ctx ⊢ CodeAtomLoaded preKeyRecordDeserializeAtom pl :=
  Entails.trans E.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)

theorem PkrBaseEnv.hsp208_al (E : PkrBaseEnv (onExit := onExit) (pl := pl) ctx) :
    (E.rb.sp - 208#64).toNat % 16 = 0 :=
  pkr_sub208_align16 E.hsp (n := E.stackCap - 208) (by have := E.hsp_cap; have := E.hstack_sub; omega)

theorem PkrBaseEnv.hsp208_bd (E : PkrBaseEnv (onExit := onExit) (pl := pl) ctx) :
    (E.rb.sp - 208#64).toNat + 208 ≤ 2 ^ 64 :=
  pkr_sub208_bound (n := E.stackCap - 208) (by have := E.hsp_cap; have := E.hstack_sub; omega)

abbrev PkrBaseEnv.post (E : PkrBaseEnv (onExit := onExit) (pl := pl) ctx)
    (res : Except SignalProtocolError PreKeyRecord) : BitVec 64 → SepProp :=
  PkrDeserPost E.m E.rb.x8 E.slicePtr E.dqSlice E.bs res E.physMin E.slotsMin E.stackCap E.rb

end BaseEnvHelpers

/-! ## 2. Error Cleanup (`+0x220`, `+0x204`, `+0x1e0`) -/

private theorem pkr_vec_buf_clear (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (if cap = 0 then emp
     else ptsTo bufPtr .full v ∗
       (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
        else emp)) ⊢
      |==> (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  by_cases hc : cap = 0
  · simp only [hc, ↓reduceIte]; exact bupd_intro _
  · simp only [hc, ↓reduceIte]
    have hu := ptsToUninit_add (addr := bufPtr) (m := v.length) (n := cap - v.length) (by omega)
    rw [show v.length + (cap - v.length) = cap by omega] at hu
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr v))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    exact Entails.trans (by sep_perm) (sepConj_mono_left (block bufPtr cap) (Entails.of_eq hu.symm))

private theorem pkr_reaches_clear_vec_buf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest F : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hextract : rest ⊢ (if cap = 0 then emp
      else ptsTo bufPtr .full v ∗
        (if (Dfrac.full : Dfrac) = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
         else emp)) ∗ F)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ ((if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have hb := Entails.trans (sepConj_mono_left F (pkr_vec_buf_clear block bufPtr cap v hle hbd)) (bupd_frame_r _ F)
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn r) hb) (bupd_frame_l (regsOwn r) _)))
      (bupd_frame_l ctx _)) hk

private theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)

private theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {callerAtom : Carbon.ObjLink.CodeAtom} {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded callerAtom pl) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hrel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) (hsplit : state ⊢ state ∗ ctx)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded callerAtom pl) →
      (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post) :
    Reaches onExit pc state post := by
  have hfull : RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
    simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
      roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size) (by omega) hrel hlen
  have hout : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl)) (Entails.trans hro hfull))
  have hpre : state ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ⊢ ctx := sepConj_elim_left _ _
  exact hk hsub (Entails.trans hsub hcode) (by rw [hlen]; omega)

private theorem cst16_off3e0_bytes_eq :
    cst16_off3e0Atom.bytes = leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64) := by decide

section Epilogues

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (E : PkrBaseEnv (onExit := onExit) (pl := pl) ctx)

private theorem pkr_ret_finish {R : SepProp} (rbEnd : MachineRegs)
    (res : Except SignalProtocolError PreKeyRecord) (paCur saCur : Nat)
    (hpa : E.physMin ≤ paCur) (hsa : E.slotsMin ≤ saCur)
    (hcsp : CalleeSavedPreserved E.rb rbEnd)
    (hent : R ⊢ PreKeyRecordResultOwn E.m.Block E.rb.x8 res ∗
      ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur) :
    Reaches onExit E.rb.x30 (StackBelow E.rb.sp E.stackCap ∗ ctx ∗ regsOwn rbEnd ∗ R) (E.post res) := by
  refine Carbon.Reaches.ret (Q := fun _ =>
    StackBelow E.rb.sp E.stackCap ∗ (∃ₛ pa sa : Nat, ⌜E.physMin ≤ pa ∧ E.slotsMin ≤ sa⌝ ∗
      PreKeyRecordResultOwn E.m.Block E.rb.x8 res ∗ ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap pa sa)) rfl hcsp ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hent))) ?_
  refine Entails.trans (by sep_cancel :
    (StackBelow E.rb.sp E.stackCap ∗ ctx ∗ regsOwn rbEnd ∗
      PreKeyRecordResultOwn E.m.Block E.rb.x8 res ∗ ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur) ⊢
    (regsOwn rbEnd ∗ StackBelow E.rb.sp E.stackCap ∗
      PreKeyRecordResultOwn E.m.Block E.rb.x8 res ∗ ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur)) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ paCur)
  refine Entails.trans ?_ (sepExists_intro _ saCur)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

private theorem pkr_err_drop_at_220 {r : MachineRegs} (errPtr : BitVec 64) (paCur saCur : Nat)
    (hpa_min : E.physMin ≤ paCur) (hsa_min : E.slotsMin ≤ saCur)
    (hs : PkrSavedRegsX19 E.rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x220#64)
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.rb (E.stackCap - 208) ∗
        ptsToUninit (E.rb.sp - 208#64) 160 ∗ ptsToUninit E.rb.x8 56 ∗
        ProstDecodeErrorBoxOwn E.m.Block 4 errPtr ∗ ptsTo E.slicePtr E.dqSlice E.bs ∗
        E.m.Heap paCur saCur)
      (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_al := E.hsp208_al; have hsp208_bd := E.hsp208_bd
  have hro3e0 : ctx ⊢ RODataAtomLoaded cst16_off3e0Atom pl :=
    Entails.trans E.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv220 := E.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x220
  have hdrop_st : 32 + E.m.freeStackNeed ≤ E.stackCap - 208 := by
    have hb := (prostDecodeSubStack_bounds E.m).2.2.2.2.2.2.2.1; have := E.hstack_sub; omega
  dsimp only [PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x19_x0 hs hx0]
  sym_call (drop_glue_decode_error_box_atom_ok E.m errPtr 4 paCur saCur E.hpl E.halloc E.hrt E.hm)
  have hcs_d : CalleeSavedPreserved _ _ := ‹_›; have hs_d := pkrSavedRegsX19_after_call hs hcs_d
  have hsplit56 : ptsToUninit E.rb.x8 56 =
      (ptsToUninit E.rb.x8 16 ∗ ptsToUninit (E.rb.x8 + 16#64) 24 ∗ ptsToUninit (E.rb.x8 + 40#64) 16) := by
    rw [show ptsToUninit E.rb.x8 56 = ptsToUninit (E.rb.x8 + 0#64) (56 - 0) by rw [BitVec.add_zero],
      pkr_uninit_split E.rb.x8 0 16 56 (by omega) E.hsret_bd,
      pkr_uninit_split E.rb.x8 16 24 56 (by omega) E.hsret_bd, BitVec.add_zero]
  rw [ptsToUninit_add (addr := E.rb.sp - 208#64) (m := 16) (n := 144) (by decide), hsplit56]
  refine pkr_reaches_mat (E.rb.sp - 208#64) 16 (by sep_frame; exact Entails.rfl) fun sc16 hsc16 => ?_
  refine pkr_reaches_mat (E.rb.x8 + 16#64) 24 (by sep_frame; exact Entails.rfl) fun mid24 hmid24 => ?_
  refine reaches_with_roData hcode hro3e0 rfl rfl
    (by sep_rw [Entails.of_eq (pers_dup ctx)]; sep_perm) fun _hsub hcode' hroBd => ?_
  have hroBd16 : (pl.atomAddr cst16_off3e0Atom.id).toNat + 16 ≤ 2 ^ 64 := hroBd
  rw [cst16_off3e0_bytes_eq]; sym_steps
  have hcst_rt : leBytes128 ((speTagBaseWord + 2#64) ++ vecNoneNicheWord) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64) := by decide
  rw [le128_roundtrip hsc16, hcst_rt]; sym_stack_free; sym_bind_regs rbEnd
  refine pkr_ret_finish E rbEnd (.error .invalidProtobufEncoding) paCur saCur hpa_min hsa_min (pkr_csp_of_epilogue hs_d) ?_
  have hpack_err :
      (ptsTo E.rb.x8 .full (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) ∗
       ptsTo (E.rb.x8 + 16#64) .full mid24 ∗ ptsTo (E.rb.x8 + 40#64) .full sc16) ⊢
      PreKeyRecordResultOwn E.m.Block E.rb.x8 (.error .invalidProtobufEncoding) := by
    rw [ptsToU64_pair_eq E.rb.x8 vecNoneNicheWord (speTagBaseWord + 2#64)]
    have h40 : (ptsTo (E.rb.x8 + 16#64) .full mid24 ∗ ptsTo (E.rb.x8 + 40#64) .full sc16) =
        ptsTo ((E.rb.x8 + 8#64) + 8#64) .full (mid24 ++ sc16) := by
      have h := ptsTo_append (addr := E.rb.x8 + 16#64) (dq := .full) (bs1 := mid24) (bs2 := sc16)
        (by rw [hmid24, hsc16]; omega)
      rw [hmid24, show (E.rb.x8 + 16#64 : BitVec 64) + 24#64 = E.rb.x8 + 40#64 by bv_omega] at h
      rw [show (E.rb.x8 + 8#64 : BitVec 64) + 8#64 = E.rb.x8 + 16#64 by bv_omega]; exact h.symm
    rw [h40, sepConj_assoc]; unfold PreKeyRecordResultOwn SignalProtocolErrorOwn
    refine pure_sepConj_intro_left E.hsret_bd (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ (.copy 2 (mid24 ++ sc16)))
    refine pure_sepConj_intro_left (fun _ h => by injection h with h'; omega) ?_
    dsimp only [SignalProtocolErrorValOwn]; have hsret_bd := E.hsret_bd
    exact pure_sepConj_intro_left ⟨by bv_omega, by decide, by rw [List.length_append, hmid24, hsc16]⟩ Entails.rfl
  sep_rw [hpack_err]; sep_cancel

private theorem pkr_err_free_priv_at_204 {r : MachineRegs} (errPtr privPtr : BitVec 64)
    (privCap paCur saCur : Nat) (hc_63 : privCap < 2 ^ 63) (hp_ne : privPtr ≠ 0#64)
    (hpa_min : E.physMin ≤ paCur) (hsa_min : E.slotsMin ≤ saCur)
    (hs : PkrSavedRegsX19 E.rb r)
    (hx0 : r.x0 = errPtr) (hx20 : r.x20 = BitVec.ofNat 64 privCap) (hx21 : r.x21 = privPtr) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x204#64)
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.rb (E.stackCap - 208) ∗
        ptsToUninit (E.rb.sp - 208#64) 160 ∗
        (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ E.m.Block privPtr privCap) ∗
        ptsToUninit E.rb.x8 56 ∗ ProstDecodeErrorBoxOwn E.m.Block 4 errPtr ∗
        ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur)
      (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_al := E.hsp208_al
  have hv218 := E.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x218
  have hfree_st : E.m.freeStackNeed ≤ E.stackCap - 208 := by
    have hb := (prostDecodeSubStack_bounds E.m).2.2.2.2.2.2.2.2.1; have := E.hstack_sub; omega
  dsimp only [PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := errPtr, x19 := E.rb.x8, x20 := BitVec.ofNat 64 privCap, x21 := privPtr,
      x29 := (E.rb.sp - 208#64) + 160#64, sp := E.rb.sp - 208#64 } by
    rcases hs with ⟨hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx0 hx20 hx21 hsp h29 h19; rfl]
  by_cases hc : privCap = 0
  · subst hc; simp only [↓reduceIte]; sym_branch hcbz
    apply reaches_perm_from_2nd (pkr_err_drop_at_220 E errPtr paCur saCur hpa_min hsa_min (pkrSavedRegsX19_step hs) rfl)
    dsimp only [PkrSavedArea]; sep_frame
  · simp only [hc, ↓reduceIte]
    have hc_ne0 := ofNat64_ne_zero_of_lt63 hc hc_63
    sym_branch hcbz; sym_steps
    sym_call (dealloc_no_refund_in_runtime_ctx E.m privPtr privCap paCur saCur E.hpl E.hrt E.hm)
    have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := pkrSavedRegsX19_after_call hs hcs_c
    sym_steps 1
    apply reaches_perm_from_2nd (pkr_err_drop_at_220 E errPtr paCur saCur hpa_min hsa_min (pkrSavedRegsX19_step hs_c) rfl)
    dsimp only [PkrSavedArea]; sep_frame

private theorem pkr_err_forget_fields_to_204 {r : MachineRegs}
    (errPtr pubPtr privPtr : BitVec 64) (pubCap privCap paCur saCur : Nat)
    (st : PreKeyRecordStructure) (hcPriv63 : privCap < 2 ^ 63) (hpPrivNe : privPtr ≠ 0#64)
    (hpa_min : E.physMin ≤ paCur) (hsa_min : E.slotsMin ≤ saCur) (hs : PkrSavedRegsX19 E.rb r)
    (hx0 : r.x0 = errPtr) (hx20 : r.x20 = BitVec.ofNat 64 privCap) (hx21 : r.x21 = privPtr) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x204#64)
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.rb (E.stackCap - 208) ∗
        ptsToUninit (E.rb.sp - 208#64) 48 ∗
        ptsTo (E.rb.sp - 208#64 + 48#64) .full (leBytes64 (BitVec.ofNat 64 pubCap)) ∗
        ptsTo (E.rb.sp - 208#64 + 56#64) .full (leBytes64 pubPtr) ∗
        ptsTo (E.rb.sp - 208#64 + 64#64) .full (leBytes64 (BitVec.ofNat 64 st.publicKey.length)) ∗
        ptsTo (E.rb.sp - 208#64 + 72#64) .full (leBytes64 (BitVec.ofNat 64 privCap) ++ leBytes64 privPtr) ∗
        ptsTo (E.rb.sp - 208#64 + 88#64) .full (leBytes64 (BitVec.ofNat 64 st.privateKey.length)) ∗
        ptsTo (E.rb.sp - 208#64 + 96#64) .full (leBytes32 st.id) ∗
        ptsToUninit (E.rb.sp - 208#64 + 100#64) 4 ∗ ptsToUninit (E.rb.sp - 208#64 + 104#64) 56 ∗
        (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ E.m.Block privPtr privCap) ∗
        ptsToUninit E.rb.x8 56 ∗ ProstDecodeErrorBoxOwn E.m.Block 4 errPtr ∗
        ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur)
      (E.post (.error .invalidProtobufEncoding)) := by
  have hsp208_bd := E.hsp208_bd
  have hmerge160 : ptsToUninit (E.rb.sp - 208#64) 160 =
      (ptsToUninit (E.rb.sp - 208#64) 48 ∗ ptsToUninit (E.rb.sp - 208#64 + 48#64) 8 ∗
       ptsToUninit (E.rb.sp - 208#64 + 56#64) 8 ∗ ptsToUninit (E.rb.sp - 208#64 + 64#64) 8 ∗
       ptsToUninit (E.rb.sp - 208#64 + 72#64) 16 ∗ ptsToUninit (E.rb.sp - 208#64 + 88#64) 8 ∗
       ptsToUninit (E.rb.sp - 208#64 + 96#64) 4 ∗ ptsToUninit (E.rb.sp - 208#64 + 100#64) 4 ∗
       ptsToUninit (E.rb.sp - 208#64 + 104#64) 56) := by
    rw [show ptsToUninit (E.rb.sp - 208#64) 160 = ptsToUninit ((E.rb.sp - 208#64) + 0#64) (160 - 0) by rw [BitVec.add_zero],
      pkr_uninit_split (E.rb.sp - 208#64) 0 48 160 (by omega) (by omega),
      pkr_uninit_split (E.rb.sp - 208#64) 48 8 160 (by omega) (by omega),
      pkr_uninit_split (E.rb.sp - 208#64) 56 8 160 (by omega) (by omega),
      pkr_uninit_split (E.rb.sp - 208#64) 64 8 160 (by omega) (by omega),
      pkr_uninit_split (E.rb.sp - 208#64) 72 16 160 (by omega) (by omega),
      pkr_uninit_split (E.rb.sp - 208#64) 88 8 160 (by omega) (by omega),
      pkr_uninit_split (E.rb.sp - 208#64) 96 4 160 (by omega) (by omega),
      pkr_uninit_split (E.rb.sp - 208#64) 100 4 160 (by omega) (by omega), BitVec.add_zero]
  refine pkr_reaches_forget (E.rb.sp - 208#64 + 48#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine pkr_reaches_forget (E.rb.sp - 208#64 + 56#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine pkr_reaches_forget (E.rb.sp - 208#64 + 64#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine pkr_reaches_forget (E.rb.sp - 208#64 + 72#64) _ 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine pkr_reaches_forget (E.rb.sp - 208#64 + 88#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine pkr_reaches_forget (E.rb.sp - 208#64 + 96#64) _ 4 rfl (by sep_frame; exact Entails.rfl) ?_
  apply reaches_perm_from_2nd
    (pkr_err_free_priv_at_204 E errPtr privPtr privCap paCur saCur hcPriv63 hpPrivNe hpa_min hsa_min hs hx0 hx20 hx21)
  rw [hmerge160]; sep_frame

theorem pkr_err_at_1e0 {r : MachineRegs} (errPtr : BitVec 64) (st : PreKeyRecordStructure)
    (paCur saCur : Nat) (hpa_min : E.physMin ≤ paCur) (hsa_min : E.slotsMin ≤ saCur)
    (hs : PkrSavedRegsX19 E.rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.rb (E.stackCap - 208) ∗
        ptsToUninit (E.rb.sp - 208#64) 48 ∗ PkrFieldsStackOwn E.m.Block (E.rb.sp - 208#64) st ∗
        ptsToUninit (E.rb.sp - 208#64 + 104#64) 56 ∗ ptsToUninit E.rb.x8 56 ∗
        ProstDecodeErrorBoxOwn E.m.Block 4 errPtr ∗ ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur)
      (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_al := E.hsp208_al; have hsp208_bd := E.hsp208_bd
  have hv1fc := E.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x1fc
  have hfree_st : E.m.freeStackNeed ≤ E.stackCap - 208 := by
    have hb := (prostDecodeSubStack_bounds E.m).2.2.2.2.2.2.2.2.1; have := E.hstack_sub; omega
  rcases pkr_off_eq (E.rb.sp - 208#64) with ⟨_, _, _, _, _, _, _, h48_8, h48_16, h72_8, h72_16, _⟩
  dsimp only [PkrSavedArea]; unfold PkrFieldsStackOwn
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x19_x0 hs hx0]
  sym_open_inv [RustVecU8Own] as
    ⟨pubCap, pubPtr, privCap, privPtr, _, hlePub, hcPub63, hpPubNe, hbdPub, _, hlePriv, hcPriv63, hpPrivNe, hbdPriv⟩
  dsimp only [ptsToU64, ptsToU32]; rw [h48_8, h48_16, h72_8, h72_16]
  refine pkr_reaches_clear_vec_buf E.m.Block pubPtr pubCap st.publicKey hlePub hbdPub (by sep_frame; exact Entails.rfl) ?_
  refine pkr_reaches_clear_vec_buf E.m.Block privPtr privCap st.privateKey hlePriv hbdPriv (by sep_frame; exact Entails.rfl) ?_
  have hp72 : (ptsTo (E.rb.sp - 208#64 + 72#64) .full (leBytes64 (BitVec.ofNat 64 privCap)) ∗
      ptsTo (E.rb.sp - 208#64 + 80#64) .full (leBytes64 privPtr)) =
      ptsTo (E.rb.sp - 208#64 + 72#64) .full (leBytes64 (BitVec.ofNat 64 privCap) ++ leBytes64 privPtr) := by
    have h := (ptsToU64_pair_eq (E.rb.sp - 208#64 + 72#64) (BitVec.ofNat 64 privCap) privPtr).symm
    rwa [h72_8] at h
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right _ (by sep_rw [Entails.of_eq hp72]; exact Entails.rfl))) ?_
  by_cases hcPub : pubCap = 0
  · subst hcPub; simp only [↓reduceIte]; sym_steps 2; sym_branch hcbz
    apply reaches_perm_from_2nd
      (pkr_err_forget_fields_to_204 E errPtr pubPtr privPtr 0 privCap paCur saCur st
        hcPriv63 hpPrivNe hpa_min hsa_min (pkrSavedRegsX19_step hs) rfl rfl rfl)
    dsimp only [PkrSavedArea]; sep_frame
  · simp only [hcPub, ↓reduceIte]
    have hc_ne0 := ofNat64_ne_zero_of_lt63 hcPub hcPub63
    sym_steps 2; sym_branch hcbz; sym_steps
    sym_call (dealloc_no_refund_in_runtime_ctx E.m pubPtr pubCap paCur saCur E.hpl E.hrt E.hm)
    have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := pkrSavedRegsX19_after_call hs hcs_c
    sym_steps 1
    apply reaches_perm_from_2nd
      (pkr_err_forget_fields_to_204 E errPtr pubPtr privPtr pubCap privCap paCur saCur st
        hcPriv63 hpPrivNe hpa_min hsa_min (pkrSavedRegsX19_step hs_c) rfl rfl rfl)
    dsimp only [PkrSavedArea]; sep_frame

/-! ## 3. `DecodeError::push` (`+0x2dc`/`+0x274`/`+0x298`/`+0x2bc`) & `DecodeError::from` (`+0x1dc`/`+0x1ac..+0x1c8`) -/

abbrev pkrPushPre (r : MachineRegs) (errPtr : BitVec 64) (st : PreKeyRecordStructure)
    (paCur saCur : Nat) : SepProp :=
  ctx ∗ regsOwn r ∗ PkrSavedArea E.rb (E.stackCap - 208) ∗
    ptsToUninit (E.rb.sp - 208#64) 48 ∗ PkrFieldsStackOwn E.m.Block (E.rb.sp - 208#64) st ∗
    ptsToUninit (E.rb.sp - 208#64 + 104#64) 8 ∗ ptsToUninit (E.rb.sp - 208#64 + 112#64) 48 ∗
    ProstDecodeErr0Own E.m.Block errPtr ∗ ptsToUninit E.rb.x8 56 ∗
    ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur

abbrev pkrFromPre (r : MachineRegs) (st : PreKeyRecordStructure) (paCur saCur : Nat) : SepProp :=
  ctx ∗ regsOwn r ∗ PkrSavedArea E.rb (E.stackCap - 208) ∗
    ptsToUninit (E.rb.sp - 208#64) 48 ∗ PkrFieldsStackOwn E.m.Block (E.rb.sp - 208#64) st ∗
    ptsToUninit (E.rb.sp - 208#64 + 104#64) 8 ∗ ptsToUninit (E.rb.sp - 208#64 + 112#64) 48 ∗
    ptsToUninit E.rb.x8 56 ∗ ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur

private theorem pkr_push_at_2dc {r : MachineRegs} (errPtr msgPtr fieldPtr fieldLen : BitVec 64)
    (st : PreKeyRecordStructure) (paCur saCur : Nat)
    (hpa_push : 2200000 ≤ paCur) (hsa_push : 36 ≤ saCur)
    (hpa_min : E.physMin ≤ paCur - 2200000) (hsa_min : E.slotsMin ≤ saCur - 36)
    (hs : PkrSavedRegsX19 E.rb r) (hx0 : r.x0 = E.rb.sp - 208#64 + 112#64)
    (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = 21#64) (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x2dc#64)
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.rb (E.stackCap - 208) ∗
        ptsToUninit (E.rb.sp - 208#64) 48 ∗ PkrFieldsStackOwn E.m.Block (E.rb.sp - 208#64) st ∗
        ptsToUninit (E.rb.sp - 208#64 + 104#64) 8 ∗ ptsToU64 (E.rb.sp - 208#64 + 112#64) .full errPtr ∗
        ptsToUninit (E.rb.sp - 208#64 + 120#64) 40 ∗ ProstDecodeErr0Own E.m.Block errPtr ∗
        ptsToUninit E.rb.x8 56 ∗ ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur)
      (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_al := E.hsp208_al; have hsp208_bd := E.hsp208_bd
  have hv2dc := E.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x2dc
  have hpush_st : 176 + Nat.max E.m.mallocStackNeed E.m.reallocStackNeed ≤ E.stackCap - 208 := by
    have hb := (prostDecodeSubStack_bounds E.m).2.2.2.2.2.2.1; have := E.hstack_sub; omega
  have hoff48 := (pkr_off_eq (E.rb.sp - 208#64)).2.1
  obtain ⟨hbud, hcap4, hpa_af, hsa_af⟩ := prostPush0_facts hpa_push hsa_push
  dsimp only [PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := E.rb.sp - 208#64 + 112#64, x1 := msgPtr, x2 := 21#64, x3 := fieldPtr, x4 := fieldLen,
      x19 := E.rb.x8, x29 := (E.rb.sp - 208#64) + 160#64, sp := E.rb.sp - 208#64 } by
    rcases hs with ⟨hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx0 hx1 hx2 hx3 hx4 hsp h29 h19; rfl]
  sym_open_inv [ProstDecodeErr0Own] as ⟨kindBytes, hkind⟩
  let entry : ProstStackEntry := ⟨msgPtr, 21#64, fieldPtr, fieldLen⟩
  sym_call (E.hwire.prost_err_push_ok (E.rb.sp - 208#64 + 112#64) .full errPtr kindBytes 0 [] entry paCur saCur)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := pkrSavedRegsX19_after_call hs hcs_c
  sep_rw [prostDecodeErrInner_to_box4 E.m.Block errPtr [entry] hkind (by rw [hcap4] : prostPushCapAfter 0 0 ≤ 4)]
  dsimp only [ptsToU64]; sym_steps
  refine pkr_reaches_forget (E.rb.sp - 208#64 + 112#64) (leBytes64 errPtr) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  have hm56 : ptsToUninit (E.rb.sp - 208#64 + 104#64) 56 =
      (ptsToUninit (E.rb.sp - 208#64 + 104#64) 8 ∗ ptsToUninit (E.rb.sp - 208#64 + 112#64) 8 ∗
       ptsToUninit (E.rb.sp - 208#64 + 120#64) 40) := by
    rw [pkr_uninit_split (E.rb.sp - 208#64) 104 8 160 (by omega) (by omega),
        pkr_uninit_split (E.rb.sp - 208#64) 112 8 160 (by omega) (by omega)]
  apply reaches_perm_from_2nd
    (pkr_err_at_1e0 E errPtr st (prostPushPhysAfter 0 0 paCur) (prostPushSlotsAfter 0 0 saCur)
      (by omega) (by omega) (pkrSavedRegsX19_step hs_c) rfl)
  dsimp only [PkrSavedArea]; rw [hm56]; sep_frame

theorem pkr_push_at_274 {r : MachineRegs} (errPtr : BitVec 64) (st : PreKeyRecordStructure) (paCur saCur : Nat)
    (hpa_push : 2200000 ≤ paCur) (hsa_push : 36 ≤ saCur)
    (hpa_min : E.physMin ≤ paCur - 2200000) (hsa_min : E.slotsMin ≤ saCur - 36)
    (hs : PkrSavedRegsX19 E.rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x274#64)
      (pkrPushPre E r errPtr st paCur saCur) (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_bd := E.hsp208_bd; dsimp only [pkrPushPre, PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x19_x0 hs hx0]
  rw [pkr_uninit_split (E.rb.sp - 208#64) 112 8 160 (by omega) (by omega)]; sym_steps
  apply reaches_perm_from_2nd (pkr_push_at_2dc E errPtr
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_126Atom.id)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_128Atom.id) 11#64
    st paCur saCur hpa_push hsa_push hpa_min hsa_min (pkrSavedRegsX19_step hs) (by bv_omega) rfl rfl rfl rfl)
  dsimp only [PkrSavedArea, ptsToU64]; sep_frame

theorem pkr_push_at_298 {r : MachineRegs} (errPtr : BitVec 64) (st : PreKeyRecordStructure) (paCur saCur : Nat)
    (hpa_push : 2200000 ≤ paCur) (hsa_push : 36 ≤ saCur)
    (hpa_min : E.physMin ≤ paCur - 2200000) (hsa_min : E.slotsMin ≤ saCur - 36)
    (hs : PkrSavedRegsX19 E.rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x298#64)
      (pkrPushPre E r errPtr st paCur saCur) (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_bd := E.hsp208_bd; dsimp only [pkrPushPre, PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x19_x0 hs hx0]
  rw [pkr_uninit_split (E.rb.sp - 208#64) 112 8 160 (by omega) (by omega)]; sym_steps
  apply reaches_perm_from_2nd (pkr_push_at_2dc E errPtr
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_126Atom.id)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_82Atom.id) 2#64
    st paCur saCur hpa_push hsa_push hpa_min hsa_min (pkrSavedRegsX19_step hs) (by bv_omega) rfl rfl rfl rfl)
  dsimp only [PkrSavedArea, ptsToU64]; sep_frame

theorem pkr_push_at_2bc {r : MachineRegs} (errPtr : BitVec 64) (st : PreKeyRecordStructure) (paCur saCur : Nat)
    (hpa_push : 2200000 ≤ paCur) (hsa_push : 36 ≤ saCur)
    (hpa_min : E.physMin ≤ paCur - 2200000) (hsa_min : E.slotsMin ≤ saCur - 36)
    (hs : PkrSavedRegsX19 E.rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x2bc#64)
      (pkrPushPre E r errPtr st paCur saCur) (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_bd := E.hsp208_bd; dsimp only [pkrPushPre, PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x19_x0 hs hx0]
  rw [pkr_uninit_split (E.rb.sp - 208#64) 112 8 160 (by omega) (by omega)]; sym_steps
  apply reaches_perm_from_2nd (pkr_push_at_2dc E errPtr
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_126Atom.id)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_127Atom.id) 10#64
    st paCur saCur hpa_push hsa_push hpa_min hsa_min (pkrSavedRegsX19_step hs) (by bv_omega) rfl rfl rfl rfl)
  dsimp only [PkrSavedArea, ptsToU64]; sep_frame

private theorem pkr_from_at_1dc {r : MachineRegs} (k : Nat) (pad40 : List (BitVec 8))
    (st : PreKeyRecordStructure) (paCur saCur : Nat) (hk11 : k < 11) (hpad40 : pad40.length = 40)
    (hpa_from : 2200000 ≤ paCur) (hsa_from : 36 ≤ saCur)
    (hpa_min : E.physMin ≤ paCur - 2200000) (hsa_min : E.slotsMin ≤ saCur - 36)
    (hs : PkrSavedRegsX19 E.rb r) (hx0 : r.x0 = E.rb.sp - 208#64 + 112#64) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x1dc#64)
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.rb (E.stackCap - 208) ∗
        ptsToUninit (E.rb.sp - 208#64) 48 ∗ PkrFieldsStackOwn E.m.Block (E.rb.sp - 208#64) st ∗
        ptsToUninit (E.rb.sp - 208#64 + 104#64) 8 ∗
        ptsTo (E.rb.sp - 208#64 + 112#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 k) ++ pad40) ∗
        ptsToUninit E.rb.x8 56 ∗ ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur)
      (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_al := E.hsp208_al; have hsp208_bd := E.hsp208_bd
  have hv1dc := E.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x1dc
  have hfrom_st : 32 + E.m.mallocStackNeed ≤ E.stackCap - 208 := by
    have hb := (prostDecodeSubStack_bounds E.m).2.2.2.2.2.1; have := E.hstack_sub; omega
  have hc72 := prostCost72_bounds
  have hk_bd : (E.rb.sp - 208#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := pkr_sp0_off_bd hsp208_bd (by decide)
  let kindBs := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k) ++ pad40
  have hkind_len : kindBs.length = 48 := by simp [kindBs, hpad40]
  have hkind_no : ProstKindNonOwning kindBs := prostKindNonOwning_of_word pad40 hpad40 hk11 rfl
  dsimp only [PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x19_x0 hs hx0]
  have hpa72 : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 72 ≤ paCur := by omega
  have hsa72 : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 72 ≤ saCur := by omega
  sym_call (E.hwire.prost_err_from_ok (E.rb.sp - 208#64 + 112#64) .full kindBs paCur saCur)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := pkrSavedRegsX19_after_call hs hcs_c
  refine pkr_reaches_forget (E.rb.sp - 208#64 + 112#64) kindBs 48 hkind_len (by sep_frame; exact Entails.rfl) ?_
  sep_rw [prostDecodeErrInner_to_box4 E.m.Block (callRetRegs hcs_c).x0 (c := 0) [] hkind_no (by decide)]
  refine Reaches.mono_pre ?_ (pkr_err_at_1e0 E (callRetRegs hcs_c).x0 st
    (paCur - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 72) (saCur - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 72)
    (by omega) (by omega) hs_c rfl)
  dsimp only [PkrSavedArea]; rw [pkr_uninit_split (E.rb.sp - 208#64) 104 8 160 (by omega) (by omega)]; sep_frame

theorem pkr_from_at_1ac {r : MachineRegs} (st : PreKeyRecordStructure) (paCur saCur : Nat)
    (hpa_from : 2200000 ≤ paCur) (hsa_from : 36 ≤ saCur)
    (hpa_min : E.physMin ≤ paCur - 2200000) (hsa_min : E.slotsMin ≤ saCur - 36) (hs : PkrSavedRegsX19 E.rb r) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x1ac#64)
      (pkrFromPre E r st paCur saCur) (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_bd := E.hsp208_bd; dsimp only [pkrFromPre, PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x19 hs]
  rw [pkr_uninit_split (E.rb.sp - 208#64) 112 8 160 (by omega) (by omega),
      pkr_uninit_split (E.rb.sp - 208#64) 120 8 160 (by omega) (by omega)]
  refine pkr_reaches_mat (E.rb.sp - 208#64 + 128#64) 32 (by sep_frame; exact Entails.rfl) fun pad32 hpad32 => ?_
  sym_steps
  have h1 := pkr_ptsTo_append8 (E.rb.sp - 208#64 + 120#64) r.x0 pad32 (by omega)
  have h2 := pkr_ptsTo_append8 (E.rb.sp - 208#64 + 112#64) (speTagBaseWord + 4#64) (leBytes64 r.x0 ++ pad32) (by simp [hpad32])
  rw [show (E.rb.sp - 208#64 + 120#64) + 8#64 = E.rb.sp - 208#64 + 128#64 by bv_omega] at h1
  rw [show (E.rb.sp - 208#64 + 112#64) + 8#64 = E.rb.sp - 208#64 + 120#64 by bv_omega] at h2
  apply reaches_perm_from_2nd (pkr_from_at_1dc E 4 (leBytes64 r.x0 ++ pad32) st paCur saCur (by decide) (by simp [hpad32])
    hpa_from hsa_from hpa_min hsa_min (pkrSavedRegsX19_step hs) (by bv_omega))
  dsimp only [PkrSavedArea]; rw [← h2, ← h1]; sep_frame

theorem pkr_from_at_1bc {r : MachineRegs} (st : PreKeyRecordStructure) (paCur saCur : Nat)
    (hpa_from : 2200000 ≤ paCur) (hsa_from : 36 ≤ saCur)
    (hpa_min : E.physMin ≤ paCur - 2200000) (hsa_min : E.slotsMin ≤ saCur - 36) (hs : PkrSavedRegsX19 E.rb r) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x1bc#64)
      (pkrFromPre E r st paCur saCur) (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_bd := E.hsp208_bd; dsimp only [pkrFromPre, PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x19 hs]
  rw [pkr_uninit_split (E.rb.sp - 208#64) 112 16 160 (by omega) (by omega)]
  refine pkr_reaches_mat (E.rb.sp - 208#64 + 128#64) 32 (by sep_frame; exact Entails.rfl) fun pad32 hpad32 => ?_
  sym_steps
  have hjoin := pkr_ptsTo_append16 (E.rb.sp - 208#64 + 112#64) (speTagBaseWord + 3#64) r.x8 pad32 (by omega)
  rw [show (E.rb.sp - 208#64 + 112#64) + 16#64 = E.rb.sp - 208#64 + 128#64 by bv_omega] at hjoin
  apply reaches_perm_from_2nd (pkr_from_at_1dc E 3 (leBytes64 r.x8 ++ pad32) st paCur saCur (by decide) (by simp [hpad32])
    hpa_from hsa_from hpa_min hsa_min (pkrSavedRegsX19_step hs) (by bv_omega))
  dsimp only [PkrSavedArea]; rw [← hjoin]; sep_frame

theorem pkr_from_at_1c8 {r : MachineRegs} (st : PreKeyRecordStructure) (paCur saCur : Nat)
    (hpa_from : 2200000 ≤ paCur) (hsa_from : 36 ≤ saCur)
    (hpa_min : E.physMin ≤ paCur - 2200000) (hsa_min : E.slotsMin ≤ saCur - 36) (hs : PkrSavedRegsX19 E.rb r) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x1c8#64)
      (pkrFromPre E r st paCur saCur) (E.post (.error .invalidProtobufEncoding)) := by
  have hcode := E.hcode; have hsp208_bd := E.hsp208_bd; dsimp only [pkrFromPre, PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x19 hs]
  rw [pkr_uninit_split (E.rb.sp - 208#64) 112 8 160 (by omega) (by omega)]
  refine pkr_reaches_mat (E.rb.sp - 208#64 + 120#64) 40 (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
  sym_steps
  have hjoin := pkr_ptsTo_append8 (E.rb.sp - 208#64 + 112#64) (speTagBaseWord + 5#64) pad40 (by omega)
  rw [show (E.rb.sp - 208#64 + 112#64) + 8#64 = E.rb.sp - 208#64 + 120#64 by bv_omega] at hjoin
  apply reaches_perm_from_2nd (pkr_from_at_1dc E 5 pad40 st paCur saCur (by decide) hpad40
    hpa_from hsa_from hpa_min hsa_min (pkrSavedRegsX19_step hs) (by bv_omega))
  dsimp only [PkrSavedArea]; rw [← hjoin]; sep_frame

/-! ## 4. `Ok` Epilogues (`+0x24c` Loop Exit & `+0x168` Empty Slice) -/

private theorem ptr_add24_bd {p : BitVec 64} (h : p.toNat + 56 ≤ 2 ^ 64) : (p + 24#64).toNat + 24 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : p.toNat + 24 < 2 ^ 64)]; omega

private theorem readSlice_16_roundtrip {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0) = bs := by
  rw [show Carbon.Pure.readSlice bs 0 16 = bs by simp [Carbon.Pure.readSlice, h], le128_roundtrip h]

private theorem add1_bne_zero_of_lt63 {cap : Nat} (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 != 0#64) = true := by rw [bne_iff_ne]; bv_omega

private theorem ptsTo_u64_u32_pad4 (base : BitVec 64) (w : BitVec 64) (id32 : BitVec 32)
    (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4) :
    (ptsToU64 base .full w ∗ ptsToU32 (base + 8#64) .full id32 ∗ ptsTo (base + 12#64) .full pad4) =
      ptsTo base .full (leBytes64 w ++ (leBytes32 id32 ++ pad4)) := by
  have h1 := ptsTo_append (addr := base + 8#64) (dq := .full) (bs1 := leBytes32 id32) (bs2 := pad4) (by simp [hpad4])
  rw [Carbon.Pure.leBytes32_length, show (base + 8#64) + 4#64 = base + 12#64 by rw [BitVec.add_assoc]; rfl] at h1
  have h2 := pkr_ptsTo_append8 base w (leBytes32 id32 ++ pad4) (by simp [hpad4])
  rw [h1] at h2; dsimp only [ptsToU64, ptsToU32]; exact h2

private theorem pkr_split_sret56 (p : BitVec 64) (hbd : p.toNat + 56 ≤ 2 ^ 64) :
    ptsToUninit p 56 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 16) := by
  rw [show ptsToUninit p 56 = ptsToUninit (p + 0#64) (56 - 0) by rw [BitVec.add_zero],
    pkr_uninit_split p 0 16 56 (by omega) hbd, pkr_uninit_split p 16 16 56 (by omega) hbd,
    pkr_uninit_split p 32 8 56 (by omega) hbd, BitVec.add_zero]

private theorem pkr_pack_vec_own (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) (h24 : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
        (if (Dfrac.full : Dfrac) = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp))) ⊢
      RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨h24, hle, h63, hne, hbd⟩ Entails.rfl

private theorem pkr_pack_ok_sret (block : BitVec 64 → Nat → SepProp)
    (sretPtr pubPtr privPtr : BitVec 64) (pubCap privCap : Nat) (st : PreKeyRecordStructure) (pad4 : List (BitVec 8))
    (hsret_bd : sretPtr.toNat + 56 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (hlePub : st.publicKey.length ≤ pubCap) (hcPub63 : pubCap < 2 ^ 63)
    (hpPubNe : pubPtr ≠ 0#64) (hbdPub : pubPtr.toNat + pubCap ≤ 2 ^ 64)
    (hlePriv : st.privateKey.length ≤ privCap) (hcPriv63 : privCap < 2 ^ 63)
    (hpPrivNe : privPtr ≠ 0#64) (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pubCap) ++ leBytes64 pubPtr) ∗
     ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 st.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 privCap)) ∗
     ptsTo (sretPtr + 32#64) .full (leBytes64 privPtr) ∗
     ptsTo (sretPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 st.privateKey.length) ++ (leBytes32 st.id ++ pad4)) ∗
     (if pubCap = 0 then emp else ptsTo pubPtr .full st.publicKey ∗
       (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (pubPtr + BitVec.ofNat 64 st.publicKey.length) (pubCap - st.publicKey.length) ∗ block pubPtr pubCap else emp)) ∗
     (if privCap = 0 then emp else ptsTo privPtr .full st.privateKey ∗
       (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (privPtr + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ block privPtr privCap else emp))) ⊢
      PreKeyRecordResultOwn block sretPtr (.ok ⟨st⟩) := by
  have hs16 := ptsToU64_pair_eq (sretPtr + 16#64) (BitVec.ofNat 64 st.publicKey.length) (BitVec.ofNat 64 privCap)
  rw [show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by rw [BitVec.add_assoc]; rfl] at hs16
  have hs40 := (ptsTo_u64_u32_pad4 (sretPtr + 40#64) (BitVec.ofNat 64 st.privateKey.length) st.id pad4 hpad4).symm
  rw [show (sretPtr + 40#64) + 8#64 = sretPtr + 48#64 by rw [BitVec.add_assoc]; rfl,
      show (sretPtr + 40#64) + 12#64 = sretPtr + 52#64 by rw [BitVec.add_assoc]; rfl] at hs40
  have hv1 := pkr_pack_vec_own block sretPtr pubPtr pubCap st.publicKey (by omega) hlePub hcPub63 hpPubNe hbdPub
  have hv2 := pkr_pack_vec_own block (sretPtr + 24#64) privPtr privCap st.privateKey
    (ptr_add24_bd hsret_bd) hlePriv hcPriv63 hpPrivNe hbdPriv
  rw [show (sretPtr + 24#64) + 8#64 = sretPtr + 32#64 by rw [BitVec.add_assoc]; rfl,
      show (sretPtr + 24#64) + 16#64 = sretPtr + 40#64 by rw [BitVec.add_assoc]; rfl] at hv2
  have hrec : (RustVecU8Own block sretPtr .full st.publicKey ∗ RustVecU8Own block (sretPtr + 24#64) .full st.privateKey ∗
      ptsToU32 (sretPtr + 48#64) .full st.id ∗ ptsTo (sretPtr + 52#64) .full pad4) ⊢
      PreKeyRecordResultOwn block sretPtr (.ok ⟨st⟩) := by
    unfold PreKeyRecordResultOwn PreKeyRecordOwn
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    exact pure_sepConj_intro_left ⟨hsret_bd, hpad4⟩ Entails.rfl
  rw [ptsToU64_pair_eq sretPtr (BitVec.ofNat 64 pubCap) pubPtr, hs16, hs40]; dsimp only [ptsToU64] at hv1 hv2 ⊢
  sep_rw [hv1]; sep_rw [hv2]; sep_rw [hrec]; sep_perm

theorem pkr_ok_at_24c {r : MachineRegs} (st : PreKeyRecordStructure)
    (res : Except SignalProtocolError PreKeyRecord) (paCur saCur : Nat)
    (hres : res = .ok ⟨st⟩) (hpa_min : E.physMin ≤ paCur) (hsa_min : E.slotsMin ≤ saCur) (hs : PkrSavedRegs E.rb r) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x24c#64)
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.rb (E.stackCap - 208) ∗
        ptsToUninit (E.rb.sp - 208#64) 48 ∗ PkrFieldsStackOwn E.m.Block (E.rb.sp - 208#64) st ∗
        ptsToUninit (E.rb.sp - 208#64 + 104#64) 56 ∗ ptsToUninit E.rb.x8 56 ∗
        ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap paCur saCur)
      (E.post res) := by
  subst hres
  have hcode := E.hcode; have hsp208_al := E.hsp208_al; have hsp208_bd := E.hsp208_bd
  rcases pkr_off_eq (E.rb.sp - 208#64) with ⟨_, _, _, _, _, _, _, h48_8, h48_16, h72_8, h72_16, _⟩
  dsimp only [PkrSavedArea]; unfold PkrFieldsStackOwn
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_full hs]
  refine pkr_reaches_mat (E.rb.sp - 208#64 + 100#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  sym_open_inv [RustVecU8Own] as
    ⟨pubCap, pubPtr, privCap, privPtr, _, hlePub, hcPub63, hpPubNe, hbdPub, _, hlePriv, hcPriv63, hpPrivNe, hbdPriv⟩
  rw [h48_8, h48_16, h72_8, h72_16]
  have hp48 := (ptsToU64_pair_eq (E.rb.sp - 208#64 + 48#64) (BitVec.ofNat 64 pubCap) pubPtr).symm; rw [h48_8] at hp48
  have hp64 := (ptsToU64_pair_eq (E.rb.sp - 208#64 + 64#64) (BitVec.ofNat 64 st.publicKey.length) (BitVec.ofNat 64 privCap)).symm
  rw [show (E.rb.sp - 208#64 + 64#64) + 8#64 = E.rb.sp - 208#64 + 72#64 by rw [BitVec.add_assoc]; rfl] at hp64
  have hp88 := ptsTo_u64_u32_pad4 (E.rb.sp - 208#64 + 88#64) (BitVec.ofNat 64 st.privateKey.length) st.id pad4 hpad4
  rw [show (E.rb.sp - 208#64 + 88#64) + 8#64 = E.rb.sp - 208#64 + 96#64 by rw [BitVec.add_assoc]; rfl,
      show (E.rb.sp - 208#64 + 88#64) + 12#64 = E.rb.sp - 208#64 + 100#64 by rw [BitVec.add_assoc]; rfl] at hp88
  sep_rw [Entails.of_eq hp48]; sep_rw [Entails.of_eq hp64]; sep_rw [Entails.of_eq hp88]
  rw [show ptsToUninit (E.rb.sp - 208#64) 48 =
        (ptsToUninit (E.rb.sp - 208#64) 16 ∗ ptsToUninit (E.rb.sp - 208#64 + 16#64) 16 ∗ ptsToUninit (E.rb.sp - 208#64 + 32#64) 16) by
      rw [show ptsToUninit (E.rb.sp - 208#64) 48 = ptsToUninit (E.rb.sp - 208#64 + 0#64) (48 - 0) by rw [BitVec.add_zero],
        pkr_uninit_split (E.rb.sp - 208#64) 0 16 48 (by omega) (by omega),
        pkr_uninit_split (E.rb.sp - 208#64) 16 16 48 (by omega) (by omega), BitVec.add_zero],
    pkr_split_sret56 E.rb.x8 E.hsret_bd]
  dsimp only [ptsToU64]; sym_steps; sym_branch hne
  · sym_steps
    refine pkr_reaches_forget (E.rb.sp - 208#64 + 88#64)
      (leBytes64 (BitVec.ofNat 64 st.privateKey.length) ++ (leBytes32 st.id ++ pad4)) 16
      (by simp [hpad4]) (by sep_frame; exact Entails.rfl) ?_
    sym_stack_free; sym_bind_regs rbEnd
    refine pkr_ret_finish E rbEnd (.ok ⟨st⟩) paCur saCur hpa_min hsa_min (pkr_csp_of_epilogue hs.2) ?_
    rw [Carbon.Pure.leBytes128_append _ _, readSlice_16_roundtrip (by simp [hpad4])]
    sep_rw [pkr_pack_ok_sret E.m.Block E.rb.x8 pubPtr privPtr pubCap privCap st pad4
      E.hsret_bd hpad4 hlePub hcPub63 hpPubNe hbdPub hlePriv hcPriv63 hpPrivNe hbdPriv]
    sep_cancel
  · exfalso; rw [add1_bne_zero_of_lt63 hcPub63] at hne; cases hne

theorem pkr_ok_empty_at_168 {r : MachineRegs} (paCur saCur : Nat)
    (hbs : E.bs = []) (hpa_min : E.physMin ≤ paCur) (hsa_min : E.slotsMin ≤ saCur) (hs : PkrSavedRegs E.rb r) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x168#64)
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.rb (E.stackCap - 208) ∗
        ptsToUninit (E.rb.sp - 208#64) 32 ∗
        ptsTo (E.rb.sp - 208#64 + 32#64) .full (leBytes64 E.slicePtr ++ leBytes64 0#64) ∗
        ptsTo (E.rb.sp - 208#64 + 48#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
        ptsTo (E.rb.sp - 208#64 + 64#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
        ptsTo (E.rb.sp - 208#64 + 80#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
        ptsTo (E.rb.sp - 208#64 + 96#64) .full (leBytes32 0#32) ∗
        ptsToUninit (E.rb.sp - 208#64 + 100#64) 4 ∗
        ptsTo (E.rb.sp - 208#64 + 104#64) .full (leBytes64 (E.rb.sp - 208#64 + 32#64)) ∗
        ptsToUninit (E.rb.sp - 208#64 + 112#64) 48 ∗
        ptsToUninit E.rb.x8 56 ∗ ptsTo E.slicePtr E.dqSlice [] ∗ E.m.Heap paCur saCur)
      (E.post (PreKeyRecord.deserialize [])) := by
  have hcode := E.hcode; have hsp208_al := E.hsp208_al; have hsp208_bd := E.hsp208_bd
  dsimp only [PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_full hs]
  refine pkr_reaches_mat (E.rb.sp - 208#64 + 100#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  have hp80 := ptsToU64_pair_eq (E.rb.sp - 208#64 + 80#64) 1#64 0#64
  rw [show (E.rb.sp - 208#64 + 80#64) + 8#64 = E.rb.sp - 208#64 + 88#64 by rw [BitVec.add_assoc]; rfl] at hp80
  have hp88 := ptsTo_u64_u32_pad4 (E.rb.sp - 208#64 + 88#64) 0#64 0#32 pad4 hpad4
  rw [show (E.rb.sp - 208#64 + 88#64) + 8#64 = E.rb.sp - 208#64 + 96#64 by rw [BitVec.add_assoc]; rfl,
      show (E.rb.sp - 208#64 + 88#64) + 12#64 = E.rb.sp - 208#64 + 100#64 by rw [BitVec.add_assoc]; rfl] at hp88
  sep_rw [Entails.of_eq hp80]; sep_rw [Entails.of_eq hp88]
  rw [ptsToUninit_add (addr := E.rb.sp - 208#64) (m := 16) (n := 16) (by decide), pkr_split_sret56 E.rb.x8 E.hsret_bd]
  dsimp only [ptsToU64]; sym_steps
  refine pkr_reaches_forget (E.rb.sp - 208#64 + 88#64)
    (leBytes64 0#64 ++ (leBytes32 0#32 ++ pad4)) 16 (by simp [hpad4]) (by sep_frame; exact Entails.rfl) ?_
  sym_stack_free; sym_bind_regs rbEnd
  refine pkr_ret_finish E rbEnd (PreKeyRecord.deserialize []) paCur saCur hpa_min hsa_min (pkr_csp_of_epilogue hs.2) ?_
  rw [hbs, readSlice_16_roundtrip (by simp [hpad4]), show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
      show PreKeyRecord.deserialize [] = .ok ⟨PreKeyRecordStructure.empty⟩ from rfl]
  have hok := pkr_pack_ok_sret E.m.Block E.rb.x8 1#64 1#64 0 0 PreKeyRecordStructure.empty pad4
    E.hsret_bd hpad4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [PreKeyRecordStructure.empty, List.length_nil, ↓reduceIte] at hok
  sep_rw [hok]; sep_cancel

end Epilogues

end LibsignalBinary.Proofs.Protocol.CodecsPreKey3
