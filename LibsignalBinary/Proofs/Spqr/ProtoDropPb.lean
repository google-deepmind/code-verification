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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropBase

/-!
# SPQR v1.6.0 Protobuf Leaf & `Unchunked` Drop Glues (`ProtoDropPb`)

Proves `0-sorry` `AbiCallOk` contracts (`StatesDefs.dropGlueSpec` and
`ProtoDropBase.dropGlueSliceEpochPbSpec`) in `LibsignalBinary`
for 4 protobuf `drop_glue` atoms:
`&mut [pqrpb::chain::Epoch]`, `Option<pqrpb::Chain>` (`0x50` B), `pqrpb::PolynomialEncoder` (`0x38` B),
and `pqrpb::unchunked::{Ct1SentEkReceived, Ct1Sent}` (`0x80` B), plus shared spatial/step macros.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDropPb

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs Dfrac CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt emp_sepConj
  sepConj_assoc sepConj_mono_left pure_sepConj_intro_left sepExists_intro sepExists_sepConj_left
  bupd_frame_r ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero pure_intro assert_pure_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainEpochPB ChainParamsPB ChainPB ProtoAuthenticator
  ProtoPolynomialEncoder PolynomialEncoder V1State pbToProtoPolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyEncoderOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn PolynomialEncoderPBOwn
  OptPolyEncoderPBOwn UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (dropGlueProtoPolyEncoderAtom dropGlueSliceEpochPbAtom
  dropGlueOptChainPbAtom dropGluePbUnchunkedCt1SentEkReceivedAtom ProtoDropPlacement ProtoDropCodeCtx
  dropGlueSliceEpochPbSpec dropGlueSliceEpochPbFixedSpec sliceEpochPb_of_fixed dealloc_no_refund_ok
  dropGlueFixedSpec dropGlue_of_fixed cap_ofNat64_eq_zero_iff ofNat64_add_k_ne_zero callee_saved_regs_eq cs_trans)

/-! ## 1. Register, Callee-Saved, Targeted Unpack, Peek/Unpeek, & Uninit Combinators -/

abbrev DeallocOk {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (deallocSN : Nat) : Prop :=
  ∀ (p : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p req pa sa deallocSN)
theorem addr_add_nat_add (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by rw [BitVec.add_assoc, BitVec.ofNat_add]
theorem uninit_split2 (p : BitVec 64) (a b : Nat) (hab : a + b ≤ 2 ^ 64 := by decide) :
    ptsToUninit p (a + b) = (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) := ptsToUninit_add hab
theorem uninit_split3 (p : BitVec 64) (a b c : Nat) (habc : a + b + c ≤ 2 ^ 64 := by decide) :
    ptsToUninit p (a + b + c) = (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b ∗ ptsToUninit (p + BitVec.ofNat 64 (a + b)) c) := by
  rw [ptsToUninit_add habc, ptsToUninit_add (by omega : a + b ≤ 2 ^ 64), sepConj_assoc]
theorem add_ofNat_bound {p : BitVec 64} {a b : Nat} (h : p.toNat + (a + b) ≤ 2 ^ 64)
    (ha : a < 2 ^ 64 := by decide) : (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos b with rfl | _
  · simpa using Nat.le_of_lt (p + BitVec.ofNat 64 a).isLt
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : p.toNat + a < 2 ^ 64)]; omega
theorem ofNat64_eq_one_iff {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n == 1#64) = true ↔ n = 1 := by
  rw [beq_iff_eq]; constructor
  · intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at ht; exact ht
  · rintro rfl; rfl
theorem ofNat64_sub_one {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  have hnm : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have h1m : (1#64 : BitVec 64).toNat = 1 := rfl
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1m, hnm]; exact h1),
    hnm, h1m, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)])
theorem regs_with_sp {rb : MachineRegs} {sp : BitVec 64} (hsp : rb.sp = sp) : rb = { rb with sp := sp } := by cases rb; subst hsp; rfl
theorem regs_with_sp_x19 {rb : MachineRegs} {sp x19 : BitVec 64} (hsp : rb.sp = sp) (hx19 : rb.x19 = x19) :
    rb = { rb with sp := sp, x19 := x19 } := by cases rb; subst hsp hx19; rfl
theorem regs_with_sp_x19_x20 {rb : MachineRegs} {sp x19 x20 : BitVec 64} (hsp : rb.sp = sp) (hx19 : rb.x19 = x19) (hx20 : rb.x20 = x20) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20 } := by cases rb; subst hsp hx19 hx20; rfl
theorem regs_with_sp_x19_x20_x21_x22 {rb : MachineRegs} {sp x19 x20 x21 x22 : BitVec 64}
    (hsp : rb.sp = sp) (hx19 : rb.x19 = x19) (hx20 : rb.x20 = x20) (hx21 : rb.x21 = x21) (hx22 : rb.x22 = x22) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20, x21 := x21, x22 := x22 } := by cases rb; subst hsp hx19 hx20 hx21 hx22; rfl
@[expose] def CsAboveX20 (rb0 rb : MachineRegs) : Prop := CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb
@[expose] def CsAboveX22 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp } rb
theorem cs20_step {rb0 rb1 rb2 : MachineRegs} (h1 : CsAboveX20 rb0 rb1) (h2 : CsAboveX20 rb1 rb2) : CsAboveX20 rb0 rb2 := by
  cases h1; cases h2; constructor <;> simp_all
theorem cs20_call {rb0 rb1 rb2 : MachineRegs} (h1 : CsAboveX20 rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) : CsAboveX20 rb0 rb2 := by
  cases h1; cases h2; constructor <;> simp_all
theorem cs22_step {rb0 rb1 rb2 : MachineRegs} (h1 : CsAboveX22 rb0 rb1) (h2 : CsAboveX22 rb1 rb2) : CsAboveX22 rb0 rb2 := by
  cases h1; cases h2; constructor <;> simp_all
theorem cs22_call {rb0 rb1 rb2 : MachineRegs} (h1 : CsAboveX22 rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) : CsAboveX22 rb0 rb2 := by
  cases h1; cases h2; constructor <;> simp_all
theorem cs22_of_cs {rb0 rbFrame rb : MachineRegs} (h0 : CsAboveX22 rb0 rbFrame) (h1 : CalleeSavedPreserved rbFrame rb) :
    CsAboveX22 rb0 rb := cs22_call h0 h1
abbrev patchCsRegs (rbFrame rbJ : MachineRegs) : MachineRegs :=
  { rbJ with x19 := rbFrame.x19, x20 := rbFrame.x20, x21 := rbFrame.x21, x22 := rbFrame.x22, x23 := rbFrame.x23, x24 := rbFrame.x24,
             x25 := rbFrame.x25, x26 := rbFrame.x26, x27 := rbFrame.x27, x28 := rbFrame.x28, x29 := rbFrame.x29, sp := rbFrame.sp }
theorem cs_patched {rbFrame rbJ : MachineRegs} (h : CalleeSavedPreserved rbFrame rbJ) :
    CalleeSavedPreserved rbFrame (patchCsRegs rbFrame rbJ) := by cases h; constructor <;> first | rfl | assumption
theorem cs_step1 {a b c : MachineRegs} (h1 : CalleeSavedPreserved a b)
    (h2 : CalleeSavedPreserved b c := by exact {}) : CalleeSavedPreserved a c := cs_trans h1 h2
theorem cs_call0 {a c d e : MachineRegs} (hcall : CalleeSavedPreserved c d)
    (h1 : CalleeSavedPreserved a c := by exact {}) (h2 : CalleeSavedPreserved d e := by exact {}) :
    CalleeSavedPreserved a e := cs_trans h1 (cs_trans hcall h2)
theorem cs_call1 {a b c d e : MachineRegs} (h1 : CalleeSavedPreserved a b)
    (hcall : CalleeSavedPreserved c d) (h12 : CalleeSavedPreserved b c := by exact {})
    (h34 : CalleeSavedPreserved d e := by exact {}) : CalleeSavedPreserved a e :=
  cs_trans h1 (cs_trans h12 (cs_trans hcall h34))

section Combinators
variable {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64} {post : BitVec 64 → SepProp}
theorem reaches_bind_ctx {ctx P A Q Frame : SepProp} [SepPersistent ctx]
    (hperm : P ⊢ (ctx ∗ A) ∗ Frame) (hstep : ReachesAt onExit pc nextPc (ctx ∗ A) Q)
    (hcont : Reaches onExit nextPc (Q ∗ Frame) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.bind_at (ReachesAt.frame Frame hstep) hcont)
theorem join_cs {rbFrame rbCur : MachineRegs} {P Q : SepProp} (hperm : P ⊢ regsOwn rbCur ∗ Q)
    (hcs : CalleeSavedPreserved rbFrame rbCur)
    (hnext : ∀ rbNext, CalleeSavedPreserved rbFrame rbNext → Reaches onExit pc (regsOwn rbNext ∗ Q) post) :
    Reaches onExit pc P post := Reaches.mono_pre hperm (hnext rbCur hcs)
theorem reaches_join_pc (joinPc : BitVec 64) (rbFrame : MachineRegs) {P Q : SepProp}
    (hstep : (∀ rbNext, CalleeSavedPreserved rbFrame rbNext →
        Reaches onExit joinPc (regsOwn rbNext ∗ Q) post) → Reaches onExit pc P post)
    (hcont : ∀ rbNext, CalleeSavedPreserved rbFrame rbNext →
      Reaches onExit joinPc (regsOwn rbNext ∗ Q) post) : Reaches onExit pc P post := hstep hcont
theorem reaches_open_niche {P R : SepProp} (p w : BitVec 64) {φ : Prop} (tlen : Nat)
    (hperm : P ⊢ (∃ₛ tail, ⌜φ ∧ tail.length = tlen⌝ ∗ ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ∗ R)
    (hk : ∀ tail : List (BitVec 8), tail.length = tlen →
      Reaches onExit pc ((ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
  rw [sepConj_assoc]; exact Reaches.pure_left fun ⟨_, ht⟩ => Reaches.mono_pre (by sep_perm) (hk tail ht)
theorem reaches_open_byteVec {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (bs : List (BitVec 8)) (hperm : P ⊢ SpqrByteVecOwn block p .full bs ∗ Frame)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64), bs.length ≤ cap → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrByteVecOwn]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hle, hc63, hbnz, hbnd⟩ => ?_
  simp only [↓reduceIte]; exact Reaches.mono_pre (by sep_perm) (hk cap bufPtr hle hc63 hbnz hbnd)
theorem reaches_open_nestedVec {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (vecs : List (List (BitVec 8))) (hperm : P ⊢ SpqrNestedByteVecOwn block p .full vecs ∗ Frame)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64), vecs.length ≤ cap → cap * 24 < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 8 = 0 → bufPtr.toNat + cap * 24 ≤ 2 ^ 64 →
      Reaches onExit pc ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗ (if cap = 0 then emp else
          SpqrByteVecSliceOwn block bufPtr .full vecs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24))
            ((cap - vecs.length) * 24) ∗ block bufPtr (cap * 24))) ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrNestedByteVecOwn]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hle, hc24, hbnz, hal, hbnd⟩ => ?_
  simp only [↓reduceIte]; exact Reaches.mono_pre (by sep_perm) (hk cap bufPtr hle hc24 hbnz hal hbnd)
theorem reaches_unpeek {P Whole Word Rest Frame : SepProp} (hrepack : (Word ∗ Rest) ⊢ Whole)
    (hperm : P ⊢ (Word ∗ Rest) ∗ Frame) (hk : Reaches onExit pc (Whole ∗ Frame) post) :
    Reaches onExit pc P post := Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left Frame hrepack)) hk
theorem reaches_peek_nestedVec {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (vecs : List (List (BitVec 8))) (hperm : P ⊢ SpqrNestedByteVecOwn block p .full vecs ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ rest) ⊢ SpqrNestedByteVecOwn block p .full vecs) →
      Reaches onExit pc (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrNestedByteVecOwn]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun hpv => ?_
  let tailOwn : SepProp := ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
    (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full vecs ∗ (if (Dfrac.full : Dfrac) = .full then
      ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗ block bufPtr (cap * 24) else emp))
  have hvrep : (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ tailOwn) ⊢ SpqrNestedByteVecOwn block p .full vecs := by
    dsimp only [SpqrNestedByteVecOwn, tailOwn]; refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr); exact pure_sepConj_intro_left hpv (by sep_perm)
  exact Reaches.mono_pre (by dsimp only [tailOwn]; sep_perm) (hk cap tailOwn (by omega) hvrep)
theorem reaches_peek_protoPolyEncoder {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (pb : ProtoPolynomialEncoder) (hperm : P ⊢ ProtoPolyEncoderOwn block p .full pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ rest) ⊢ ProtoPolyEncoderOwn block p .full pb) →
      Reaches onExit pc (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ProtoPolyEncoderOwn]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun pad => ?_; rw [sepConj_assoc]; refine Reaches.pure_left fun hpure => ?_
  refine reaches_peek_nestedVec p pb.pts (by sep_frame; exact Entails.rfl) fun cap tailOwn hcap63 hvrep => ?_
  let encTail : SepProp := tailOwn ∗ SpqrNestedByteVecOwn block (p + 0x18#64) .full pb.polys ∗
    ptsToU32 (p + 0x30#64) .full pb.idx ∗ ptsTo (p + 0x34#64) .full pad
  have hrepack : (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ encTail) ⊢ ProtoPolyEncoderOwn block p .full pb := by
    dsimp only [ProtoPolyEncoderOwn, encTail]; refine Entails.trans ?_ (sepExists_intro _ pad)
    rw [← sepConj_assoc]; exact Entails.trans (sepConj_mono_left _ hvrep) (pure_sepConj_intro_left hpure (by sep_perm))
  exact Reaches.mono_pre (by dsimp only [encTail]; sep_perm) (hk cap encTail hcap63 hrepack)
theorem reaches_forget_ptsTo {P R : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)} (len : Nat)
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = len)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) hk
theorem reaches_merge_uninit {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr (m + n) ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [← ptsToUninit_add h]; exact Entails.rfl)) hk
theorem reaches_forget_u64 {P R : SepProp} (p w : BitVec 64) (hperm : P ⊢ ptsToU64 p .full w ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo p 8 hperm (by simp) hk
end Combinators

set_option hygiene false in
macro "close_join_nocall" rbFrame:ident "," hnext:ident : tactic =>
  `(tactic| exact join_cs (by sep_frame; try exact Entails.rfl)
    (by first | exact {} | exact cs_step1 ‹CalleeSavedPreserved $rbFrame _›) $hnext)
set_option hygiene false in
macro "close_join_call" rbFrame:ident "," hcall:ident "," hnext:ident : tactic =>
  `(tactic| exact join_cs (by sep_frame; try exact Entails.rfl)
    (by first | exact cs_call0 (cs_patched $hcall) | exact cs_call1 ‹CalleeSavedPreserved $rbFrame _› (cs_patched $hcall)) $hnext)
set_option hygiene false in
macro "join_at" callerAtom:term "," nextOff:term "," rbFrame:ident " => " stepTac:tacticSeq : tactic =>
  `(tactic| (
    refine reaches_join_pc (pl.atomAddr ($callerAtom).id + BitVec.ofNat 64 ($nextOff)) $rbFrame
      (fun _hnext => by $stepTac) (fun _rbJoin _hcsJoin => ?_)
    have _hcsP : CalleeSavedPreserved $rbFrame (patchCsRegs $rbFrame _rbJoin) := cs_patched _hcsJoin
    rw [← callee_saved_regs_eq _hcsJoin]; clear _hcsJoin))
set_option hygiene false in
macro "open_niche" p:term "," w:term "," tlen:term : tactic =>
  `(tactic| refine reaches_open_niche $p $w $tlen (by sep_frame; exact Entails.rfl) fun _ _ => ?_)
set_option hygiene false in
macro "forget_u64" p:term "," w:term : tactic =>
  `(tactic| refine reaches_forget_u64 $p $w (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
macro "forget_pts" p:term "," n:term "," h:term : tactic =>
  `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) $h ?_)
set_option hygiene false in
macro "merge_uninit" p:term "," m:term "," n:term : tactic =>
  `(tactic| refine reaches_merge_uninit $p $m $n
    (by (try simp only [List.length_cons] at *); omega) (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
macro "unpeek" h:term : tactic => `(tactic| refine reaches_unpeek $h (by sep_frame; exact Entails.rfl) ?_)

section ShellForget
variable {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
theorem reaches_forget_vecHdr24 (p w0 w1 w2 : BitVec 64)
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; forget_u64 p, w0; forget_u64 (p + 8#64), w1; forget_u64 (p + 16#64), w2
  merge_uninit p, 8, 8; merge_uninit p, 16, 8; exact Reaches.mono_pre (by sep_frame) hk
theorem reaches_forget_niche_tail (p w : BitVec 64) (sz : Nat) {tail : List (BitVec 8)}
    (hperm : P ⊢ (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ∗ R)
    (htail : tail.length + 8 = sz) (hbnd : sz ≤ 2 ^ 64 := by decide)
    (hk : Reaches onExit pc (ptsToUninit p sz ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; forget_u64 p, w; forget_pts (p + 8#64), (sz - 8), (by omega)
  merge_uninit p, 8, (sz - 8); rw [show 8 + (sz - 8) = sz by omega]; exact Reaches.mono_pre (by sep_frame) hk
theorem reaches_forget_dir_shell (p : BitVec 64) (ctr : BitVec 32) {pad : List (BitVec 8)}
    (hperm : P ⊢ (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗
      ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) ∗ R) (hpad : pad.length = 4)
    (hk : Reaches onExit pc (ptsToUninit p 56 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; forget_pts (p + 0x30#64), 4, (by simp); forget_pts (p + 0x34#64), 4, hpad
  merge_uninit p, 24, 24; merge_uninit p, 48, 4; merge_uninit p, 52, 4; exact Reaches.mono_pre (by sep_frame) hk
theorem uninit_of_optChainParamsPb (p : BitVec 64) (opt : Option ChainParamsPB) :
    OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 := by
  cases opt with
  | none =>
    dsimp only [OptChainParamsPBOwn]; apply Carbon.sepExists_elim; intro tail; apply Carbon.pure_sepConj_elim_left; rintro ⟨_, htail⟩
    have heq : (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full tail) = ptsTo p .full (leBytes32 0#32 ++ tail) := by
      rw [ptsTo_append (by simp [htail])]; rfl
    rw [heq]; exact (by simp [htail] : (leBytes32 0#32 ++ tail).length = 12) ▸ ptsTo_uninit_of_full p _
  | some params =>
    dsimp only [OptChainParamsPBOwn]; apply Carbon.pure_sepConj_elim_left; intro _
    have heq : (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full params.maxJump ∗ ptsToU32 (p + 8#64) .full params.maxOooKeys) =
        ptsTo p .full (leBytes32 1#32 ++ leBytes32 params.maxJump ++ leBytes32 params.maxOooKeys) := by
      rw [List.append_assoc, ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl,
        ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes32 params.maxJump).length = 4#64 from rfl,
        show p + 4#64 + 4#64 = p + 8#64 from addr_add_nat_add p 4 4]; rfl
    rw [heq]; exact (by simp : (leBytes32 1#32 ++ leBytes32 params.maxJump ++ leBytes32 params.maxOooKeys).length = 12) ▸
      ptsTo_uninit_of_full p _
theorem reaches_forget_chainPb_shell (ptr w0 w1 w2 w3 w4 w5 ep0 ep1 : BitVec 64)
    (optParams : Option ChainParamsPB) (dir : BitVec 32)
    (hperm : P ⊢ (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 0x10#64) .full w2 ∗
      ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x18#64 + 8#64) .full w4 ∗
      ptsToU64 (ptr + 0x18#64 + 16#64) .full w5 ∗ ptsToU64 (ptr + 0x30#64) .full ep0 ∗
      ptsToU64 (ptr + 0x38#64) .full ep1 ∗ OptChainParamsPBOwn (ptr + 0x40#64) .full optParams ∗
      ptsToU32 (ptr + 0x4c#64) .full dir) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 80 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; refine reaches_forget_vecHdr24 ptr w0 w1 w2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vecHdr24 (ptr + 0x18#64) w3 w4 w5 (by sep_frame; exact Entails.rfl) ?_
  forget_u64 (ptr + 0x30#64), ep0; forget_u64 (ptr + 0x38#64), ep1
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl)
    (Entails.trans (sepConj_mono_left _ (uninit_of_optChainParamsPb (ptr + 0x40#64) optParams)) (bupd_frame_r _ _))) ?_
  forget_pts (ptr + 0x4c#64), 4, (by simp); merge_uninit ptr, 24, 24; merge_uninit ptr, 48, 8
  merge_uninit ptr, 56, 8; merge_uninit ptr, 64, 12; merge_uninit ptr, 76, 4; exact Reaches.mono_pre (by sep_frame) hk
end ShellForget

set_option hygiene false in
macro "forget_hdr24" p:term : tactic => `(tactic| refine reaches_forget_vecHdr24 $p _ _ _ (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
macro "forget_niche" p:term "," w:term "," sz:term : tactic =>
  `(tactic| refine reaches_forget_niche_tail $p $w $sz (by sep_frame; exact Entails.rfl) (by omega) (by decide) ?_)
set_option hygiene false in
macro "forget_dir_shell" p:term "," ctr:term "," hpad:term : tactic =>
  `(tactic| refine reaches_forget_dir_shell $p $ctr (by sep_frame; exact Entails.rfl) $hpad ?_)

/-! ## 2. Shared `Vec<Vec<u8>>`, `Vec<u8>`, & `Authenticator` Macros -/

set_option hygiene false in
macro "run_vec_slice_loop" spExpr:term "," remSN:term "," callerAtom:term "," keep19:term ","
    keep20:term "," vHead:term "," vRest:term "," bufBase:term "," rbInit:term "," initCs:term ","
    bodyOff:num "," latchOff:num "," latchBeqOff:num "," callOff:num "," exitOff:num : tactic =>
  `(tactic| (
    have hone_any : ∀ (v1 : List (BitVec 8)) (rem : Nat) (elemPtr : BitVec 64) (rb : MachineRegs),
        rb.sp = $spExpr → rb.x19 = $keep19 → rb.x20 = $keep20 → rb.x21 = BitVec.ofNat 64 rem →
        rb.x22 = elemPtr + 8#64 → CsAboveX22 rb0 rb →
        ReachesAt onExit (pl.atomAddr ($callerAtom).id + BitVec.ofNat 64 $bodyOff)
          (pl.atomAddr ($callerAtom).id + BitVec.ofNat 64 $latchOff)
          (ctx ∗ (regsOwn rb ∗ StackBelow $spExpr $remSN ∗ SpqrByteVecOwn m.Block elemPtr .full v1 ∗ m.Heap physAvail slotsAvail))
          (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = $spExpr ∧ rb1.x19 = $keep19 ∧ rb1.x20 = $keep20 ∧
              rb1.x21 = BitVec.ofNat 64 rem ∧ rb1.x22 = elemPtr + 8#64 ∧ CsAboveX22 rb0 rb1⌝ ∗
            regsOwn rb1 ∗ StackBelow $spExpr $remSN ∗ ptsToUninit elemPtr 24 ∗ m.Heap physAvail slotsAvail) := by
      intro v1 rem elemPtr rb hsp_rb hx19 hx20 hx21 hx22 hcs0; unfold ReachesAt
      refine reaches_open_byteVec elemPtr v1 (by sep_frame; exact Entails.rfl) fun cap bufPtr hlen_v1 hcap63_v1 _ _ => ?_
      (conv in regsOwn rb => rw [regs_with_sp_x19_x20_x21_x22 hsp_rb hx19 hx20 hx21 hx22]); sym_step; sym_branch hcbz
      · rcases (cap_ofNat64_eq_zero_iff hcap63_v1).mp hcbz with rfl; simp only [ite_true]
        forget_hdr24 elemPtr; sym_bind_regs rbCur; sym_pack_post [rbCur]; exact cs22_step hcs0 {}
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ite_false]; forget_pts bufPtr, v1.length, rfl; merge_uninit bufPtr, v1.length, (cap - v1.length)
        rw [show v1.length + (cap - v1.length) = cap by omega]; sym_steps to $callOff
        sym_call (dealloc_no_refund_ok m bufPtr cap physAvail slotsAvail deallocSN hdealloc)
        sym_steps to $latchOff; forget_hdr24 elemPtr; sym_bind_regs rbCur; sym_pack_post [rbCur]
        exact cs22_step (cs22_call (cs22_step hcs0 {}) (cs_patched hcs)) {}
    have hloop : ∀ (v0 : List (BitVec 8)) (rest0 : List (List (BitVec 8))) (elemPtr : BitVec 64)
        (rb : MachineRegs), (v0 :: rest0).length < 2 ^ 63 → elemPtr.toNat + (v0 :: rest0).length * 24 ≤ 2 ^ 64 →
        rb.sp = $spExpr → rb.x19 = $keep19 → rb.x20 = $keep20 →
        rb.x21 = BitVec.ofNat 64 (v0 :: rest0).length → rb.x22 = elemPtr + 8#64 → CsAboveX22 rb0 rb →
        ReachesAt onExit (pl.atomAddr ($callerAtom).id + BitVec.ofNat 64 $bodyOff)
          (pl.atomAddr ($callerAtom).id + BitVec.ofNat 64 $exitOff)
          (ctx ∗ (regsOwn rb ∗ StackBelow $spExpr $remSN ∗ SpqrByteVecOwn m.Block elemPtr .full v0 ∗
            SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest0 ∗ m.Heap physAvail slotsAvail))
          (∃ₛ rb' : MachineRegs, ⌜rb'.sp = $spExpr ∧ rb'.x19 = $keep19 ∧ rb'.x20 = $keep20 ∧ CsAboveX22 rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow $spExpr $remSN ∗ ptsToUninit elemPtr ((v0 :: rest0).length * 24) ∗
            m.Heap physAvail slotsAvail) := by
      intro v0 rest0 elemPtr rb hlen hbnd hsp_rb hx19 hx20 hx21 hx22 hcs0
      induction rest0 generalizing v0 elemPtr rb with
      | nil =>
        unfold ReachesAt; refine reaches_bind_ctx (by sep_frame; exact Entails.rfl) (hone_any v0 1 elemPtr rb hsp_rb hx19 hx20 hx21 hx22 hcs0) ?_
        sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
        (conv in regsOwn rb1 => rw [regs_with_sp_x19_x20_x21_x22 hsp1 hx19_1 hx20_1 hx21_1 hx22_1])
        sym_steps to $exitOff; simp only [SpqrByteVecSliceOwn, List.length_singleton, Nat.one_mul]
        sym_bind_regs rbCur; sym_pack_post [rbCur]; exact cs22_step hcs1 {}
      | cons v2 rest2 ih =>
        unfold ReachesAt; refine reaches_bind_ctx (by sep_frame; exact Entails.rfl)
          (hone_any v0 (v0 :: v2 :: rest2).length elemPtr rb hsp_rb hx19 hx20 hx21 hx22 hcs0) ?_
        sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
        (conv in regsOwn rb1 => rw [regs_with_sp_x19_x20_x21_x22 hsp1 hx19_1 hx20_1 hx21_1 hx22_1])
        sym_steps to $latchBeqOff; sym_branch hbeq
        · exfalso; simp only [List.length_cons] at hlen hbeq; have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
        · dsimp only [SpqrByteVecSliceOwn]
          have hsub := ofNat64_sub_one (n := (v0 :: v2 :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
          have hnext22 : rbNext.x22 = (elemPtr + 24#64) + 8#64 := by change elemPtr + 32#64 = (elemPtr + 24#64) + 8#64; rw [BitVec.add_assoc]; rfl
          have hih := ih v2 (elemPtr + 24#64) rbNext (by simp only [List.length_cons] at hlen ⊢; omega)
            (add_ofNat_bound (a := 24) (b := (v2 :: rest2).length * 24) (by simp only [List.length_cons] at hbnd ⊢; omega))
            rfl rfl rfl (by simpa [List.length_cons] using hsub) hnext22 (cs22_step hcs1 {})
          refine reaches_bind_ctx (by sep_frame; exact Entails.rfl) hih ?_
          sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; merge_uninit elemPtr, 24, ((v2 :: rest2).length * 24)
          rw [show 24 + (v2 :: rest2).length * 24 = (v0 :: v2 :: rest2).length * 24 by simp only [List.length_cons]; omega]
          sym_pack_post [rb']
    refine reaches_bind_ctx (by sep_frame; exact Entails.rfl)
      (hloop $vHead $vRest $bufBase $rbInit (by simp only [List.length_cons] at *; omega)
        (by simp only [List.length_cons] at *; omega) rfl rfl rfl rfl rfl (by exact $initCs)) ?_))

set_option hygiene false in
macro "step_vec_after_cap" callerAtom:term "," rbFrame:ident "," elemPtr:term "," vecVal:term ","
    capVar:ident "," bufVar:ident "," hlenVar:ident "," hcapVar:ident "," callOff:num : tactic =>
  `(tactic| join_at $callerAtom, ($callOff + 4), $rbFrame =>
    sym_branch hcbz_v
    · rcases (cap_ofNat64_eq_zero_iff $hcapVar).mp hcbz_v with rfl; simp only [ite_true]
      forget_hdr24 $elemPtr; close_join_nocall $rbFrame, _hnext
    · have hc_ne : $capVar ≠ 0 := fun h0 => by subst h0; simp at hcbz_v
      have _ := $hlenVar; simp only [hc_ne, ite_false]; forget_pts $bufVar, ($vecVal).length, rfl
      merge_uninit $bufVar, ($vecVal).length, ($capVar - ($vecVal).length)
      rw [show ($vecVal).length + ($capVar - ($vecVal).length) = $capVar by omega]; sym_steps to $callOff
      sym_call (dealloc_no_refund_ok m $bufVar $capVar physAvail slotsAvail deallocSN hdealloc)
      forget_hdr24 $elemPtr; close_join_call $rbFrame, hcs, _hnext)
set_option hygiene false in
macro "step_inline_vec" callerAtom:term "," rbFrame:ident "," elemPtr:term "," vecVal:term ","
    cbzOff:num "," callOff:num "," nextOff:num : tactic =>
  `(tactic| join_at $callerAtom, $nextOff, $rbFrame =>
    refine reaches_open_byteVec $elemPtr ($vecVal) (by sep_frame; exact Entails.rfl) fun cap_iv buf_iv hlen_iv hcap_iv _ _ => ?_
    sym_steps to $cbzOff; sym_branch hcbz_v
    · rcases (cap_ofNat64_eq_zero_iff hcap_iv).mp hcbz_v with rfl; simp only [ite_true]
      forget_hdr24 $elemPtr; close_join_nocall $rbFrame, _hnext
    · have hc_ne : cap_iv ≠ 0 := fun h0 => by subst h0; simp at hcbz_v
      simp only [hc_ne, ite_false]; forget_pts buf_iv, ($vecVal).length, rfl
      merge_uninit buf_iv, ($vecVal).length, (cap_iv - ($vecVal).length)
      rw [show ($vecVal).length + (cap_iv - ($vecVal).length) = cap_iv by omega]; sym_steps to $callOff
      sym_call (dealloc_no_refund_ok m buf_iv cap_iv physAvail slotsAvail deallocSN hdealloc)
      (try sym_steps to $nextOff); forget_hdr24 $elemPtr; close_join_call $rbFrame, hcs, _hnext)
set_option hygiene false in
macro "step_inline_opt_auth" callerAtom:term "," rbFrame:ident "," authPtr:term "," optAuth:term ","
    cmnBeqOff:num "," cbz1Off:num "," call1Off:num "," cbz2Off:num "," call2Off:num "," doneOff:num : tactic =>
  `(tactic| join_at $callerAtom, $doneOff, $rbFrame =>
    cases _hopt : $optAuth with
    | none =>
      dsimp only [OptProtoAuthenticatorOwn]; open_niche $authPtr, vecNoneNicheWord, 40
      sym_steps to $doneOff; forget_niche $authPtr, vecNoneNicheWord, 48; close_join_nocall $rbFrame, _hnext
    | some auth =>
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; sym_open_inv
      refine reaches_open_byteVec $authPtr auth.rootKey (by sep_frame; exact Entails.rfl) fun cap_rk buf_rk hlen_rk hcap_rk _ _ => ?_
      sym_steps to $cmnBeqOff; sym_branch hcmn_a
      · exfalso; rw [ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide)] at hcmn_a; exact Bool.false_ne_true hcmn_a
      · sym_steps to $cbz1Off
        step_vec_after_cap $callerAtom, $rbFrame, $authPtr, auth.rootKey, cap_rk, buf_rk, hlen_rk, hcap_rk, $call1Off
        step_inline_vec $callerAtom, $rbFrame, ($authPtr + 24#64), auth.macKey, $cbz2Off, $call2Off, $doneOff
        merge_uninit $authPtr, 24, 24; close_join_nocall $rbFrame, _hnext)
set_option hygiene false in
macro "step_inline_uc_1vec_auth" callerAtom:term "," rbFrame:ident "," ptr:term "," v0Val:term ","
    optAuth:term "," epVal:term : tactic =>
  `(tactic| (
    refine reaches_open_byteVec $ptr ($v0Val) (by sep_frame; exact Entails.rfl) fun cap_u0 buf_u0 hlen_u0 hcap_u0 _ _ => ?_
    let rbFrameU : MachineRegs := { $rbFrame with x20 := BitVec.ofNat 64 cap_u0 }
    join_at $callerAtom, 0x64, rbFrameU =>
      sym_steps to 0x1c; sym_branch hcmn_u
      · exfalso; rw [ofNat64_add_k_ne_zero hcap_u0 (k := 1) (by decide) (by decide)] at hcmn_u; exact Bool.false_ne_true hcmn_u
      · step_inline_opt_auth $callerAtom, rbFrameU, ($ptr + 0x18#64), $optAuth, 0x28, 0x2c, 0x38, 0x40, 0x4c, 0x50
        step_vec_after_cap $callerAtom, rbFrameU, $ptr, $v0Val, cap_u0, buf_u0, hlen_u0, hcap_u0, 0x60
        forget_u64 ($ptr + 0x48#64), $epVal; merge_uninit $ptr, 24, 48
        merge_uninit $ptr, 72, 8; close_join_nocall rbFrameU, _hnext))
set_option hygiene false in
macro "step_inline_uc_2vec_auth" callerAtom:term "," rbFrame:ident "," ptr:term "," v0Val:term ","
    v1Val:term "," optAuth:term "," epVal:term "," cmnUOff:num "," cmnAOff:num "," cbzA1:num ","
    callA1:num "," cbzA2:num "," callA2:num "," cbzU0:num "," callU0:num "," cbzU1:num ","
    callU1:num "," doneOff:num : tactic =>
  `(tactic| (
    refine reaches_open_byteVec $ptr ($v0Val) (by sep_frame; exact Entails.rfl) fun cap_u0 buf_u0 hlen_u0 hcap_u0 _ _ => ?_
    let rbFrameU : MachineRegs := { $rbFrame with x20 := BitVec.ofNat 64 cap_u0 }
    join_at $callerAtom, $doneOff, rbFrameU =>
      sym_steps to $cmnUOff; sym_branch hcmn_u
      · exfalso; rw [ofNat64_add_k_ne_zero hcap_u0 (k := 1) (by decide) (by decide)] at hcmn_u; exact Bool.false_ne_true hcmn_u
      · step_inline_opt_auth $callerAtom, rbFrameU, ($ptr + 0x30#64), $optAuth, $cmnAOff, $cbzA1, $callA1, $cbzA2, $callA2, $cbzU0
        step_vec_after_cap $callerAtom, rbFrameU, $ptr, $v0Val, cap_u0, buf_u0, hlen_u0, hcap_u0, $callU0
        step_inline_vec $callerAtom, rbFrameU, ($ptr + 0x18#64), $v1Val, $cbzU1, $callU1, $doneOff
        forget_u64 ($ptr + 0x60#64), $epVal; merge_uninit $ptr, 24, 24
        merge_uninit $ptr, 48, 48; merge_uninit $ptr, 96, 8; close_join_nocall rbFrameU, _hnext))

/-! ## 3. `&mut [pqrpb::chain::Epoch]` & `Option<pqrpb::Chain>` -/

section Atoms
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

set_option hygiene false in
local macro "step_epb_dir" rbFrame:ident "," dirPtr:term "," optDir:term "," cmnOff:num ","
    cbz1Off:num "," call1Off:num "," cbz2Off:num "," call2Off:num "," doneOff:num : tactic =>
  `(tactic| join_at dropGlueSliceEpochPbAtom, $doneOff, $rbFrame =>
    cases _hdir : $optDir with
    | none =>
      dsimp only [OptEpochDirectionPBOwn]; open_niche $dirPtr, vecNoneNicheWord, 48
      sym_steps to $doneOff; forget_niche $dirPtr, vecNoneNicheWord, 56; close_join_nocall $rbFrame, _hnext
    | some pb =>
      dsimp only [OptEpochDirectionPBOwn, EpochDirectionPBOwn]; sym_open_inv
      have hpad_len : pad.length = 4 := by assumption
      refine reaches_open_byteVec $dirPtr pb.next (by sep_frame; exact Entails.rfl) fun cap_nx buf_nx hlen_nx hcap_nx _ _ => ?_
      sym_steps to $cmnOff; sym_branch hcmn
      · exfalso; rw [ofNat64_add_k_ne_zero hcap_nx (k := 1) (by decide) (by decide)] at hcmn; exact Bool.false_ne_true hcmn
      · sym_steps to $cbz1Off
        step_vec_after_cap dropGlueSliceEpochPbAtom, $rbFrame, $dirPtr, pb.next, cap_nx, buf_nx, hlen_nx, hcap_nx, $call1Off
        step_inline_vec dropGlueSliceEpochPbAtom, $rbFrame, ($dirPtr + 0x18#64), pb.prev, $cbz2Off, $call2Off, $doneOff
        forget_dir_shell $dirPtr, pb.ctr, hpad_len; close_join_nocall $rbFrame, _hnext)

private theorem drop_epb_loop (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dropGlueSliceEpochPbAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) :
    ∀ (e : ChainEpochPB) (rest : List ChainEpochPB) (elemPtr : BitVec 64) (rb : MachineRegs),
      (e :: rest).length < 2 ^ 63 → elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      rb.sp = spFrame → rb.x19 = BitVec.ofNat 64 (e :: rest).length → rb.x20 = elemPtr + 0x38#64 → CsAboveX20 rb0 rb →
      ReachesAt onExit (pl.atomAddr dropGlueSliceEpochPbAtom.id + 0x28#64) (pl.atomAddr dropGlueSliceEpochPbAtom.id + 0x8c#64)
        (ctx ∗ (regsOwn rb ∗ StackBelow spFrame deallocSN ∗ ChainEpochPBOwn m.Block elemPtr .full e ∗
          ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗ m.Heap physAvail slotsAvail))
        (∃ₛ rb', ⌜rb'.sp = spFrame ∧ CsAboveX20 rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow spFrame deallocSN ∗
          ptsToUninit elemPtr ((e :: rest).length * 112) ∗ m.Heap physAvail slotsAvail)
  | e, rest, elemPtr, rb, hlen, hbnd, hsp_rb, hx19, hx20, hcs0 => by
    unfold ReachesAt
    have hv1 := hpl.ven_slice_epb 0x40 (by simp); have hv2 := hpl.ven_slice_epb 0x54 (by simp)
    have hv3 := hpl.ven_slice_epb 0x70 (by simp); have hv4 := hpl.ven_slice_epb 0x84 (by simp)
    have hone : ReachesAt onExit (pl.atomAddr dropGlueSliceEpochPbAtom.id + 0x28#64)
        (pl.atomAddr dropGlueSliceEpochPbAtom.id + 0x1c#64)
        (ctx ∗ (regsOwn rb ∗ StackBelow spFrame deallocSN ∗ ChainEpochPBOwn m.Block elemPtr .full e ∗ m.Heap physAvail slotsAvail))
        (∃ₛ rb1, ⌜rb1.sp = spFrame ∧ rb1.x19 = BitVec.ofNat 64 (e :: rest).length ∧
            rb1.x20 = elemPtr + 0x38#64 ∧ CsAboveX20 rb0 rb1⌝ ∗ regsOwn rb1 ∗
          StackBelow spFrame deallocSN ∗ ptsToUninit elemPtr 112 ∗ m.Heap physAvail slotsAvail) := by
      unfold ReachesAt; dsimp only [ChainEpochPBOwn]; sym_open_inv
      (conv in regsOwn rb => rw [regs_with_sp_x19_x20 hsp_rb hx19 hx20]); sym_bind_regs rbFrame
      step_epb_dir rbFrame, elemPtr, e.send, 0x30, 0x34, 0x40, 0x48, 0x54, 0x58
      step_epb_dir rbFrame, (elemPtr + 0x38#64), e.recv, 0x60, 0x64, 0x70, 0x78, 0x84, 0x1c
      merge_uninit elemPtr, 56, 56; sym_bind_regs rbCur; sym_pack_post [rbCur]
      exact cs20_step (cs20_call (cs20_step hcs0 {}) ‹CalleeSavedPreserved rbFrame _›) {}
    refine reaches_bind_ctx (by sep_frame; exact Entails.rfl) hone ?_
    sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hcs1⟩; (conv in regsOwn rb1 => rw [regs_with_sp_x19_x20 hsp1 hx19_1 hx20_1])
    cases rest with
    | nil =>
      sym_steps to 0x8c; simp only [ChainEpochPBSliceOwn, List.length_singleton, Nat.one_mul]
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact cs20_step hcs1 {}
    | cons e2 rest2 =>
      sym_steps to 0x24; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen hbeq; have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
      · dsimp only [ChainEpochPBSliceOwn]
        have hsub := ofNat64_sub_one (n := (e :: e2 :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
        have hnext20 : rbNext.x20 = (elemPtr + 0x70#64) + 0x38#64 := by
          change elemPtr + 168#64 = (elemPtr + 112#64) + 56#64; rw [BitVec.add_assoc]; rfl
        have hih := drop_epb_loop m physAvail slotsAvail deallocSN hpl hcode hdealloc spFrame rb0 hsp_al
          e2 rest2 (elemPtr + 0x70#64) rbNext (by simp only [List.length_cons] at hlen ⊢; omega)
          (add_ofNat_bound (a := 112) (b := (e2 :: rest2).length * 112) (by simp only [List.length_cons] at hbnd ⊢; omega))
          rfl (by simpa [List.length_cons] using hsub) hnext20 (cs20_step hcs1 {})
        refine reaches_bind_ctx (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨rb', hsp_rb', hcs'⟩; merge_uninit elemPtr, 112, ((e2 :: rest2).length * 112)
        rw [show 112 + (e2 :: rest2).length * 112 = (e :: e2 :: rest2).length * 112 by simp only [List.length_cons]; omega]
        sym_pack_post [rb']

theorem drop_glue_slice_epoch_pb_fixed_ok (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (es : List ChainEpochPB) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueSliceEpochPbAtom.id) ctx
      (dropGlueSliceEpochPbFixedSpec m.Heap m.Block basePtr es physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueSliceEpochPbAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSliceEpochPbFixedSpec, dropGlueSliceEpochPbSpec]
  sym_open_inv as ⟨hx0, hx1, hlen, hbnd⟩; subst hx0
  cases es with
  | nil =>
    have hrb0 : rb0 = { rb0 with x1 := 0#64 } := by cases rb0; simpa using hx1
    simp only [ChainEpochPBSliceOwn, List.length_nil, Nat.zero_mul, ptsToUninit_zero]
    (conv in regsOwn rb0 => rw [hrb0]); sym_steps; sym_ret
  | cons e rest =>
    have hrb0 : rb0 = { rb0 with x1 := BitVec.ofNat 64 (e :: rest).length } := by cases rb0; subst hx1; rfl
    dsimp only [ChainEpochPBSliceOwn]; (conv in regsOwn rb0 => rw [hrb0]); sym_branch hcbz
    · exfalso; simp only [List.length_cons] at hlen hcbz; have := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
    · sym_stack_alloc 32; sym_steps to 0x28
      have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ rb0.sp.toNat; omega)]
        change (rb0.sp.toNat - 32) % 16 = 0; omega
      sym_bind_regs rbEntry
      refine reaches_bind_ctx (by sep_frame; exact Entails.rfl)
        (drop_epb_loop m physAvail slotsAvail deallocSN hpl hcode hdealloc
          (rb0.sp - 32#64) rb0 hsp_al e rest rb0.x0 rbEntry hlen hbnd rfl rfl rfl {}) ?_
      sym_open_inv as ⟨rb', hsp_rb', hcs'⟩; unfold CsAboveX20 at hcs'
      (conv in regsOwn rb' => rw [regs_with_sp hsp_rb']); sym_steps to 0x94; sym_stack_free; sym_ret

/-- Verified `AbiCallOk` (`dropGlueSliceEpochPbSpec`) for `drop_glue<&mut [pqrpb::chain::Epoch]>`. -/
theorem drop_glue_slice_epoch_pb_ok (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (es : List ChainEpochPB) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueSliceEpochPbAtom.id) ctx
      (dropGlueSliceEpochPbSpec m.Heap m.Block basePtr es physAvail slotsAvail (32 + deallocSN)) :=
  sliceEpochPb_of_fixed (drop_glue_slice_epoch_pb_fixed_ok m basePtr es physAvail slotsAvail deallocSN hpl hctx hdealloc)

@[expose] def dropSliceEpochPbEmptySpec (heap : Nat → Nat → SepProp)
    (basePtr : BitVec 64) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb => ⌜rb.x0 = basePtr ∧ rb.x1 = 0#64⌝ ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail
@[simp] theorem dropSliceEpochPbEmptySpec_frameX16 (heap : Nat → Nat → SepProp) (p : BitVec 64)
    (pa sa sn : Nat) : (dropSliceEpochPbEmptySpec heap p pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem dropSliceEpochPbEmptySpec_frameX30 (heap : Nat → Nat → SepProp) (p : BitVec 64)
    (pa sa sn : Nat) : (dropSliceEpochPbEmptySpec heap p pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem drop_glue_slice_epoch_pb_empty_fixed_ok (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueSliceEpochPbAtom.id) ctx
      (dropSliceEpochPbEmptySpec m.Heap basePtr physAvail slotsAvail deallocSN) := by
  refine AbiCallOk.conseq
    (spec := dropGlueSliceEpochPbFixedSpec m.Heap m.Block basePtr [] physAvail slotsAvail (32 + deallocSN))
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (drop_glue_slice_epoch_pb_fixed_ok m basePtr [] physAvail slotsAvail deallocSN hpl hctx hdealloc)
  · dsimp only [dropSliceEpochPbEmptySpec, dropGlueSliceEpochPbFixedSpec, dropGlueSliceEpochPbSpec, ChainEpochPBSliceOwn]
    sym_open_inv as ⟨hx0, hx1⟩; rw [emp_sepConj]
    exact Entails.trans Entails.rfl (assert_pure_left (pure_intro ⟨hx0, hx1, by decide, by simpa using Nat.le_of_lt basePtr.isLt⟩))
  · dsimp only [dropSliceEpochPbEmptySpec, dropGlueSliceEpochPbFixedSpec]
    simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, emp_sepConj]; exact Entails.rfl

set_option hygiene false in
local macro "finish_opt_chain_nr" ptr:term "," pb:ident : tactic =>
  `(tactic| (
    refine reaches_open_byteVec ($ptr + 0x18#64) ($pb).nextRoot (by sep_frame; exact Entails.rfl) fun cap_nr buf_nr hlen_nr hcap_nr _ _ => ?_
    sym_steps to 0x48; sym_branch hcbz_nr
    · rcases (cap_ofNat64_eq_zero_iff hcap_nr).mp hcbz_nr with rfl; simp only [ite_true]; sym_steps to 0x70; sym_stack_free
      refine reaches_forget_chainPb_shell $ptr _ _ _ _ _ _ ($pb).currentEpoch ($pb).sendEpoch ($pb).params
        ($pb).direction (by sep_frame; exact Entails.rfl) ?_; sym_ret
    · have hnr_ne : cap_nr ≠ 0 := fun h0 => by subst h0; simp at hcbz_nr
      simp only [hnr_ne, ite_false]; forget_pts buf_nr, ($pb).nextRoot.length, rfl
      merge_uninit buf_nr, ($pb).nextRoot.length, (cap_nr - ($pb).nextRoot.length)
      rw [show ($pb).nextRoot.length + (cap_nr - ($pb).nextRoot.length) = cap_nr by omega]; sym_steps to 0x60; sym_stack_free
      refine reaches_forget_chainPb_shell $ptr _ _ _ _ _ _ ($pb).currentEpoch ($pb).sendEpoch ($pb).params
        ($pb).direction (by sep_frame; exact Entails.rfl) ?_
      sym_call (dealloc_no_refund_ok m buf_nr cap_nr physAvail slotsAvail deallocSN hdealloc)))

theorem drop_glue_opt_chain_pb_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ChainPB)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueOptChainPbAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x50 (OptChainPBOwn m.Block ptr .full opt) physAvail slotsAvail (80 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueOptChainPbAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_opt_chain_pb 0x28 (by simp); have hv2 := hpl.ven_opt_chain_pb 0x40 (by simp); have hv3 := hpl.ven_opt_chain_pb 0x60 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]; sym_open_inv as ⟨hx0⟩; subst hx0
  cases opt with
  | none =>
    dsimp only [OptChainPBOwn]; open_niche rb0.x0, vecNoneNicheWord, 72
    sym_stack_alloc 48; sym_steps to 0x70; sym_stack_free; forget_niche rb0.x0, vecNoneNicheWord, 80; sym_ret
  | some pb =>
    dsimp only [OptChainPBOwn, ChainPBOwn]; sym_open_inv
    have hlinks_le : pb.links.length ≤ cap := by assumption
    have hcap63 : cap < 2 ^ 63 := by omega
    simp only [↓reduceIte]; sym_stack_alloc 48; sym_steps to 0x18; sym_branch hcmn
    · exfalso; rw [ofNat64_add_k_ne_zero hcap63 (k := 1) (by decide) (by decide)] at hcmn; exact Bool.false_ne_true hcmn
    · sym_steps to 0x28; by_cases hcap0 : cap = 0
      · subst hcap0; rw [List.eq_nil_of_length_eq_zero (by omega : pb.links.length = 0)]; simp only [ite_true, List.length_nil]
        sym_call (drop_glue_slice_epoch_pb_empty_fixed_ok m bufPtr physAvail slotsAvail deallocSN hpl hctx hdealloc); finish_opt_chain_nr rb0.x0, pb
      · simp only [hcap0, ite_false]
        sym_call (drop_glue_slice_epoch_pb_fixed_ok m bufPtr pb.links physAvail slotsAvail deallocSN hpl hctx hdealloc); sym_branch hcbz_cap
        · exfalso; exact hcap0 ((cap_ofNat64_eq_zero_iff hcap63).mp hcbz_cap)
        · merge_uninit bufPtr, (pb.links.length * 112), ((cap - pb.links.length) * 112)
          rw [show pb.links.length * 112 + (cap - pb.links.length) * 112 = cap * 112 by
            have := Nat.add_sub_of_le hlinks_le; rw [← Nat.add_mul, this]]; sym_steps to 0x40
          sym_call (dealloc_no_refund_ok m bufPtr (cap * 112) physAvail slotsAvail deallocSN hdealloc); finish_opt_chain_nr rb0.x0, pb
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `drop_glue<Option<pqrpb::Chain>>` (`0x50 = 80` B). -/
theorem drop_glue_opt_chain_pb_ok (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ChainPB)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueOptChainPbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x50 (OptChainPBOwn m.Block ptr .full opt) physAvail slotsAvail (80 + deallocSN)) :=
  dropGlue_of_fixed (drop_glue_opt_chain_pb_fixed_ok m ptr opt physAvail slotsAvail deallocSN hpl hctx hdealloc)

/-! ## 4. `pqrpb::PolynomialEncoder` & `pqrpb::unchunked::{Ct1SentEkReceived, Ct1Sent}` -/

private theorem drop_proto_enc_pts (m : MallocngIface onExit pl) (pts : List (List (BitVec 8)))
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl) (hdealloc : DeallocOk pl ctx m deallocSN)
    (rb0 rbEntry : MachineRegs) (hsp_al : (rb0.sp - 48#64).toNat % 16 = 0)
    (hsp_e : rbEntry.sp = rb0.sp - 48#64) (hx0_e : rbEntry.x0 = rb0.x0) (hcs_e : CsAboveX22 rb0 rbEntry) :
    ReachesAt onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id + 0x10#64) (pl.atomAddr dropGlueProtoPolyEncoderAtom.id + 0x64#64)
      (ctx ∗ (regsOwn rbEntry ∗ StackBelow (rb0.sp - 48#64) deallocSN ∗ SpqrNestedByteVecOwn m.Block rb0.x0 .full pts ∗ m.Heap physAvail slotsAvail))
      (∃ₛ rbA, ⌜rbA.sp = rb0.sp - 48#64 ∧ rbA.x19 = rb0.x0 ∧ CsAboveX22 rb0 rbA⌝ ∗ regsOwn rbA ∗
        StackBelow (rb0.sp - 48#64) deallocSN ∗ ptsToUninit rb0.x0 24 ∗ m.Heap physAvail slotsAvail) := by
  unfold ReachesAt; have hv1 := hpl.ven_proto_enc 0x40 (by simp); have hv2 := hpl.ven_proto_enc 0x60 (by simp)
  have hrbE : rbEntry = { rbEntry with sp := rb0.sp - 48#64, x0 := rb0.x0 } := by cases rbEntry; subst hsp_e hx0_e; rfl
  (conv in regsOwn rbEntry => rw [hrbE])
  refine reaches_open_nestedVec rb0.x0 pts (by sep_frame; exact Entails.rfl) fun cap bufPtr hlen_pts hc24 _ _ _ => ?_
  have hcap63 : cap < 2 ^ 63 := by omega
  cases hpts : pts with
  | nil =>
    simp only [hpts, List.length_nil] at hlen_pts ⊢; sym_steps to 0x4c; sym_branch hcbz_c
    · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz_c with rfl; simp only [ite_true]
      forget_hdr24 rb0.x0; sym_bind_regs rbCur; sym_pack_post [rbCur]; exact cs22_step hcs_e {}
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz_c
      simp only [hc_ne, ite_false, SpqrByteVecSliceOwn, emp_sepConj, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero]
      sym_steps to 0x60; sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAvail slotsAvail deallocSN hdealloc)
      forget_hdr24 rb0.x0; sym_bind_regs rbCur; sym_pack_post [rbCur]; exact cs22_step (cs22_call (cs22_step hcs_e {}) (cs_patched hcs)) {}
  | cons v rest =>
    rw [hpts] at hlen_pts; have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hlen_pts; omega
    simp only [hc_ne, ite_false]; sym_steps to 0x18; sym_branch hcbz_l
    · exfalso; simp only [List.length_cons] at hlen_pts hcbz_l; have := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz_l; omega
    · sym_steps to 0x30; dsimp only [SpqrByteVecSliceOwn]; sym_bind_regs rbL0
      run_vec_slice_loop (rb0.sp - 48#64), deallocSN, dropGlueProtoPolyEncoderAtom, rb0.x0, bufPtr,
        v, rest, bufPtr, rbL0, (cs22_step hcs_e {}), 0x30, 0x24, 0x2c, 0x40, 0x48
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; (conv in regsOwn rb' => rw [regs_with_sp_x19_x20 hsp' hx19' hx20'])
      sym_steps to 0x4c; sym_branch hcbz_c
      · exfalso; exact hc_ne ((cap_ofNat64_eq_zero_iff hcap63).mp hcbz_c)
      · merge_uninit bufPtr, ((v :: rest).length * 24), ((cap - (v :: rest).length) * 24)
        rw [show (v :: rest).length * 24 + (cap - (v :: rest).length) * 24 = cap * 24 by
          have := Nat.add_sub_of_le hlen_pts; rw [← Nat.add_mul, this]]; sym_steps to 0x60
        sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAvail slotsAvail deallocSN hdealloc)
        forget_hdr24 rb0.x0; sym_bind_regs rbCur; sym_pack_post [rbCur]; exact cs22_step (cs22_call (cs22_step hcs' {}) (cs_patched hcs)) {}

theorem drop_glue_proto_poly_encoder_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x38 (ProtoPolyEncoderOwn m.Block ptr .full pb) physAvail slotsAvail (48 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv3 := hpl.ven_proto_enc 0x90 (by simp); have hv4 := hpl.ven_proto_enc 0xbc (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
  sym_open_inv as ⟨hx0⟩; subst hx0; dsimp only [ProtoPolyEncoderOwn]; sym_open_inv
  have hpad_len : pad.length = 4 := by assumption
  sym_stack_alloc 48; sym_steps to 0x10; sym_bind_regs rbEntry
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]; change (rb0.sp.toNat - 48) % 16 = 0; omega
  refine reaches_bind_ctx (by rw [Nat.add_sub_cancel_left]; sep_frame; exact Entails.rfl)
    (drop_proto_enc_pts m pb.pts physAvail slotsAvail deallocSN hpl hcode hdealloc rb0 rbEntry hsp_al rfl rfl {}) ?_
  sym_open_inv as ⟨rbA, hspA, hx19A, hcsA⟩
  refine reaches_open_nestedVec (rb0.x0 + 0x18#64) pb.polys (by sep_frame; exact Entails.rfl) fun cap bufPtr hlen_po hc24_2 _ _ _ => ?_
  have hcap63_2 : cap < 2 ^ 63 := by omega
  (conv in regsOwn rbA => rw [regs_with_sp_x19 hspA hx19A])
  cases hpo : pb.polys with
  | nil =>
    simp only [hpo, List.length_nil] at hlen_po ⊢; sym_steps to 0x9c; sym_branch hcbz_c2
    · rcases (cap_ofNat64_eq_zero_iff hcap63_2).mp hcbz_c2 with rfl; simp only [ite_true]; unfold CsAboveX22 at hcsA
      sym_steps to 0xcc; sym_stack_free; forget_hdr24 (rb0.x0 + 0x18#64); forget_dir_shell rb0.x0, pb.idx, hpad_len; sym_ret
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz_c2
      simp only [hc_ne, ite_false, SpqrByteVecSliceOwn, emp_sepConj, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero]
      unfold CsAboveX22 at hcsA; sym_steps to 0xbc; sym_stack_free; rw [Nat.add_comm deallocSN 48]
      forget_hdr24 (rb0.x0 + 0x18#64); forget_dir_shell rb0.x0, pb.idx, hpad_len
      sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAvail slotsAvail deallocSN hdealloc)
  | cons v rest =>
    rw [hpo] at hlen_po; have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hlen_po; omega
    simp only [hc_ne, ite_false]; sym_steps to 0x68; sym_branch hcbz_l2
    · exfalso; simp only [List.length_cons] at hlen_po hcbz_l2; have := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz_l2; omega
    · sym_steps to 0x80; dsimp only [SpqrByteVecSliceOwn]; sym_bind_regs rbL2
      run_vec_slice_loop (rb0.sp - 48#64), deallocSN, dropGlueProtoPolyEncoderAtom, rb0.x0, bufPtr,
        v, rest, bufPtr, rbL2, cs22_step hcsA {}, 0x80, 0x74, 0x7c, 0x90, 0x98
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; unfold CsAboveX22 at hcs'
      (conv in regsOwn rb' => rw [regs_with_sp_x19_x20 hsp' hx19' hx20']); sym_steps to 0x9c; sym_branch hcbz_c2
      · exfalso; exact hc_ne ((cap_ofNat64_eq_zero_iff hcap63_2).mp hcbz_c2)
      · merge_uninit bufPtr, ((v :: rest).length * 24), ((cap - (v :: rest).length) * 24)
        rw [show (v :: rest).length * 24 + (cap - (v :: rest).length) * 24 = cap * 24 by
          have := Nat.add_sub_of_le hlen_po; rw [← Nat.add_mul, this]]; sym_steps to 0xbc; sym_stack_free; rw [Nat.add_comm deallocSN 48]
        forget_hdr24 (rb0.x0 + 0x18#64); forget_dir_shell rb0.x0, pb.idx, hpad_len
        sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAvail slotsAvail deallocSN hdealloc)
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `ProtoPolyEncoderOwn` (`0x38 = 56` B). -/
theorem drop_glue_proto_poly_encoder_ok (m : MallocngIface onExit pl) (ptr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x38 (ProtoPolyEncoderOwn m.Block ptr .full pb) physAvail slotsAvail (48 + deallocSN)) :=
  dropGlue_of_fixed (drop_glue_proto_poly_encoder_fixed_ok m ptr pb physAvail slotsAvail deallocSN hpl hctx hdealloc)
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `PolynomialEncoderPBOwn` (`0x38 = 56` B). -/
theorem drop_glue_poly_encoder_pb_ok (m : MallocngIface onExit pl) (ptr : BitVec 64) (pb : PolynomialEncoder)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x38 (PolynomialEncoderPBOwn m.Block ptr .full pb) physAvail slotsAvail (48 + deallocSN)) :=
  drop_glue_proto_poly_encoder_ok m ptr _ physAvail slotsAvail deallocSN hpl hctx hdealloc
/-- Shared fixed-budget contract for the `0x80`-B `(v0, v1, v2, optAuth, epoch)` protobuf layout. -/
theorem drop_glue_pb_unchunked_5vec_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v0 v1 v2 : List (BitVec 8)) (optAuth : Option ProtoAuthenticator) (epoch : BitVec 64)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGluePbUnchunkedCt1SentEkReceivedAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x80
        (⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn m.Block ptr .full v0 ∗
          SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗ SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗
          OptProtoAuthenticatorOwn m.Block (ptr + 0x48#64) .full optAuth ∗ ptsToU64 (ptr + 0x78#64) .full epoch)
        physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbUnchunkedCt1SentEkReceivedAtom pl :=
    Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_pb_uc_ct1_ek 0x28 (by simp); have hv2 := hpl.ven_pb_uc_ct1_ek 0x3c (by simp)
  have hv3 := hpl.ven_pb_uc_ct1_ek 0x50 (by simp); have hv4 := hpl.ven_pb_uc_ct1_ek 0x64 (by simp); have hv5 := hpl.ven_pb_uc_ct1_ek 0x80 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
  sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 32
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
  step_inline_opt_auth dropGluePbUnchunkedCt1SentEkReceivedAtom, rbFrame, (rb0.x0 + 0x48#64), optAuth, 0x18, 0x1c, 0x28, 0x30, 0x3c, 0x40
  step_inline_vec dropGluePbUnchunkedCt1SentEkReceivedAtom, rbFrame, rb0.x0, v0, 0x44, 0x50, 0x54
  step_inline_vec dropGluePbUnchunkedCt1SentEkReceivedAtom, rbFrame, (rb0.x0 + 0x18#64), v1, 0x58, 0x64, 0x68
  merge_uninit rb0.x0, 24, 24
  refine reaches_open_byteVec (rb0.x0 + 0x30#64) v2 (by sep_frame; exact Entails.rfl) fun cap_2 buf_2 hlen_2 hcap_2 _ _ => ?_
  sym_steps to 0x6c; sym_branch hcbz_v2
  · rcases (cap_ofNat64_eq_zero_iff hcap_2).mp hcbz_v2 with rfl; simp only [ite_true]; sym_steps to 0x8c; sym_stack_free
    forget_hdr24 (rb0.x0 + 0x30#64); forget_u64 (rb0.x0 + 0x78#64), epoch
    merge_uninit rb0.x0, 48, 24; merge_uninit rb0.x0, 72, 48; merge_uninit rb0.x0, 120, 8; sym_ret
  · have hc_ne : cap_2 ≠ 0 := fun h0 => by subst h0; simp at hcbz_v2
    simp only [hc_ne, ite_false]; forget_pts buf_2, v2.length, rfl
    merge_uninit buf_2, v2.length, (cap_2 - v2.length); rw [show v2.length + (cap_2 - v2.length) = cap_2 by omega]
    sym_steps to 0x80; sym_stack_free; forget_hdr24 (rb0.x0 + 0x30#64); forget_u64 (rb0.x0 + 0x78#64), epoch
    merge_uninit rb0.x0, 48, 24; merge_uninit rb0.x0, 72, 48; merge_uninit rb0.x0, 120, 8
    sym_call (dealloc_no_refund_ok m buf_2 cap_2 physAvail slotsAvail deallocSN hdealloc)
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `pqrpb::unchunked::Ct1SentEkReceived` (`0x80 = 128` B). -/
theorem drop_glue_pb_unchunked_ct1_sent_ek_received_ok (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbUnchunkedCt1SentEkReceivedAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x80 (UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN)) :=
  dropGlue_of_fixed (drop_glue_pb_unchunked_5vec_fixed_ok m ptr u.es u.ek u.ct1 u.auth u.epoch physAvail slotsAvail deallocSN hpl hctx hdealloc)
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `pqrpb::unchunked::Ct1Sent` (`0x80 = 128` B). -/
theorem drop_glue_pb_unchunked_ct1_sent_ok (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (u : V1State.Unchunked.Ct1Sent) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbUnchunkedCt1SentEkReceivedAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x80 (UnchunkedCt1SentPBOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN)) :=
  dropGlue_of_fixed (drop_glue_pb_unchunked_5vec_fixed_ok m ptr u.hdr u.es u.ct1 u.auth u.epoch physAvail slotsAvail deallocSN hpl hctx hdealloc)
end Atoms

set_option hygiene false in
macro "step_opt_poly_enc_tail" totSN:term "," frameSz:num "," encPtr:term "," callArgPtr:term ","
    optEnc:term "," cmnOff:num "," callOff:num "," retOff:num : tactic =>
  `(tactic| (
    cases _henc : $optEnc with
    | none =>
      dsimp only [OptPolyEncoderPBOwn]; open_niche $encPtr, vecNoneNicheWord, 48
      sym_steps to $retOff; sym_stack_free; forget_niche $encPtr, vecNoneNicheWord, 56; sym_ret
    | some pb =>
      dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn]
      refine reaches_peek_protoPolyEncoder $encPtr (pbToProtoPolyEncoder pb)
        (by sep_frame; exact Entails.rfl) fun cap encRest hcap63 hrepack => ?_
      sym_steps to $cmnOff; sym_branch hcmn_e
      · exfalso; rw [ofNat64_add_k_ne_zero hcap63 (k := 1) (by decide) (by decide)] at hcmn_e; exact Bool.false_ne_true hcmn_e
      · sym_steps to $callOff; sym_stack_free; (try rw [show ($totSN - $frameSz) + $frameSz = $totSN by omega]); unpeek hrepack
        have _ha : $callArgPtr = $encPtr := by try rw [BitVec.add_assoc]; rfl
        sym_call (_ha ▸ drop_glue_proto_poly_encoder_fixed_ok m $encPtr
          (pbToProtoPolyEncoder pb) physAvail slotsAvail deallocSN hpl hctx hdealloc)))

end LibsignalBinary.Proofs.Spqr.ProtoDropPb
