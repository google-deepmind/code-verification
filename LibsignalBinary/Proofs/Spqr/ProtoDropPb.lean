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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropBase
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DropPb1Decomp
import GeneratedLean.VDec.SpqrV5DropPb2Decomp
import GeneratedLean.VDec.SpqrV5DropPbMsg1Decomp
import GeneratedLean.VDec.SpqrV5DropPbMsg2Decomp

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
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs Dfrac CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt emp_sepConj
  sepConj_assoc sepConj_mono_left pure_sepConj_intro_left sepExists_intro sepExists_sepConj_left
  bupd_frame_r ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero pure_intro assert_pure_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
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
    dsimp only [OptChainParamsPBOwn]; apply AtomSep.sepExists_elim; intro tail; apply AtomSep.pure_sepConj_elim_left; rintro ⟨_, htail⟩
    have heq : (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full tail) = ptsTo p .full (leBytes32 0#32 ++ tail) := by
      rw [ptsTo_append (by simp [htail])]; rfl
    rw [heq]; exact (by simp [htail] : (leBytes32 0#32 ++ tail).length = 12) ▸ ptsTo_uninit_of_full p _
  | some params =>
    dsimp only [OptChainParamsPBOwn]; apply AtomSep.pure_sepConj_elim_left; intro _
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

/-! ## 2. Shared Legacy `Vec<Vec<u8>>`, `Vec<u8>`, & `Authenticator` Macros (for downstream `ProtoDrop`/`ProtoDropInner`) -/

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

/-! ## 3. ProofLib V5 Helpers & Atom Proofs -/

local macro "prog_br" : tactic => `(tactic| dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map])

private theorem wpTerm_condBr_true_prog {onExit : ProcessOutcome → Prop}
    {P : ProofLib.Core.V5.MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {bid tb eb : ProofLib.V4.BlockId} {condVar : ProofLib.V4.VarId} {tArgs eArgs : List ProofLib.V4.VarId}
    {jump : ProofLib.V4.BlockId → List ProofLib.V4.Val → SepProp} {post tailPost : List ProofLib.V4.Val → SepProp}
    {env : List ProofLib.V4.Val} {Pre : SepProp}
    (hcond : (ProofLib.V4.envGet env condVar).asBool = true)
    (h : Pre ⊢ jump tb (ProofLib.V4.envGetList env tArgs)) :
    Pre ⊢ ProofLib.V4.wpTerm (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext bid jump post tailPost (.condBr condVar tb tArgs eb eArgs) env := by
  simp only [ProofLib.V4.wpTerm, hcond, ite_true,
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg (fun o _ => onExit o)).emitLeak_erased]
  change Pre ⊢ emp ∗ jump tb (ProofLib.V4.envGetList env tArgs)
  rw [emp_sepConj]; exact h

local macro "prog_br_true" : tactic =>
  `(tactic| (dsimp only [ProofLib.V4.wpOps]
             refine wpTerm_condBr_true_prog rfl ?_
             dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]))

section V5Common

open ProofLib.V4 (Val BlockId V4Block V4Fn AllocaId wpOps wpTerm wpBlockTerm CallConv CallConvId SymId)
open ProofLib.V4.Tactics (wpBlockTerm_enter_erased)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg Arm64Loc aapcs64CallConv callConvToCallSig?
  arm64V4Arch Arm64AtomCalleeDesc)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidFn progArch wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ProgLinked_empty arm64ProgLinked_add arm64NoTpidr_to_with
  abiCallOk_of_wpProgCall_gpr wpProgOps_call_ext_gpr0_bupd wpProgOps_call_ext_gpr0
  wpProgTerm_tailCall_ext_gpr0_bupd wpProgTerm_tailCall_ext_gpr0)
open AtomSep.ObjLink (CodeAtom)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)

private theorem ofNat64_ne_zero_beq {n : Nat} (hne : n ≠ 0) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  exact hne ht

private theorem bv64_shl_nat {n k : Nat} (h : n * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; nlinarith : n < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

private theorem bv64_mul24 {cap : Nat} (h : cap * 24 < 2 ^ 63) :
    (BitVec.ofNat 64 cap + BitVec.ofNat 64 cap <<< 1) <<< 3 = BitVec.ofNat 64 (cap * 24) := by
  have h1 : BitVec.ofNat 64 cap <<< 1 = BitVec.ofNat 64 (cap * 2) :=
    bv64_shl_nat (k := 1) (by omega)
  have h3 : BitVec.ofNat 64 cap + BitVec.ofNat 64 (cap * 2) = BitVec.ofNat 64 (cap * 3) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1, h3]
  have h24 : BitVec.ofNat 64 (cap * 3) <<< 3 = BitVec.ofNat 64 (cap * 3 * 2 ^ 3) :=
    bv64_shl_nat (n := cap * 3) (k := 3) (by omega)
  rw [h24]; congr 1; omega

private theorem bv64_mul112 {cap : Nat} (h : cap * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4) = BitVec.ofNat 64 (cap * 112) := by
  have h128 : BitVec.ofNat 64 cap <<< 7 = BitVec.ofNat 64 (cap * 128) :=
    bv64_shl_nat (k := 7) (by omega)
  have h16 : BitVec.ofNat 64 cap <<< 4 = BitVec.ofNat 64 (cap * 16) :=
    bv64_shl_nat (k := 4) (by omega)
  rw [h128, h16]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : cap * 16 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : cap * 128 < 2 ^ 64)]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cap * 128 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cap * 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cap * 112 < 2 ^ 64)]; omega

private theorem bupd_merge_uninit (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ((|==> ptsToUninit addr m) ∗ (|==> ptsToUninit (addr + BitVec.ofNat 64 m) n)) ⊢
      |==> ptsToUninit addr (m + n) := by
  refine Entails.trans (AtomSep.bupd_pair Entails.rfl Entails.rfl) (AtomSep.bupd_mono ?_)
  rw [ptsToUninit_add h]; exact Entails.rfl

private theorem bupd_uninit_u64 (p w : BitVec 64) : ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 :=
  (by simp : (leBytes64 w).length = 8) ▸ ptsTo_uninit_of_full p (leBytes64 w)

private theorem bupd_uninit_u32 (p : BitVec 64) (w : BitVec 32) : ptsToU32 p .full w ⊢ |==> ptsToUninit p 4 :=
  (by simp : (leBytes32 w).length = 4) ▸ ptsTo_uninit_of_full p (leBytes32 w)

private theorem bupd_uninit_vec_hdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  have h12 : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ⊢ |==> ptsToUninit p 16 :=
    Entails.trans (AtomSep.sepConj_mono (bupd_uninit_u64 p w0) (bupd_uninit_u64 (p + 8#64) w1))
      (bupd_merge_uninit p 8 8 (by decide))
  rw [← sepConj_assoc]
  exact Entails.trans (AtomSep.sepConj_mono h12 (bupd_uninit_u64 (p + 16#64) w2))
    (bupd_merge_uninit p 16 8 (by decide))

private theorem bupd_uninit_vec_buf (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  have hm := bupd_merge_uninit ptr bs.length (cap - bs.length) (by omega)
  rw [show bs.length + (cap - bs.length) = cap by omega] at hm
  exact Entails.trans (AtomSep.sepConj_mono (ptsTo_uninit_of_full ptr bs) (AtomSep.bupd_intro _)) hm

private theorem bupd_uninit_niche (p w : BitVec 64) (sz : Nat) {tail : List (BitVec 8)}
    (htail : tail.length + 8 = sz) (hbnd : sz ≤ 2 ^ 64 := by decide) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p sz := by
  have h1 := bupd_uninit_u64 p w
  have h2 : ptsTo (p + 8#64) .full tail ⊢ |==> ptsToUninit (p + 8#64) (sz - 8) :=
    (by omega : tail.length = sz - 8) ▸ ptsTo_uninit_of_full (p + 8#64) tail
  have h3 := Entails.trans (AtomSep.sepConj_mono h1 h2) (bupd_merge_uninit p 8 (sz - 8) (by omega))
  rwa [show 8 + (sz - 8) = sz by omega] at h3

private theorem bupd_uninit_dir_shell (p : BitVec 64) (ctr : BitVec 32) {pad : List (BitVec 8)}
    (hpad : pad.length = 4) :
    ((|==> ptsToUninit p 24) ∗ (|==> ptsToUninit (p + 0x18#64) 24) ∗
      ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) ⊢
      |==> ptsToUninit p 56 := by
  have h48 := bupd_merge_uninit p 24 24 (by decide)
  have h8 : (ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) ⊢
      |==> ptsToUninit (p + 48#64) 8 := by
    have h4a : ptsToU32 (p + 0x30#64) .full ctr ⊢ |==> ptsToUninit (p + 48#64) 4 := bupd_uninit_u32 _ ctr
    have h4b : ptsTo (p + 0x34#64) .full pad ⊢ |==> ptsToUninit ((p + 48#64) + 4#64) 4 := by
      rw [show (p + 48#64) + 4#64 = p + 0x34#64 from addr_add_nat_add p 48 4]
      exact hpad ▸ ptsTo_uninit_of_full (p + 0x34#64) pad
    exact Entails.trans (AtomSep.sepConj_mono h4a h4b) (bupd_merge_uninit (p + 48#64) 4 4 (by decide))
  rw [← sepConj_assoc]
  exact Entails.trans (AtomSep.sepConj_mono h48 h8) (bupd_merge_uninit p 48 8 (by decide))

private theorem bupd_uninit_chainPb_shell (ptr w0 w1 w2 w3 w4 w5 ep0 ep1 : BitVec 64)
    (optParams : Option ChainParamsPB) (dir : BitVec 32) :
    (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 0x10#64) .full w2 ∗
      ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x18#64 + 8#64) .full w4 ∗
      ptsToU64 (ptr + 0x18#64 + 16#64) .full w5 ∗ ptsToU64 (ptr + 0x30#64) .full ep0 ∗
      ptsToU64 (ptr + 0x38#64) .full ep1 ∗ OptChainParamsPBOwn (ptr + 0x40#64) .full optParams ∗
      ptsToU32 (ptr + 0x4c#64) .full dir) ⊢ |==> ptsToUninit ptr 80 := by
  have h48 : ((ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 0x10#64) .full w2) ∗
      (ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x18#64 + 8#64) .full w4 ∗
        ptsToU64 (ptr + 0x18#64 + 16#64) .full w5)) ⊢ |==> ptsToUninit ptr 48 :=
    Entails.trans (AtomSep.sepConj_mono (bupd_uninit_vec_hdr24 ptr w0 w1 w2) (bupd_uninit_vec_hdr24 (ptr + 0x18#64) w3 w4 w5))
      (bupd_merge_uninit ptr 24 24 (by decide))
  have h56 : ((|==> ptsToUninit ptr 48) ∗ ptsToU64 (ptr + 0x30#64) .full ep0) ⊢ |==> ptsToUninit ptr 56 :=
    Entails.trans (AtomSep.sepConj_mono Entails.rfl (bupd_uninit_u64 _ ep0)) (bupd_merge_uninit ptr 48 8 (by decide))
  have h64 : ((|==> ptsToUninit ptr 56) ∗ ptsToU64 (ptr + 0x38#64) .full ep1) ⊢ |==> ptsToUninit ptr 64 :=
    Entails.trans (AtomSep.sepConj_mono Entails.rfl (bupd_uninit_u64 _ ep1)) (bupd_merge_uninit ptr 56 8 (by decide))
  have h76 : ((|==> ptsToUninit ptr 64) ∗ OptChainParamsPBOwn (ptr + 0x40#64) .full optParams) ⊢
      |==> ptsToUninit ptr 76 :=
    Entails.trans (AtomSep.sepConj_mono Entails.rfl (uninit_of_optChainParamsPb _ optParams))
      (bupd_merge_uninit ptr 64 12 (by decide))
  have h80 : ((|==> ptsToUninit ptr 76) ∗ ptsToU32 (ptr + 0x4c#64) .full dir) ⊢ |==> ptsToUninit ptr 80 :=
    Entails.trans (AtomSep.sepConj_mono Entails.rfl (bupd_uninit_u32 _ dir)) (bupd_merge_uninit ptr 76 4 (by decide))
  have hperm : (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 0x10#64) .full w2 ∗
      ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x18#64 + 8#64) .full w4 ∗
      ptsToU64 (ptr + 0x18#64 + 16#64) .full w5 ∗ ptsToU64 (ptr + 0x30#64) .full ep0 ∗
      ptsToU64 (ptr + 0x38#64) .full ep1 ∗ OptChainParamsPBOwn (ptr + 0x40#64) .full optParams ∗
      ptsToU32 (ptr + 0x4c#64) .full dir) ⊢
      ((((((ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 0x10#64) .full w2) ∗
        (ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x18#64 + 8#64) .full w4 ∗
          ptsToU64 (ptr + 0x18#64 + 16#64) .full w5)) ∗
        ptsToU64 (ptr + 0x30#64) .full ep0) ∗ ptsToU64 (ptr + 0x38#64) .full ep1) ∗
        OptChainParamsPBOwn (ptr + 0x40#64) .full optParams) ∗ ptsToU32 (ptr + 0x4c#64) .full dir) := by sep_perm
  refine Entails.trans hperm ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _
    (AtomSep.sepConj_mono_left _ h48)))) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ h56))) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ h64)) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ h76) h80

private theorem bupd_uninit_5vec_shell (ptr ep : BitVec 64) :
    ((|==> ptsToUninit ptr 24) ∗ (|==> ptsToUninit (ptr + 0x18#64) 24) ∗
      (|==> ptsToUninit (ptr + 0x30#64) 24) ∗ (|==> ptsToUninit (ptr + 0x48#64) 48) ∗
      ptsToU64 (ptr + 0x78#64) .full ep) ⊢ |==> ptsToUninit ptr 128 := by
  have hperm : ((|==> ptsToUninit ptr 24) ∗ (|==> ptsToUninit (ptr + 0x18#64) 24) ∗
      (|==> ptsToUninit (ptr + 0x30#64) 24) ∗ (|==> ptsToUninit (ptr + 0x48#64) 48) ∗
      ptsToU64 (ptr + 0x78#64) .full ep) ⊢
      (((((|==> ptsToUninit ptr 24) ∗ (|==> ptsToUninit (ptr + 0x18#64) 24)) ∗
        (|==> ptsToUninit (ptr + 0x30#64) 24)) ∗ (|==> ptsToUninit (ptr + 0x48#64) 48)) ∗
        ptsToU64 (ptr + 0x78#64) .full ep) := by sep_perm
  refine Entails.trans hperm ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _
    (AtomSep.sepConj_mono_left _ (bupd_merge_uninit ptr 24 24 (by decide))))) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _
    (bupd_merge_uninit ptr 48 24 (by decide)))) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ (bupd_merge_uninit ptr 72 48 (by decide))) ?_
  exact Entails.trans (AtomSep.sepConj_mono Entails.rfl (bupd_uninit_u64 _ ep))
    (bupd_merge_uninit ptr 120 8 (by decide))

private theorem bupd_finish_ret {P Q R : SepProp}
    (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  AtomSep.bupd_pair h (AtomSep.bupd_intro R)

private theorem bupd_finish_ret_perm {P Q1 Q2 R : SepProp}
    (hperm : P ⊢ Q1 ∗ R) (h : Q1 ⊢ |==> Q2) : P ⊢ |==> (Q2 ∗ R) :=
  Entails.trans hperm (AtomSep.bupd_pair h (AtomSep.bupd_intro R))

private theorem entails_apply_left {P A B R Q : SepProp}
    (hperm : P ⊢ A ∗ R) (hab : A ⊢ B) (hk : (B ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (Entails.trans (AtomSep.sepConj_mono_left R hab) hk)

private def freeAnyNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗ block rb.x0 rb.x1.toNat ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

private theorem dealloc_any_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hdealloc : DeallocOk pl ctx m freeStackNeed) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeAnyNoRefundSpec m.Heap m.Block physAvail slotsAvail freeStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeAnyNoRefundSpec]
  have h1 := dealloc_no_refund_ok m rb0.x0 rb0.x1.toNat physAvail slotsAvail freeStackNeed hdealloc
  have h2 := h1 rb0 freeStackNeed hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ h2)
  · refine Entails.trans (Q := ⌜rb0.x0 ≠ 0#64⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp freeStackNeed ∗
        ptsToUninit rb0.x0 rb0.x1.toNat ∗ m.Block rb0.x0 rb0.x1.toNat ∗ m.Heap physAvail slotsAvail)) (by sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun hnz => ?_
    dsimp only [ProtoDropBase.freeBlockNoRefundSpec]
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.pure_sepConj_intro_left ⟨rfl, hnz⟩ Entails.rfl)))
  · intro pc; dsimp only [ProtoDropBase.freeBlockNoRefundSpec]; exact Entails.rfl

private def deallocPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [p, sz, _] => ⌜p ≠ 0#64⌝ ∗ ptsToUninit p sz.toNat ∗ block p sz.toNat ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def deallocPost (heap : Nat → Nat → SepProp) (physAvail slotsAvail : Nat)
    (_ _ : List (BitVec 64)) : SepProp :=
  heap physAvail slotsAvail

private theorem bupd_deallocPre_of_vec_buf (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (bufPtr w2 : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hne : bufPtr ≠ 0#64) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      block bufPtr cap ∗ heap physAvail slotsAvail) ⊢
      |==> deallocPre heap block physAvail slotsAvail [bufPtr, BitVec.ofNat 64 cap, w2] := by
  dsimp only [deallocPre]
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  rw [htn, ← sepConj_assoc]
  refine Entails.trans (AtomSep.bupd_pair (bupd_uninit_vec_buf bufPtr bs cap hle (by omega))
    (AtomSep.bupd_intro (block bufPtr cap ∗ heap physAvail slotsAvail))) (AtomSep.bupd_mono ?_)
  exact AtomSep.pure_sepConj_intro_left hne (by sep_perm)

private theorem bupd_deallocPre_of_bupd_uninit (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (bufPtr w2 : BitVec 64) (sz : Nat)
    (hne : bufPtr ≠ 0#64) (hsz : sz < 2 ^ 64) :
    ((|==> ptsToUninit bufPtr sz) ∗ block bufPtr sz ∗ heap physAvail slotsAvail) ⊢
      |==> deallocPre heap block physAvail slotsAvail [bufPtr, BitVec.ofNat 64 sz, w2] := by
  dsimp only [deallocPre]
  have htn : (BitVec.ofNat 64 sz).toNat = sz := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
  rw [htn]
  refine Entails.trans (AtomSep.bupd_pair Entails.rfl (AtomSep.bupd_intro _)) (AtomSep.bupd_mono ?_)
  exact AtomSep.pure_sepConj_intro_left hne (by sep_perm)

private theorem atomVeneers_of_list {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (hno : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt atom.id r.offset = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs hno)

private theorem entails_open_byteVec {P Frame Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ SpqrByteVecOwn block p .full bs ∗ Frame)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64), bs.length ≤ cap → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) ∗ Frame) ⊢ Q) :
    P ⊢ Q := by
  refine Entails.trans hperm ?_; dsimp only [SpqrByteVecOwn]; rw [sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun cap => ?_; rw [sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun bufPtr => ?_; rw [sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hle, hc63, hbnz, hbnd⟩ => ?_
  simp only [↓reduceIte]; exact Entails.trans (by sep_perm) (hk cap bufPtr hle hc63 hbnz hbnd)

private theorem entails_open_nestedVec {P Frame Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (vecs : List (List (BitVec 8)))
    (hperm : P ⊢ SpqrNestedByteVecOwn block p .full vecs ∗ Frame)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64), vecs.length ≤ cap → cap * 24 < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 8 = 0 → bufPtr.toNat + cap * 24 ≤ 2 ^ 64 →
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗ (if cap = 0 then emp else
          SpqrByteVecSliceOwn block bufPtr .full vecs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24))
            ((cap - vecs.length) * 24) ∗ block bufPtr (cap * 24))) ∗ Frame) ⊢ Q) :
    P ⊢ Q := by
  refine Entails.trans hperm ?_; dsimp only [SpqrNestedByteVecOwn]; rw [sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun cap => ?_; rw [sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun bufPtr => ?_; rw [sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hle, hc24, hbnz, hal, hbnd⟩ => ?_
  simp only [↓reduceIte]; exact Entails.trans (by sep_perm) (hk cap bufPtr hle hc24 hbnz hal hbnd)

private theorem entails_open_niche {P Frame Q : SepProp} (p w : BitVec 64) {φ : Prop} (tlen : Nat)
    (hperm : P ⊢ (∃ₛ tail, ⌜φ ∧ tail.length = tlen⌝ ∗ ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ∗ Frame)
    (hk : ∀ tail : List (BitVec 8), tail.length = tlen →
      ((ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hperm ?_; rw [sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun tail => ?_; rw [sepConj_assoc]
  exact AtomSep.pure_sepConj_elim_left fun ⟨_, ht⟩ => Entails.trans (by sep_perm) (hk tail ht)

/-! ### 3a. `&mut [pqrpb::chain::Epoch]` (`spqrDropPb2`) -/

section SliceEpochPb
open GeneratedLean.VDec.SpqrV5DropPb2Decomp (spqrDropPb2_ccTable spqrDropPb2_l2 spqrDropPb2_hints)

private def dropSliceExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (fun s => if s = 0 then pl.symAddr rustDeallocSym else pl.atomAddr dropGlueSliceEpochPbAtom.id)
    spqrDropPb2_ccTable).withCall 0 1 (mkV4GprSpec 1 3 0 (deallocPre m.Heap m.Block physAvail slotsAvail)
      (deallocPost m.Heap physAvail slotsAvail))

private def dropSliceProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := spqrDropPb2_l2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout spqrDropPb2_hints.frameSize spqrDropPb2_hints.chunks }

private abbrev dropSliceBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : BlockId → List Val → SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased dropSliceProg (dropSliceExt m physAvail slotsAvail) cfg (fun o _ => onExit o))
    .erased (dropSliceExt m physAvail slotsAvail) cfg spqrDropPb2_l2 ab post post (fun o _ => onExit o)

private theorem dropSlice_send_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (remW elemPtr : BitVec 64) (optDir : Option CryptoVerification.LibsignalSpqrV1.EpochDirectionPB) (R : SepProp)
    (hNext : ((|==> ptsToUninit elemPtr 56) ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post 8 [.int .w64 remW, .int .w64 (elemPtr + 0x38#64)]) :
    (OptEpochDirectionPBOwn m.Block elemPtr .full optDir ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post 3 [.int .w64 remW, .int .w64 (elemPtr + 0x38#64)] := by
  cases optDir with
  | none =>
    dsimp only [OptEpochDirectionPBOwn]
    refine entails_open_niche elemPtr vecNoneNicheWord 48 (by sep_frame; exact Entails.rfl) fun tail htail => ?_
    prog_enter; prog_steps_block; prog_branch_true
    refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_niche elemPtr vecNoneNicheWord 56 (by omega)) ?_
    exact Entails.trans (by sep_perm) hNext
  | some pb =>
    dsimp only [OptEpochDirectionPBOwn, EpochDirectionPBOwn]
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pad => ?_
    rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    refine entails_open_byteVec elemPtr pb.next (by sep_frame; exact Entails.rfl) fun cap_nx buf_nx hle_nx hcap_nx hbnz_nx _ => ?_
    have hprev : ∀ R2 : SepProp,
        ((|==> ptsToUninit (elemPtr + 0x18#64) 24) ∗ m.Heap physAvail slotsAvail ∗ R2) ⊢
          dropSliceBlk m physAvail slotsAvail cfg ab post 8 [.int .w64 remW, .int .w64 (elemPtr + 0x38#64)] →
        (SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full pb.prev ∗ m.Heap physAvail slotsAvail ∗ R2) ⊢
          dropSliceBlk m physAvail slotsAvail cfg ab post 6 [.int .w64 remW, .int .w64 (elemPtr + 0x38#64)] := by
      intro R2 hK2
      refine entails_open_byteVec (elemPtr + 0x18#64) pb.prev (by sep_frame; exact Entails.rfl) fun cap_pr buf_pr hle_pr hcap_pr hbnz_pr _ => ?_
      prog_enter; prog_steps_block
      by_cases hcpr : cap_pr = 0
      · subst hcpr; simp only [ite_true]; prog_branch_true
        refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (elemPtr + 0x18#64) _ _ _) ?_
        exact Entails.trans (by sep_perm) hK2
      · simp only [hcpr, ite_false]
        prog_branch_false by exact ofNat64_ne_zero_beq hcpr (by omega)
        prog_enter; prog_pure_n 2
        rw [show elemPtr + 32#64 = elemPtr + 0x18#64 + 8#64 by bv_omega]; prog_steps_block
        refine wpProgOps_call_ext_gpr0_bupd (P := dropSliceProg) (ext := dropSliceExt m physAvail slotsAvail)
          (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
          (F := ptsToU64 (elemPtr + 0x18#64) .full (BitVec.ofNat 64 cap_pr) ∗
                ptsToU64 (elemPtr + 0x18#64 + 8#64) .full buf_pr ∗
                ptsToU64 (elemPtr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 pb.prev.length) ∗ R2)
          (xs := [buf_pr, BitVec.ofNat 64 cap_pr, 1#64])
          rfl (by simp [dropSliceExt]) rfl rfl ?_ ?_
        · exact bupd_finish_ret_perm (by sep_perm)
            (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf_pr 1#64 pb.prev cap_pr hbnz_pr hle_pr (by omega))
        · dsimp only [deallocPost]; prog_br
          refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (elemPtr + 0x18#64) _ _ _) ?_
          exact Entails.trans (by sep_perm) hK2
    have hafter_nx : ((|==> ptsToUninit elemPtr 24) ∗ SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full pb.prev ∗
        ptsToU32 (elemPtr + 0x30#64) .full pb.ctr ∗ ptsTo (elemPtr + 0x34#64) .full pad ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
        dropSliceBlk m physAvail slotsAvail cfg ab post 6 [.int .w64 remW, .int .w64 (elemPtr + 0x38#64)] := by
      refine Entails.trans (by sep_perm) (hprev _ ?_)
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_dir_shell elemPtr pb.ctr hpad) ?_
      exact Entails.trans (by sep_perm) hNext
    prog_enter; prog_steps_block
    prog_branch_false by exact ofNat64_add_k_ne_zero hcap_nx (k := 1) (by decide) (by decide)
    prog_enter; prog_steps_block
    by_cases hcnx : cap_nx = 0
    · subst hcnx; simp only [ite_true]; prog_branch_true
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 elemPtr _ _ _) ?_
      exact Entails.trans (by sep_perm) hafter_nx
    · simp only [hcnx, ite_false]
      prog_branch_false by exact ofNat64_ne_zero_beq hcnx (by omega)
      prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (P := dropSliceProg) (ext := dropSliceExt m physAvail slotsAvail)
        (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
        (F := ptsToU64 elemPtr .full (BitVec.ofNat 64 cap_nx) ∗
              ptsToU64 (elemPtr + 8#64) .full buf_nx ∗
              ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 pb.next.length) ∗
              SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full pb.prev ∗
              ptsToU32 (elemPtr + 0x30#64) .full pb.ctr ∗ ptsTo (elemPtr + 0x34#64) .full pad ∗ R)
        (xs := [buf_nx, BitVec.ofNat 64 cap_nx, 1#64])
        rfl (by simp [dropSliceExt]) rfl rfl ?_ ?_
      · exact bupd_finish_ret_perm (by sep_perm)
          (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf_nx 1#64 pb.next cap_nx hbnz_nx hle_nx (by omega))
      · dsimp only [deallocPost]; prog_br
        refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 elemPtr _ _ _) ?_
        exact Entails.trans (by sep_perm) hafter_nx

private theorem dropSlice_recv_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (remW dirPtr : BitVec 64) (optDir : Option CryptoVerification.LibsignalSpqrV1.EpochDirectionPB) (R : SepProp)
    (hNext : ((|==> ptsToUninit dirPtr 56) ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post 2 [.int .w64 remW, .int .w64 dirPtr]) :
    (OptEpochDirectionPBOwn m.Block dirPtr .full optDir ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post 8 [.int .w64 remW, .int .w64 dirPtr] := by
  cases optDir with
  | none =>
    dsimp only [OptEpochDirectionPBOwn]
    refine entails_open_niche dirPtr vecNoneNicheWord 48 (by sep_frame; exact Entails.rfl) fun tail htail => ?_
    prog_enter; prog_steps_block; prog_branch_true
    refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_niche dirPtr vecNoneNicheWord 56 (by omega)) ?_
    exact Entails.trans (by sep_perm) hNext
  | some pb =>
    dsimp only [OptEpochDirectionPBOwn, EpochDirectionPBOwn]
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pad => ?_
    rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    refine entails_open_byteVec dirPtr pb.next (by sep_frame; exact Entails.rfl) fun cap_nx buf_nx hle_nx hcap_nx hbnz_nx _ => ?_
    have hprev : ∀ R2 : SepProp,
        ((|==> ptsToUninit (dirPtr + 0x18#64) 24) ∗ m.Heap physAvail slotsAvail ∗ R2) ⊢
          dropSliceBlk m physAvail slotsAvail cfg ab post 2 [.int .w64 remW, .int .w64 dirPtr] →
        (SpqrByteVecOwn m.Block (dirPtr + 0x18#64) .full pb.prev ∗ m.Heap physAvail slotsAvail ∗ R2) ⊢
          dropSliceBlk m physAvail slotsAvail cfg ab post 11 [.int .w64 remW, .int .w64 dirPtr] := by
      intro R2 hK2
      refine entails_open_byteVec (dirPtr + 0x18#64) pb.prev (by sep_frame; exact Entails.rfl) fun cap_pr buf_pr hle_pr hcap_pr hbnz_pr _ => ?_
      prog_enter; prog_steps_block
      by_cases hcpr : cap_pr = 0
      · subst hcpr; simp only [ite_true]; prog_branch_true
        refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (dirPtr + 0x18#64) _ _ _) ?_
        exact Entails.trans (by sep_perm) hK2
      · simp only [hcpr, ite_false]
        prog_branch_false by exact ofNat64_ne_zero_beq hcpr (by omega)
        prog_enter; prog_pure_n 2
        rw [show dirPtr + 32#64 = dirPtr + 0x18#64 + 8#64 by bv_omega]; prog_steps_block
        refine wpProgOps_call_ext_gpr0_bupd (P := dropSliceProg) (ext := dropSliceExt m physAvail slotsAvail)
          (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
          (F := ptsToU64 (dirPtr + 0x18#64) .full (BitVec.ofNat 64 cap_pr) ∗
                ptsToU64 (dirPtr + 0x18#64 + 8#64) .full buf_pr ∗
                ptsToU64 (dirPtr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 pb.prev.length) ∗ R2)
          (xs := [buf_pr, BitVec.ofNat 64 cap_pr, 1#64])
          rfl (by simp [dropSliceExt]) rfl rfl ?_ ?_
        · exact bupd_finish_ret_perm (by sep_perm)
            (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf_pr 1#64 pb.prev cap_pr hbnz_pr hle_pr (by omega))
        · dsimp only [deallocPost]; prog_br
          refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (dirPtr + 0x18#64) _ _ _) ?_
          exact Entails.trans (by sep_perm) hK2
    have hafter_nx : ((|==> ptsToUninit dirPtr 24) ∗ SpqrByteVecOwn m.Block (dirPtr + 0x18#64) .full pb.prev ∗
        ptsToU32 (dirPtr + 0x30#64) .full pb.ctr ∗ ptsTo (dirPtr + 0x34#64) .full pad ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
        dropSliceBlk m physAvail slotsAvail cfg ab post 11 [.int .w64 remW, .int .w64 dirPtr] := by
      refine Entails.trans (by sep_perm) (hprev _ ?_)
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_dir_shell dirPtr pb.ctr hpad) ?_
      exact Entails.trans (by sep_perm) hNext
    prog_enter; prog_steps_block
    prog_branch_false by exact ofNat64_add_k_ne_zero hcap_nx (k := 1) (by decide) (by decide)
    prog_enter; prog_steps_block
    by_cases hcnx : cap_nx = 0
    · subst hcnx; simp only [ite_true]; prog_branch_true
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 dirPtr _ _ _) ?_
      exact Entails.trans (by sep_perm) hafter_nx
    · simp only [hcnx, ite_false]
      prog_branch_false by exact ofNat64_ne_zero_beq hcnx (by omega)
      prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (P := dropSliceProg) (ext := dropSliceExt m physAvail slotsAvail)
        (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
        (F := ptsToU64 dirPtr .full (BitVec.ofNat 64 cap_nx) ∗
              ptsToU64 (dirPtr + 8#64) .full buf_nx ∗
              ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 pb.next.length) ∗
              SpqrByteVecOwn m.Block (dirPtr + 0x18#64) .full pb.prev ∗
              ptsToU32 (dirPtr + 0x30#64) .full pb.ctr ∗ ptsTo (dirPtr + 0x34#64) .full pad ∗ R)
        (xs := [buf_nx, BitVec.ofNat 64 cap_nx, 1#64])
        rfl (by simp [dropSliceExt]) rfl rfl ?_ ?_
      · exact bupd_finish_ret_perm (by sep_perm)
          (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf_nx 1#64 pb.next cap_nx hbnz_nx hle_nx (by omega))
      · dsimp only [deallocPost]; prog_br
        refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 dirPtr _ _ _) ?_
        exact Entails.trans (by sep_perm) hafter_nx

private theorem dropSlice_loop_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    ∀ (e : ChainEpochPB) (rest : List ChainEpochPB) (elemPtr : BitVec 64) (R : SepProp),
      (e :: rest).length < 2 ^ 63 → elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      (((|==> ptsToUninit elemPtr ((e :: rest).length * 112)) ∗ m.Heap physAvail slotsAvail ∗ R) ⊢ post []) →
      (ChainEpochPBOwn m.Block elemPtr .full e ∗ ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
        dropSliceBlk m physAvail slotsAvail cfg ab post 3
          [.int .w64 (BitVec.ofNat 64 (e :: rest).length), .int .w64 (elemPtr + 0x38#64)]
  | e, rest, elemPtr, R, hlen, hbnd, hPost => by
    dsimp only [ChainEpochPBOwn]
    rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (by sep_perm)
      (dropSlice_send_wp m physAvail slotsAvail cfg ab post (BitVec.ofNat 64 (e :: rest).length) elemPtr e.send _ ?_)
    refine Entails.trans (by sep_perm)
      (dropSlice_recv_wp m physAvail slotsAvail cfg ab post (BitVec.ofNat 64 (e :: rest).length) (elemPtr + 0x38#64) e.recv _ ?_)
    refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_merge_uninit elemPtr 56 56 (by decide)) ?_
    cases rest with
    | nil =>
      prog_enter; prog_steps_block; prog_enter; prog_steps_block
      simp only [ChainEpochPBSliceOwn, emp_sepConj]
      exact Entails.trans (by sep_perm) hPost
    | cons e2 rest2 =>
      prog_enter; prog_steps_block
      have hne1 : (BitVec.ofNat 64 (e :: e2 :: rest2).length == 1#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        have := (ofNat64_eq_one_iff (by omega)).mp (beq_iff_eq.mpr h)
        simp only [List.length_cons] at this; omega
      prog_branch_false by exact hne1
      rw [ofNat64_sub_one (n := (e :: e2 :: rest2).length) (by simp) (by omega),
          show (e :: e2 :: rest2).length - 1 = (e2 :: rest2).length by simp,
          show elemPtr + 168#64 = (elemPtr + 0x70#64) + 0x38#64 by bv_omega]
      dsimp only [ChainEpochPBSliceOwn]
      refine Entails.trans (by sep_perm)
        (dropSlice_loop_wp m physAvail slotsAvail cfg ab post e2 rest2 (elemPtr + 0x70#64)
          ((|==> ptsToUninit elemPtr 112) ∗ R)
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (add_ofNat_bound (a := 112) (b := (e2 :: rest2).length * 112)
            (by simp only [List.length_cons] at hbnd ⊢; omega)) ?_)
      have hm : ((|==> ptsToUninit elemPtr 112) ∗ (|==> ptsToUninit (elemPtr + 0x70#64) ((e2 :: rest2).length * 112))) ⊢
          |==> ptsToUninit elemPtr ((e :: e2 :: rest2).length * 112) := by
        have h' := bupd_merge_uninit elemPtr 112 ((e2 :: rest2).length * 112)
          (by simp only [List.length_cons] at hbnd ⊢; omega)
        rwa [show 112 + (e2 :: rest2).length * 112 = (e :: e2 :: rest2).length * 112 by
          simp only [List.length_cons]; omega] at h'
      refine entails_apply_left (by sep_frame; exact Entails.rfl) hm ?_
      exact Entails.trans (by sep_perm) hPost

end SliceEpochPb

/-! ### 3b. `Option<pqrpb::Chain>` (`spqrDropPb1`) -/

section OptChainPb
open GeneratedLean.VDec.SpqrV5DropPb1Decomp (spqrDropPb1_ccTable spqrDropPb1_l2 spqrDropPb1_hints)

private def dropSliceAnySpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ∃ₛ es : List ChainEpochPB,
      ⌜rb.x1 = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧ rb.x0.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
      ChainEpochPBSliceOwn block rb.x0 .full es ∗ heap physAvail slotsAvail
  post := fun rb _ => ptsToUninit rb.x0 (rb.x1.toNat * 112) ∗ heap physAvail slotsAvail

private def dropSliceAnyPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [basePtr, lenW] =>
    ∃ₛ es : List ChainEpochPB,
      ⌜lenW = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
      ChainEpochPBSliceOwn block basePtr .full es ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def dropSliceAnyPost (heap : Nat → Nat → SepProp) (physAvail slotsAvail : Nat)
    (xs _ : List (BitVec 64)) : SepProp :=
  match xs with
  | [basePtr, lenW] => ptsToUninit basePtr (lenW.toNat * 112) ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def dropOptChainExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty
    (fun s => if s = 0 then pl.atomAddr dropGlueSliceEpochPbAtom.id
              else if s = 1 then pl.symAddr rustDeallocSym
              else pl.atomAddr dropGlueOptChainPbAtom.id)
    spqrDropPb1_ccTable).withCall 0 1
      (mkV4GprSpec 1 2 0 (dropSliceAnyPre m.Heap m.Block physAvail slotsAvail)
        (dropSliceAnyPost m.Heap physAvail slotsAvail))).withCall 1 2
      (mkV4GprSpec 2 3 0 (deallocPre m.Heap m.Block physAvail slotsAvail)
        (deallocPost m.Heap physAvail slotsAvail))

private def dropOptChainProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := spqrDropPb1_l2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout spqrDropPb1_hints.frameSize spqrDropPb1_hints.chunks }

private abbrev dropOptChainBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : BlockId → List Val → SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased dropOptChainProg (dropOptChainExt m physAvail slotsAvail) cfg (fun o _ => onExit o))
    .erased (dropOptChainExt m physAvail slotsAvail) cfg spqrDropPb1_l2 ab post post (fun o _ => onExit o)

private theorem dropOptChain_nextRoot_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (ptr w0 w1 w2 : BitVec 64) (pb : ChainPB) (R : SepProp)
    (hPost : (|==> (ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail ∗ R)) ⊢ post []) :
    (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 0x10#64) .full w2 ∗
      SpqrByteVecOwn m.Block (ptr + 0x18#64) .full pb.nextRoot ∗
      ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
      OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ ptsToU32 (ptr + 0x4c#64) .full pb.direction ∗
      m.Heap physAvail slotsAvail ∗ R) ⊢
      dropOptChainBlk m physAvail slotsAvail cfg ab post 3 [.int .w64 ptr] := by
  refine entails_open_byteVec (ptr + 0x18#64) pb.nextRoot (by sep_frame; exact Entails.rfl) fun cap_nr buf_nr hle_nr hcap_nr hbnz_nr _ => ?_
  prog_enter; prog_steps_block
  by_cases hcnr : cap_nr = 0
  · subst hcnr; simp only [ite_true]; prog_branch_true
    prog_enter; prog_steps_block
    exact Entails.trans (bupd_finish_ret_perm (by sep_perm)
      (bupd_uninit_chainPb_shell ptr w0 w1 w2 0#64 buf_nr (BitVec.ofNat 64 pb.nextRoot.length)
        pb.currentEpoch pb.sendEpoch pb.params pb.direction)) hPost
  · simp only [hcnr, ite_false]
    prog_branch_false by exact ofNat64_ne_zero_beq hcnr (by omega)
    prog_enter; prog_pure_n 2
    rw [show ptr + 32#64 = ptr + 0x18#64 + 8#64 by bv_omega]; prog_steps_block
    refine wpProgTerm_tailCall_ext_gpr0_bupd (P := dropOptChainProg) (ext := dropOptChainExt m physAvail slotsAvail)
      (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
      (F := ptsToUninit ptr 80 ∗ R)
      (xs := [buf_nr, BitVec.ofNat 64 cap_nr, 1#64])
      rfl (by simp [dropOptChainExt]) rfl rfl ?_ ?_
    · refine Entails.trans (Q := (ptsTo buf_nr .full pb.nextRoot ∗
          ptsToUninit (buf_nr + BitVec.ofNat 64 pb.nextRoot.length) (cap_nr - pb.nextRoot.length) ∗
          m.Block buf_nr cap_nr ∗ m.Heap physAvail slotsAvail) ∗
          ((ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 0x10#64) .full w2 ∗
            ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 cap_nr) ∗
            ptsToU64 (ptr + 0x18#64 + 8#64) .full buf_nr ∗
            ptsToU64 (ptr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 pb.nextRoot.length) ∗
            ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
            OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ ptsToU32 (ptr + 0x4c#64) .full pb.direction) ∗ R))
        (by sep_perm) ?_
      exact AtomSep.bupd_pair
        (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf_nr 1#64 pb.nextRoot cap_nr hbnz_nr hle_nr (by omega))
        (bupd_finish_ret (bupd_uninit_chainPb_shell ptr w0 w1 w2 (BitVec.ofNat 64 cap_nr) buf_nr
          (BitVec.ofNat 64 pb.nextRoot.length) pb.currentEpoch pb.sendEpoch pb.params pb.direction))
    · dsimp only [deallocPost]
      exact Entails.trans (AtomSep.bupd_intro _) (Entails.trans (AtomSep.bupd_mono (by sep_perm)) hPost)

end OptChainPb

/-! ### 3c. `pqrpb::PolynomialEncoder` (`spqrDropPbMsg1`) -/

section ProtoPolyEncoder
open GeneratedLean.VDec.SpqrV5DropPbMsg1Decomp (spqrDropPbMsg1_ccTable spqrDropPbMsg1_l2 spqrDropPbMsg1_hints)

private def dropPolyEncExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (fun s => if s = 0 then pl.symAddr rustDeallocSym else pl.atomAddr dropGlueProtoPolyEncoderAtom.id)
    spqrDropPbMsg1_ccTable).withCall 0 1 (mkV4GprSpec 1 3 0 (deallocPre m.Heap m.Block physAvail slotsAvail)
      (deallocPost m.Heap physAvail slotsAvail))

private def dropPolyEncProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := spqrDropPbMsg1_l2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout spqrDropPbMsg1_hints.frameSize spqrDropPbMsg1_hints.chunks }

private abbrev dropPolyEncBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : BlockId → List Val → SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased dropPolyEncProg (dropPolyEncExt m physAvail slotsAvail) cfg (fun o _ => onExit o))
    .erased (dropPolyEncExt m physAvail slotsAvail) cfg spqrDropPbMsg1_l2 ab post post (fun o _ => onExit o)

private theorem dropPolyEnc_ptsLoop_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (ptr bufBase : BitVec 64) :
    ∀ (v : List (BitVec 8)) (rest : List (List (BitVec 8))) (elemPtr : BitVec 64) (R : SepProp),
      (v :: rest).length < 2 ^ 63 → elemPtr.toNat + (v :: rest).length * 24 ≤ 2 ^ 64 →
      (((|==> ptsToUninit elemPtr ((v :: rest).length * 24)) ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
        dropPolyEncBlk m physAvail slotsAvail cfg ab post 5 [.int .w64 ptr, .int .w64 bufBase]) →
      (SpqrByteVecOwn m.Block elemPtr .full v ∗ SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
        dropPolyEncBlk m physAvail slotsAvail cfg ab post 3
          [.int .w64 ptr, .int .w64 bufBase, .int .w64 (BitVec.ofNat 64 (v :: rest).length), .int .w64 (elemPtr + 8#64)]
  | v, rest, elemPtr, R, hlen, hbnd, hNext => by
    refine entails_open_byteVec elemPtr v (by sep_frame; exact Entails.rfl) fun cap buf hle hcap hbnz _ => ?_
    have hlat : ((|==> ptsToUninit elemPtr 24) ∗ SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
        dropPolyEncBlk m physAvail slotsAvail cfg ab post 2
          [.int .w64 ptr, .int .w64 bufBase, .int .w64 (BitVec.ofNat 64 (v :: rest).length), .int .w64 (elemPtr + 8#64)] := by
      cases rest with
      | nil =>
        prog_enter; prog_pure_n 5; prog_br_true
        simp only [SpqrByteVecSliceOwn, emp_sepConj]
        simp only [List.length_singleton, Nat.one_mul] at hNext
        exact Entails.trans (by sep_perm) hNext
      | cons v2 rest2 =>
        prog_enter; prog_steps_block
        have hne1 : (BitVec.ofNat 64 (v :: v2 :: rest2).length == 1#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have := (ofNat64_eq_one_iff (by omega)).mp (beq_iff_eq.mpr h)
          simp only [List.length_cons] at this; omega
        prog_branch_false by exact hne1
        rw [ofNat64_sub_one (n := (v :: v2 :: rest2).length) (by simp) (by omega),
            show (v :: v2 :: rest2).length - 1 = (v2 :: rest2).length by simp,
            show elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 by bv_omega]
        dsimp only [SpqrByteVecSliceOwn]
        refine Entails.trans (by sep_perm)
          (dropPolyEnc_ptsLoop_wp m physAvail slotsAvail cfg ab post ptr bufBase v2 rest2 (elemPtr + 24#64)
            ((|==> ptsToUninit elemPtr 24) ∗ R)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (add_ofNat_bound (a := 24) (b := (v2 :: rest2).length * 24)
              (by simp only [List.length_cons] at hbnd ⊢; omega)) ?_)
        have hm : ((|==> ptsToUninit elemPtr 24) ∗ (|==> ptsToUninit (elemPtr + 24#64) ((v2 :: rest2).length * 24))) ⊢
            |==> ptsToUninit elemPtr ((v :: v2 :: rest2).length * 24) := by
          have h' := bupd_merge_uninit elemPtr 24 ((v2 :: rest2).length * 24)
            (by simp only [List.length_cons] at hbnd ⊢; omega)
          rwa [show 24 + (v2 :: rest2).length * 24 = (v :: v2 :: rest2).length * 24 by
            simp only [List.length_cons]; omega] at h'
        refine entails_apply_left (by sep_frame; exact Entails.rfl) hm ?_
        exact Entails.trans (by sep_perm) hNext
    prog_enter; prog_steps_block
    by_cases hcap0 : cap = 0
    · subst hcap0; simp only [ite_true]; prog_branch_true
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 elemPtr _ _ _) ?_
      exact Entails.trans (by sep_perm) hlat
    · simp only [hcap0, ite_false]
      prog_branch_false by exact ofNat64_ne_zero_beq hcap0 (by omega)
      prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (P := dropPolyEncProg) (ext := dropPolyEncExt m physAvail slotsAvail)
        (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
        (F := ptsToU64 elemPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (elemPtr + 8#64) .full buf ∗
              ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
              SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest ∗ R)
        (xs := [buf, BitVec.ofNat 64 cap, 1#64])
        rfl (by simp [dropPolyEncExt]) rfl rfl ?_ ?_
      · exact bupd_finish_ret_perm (by sep_perm)
          (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf 1#64 v cap hbnz hle (by omega))
      · dsimp only [deallocPost]; prog_br
        refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 elemPtr _ _ _) ?_
        exact Entails.trans (by sep_perm) hlat

private theorem dropPolyEnc_polysLoop_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (ptr bufBase : BitVec 64) :
    ∀ (v : List (BitVec 8)) (rest : List (List (BitVec 8))) (elemPtr : BitVec 64) (R : SepProp),
      (v :: rest).length < 2 ^ 63 → elemPtr.toNat + (v :: rest).length * 24 ≤ 2 ^ 64 →
      (((|==> ptsToUninit elemPtr ((v :: rest).length * 24)) ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
        dropPolyEncBlk m physAvail slotsAvail cfg ab post 12 [.int .w64 ptr, .int .w64 bufBase]) →
      (SpqrByteVecOwn m.Block elemPtr .full v ∗ SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
        dropPolyEncBlk m physAvail slotsAvail cfg ab post 10
          [.int .w64 ptr, .int .w64 bufBase, .int .w64 (BitVec.ofNat 64 (v :: rest).length), .int .w64 (elemPtr + 8#64)]
  | v, rest, elemPtr, R, hlen, hbnd, hNext => by
    refine entails_open_byteVec elemPtr v (by sep_frame; exact Entails.rfl) fun cap buf hle hcap hbnz _ => ?_
    have hlat : ((|==> ptsToUninit elemPtr 24) ∗ SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
        dropPolyEncBlk m physAvail slotsAvail cfg ab post 9
          [.int .w64 ptr, .int .w64 bufBase, .int .w64 (BitVec.ofNat 64 (v :: rest).length), .int .w64 (elemPtr + 8#64)] := by
      cases rest with
      | nil =>
        prog_enter; prog_pure_n 5; prog_br_true
        simp only [SpqrByteVecSliceOwn, emp_sepConj]
        simp only [List.length_singleton, Nat.one_mul] at hNext
        exact Entails.trans (by sep_perm) hNext
      | cons v2 rest2 =>
        prog_enter; prog_steps_block
        have hne1 : (BitVec.ofNat 64 (v :: v2 :: rest2).length == 1#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have := (ofNat64_eq_one_iff (by omega)).mp (beq_iff_eq.mpr h)
          simp only [List.length_cons] at this; omega
        prog_branch_false by exact hne1
        rw [ofNat64_sub_one (n := (v :: v2 :: rest2).length) (by simp) (by omega),
            show (v :: v2 :: rest2).length - 1 = (v2 :: rest2).length by simp,
            show elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 by bv_omega]
        dsimp only [SpqrByteVecSliceOwn]
        refine Entails.trans (by sep_perm)
          (dropPolyEnc_polysLoop_wp m physAvail slotsAvail cfg ab post ptr bufBase v2 rest2 (elemPtr + 24#64)
            ((|==> ptsToUninit elemPtr 24) ∗ R)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (add_ofNat_bound (a := 24) (b := (v2 :: rest2).length * 24)
              (by simp only [List.length_cons] at hbnd ⊢; omega)) ?_)
        have hm : ((|==> ptsToUninit elemPtr 24) ∗ (|==> ptsToUninit (elemPtr + 24#64) ((v2 :: rest2).length * 24))) ⊢
            |==> ptsToUninit elemPtr ((v :: v2 :: rest2).length * 24) := by
          have h' := bupd_merge_uninit elemPtr 24 ((v2 :: rest2).length * 24)
            (by simp only [List.length_cons] at hbnd ⊢; omega)
          rwa [show 24 + (v2 :: rest2).length * 24 = (v :: v2 :: rest2).length * 24 by
            simp only [List.length_cons]; omega] at h'
        refine entails_apply_left (by sep_frame; exact Entails.rfl) hm ?_
        exact Entails.trans (by sep_perm) hNext
    prog_enter; prog_steps_block
    by_cases hcap0 : cap = 0
    · subst hcap0; simp only [ite_true]; prog_branch_true
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 elemPtr _ _ _) ?_
      exact Entails.trans (by sep_perm) hlat
    · simp only [hcap0, ite_false]
      prog_branch_false by exact ofNat64_ne_zero_beq hcap0 (by omega)
      prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (P := dropPolyEncProg) (ext := dropPolyEncExt m physAvail slotsAvail)
        (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
        (F := ptsToU64 elemPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (elemPtr + 8#64) .full buf ∗
              ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
              SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest ∗ R)
        (xs := [buf, BitVec.ofNat 64 cap, 1#64])
        rfl (by simp [dropPolyEncExt]) rfl rfl ?_ ?_
      · exact bupd_finish_ret_perm (by sep_perm)
          (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf 1#64 v cap hbnz hle (by omega))
      · dsimp only [deallocPost]; prog_br
        refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 elemPtr _ _ _) ?_
        exact Entails.trans (by sep_perm) hlat

private theorem dropPolyEnc_pts_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (ptr : BitVec 64) (pts : List (List (BitVec 8))) (R : SepProp)
    (hNext : ((|==> ptsToUninit ptr 24) ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropPolyEncBlk m physAvail slotsAvail cfg ab post 7 [.int .w64 ptr]) :
    (SpqrNestedByteVecOwn m.Block ptr .full pts ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropPolyEncBlk m physAvail slotsAvail cfg ab post 0 [.int .w64 ptr] := by
  refine entails_open_nestedVec ptr pts (by sep_frame; exact Entails.rfl) fun cap bufPtr hle hc24 hbnz _ hbnd => ?_
  have hblk5 : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 pts.length) ∗
      (if cap = 0 then emp else (|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24)) ∗
      m.Heap physAvail slotsAvail ∗ R) ⊢
      dropPolyEncBlk m physAvail slotsAvail cfg ab post 5 [.int .w64 ptr, .int .w64 bufPtr] := by
    prog_enter; prog_steps_block
    by_cases hc0 : cap = 0
    · subst hc0; simp only [ite_true, emp_sepConj]; prog_branch_true
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 ptr _ _ _) ?_
      exact Entails.trans (by sep_perm) hNext
    · simp only [hc0, ite_false]
      prog_branch_false by exact ofNat64_ne_zero_beq hc0 (by omega)
      prog_enter; prog_steps_block; rw [bv64_mul24 hc24]
      refine wpProgOps_call_ext_gpr0_bupd (P := dropPolyEncProg) (ext := dropPolyEncExt m physAvail slotsAvail)
        (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
        (F := ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
              ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 pts.length) ∗ R)
        (xs := [bufPtr, BitVec.ofNat 64 (cap * 24), 8#64])
        rfl (by simp [dropPolyEncExt]) rfl rfl ?_ ?_
      · exact bupd_finish_ret_perm (by sep_perm)
          (bupd_deallocPre_of_bupd_uninit m.Heap m.Block physAvail slotsAvail bufPtr 8#64 (cap * 24) hbnz (by omega))
      · dsimp only [deallocPost]; prog_br
        refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 ptr _ _ _) ?_
        exact Entails.trans (by sep_perm) hNext
  prog_enter; prog_steps_block
  cases pts with
  | nil =>
    simp only [List.length_nil] at hle hblk5 ⊢
    prog_branch_true
    by_cases hc0 : cap = 0
    · subst hc0; simp only [ite_true] at hblk5 ⊢; exact Entails.trans (by sep_perm) hblk5
    · simp only [hc0, ite_false, SpqrByteVecSliceOwn, emp_sepConj, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero] at hblk5 ⊢
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (AtomSep.bupd_intro (ptsToUninit bufPtr (cap * 24))) ?_
      exact Entails.trans (by sep_perm) hblk5
  | cons v rest =>
    have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hle; omega
    simp only [hc_ne, ite_false] at hblk5 ⊢
    prog_branch_false by exact ofNat64_ne_zero_beq (by simp) (by omega)
    prog_enter; prog_pure_n 2; prog_br
    dsimp only [SpqrByteVecSliceOwn]
    refine Entails.trans (by sep_perm)
      (dropPolyEnc_ptsLoop_wp m physAvail slotsAvail cfg ab post ptr bufPtr v rest bufPtr _
        (by simp only [List.length_cons] at hc24 hle ⊢; omega)
        (by have := Nat.mul_le_mul_right 24 hle; omega) ?_)
    have hm : ((|==> ptsToUninit bufPtr ((v :: rest).length * 24)) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 ((v :: rest).length * 24)) ((cap - (v :: rest).length) * 24)) ⊢
        |==> ptsToUninit bufPtr (cap * 24) := by
      refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_intro _)) ?_
      have h' := bupd_merge_uninit bufPtr ((v :: rest).length * 24) ((cap - (v :: rest).length) * 24) (by omega)
      rwa [show (v :: rest).length * 24 + (cap - (v :: rest).length) * 24 = cap * 24 by
        have := Nat.add_sub_of_le hle; rw [← Nat.add_mul, this]] at h'
    refine entails_apply_left (by sep_frame; exact Entails.rfl) hm ?_
    exact Entails.trans (by sep_perm) hblk5

private theorem dropPolyEnc_polys_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (ptr : BitVec 64) (polys : List (List (BitVec 8))) (idx : BitVec 32) {pad : List (BitVec 8)}
    (hpad : pad.length = 4) (R : SepProp)
    (hPost : (|==> (ptsToUninit ptr 56 ∗ m.Heap physAvail slotsAvail ∗ R)) ⊢ post []) :
    ((|==> ptsToUninit ptr 24) ∗ SpqrNestedByteVecOwn m.Block (ptr + 0x18#64) .full polys ∗
      ptsToU32 (ptr + 0x30#64) .full idx ∗ ptsTo (ptr + 0x34#64) .full pad ∗
      m.Heap physAvail slotsAvail ∗ R) ⊢
      dropPolyEncBlk m physAvail slotsAvail cfg ab post 7 [.int .w64 ptr] := by
  refine entails_open_nestedVec (ptr + 0x18#64) polys (by sep_frame; exact Entails.rfl) fun cap bufPtr hle hc24 hbnz _ hbnd => ?_
  have hblk12 : ((|==> ptsToUninit ptr 24) ∗ ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 0x18#64 + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 polys.length) ∗
      (if cap = 0 then emp else (|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24)) ∗
      ptsToU32 (ptr + 0x30#64) .full idx ∗ ptsTo (ptr + 0x34#64) .full pad ∗
      m.Heap physAvail slotsAvail ∗ R) ⊢
      dropPolyEncBlk m physAvail slotsAvail cfg ab post 12 [.int .w64 ptr, .int .w64 bufPtr] := by
    prog_enter; prog_steps_block
    by_cases hc0 : cap = 0
    · subst hc0; simp only [ite_true, emp_sepConj]; prog_branch_true
      prog_enter; prog_steps_block
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (ptr + 0x18#64) _ _ _) ?_
      exact Entails.trans (bupd_finish_ret_perm (by sep_perm) (bupd_uninit_dir_shell ptr idx hpad)) hPost
    · simp only [hc0, ite_false]
      prog_branch_false by exact ofNat64_ne_zero_beq hc0 (by omega)
      prog_enter; prog_steps_block; rw [bv64_mul24 hc24]
      refine wpProgTerm_tailCall_ext_gpr0_bupd (P := dropPolyEncProg) (ext := dropPolyEncExt m physAvail slotsAvail)
        (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
        (F := ptsToUninit ptr 56 ∗ R)
        (xs := [bufPtr, BitVec.ofNat 64 (cap * 24), 8#64])
        rfl (by simp [dropPolyEncExt]) rfl rfl ?_ ?_
      · refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (ptr + 0x18#64) _ _ _) ?_
        refine Entails.trans (Q := ((|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24) ∗
            m.Heap physAvail slotsAvail) ∗
            (((|==> ptsToUninit ptr 24) ∗ (|==> ptsToUninit (ptr + 0x18#64) 24) ∗
              ptsToU32 (ptr + 0x30#64) .full idx ∗ ptsTo (ptr + 0x34#64) .full pad) ∗ R)) (by sep_perm) ?_
        exact AtomSep.bupd_pair
          (bupd_deallocPre_of_bupd_uninit m.Heap m.Block physAvail slotsAvail bufPtr 8#64 (cap * 24) hbnz (by omega))
          (bupd_finish_ret (bupd_uninit_dir_shell ptr idx hpad))
      · dsimp only [deallocPost]
        exact Entails.trans (AtomSep.bupd_intro _) (Entails.trans (AtomSep.bupd_mono (by sep_perm)) hPost)
  prog_enter; prog_pure_n 2
  rw [show ptr + 32#64 = ptr + 0x18#64 + 8#64 by bv_omega]; prog_load; prog_pure_n 2
  prog_steps_block
  cases polys with
  | nil =>
    simp only [List.length_nil] at hle hblk12 ⊢
    prog_branch_true
    by_cases hc0 : cap = 0
    · subst hc0; simp only [ite_true] at hblk12 ⊢; exact Entails.trans (by sep_perm) hblk12
    · simp only [hc0, ite_false, SpqrByteVecSliceOwn, emp_sepConj, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero] at hblk12 ⊢
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (AtomSep.bupd_intro (ptsToUninit bufPtr (cap * 24))) ?_
      exact Entails.trans (by sep_perm) hblk12
  | cons v rest =>
    have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hle; omega
    simp only [hc_ne, ite_false] at hblk12 ⊢
    prog_branch_false by exact ofNat64_ne_zero_beq (by simp) (by omega)
    prog_enter; prog_pure_n 2; prog_br
    dsimp only [SpqrByteVecSliceOwn]
    refine Entails.trans (by sep_perm)
      (dropPolyEnc_polysLoop_wp m physAvail slotsAvail cfg ab post ptr bufPtr v rest bufPtr _
        (by simp only [List.length_cons] at hc24 hle ⊢; omega)
        (by have := Nat.mul_le_mul_right 24 hle; omega) ?_)
    have hm : ((|==> ptsToUninit bufPtr ((v :: rest).length * 24)) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 ((v :: rest).length * 24)) ((cap - (v :: rest).length) * 24)) ⊢
        |==> ptsToUninit bufPtr (cap * 24) := by
      refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_intro _)) ?_
      have h' := bupd_merge_uninit bufPtr ((v :: rest).length * 24) ((cap - (v :: rest).length) * 24) (by omega)
      rwa [show (v :: rest).length * 24 + (cap - (v :: rest).length) * 24 = cap * 24 by
        have := Nat.add_sub_of_le hle; rw [← Nat.add_mul, this]] at h'
    refine entails_apply_left (by sep_frame; exact Entails.rfl) hm ?_
    exact Entails.trans (by sep_perm) hblk12

end ProtoPolyEncoder

/-! ### 3d. `pqrpb::unchunked::{Ct1SentEkReceived, Ct1Sent}` (`spqrDropPbMsg2`) -/

section Unchunked5Vec
open GeneratedLean.VDec.SpqrV5DropPbMsg2Decomp (spqrDropPbMsg2_ccTable spqrDropPbMsg2_l2 spqrDropPbMsg2_hints)

private def dropUc5VecExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty
    (fun s => if s = 0 then pl.symAddr rustDeallocSym else pl.atomAddr dropGluePbUnchunkedCt1SentEkReceivedAtom.id)
    spqrDropPbMsg2_ccTable).withCall 0 1 (mkV4GprSpec 1 3 0 (deallocPre m.Heap m.Block physAvail slotsAvail)
      (deallocPost m.Heap physAvail slotsAvail))

private def dropUc5VecProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := spqrDropPbMsg2_l2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout spqrDropPbMsg2_hints.frameSize spqrDropPbMsg2_hints.chunks }

private abbrev dropUc5VecBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : BlockId → List Val → SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased dropUc5VecProg (dropUc5VecExt m physAvail slotsAvail) cfg (fun o _ => onExit o))
    .erased (dropUc5VecExt m physAvail slotsAvail) cfg spqrDropPbMsg2_l2 ab post post (fun o _ => onExit o)

private theorem dropUc5Vec_tail_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (ptr : BitVec 64) (v0 v1 v2 : List (BitVec 8)) (epoch : BitVec 64) (R : SepProp)
    (hPost : (|==> (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail ∗ R)) ⊢ post []) :
    (SpqrByteVecOwn m.Block ptr .full v0 ∗ SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗
      SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗ (|==> ptsToUninit (ptr + 0x48#64) 48) ∗
      ptsToU64 (ptr + 0x78#64) .full epoch ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropUc5VecBlk m physAvail slotsAvail cfg ab post 5 [.int .w64 ptr] := by
  have hblk9 : ((|==> ptsToUninit ptr 24) ∗ (|==> ptsToUninit (ptr + 0x18#64) 24) ∗
      SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗ (|==> ptsToUninit (ptr + 0x48#64) 48) ∗
      ptsToU64 (ptr + 0x78#64) .full epoch ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropUc5VecBlk m physAvail slotsAvail cfg ab post 9 [.int .w64 ptr] := by
    refine entails_open_byteVec (ptr + 0x30#64) v2 (by sep_frame; exact Entails.rfl) fun cap buf hle hcap hbnz _ => ?_
    prog_enter; prog_steps_block
    by_cases hc0 : cap = 0
    · subst hc0; simp only [ite_true]; prog_branch_true
      prog_enter; prog_steps_block
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (ptr + 0x30#64) _ _ _) ?_
      exact Entails.trans (bupd_finish_ret_perm (by sep_perm) (bupd_uninit_5vec_shell ptr epoch)) hPost
    · simp only [hc0, ite_false]
      prog_branch_false by exact ofNat64_ne_zero_beq hc0 (by omega)
      prog_enter; prog_pure_n 2
      rw [show ptr + 56#64 = ptr + 0x30#64 + 8#64 by bv_omega]; prog_steps_block
      refine wpProgTerm_tailCall_ext_gpr0_bupd (P := dropUc5VecProg) (ext := dropUc5VecExt m physAvail slotsAvail)
        (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
        (F := ptsToUninit ptr 128 ∗ R)
        (xs := [buf, BitVec.ofNat 64 cap, 1#64])
        rfl (by simp [dropUc5VecExt]) rfl rfl ?_ ?_
      · refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (ptr + 0x30#64) _ _ _) ?_
        refine Entails.trans (Q := (ptsTo buf .full v2 ∗
            ptsToUninit (buf + BitVec.ofNat 64 v2.length) (cap - v2.length) ∗
            m.Block buf cap ∗ m.Heap physAvail slotsAvail) ∗
            (((|==> ptsToUninit ptr 24) ∗ (|==> ptsToUninit (ptr + 0x18#64) 24) ∗
              (|==> ptsToUninit (ptr + 0x30#64) 24) ∗ (|==> ptsToUninit (ptr + 0x48#64) 48) ∗
              ptsToU64 (ptr + 0x78#64) .full epoch) ∗ R)) (by sep_perm) ?_
        exact AtomSep.bupd_pair
          (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf 1#64 v2 cap hbnz hle (by omega))
          (bupd_finish_ret (bupd_uninit_5vec_shell ptr epoch))
      · dsimp only [deallocPost]
        exact Entails.trans (AtomSep.bupd_intro _) (Entails.trans (AtomSep.bupd_mono (by sep_perm)) hPost)
  have hblk7 : ((|==> ptsToUninit ptr 24) ∗ SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗
      SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗ (|==> ptsToUninit (ptr + 0x48#64) 48) ∗
      ptsToU64 (ptr + 0x78#64) .full epoch ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropUc5VecBlk m physAvail slotsAvail cfg ab post 7 [.int .w64 ptr] := by
    refine entails_open_byteVec (ptr + 0x18#64) v1 (by sep_frame; exact Entails.rfl) fun cap buf hle hcap hbnz _ => ?_
    prog_enter; prog_steps_block
    by_cases hc0 : cap = 0
    · subst hc0; simp only [ite_true]; prog_branch_true
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (ptr + 0x18#64) _ _ _) ?_
      exact Entails.trans (by sep_perm) hblk9
    · simp only [hc0, ite_false]
      prog_branch_false by exact ofNat64_ne_zero_beq hc0 (by omega)
      prog_enter; prog_pure_n 2
      rw [show ptr + 32#64 = ptr + 0x18#64 + 8#64 by bv_omega]; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (P := dropUc5VecProg) (ext := dropUc5VecExt m physAvail slotsAvail)
        (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
        (F := ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 0x18#64 + 8#64) .full buf ∗
              ptsToU64 (ptr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 v1.length) ∗
              (|==> ptsToUninit ptr 24) ∗ SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗
              (|==> ptsToUninit (ptr + 0x48#64) 48) ∗ ptsToU64 (ptr + 0x78#64) .full epoch ∗ R)
        (xs := [buf, BitVec.ofNat 64 cap, 1#64])
        rfl (by simp [dropUc5VecExt]) rfl rfl ?_ ?_
      · exact bupd_finish_ret_perm (by sep_perm)
          (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf 1#64 v1 cap hbnz hle (by omega))
      · dsimp only [deallocPost]; prog_br
        refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (ptr + 0x18#64) _ _ _) ?_
        exact Entails.trans (by sep_perm) hblk9
  refine entails_open_byteVec ptr v0 (by sep_frame; exact Entails.rfl) fun cap buf hle hcap hbnz _ => ?_
  prog_enter; prog_steps_block
  by_cases hc0 : cap = 0
  · subst hc0; simp only [ite_true]; prog_branch_true
    refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 ptr _ _ _) ?_
    exact Entails.trans (by sep_perm) hblk7
  · simp only [hc0, ite_false]
    prog_branch_false by exact ofNat64_ne_zero_beq hc0 (by omega)
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr0_bupd (P := dropUc5VecProg) (ext := dropUc5VecExt m physAvail slotsAvail)
      (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
      (F := ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full buf ∗
            ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 v0.length) ∗
            SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗ SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗
            (|==> ptsToUninit (ptr + 0x48#64) 48) ∗ ptsToU64 (ptr + 0x78#64) .full epoch ∗ R)
      (xs := [buf, BitVec.ofNat 64 cap, 1#64])
      rfl (by simp [dropUc5VecExt]) rfl rfl ?_ ?_
    · exact bupd_finish_ret_perm (by sep_perm)
        (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf 1#64 v0 cap hbnz hle (by omega))
    · dsimp only [deallocPost]; prog_br
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 ptr _ _ _) ?_
      exact Entails.trans (by sep_perm) hblk7

end Unchunked5Vec

end V5Common

/-! ## 4. Public `AbiCallOk` Contracts for the 4 Protobuf `drop_glue` Atoms -/

section Atoms
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

open ProofLib.V4 (Val SymId)
open ProofLib.Arm64.V4 (Arm64EnvCtx aapcs64CallConv)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr0_bupd)
open GeneratedLean.VDec.SpqrV5DropPb2Decomp (spqrDropPb2_ccTable spqrDropPb2_hints spqrDropPb2_lowerSoundWith)
open GeneratedLean.VDec.SpqrV5DropPb1Decomp (spqrDropPb1_ccTable spqrDropPb1_hints spqrDropPb1_lowerSoundWith)
open GeneratedLean.VDec.SpqrV5DropPbMsg1Decomp (spqrDropPbMsg1_ccTable spqrDropPbMsg1_hints spqrDropPbMsg1_lowerSoundWith)
open GeneratedLean.VDec.SpqrV5DropPbMsg2Decomp (spqrDropPbMsg2_ccTable spqrDropPbMsg2_hints spqrDropPbMsg2_lowerSoundWith)

theorem drop_glue_slice_epoch_pb_fixed_ok (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (es : List ChainEpochPB) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueSliceEpochPbAtom.id) ctx
      (dropGlueSliceEpochPbFixedSpec m.Heap m.Block basePtr es physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueSliceEpochPbAtom pl :=
    Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dropGlueSliceEpochPbAtom pl :=
    atomVeneers_of_list fun r hr _ => by
      have hmem : r.offset ∈ [64, 84, 112, 132] := by revert r hr; decide
      exact hpl.ven_slice_epb r.offset hmem
  let stackOf : SymId → Nat := fun s => if s = 1 then 32 + deallocSN else deallocSN
  have hExt : Arm64ExtSound onExit ctx (dropSliceExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty _ spqrDropPb2_ccTable stackOf)
      rfl (Nat.le_refl _)
      (fun rb => by dsimp only [deallocPre, aapcs64GprVals, freeAnyNoRefundSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [deallocPost, freeAnyNoRefundSpec]; exact Entails.rfl)
      (dealloc_any_no_refund_ok m physAvail slotsAvail deallocSN hdealloc)
  have hLinked : Arm64ProgLinked onExit ctx dropSliceProg
      (dropSliceExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => by
      refine spqrDropPb2_lowerSoundWith onExit pl ctx envCtx deallocSN (fun _ => deallocSN)
        hcode hven (fun d hd => by simp [spqrDropPb2_hints] at hd; subst hd; exact Nat.le_refl _) ?_
      intro desc calleeCc sig spec hmem hlu hsig hcall
      simp [spqrDropPb2_hints] at hmem; subst hmem
      have hcal := hCalls 0 1 calleeCc sig spec hlu hsig hcall
      exact ⟨rfl, by simpa [dropSliceExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty, AtomSep.ObjLink.LinkPlacement.resolveTarget, rustDeallocSym, BitVec.add_zero] using hcal⟩
  refine AtomSep.AbiCallOk.elim_post_bupd (abiCallOk_of_wpProgCall_gpr (P := dropSliceProg)
    (ext := dropSliceExt m physAvail slotsAvail) (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 0)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1] => ⌜x0 = basePtr ∧ x1 = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧
          basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
          ChainEpochPBSliceOwn m.Block basePtr .full es ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit basePtr (es.length * 112) ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_)
  intro xs hlen_xs
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen_xs; dsimp only
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hlen, hbnd⟩ => ?_
  subst x0; subst x1
  prog_inline; intro ab _; dsimp only [List.map]
  cases es with
  | nil =>
    prog_enter; prog_steps_block; prog_enter; prog_steps_block
    simp only [ChainEpochPBSliceOwn, List.length_nil, Nat.zero_mul, ptsToUninit_zero, emp_sepConj,
      ProofLib.Arm64.V4.Bridges.matchGprList]
    exact Entails.trans (AtomSep.bupd_intro _) (AtomSep.bupd_mono (by sep_cancel))
  | cons e rest =>
    prog_enter; prog_steps_block
    prog_branch_false by exact ofNat64_ne_zero_beq (by simp) (by omega)
    prog_enter; prog_pure_n 2; prog_br
    dsimp only [ChainEpochPBSliceOwn]
    refine Entails.trans (by sep_perm)
      (dropSlice_loop_wp m physAvail slotsAvail _ ab _ e rest basePtr ctx hlen hbnd ?_)
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    exact Entails.trans (bupd_finish_ret Entails.rfl) (AtomSep.bupd_mono (by sep_cancel))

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
#derive_abi_frames dropSliceEpochPbEmptySpec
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
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
    rw [emp_sepConj]
    exact Entails.trans Entails.rfl (assert_pure_left (pure_intro ⟨hx0, hx1, by decide, by simpa using Nat.le_of_lt basePtr.isLt⟩))
  · dsimp only [dropSliceEpochPbEmptySpec, dropGlueSliceEpochPbFixedSpec]
    simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, emp_sepConj]; exact Entails.rfl

private theorem drop_glue_slice_epoch_pb_any_ok (m : MallocngIface onExit pl)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueSliceEpochPbAtom.id) ctx
      (dropSliceAnySpec m.Heap m.Block physAvail slotsAvail (32 + deallocSN)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [dropSliceAnySpec]
  refine Reaches.mono_pre (show _ ⊢ (∃ₛ es : List ChainEpochPB,
      ⌜rb0.x1 = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧ rb0.x0.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
      ChainEpochPBSliceOwn m.Block rb0.x0 .full es ∗ m.Heap physAvail slotsAvail) ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + deallocSN)) by sep_perm) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun es => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hx1, hlen, hbnd⟩ => ?_
  have h1 := drop_glue_slice_epoch_pb_fixed_ok m rb0.x0 es physAvail slotsAvail deallocSN hpl hctx hdealloc
    rb0 (32 + deallocSN) hsp0 (Nat.le_refl _)
  have htn : rb0.x1.toNat = es.length := by rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ h1)
  · dsimp only [dropGlueSliceEpochPbFixedSpec, dropGlueSliceEpochPbSpec]
    exact Entails.trans (by sep_perm)
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
        (AtomSep.pure_sepConj_intro_left ⟨rfl, hx1, hlen, hbnd⟩ Entails.rfl))))
  · intro pc; dsimp only [dropGlueSliceEpochPbFixedSpec]; rw [htn]; exact Entails.rfl

theorem drop_glue_opt_chain_pb_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ChainPB)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueOptChainPbAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x50 (OptChainPBOwn m.Block ptr .full opt) physAvail slotsAvail (80 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueOptChainPbAtom pl :=
    Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dropGlueOptChainPbAtom pl :=
    atomVeneers_of_list fun r hr _ => by
      have hmem : r.offset ∈ [40, 64, 96] := by revert r hr; decide
      exact hpl.ven_opt_chain_pb r.offset hmem
  let stackOf : SymId → Nat :=
    fun s => if s = 0 then 32 + deallocSN else if s = 1 then deallocSN else 48 + (32 + deallocSN)
  have hExt0 : Arm64ExtSound onExit ctx
      ((Arm64EnvCtx.empty
        (fun s => if s = 0 then pl.atomAddr dropGlueSliceEpochPbAtom.id
                  else if s = 1 then pl.symAddr rustDeallocSym
                  else pl.atomAddr dropGlueOptChainPbAtom.id)
        spqrDropPb1_ccTable).withCall 0 1
          (mkV4GprSpec 1 2 0 (dropSliceAnyPre m.Heap m.Block physAvail slotsAvail)
            (dropSliceAnyPost m.Heap physAvail slotsAvail))) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty _ spqrDropPb1_ccTable stackOf)
      rfl (Nat.le_refl _)
      (fun rb => by dsimp only [dropSliceAnyPre, aapcs64GprVals, dropSliceAnySpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [dropSliceAnyPost, aapcs64GprVals, dropSliceAnySpec]; exact Entails.rfl)
      (drop_glue_slice_epoch_pb_any_ok m physAvail slotsAvail deallocSN hpl hctx hdealloc)
  have hExt : Arm64ExtSound onExit ctx (dropOptChainExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt0 rfl (Nat.le_refl _)
      (fun rb => by dsimp only [deallocPre, aapcs64GprVals, freeAnyNoRefundSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [deallocPost, freeAnyNoRefundSpec]; exact Entails.rfl)
      (dealloc_any_no_refund_ok m physAvail slotsAvail deallocSN hdealloc)
  have hLinked : Arm64ProgLinked onExit ctx dropOptChainProg
      (dropOptChainExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => by
      refine spqrDropPb1_lowerSoundWith onExit pl ctx envCtx (32 + deallocSN)
        (fun d => stackOf d.sym) hcode hven
        (fun d hd => by
          simp [spqrDropPb1_hints] at hd
          rcases hd with rfl | rfl <;> (dsimp only [stackOf]; norm_num)) ?_
      intro desc calleeCc sig spec hmem hlu hsig hcall
      simp [spqrDropPb1_hints] at hmem
      rcases hmem with rfl | rfl
      · have hcal := hCalls 0 1 calleeCc sig spec hlu hsig hcall
        refine ⟨rfl, ?_⟩
        have haddr : pl.resolveTarget
            (AtomSep.ObjLink.TargetRef.atom
              Generated.Spqr.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueSNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chain5EpochEBJAtomId 0) 0 =
            (dropOptChainExt m physAvail slotsAvail).symAddr 0 := by
          simp only [dropOptChainExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, ite_true]
          have h0 : (BitVec.ofInt 64 0 : BitVec 64) = 0#64 := rfl
          rw [h0, BitVec.add_zero, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
          rfl
        dsimp only; rw [haddr]; exact hcal
      · have hcal := hCalls 1 2 calleeCc sig spec hlu hsig hcall
        exact ⟨rfl, by simpa [dropOptChainExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty, AtomSep.ObjLink.LinkPlacement.resolveTarget, rustDeallocSym, BitVec.add_zero] using hcal⟩
  refine AtomSep.AbiCallOk.elim_post_bupd (abiCallOk_of_wpProgCall_gpr (P := dropOptChainProg)
    (ext := dropOptChainExt m physAvail slotsAvail) (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked rfl (show 48 + (32 + deallocSN) ≤ 80 + deallocSN by omega)
    (fun xs => match xs with
      | [x0] => ⌜x0 = ptr ∧ ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗ OptChainPBOwn m.Block ptr .full opt ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_)
  intro xs hlen_xs
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen_xs; dsimp only
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, _⟩ => ?_; subst x0
  prog_inline; intro ab _; dsimp only [List.map]
  cases opt with
  | none =>
    dsimp only [OptChainPBOwn]
    refine entails_open_niche ptr vecNoneNicheWord 72 (by sep_frame; exact Entails.rfl) fun tail htail => ?_
    prog_enter; prog_steps_block; prog_branch_true
    prog_enter; prog_steps_block
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    exact Entails.trans (bupd_finish_ret (bupd_uninit_niche ptr vecNoneNicheWord 80 (by omega)))
      (AtomSep.bupd_mono (by sep_cancel))
  | some pb =>
    dsimp only [OptChainPBOwn, ChainPBOwn]
    rw [sepConj_assoc, sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun bufPtr => ?_
    rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hlinks_le, hcap112, hbnz, _, hbnd⟩ => ?_
    have hcap63 : cap < 2 ^ 63 := by omega
    simp only [↓reduceIte]
    prog_enter; prog_steps_block
    prog_branch_false by exact ofNat64_add_k_ne_zero hcap63 (k := 1) (by decide) (by decide)
    prog_enter; prog_steps_block
    have hblk3 : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
        SpqrByteVecOwn m.Block (ptr + 0x18#64) .full pb.nextRoot ∗
        ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
        OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ ptsToU32 (ptr + 0x4c#64) .full pb.direction ∗
        m.Heap physAvail slotsAvail ∗ ctx) ⊢
        dropOptChainBlk m physAvail slotsAvail { tlsBase := 0#64 } ab
          (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
            |==> (ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail)) 3 [.int .w64 ptr] := by
      refine dropOptChain_nextRoot_wp m physAvail slotsAvail { tlsBase := 0#64 } ab _ ptr _ _ _ pb ctx ?_
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact AtomSep.bupd_mono (by sep_cancel)
    by_cases hcap0 : cap = 0
    · subst hcap0
      have hnil : pb.links = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hnil]; simp only [ite_true, List.length_nil] at hblk3 ⊢
      refine wpProgOps_call_ext_gpr0 (P := dropOptChainProg) (ext := dropOptChainExt m physAvail slotsAvail)
        (preFn := dropSliceAnyPre m.Heap m.Block physAvail slotsAvail)
        (postFn := dropSliceAnyPost m.Heap physAvail slotsAvail)
        (F := ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
              ptsToU64 (ptr + 0x10#64) .full 0#64 ∗
              SpqrByteVecOwn m.Block (ptr + 0x18#64) .full pb.nextRoot ∗
              ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
              OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ ptsToU32 (ptr + 0x4c#64) .full pb.direction ∗ ctx)
        (xs := [bufPtr, 0#64])
        rfl (by simp [dropOptChainExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall]) rfl rfl ?_ ?_
      · dsimp only [dropSliceAnyPre]
        refine Entails.trans (Q := m.Heap physAvail slotsAvail ∗ _) (by sep_perm) (AtomSep.sepConj_mono_left _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ ([] : List ChainEpochPB))
        simp only [List.length_nil, ChainEpochPBSliceOwn, emp_sepConj]
        exact AtomSep.pure_sepConj_intro_left ⟨trivial, by decide, by have := bufPtr.isLt; omega⟩ Entails.rfl
      · dsimp only [dropSliceAnyPost]; simp only [BitVec.toNat_zero, Nat.zero_mul, ptsToUninit_zero, emp_sepConj]
        prog_pure_n 2; prog_br_true
        simp only [hnil, List.length_nil] at hblk3
        exact Entails.trans (by sep_perm) hblk3
    · simp only [hcap0, ite_false]
      refine wpProgOps_call_ext_gpr0 (P := dropOptChainProg) (ext := dropOptChainExt m physAvail slotsAvail)
        (preFn := dropSliceAnyPre m.Heap m.Block physAvail slotsAvail)
        (postFn := dropSliceAnyPost m.Heap physAvail slotsAvail)
        (F := ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
              ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
              m.Block bufPtr (cap * 112) ∗
              SpqrByteVecOwn m.Block (ptr + 0x18#64) .full pb.nextRoot ∗
              ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
              OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ ptsToU32 (ptr + 0x4c#64) .full pb.direction ∗ ctx)
        (xs := [bufPtr, BitVec.ofNat 64 pb.links.length])
        rfl (by simp [dropOptChainExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall]) rfl rfl ?_ ?_
      · dsimp only [dropSliceAnyPre]
        refine Entails.trans (Q := (ChainEpochPBSliceOwn m.Block bufPtr .full pb.links ∗ m.Heap physAvail slotsAvail) ∗ _)
          (by sep_perm) (AtomSep.sepConj_mono_left _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ pb.links)
        exact AtomSep.pure_sepConj_intro_left
          ⟨rfl, by omega, by have := Nat.mul_le_mul_right 112 hlinks_le; omega⟩ Entails.rfl
      · dsimp only [dropSliceAnyPost]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pb.links.length < 2 ^ 64)]
        prog_steps_block; prog_branch_false by exact ofNat64_ne_zero_beq hcap0 (by omega)
        prog_enter; prog_steps_block; rw [bv64_mul112 hcap112]
        refine wpProgOps_call_ext_gpr0_bupd (P := dropOptChainProg) (ext := dropOptChainExt m physAvail slotsAvail)
          (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
          (F := ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
                ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
                SpqrByteVecOwn m.Block (ptr + 0x18#64) .full pb.nextRoot ∗
                ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
                OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ ptsToU32 (ptr + 0x4c#64) .full pb.direction ∗ ctx)
          (xs := [bufPtr, BitVec.ofNat 64 (cap * 112), 8#64])
          rfl (by simp [dropOptChainExt]) rfl rfl ?_ ?_
        · have hm : (ptsToUninit bufPtr (pb.links.length * 112) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112)) =
              ptsToUninit bufPtr (cap * 112) := by
            rw [← ptsToUninit_add (by omega), show pb.links.length * 112 + (cap - pb.links.length) * 112 = cap * 112 by
              have := Nat.add_sub_of_le hlinks_le; rw [← Nat.add_mul, this]]
          refine entails_apply_left (by sep_frame; exact Entails.rfl)
            (show (ptsToUninit bufPtr (pb.links.length * 112) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112)) ⊢
              |==> ptsToUninit bufPtr (cap * 112) by rw [hm]; exact AtomSep.bupd_intro _) ?_
          exact bupd_finish_ret_perm (by sep_perm)
            (bupd_deallocPre_of_bupd_uninit m.Heap m.Block physAvail slotsAvail bufPtr 8#64 (cap * 112) hbnz (by omega))
        · dsimp only [deallocPost]; prog_br
          exact Entails.trans (by sep_perm) hblk3

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `drop_glue<Option<pqrpb::Chain>>` (`0x50 = 80` B). -/
theorem drop_glue_opt_chain_pb_ok (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ChainPB)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueOptChainPbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x50 (OptChainPBOwn m.Block ptr .full opt) physAvail slotsAvail (80 + deallocSN)) :=
  dropGlue_of_fixed (drop_glue_opt_chain_pb_fixed_ok m ptr opt physAvail slotsAvail deallocSN hpl hctx hdealloc)

theorem drop_glue_proto_poly_encoder_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x38 (ProtoPolyEncoderOwn m.Block ptr .full pb) physAvail slotsAvail (48 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl :=
    Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dropGlueProtoPolyEncoderAtom pl :=
    atomVeneers_of_list fun r hr _ => by
      have hmem : r.offset ∈ [64, 96, 144, 188] := by revert r hr; decide
      exact hpl.ven_proto_enc r.offset hmem
  let stackOf : SymId → Nat := fun s => if s = 1 then 48 + deallocSN else deallocSN
  have hExt : Arm64ExtSound onExit ctx (dropPolyEncExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty _ spqrDropPbMsg1_ccTable stackOf)
      rfl (Nat.le_refl _)
      (fun rb => by dsimp only [deallocPre, aapcs64GprVals, freeAnyNoRefundSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [deallocPost, freeAnyNoRefundSpec]; exact Entails.rfl)
      (dealloc_any_no_refund_ok m physAvail slotsAvail deallocSN hdealloc)
  have hLinked : Arm64ProgLinked onExit ctx dropPolyEncProg
      (dropPolyEncExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => by
      refine spqrDropPbMsg1_lowerSoundWith onExit pl ctx envCtx deallocSN (fun _ => deallocSN)
        hcode hven (fun d hd => by simp [spqrDropPbMsg1_hints] at hd; subst hd; exact Nat.le_refl _) ?_
      intro desc calleeCc sig spec hmem hlu hsig hcall
      simp [spqrDropPbMsg1_hints] at hmem; subst hmem
      have hcal := hCalls 0 1 calleeCc sig spec hlu hsig hcall
      exact ⟨rfl, by simpa [dropPolyEncExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty, AtomSep.ObjLink.LinkPlacement.resolveTarget, rustDeallocSym, BitVec.add_zero] using hcal⟩
  refine AtomSep.AbiCallOk.elim_post_bupd (abiCallOk_of_wpProgCall_gpr (P := dropPolyEncProg)
    (ext := dropPolyEncExt m physAvail slotsAvail) (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [x0] => ⌜x0 = ptr ∧ ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗ ProtoPolyEncoderOwn m.Block ptr .full pb ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit ptr 0x38 ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_)
  intro xs hlen_xs
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen_xs; dsimp only
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, _⟩ => ?_; subst x0
  dsimp only [ProtoPolyEncoderOwn]
  rw [sepConj_assoc, sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pad => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  prog_inline; intro ab _; dsimp only [List.map]
  refine Entails.trans (by sep_perm)
    (dropPolyEnc_pts_wp m physAvail slotsAvail _ ab _ ptr pb.pts _ ?_)
  refine Entails.trans (by sep_perm)
    (dropPolyEnc_polys_wp m physAvail slotsAvail _ ab _ ptr pb.polys pb.idx hpad ctx ?_)
  dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Arm64.V4.Bridges.matchGprList]
  exact AtomSep.bupd_mono (by sep_cancel)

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
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dropGluePbUnchunkedCt1SentEkReceivedAtom pl :=
    atomVeneers_of_list fun r hr _ => by
      have hmem : r.offset ∈ [40, 60, 80, 100, 128] := by revert r hr; decide
      exact hpl.ven_pb_uc_ct1_ek r.offset hmem
  let stackOf : SymId → Nat := fun s => if s = 1 then 32 + deallocSN else deallocSN
  have hExt : Arm64ExtSound onExit ctx (dropUc5VecExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty _ spqrDropPbMsg2_ccTable stackOf)
      rfl (Nat.le_refl _)
      (fun rb => by dsimp only [deallocPre, aapcs64GprVals, freeAnyNoRefundSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [deallocPost, freeAnyNoRefundSpec]; exact Entails.rfl)
      (dealloc_any_no_refund_ok m physAvail slotsAvail deallocSN hdealloc)
  have hLinked : Arm64ProgLinked onExit ctx dropUc5VecProg
      (dropUc5VecExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => by
      refine spqrDropPbMsg2_lowerSoundWith onExit pl ctx envCtx deallocSN (fun _ => deallocSN)
        hcode hven (fun d hd => by simp [spqrDropPbMsg2_hints] at hd; subst hd; exact Nat.le_refl _) ?_
      intro desc calleeCc sig spec hmem hlu hsig hcall
      simp [spqrDropPbMsg2_hints] at hmem; subst hmem
      have hcal := hCalls 0 1 calleeCc sig spec hlu hsig hcall
      exact ⟨rfl, by simpa [dropUc5VecExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty, AtomSep.ObjLink.LinkPlacement.resolveTarget, rustDeallocSym, BitVec.add_zero] using hcal⟩
  refine AtomSep.AbiCallOk.elim_post_bupd (abiCallOk_of_wpProgCall_gpr (P := dropUc5VecProg)
    (ext := dropUc5VecExt m physAvail slotsAvail) (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [x0] => ⌜x0 = ptr ∧ ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ (⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn m.Block ptr .full v0 ∗
          SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗ SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗
          OptProtoAuthenticatorOwn m.Block (ptr + 0x48#64) .full optAuth ∗ ptsToU64 (ptr + 0x78#64) .full epoch) ∗
          m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit ptr 0x80 ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_)
  intro xs hlen_xs
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen_xs; dsimp only
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, _⟩ => ?_; subst x0
  rw [sepConj_assoc, sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  prog_inline; intro ab _; dsimp only [List.map]
  let post : List Val → SepProp := fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
    |==> (ptsToUninit ptr 0x80 ∗ m.Heap physAvail slotsAvail)
  have hblk5 : (SpqrByteVecOwn m.Block ptr .full v0 ∗ SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗
      SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗ (|==> ptsToUninit (ptr + 0x48#64) 48) ∗
      ptsToU64 (ptr + 0x78#64) .full epoch ∗ m.Heap physAvail slotsAvail ∗ ctx) ⊢
      dropUc5VecBlk m physAvail slotsAvail { tlsBase := 0#64 } ab post 5 [.int .w64 ptr] := by
    refine dropUc5Vec_tail_wp m physAvail slotsAvail { tlsBase := 0#64 } ab post ptr v0 v1 v2 epoch ctx ?_
    dsimp only [post, ProofLib.Arm64.V4.Bridges.matchGprList]
    exact AtomSep.bupd_mono (by sep_cancel)
  cases optAuth with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn]
    refine entails_open_niche (ptr + 0x48#64) vecNoneNicheWord 40 (by sep_frame; exact Entails.rfl) fun tail htail => ?_
    prog_enter; prog_steps_block; prog_branch_true
    refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_niche (ptr + 0x48#64) vecNoneNicheWord 48 (by omega)) ?_
    exact Entails.trans (by sep_perm) hblk5
  | some auth =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    refine Entails.trans (Q := (⌜(ptr + 0x48#64).toNat + 48 ≤ 2 ^ 64⌝ ∗
        SpqrByteVecOwn m.Block (ptr + 0x48#64) .full auth.rootKey ∗
        SpqrByteVecOwn m.Block (ptr + 0x48#64 + 24#64) .full auth.macKey) ∗
        (SpqrByteVecOwn m.Block ptr .full v0 ∗ SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗
        SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗ ptsToU64 (ptr + 0x78#64) .full epoch ∗
        m.Heap physAvail slotsAvail ∗ ctx)) (by sep_perm) ?_
    rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    have hblk3 : ((|==> ptsToUninit (ptr + 0x48#64) 24) ∗
        SpqrByteVecOwn m.Block (ptr + 0x48#64 + 24#64) .full auth.macKey ∗
        SpqrByteVecOwn m.Block ptr .full v0 ∗ SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗
        SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗ ptsToU64 (ptr + 0x78#64) .full epoch ∗
        m.Heap physAvail slotsAvail ∗ ctx) ⊢
        dropUc5VecBlk m physAvail slotsAvail { tlsBase := 0#64 } ab post 3 [.int .w64 ptr] := by
      refine entails_open_byteVec (ptr + 0x48#64 + 24#64) auth.macKey (by sep_frame; exact Entails.rfl) fun cap_mk buf_mk hle_mk hcap_mk hbnz_mk _ => ?_
      have h48 := bupd_merge_uninit (ptr + 0x48#64) 24 24 (by decide)
      prog_enter; prog_pure_n 2
      rw [show ptr + 96#64 = ptr + 0x48#64 + 24#64 by bv_omega]; prog_steps_block
      by_cases hcmk : cap_mk = 0
      · subst hcmk; simp only [ite_true]; prog_branch_true
        refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (ptr + 0x48#64 + 24#64) _ _ _) ?_
        refine entails_apply_left (by sep_frame; exact Entails.rfl) h48 ?_
        exact Entails.trans (by sep_perm) hblk5
      · simp only [hcmk, ite_false]
        prog_branch_false by exact ofNat64_ne_zero_beq hcmk (by omega)
        prog_enter; prog_pure_n 2
        rw [show ptr + 104#64 = ptr + 0x48#64 + 24#64 + 8#64 by bv_omega]; prog_steps_block
        refine wpProgOps_call_ext_gpr0_bupd (P := dropUc5VecProg) (ext := dropUc5VecExt m physAvail slotsAvail)
          (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
          (F := ptsToU64 (ptr + 0x48#64 + 24#64) .full (BitVec.ofNat 64 cap_mk) ∗
                ptsToU64 (ptr + 0x48#64 + 24#64 + 8#64) .full buf_mk ∗
                ptsToU64 (ptr + 0x48#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
                (|==> ptsToUninit (ptr + 0x48#64) 24) ∗
                SpqrByteVecOwn m.Block ptr .full v0 ∗ SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗
                SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗ ptsToU64 (ptr + 0x78#64) .full epoch ∗ ctx)
          (xs := [buf_mk, BitVec.ofNat 64 cap_mk, 1#64])
          rfl (by simp [dropUc5VecExt]) rfl rfl ?_ ?_
        · exact bupd_finish_ret_perm (by sep_perm)
            (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf_mk 1#64 auth.macKey cap_mk hbnz_mk hle_mk (by omega))
        · dsimp only [deallocPost]; prog_br
          refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (ptr + 0x48#64 + 24#64) _ _ _) ?_
          refine entails_apply_left (by sep_frame; exact Entails.rfl) h48 ?_
          exact Entails.trans (by sep_perm) hblk5
    refine entails_open_byteVec (ptr + 0x48#64) auth.rootKey (by sep_frame; exact Entails.rfl) fun cap_rk buf_rk hle_rk hcap_rk hbnz_rk _ => ?_
    prog_enter; prog_steps_block
    prog_branch_false by exact ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide)
    prog_enter; prog_steps_block
    by_cases hcrk : cap_rk = 0
    · subst hcrk; simp only [ite_true]; prog_branch_true
      refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (ptr + 0x48#64) _ _ _) ?_
      exact Entails.trans (by sep_perm) hblk3
    · simp only [hcrk, ite_false]
      prog_branch_false by exact ofNat64_ne_zero_beq hcrk (by omega)
      prog_enter; prog_pure_n 2
      rw [show ptr + 80#64 = ptr + 0x48#64 + 8#64 by bv_omega]; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (P := dropUc5VecProg) (ext := dropUc5VecExt m physAvail slotsAvail)
        (preFn := deallocPre m.Heap m.Block physAvail slotsAvail) (postFn := deallocPost m.Heap physAvail slotsAvail)
        (F := ptsToU64 (ptr + 0x48#64) .full (BitVec.ofNat 64 cap_rk) ∗
              ptsToU64 (ptr + 0x48#64 + 8#64) .full buf_rk ∗
              ptsToU64 (ptr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
              SpqrByteVecOwn m.Block (ptr + 0x48#64 + 24#64) .full auth.macKey ∗
              SpqrByteVecOwn m.Block ptr .full v0 ∗ SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗
              SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗ ptsToU64 (ptr + 0x78#64) .full epoch ∗ ctx)
        (xs := [buf_rk, BitVec.ofNat 64 cap_rk, 1#64])
        rfl (by simp [dropUc5VecExt]) rfl rfl ?_ ?_
      · exact bupd_finish_ret_perm (by sep_perm)
          (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail buf_rk 1#64 auth.rootKey cap_rk hbnz_rk hle_rk (by omega))
      · dsimp only [deallocPost]; prog_br
        refine entails_apply_left (by sep_frame; exact Entails.rfl) (bupd_uninit_vec_hdr24 (ptr + 0x48#64) _ _ _) ?_
        exact Entails.trans (by sep_perm) hblk3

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

end LibsignalBinary.Proofs.Spqr.ProtoDropPb
