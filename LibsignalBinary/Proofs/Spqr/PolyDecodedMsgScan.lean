/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgExit -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` Bucket-Length Scan (`PolyDecodedMsgScan`)

Proves the `collectPointsVecs` bucket-length scan (`0x80 .. 0x160 / 0x120`, including the inner
fast-skip loop `0xa0 .. 0xbc` and shared push tail `0x104 .. 0x11c`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScan

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp pure_sepConj_intro_left
  sepExists_intro sepExists_sepConj_left ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface)
open CryptoVerification.LibsignalSpqrV1 (Pt SortedSetPt PolyDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrOptByteVecOwn SortedSetSliceOwn ptListLeBytes)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (collectPointsVecsPure
  collectPointsVecsPure_true_fst SpqrPolyDecodedMsgPlacement SortedSetPtWithPtr
  SortedSetSliceWithPtrs sortedSetSliceWithPtrs_focus PtRefSliceOwn ptRefSliceOwn_append)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop (u64_pair_eq bv_add_ofNat_add
  SavedRegs720 AbiPostGoal reaches_frame_regs)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgExit (ScanConstRegs ScanFrame
  scan_ret_none_from_120)

/-! ## 1. Arithmetic & Slot-Header Focusing Helpers -/

theorem madd24_eq (base : BitVec 64) (idx : Nat) :
    base + BitVec.ofNat 64 idx * 24#64 = base + BitVec.ofNat 64 (idx * 24) := by
  rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul]

private theorem collectPointsVecsPure_acc_indep (dec : PolyDecoder) :
    ∀ (rem idx : Nat) (rn : Bool) (a1 a2 : List (List Pt)),
      (collectPointsVecsPure dec idx rem rn a1).1 = (collectPointsVecsPure dec idx rem rn a2).1
  | 0, _, _, _, _ => rfl
  | r + 1, idx, rn, a1, a2 => by
    simp only [collectPointsVecsPure]; split <;> exact collectPointsVecsPure_acc_indep dec r (idx + 1) _ _ _

theorem cinc_nec_eq (dec : PolyDecoder) (idx : Nat) (_hidx : idx < 16) (_h64 : dec.ptsNeeded < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 (dec.ptsNeeded % 16) ≤ BitVec.ofNat 64 idx) = true
     then BitVec.ofNat 64 (dec.ptsNeeded / 16)
     else BitVec.ofNat 64 (dec.ptsNeeded / 16) + 1#64) =
    BitVec.ofNat 64 (dec.necessaryPoints idx) := by
  have hm1 : (dec.ptsNeeded % 16) % 2 ^ 64 = dec.ptsNeeded % 16 := Nat.mod_eq_of_lt (by omega)
  have hm2 : idx % 2 ^ 64 = idx := Nat.mod_eq_of_lt (by omega)
  dsimp only [PolyDecoder.necessaryPoints]
  simp only [BitVec.le_def, BitVec.toNat_ofNat, hm1, hm2]
  by_cases hlt : idx < dec.ptsNeeded % 16
  · simp [hlt, show ¬ (dec.ptsNeeded % 16 ≤ idx) by omega, ← BitVec.ofNat_add]
  · simp [hlt, show dec.ptsNeeded % 16 ≤ idx by omega]

theorem with_sortedSetSlot_hdr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {selfPtr : BitVec 64} {dq : Dfrac}
    {ss : List SortedSetPt} {bps : List (BitVec 64)} {k : Nat}
    {A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hbp_len : bps.length = ss.length) (hk : k < ss.length)
    (hbnd : selfPtr.toNat + ss.length * 24 ≤ 2 ^ 64)
    (hcont : ∀ (slotBody : SepProp),
      let len := (ss.getD k SortedSetPt.new).vec.length
      len < 2 ^ 63 →
      (ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24 + 8)) dq (bps.getD k 0#64) ∗
        ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24 + 16)) dq (BitVec.ofNat 64 len) ∗ slotBody ⊢
        SortedSetSliceWithPtrs block selfPtr dq ss bps) →
      Reaches onExit pc
        (A ∗ B ∗ (ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24 + 8)) dq (bps.getD k 0#64) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24 + 16)) dq (BitVec.ofNat 64 len) ∗ slotBody ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ (SortedSetSliceWithPtrs block selfPtr dq ss bps ∗ rest)) post := by
  have hfocus := sortedSetSliceWithPtrs_focus block dq ss bps selfPtr k hbp_len hk hbnd
  let slotPtr := selfPtr + BitVec.ofNat 64 (k * 24)
  let s := ss.getD k SortedSetPt.new
  let bp := bps.getD k 0#64
  have ha8 : slotPtr + 8#64 = selfPtr + BitVec.ofNat 64 (k * 24 + 8) := by
    dsimp only [slotPtr]; rw [bv_add_ofNat_add]
  have ha16 : slotPtr + 16#64 = selfPtr + BitVec.ofNat 64 (k * 24 + 16) := by
    dsimp only [slotPtr]; rw [bv_add_ofNat_add]
  refine Reaches.mono_pre
    (P' := SortedSetPtWithPtr block slotPtr dq s bp ∗
      (A ∗ B ∗ SortedSetSliceWithPtrs block selfPtr dq (ss.take k) (bps.take k) ∗
        SortedSetSliceWithPtrs block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) dq
          (ss.drop (k + 1)) (bps.drop (k + 1)) ∗ rest))
    (by dsimp only [slotPtr, s, bp]; rw [hfocus]; sep_perm) ?_
  unfold SortedSetPtWithPtr
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun hpure => ?_
  have ⟨_, hle, hc63, _⟩ := hpure
  let tailIf := if cap = 0 then emp else ptsTo bp dq (ptListLeBytes s.vec) ∗
    (if dq = .full then ptsToUninit (bp + BitVec.ofNat 64 (s.vec.length * 4)) ((cap - s.vec.length) * 4) ∗
      block bp (cap * 4) else emp)
  let slotBody := ptsToU64 slotPtr dq (BitVec.ofNat 64 cap) ∗ tailIf ∗
    SortedSetSliceWithPtrs block selfPtr dq (ss.take k) (bps.take k) ∗
    SortedSetSliceWithPtrs block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) dq (ss.drop (k + 1)) (bps.drop (k + 1))
  have hrepack : (ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24 + 8)) dq bp ∗
      ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24 + 16)) dq (BitVec.ofNat 64 s.vec.length) ∗ slotBody) ⊢
      SortedSetSliceWithPtrs block selfPtr dq ss bps := by
    rw [← ha8, ← ha16, hfocus]; dsimp only [slotPtr, s, bp, slotBody, tailIf]
    have hpack_pt : (ptsToU64 slotPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) dq bp ∗
        ptsToU64 (slotPtr + 16#64) dq (BitVec.ofNat 64 s.vec.length) ∗ tailIf) ⊢
        SortedSetPtWithPtr block slotPtr dq s bp := by
      unfold SortedSetPtWithPtr; refine Entails.trans ?_ (sepExists_intro _ cap)
      exact pure_sepConj_intro_left hpure (by dsimp only [tailIf]; sep_perm)
    sep_rw [hpack_pt]; sep_perm
  refine Reaches.mono_pre ?_ (hcont slotBody (by dsimp only [s] at hle; omega) hrepack)
  rw [ha8, ha16]; dsimp only [slotBody, tailIf]; sep_perm

/-! ## 2. Push Tail (`0x104`), Inner Skip Loop (`0xa0`), & Outer Scan (`0x80`) -/

private theorem scan_push_from_104 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (selfPtr sretPtr pvBufPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (bps : List (BitVec 64)) (pvRefs : List (BitVec 64 × Nat))
    (j : Nat) (retNone : Bool)
    (physCur slotsCur physFloor slotsFloor stackRem : Nat)
    (restPost : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hsret_align : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64)
    (_hpv_align : pvBufPtr.toNat % 8 = 0) (hpv_bnd : pvBufPtr.toNat + 256 ≤ 2 ^ 64)
    (h16 : dec.pts.length = 16) (hbp16 : bps.length = 16) (hj16 : j < 16) (hpv_le : pvRefs.length ≤ j)
    (hphys_fl : physFloor ≤ physCur) (hslots_fl : slotsFloor ≤ slotsCur)
    (hc : ScanConstRegs rb0 rb_cur selfPtr pvBufPtr dec.ptsNeeded)
    (hx21 : rb_cur.x21 = BitVec.ofNat 64 pvRefs.length)
    (hx25 : rb_cur.x25 = if retNone then 1#64 else 0#64)
    (hx26 : rb_cur.x26 = BitVec.ofNat 64 (j + 1))
    (hx27 : rb_cur.x27 = BitVec.ofNat 64 (dec.necessaryPoints j))
    (hx28 : rb_cur.x28 = bps.getD j 0#64)
    (hnone_goal : retNone = true →
      postGoal = AbiPostGoal rb0 (720 + stackRem)
        (A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn A.Block sretPtr .full none ∗
          SortedSetSliceOwn A.Block selfPtr dqDec dec.pts ∗ restPost))
    (h_more : j + 1 < 16 → ∀ rb_next : MachineRegs,
      ScanConstRegs rb0 rb_next selfPtr pvBufPtr dec.ptsNeeded →
      rb_next.x21 = BitVec.ofNat 64 (pvRefs.length + 1) →
      rb_next.x25 = (if retNone then 1#64 else 0#64) →
      rb_next.x26 = BitVec.ofNat 64 (j + 1) →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x80)
        (ctx ∗ regsOwn rb_next ∗
          ScanFrame A.Heap A.Block rb0 selfPtr sretPtr pvBufPtr dqDec dec bps
            (pvRefs ++ [(bps.getD j 0#64, dec.necessaryPoints j)]) physCur slotsCur stackRem restPost)
        postGoal)
    (h_done_ok : j + 1 = 16 → retNone = false → ∀ rb_done : MachineRegs,
      ScanConstRegs rb0 rb_done selfPtr pvBufPtr dec.ptsNeeded →
      rb_done.x21 = BitVec.ofNat 64 (pvRefs.length + 1) →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x160)
        (ctx ∗ regsOwn rb_done ∗
          ScanFrame A.Heap A.Block rb0 selfPtr sretPtr pvBufPtr dqDec dec bps
            (pvRefs ++ [(bps.getD j 0#64, dec.necessaryPoints j)]) physCur slotsCur stackRem restPost)
        postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x104)
      (ctx ∗ regsOwn rb_cur ∗
        ScanFrame A.Heap A.Block rb0 selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs physCur slotsCur stackRem restPost)
      postGoal := by
  let spF := rb0.sp - 720#64
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hlsl4 : (BitVec.ofNat 64 pvRefs.length) <<< 4 = BitVec.ofNat 64 (pvRefs.length * 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pvRefs.length < 2 ^ 64), Nat.shiftLeft_eq,
      show pvRefs.length * 2 ^ 4 = pvRefs.length * 16 by omega,
      Nat.mod_eq_of_lt (by omega : pvRefs.length * 16 < 2 ^ 64)]
  have hpv_off_toNat : (pvBufPtr + BitVec.ofNat 64 (pvRefs.length * 16)).toNat =
      pvBufPtr.toNat + pvRefs.length * 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hpv_off_align : (pvBufPtr + BitVec.ofNat 64 (pvRefs.length * 16)).toNat % 8 = 0 := by omega
  have hun_split : ptsToUninit (pvBufPtr + BitVec.ofNat 64 (pvRefs.length * 16)) ((16 - pvRefs.length) * 16) =
      (ptsToUninit (pvBufPtr + BitVec.ofNat 64 (pvRefs.length * 16)) 16 ∗
        ptsToUninit (pvBufPtr + BitVec.ofNat 64 ((pvRefs.length + 1) * 16)) ((16 - (pvRefs.length + 1)) * 16)) := by
    rw [show (16 - pvRefs.length) * 16 = 16 + (16 - (pvRefs.length + 1)) * 16 by omega,
      ptsToUninit_add (by omega), bv_add_ofNat_add,
      show pvRefs.length * 16 + 16 = (pvRefs.length + 1) * 16 by omega]
  have hpv_app : (PtRefSliceOwn pvBufPtr pvRefs ∗
      ptsTo (pvBufPtr + BitVec.ofNat 64 (pvRefs.length * 16)) .full
        (leBytes64 (bps.getD j 0#64) ++ leBytes64 (BitVec.ofNat 64 (dec.necessaryPoints j)))) =
      PtRefSliceOwn pvBufPtr (pvRefs ++ [(bps.getD j 0#64, dec.necessaryPoints j)]) := by
    rw [u64_pair_eq, ptRefSliceOwn_append pvRefs [(bps.getD j 0#64, dec.necessaryPoints j)] pvBufPtr
      (by simp; omega)]
    dsimp only [PtRefSliceOwn]; rw [sepConj_emp]
  have hadd1_pv : BitVec.ofNat 64 pvRefs.length + 1#64 = BitVec.ofNat 64 (pvRefs.length + 1) := by
    rw [← BitVec.ofNat_add]
  rcases hc with ⟨hx0, hx19, hx20, hx22, hx23, hx24, hx29, hsp, hd8⟩
  have hrb_eq : rb_cur = { rb_cur with
      x0 := pvBufPtr, x19 := BitVec.ofNat 64 (dec.ptsNeeded / 16), x20 := selfPtr,
      x21 := BitVec.ofNat 64 pvRefs.length, x22 := BitVec.ofNat 64 (dec.ptsNeeded % 16),
      x23 := selfPtr + 0x28#64, x24 := 24#64, x25 := if retNone then 1#64 else 0#64,
      x26 := BitVec.ofNat 64 (j + 1), x27 := BitVec.ofNat 64 (dec.necessaryPoints j),
      x28 := bps.getD j 0#64, x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
    cases rb_cur; simp_all
  dsimp only [ScanFrame, spF] at hspF_toNat hspF_align hun_split ⊢
  rw [hrb_eq, hun_split]; clear hrb_eq
  sym_steps
  rw [hlsl4, hadd1_pv]
  sym_steps; sym_branch hbr_ne16
  · have hj_lt : j + 1 < 16 := by
      by_contra hge; have heq : j + 1 = 16 := by omega
      rw [heq] at hbr_ne16; simp at hbr_ne16
    refine reaches_frame_regs ?_
      (h_more hj_lt _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8⟩ rfl rfl rfl)
    dsimp only [ScanFrame]; simp only [List.length_append, List.length_singleton]
    sep_rw [hpv_app]; sep_perm
  · have hj_eq : j + 1 = 16 := by
      have heq_bv : BitVec.ofNat 64 (j + 1) = 16#64 := by simpa using hbr_ne16
      have ht := congrArg BitVec.toNat heq_bv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      exact ht
    cases retNone with
    | false =>
      sym_steps to 0x160
      refine reaches_frame_regs ?_
        (h_done_ok hj_eq rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8⟩ rfl)
      dsimp only [ScanFrame]; simp only [List.length_append, List.length_singleton]
      sep_rw [hpv_app]; sep_perm
    | true =>
      sym_steps to 0x120
      rw [hnone_goal rfl]
      refine reaches_frame_regs ?_
        (scan_ret_none_from_120 A rb0 _ selfPtr sretPtr pvBufPtr dqDec dec bps
          (pvRefs ++ [(bps.getD j 0#64, dec.necessaryPoints j)])
          physCur slotsCur physFloor slotsFloor stackRem restPost
          hpl hcode hsp0_align hsp0_bnd hsret_align hsret_bnd hst_dealloc hpv_ne hpv_bnd
          h16 hbp16 (by simp; omega) hphys_fl hslots_fl rfl hd8)
      dsimp only [ScanFrame]; simp only [List.length_append, List.length_singleton]
      sep_rw [hpv_app]; sep_perm

private theorem scan_inner_skip_from_a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (rb0 : MachineRegs) (selfPtr sretPtr pvBufPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (bps : List (BitVec 64)) (pvRefs : List (BitVec 64 × Nat))
    (physCur slotsCur physFloor slotsFloor stackRem : Nat)
    (restPost : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (_hself_align : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hsret_align : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64)
    (hpv_align : pvBufPtr.toNat % 8 = 0) (hpv_bnd : pvBufPtr.toNat + 256 ≤ 2 ^ 64)
    (h16 : dec.pts.length = 16) (hpts64 : dec.ptsNeeded < 2 ^ 64) (hbp16 : bps.length = 16)
    (hphys_fl : physFloor ≤ physCur) (hslots_fl : slotsFloor ≤ slotsCur) :
    ∀ (remInner k : Nat) (rb_cur : MachineRegs),
      k + remInner = 15 → pvRefs.length ≤ k →
      ScanConstRegs rb0 rb_cur selfPtr pvBufPtr dec.ptsNeeded →
      rb_cur.x8 = BitVec.ofNat 64 k →
      rb_cur.x9 = selfPtr + BitVec.ofNat 64 ((k + 1) * 24 + 16) →
      rb_cur.x21 = BitVec.ofNat 64 pvRefs.length →
      (∀ (j : Nat) (rb_next : MachineRegs),
        k < j → j + 1 < 16 →
        ScanConstRegs rb0 rb_next selfPtr pvBufPtr dec.ptsNeeded →
        rb_next.x21 = BitVec.ofNat 64 (pvRefs.length + 1) →
        rb_next.x25 = 1#64 →
        rb_next.x26 = BitVec.ofNat 64 (j + 1) →
        Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x80)
          (ctx ∗ regsOwn rb_next ∗
            ScanFrame A.Heap A.Block rb0 selfPtr sretPtr pvBufPtr dqDec dec bps
              (pvRefs ++ [(bps.getD j 0#64, dec.necessaryPoints j)]) physCur slotsCur stackRem restPost)
          (AbiPostGoal rb0 (720 + stackRem)
            (A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn A.Block sretPtr .full none ∗
              SortedSetSliceOwn A.Block selfPtr dqDec dec.pts ∗ restPost))) →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0xa0)
        (ctx ∗ regsOwn rb_cur ∗
          ScanFrame A.Heap A.Block rb0 selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs physCur slotsCur stackRem restPost)
        (AbiPostGoal rb0 (720 + stackRem)
          (A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn A.Block sretPtr .full none ∗
            SortedSetSliceOwn A.Block selfPtr dqDec dec.pts ∗ restPost))
  | 0, k, rb_cur, hsum, hpv_le, hc, hx8, _, _, _ => by
    have hk15 : k = 15 := by omega
    subst hk15
    have hrb8 : rb_cur = { rb_cur with x8 := 15#64 } := by cases rb_cur; simp at hx8; subst hx8; rfl
    rw [hrb8]; sym_steps to 0x120
    exact scan_ret_none_from_120 A rb0 _ selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs
      physCur slotsCur physFloor slotsFloor stackRem restPost
      hpl hcode hsp0_align hsp0_bnd hsret_align hsret_bnd hst_dealloc hpv_ne hpv_bnd
      h16 hbp16 (by omega) hphys_fl hslots_fl hc.hsp hc.hd8
  | remInner + 1, k, rb_cur, hsum, hpv_le, hc, hx8, hx9, hx21, h_resume => by
    let k1 := k + 1
    have hk1_16 : k1 < 16 := by omega
    have hk_ne15 : BitVec.ofNat 64 k ≠ 15#64 := by
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change k = 15 at ht; omega
    have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
    have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
    dsimp only [ScanFrame]
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb_cur ∗
        (SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
          (ptsToUninit (rb0.sp - 720#64) 0x40 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x58#64) .full sretPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x60#64) .full 16#64 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full (BitVec.ofNat 64 pvRefs.length) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x78#64) 0x1f8 ∗
            SavedRegs720 rb0 ∗ StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit sretPtr 24 ∗
            PtRefSliceOwn pvBufPtr pvRefs ∗
            ptsToUninit (pvBufPtr + BitVec.ofNat 64 (pvRefs.length * 16)) ((16 - pvRefs.length) * 16) ∗
            A.Block pvBufPtr 256 ∗ A.Heap physCur slotsCur ∗ restPost)))
      (by sep_perm) ?_
    refine with_sortedSetSlot_hdr (k := k1) (by omega) (by omega) (by omega) fun slotBody _hlen63 hrepack => ?_
    rcases hc with ⟨hx0, hx19, hx20, hx22, hx23, hx24, hx29, hsp, hd8⟩
    have hrb_eq : rb_cur = { rb_cur with
        x0 := pvBufPtr, x8 := BitVec.ofNat 64 k,
        x9 := selfPtr + BitVec.ofNat 64 (k1 * 24 + 16),
        x19 := BitVec.ofNat 64 (dec.ptsNeeded / 16), x20 := selfPtr,
        x21 := BitVec.ofNat 64 pvRefs.length, x22 := BitVec.ofNat 64 (dec.ptsNeeded % 16),
        x23 := selfPtr + 0x28#64, x24 := 24#64, x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
      dsimp only [k1]; cases rb_cur; simp_all
    have hadd_k1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 k1 := by rw [← BitVec.ofNat_add]
    rw [hrb_eq]; clear hrb_eq
    sym_steps; sym_branch hbr_eq15
    · exact False.elim (hk_ne15 (by simpa using hbr_eq15))
    · sym_steps
      simp only [hadd_k1, cinc_nec_eq dec k1 hk1_16 hpts64]
      sym_branch hbr_lo
      · refine reaches_frame_regs ?_
          (scan_inner_skip_from_a0 A rb0 selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs
            physCur slotsCur physFloor slotsFloor stackRem restPost
            hpl hcode hsp0_align hsp0_bnd _hself_align hself_bnd hsret_align hsret_bnd
            hst_dealloc hpv_ne hpv_align hpv_bnd h16 hpts64 hbp16 hphys_fl hslots_fl
            remInner k1 _ (by omega) (by omega)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8⟩ rfl (by dsimp only; congr 2; omega) rfl
            (fun j rb_n hkj hj16 hcn h21n h25n h26n => h_resume j rb_n (by omega) hj16 hcn h21n h25n h26n))
        dsimp only [ScanFrame]; sep_rw [hrepack]; sep_perm
      · have hadd_k2 : BitVec.ofNat 64 k1 + 1#64 = BitVec.ofNat 64 (k1 + 1) := by rw [← BitVec.ofNat_add]
        have hpv_ne16 : BitVec.ofNat 64 pvRefs.length ≠ 16#64 := by
          intro h; have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change pvRefs.length = 16 at ht; omega
        sym_steps
        simp only [hadd_k2, madd24_eq]
        sym_steps; sym_branch hbr_cap
        · refine reaches_frame_regs ?_
            (scan_push_from_104 A rb0 _ selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs k1 true
              physCur slotsCur physFloor slotsFloor stackRem restPost _
              hpl hcode hsp0_align hsp0_bnd hsret_align hsret_bnd hst_dealloc hpv_ne
              hpv_align hpv_bnd h16 hbp16 hk1_16 (by omega) hphys_fl hslots_fl
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8⟩ rfl rfl rfl rfl rfl (fun _ => rfl)
              (fun hj_lt rb_n hcn h21n h25n h26n => h_resume k1 rb_n (by omega) hj_lt hcn h21n h25n h26n)
              (fun _ hfalse => Bool.noConfusion hfalse))
          dsimp only [ScanFrame]; sep_rw [hrepack]; sep_perm
        · exact False.elim (hpv_ne16 (by simpa using hbr_cap))

set_option maxHeartbeats 300000 in
/-- Outer `collectPointsVecs` scan loop (`0x80 .. 0x160 / 0x120`). -/
theorem scan_outer_from_80 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (rb0 : MachineRegs) (selfPtr sretPtr pvBufPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (bps : List (BitVec 64))
    (physCur slotsCur physFloor slotsFloor stackRem : Nat)
    (restPost : SepProp) (optMsg : Option (List (BitVec 8)))
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (_hself_align : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hsret_align : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64)
    (hpv_align : pvBufPtr.toNat % 8 = 0) (hpv_bnd : pvBufPtr.toNat + 256 ≤ 2 ^ 64)
    (h16 : dec.pts.length = 16) (hpts64 : dec.ptsNeeded < 2 ^ 64) (hbp16 : bps.length = 16)
    (hphys_fl : physFloor ≤ physCur) (hslots_fl : slotsFloor ≤ slotsCur)
    (hnone_iff : (collectPointsVecsPure dec 0 16 false []).1 = true → optMsg = none)
    (h_all_ok : (collectPointsVecsPure dec 0 16 false []).1 = false →
      ∀ (pvRefs : List (BitVec 64 × Nat)) (rb_done : MachineRegs),
        pvRefs.length = 16 →
        (∀ k < 16, pvRefs.getD k (0#64, 0) = (bps.getD k 0#64, dec.necessaryPoints k)) →
        ScanConstRegs rb0 rb_done selfPtr pvBufPtr dec.ptsNeeded →
        Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x160)
          (ctx ∗ regsOwn rb_done ∗
            ScanFrame A.Heap A.Block rb0 selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs physCur slotsCur stackRem restPost)
          (AbiPostGoal rb0 (720 + stackRem)
            (A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn A.Block sretPtr .full optMsg ∗
              SortedSetSliceOwn A.Block selfPtr dqDec dec.pts ∗ restPost))) :
    ∀ (remOuter i : Nat) (retNone : Bool) (pvRefs : List (BitVec 64 × Nat)) (rb_cur : MachineRegs),
      i < 16 → 16 - i ≤ remOuter → pvRefs.length ≤ i →
      (retNone = true → (collectPointsVecsPure dec 0 16 false []).1 = true) →
      (retNone = false → pvRefs.length = i ∧
        (∀ k < i, pvRefs.getD k (0#64, 0) = (bps.getD k 0#64, dec.necessaryPoints k)) ∧
        ∀ acc, (collectPointsVecsPure dec 0 16 false []).1 =
          (collectPointsVecsPure dec i (16 - i) false acc).1) →
      ScanConstRegs rb0 rb_cur selfPtr pvBufPtr dec.ptsNeeded →
      rb_cur.x21 = BitVec.ofNat 64 pvRefs.length →
      rb_cur.x25 = (if retNone then 1#64 else 0#64) →
      rb_cur.x26 = BitVec.ofNat 64 i →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x80)
        (ctx ∗ regsOwn rb_cur ∗
          ScanFrame A.Heap A.Block rb0 selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs physCur slotsCur stackRem restPost)
        (AbiPostGoal rb0 (720 + stackRem)
          (A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn A.Block sretPtr .full optMsg ∗
            SortedSetSliceOwn A.Block selfPtr dqDec dec.pts ∗ restPost)) := by
  intro remOuter
  induction remOuter with
  | zero => intro i _ _ _ hi16 hrem; omega
  | succ remOuter ih =>
    intro i retNone pvRefs rb_cur hi16 hrem hpv_le hrn_true hrn_false hc hx21 hx25 hx26
    have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
    have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
    dsimp only [ScanFrame]
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb_cur ∗
        (SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
          (ptsToUninit (rb0.sp - 720#64) 0x40 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x58#64) .full sretPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x60#64) .full 16#64 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full (BitVec.ofNat 64 pvRefs.length) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x78#64) 0x1f8 ∗
            SavedRegs720 rb0 ∗ StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit sretPtr 24 ∗
            PtRefSliceOwn pvBufPtr pvRefs ∗
            ptsToUninit (pvBufPtr + BitVec.ofNat 64 (pvRefs.length * 16)) ((16 - pvRefs.length) * 16) ∗
            A.Block pvBufPtr 256 ∗ A.Heap physCur slotsCur ∗ restPost)))
      (by sep_perm) ?_
    refine with_sortedSetSlot_hdr (k := i) (by omega) (by omega) (by omega) fun slotBody hlen63 hrepack => ?_
    rcases hc with ⟨hx0, hx19, hx20, hx22, hx23, hx24, hx29, hsp, hd8⟩
    have hrb_eq : rb_cur = { rb_cur with
        x0 := pvBufPtr, x19 := BitVec.ofNat 64 (dec.ptsNeeded / 16), x20 := selfPtr,
        x21 := BitVec.ofNat 64 pvRefs.length, x22 := BitVec.ofNat 64 (dec.ptsNeeded % 16),
        x23 := selfPtr + 0x28#64, x24 := 24#64, x25 := if retNone then 1#64 else 0#64,
        x26 := BitVec.ofNat 64 i, x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
      cases rb_cur; simp_all
    rw [hrb_eq]; clear hrb_eq
    sym_steps
    simp only [madd24_eq, cinc_nec_eq dec i hi16 hpts64]
    sym_steps; sym_branch hbr_hs
    · have hge_nec : dec.necessaryPoints i ≤ (dec.pts.getD i SortedSetPt.new).vec.length := by
        have hle_bv : BitVec.ofNat 64 (dec.necessaryPoints i) ≤
            BitVec.ofNat 64 (dec.pts.getD i SortedSetPt.new).vec.length := by simpa using hbr_hs
        have hnec64 : dec.necessaryPoints i < 2 ^ 64 := by
          dsimp [PolyDecoder.necessaryPoints]; split <;> omega
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hnec64, Nat.mod_eq_of_lt (by omega)] at hle_bv
        exact hle_bv
      have hadd_i1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [← BitVec.ofNat_add]
      have hpv_ne16 : BitVec.ofNat 64 pvRefs.length ≠ 16#64 := by
        intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change pvRefs.length = 16 at ht; omega
      sym_steps; simp only [hadd_i1, madd24_eq]; sym_steps; sym_branch hbr_eq16
      · exact False.elim (hpv_ne16 (by simpa using hbr_eq16))
      · have hrn_f_step : retNone = false →
            (pvRefs ++ [(bps.getD i 0#64, dec.necessaryPoints i)]).length = i + 1 ∧
            (∀ k < i + 1, (pvRefs ++ [(bps.getD i 0#64, dec.necessaryPoints i)]).getD k (0#64, 0) =
              (bps.getD k 0#64, dec.necessaryPoints k)) ∧
            ∀ acc, (collectPointsVecsPure dec 0 16 false []).1 =
              (collectPointsVecsPure dec (i + 1) (16 - (i + 1)) false acc).1 := by
          intro hrf
          obtain ⟨hlen_i, hget_i, hcol_i⟩ := hrn_false hrf
          refine ⟨by simp [hlen_i], fun k hk => ?_, fun acc => ?_⟩
          · by_cases hki : k < i
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
              exact hget_i k hki
            · have hk_eq : k = i := by omega
              subst hk_eq; simp [List.getD_eq_getElem?_getD, hlen_i]
          · rw [hcol_i [], show 16 - i = (16 - (i + 1)) + 1 by omega]
            simp only [collectPointsVecsPure, SortedSetPt.len,
              show ¬ ((dec.pts.getD i SortedSetPt.new).vec.length < dec.necessaryPoints i) by omega,
              ↓reduceIte]
            exact collectPointsVecsPure_acc_indep dec _ _ _ _ _
        refine reaches_frame_regs ?_
          (scan_push_from_104 A rb0 _ selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs i retNone
            physCur slotsCur physFloor slotsFloor stackRem restPost _
            hpl hcode hsp0_align hsp0_bnd hsret_align hsret_bnd hst_dealloc hpv_ne
            hpv_align hpv_bnd h16 hbp16 hi16 hpv_le hphys_fl hslots_fl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8⟩ rfl rfl rfl rfl rfl
            (fun hrt => by rw [hnone_iff (hrn_true hrt)])
            (fun hi_lt rb_n hcn h21n h25n h26n =>
              ih (i + 1) retNone _ rb_n hi_lt (by omega) (by simp; omega) hrn_true hrn_f_step hcn
                (by simpa using h21n) h25n h26n)
            (fun hi_eq hrf rb_d hcd _ => by
              obtain ⟨hlen16, hget16, hcol16⟩ := hrn_f_step hrf
              have hfst_f : (collectPointsVecsPure dec 0 16 false []).1 = false := by
                rw [hcol16 [], hi_eq]; rfl
              exact h_all_ok hfst_f _ rb_d (by omega) (by simpa [hi_eq] using hget16) hcd))
        dsimp only [ScanFrame]; sep_rw [hrepack]; sep_perm
    · have hlt_nec : (dec.pts.getD i SortedSetPt.new).vec.length < dec.necessaryPoints i := by
        have hnle : ¬ (BitVec.ofNat 64 (dec.necessaryPoints i) ≤
            BitVec.ofNat 64 (dec.pts.getD i SortedSetPt.new).vec.length) := by simpa using hbr_hs
        have hnec64 : dec.necessaryPoints i < 2 ^ 64 := by
          dsimp [PolyDecoder.necessaryPoints]; split <;> omega
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hnec64, Nat.mod_eq_of_lt (by omega)] at hnle
        omega
      have hfst_true : (collectPointsVecsPure dec 0 16 false []).1 = true := by
        cases retNone with
        | true => exact hrn_true rfl
        | false =>
          obtain ⟨_, _, hcol_i⟩ := hrn_false rfl
          rw [hcol_i [], show 16 - i = (15 - i) + 1 by omega]
          simp only [collectPointsVecsPure, SortedSetPt.len, hlt_nec, ↓reduceIte,
            collectPointsVecsPure_true_fst]
      rw [hnone_iff hfst_true]
      have hmadd_a0 : (selfPtr + 0x28#64) + BitVec.ofNat 64 i * 24#64 =
          selfPtr + BitVec.ofNat 64 ((i + 1) * 24 + 16) := by
        rw [madd24_eq, bv_add_ofNat_add]; congr 2; omega
      sym_steps to 0xa0
      rw [hmadd_a0]
      refine reaches_frame_regs ?_
        (scan_inner_skip_from_a0 A rb0 selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs
          physCur slotsCur physFloor slotsFloor stackRem restPost
          hpl hcode hsp0_align hsp0_bnd _hself_align hself_bnd hsret_align hsret_bnd
          hst_dealloc hpv_ne hpv_align hpv_bnd h16 hpts64 hbp16 hphys_fl hslots_fl
          (15 - i) i _ (by omega) hpv_le ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8⟩ rfl rfl rfl
          (fun j rb_n _hij hj16 hcn h21n h25n h26n => by
            rw [← hnone_iff hfst_true]
            exact ih (j + 1) true _ rb_n hj16 (by omega) (by simp; omega)
              (fun _ => hfst_true) (fun h => Bool.noConfusion h) hcn (by simpa using h21n) h25n h26n))
      dsimp only [ScanFrame]; sep_rw [hrepack]; sep_perm

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScan
