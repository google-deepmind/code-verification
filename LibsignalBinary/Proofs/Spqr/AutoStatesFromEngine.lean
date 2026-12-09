/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbOk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbPack -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil

/-!
# Shared `States::from_pb` Arm Engine (`AutoStatesFromEngine`)

Consolidates shared sub-atom macros (`def_states_subatom`), pure BitVec/byte/slice reassembly
lemmas, `OptEncHeap`/`OptAuthHeap`/`ByteVecHeap`/`OptProtoAuthHeap`/`Ct1SentPBHeap` unpack/repack
combinators, `IteBuf`/`VecProps`, and `ptsTo`/allocation/bupd helpers used across all 11
`StatesFromPbArm*` modules in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8 ptsToU32
  ptsToU64 ptsToUninit regsOwn Reaches emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsTo_nil ptsTo_uninit_of_full
  ptsToUninit_add bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r)
open AtomSep.Pure (readSlice writeSlice readSlice_length)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolyEncoder PolynomialEncoder V1State
  pbToProtoPolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
  ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn OptPolyEncoderPBOwn
  PolynomialEncoderPBOwn UnchunkedCt1SentPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom leBytes64_length
  ptsTo_leBytes64_pair add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in forget_u64 reclaim_ite_buf jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (CsStatesFrame csStatesFrame_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32 ProtoPolyEncHeap
  PolyEncCoreHeap unpack_protoPolyEncoderOwn repack_protoPolyEncoderOwn unpack_polyEncoderTag64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 readSlice_adj_append x28_bytes7_eq ws_split_at15
  truncate8_word32_exact4)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes010_190 sretBytes040_190
  sretBytes048_190 sretBytes060_190 sretBytes090_190)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt flatMap_leBytes32_len
  statesCodeAtomLoaded_subslice)

/-! ## 1. Sub-Atom Slice Declaration Macro -/

/-- Declares a reloc-free private sub-atom slice of `statesFromPbAtom` at byte offset `off` with `nw` words
and proves `CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded atom (shiftStatesAt pl off)`. -/
macro "def_states_subatom" wordsName:ident atomName:ident loadedName:ident
    unitStr:str off:num nw:num words:term : command => `(
  private def $wordsName : List (BitVec 32) := $words
  private def $atomName : CodeAtom :=
    { id := { unit := $unitStr, idx := 0 }, align := 4,
      bytes := ($wordsName).flatMap leBytes32, relocs := [] }
  set_option maxHeartbeats 400000 in
  set_option maxRecDepth 65536 in
  private theorem $loadedName {pl : LinkPlacement} :
      CodeAtomLoaded statesFromPbAtom pl ⊢
        CodeAtomLoaded $atomName (shiftStatesAt pl (BitVec.ofNat 64 $off)) :=
    statesCodeAtomLoaded_subslice (off := $off) (nw := $nw) (by omega) rfl rfl
      (flatMap_leBytes32_len $wordsName) (by decide) (by omega) (by decide)
)

/-! ## 2. Basic Frame, Separation-Logic, & `bupd` Combinators -/

theorem pure_sep_eq (φ : Prop) (Q : SepProp) : (⌜φ⌝ ∗ Q) = (∃ₛ _ : φ, Q) :=
  Entails.antisymm
    (pure_sepConj_elim_left fun h => sepExists_intro (fun _ : φ => Q) h)
    (sepExists_elim fun h => pure_sepConj_intro_left h Entails.rfl)

theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    (hk : ∀ rbCur : MachineRegs, rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

theorem reaches_pure_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} {φ : Prop}
    (hsplit : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hsplit (Reaches.pure_left hk)

theorem sp0_align16_of {sp : BitVec 64} (hal : sp.toNat % 16 = 0) (hbnd : 0x980 ≤ sp.toNat) :
    (sp - 0x980#64).toNat % 16 = 0 := by
  have hsub : (sp - 0x980#64).toNat = sp.toNat - 0x980 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hbnd)]; rfl
  omega

theorem sp0_bound_of {sp : BitVec 64} (hbnd : 0x980 ≤ sp.toNat) :
    (sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 0x980#64).toNat = sp.toNat - 0x980 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hbnd)]; rfl
  omega

theorem cs_call_d8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    {rb0 rb_prev rb_pre : MachineRegs} {d8Val : BitVec 64}
    (h : CsStatesFrame rb0 rb_prev) (hd8 : rb_prev.simd.v8.truncate 64 = d8Val)
    (hcs : CalleeSavedPreserved rb_pre rb)
    (hk : CsStatesFrame rb0 rb → rb.simd.v8.truncate 64 = d8Val → Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post)
    (hp8 : rb_pre.simd.v8.truncate 64 = rb_prev.simd.v8.truncate 64 := by rfl)
    (hp9 : rb_pre.simd.v9.truncate 64 = rb_prev.simd.v9.truncate 64 := by rfl)
    (hp10 : rb_pre.simd.v10.truncate 64 = rb_prev.simd.v10.truncate 64 := by rfl)
    (hp11 : rb_pre.simd.v11.truncate 64 = rb_prev.simd.v11.truncate 64 := by rfl)
    (hp12 : rb_pre.simd.v12.truncate 64 = rb_prev.simd.v12.truncate 64 := by rfl)
    (hp13 : rb_pre.simd.v13.truncate 64 = rb_prev.simd.v13.truncate 64 := by rfl)
    (hp14 : rb_pre.simd.v14.truncate 64 = rb_prev.simd.v14.truncate 64 := by rfl)
    (hp15 : rb_pre.simd.v15.truncate 64 = rb_prev.simd.v15.truncate 64 := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk (csStatesFrame_call h hcs hp9 hp10 hp11 hp12 hp13 hp14 hp15) (hcs.d8_eq.trans (hp8.trans hd8))

theorem open_alloc_post_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rbAl : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (req physAvail slotsAvail : Nat)
    (hperm : P ⊢
      (⌜rbAl.x0 ≠ 0#64 ∧ rbAl.x0.toNat % 16 = 0 ∧
          rbAl.x0.toNat + req ≤ USER_VA_LIMIT ∧
          rbAl.x0.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit rbAl.x0 req ∗ m.Block rbAl.x0 req ∗
        m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R)
    (hk : ∀ dst : BitVec 64, dst = rbAl.x0 → dst ≠ 0#64 → dst.toNat + req ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rbAl ∗
          (ptsToUninit dst req ∗ m.Block dst req ∗
            m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rbAl ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rbAl) hperm)) ?_
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  exact Reaches.exists_left fun ⟨hne, _, _, hbnd⟩ => hk rbAl.x0 rfl hne hbnd

theorem bupd_sep {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))

theorem bupd_uninit_pts (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact ptsTo_uninit_of_full addr bs

theorem bupd_uninit_u64 (addr w : BitVec 64) :
    ptsToU64 addr .full w ⊢ |==> ptsToUninit addr 8 :=
  forget_u64 addr w

theorem bupd_uninit_u8 (addr : BitVec 64) (b : BitVec 8) :
    ptsToU8 addr .full b ⊢ |==> ptsToUninit addr 1 :=
  bupd_uninit_pts addr [b] 1 rfl

theorem bupd_uninit_pair (addr : BitVec 64) {P Q : SepProp} (m n k : Nat)
    (hp : P ⊢ |==> ptsToUninit addr m) (hq : Q ⊢ |==> ptsToUninit (addr + BitVec.ofNat 64 m) n)
    (hk : m + n = k := by decide) (h64 : k ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit addr k := by
  subst hk
  exact Entails.trans (bupd_sep hp hq) (bupd_mono (Entails.of_eq (ptsToUninit_add h64).symm))

theorem merge_pts_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} (b1 b2 : List (BitVec 8))
    (hb1 : b1.length = n1) (hb2 : b2.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsTo_append (by omega), hb1, ha]

theorem merge_uninit_off {base : BitVec 64} (o1 o2 n1 n2 : Nat)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 o1) n1 ∗ ptsToUninit (base + BitVec.ofNat 64 o2) n2) =
      ptsToUninit (base + BitVec.ofNat 64 o1) (n1 + n2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [← ha, ← ptsToUninit_add h64]

theorem bupd_join_u64 (base : BitVec 64) {Q : SepProp} (o n m : Nat) (w : BitVec 64)
    (hq : Q ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 (o + 8)) n)
    (hm : 8 + n = m := by decide) (h64 : m ≤ 2 ^ 64 := by decide) :
    (ptsToU64 (base + BitVec.ofNat 64 o) .full w ∗ Q) ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 o) m := by
  subst hm
  have h2 : (base + BitVec.ofNat 64 o) + 8#64 = base + BitVec.ofNat 64 (o + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [← h2] at hq
  exact bupd_uninit_pair (base + BitVec.ofNat 64 o) 8 n (8 + n) (forget_u64 _ w) hq rfl h64

theorem ptsTo_split8 {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n + 8) (h64 : 8 + n ≤ 2 ^ 64 := by decide) :
    ptsTo addr .full bs = (ptsToU64 addr .full (word64OfBytesLE bs 0) ∗ ptsTo (addr + 8#64) .full (bs.drop 8)) := by
  have hle : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  conv_lhs => rw [← List.take_append_drop 8 bs]
  rw [ptsTo_append (by simp [List.length_take, List.length_drop, hlen]; exact h64),
    show (bs.take 8).length = 8 by simp [List.length_take, hlen], ← hle]; rfl

theorem open_4u64_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32) (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : ∀ w0 w1 w2 w3 : BitVec 64, Reaches onExit pc (ctx ∗ regsOwn rb ∗
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2 ∗
        ptsToU64 (addr + 24#64) .full w3) ∗ R) post) : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  have heq : ptsTo addr .full bs = (ptsToU64 addr .full (word64OfBytesLE bs 0) ∗
      ptsToU64 (addr + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 (addr + 16#64) .full (word64OfBytesLE ((bs.drop 8).drop 8) 0) ∗
      ptsToU64 (addr + 24#64) .full (word64OfBytesLE (((bs.drop 8).drop 8).drop 8) 0)) := by
    rw [ptsTo_split8 (n := 24) hlen, ptsTo_split8 (n := 16) (by simp [List.length_drop, hlen]),
      ptsTo_split8 (n := 8) (by simp [List.length_drop, hlen]),
      ptsTo_split8 (n := 0) (by simp [List.length_drop, hlen]),
      List.eq_nil_of_length_eq_zero (l := ((((bs.drop 8).drop 8).drop 8).drop 8)) (by simp [List.length_drop, hlen]),
      ptsTo_nil]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm
  exact reaches_rw_in (Entails.of_eq heq) hperm (hk _ _ _ _)

theorem open_5u64_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 40) (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : ∀ w0 w1 w2 w3 w4 : BitVec 64, Reaches onExit pc (ctx ∗ regsOwn rb ∗
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2 ∗
        ptsToU64 (addr + 24#64) .full w3 ∗ ptsToU64 (addr + 32#64) .full w4) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine reaches_rw_in (Entails.of_eq (ptsTo_split8 (n := 32) hlen)) hperm ?_
  refine open_4u64_in (addr + 8#64) (bs.drop 8) (by simp [List.length_drop, hlen])
    (by sep_frame; exact Entails.rfl) fun w1 w2 w3 w4 => ?_
  exact jump_join (hk (word64OfBytesLE bs 0) w1 w2 w3 w4)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)

theorem open_6u64_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 48) (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : ∀ w0 w1 w2 w3 w4 w5 : BitVec 64, Reaches onExit pc (ctx ∗ regsOwn rb ∗
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2 ∗
        ptsToU64 (addr + 24#64) .full w3 ∗ ptsToU64 (addr + 32#64) .full w4 ∗
        ptsToU64 (addr + 40#64) .full w5) ∗ R) post) : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine reaches_rw_in (Entails.of_eq (ptsTo_split8 (n := 40) hlen)) hperm ?_
  refine open_5u64_in (addr + 8#64) (bs.drop 8) (by simp [List.length_drop, hlen])
    (by sep_frame; exact Entails.rfl) fun w1 w2 w3 w4 w5 => ?_
  exact jump_join (hk (word64OfBytesLE bs 0) w1 w2 w3 w4 w5)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)

theorem ptsTo_40_to_5u64 (ptr : BitVec 64) (bs : List (BitVec 8))
    (_hbnd : ptr.toNat + 40 ≤ 2 ^ 64) (hlen : bs.length = 40) :
    ptsTo ptr .full bs =
      (ptsToU64 ptr .full (word64OfBytesLE (readSlice bs 0 8) 0) ∗
        ptsToU64 (ptr + 8#64) .full (word64OfBytesLE (readSlice bs 8 8) 0) ∗
        ptsToU64 (ptr + 16#64) .full (word64OfBytesLE (readSlice bs 16 8) 0) ∗
        ptsToU64 (ptr + 24#64) .full (word64OfBytesLE (readSlice bs 24 8) 0) ∗
        ptsToU64 (ptr + 32#64) .full (word64OfBytesLE (readSlice bs 32 8) 0)) := by
  have hbs : bs = readSlice bs 0 8 ++ (readSlice bs 8 8 ++
      (readSlice bs 16 8 ++ (readSlice bs 24 8 ++ readSlice bs 32 8))) := by
    rw [readSlice_adj_append bs 24 8 8 (by omega), readSlice_adj_append bs 16 8 16 (by omega),
      readSlice_adj_append bs 8 8 24 (by omega), readSlice_adj_append bs 0 8 32 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hlen)]
  have hl0 : (readSlice bs 0 8).length = 8 := readSlice_length (by omega)
  have hl8 : (readSlice bs 8 8).length = 8 := readSlice_length (by omega)
  have hl16 : (readSlice bs 16 8).length = 8 := readSlice_length (by omega)
  have hl24 : (readSlice bs 24 8).length = 8 := readSlice_length (by omega)
  have hl32 : (readSlice bs 32 8).length = 8 := readSlice_length (by omega)
  conv_lhs => rw [hbs]
  rw [ptsTo_append (by simp [hl0, hl8, hl16, hl24, hl32]), hl0,
    ptsTo_append (by simp [hl8, hl16, hl24, hl32]), hl8,
    ptsTo_append (by simp [hl16, hl24, hl32]), hl16,
    ptsTo_append (by simp [hl24, hl32]), hl24]
  dsimp only [ptsToU64]
  rw [leBytes64_word64_readSlice8 bs 0 (by omega), leBytes64_word64_readSlice8 bs 8 (by omega),
    leBytes64_word64_readSlice8 bs 16 (by omega), leBytes64_word64_readSlice8 bs 24 (by omega),
    leBytes64_word64_readSlice8 bs 32 (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

/-! ## 3. Shared Pure BitVec, Byte, & Slice Reassembly Lemmas -/

theorem polyEncTag64_ne_two (enc : PolyEncoder) : (polyEncTag64 enc != 2#64) = true := by
  unfold polyEncTag64; cases enc.s <;> rfl

theorem polyEncTag64_trunc32 (enc : PolyEncoder) :
    (polyEncTag64 enc).truncate 32 = polyEncTag32 enc := by
  unfold polyEncTag64 polyEncTag32; cases enc.s <;> rfl

theorem zext64_trunc8 (b : BitVec 8) : (BitVec.zeroExtend 64 b).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

theorem leBytes32_zext32_getD0 (b : BitVec 8) :
    (leBytes32 (b.zeroExtend 32)).getD 0 0#8 = b := by
  have htr : (b.zeroExtend 32).extractLsb' 0 8 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi, show i < 32 by omega]
  dsimp only [leBytes32, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, htr]

theorem x28_word_eq (a0 : BitVec 32) (a1 : BitVec 16) (a2 : BitVec 8) :
    BitVec.zeroExtend 64 a0 |||
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 a1 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 a2 <<< 16))) <<< 32 =
    a0.zeroExtend 64 ||| ((a1.zeroExtend 32 ||| (a2.zeroExtend 32 <<< 16)).zeroExtend 64 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi64, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · have hsub32 : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    simp [h32, hsub32, hsub64]

theorem ws_split_at7 (wA b7 wB : List (BitVec 8))
    (hwA : wA.length = 8) (hb7 : b7.length = 7) (hwB : wB.length = 8) :
    writeSlice wA 7 (readSlice wB 0 1) ++ writeSlice b7 0 (readSlice wB 1 7) = wA.take 7 ++ wB := by
  have hr1 : (readSlice wB 0 1).length = 1 := readSlice_length (by omega)
  have hr7 : (readSlice wB 1 7).length = 7 := readSlice_length (by omega)
  have hwa : writeSlice wA 7 (readSlice wB 0 1) = wA.take 7 ++ readSlice wB 0 1 := by
    unfold writeSlice; rw [hr1, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hwb : writeSlice b7 0 (readSlice wB 1 7) = readSlice wB 1 7 := by
    unfold writeSlice; rw [List.take_zero, List.nil_append, Nat.zero_add, hr7,
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hread : readSlice wB 0 1 ++ readSlice wB 1 7 = wB := by
    rw [readSlice_adj_append wB 0 1 7 (by omega)]
    unfold readSlice; rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hwa, hwb, List.append_assoc, hread]

theorem writeSlice_0_then_15_of_23 (b23 s16 s8 : List (BitVec 8))
    (hb : b23.length = 23) (h16 : s16.length = 16) (h8 : s8.length = 8) :
    writeSlice (writeSlice b23 0 s16) 15 s8 = s16.take 15 ++ s8 := by
  unfold writeSlice
  simp only [List.take_zero, List.nil_append, Nat.zero_add, h16, h8]
  rw [List.take_append_of_le_length (by omega),
    List.drop_of_length_le (by simp [h16, hb]), List.append_nil]

theorem writeSlice_7_then_0_of_15 (b15 s8_hi s8_lo : List (BitVec 8))
    (hb : b15.length = 15) (hhi : s8_hi.length = 8) (hlo : s8_lo.length = 8) :
    writeSlice (writeSlice b15 7 s8_hi) 0 s8_lo = s8_lo ++ s8_hi.drop 1 := by
  unfold writeSlice
  simp only [List.take_zero, List.nil_append, Nat.zero_add, hhi, hlo, Nat.reduceAdd]
  rw [show List.drop 15 b15 = [] from List.drop_of_length_le (by omega), List.append_nil]
  rcases b15 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hb)
  rfl

theorem byte_getD_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(readSlice bs off 1).getD 0 0#8] = readSlice bs off 1 := by
  have hl : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases hr : readSlice bs off 1 with _ | ⟨b0, _ | _⟩ <;> simp [hr] at hl ⊢

theorem zext_trunc8_slice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [BitVec.truncate 8 (BitVec.zeroExtend 64 ((readSlice bs off 1).getD 0 0#8))] = readSlice bs off 1 := by
  rw [zext64_trunc8]; exact byte_getD_readSlice1 bs off h

theorem leBytes32_zext8_slice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(leBytes32 (BitVec.zeroExtend 32 ((readSlice bs off 1).getD 0 0#8))).getD 0 0#8] = readSlice bs off 1 := by
  rw [leBytes32_zext32_getD0]; exact byte_getD_readSlice1 bs off h

theorem u64_reassemble_0680 (w : BitVec 64) :
    BitVec.zeroExtend 64 ((readSlice (leBytes64 w) 0 1).getD 0 0#8) |||
      ((BitVec.zeroExtend 64 (word32OfBytesLE (readSlice (leBytes64 w) 1 4) 0) |||
        (BitVec.zeroExtend 64
          ((word16OfBytesLE (readSlice (leBytes64 w) 5 2) 0).zeroExtend 32 |||
            (((readSlice (leBytes64 w) 7 1).getD 0 0#8).zeroExtend 32 <<< 16)) <<< 32)) <<< 8) = w := by
  dsimp only [leBytes64, readSlice, List.drop, List.take, List.getD, Option.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, word16OfBytesLE, word32OfBytesLE]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and]
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨
      (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ 56 ≤ i by omega) with
    h | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hlo <;>
  · repeat (first
      | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and] | rw [Bool.and_true] | rw [Bool.and_false]
      | rw [Bool.true_or] | rw [Bool.false_or] | rw [Bool.or_true] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    (try split_ifs) <;> repeat (first | rw [Bool.false_or] | rw [Bool.or_false])
    all_goals first | omega | rfl | (apply congrArg; omega)

theorem pack_u64_7_parts (w32 : BitVec 32) (w16 : BitVec 16) (b6 : BitVec 8) :
    let w := BitVec.zeroExtend 64 w32 |||
      (BitVec.zeroExtend 64 (w16.zeroExtend 32 ||| (b6.zeroExtend 32 <<< 16)) <<< 32)
    w.truncate 32 = w32 ∧ (w >>> 32).truncate 16 = w16 ∧ (w >>> 48).truncate 8 = b6 := by
  have hz1 : ∀ i : Nat, w32.getLsbD (32 + i) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  have hz2 : ∀ i : Nat, w32.getLsbD (48 + i) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  have hz3 : ∀ i : Nat, w16.getLsbD (48 + i - 32) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    repeat (first
      | rw [hz1] | rw [hz2] | rw [hz3]
      | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and] | rw [Bool.and_true] | rw [Bool.and_false]
      | rw [Bool.true_or] | rw [Bool.false_or] | rw [Bool.or_true] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    try (apply congrArg; omega))

theorem pack_x28_bytes7 (bs : List (BitVec 8)) (off : Nat) (h : off + 7 ≤ bs.length) :
    (leBytes64
      (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs off 4) 0) |||
        (BitVec.zeroExtend 64
          ((word16OfBytesLE (readSlice bs (off + 4) 2) 0).zeroExtend 32 |||
            (((readSlice bs (off + 6) 1).getD 0 0#8).zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      readSlice bs off 7 := by
  rw [← x28_bytes7_eq]
  obtain ⟨ht32, ht16, ht8⟩ := pack_u64_7_parts
    (word32OfBytesLE (readSlice bs off 4) 0)
    (word16OfBytesLE (readSlice bs (off + 4) 2) 0)
    ((readSlice bs (off + 6) 1).getD 0 0#8)
  have hr4 : leBytes32 (word32OfBytesLE (readSlice bs off 4) 0) = readSlice bs off 4 := by
    have hl : (readSlice bs off 4).length = 4 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  have hr2 : leBytes16 (word16OfBytesLE (readSlice bs (off + 4) 2) 0) = readSlice bs (off + 4) 2 := by
    have hl : (readSlice bs (off + 4) 2).length = 2 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  rw [ht32, ht16, ht8, hr4, hr2, byte_getD_readSlice1 bs (off + 6) (by omega),
    readSlice_adj_append bs off 4 2 (by omega), readSlice_adj_append bs off 6 1 (by omega)]

theorem pack_x28_bytes7_slices (b4 b2 : List (BitVec 8)) (b1 : BitVec 8)
    (hb4 : b4.length = 4) (hb2 : b2.length = 2) :
    (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE b4 0) |||
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word16OfBytesLE b2 0) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 <<< 16))) <<< 32))).take 7 = b4 ++ b2 ++ [b1] := by
  rw [x28_word_eq, ← x28_bytes7_eq]
  obtain ⟨ht32, ht16, ht8⟩ := pack_u64_7_parts (word32OfBytesLE b4 0) (word16OfBytesLE b2 0) b1
  rw [ht32, ht16, ht8, AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
    AtomSep.Pure.leBytes16_word16OfBytesLE (by omega)]
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hb4), List.take_of_length_le (Nat.le_of_eq hb2)]

theorem src48_slices_eq (src48 : List (BitVec 8)) (h : src48.length = 48) :
    [(readSlice src48 0 1).getD 0 0#8] ++ ((readSlice src48 1 16).take 15 ++ readSlice src48 16 8) ++
      readSlice src48 24 16 ++ readSlice src48 40 8 = src48 := by
  have ht15 : (readSlice src48 1 16).take 15 = readSlice src48 1 15 := by
    unfold readSlice; simp [List.take_take]
  rw [byte_getD_readSlice1 src48 0 (by omega), ht15,
    readSlice_adj_append src48 1 15 8 (by omega), readSlice_adj_append src48 0 1 23 (by omega),
    readSlice_adj_append src48 0 24 16 (by omega), readSlice_adj_append src48 0 40 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]

theorem s360_slices_eq (mid376 u377 u38f : List (BitVec 8))
    (hmid : mid376.length = 376) (hu377 : u377.length = 9) (hu38f : u38f.length = 1) :
    let s360 := (readSlice mid376 73 16 ++ (readSlice mid376 88 8).drop 1) ++
      (u377 ++ (((readSlice mid376 49 8).take 7 ++ readSlice mid376 56 8) ++ u38f))
    s360.length = 0x30 ∧ s360.take 23 = readSlice mid376 73 23 ∧ readSlice s360 0x20 15 = readSlice mid376 49 15 := by
  intro s360
  have h73 : readSlice mid376 73 16 ++ (readSlice mid376 88 8).drop 1 = readSlice mid376 73 23 := by
    have hd : (readSlice mid376 88 8).drop 1 = readSlice mid376 89 7 := by
      unfold readSlice; rw [List.drop_take, List.drop_drop]
    rw [hd, readSlice_adj_append mid376 73 16 7 (by omega)]
  have h49 : (readSlice mid376 49 8).take 7 ++ readSlice mid376 56 8 = readSlice mid376 49 15 := by
    have ht : (readSlice mid376 49 8).take 7 = readSlice mid376 49 7 := by unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append mid376 49 7 8 (by omega)]
  have hl23 : (readSlice mid376 73 23).length = 23 := readSlice_length (by omega)
  have hl15 : (readSlice mid376 49 15).length = 15 := readSlice_length (by omega)
  dsimp only [s360]; rw [h73, h49]
  refine ⟨by simp [hl23, hu377, hl15, hu38f],
    by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)], ?_⟩
  rw [← List.append_assoc (readSlice mid376 73 23) u377]
  change List.take 15 (List.drop 32 ((readSlice mid376 73 23 ++ u377) ++ (readSlice mid376 49 15 ++ u38f))) =
    readSlice mid376 49 15
  rw [List.drop_append]
  simp [List.drop_eq_nil_of_le (show 32 ≥ (readSlice mid376 73 23 ++ u377).length by simp [hl23, hu377]),
    hl23, hu377, List.take_append_of_le_length (Nat.le_of_eq hl15.symm), List.take_of_length_le (Nat.le_of_eq hl15)]

theorem merge_s250_stack (sp0 : BitVec 64) (u250 mid376 : List (BitVec 8))
    (hu250 : u250.length = 0x20) (hmid : mid376.length = 376) :
    (ptsTo (sp0 + 0x250#64) .full u250 ∗ ptsTo (sp0 + 0x270#64) .full (readSlice mid376 96 16 ++ readSlice mid376 112 16) ∗
      ptsTo (sp0 + 0x290#64) .full (readSlice mid376 128 16) ∗
      ptsTo (sp0 + 0x2a0#64) .full (readSlice mid376 144 16 ++ readSlice mid376 160 16) ∗
      ptsTo (sp0 + 0x2c0#64) .full (readSlice mid376 176 16 ++ readSlice mid376 192 16) ∗
      ptsTo (sp0 + 0x2e0#64) .full (readSlice mid376 208 16 ++ readSlice mid376 224 16) ∗
      ptsTo (sp0 + 0x300#64) .full (readSlice mid376 240 16 ++ readSlice mid376 256 16) ∗
      ptsTo (sp0 + 0x320#64) .full (readSlice mid376 272 16) ∗ ptsTo (sp0 + 0x330#64) .full (readSlice mid376 288 32) ∗
      ptsTo (sp0 + 0x350#64) .full (readSlice mid376 320 8)) = ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice mid376 96 232) := by
  have step (o1 o2 off n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : off + n1 + n2 ≤ 376 := by decide) :
      (ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid376 off n1) ∗
        ptsTo (sp0 + BitVec.ofNat 64 o2) .full (readSlice mid376 (off + n1) n2)) =
        ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid376 off (n1 + n2)) := by
    rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
      readSlice_adj_append mid376 off n1 n2 (by omega)]
  rw [readSlice_adj_append mid376 96 16 16 (by omega), readSlice_adj_append mid376 144 16 16 (by omega),
    readSlice_adj_append mid376 176 16 16 (by omega), readSlice_adj_append mid376 208 16 16 (by omega),
    readSlice_adj_append mid376 240 16 16 (by omega), step 0x330 0x350 288 32 8, step 0x320 0x330 272 16 40,
    step 0x300 0x320 240 32 56, step 0x2e0 0x300 208 32 88, step 0x2c0 0x2e0 176 32 120,
    step 0x2a0 0x2c0 144 32 152, step 0x290 0x2a0 128 16 184, step 0x270 0x290 96 32 200,
    merge_pts_off (base := sp0) (o1 := 0x250) (o2 := 0x270) (n1 := 32) (n2 := 232) _ _ hu250 (readSlice_length (by omega))]

theorem u64_pair32_eq (ptr : BitVec 64) (a b : BitVec 32) :
    (ptsToU32 ptr .full a ∗ ptsToU32 (ptr + 4#64) .full b) =
      ptsToU64 ptr .full (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0) := by
  have hle : leBytes64 (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0) = leBytes32 a ++ leBytes32 b := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [leBytes32]), List.drop_zero,
      List.take_of_length_le (by simp [leBytes32])]
  change (ptsTo ptr .full (leBytes32 a) ∗ ptsTo (ptr + 4#64) .full (leBytes32 b)) =
    ptsTo ptr .full (leBytes64 (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0))
  rw [hle, ptsTo_append (by simp [leBytes32]), show (leBytes32 a).length = 4 from rfl]

theorem u64_u8_pad7_eq (ptr : BitVec 64) (b0 : BitVec 8) (pad7 : List (BitVec 8)) (hpad : pad7.length = 7) :
    (ptsToU8 ptr .full b0 ∗ ptsTo (ptr + 1#64) .full pad7) = ptsToU64 ptr .full (word64OfBytesLE (b0 :: pad7) 0) ∧
    (word64OfBytesLE (b0 :: pad7) 0).truncate 8 = b0 := by
  have hle : leBytes64 (word64OfBytesLE (b0 :: pad7) 0) = b0 :: pad7 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [hpad])]
    simp [List.take_of_length_le (show (b0 :: pad7).length ≤ 8 by simp [hpad])]
  refine ⟨?_, Option.some.inj (rfl.trans (by rw [hle]; rfl : (leBytes64 (word64OfBytesLE (b0 :: pad7) 0))[0]? = some b0))⟩
  change (ptsTo ptr .full [b0] ∗ ptsTo (ptr + 1#64) .full pad7) = ptsTo ptr .full (leBytes64 (word64OfBytesLE (b0 :: pad7) 0))
  rw [hle, show (b0 :: pad7) = [b0] ++ pad7 from rfl, ptsTo_append (by simp [hpad])]; rfl

theorem word64_append_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by
  have hl : (leBytes64 a).length = 8 := leBytes64_length a
  conv_rhs => rw [← AtomSep.Pure.word64OfBytesLE_leBytes64 a]
  unfold word64OfBytesLE word32OfBytesLE
  simp [List.getD, hl]

theorem word64_append_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by
  have hl : (leBytes64 a).length = 8 := leBytes64_length a
  have hlb : (leBytes64 b).length = 8 := leBytes64_length b
  conv_rhs => rw [← AtomSep.Pure.word64OfBytesLE_leBytes64 b]
  unfold word64OfBytesLE word32OfBytesLE
  simp [List.getD, hl, hlb]

theorem word64_readSlice16_0 (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 8) 0 = a := by
  have hl : (leBytes64 a).length = 8 := leBytes64_length a
  have hr : readSlice (leBytes64 a ++ leBytes64 b) 0 8 = leBytes64 a := by
    unfold readSlice; rw [List.drop_zero, List.take_append_of_le_length (Nat.le_of_eq hl.symm),
      List.take_of_length_le (Nat.le_of_eq hl)]
  rw [hr, AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem word64_readSlice16_8 (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 8 8) 0 = b := by
  have hl : (leBytes64 a).length = 8 := leBytes64_length a
  have hl2 : (leBytes64 b).length = 8 := leBytes64_length b
  have hr : readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := by
    unfold readSlice; rw [List.drop_append_of_le_length (Nat.le_of_eq hl.symm),
      List.drop_of_length_le (Nat.le_of_eq hl), List.nil_append, List.take_of_length_le (Nat.le_of_eq hl2)]
  rw [hr, AtomSep.Pure.word64OfBytesLE_leBytes64]

/-! ## 4. Shared `VecProps`, `IteBuf`, `OptEncHeap`, `OptAuthHeap`, & Relocation Helpers -/

structure VecProps (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : Prop where
  hle  : bs.length ≤ cap
  hc63 : cap < 2 ^ 63
  hne  : ptr ≠ 0#64
  hbnd : ptr.toNat + cap ≤ 2 ^ 64

abbrev IteBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap

theorem iteBuf_zero {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) {cap : Nat}
    (h0 : cap = 0) : IteBuf m ptr bs cap = emp := by
  simp [IteBuf, h0]

theorem reclaim_ite_ne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) {cap : Nat}
    (vp : VecProps ptr bs cap) (hne : cap ≠ 0) :
    IteBuf m ptr bs cap ⊢ |==> (ptsToUninit ptr cap ∗ m.Block ptr cap) := by
  simpa [IteBuf, hne] using reclaim_ite_buf m ptr bs cap vp.hle (by have := vp.hc63; omega)

@[expose] def OptEncHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) (w22 : BitVec 64) (src48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w22 = vecNoneNicheWord⌝
  | some epb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)

theorem unpack_optPolyEncPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialEncoder) :
    OptPolyEncoderPBOwn block ptr .full opt ⊢
      ∃ₛ w22 : BitVec 64, ∃ₛ src48 : List (BitVec 8),
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗
        ptsToU64 ptr .full w22 ∗ ptsTo (ptr + 8#64) .full src48 ∗ OptEncHeap block opt w22 src48 := by
  cases opt with
  | none =>
    dsimp only [OptPolyEncoderPBOwn, OptEncHeap]
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro ⟨hbnd, htail⟩
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    have hp : emp ⊢ (⌜vecNoneNicheWord = vecNoneNicheWord⌝ : SepProp) := AtomSep.pure_intro rfl
    refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
    sep_rw [← AtomSep.sepConj_emp (ptsTo (ptr + 8#64) .full tail)]
    sep_rw [hp]; sep_perm
  | some epb =>
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, OptEncHeap]
    refine Entails.trans (unpack_protoPolyEncoderOwn block ptr (pbToProtoPolyEncoder epb)) ?_
    apply sepExists_elim; intro cap0; apply sepExists_elim; intro mid44; apply sepExists_elim; intro pad4
    apply pure_sepConj_elim_left; intro ⟨hbnd, hc0, hmid, hpad⟩
    have hm : ptsTo (ptr + 8#64) .full (mid44 ++ pad4) =
        (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) := by
      rw [ptsTo_append (by simp [hmid, hpad]), hmid,
        show (ptr + 8#64) + BitVec.ofNat 64 44 = ptr + 0x34#64 by rw [BitVec.add_assoc]; rfl]
    have htake : (mid44 ++ pad4).take 44 = mid44 := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hmid.symm), List.take_of_length_le (Nat.le_of_eq hmid)]
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap0))
    refine Entails.trans ?_ (sepExists_intro _ (mid44 ++ pad4))
    rw [htake, hm]; refine pure_sepConj_intro_left ⟨hbnd, by simp [hmid, hpad]⟩ ?_
    refine Entails.trans (show _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
      (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 mid44 by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ cap0)
    exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl

theorem repack_optPolyEnc_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (epb : PolynomialEncoder) (w22 : BitVec 64) (src48 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (h48 : src48.length = 48) :
    (ptsToU64 dst .full w22 ∗ ptsTo (dst + 8#64) .full src48 ∗
      OptEncHeap block (some epb) w22 src48) ⊢
      ProtoPolyEncoderOwn block dst .full (pbToProtoPolyEncoder epb) := by
  dsimp only [OptEncHeap]; conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
  apply sepExists_elim; intro cap0; apply sepExists_elim; intro ⟨_, hw22⟩; subst hw22
  have hsp : src48 = src48.take 44 ++ src48.drop 44 := (List.take_append_drop 44 src48).symm
  have ht44 : (src48.take 44).length = 44 := by simp [List.length_take, h48]
  have hd4 : (src48.drop 44).length = 4 := by simp [List.length_drop, h48]
  conv in ptsTo (dst + 8#64) .full src48 => rw [hsp]
  rw [ptsTo_append (by simp [ht44, hd4]), ht44,
    show (dst + 8#64) + BitVec.ofNat 64 44 = dst + 0x34#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (show _ ⊢ ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
    ptsTo (dst + 8#64) .full (src48.take 44) ∗ ptsTo (dst + 0x34#64) .full (src48.drop 44) ∗
    ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44) by sep_perm) ?_
  exact repack_protoPolyEncoderOwn block dst (pbToProtoPolyEncoder epb) cap0
    (src48.take 44) (src48.drop 44) hdst hd4

@[expose] def OptAuthHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (opt : Option ProtoAuthenticator)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some a =>
    ∃ₛ capRk : Nat, ∃ₛ capMk : Nat,
      ⌜VecProps w1 a.rootKey capRk ∧ VecProps w4 a.macKey capMk ∧
        w0 = BitVec.ofNat 64 capRk ∧ w2 = BitVec.ofNat 64 a.rootKey.length ∧
        w3 = BitVec.ofNat 64 capMk ∧ w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗
      IteBuf m w1 a.rootKey capRk ∗ IteBuf m w4 a.macKey capMk

private theorem unpack_byteVec_front {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rest : SepProp} {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (hk : ∀ (cap : Nat) (buf : BitVec 64),
      ptr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → buf ≠ 0#64 → buf.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc ((ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full buf ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        IteBuf m buf bs cap) ∗ rest) post) :
    Reaches onExit pc (SpqrByteVecOwn m.Block ptr .full bs ∗ rest) post := by
  dsimp only [SpqrByteVecOwn]
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => Reaches.exists_left fun buf => ?_
  refine Reaches.mono_pre
    (P' := ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
      ((ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full buf ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ IteBuf m buf bs cap) ∗ rest))
    (by dsimp only [IteBuf]; simp only [↓reduceIte]; sep_perm)
    (Reaches.pure_left fun ⟨hb24, hle, hc63, hne, hbnd⟩ => hk cap buf hb24 hle hc63 hne hbnd)

theorem open_optProtoAuth_6u64_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {state rest : SepProp} {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ProtoAuthenticator)
    (hsplit : state ⊢ OptProtoAuthenticatorOwn m.Block ptr .full opt ∗ rest)
    (hk : ∀ w0 w1 w2 w3 w4 w5 : BitVec 64,
      Reaches onExit pc
        ((ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
          ptsToU64 (ptr + 16#64) .full w2 ∗ ptsToU64 (ptr + 24#64) .full w3 ∗
          ptsToU64 (ptr + 32#64) .full w4 ∗ ptsToU64 (ptr + 40#64) .full w5 ∗
          OptAuthHeap m opt w0 w1 w2 w3 w4 w5) ∗ rest) post) :
    Reaches onExit pc state post := by
  refine Reaches.mono_pre hsplit ?_
  rcases opt with _ | a
  · dsimp only [OptProtoAuthenticatorOwn, OptAuthHeap]
    simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun tail40 => Reaches.mono_pre
      (show _ ⊢ ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hbnd, h40⟩ => ?_)
    have hp8 : (ptr + 8#64).toNat + 40 ≤ 2 ^ 64 := add_ofNat_bound hbnd (by decide)
    rw [ptsTo_40_to_5u64 (ptr + 8#64) tail40 hp8 h40]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have hpure : emp ⊢ (⌜vecNoneNicheWord = vecNoneNicheWord⌝ : SepProp) := AtomSep.pure_intro rfl
    refine Reaches.mono_pre ?_ (hk vecNoneNicheWord
      (word64OfBytesLE (readSlice tail40 0 8) 0)
      (word64OfBytesLE (readSlice tail40 8 8) 0)
      (word64OfBytesLE (readSlice tail40 16 8) 0)
      (word64OfBytesLE (readSlice tail40 24 8) 0)
      (word64OfBytesLE (readSlice tail40 32 8) 0))
    dsimp only [OptAuthHeap]
    sep_rw [← emp_sepConj (ptsToU64 ptr .full vecNoneNicheWord)]
    sep_rw [hpure]; sep_perm
  · dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptAuthHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜ptr.toNat + 48 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    refine Reaches.mono_pre (show _ ⊢ SpqrByteVecOwn m.Block ptr .full a.rootKey ∗ _
        by sep_frame; exact Entails.rfl)
      (unpack_byteVec_front m ptr a.rootKey fun capRk ptrRk _ hrk_le hcrk63 hprk_ne hprk_bnd => ?_)
    refine Reaches.mono_pre (show _ ⊢ SpqrByteVecOwn m.Block (ptr + 24#64) .full a.macKey ∗ _
        by sep_frame; exact Entails.rfl)
      (unpack_byteVec_front m (ptr + 24#64) a.macKey fun capMk ptrMk _ hmk_le hcmk63 hpmk_ne hpmk_bnd => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have vrk : VecProps ptrRk a.rootKey capRk := ⟨hrk_le, hcrk63, hprk_ne, hprk_bnd⟩
    have vmk : VecProps ptrMk a.macKey capMk := ⟨hmk_le, hcmk63, hpmk_ne, hpmk_bnd⟩
    have hpackH : (IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk) ⊢
        ∃ₛ crk : Nat, ∃ₛ cmk : Nat,
          ⌜VecProps ptrRk a.rootKey crk ∧ VecProps ptrMk a.macKey cmk ∧
            BitVec.ofNat 64 capRk = BitVec.ofNat 64 crk ∧
            BitVec.ofNat 64 a.rootKey.length = BitVec.ofNat 64 a.rootKey.length ∧
            BitVec.ofNat 64 capMk = BitVec.ofNat 64 cmk ∧
            BitVec.ofNat 64 a.macKey.length = BitVec.ofNat 64 a.macKey.length⌝ ∗
          IteBuf m ptrRk a.rootKey crk ∗ IteBuf m ptrMk a.macKey cmk := by
      refine Entails.trans ?_ (sepExists_intro _ capRk)
      refine Entails.trans ?_ (sepExists_intro _ capMk)
      exact pure_sepConj_intro_left ⟨vrk, vmk, rfl, rfl, rfl, rfl⟩ Entails.rfl
    refine Reaches.mono_pre ?_ (hk (BitVec.ofNat 64 capRk) ptrRk
      (BitVec.ofNat 64 a.rootKey.length) (BitVec.ofNat 64 capMk) ptrMk
      (BitVec.ofNat 64 a.macKey.length))
    dsimp only [OptAuthHeap]
    refine Entails.trans (show _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (ptr + 8#64) .full ptrRk ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (ptr + 32#64) .full ptrMk ∗
        ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 a.macKey.length)) ∗
      (IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk) ∗ rest by
      dsimp only [IteBuf]; sep_perm) ?_
    sep_rw [hpackH]; sep_perm

@[expose] def ByteVecHeap (block : BitVec 64 → Nat → SepProp)
    (bs hdr24 : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdr24 = leBytes64 (BitVec.ofNat 64 cap) ++
        (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∧
      bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
       block bufPtr cap)

theorem unpack_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ hdr16 : List (BitVec 8),
        ⌜cap < 2 ^ 63 ∧ hdr16.length = 16⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsTo (ptr + 8#64) .full hdr16 ∗
        ByteVecHeap block bs (leBytes64 (BitVec.ofNat 64 cap) ++ hdr16) := by
  unfold SpqrByteVecOwn ByteVecHeap
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨_, hle, hc63, hne, hbnd⟩
  set hdr16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)
  have h16 : (ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length)) = ptsTo (ptr + 8#64) .full hdr16 := by
    dsimp only [hdr16]
    rw [ptsTo_leBytes64_pair, show (ptr + 8#64) + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl]
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ hdr16)
  refine pure_sepConj_intro_left ⟨hc63, by simp [hdr16]⟩ ?_
  rw [← sepConj_assoc (ptsToU64 (ptr + 8#64) .full bufPtr), h16]
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨rfl, hle, hc63, hne, hbnd⟩ Entails.rfl

theorem unpack_byteVecOwn24 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ hdr24 : List (BitVec 8),
        ⌜hdr24.length = 24⌝ ∗ ptsTo ptr .full hdr24 ∗ ByteVecHeap block bs hdr24 := by
  sep_rw [unpack_byteVecOwn block ptr bs]
  apply sepExists_elim; intro cap; apply sepExists_elim; intro hdr16
  apply pure_sepConj_elim_left; intro ⟨_, h16⟩
  set hdr24 := leBytes64 (BitVec.ofNat 64 cap) ++ hdr16
  have hm : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full hdr16) =
      ptsTo ptr .full hdr24 := by
    dsimp only [hdr24]; rw [ptsTo_append (by simp [h16]), leBytes64_length]; rfl
  refine Entails.trans ?_ (sepExists_intro _ hdr24)
  refine pure_sepConj_intro_left (by simp [hdr24, h16]) ?_
  rw [← sepConj_assoc, hm]; exact Entails.rfl

theorem repack_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (bs hdr24 : List (BitVec 8)) (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo dst .full hdr24 ∗ ByteVecHeap block bs hdr24) ⊢
      SpqrByteVecOwn block dst .full bs := by
  unfold ByteVecHeap
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_right]
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply sepExists_elim; intro ⟨hhdr, hle, hc63, hne, hbnd⟩
  subst hhdr; unfold SpqrByteVecOwn
  rw [ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
    show (dst + 8#64) + 8#64 = dst + 16#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hdst, hle, hc63, hne, hbnd⟩ (by sep_perm)

@[expose] def OptProtoAuthHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoAuthenticator) (bs48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail40 : List (BitVec 8),
      ⌜tail40.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ tail40⌝
  | some a =>
    ∃ₛ rk24 mk24 : List (BitVec 8),
      ⌜rk24.length = 24 ∧ mk24.length = 24 ∧ bs48 = rk24 ++ mk24⌝ ∗
      ByteVecHeap block a.rootKey rk24 ∗ ByteVecHeap block a.macKey mk24

theorem unpack_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block ptr .full opt ⊢
      ∃ₛ bs48 : List (BitVec 8),
        ⌜bs48.length = 48⌝ ∗ ptsTo ptr .full bs48 ∗ OptProtoAuthHeap block opt bs48 := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, OptProtoAuthHeap]
    apply sepExists_elim; intro tail40
    apply pure_sepConj_elim_left; intro ⟨_, ht40⟩
    set bs48 := leBytes64 vecNoneNicheWord ++ tail40
    have hm : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail40) =
        ptsTo ptr .full bs48 := by
      dsimp only [bs48]; rw [ptsTo_append (by simp [ht40]), leBytes64_length]; rfl
    rw [hm]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine pure_sepConj_intro_left (by simp [bs48, ht40]) ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _).symm) (sepConj_mono_right _ ?_)
    exact Entails.trans
      (AtomSep.pure_intro (φ := tail40.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ tail40) (P := emp) ⟨ht40, rfl⟩)
      (sepExists_intro (fun t => ⌜t.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ t⌝) tail40)
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptProtoAuthHeap]
    apply pure_sepConj_elim_left; intro _
    refine Entails.trans
      (sepConj_mono_left _ (unpack_byteVecOwn24 block ptr a.rootKey) |>.trans
        (sepConj_mono_right _ (unpack_byteVecOwn24 block (ptr + 24#64) a.macKey))) ?_
    conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_elim; intro mk24; apply sepExists_elim; intro hmk24
    apply sepExists_elim; intro rk24; apply sepExists_elim; intro hrk24
    set bs48 := rk24 ++ mk24
    have hm : (ptsTo ptr .full rk24 ∗ ptsTo (ptr + 24#64) .full mk24) = ptsTo ptr .full bs48 := by
      dsimp only [bs48]; rw [ptsTo_append (by omega), hrk24]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine pure_sepConj_intro_left (by simp [bs48, hrk24, hmk24]) ?_
    refine Entails.trans (show _ ⊢ (ptsTo ptr .full rk24 ∗ ptsTo (ptr + 24#64) .full mk24) ∗
      (ByteVecHeap block a.rootKey rk24 ∗ ByteVecHeap block a.macKey mk24) by sep_perm) ?_
    rw [hm]; refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ rk24)
    refine Entails.trans ?_ (sepExists_intro _ mk24)
    exact pure_sepConj_intro_left ⟨hrk24, hmk24, rfl⟩ Entails.rfl

theorem repack_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (opt : Option ProtoAuthenticator) (bs48 : List (BitVec 8))
    (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo dst .full bs48 ∗ OptProtoAuthHeap block opt bs48) ⊢
      OptProtoAuthenticatorOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, OptProtoAuthHeap]
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro tail40
    rw [AtomSep.sepConj_comm]; apply pure_sepConj_elim_left; intro ⟨ht40, hbs⟩
    subst hbs; rw [ptsTo_append (by simp [ht40]), leBytes64_length]
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    exact pure_sepConj_intro_left ⟨hdst, ht40⟩ Entails.rfl
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptProtoAuthHeap]
    conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_right]
    apply sepExists_elim; intro rk24; apply sepExists_elim; intro mk24
    apply sepExists_elim; intro ⟨hrk24, hmk24, hbs⟩
    subst hbs; rw [ptsTo_append (by omega), hrk24]
    refine pure_sepConj_intro_left hdst ?_
    refine Entails.trans (show _ ⊢ (ptsTo dst .full rk24 ∗ ByteVecHeap block a.rootKey rk24) ∗
      (ptsTo (dst + 24#64) .full mk24 ∗ ByteVecHeap block a.macKey mk24) by sep_perm) ?_
    exact sepConj_mono_left _ (repack_byteVecOwn block dst a.rootKey rk24 (by omega)) |>.trans
      (sepConj_mono_right _ (repack_byteVecOwn block (dst + 24#64) a.macKey mk24
        (add_ofNat_bound hdst (by decide))))

/-! ## 5. Shared `PolyEncoder` Copy, Unpack, & `Ok` Staging Combinators -/

theorem repack_optPolyEnc_some_of_cap (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (epb : PolynomialEncoder) (cap0 : Nat) (src48 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (h48 : src48.length = 48) (hc0 : cap0 < 2 ^ 63) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
      ptsTo (dst + 8#64) .full src48 ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)) ⊢
      ProtoPolyEncoderOwn block dst .full (pbToProtoPolyEncoder epb) := by
  refine Entails.trans ?_ (repack_optPolyEnc_some block dst epb (BitVec.ofNat 64 cap0) src48 hdst h48)
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  dsimp only [OptEncHeap]
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl

theorem s360_enc392_eq (src392 u377 u38f : List (BitVec 8))
    (h392 : src392.length = 392) (hu377 : u377.length = 9) (hu38f : u38f.length = 1) :
    let s360 := ((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++ u377 ++
      ((readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8) ++ u38f
    s360.length = 0x30 ∧ s360.take 23 = readSlice src392 0x81 23 ∧
      readSlice s360 0x20 15 = readSlice src392 0x69 15 := by
  intro s360
  have h81 : (readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8 = readSlice src392 0x81 23 := by
    have ht : (readSlice src392 0x81 16).take 15 = readSlice src392 0x81 15 := by
      unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append src392 0x81 15 8 (by omega)]
  have h69 : (readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8 = readSlice src392 0x69 15 := by
    have ht : (readSlice src392 0x69 8).take 7 = readSlice src392 0x69 7 := by
      unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append src392 0x69 7 8 (by omega)]
  have hl23 : (readSlice src392 0x81 23).length = 23 := readSlice_length (by omega)
  have hl15 : (readSlice src392 0x69 15).length = 15 := readSlice_length (by omega)
  dsimp only [s360]; rw [h81, h69]
  refine ⟨by simp [hl23, hl15, hu377, hu38f], ?_, ?_⟩
  · simp only [List.append_assoc]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · change (((readSlice src392 0x81 23 ++ u377) ++ readSlice src392 0x69 15 ++ u38f).drop 0x20).take 15 =
      readSlice src392 0x69 15
    rw [List.append_assoc (readSlice src392 0x81 23 ++ u377),
      List.drop_append_of_le_length (by simp [hl23, hu377]),
      List.drop_eq_nil_of_le (by simp [hl23, hu377]), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem merge_s360_enc392 (sp0 : BitVec 64) (src392 u360b u377 u380b u38f : List (BitVec 8))
    (h392 : src392.length = 392) (hu360b : u360b.length = 7) (hu377 : u377.length = 9)
    (hu380b : u380b.length = 7) (hu38f : u38f.length = 1) :
    (ptsTo (sp0 + 0x360#64) .full
        (writeSlice (leBytes128 (word128OfBytesLE (readSlice src392 0x81 16) 0)) 15
          (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)) 0 1) ++
          writeSlice u360b 0
            (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)) 1 7)) ∗
      ptsTo (sp0 + 0x377#64) .full u377 ∗
      ptsTo (sp0 + 0x380#64) .full
        (writeSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x69 8) 0)) 7
          (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)) 0 1) ++
          writeSlice u380b 0
            (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)) 1 7)) ∗
      ptsTo (sp0 + 0x38f#64) .full u38f) =
    ptsTo (sp0 + 0x360#64) .full (((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++
      u377 ++ ((readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8) ++ u38f) := by
  have h81 : (readSlice src392 0x81 16).length = 16 := readSlice_length (by omega)
  have h90 : (readSlice src392 0x90 8).length = 8 := readSlice_length (by omega)
  have h69 : (readSlice src392 0x69 8).length = 8 := readSlice_length (by omega)
  have h70 : (readSlice src392 0x70 8).length = 8 := readSlice_length (by omega)
  rw [leBytes128_word128_readSlice16 src392 0x81 (by omega), leBytes64_word64_readSlice8 src392 0x90 (by omega),
    leBytes64_word64_readSlice8 src392 0x69 (by omega), leBytes64_word64_readSlice8 src392 0x70 (by omega),
    ws_split_at15 _ u360b _ h81 hu360b h90, ws_split_at7 _ u380b _ h69 hu380b h70]
  change (ptsTo (sp0 + BitVec.ofNat 64 0x360) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x377) .full u377 ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x380) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x38f) .full u38f) = _
  simp only [← sepConj_assoc]
  rw [merge_pts_off (o1 := 0x360) (o2 := 0x377) (n1 := 23) (n2 := 9) _ u377 (by simp [List.length_take, h81, h90]) hu377,
    merge_pts_off (o1 := 0x360) (o2 := 0x380) (n1 := 32) (n2 := 15) _ _ (by simp [List.length_take, hu377, h81, h90]) (by simp [List.length_take, h69, h70]),
    merge_pts_off (o1 := 0x360) (o2 := 0x38f) (n1 := 47) (n2 := 1) _ u38f (by simp [List.length_take, hu377, h81, h90, h69, h70]) hu38f]

theorem split_s770_enc392 (sp0 : BitVec 64) (tag : BitVec 64) (src392 : List (BitVec 8))
    (h392 : src392.length = 392) :
    (ptsToU64 (sp0 + 0x770#64) .full tag ∗
      ptsTo (sp0 + 0x778#64) .full src392 ∗
      ptsToUninit (sp0 + 0x900#64) 0x10) ⊢
    |==> (ptsTo (sp0 + 0x770#64) .full (leBytes64 tag ++ src392.take 32) ∗
      ptsToUninit (sp0 + 0x798#64) 0x178) := by
  have hsp : ptsTo (sp0 + 0x778#64) .full src392 =
      (ptsTo (sp0 + 0x778#64) .full (src392.take 32) ∗ ptsTo (sp0 + 0x798#64) .full (src392.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 src392]
    rw [ptsTo_append (by simp [h392]), show (src392.take 32).length = 32 by simp [List.length_take, h392],
      show (sp0 + 0x778#64) + BitVec.ofNat 64 32 = sp0 + 0x798#64 by rw [BitVec.add_assoc]; rfl]
  have h770 : (ptsToU64 (sp0 + 0x770#64) .full tag ∗ ptsTo (sp0 + 0x778#64) .full (src392.take 32)) =
      ptsTo (sp0 + 0x770#64) .full (leBytes64 tag ++ src392.take 32) := by
    rw [ptsTo_append (by simp [List.length_take, h392]), leBytes64_length,
      show (sp0 + 0x770#64) + 8#64 = sp0 + 0x778#64 by rw [BitVec.add_assoc]; rfl]; rfl
  have hdrop : ptsTo (sp0 + 0x798#64) .full (src392.drop 32) ⊢ |==> ptsToUninit (sp0 + 0x798#64) 0x168 := by
    have hl : (src392.drop 32).length = 0x168 := by simp [List.length_drop, h392]
    simpa [hl] using ptsTo_uninit_of_full (sp0 + 0x798#64) (src392.drop 32)
  have hm : (ptsToUninit (sp0 + 0x798#64) 0x168 ∗ ptsToUninit (sp0 + 0x900#64) 0x10) =
      ptsToUninit (sp0 + 0x798#64) 0x178 := by
    simpa [BitVec.add_assoc] using (merge_uninit_off (base := sp0) 0x798 0x900 0x168 0x10)
  rw [hsp]
  refine Entails.trans (show _ ⊢ (ptsToU64 (sp0 + 0x770#64) .full tag ∗ ptsTo (sp0 + 0x778#64) .full (src392.take 32)) ∗
    (ptsTo (sp0 + 0x798#64) .full (src392.drop 32) ∗ ptsToUninit (sp0 + 0x900#64) 0x10) by sep_perm) ?_
  rw [h770]
  refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hdrop)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq hm))))) (bupd_frame_l _ _)

theorem enc392_sretBytes_eq (rb : MachineRegs) (bbc s250 s360 src392 : List (BitVec 8))
    (h392 : src392.length = 392)
    (hx9 : rb.x9 = word64OfBytesLE (readSlice src392 0x00 8) 0)
    (hx12 : rb.x12 = word64OfBytesLE (readSlice src392 0x08 8) 0)
    (hx30 : rb.x30 = word64OfBytesLE (readSlice src392 0x10 8) 0)
    (hx16 : rb.x16 = word64OfBytesLE (readSlice src392 0x18 8) 0)
    (hx7 : rb.x7 = word64OfBytesLE (readSlice src392 0x20 8) 0)
    (hx13 : rb.x13 = word64OfBytesLE (readSlice src392 0x28 8) 0)
    (hx15 : rb.x15 = word64OfBytesLE (readSlice src392 0x30 8) 0)
    (hx1 : rb.x1 = word64OfBytesLE (readSlice src392 0x38 8) 0)
    (hx0 : rb.x0 = word64OfBytesLE (readSlice src392 0x40 8) 0)
    (hx3 : rb.x3 = word64OfBytesLE (readSlice src392 0x48 8) 0)
    (hx6 : rb.x6 = BitVec.zeroExtend 64 ((readSlice src392 0x50 1).getD 0 0#8))
    (hx28 : rb.x28 = BitVec.zeroExtend 64 (word32OfBytesLE (readSlice src392 0x51 4) 0) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (word16OfBytesLE (readSlice src392 0x55 2) 0) |||
          BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice src392 0x57 1).getD 0 0#8) <<< 16))) <<< 32)
    (hv3 : rb.simd.v3 = word128OfBytesLE (readSlice src392 0x58 16) 0)
    (hx21 : rb.x21 = BitVec.zeroExtend 64 ((readSlice src392 0x68 1).getD 0 0#8))
    (hs360_r15 : readSlice s360 0x20 15 = readSlice src392 0x69 15)
    (hx4 : rb.x4 = word64OfBytesLE (readSlice src392 0x78 8) 0)
    (hbbc : [bbc.getD 0 0#8] = readSlice src392 0x80 1)
    (hs360_t23 : s360.take 23 = readSlice src392 0x81 23)
    (hs250_d : s250.drop 0x20 = readSlice src392 0x98 0xe8)
    (hx5 : rb.x5 = word64OfBytesLE (readSlice src392 0x180 8) 0) :
    sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = src392 := by
  dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
  rw [hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3, hx6, hx28, hv3, hx21, hx4, hx5]
  rw [leBytes64_word64_readSlice8 src392 0x00 (by omega), leBytes64_word64_readSlice8 src392 0x08 (by omega),
    leBytes64_word64_readSlice8 src392 0x10 (by omega), leBytes64_word64_readSlice8 src392 0x18 (by omega),
    leBytes64_word64_readSlice8 src392 0x20 (by omega), leBytes64_word64_readSlice8 src392 0x28 (by omega),
    leBytes64_word64_readSlice8 src392 0x30 (by omega), leBytes64_word64_readSlice8 src392 0x38 (by omega),
    leBytes64_word64_readSlice8 src392 0x40 (by omega), leBytes64_word64_readSlice8 src392 0x48 (by omega),
    zext_trunc8_slice1 src392 0x50 (by omega), x28_word_eq, pack_x28_bytes7 src392 0x51 (by omega),
    leBytes128_word128_readSlice16 src392 0x58 (by omega), zext_trunc8_slice1 src392 0x68 (by omega),
    hs360_r15, leBytes64_word64_readSlice8 src392 0x78 (by omega),
    hbbc, hs360_t23, hs250_d, leBytes64_word64_readSlice8 src392 0x180 (by omega)]
  simp only [← List.append_assoc]
  rw [readSlice_adj_append src392 0x00 8 8 (by omega), readSlice_adj_append src392 0x00 16 8 (by omega),
    readSlice_adj_append src392 0x00 24 8 (by omega), readSlice_adj_append src392 0x00 32 8 (by omega),
    readSlice_adj_append src392 0x00 40 8 (by omega), readSlice_adj_append src392 0x00 48 8 (by omega),
    readSlice_adj_append src392 0x00 56 8 (by omega), readSlice_adj_append src392 0x00 64 8 (by omega),
    readSlice_adj_append src392 0x00 72 8 (by omega), readSlice_adj_append src392 0x00 80 1 (by omega),
    readSlice_adj_append src392 0x00 81 7 (by omega), readSlice_adj_append src392 0x00 88 16 (by omega),
    readSlice_adj_append src392 0x00 104 1 (by omega), readSlice_adj_append src392 0x00 105 15 (by omega),
    readSlice_adj_append src392 0x00 120 8 (by omega), readSlice_adj_append src392 0x00 128 1 (by omega),
    readSlice_adj_append src392 0x00 129 23 (by omega), readSlice_adj_append src392 0x00 152 232 (by omega),
    readSlice_adj_append src392 0x00 384 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h392)]

theorem merge_s250_enc392_std (sp0 : BitVec 64) (u250 src392 : List (BitVec 8))
    (hu250 : u250.length = 0x20) (h392 : src392.length = 392) :
    (ptsTo (sp0 + 0x250#64) .full u250 ∗
      ptsTo (sp0 + 0x270#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x98 16) 0)) ∗
      ptsTo (sp0 + 0x280#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xa8 16) 0) ++
        leBytes128 (word128OfBytesLE (readSlice src392 0xb8 16) 0)) ∗
      ptsTo (sp0 + 0x2a0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xc8 16) 0) ++
        leBytes128 (word128OfBytesLE (readSlice src392 0xd8 16) 0)) ∗
      ptsTo (sp0 + 0x2c0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xe8 16) 0) ++
        leBytes128 (word128OfBytesLE (readSlice src392 0xf8 16) 0)) ∗
      ptsTo (sp0 + 0x2e0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x108 16) 0)) ∗
      ptsTo (sp0 + 0x2f0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x118 16) 0) ++
        leBytes128 (word128OfBytesLE (readSlice src392 0x128 16) 0)) ∗
      ptsTo (sp0 + 0x310#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x138 16) 0) ++
        leBytes128 (word128OfBytesLE (readSlice src392 0x148 16) 0)) ∗
      ptsTo (sp0 + 0x330#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x158 16) 0) ++
        leBytes128 (word128OfBytesLE (readSlice src392 0x168 16) 0)) ∗
      ptsToU64 (sp0 + 0x350#64) .full (word64OfBytesLE (readSlice src392 0x178 8) 0)) =
    ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice src392 0x98 0xe8) := by
  have step (o1 o2 off n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : off + n1 + n2 ≤ 392 := by decide) :
      (ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice src392 off n1) ∗
        ptsTo (sp0 + BitVec.ofNat 64 o2) .full (readSlice src392 (off + n1) n2)) =
        ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice src392 off (n1 + n2)) := by
    rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
      readSlice_adj_append src392 off n1 n2 (by omega)]
  change (ptsTo (sp0 + BitVec.ofNat 64 0x250) .full u250 ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x270) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x280) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x2a0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x2c0) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x2e0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x2f0) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x310) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x330) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x350) .full (leBytes64 (word64OfBytesLE (readSlice src392 0x178 8) 0))) = _
  rw [leBytes128_word128_readSlice16 src392 0x98 (by omega),
    leBytes128_word128_readSlice16 src392 0xa8 (by omega), leBytes128_word128_readSlice16 src392 0xb8 (by omega),
    leBytes128_word128_readSlice16 src392 0xc8 (by omega), leBytes128_word128_readSlice16 src392 0xd8 (by omega),
    leBytes128_word128_readSlice16 src392 0xe8 (by omega), leBytes128_word128_readSlice16 src392 0xf8 (by omega),
    leBytes128_word128_readSlice16 src392 0x108 (by omega),
    leBytes128_word128_readSlice16 src392 0x118 (by omega), leBytes128_word128_readSlice16 src392 0x128 (by omega),
    leBytes128_word128_readSlice16 src392 0x138 (by omega), leBytes128_word128_readSlice16 src392 0x148 (by omega),
    leBytes128_word128_readSlice16 src392 0x158 (by omega), leBytes128_word128_readSlice16 src392 0x168 (by omega),
    leBytes64_word64_readSlice8 src392 0x178 (by omega),
    readSlice_adj_append src392 0xa8 16 16 (by omega), readSlice_adj_append src392 0xc8 16 16 (by omega),
    readSlice_adj_append src392 0xe8 16 16 (by omega), readSlice_adj_append src392 0x118 16 16 (by omega),
    readSlice_adj_append src392 0x138 16 16 (by omega), readSlice_adj_append src392 0x158 16 16 (by omega),
    step 0x330 0x350 0x158 32 8, step 0x310 0x330 0x138 32 40, step 0x2f0 0x310 0x118 32 72,
    step 0x2e0 0x2f0 0x108 16 104, step 0x2c0 0x2e0 0xe8 32 120, step 0x2a0 0x2c0 0xc8 32 152,
    step 0x280 0x2a0 0xa8 32 184, step 0x270 0x280 0x98 16 216,
    merge_pts_off (base := sp0) (o1 := 0x250) (o2 := 0x270) (n1 := 0x20) (n2 := 0xe8) _ _ hu250 (readSlice_length (by omega))]

theorem merge_src48_enc_copy (base : BitVec 64) (off : Nat) (src48 u23b : List (BitVec 8))
    (h48 : src48.length = 48) (hu23b : u23b.length = 7) :
    (ptsToU8 (base + BitVec.ofNat 64 off) .full
        ((BitVec.zeroExtend 64 (word32OfBytesLE (leBytes32 (((readSlice src48 0 1).getD 0 0#8).zeroExtend 32)) 0)).truncate 8) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 1)) .full
        (writeSlice (leBytes128 (word128OfBytesLE (readSlice src48 1 16) 0)) 15
          (readSlice (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0)) 0 1) ++
          writeSlice u23b 0
            (readSlice (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0)) 1 7)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 24)) .full (leBytes128 (word128OfBytesLE (readSlice src48 24 16) 0)) ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 40)) .full (word64OfBytesLE (readSlice src48 40 8) 0)) =
    ptsTo (base + BitVec.ofNat 64 off) .full src48 := by
  have hb0 : (BitVec.zeroExtend 64
      (word32OfBytesLE (leBytes32 (((readSlice src48 0 1).getD 0 0#8).zeroExtend 32)) 0)).truncate 8 =
      (readSlice src48 0 1).getD 0 0#8 := by
    rw [truncate8_word32_exact4 _ (by simp [leBytes32]), leBytes32_zext32_getD0]
  have h1 : (readSlice src48 1 16).length = 16 := readSlice_length (by omega)
  have h16 : (readSlice src48 16 8).length = 8 := readSlice_length (by omega)
  have h24 : (readSlice src48 24 16).length = 16 := readSlice_length (by omega)
  have h40 : (readSlice src48 40 8).length = 8 := readSlice_length (by omega)
  rw [hb0, leBytes128_word128_readSlice16 src48 1 (by omega),
    leBytes64_word64_readSlice8 src48 16 (by omega), leBytes128_word128_readSlice16 src48 24 (by omega),
    ws_split_at15 _ u23b _ h1 hu23b h16]
  change (ptsTo (base + BitVec.ofNat 64 off) .full [(readSlice src48 0 1).getD 0 0#8] ∗
    ptsTo (base + BitVec.ofNat 64 (off + 1)) .full _ ∗
    ptsTo (base + BitVec.ofNat 64 (off + 24)) .full _ ∗
    ptsTo (base + BitVec.ofNat 64 (off + 40)) .full (leBytes64 (word64OfBytesLE (readSlice src48 40 8) 0))) = _
  rw [leBytes64_word64_readSlice8 src48 40 (by omega)]
  simp only [← sepConj_assoc]
  rw [merge_pts_off (o1 := off) (o2 := off + 1) (n1 := 1) (n2 := 23) _ _ (by simp) (by simp [List.length_take, h1, h16]) rfl (by decide),
    merge_pts_off (o1 := off) (o2 := off + 24) (n1 := 24) (n2 := 16) _ _ (by simp [List.length_take, h1, h16]) h24 rfl (by decide),
    merge_pts_off (o1 := off) (o2 := off + 40) (n1 := 40) (n2 := 8) _ _ (by simp [List.length_take, h1, h16, h24]) h40 rfl (by decide),
    src48_slices_eq src48 h48]

theorem split_stack_ok_f8 (sp0 : BitVec 64) :
    (ptsToUninit sp0 0xd0 ∗ ptsToUninit (sp0 + 0xd8#64) 0x18 ∗ ptsToUninit (sp0 + 0xf8#64) 0x678) =
    (ptsToUninit sp0 0x94 ∗ ptsToUninit (sp0 + 0x94#64) 4 ∗ ptsToUninit (sp0 + 0x98#64) 0x10 ∗
      ptsToUninit (sp0 + 0xa8#64) 8 ∗ ptsToUninit (sp0 + 0xb0#64) 0x0c ∗ ptsToUninit (sp0 + 0xbc#64) 4 ∗
      ptsToUninit (sp0 + 0xc0#64) 8 ∗ ptsToUninit (sp0 + 0xc8#64) 8 ∗ ptsToUninit (sp0 + 0xd8#64) 8 ∗
      ptsToUninit (sp0 + 0xe0#64) 0x10 ∗ ptsToUninit (sp0 + 0xf8#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x148 ∗
      ptsToUninit (sp0 + 0x248#64) 8 ∗ ptsToUninit (sp0 + 0x250#64) 0x20 ∗
      ptsToUninit (sp0 + 0x270#64) 0xe8 ∗ ptsToUninit (sp0 + 0x358#64) 8 ∗
      ptsToUninit (sp0 + 0x360#64) 23 ∗ ptsToUninit (sp0 + 0x377#64) 9 ∗
      ptsToUninit (sp0 + 0x380#64) 15 ∗ ptsToUninit (sp0 + 0x38f#64) 1 ∗
      ptsToUninit (sp0 + 0x390#64) 0x3e0) := by
  rw [ptsToUninit_add (addr := sp0) (m := 0x94) (n := 0x3c) (by decide),
    ptsToUninit_add (addr := sp0 + 0xd8#64) (m := 8) (n := 0x10) (by decide),
    ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x670) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x94#64) (m := 4) (n := 0x38) (by decide),
    ptsToUninit_add (addr := sp0 + 0x100#64) (m := 0x148) (n := 0x528) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x98#64) (m := 0x10) (n := 0x28) (by decide),
    ptsToUninit_add (addr := sp0 + 0x248#64) (m := 8) (n := 0x520) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xa8#64) (m := 8) (n := 0x20) (by decide),
    ptsToUninit_add (addr := sp0 + 0x250#64) (m := 0x20) (n := 0x500) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xb0#64) (m := 0x0c) (n := 0x14) (by decide),
    ptsToUninit_add (addr := sp0 + 0x270#64) (m := 0xe8) (n := 0x418) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xbc#64) (m := 4) (n := 0x10) (by decide),
    ptsToUninit_add (addr := sp0 + 0x358#64) (m := 8) (n := 0x410) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xc0#64) (m := 8) (n := 8) (by decide),
    ptsToUninit_add (addr := sp0 + 0x360#64) (m := 23) (n := 0x3f9) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x377#64) (m := 9) (n := 0x3f0) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x380#64) (m := 15) (n := 0x3e1) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x38f#64) (m := 1) (n := 0x3e0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]

theorem polyEncOut_err_to_uninit (ptr : BitVec 64)
    (polyErr : CryptoVerification.LibsignalSpqrV1.PolynomialError) :
    (ptsToU64 ptr .full 2#64 ∗
      ptsToU8 (ptr + 8#64) .full (StatesDefs.polyErrTagByte polyErr) ∗
      ptsToUninit (ptr + 9#64) (0x190 - 9)) ⊢
    |==> ptsToUninit ptr 0x190 := by
  have h1 := bupd_uninit_pair ptr 8 1 9 (forget_u64 ptr 2#64) (bupd_uninit_u8 (ptr + 8#64) (StatesDefs.polyErrTagByte polyErr))
  have h2 : (ptsToUninit ptr 9 ∗ ptsToUninit (ptr + 9#64) (0x190 - 9)) = ptsToUninit ptr 0x190 := by
    exact (ptsToUninit_add (addr := ptr) (m := 9) (n := 0x190 - 9) (by decide)).symm
  refine Entails.trans (show _ ⊢ (ptsToU64 ptr .full 2#64 ∗ ptsToU8 (ptr + 8#64) .full (StatesDefs.polyErrTagByte polyErr)) ∗
    ptsToUninit (ptr + 9#64) (0x190 - 9) by sep_perm) ?_
  exact Entails.trans (sepConj_mono_left _ h1) (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq h2)))

theorem unpack_polyEncOut_ok_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (enc : PolyEncoder)
    (hsplit : P ⊢ StatesDefs.PolyEncoderFromPbOutOwn block ptr (.ok enc) ∗ R)
    (hk : ∀ core388 pad4 : List (BitVec 8),
      core388.length = 388 → pad4.length = 4 →
      Reaches onExit pc ((ptsToU64 ptr .full (polyEncTag64 enc) ∗
        ptsTo (ptr + 8#64) .full (core388 ++ pad4) ∗ PolyEncCoreHeap block enc core388) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hsplit ?_
  dsimp only [StatesDefs.PolyEncoderFromPbOutOwn]
  refine Reaches.mono_pre (sepConj_mono_left _ (unpack_polyEncoderTag64 block ptr enc)) ?_
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun core388 => Reaches.exists_left fun pad4 =>
    Reaches.mono_pre (show _ ⊢ ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ core388.length = 388 ∧ pad4.length = 4⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, hcore, hpad4⟩ => ?_)
  have hm392 : (ptsTo (ptr + 8#64) .full core388 ∗ ptsTo (ptr + 0x18c#64) .full pad4) =
      ptsTo (ptr + 8#64) .full (core388 ++ pad4) := by
    rw [ptsTo_append (by simp [hcore, hpad4]), hcore]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  exact Reaches.mono_pre (by rw [← hm392]; sep_perm) (hk core388 pad4 hcore hpad4)

theorem ofNat64_ne_nicheMinus2 {cap : Nat} (hcap : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 cap + 2#64 == 0#64) = true) : False := by
  have h1 : (BitVec.ofNat 64 cap + 2#64).toNat = (0#64 : BitVec 64).toNat :=
    congrArg BitVec.toNat (eq_of_beq h)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  change ((cap % 2 ^ 64 + 2) % 2 ^ 64) = 0 at h1
  omega

theorem bfi_zero_trunc8 (w : BitVec 64) :
    (0#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
      (w &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8).truncate 8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, hi]

theorem bfi_lsr8_reassemble (w : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&&
        ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
      ((w >>> 8) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8) = w := by
  rw [show ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) =
        BitVec.zeroExtend 64 (BitVec.allOnes 8) by decide,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) =
        BitVec.zeroExtend 64 (BitVec.allOnes 56) by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    simp [h8, h32]
  · have hsub56 : i - 8 < 56 := by omega
    have hsub64 : i - 8 < 64 := by omega
    have ladd : 8 + (i - 8) = i := by omega
    simp [h8, hsub56, hsub64, ladd]

theorem mov_w_eq (w : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 w)) = BitVec.truncate 32 w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]

theorem merge_uninit_at (sp0 : BitVec 64) (o1 o2 m n sum : Nat)
    (ho : o1 + m = o2 := by decide) (hs : m + n = sum := by decide) (hb : m + n ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (sp0 + BitVec.ofNat 64 o1) m ∗ ptsToUninit (sp0 + BitVec.ofNat 64 o2) n) =
      ptsToUninit (sp0 + BitVec.ofNat 64 o1) sum := by
  subst ho hs
  rw [ptsToUninit_add (addr := sp0 + BitVec.ofNat 64 o1) (m := m) (n := n) hb,
    BitVec.add_assoc, BitVec.ofNat_add]

end LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine
