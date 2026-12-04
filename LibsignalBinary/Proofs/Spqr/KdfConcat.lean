/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 2-Slice `<[&[u8]] as Concat<u8>>::concat` (`KdfConcat`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for `<[&[u8]] as Concat<u8>>::concat`
(`sliceConcatAtom`) for 2 slices `[s0, s1]`, returning `SpqrExactByteVecOwn` and `SpqrByteVecOwn`
at `sret = x0` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfConcat

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs StackBelow
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add
  regsOwn Reaches bupd_intro sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym SpqrByteVecOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Generated.Spqr (
  rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs9vWyNfiRYgx_4spqrAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

abbrev sliceConcatAtom :=
  rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs9vWyNfiRYgx_4spqrAtom

/-! ## 1. Allocation Cost Helpers & Exact-Capacity `Vec<u8>` Predicate -/

/-- Physical heap cost of allocating `req` bytes only when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocPhysCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocPhysCost req

/-- Slot heap cost of allocating `req` bytes only when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocSlotsCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocSlotsCost req

/-- Exact-capacity Rust `Vec<u8>` (`cap = bs.length` at `+0x00`, `bufPtr` at `+0x08`,
`bs.length` at `+0x10`). Entails `SpqrByteVecOwn` via `spqrExactByteVecOwn_to_vec`. -/
@[expose] def SpqrExactByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 bs.length) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if bs.length = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then block bufPtr bs.length else emp))

theorem spqrExactByteVecOwn_to_vec {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    SpqrExactByteVecOwn block hdrPtr dq bs ⊢ SpqrByteVecOwn block hdrPtr dq bs := by
  unfold SpqrExactByteVecOwn SpqrByteVecOwn
  apply Carbon.sepExists_elim
  intro bufPtr
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  by_cases hz : bs.length = 0
  · simp only [hz, ↓reduceIte]
    apply Carbon.pure_sepConj_elim_left; intro ⟨h1, h2, h3, h4⟩
    exact pure_sepConj_intro_left ⟨h1, Nat.le_refl _, h2, h3, h4⟩ (by sep_cancel)
  · by_cases hdq : dq = .full
    · simp only [hz, hdq, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
      apply Carbon.pure_sepConj_elim_left; intro ⟨h1, h2, h3, h4⟩
      exact pure_sepConj_intro_left ⟨h1, Nat.le_refl _, h2, h3, h4⟩ (by sep_cancel)
    · simp only [hz, hdq, ↓reduceIte]
      apply Carbon.pure_sepConj_elim_left; intro ⟨h1, h2, h3, h4⟩
      exact pure_sepConj_intro_left ⟨h1, Nat.le_refl _, h2, h3, h4⟩ (by sep_cancel)

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide

theorem bit63_false_of_lt_pow63 {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  have h64 : n < 2 ^ 64 := by omega
  rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  exact Nat.testBit_lt_two_pow h

theorem ofNat64_ne_zero {n : Nat} (hpos : n ≠ 0) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  exact hpos ht

theorem ofNat64_add {a b : Nat} (_h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ofNat64_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact hle

@[local simp] theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice Arm64.leBytes64; rfl

theorem ldp_pair_fst (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_leBytes64_pair]; simp

theorem ldp_pair_snd (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_leBytes64_pair]; simp

theorem reaches_pull_pure_mid4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D) ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem name_alloc_ptr {p : BitVec 64} (_ : p ≠ 0#64) : ∃ buf : BitVec 64, p = buf :=
  ⟨p, rfl⟩

theorem pack_exact_sret {block : BitVec 64 → Nat → SepProp}
    {sret bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hsret24 : sret.toNat + 24 ≤ 2 ^ 64)
    (hlt63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64)
    (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo sret .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 bs.length)) ∗
      ptsTo (sret + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      (if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length)) ⊢
    SpqrExactByteVecOwn block sret .full bs := by
  unfold SpqrExactByteVecOwn
  rw [Carbon.Pure.leBytes128_append, ← ptsToU64_pair_eq, Carbon.sepConj_assoc]
  change (ptsToU64 sret .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (sret + 8#64) .full bufPtr ∗
      ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ _) ⊢ _
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hsret24, hlt63, hne, hbnd⟩ ?_
  by_cases hz : bs.length = 0 <;> simp only [hz, ↓reduceIte] <;> sep_cancel

/-! ## 2. 2-Slice Concatenation (`sliceConcat2ExactSpec` / `sliceConcat2Spec`) -/

/-- Exact-capacity `AbiSpec` for `<[&[u8]] as Concat<u8>>::concat` over 2 slices `[s0, s1]`. -/
@[expose] def sliceConcat2ExactSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    let tot := s0.length + s1.length
    ⌜rb.x0 = sret ∧
      rb.x1 = slicesPtr ∧
      rb.x2 = 2#64 ∧
      sret.toNat + 24 ≤ 2 ^ 64 ∧
      slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧
      p1.toNat + s1.length ≤ 2 ^ 64 ∧
      tot ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost tot ≤ physAvail ∧
      optAllocSlotsCost tot ≤ slotsAvail⌝ ∗
    ptsToUninit sret 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗
    ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
    ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsTo p0 dq0 s0 ∗
    ptsTo p1 dq1 s1 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let tot := s0.length + s1.length
    SpqrExactByteVecOwn block sret .full (s0 ++ s1) ∗
    ptsToU64 slicesPtr dqArr p0 ∗
    ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
    ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsTo p0 dq0 s0 ∗
    ptsTo p1 dq1 s1 ∗
    heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot)

theorem sliceConcat2ExactSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret slicesPtr p0 p1 : BitVec 64)
    (dqArr dq0 dq1 : Dfrac) (s0 s1 : List (BitVec 8)) (pa sa asn : Nat) :
    (sliceConcat2ExactSpec heap block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa asn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sliceConcat2ExactSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret slicesPtr p0 p1 : BitVec 64)
    (dqArr dq0 dq1 : Dfrac) (s0 s1 : List (BitVec 8)) (pa sa asn : Nat) :
    (sliceConcat2ExactSpec heap block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa asn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SpqrByteVecOwn` `AbiSpec` for `<[&[u8]] as Concat<u8>>::concat` over 2 slices `[s0, s1]`. -/
@[expose] def sliceConcat2Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := (sliceConcat2ExactSpec heap block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
    physAvail slotsAvail allocStackNeed).pre
  post := fun _ _ =>
    let tot := s0.length + s1.length
    SpqrByteVecOwn block sret .full (s0 ++ s1) ∗
    ptsToU64 slicesPtr dqArr p0 ∗
    ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
    ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsTo p0 dq0 s0 ∗
    ptsTo p1 dq1 s1 ∗
    heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot)

theorem sliceConcat2Spec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret slicesPtr p0 p1 : BitVec 64)
    (dqArr dq0 dq1 : Dfrac) (s0 s1 : List (BitVec 8)) (pa sa asn : Nat) :
    (sliceConcat2Spec heap block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa asn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sliceConcat2Spec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret slicesPtr p0 p1 : BitVec 64)
    (dqArr dq0 dq1 : Dfrac) (s0 s1 : List (BitVec 8)) (pa sa asn : Nat) :
    (sliceConcat2Spec heap block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa asn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxHeartbeats 400000 in
private theorem slice_concat2_nil_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s1 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hven_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)) :
    AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
      (sliceConcat2ExactSpec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 [] s1
        physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [sliceConcat2ExactSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl32, _hp0_bnd, hp1_bnd, htot_max, hphys, hslots⟩ => ?_
  subst hx0 hx1
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at htot_max hphys hslots ⊢
  have htot63 : s1.length < 2 ^ 63 := Nat.lt_of_le_of_lt htot_max max_malloc_req_lt_pow63
  have htot64 : s1.length < 2 ^ 64 := by omega
  have hmov1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  have hadd0 : ∀ x : BitVec 64, x + 0#64 = x := BitVec.add_zero
  have hzero_add : ∀ x : BitVec 64, 0#64 + x = x := BitVec.zero_add
  have hsub0 : ∀ x : BitVec 64, x - 0#64 = x := BitVec.sub_zero
  sym_stack_alloc 96
  by_cases hz1 : s1.length = 0
  · have hs1 : s1 = [] := List.eq_nil_of_length_eq_zero hz1
    subst hs1
    sym_steps
    rw [hx2]
    sym_steps
    sym_stack_free
    simp only [ldp_pair_fst, ldp_pair_snd]
    sym_ret
    rw [hmov1]
    have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0) (bufPtr := 1#64) (bs := [])
      hsret24 (by decide) (by decide) (by decide)
    simp only [List.length_nil, ↓reduceIte] at hpack
    refine Entails.trans ?_ (bupd_intro _)
    sep_rw [hpack]
    sep_cancel
  · sym_steps
    sym_branch hbr_ovf
    · exfalso
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
        decide_eq_true_eq] at hbr_ovf
      omega
    · sym_steps
      rw [hx2]
      sym_steps
      try rw [hadd0]
      sym_branch hbr_tbz
      · sym_steps
        have hne1 : BitVec.ofNat 64 s1.length ≠ 0#64 := ofNat64_ne_zero hz1 htot64
        sym_branch hbr_z
        · exfalso; simp at hbr_z; exact hne1 hbr_z
        · sym_call hshim
          sym_steps
          dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots ⊢
          simp only [hz1, ↓reduceIte] at hphys hslots ⊢
          have hs1_nat : (BitVec.ofNat 64 s1.length).toNat = s1.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
          have hpure_alloc :
              1 ≤ (BitVec.ofNat 64 s1.length).toNat ∧
                (BitVec.ofNat 64 s1.length).toNat ≤ MAX_MALLOC_REQ ∧
                (1#64 : BitVec 64).toNat ≤ 16 ∧
                (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 s1.length).toNat ∧
                mallocPhysCost (BitVec.ofNat 64 s1.length).toNat ≤ physAvail ∧
                mallocSlotsCost (BitVec.ofNat 64 s1.length).toNat ≤ slotsAvail := by
            rw [hs1_nat]
            exact ⟨by omega, htot_max, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
          sym_call halloc
          refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
          obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
          rw [hbuf] at hnew_ne hnew_bnd ⊢
          rw [hs1_nat] at hnew_bnd ⊢
          sym_steps
          sym_branch hbr_oom
          · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
          · sym_steps
            sym_branch hbr_hi0
            · exfalso
              simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
                Nat.zero_mod, decide_eq_true_eq] at hbr_hi0
              omega
            · sym_steps
              sym_branch hbr_z1
              · exfalso; simp at hbr_z1
              · sym_steps
                try rw [hadd0]
                have hmc1_pure :
                    s1.length = (BitVec.ofNat 64 s1.length).toNat ∧
                      buf.toNat + (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 ∧
                      p1.toNat + (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 :=
                  ⟨hs1_nat.symm, by rw [hs1_nat]; exact hnew_bnd,
                    by rw [hs1_nat]; exact hp1_bnd⟩
                rw [show ptsToUninit buf s1.length =
                  ptsToUninit buf (BitVec.ofNat 64 s1.length).toNat by rw [hs1_nat]]
                have hmc1 := hmemcpy dq1 s1
                sym_call hmc1
                sym_steps
                sym_stack_free
                simp only [ldp_pair_fst, ldp_pair_snd]
                try rw [hzero_add]
                try rw [hadd0]
                sym_ret
                have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0)
                  (bufPtr := buf) (bs := s1) hsret24 htot63 hnew_ne hnew_bnd
                simp only [hz1, ↓reduceIte] at hpack
                refine Entails.trans ?_ (bupd_intro _)
                sep_rw [hpack]
                sep_cancel
      · exfalso
        rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz
        simp at hbr_tbz

set_option maxHeartbeats 400000 in
private theorem slice_concat2_ne_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat)
    (hz0 : s0.length ≠ 0)
    (hcode : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hven_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
    (hven_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)) :
    AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
      (sliceConcat2ExactSpec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
        physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [sliceConcat2ExactSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl32, hp0_bnd, hp1_bnd, htot_max, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have htot0 : s0.length + s1.length ≠ 0 := by omega
  have htot63 : s0.length + s1.length < 2 ^ 63 := Nat.lt_of_le_of_lt htot_max max_malloc_req_lt_pow63
  have htot64 : s0.length + s1.length < 2 ^ 64 := by omega
  have hadd0 : ∀ x : BitVec 64, x + 0#64 = x := BitVec.add_zero
  have hzero_add : ∀ x : BitVec 64, 0#64 + x = x := BitVec.zero_add
  sym_stack_alloc 96
  sym_steps
  sym_branch hbr_ovf
  · exfalso
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf
    omega
  · sym_steps
    rw [hx2]
    sym_steps
    have hadd01 : BitVec.ofNat 64 s1.length + BitVec.ofNat 64 s0.length =
        BitVec.ofNat 64 (s0.length + s1.length) := by
      rw [ofNat64_add (by omega), Nat.add_comm]
    rw [hadd01]
    sym_branch hbr_tbz
    · sym_steps
      have htot_ne : BitVec.ofNat 64 (s0.length + s1.length) ≠ 0#64 :=
        ofNat64_ne_zero htot0 htot64
      sym_branch hbr_z
      · exfalso; simp at hbr_z; exact htot_ne hbr_z
      · sym_call hshim
        sym_steps
        dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots ⊢
        simp only [htot0, ↓reduceIte] at hphys hslots ⊢
        have htot_toNat : (BitVec.ofNat 64 (s0.length + s1.length)).toNat =
            s0.length + s1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
        have hpure_alloc :
            1 ≤ (BitVec.ofNat 64 (s0.length + s1.length)).toNat ∧
              (BitVec.ofNat 64 (s0.length + s1.length)).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧
              (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (s0.length + s1.length)).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 (s0.length + s1.length)).toNat ≤ physAvail ∧
              mallocSlotsCost (BitVec.ofNat 64 (s0.length + s1.length)).toNat ≤ slotsAvail := by
          rw [htot_toNat]
          exact ⟨by omega, htot_max, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
        sym_call halloc
        refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
        obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
        rw [hbuf] at hnew_ne hnew_bnd ⊢
        rw [htot_toNat] at hnew_bnd ⊢
        sym_steps
        sym_branch hbr_oom
        · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
        · sym_steps
          sym_branch hbr_hi0
          · exfalso
            simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
              Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi0
            omega
          · sym_steps
            rw [ptsToUninit_add (addr := buf) (m := s0.length) (n := s1.length) (by omega)]
            have hne0 : BitVec.ofNat 64 s0.length ≠ 0#64 := ofNat64_ne_zero hz0 (by omega)
            sym_branch hbr_z0
            · exfalso; simp at hbr_z0; exact hne0 hbr_z0
            · sym_steps
              try rw [hadd0]
              have hs0_nat : (BitVec.ofNat 64 s0.length).toNat = s0.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hmc0_pure :
                  s0.length = (BitVec.ofNat 64 s0.length).toNat ∧
                    buf.toNat + (BitVec.ofNat 64 s0.length).toNat ≤ 2 ^ 64 ∧
                    p0.toNat + (BitVec.ofNat 64 s0.length).toNat ≤ 2 ^ 64 :=
                ⟨hs0_nat.symm, by rw [hs0_nat]; omega, by rw [hs0_nat]; exact hp0_bnd⟩
              rw [show ptsToUninit buf s0.length =
                ptsToUninit buf (BitVec.ofNat 64 s0.length).toNat by rw [hs0_nat]]
              have hmc0 := hmemcpy dq0 s0
              sym_call hmc0
              sym_steps
              try rw [hzero_add]
              have hsub1 : BitVec.ofNat 64 (s0.length + s1.length) - BitVec.ofNat 64 s0.length =
                  BitVec.ofNat 64 s1.length := by
                rw [ofNat64_sub (by omega) htot64, Nat.add_sub_cancel_left]
              rw [hsub1]
              sym_branch hbr_hi1
              · exfalso
                simp only [BitVec.lt_def, decide_eq_true_eq] at hbr_hi1
                omega
              · by_cases hz1 : s1.length = 0
                · have hs1 : s1 = [] := List.eq_nil_of_length_eq_zero hz1
                  subst hs1
                  simp only [List.length_nil, Nat.add_zero, ptsToUninit_zero,
                    List.append_nil] at htot63 hnew_bnd ⊢
                  sym_steps
                  sym_stack_free
                  simp only [ldp_pair_fst, ldp_pair_snd]
                  try rw [hadd0]
                  sym_ret
                  have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0)
                    (bufPtr := buf) (bs := s0) hsret24 htot63 hnew_ne hnew_bnd
                  simp only [hz0, ↓reduceIte] at hpack
                  refine Entails.trans ?_ (bupd_intro _)
                  sep_rw [hpack]
                  sep_cancel
                · have hne1 : BitVec.ofNat 64 s1.length ≠ 0#64 :=
                    ofNat64_ne_zero hz1 (by omega)
                  sym_branch hbr_z1
                  · exfalso; simp at hbr_z1; exact hne1 hbr_z1
                  · sym_steps
                    have hs1_nat : (BitVec.ofNat 64 s1.length).toNat = s1.length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have hdst1_bnd : (buf + BitVec.ofNat 64 s0.length).toNat + s1.length ≤ 2 ^ 64 := by
                      rw [BitVec.toNat_add, hs0_nat, Nat.mod_eq_of_lt (by omega)]; omega
                    have hmc1_pure :
                        s1.length = (BitVec.ofNat 64 s1.length).toNat ∧
                          (buf + BitVec.ofNat 64 s0.length).toNat +
                            (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 ∧
                          p1.toNat + (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 :=
                      ⟨hs1_nat.symm, by rw [hs1_nat]; exact hdst1_bnd,
                        by rw [hs1_nat]; exact hp1_bnd⟩
                    rw [show ptsToUninit (buf + BitVec.ofNat 64 s0.length) s1.length =
                      ptsToUninit (buf + BitVec.ofNat 64 s0.length) (BitVec.ofNat 64 s1.length).toNat
                      by rw [hs1_nat]]
                    have hmc1 := hmemcpy dq1 s1
                    sym_call hmc1
                    sym_steps
                    rw [ofNat64_add htot64]
                    sym_stack_free
                    simp only [ldp_pair_fst, ldp_pair_snd]
                    sym_ret
                    have hmerge : (ptsTo buf .full s0 ∗
                        ptsTo (buf + BitVec.ofNat 64 s0.length) .full s1) ⊢
                        ptsTo buf .full (s0 ++ s1) := by
                      rw [(ptsTo_append (by omega)).symm]
                      exact Entails.rfl
                    have hlen_app : (s0 ++ s1).length = s0.length + s1.length := List.length_append
                    have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0)
                      (bufPtr := buf) (bs := s0 ++ s1) hsret24
                      (by rw [hlen_app]; exact htot63) hnew_ne
                      (by rw [hlen_app]; exact hnew_bnd)
                    simp only [hlen_app, htot0, ↓reduceIte] at hpack
                    refine Entails.trans ?_ (bupd_intro _)
                    sep_rw [hmerge]
                    sep_rw [hpack]
                    sep_cancel
    · exfalso
      rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz
      simp at hbr_tbz

theorem slice_concat2_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hven_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
    (hven_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)) :
    AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
      (sliceConcat2ExactSpec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
        physAvail slotsAvail allocStackNeed) := by
  by_cases hz0 : s0.length = 0
  · rw [List.eq_nil_of_length_eq_zero hz0]
    exact slice_concat2_nil_ok m sret slicesPtr p0 p1 dqArr dq0 dq1 s1
      physAvail slotsAvail allocStackNeed hcode hven_shim hven_alloc hven_mc1 hshim halloc hmemcpy
  · exact slice_concat2_ne_ok m sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
      physAvail slotsAvail allocStackNeed hz0
      hcode hven_shim hven_alloc hven_mc0 hven_mc1 hshim halloc hmemcpy

theorem slice_concat2_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hven_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
    (hven_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)) :
    AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
      (sliceConcat2Spec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
        physAvail slotsAvail allocStackNeed) := by
  refine AbiCallOk.conseq
    (spec := sliceConcat2ExactSpec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
      physAvail slotsAvail allocStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (slice_concat2_exact_atom_ok m sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
      physAvail slotsAvail allocStackNeed
      hcode hven_shim hven_alloc hven_mc0 hven_mc1 hshim halloc hmemcpy)
  dsimp only [sliceConcat2ExactSpec, sliceConcat2Spec]
  sep_rw [spqrExactByteVecOwn_to_vec]
  exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.KdfConcat
