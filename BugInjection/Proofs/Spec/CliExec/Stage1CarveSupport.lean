/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Logic.Core
public import ProofLib.Object.StaticTypes
public import ProofLib.Object.Types
public import ProofLib.Object.ElfSlice
public import ProofLib.Process.FastElf
public import BugInjection.Proofs.Spec.CliExec.HoareHookBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1HookRules -- proof-setup: allow-public-import

/-!
# Per-Mutant Stage-1 `LinkPlacement` Carve Support (`Stage1CarveSupport`)

Provides reusable zero-TCB Lean helpers turning a mutant ELF's `ElfImage.parse`, `ElfImage.loadState`,
`s0.mem.KeepsFrozen s.mem`, a single `checkSliceTree` (`exact_refl_true`), a `Stage1CarveTree.checkAll`
(`exact_refl_true`), and a fast `sliceTreeNoSvc` (`exact_refl_true`) into:

1. **`FrozenRange` / `inFrozenRanges` / `rangeDisjointFromFrozen`**: fast decidable interval
   predicates for `frozenDom` that never unfold atom byte lists.
2. **`sliceNoSvc` / `sliceTreeNoSvc` / `decode_eq_svc0_imp`**: proves `NoSvcInMem` on
   `maskMem s.mem (fun a => frozenDom a = true)` by scanning every 4-byte aligned word in carved
   `.rx` code slices against `0xd4000001#32` (`SVC #0`) and confirming all carved `.rodata` slices
   lie in strict `PF_R` (non-`PF_W`, non-`PF_X`) `PT_LOAD` segments.
3. **`stage1CarveTree_sound` & `stage1CarveTree_masked_carve`**: discharges `hfrozen`, `NoSvcInMem`,
   and `memPool m frozenDom ⊢ |==> t.loadedCtx pl` for every memory `m` agreeing with `s.mem` on
   `frozenDom` (including `maskMem s.mem keepDom`), plus O(depth) persistent context projections
   (`dup_entails`, `proj_l`, `proj_r`) and SVC-free `VerifySigLeafCtx` / `VerifySigLoadedCtx`
   (definitionally matching `Stage1HookRules`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.Stage1CarveSupport

open Arm64
open Arm64.Process (ElfImage ProcessInputs)
open AtomSep (
  Entails SepPersistent SepProp addrRangeDom bupd_intro bupd_mono codeAt emp memPool
  memPool_false memPool_frozen_dup memPool_range_ro memPool_range_rx memPool_sub pers_dup ptsTo
  pure_sepConj_intro_left sepConj_elim_left sepConj_elim_right sepConj_mono sepExists_intro
)
open AtomSep.ObjLink (
  CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded
  codeAtomRealizesSlice dataAtomRealizesSlice phdrMapsFileSlice
  phdrMapsFileSlice_ro_strict_sound phdrMapsFileSlice_rx_sound
)
open AtomSep.Process (AllSlicesMatch SliceTree checkSliceTree checkSliceTree_sound)
open Symbolic.BugInjection.Proofs.CliExec.HoareHookBridge (
  NoSvcInMem maskMem maskMem_cells_of_mem maskMem_perm_of_mem maskMem_perm_of_not_mem
  maskMem_read8_of_mem
)

/-! ## 1. Fast Decidable `FrozenRange` & `frozenDom` Predicates -/

/-- A carved ELF virtual-address interval `[vaddr, vaddr + len)` with its segment class
    (`isRx = true` for `Perm.rx` `.text`, `isRx = false` for strict `Perm.ro` `.rodata`). -/
structure FrozenRange where
  vaddr : BitVec 64
  len : Nat
  isRx : Bool
  deriving DecidableEq, Repr

/-- Fast boolean membership test in a single non-wrapping `[vaddr, vaddr + len)` interval. -/
def inFrozenRange (r : FrozenRange) (a : BitVec 64) : Bool :=
  decide (r.vaddr.toNat ≤ a.toNat ∧ a.toNat < r.vaddr.toNat + r.len)

/-- Fast boolean membership predicate for a list of carved frozen ranges. -/
def inFrozenRanges : List FrozenRange → BitVec 64 → Bool
  | [], _ => false
  | r :: rs, a => inFrozenRange r a || inFrozenRanges rs a

/-- Fast boolean disjointness check between `[base, base + len)` and every range in `ranges`. -/
def rangeDisjointFromFrozen (ranges : List FrozenRange) (base : BitVec 64)
    (len : Nat) : Bool :=
  ranges.all fun r =>
    decide (base.toNat + len ≤ r.vaddr.toNat ∨ r.vaddr.toNat + r.len ≤ base.toNat)

theorem inFrozenRange_eq_true_iff (r : FrozenRange) (a : BitVec 64) :
    inFrozenRange r a = true ↔ r.vaddr.toNat ≤ a.toNat ∧ a.toNat < r.vaddr.toNat + r.len := by
  simp [inFrozenRange]

theorem inFrozenRanges_eq_true_iff :
    ∀ (ranges : List FrozenRange) (a : BitVec 64),
      inFrozenRanges ranges a = true ↔
        ∃ r ∈ ranges, r.vaddr.toNat ≤ a.toNat ∧ a.toNat < r.vaddr.toNat + r.len
  | [], _ => by simp [inFrozenRanges]
  | r :: rs, a => by
    simp only [inFrozenRanges, Bool.or_eq_true, inFrozenRange_eq_true_iff,
      inFrozenRanges_eq_true_iff rs a, List.mem_cons]
    constructor
    · rintro (hr | ⟨r', hr', hmem⟩)
      · exact ⟨r, Or.inl rfl, hr⟩
      · exact ⟨r', Or.inr hr', hmem⟩
    · rintro ⟨r', rfl | hr', hmem⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨r', hr', hmem⟩

theorem inFrozenRanges_append (r1 r2 : List FrozenRange) (a : BitVec 64) :
    inFrozenRanges (r1 ++ r2) a = (inFrozenRanges r1 a || inFrozenRanges r2 a) := by
  induction r1 with
  | nil => simp [inFrozenRanges]
  | cons r rs ih => simp [inFrozenRanges, ih, Bool.or_assoc]

theorem rangeDisjointFromFrozen_sound {ranges : List FrozenRange} {base : BitVec 64} {len : Nat}
    (hdisj : rangeDisjointFromFrozen ranges base len = true)
    (hnoWrap : base.toNat + len ≤ 2 ^ 64) :
    ∀ a : BitVec 64, (a - base).toNat < len → inFrozenRanges ranges a = false := by
  intro a ha
  have hall := List.all_eq_true.mp hdisj
  have ha_lt := a.isLt
  have hb_lt := base.isLt
  have ha_bounds : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
    by_cases hle : base.toNat ≤ a.toNat
    · have hsub : (a - base).toNat = a.toNat - base.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
      omega
    · have hsub : (a - base).toNat = 2 ^ 64 - base.toNat + a.toNat := by
        rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      omega
  cases hmem : inFrozenRanges ranges a with
  | false => rfl
  | true =>
    obtain ⟨r, hr_mem, hr_lo, hr_hi⟩ := (inFrozenRanges_eq_true_iff ranges a).mp hmem
    have hr_disj := decide_eq_true_eq.mp (hall r hr_mem)
    omega

private theorem inFrozenRange_of_addrRangeDom {r : FrozenRange}
    (hnoWrap : r.vaddr.toNat + r.len ≤ 2 ^ 64) {a : BitVec 64}
    (ha : addrRangeDom r.vaddr r.len a = true) :
    inFrozenRange r a = true := by
  unfold addrRangeDom at ha
  have hsub_lt : (a - r.vaddr).toNat < r.len := decide_eq_true_eq.mp ha
  have ha_lt := a.isLt
  have hv_lt := r.vaddr.isLt
  have hbounds : r.vaddr.toNat ≤ a.toNat ∧ a.toNat < r.vaddr.toNat + r.len := by
    by_cases hle : r.vaddr.toNat ≤ a.toNat
    · have hsub : (a - r.vaddr).toNat = a.toNat - r.vaddr.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
      omega
    · have hsub : (a - r.vaddr).toNat = 2 ^ 64 - r.vaddr.toNat + a.toNat := by
        rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      omega
  exact (inFrozenRange_eq_true_iff r a).mpr hbounds

/-! ## 2. Fast Boolean `SVC #0` Checker (`sliceNoSvc`) & `Arm64.decode` Soundness -/

/-- Check that every 4-byte little-endian word in `bs` is not `0xd4000001#32` (`SVC #0`), and that
    `bs.length` is a multiple of 4. Short-circuits on byte 0 (`!= 0x01#8`) for fast kernel reduction. -/
def sliceNoSvc : List (BitVec 8) → Bool
  | b0 :: b1 :: b2 :: b3 :: rest =>
    !(b0 == 0x01#8 && b1 == 0x00#8 && b2 == 0x00#8 && b3 == 0xd4#8) && sliceNoSvc rest
  | [] => true
  | _ => false

/-- Check `sliceNoSvc` on every leaf of a raw `SliceTree` (for all-RX trees). -/
def rawSliceTreeNoSvc : SliceTree → Bool
  | .empty => true
  | .leaf _ _ slice => sliceNoSvc slice
  | .node l r => rawSliceTreeNoSvc l && rawSliceTreeNoSvc r

private theorem word32_eq_svc0_iff (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0) = 0xd4000001#32 ↔
      b0 = 0x01#8 ∧ b1 = 0x00#8 ∧ b2 = 0x00#8 ∧ b3 = 0xd4#8 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := congrArg (fun x : BitVec 32 => x.extractLsb' 0 8) h
      have hl : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
          BitVec.getLsbD_append, ↓reduceIte]
      rw [hl] at h0; exact h0
    · have h1 := congrArg (fun x : BitVec 32 => x.extractLsb' 8 8) h
      have hl : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_append, show ¬ (8 + i < 8) by omega, ↓reduceIte,
          show 8 + i - 8 = i by omega]
      rw [hl] at h1; exact h1
    · have h2 := congrArg (fun x : BitVec 32 => x.extractLsb' 16 8) h
      have hl : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_append, show ¬ (16 + i < 8) by omega, show ¬ (16 + i - 8 < 8) by omega,
          ↓reduceIte, show 16 + i - 8 - 8 = i by omega]
      rw [hl] at h2; exact h2
    · have h3 := congrArg (fun x : BitVec 32 => x.extractLsb' 24 8) h
      have hl : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_append, show ¬ (24 + i < 8) by omega, show ¬ (24 + i - 8 < 8) by omega,
          show ¬ (24 + i - 8 - 8 < 8) by omega, ↓reduceIte, show 24 + i - 8 - 8 - 8 = i by omega]
      rw [hl] at h3; exact h3
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    decide

theorem sliceNoSvc_sound :
    ∀ (bs : List (BitVec 8)), sliceNoSvc bs = true →
      bs.length % 4 = 0 ∧
      ∀ (off : Nat), off % 4 = 0 → (h4 : off + 4 ≤ bs.length) →
        (bs[off + 3]'(by omega) ++ bs[off + 2]'(by omega) ++
          bs[off + 1]'(by omega) ++ bs[off]'(by omega)) ≠ 0xd4000001#32
  | [], _ => ⟨rfl, fun _ _ h4 => by simp at h4⟩
  | [_], h => by simp [sliceNoSvc] at h
  | [_, _], h => by simp [sliceNoSvc] at h
  | [_, _, _], h => by simp [sliceNoSvc] at h
  | b0 :: b1 :: b2 :: b3 :: rest, h => by
    unfold sliceNoSvc at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hcur, hrest⟩ := h
    obtain ⟨hlen, hrec⟩ := sliceNoSvc_sound rest hrest
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro off hoff4 h4
    rcases off with _ | _ | _ | _ | k
    · intro heq
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (word32_eq_svc0_iff b0 b1 b2 b3).mp heq
      subst hb0 hb1 hb2 hb3
      cases hcur
    · omega
    · omega
    · omega
    · have hk4 : k % 4 = 0 := by omega
      have hlen_k : k + 4 ≤ rest.length := by simp only [List.length_cons] at h4; omega
      exact hrec k hk4 hlen_k

private theorem svc0_of_mask_and_extract {w : BitVec 32}
    (hmask : (w &&& 0xffe0001f#32) = 0xd4000001#32)
    (hext : w.extractLsb' 5 16 = 0#16) :
    w = 0xd4000001#32 := by
  have hmid_zero : ∀ j : Nat, j < 32 → 5 ≤ j → j < 21 →
      (0xd4000001#32 : BitVec 32).getLsbD j = false := by
    decide
  have hmask_one : ∀ j : Nat, j < 32 → (j < 5 ∨ 21 ≤ j) →
      (0xffe0001f#32 : BitVec 32).getLsbD j = true := by
    decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hmid : 5 ≤ i ∧ i < 21
  · have hb := congrArg (fun x : BitVec 16 => x.getLsbD (i - 5)) hext
    simp only [BitVec.getLsbD_extractLsb', show i - 5 < 16 by omega, decide_true,
      Bool.true_and, show 5 + (i - 5) = i by omega, BitVec.getLsbD_zero] at hb
    rw [hb, hmid_zero i hi hmid.1 hmid.2]
  · have hm := congrArg (fun x : BitVec 32 => x.getLsbD i) hmask
    simp only [BitVec.getLsbD_and] at hm
    rw [hmask_one i hi (by omega), Bool.and_true] at hm
    exact hm

private theorem ite_ne {α : Type} {P : Prop} [Decidable P] {a b x : α}
    (ha : a ≠ x) (hb : b ≠ x) : (if P then a else b) ≠ x := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte]; exact ha
  · simp only [hp, ↓reduceIte]; exact hb

private theorem opt_match_ne {α β : Type} {o : Option α} {f : α → β} {d x : β}
    (hf : ∀ y, f y ≠ x) (hd : d ≠ x) :
    (match o with | some y => f y | none => d) ≠ x := by
  cases o with
  | none => exact hd
  | some y => exact hf y

private theorem mkLoadStoreInst_ne_svc0 (s o : Nat) (rt : Reg) (addr : AddrMode) :
    Arm64.mkLoadStoreInst s o rt addr ≠ some (Instr.system false 0#16) := by
  unfold Arm64.mkLoadStoreInst
  split <;> (intro h; cases h)

private theorem opt_map_simdScalar_ne_svc0 (o : Option SimdScalarInstr) :
    o.map Instr.simdScalar ≠ some (Instr.system false 0#16) := by
  cases o <;> (intro h; cases h)

private theorem ite_eq_elim {α : Type} {P : Prop} [Decidable P] {a b x : α}
    (h : (if P then a else b) = x) (ha : a ≠ x) : b = x := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact False.elim (ha h)
  · simp only [hp, ↓reduceIte] at h; exact h

private theorem ite_eq_elim_pos {α : Type} {P Q : Prop} [Decidable P] {a b x : α}
    (h : (if P then a else b) = x) (ha : P → a = x → Q) (hb : b ≠ x) : Q := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact ha hp h
  · simp only [hp, ↓reduceIte] at h; exact False.elim (hb h)

local syntax "close_ne_svc0" : tactic
local macro_rules
  | `(tactic| close_ne_svc0) =>
    `(tactic|
      first
      | (intro hc; cases hc)
      | exact mkLoadStoreInst_ne_svc0 _ _ _ _
      | exact opt_map_simdScalar_ne_svc0 _
      | (apply ite_ne <;> close_ne_svc0)
      | (apply opt_match_ne; · (intro _; close_ne_svc0); · close_ne_svc0)
      | (dsimp only; split <;> close_ne_svc0)
      | (split <;> close_ne_svc0))

/-- Only the raw machine word `0xd4000001#32` decodes to `SVC #0` (`Instr.system false 0#16`). -/
theorem decode_eq_svc0_imp (w : BitVec 32)
    (h : Arm64.decode w = some (.system false 0#16)) :
    w = 0xd4000001#32 := by
  delta Arm64.decode at h
  have h := ite_eq_elim h (fun hc => by cases hc)
  refine ite_eq_elim_pos h (fun h2 hEq => ?_) ?_
  · have hmask : (w &&& 0xffe0001f#32) = 0xd4000001#32 := beq_iff_eq.mp h2
    injection hEq with hi
    injection hi with _ hext
    exact svc0_of_mask_and_extract hmask hext
  · repeat (apply ite_ne; · close_ne_svc0)
    close_ne_svc0

/-! ## 3. `Stage1CarveEntry` & `Stage1CarveTree` Definitions -/

/-- A single carved Stage-1 ELF slice entry:
    - `.code`: executable `.rx` `CodeAtom` with its relocated ELF slice.
    - `.ro`: strict read-only (`PF_R`, non-`PF_W`, non-`PF_X`) `ObjDataAtom` with an explicit slice
      (used for relocated `.rodata` atoms such as `ED25519_BASEPOINT_TABLE`).
    - `.roSelf`: relocation-free strict read-only `ObjDataAtom` whose ELF slice equals `atom.bytes`
      directly (zero-copy: `checkSliceTree` verifies `atom.bytes` via `fastMatchBytes` and
      `dataAtomRealizesSlice` follows structurally without scanning `atom.bytes` again). -/
inductive Stage1CarveEntry where
  | code (fileOff len : Nat) (atom : CodeAtom) (slice : List (BitVec 8))
  | ro (fileOff len : Nat) (atom : ObjDataAtom) (slice : List (BitVec 8))
  | roSelf (fileOff len : Nat) (atom : ObjDataAtom)

/-- Convert a `Stage1CarveEntry` into its `SliceTree` leaf without unfolding `atom.bytes`. -/
def Stage1CarveEntry.toSliceTree : Stage1CarveEntry → SliceTree
  | .code fileOff len _ slice => .leaf fileOff len slice
  | .ro fileOff len _ slice => .leaf fileOff len slice
  | .roSelf fileOff len atom => .leaf fileOff len atom.bytes

/-- Convert a `Stage1CarveEntry` into its `FrozenRange` under `pl` without unfolding `atom.bytes`. -/
def Stage1CarveEntry.toFrozenRange (pl : LinkPlacement) : Stage1CarveEntry → FrozenRange
  | .code _ len atom _ => ⟨pl.atomAddr atom.id, len, true⟩
  | .ro _ len atom _ => ⟨pl.atomAddr atom.id, len, false⟩
  | .roSelf _ len atom => ⟨pl.atomAddr atom.id, len, false⟩

/-- Persistent separation-logic ownership of a single carved `Stage1CarveEntry`. -/
def Stage1CarveEntry.loadedCtx (pl : LinkPlacement) : Stage1CarveEntry → SepProp
  | .code _ _ atom _ => CodeAtomLoaded atom pl
  | .ro _ _ atom _ => RODataAtomLoaded atom pl
  | .roSelf _ _ atom => RODataAtomLoaded atom pl

instance instSepPersistentStage1CarveEntryLoadedCtx (pl : LinkPlacement) (e : Stage1CarveEntry) :
    SepPersistent (e.loadedCtx pl) := by
  cases e <;> dsimp only [Stage1CarveEntry.loadedCtx] <;> infer_instance

/-- Computable `PT_LOAD` + relocation realization check for a single `Stage1CarveEntry`. -/
def Stage1CarveEntry.check (ePhnum : Nat) (hdrBytes : List (BitVec 8))
    (pl : LinkPlacement) : Stage1CarveEntry → Bool
  | .code fileOff len atom slice =>
    let base := pl.atomAddr atom.id
    len == atom.bytes.length &&
    base.toNat % 4 == 0 &&
    phdrMapsFileSlice hdrBytes ePhnum fileOff base len 5 2 &&
    codeAtomRealizesSlice atom pl slice
  | .ro fileOff len atom slice =>
    let base := pl.atomAddr atom.id
    len == atom.size &&
    atom.kind.isReadOnly &&
    phdrMapsFileSlice hdrBytes ePhnum fileOff base len 4 3 &&
    dataAtomRealizesSlice atom pl slice
  | .roSelf fileOff len atom =>
    let base := pl.atomAddr atom.id
    len == atom.size &&
    atom.relocs.isEmpty &&
    atom.kind.isReadOnly &&
    base.toNat % Nat.max atom.align 1 == 0 &&
    decide (base.toNat + atom.size ≤ 2 ^ 48) &&
    phdrMapsFileSlice hdrBytes ePhnum fileOff base len 4 3

/-- Fast `SVC #0`-absence check for a single `Stage1CarveEntry` (checks `.code` slices; `.ro` /
    `.roSelf` entries are non-executable `Perm.ro` so they can never execute `SVC #0`). -/
def Stage1CarveEntry.noSvc : Stage1CarveEntry → Bool
  | .code _ _ _ slice => sliceNoSvc slice
  | .ro _ _ _ _ => true
  | .roSelf _ _ _ => true

/-- Balanced binary tree of carved Stage-1 ELF entries ordered by monotonically non-overlapping
    file offsets. -/
inductive Stage1CarveTree where
  | empty
  | leaf (e : Stage1CarveEntry)
  | node (l r : Stage1CarveTree)

/-- Project a `Stage1CarveTree` into a `SliceTree` for single-pass `checkSliceTree`. -/
def Stage1CarveTree.toSliceTree : Stage1CarveTree → SliceTree
  | .empty => .empty
  | .leaf e => e.toSliceTree
  | .node l r => .node l.toSliceTree r.toSliceTree

/-- Flatten a `Stage1CarveTree` into its `List FrozenRange` under `pl`. -/
def Stage1CarveTree.toFrozenRanges (pl : LinkPlacement) :
    Stage1CarveTree → List FrozenRange
  | .empty => []
  | .leaf e => [e.toFrozenRange pl]
  | .node l r => l.toFrozenRanges pl ++ r.toFrozenRanges pl

/-- Check `PT_LOAD` mapping and relocation realization on every leaf of a `Stage1CarveTree`. -/
def Stage1CarveTree.checkAll (ePhnum : Nat) (hdrBytes : List (BitVec 8))
    (pl : LinkPlacement) : Stage1CarveTree → Bool
  | .empty => true
  | .leaf e => e.check ePhnum hdrBytes pl
  | .node l r => l.checkAll ePhnum hdrBytes pl && r.checkAll ePhnum hdrBytes pl

theorem Stage1CarveTree.checkAll_node {ePhnum : Nat} {hdrBytes : List (BitVec 8)}
    {pl : LinkPlacement} {l r : Stage1CarveTree}
    (hl : l.checkAll ePhnum hdrBytes pl = true)
    (hr : r.checkAll ePhnum hdrBytes pl = true) :
    (Stage1CarveTree.node l r).checkAll ePhnum hdrBytes pl = true := by
  simp only [Stage1CarveTree.checkAll, hl, hr, Bool.and_self]

/-- Fast `rfl_kernel` `SVC #0`-absence check across every `.rx` `CodeAtom` leaf of a
    `Stage1CarveTree`. -/
def sliceTreeNoSvc : Stage1CarveTree → Bool
  | .empty => true
  | .leaf e => e.noSvc
  | .node l r => sliceTreeNoSvc l && sliceTreeNoSvc r

theorem sliceTreeNoSvc_node {l r : Stage1CarveTree}
    (hl : sliceTreeNoSvc l = true) (hr : sliceTreeNoSvc r = true) :
    sliceTreeNoSvc (.node l r) = true := by
  simp only [sliceTreeNoSvc, hl, hr, Bool.and_self]

/-- Balanced persistent `SepProp` conjunction of all carved atoms in a `Stage1CarveTree`. -/
def Stage1CarveTree.loadedCtx (pl : LinkPlacement) : Stage1CarveTree → SepProp
  | .empty => emp
  | .leaf e => e.loadedCtx pl
  | .node l r => l.loadedCtx pl ∗ r.loadedCtx pl

instance instSepPersistentStage1CarveTreeLoadedCtx (pl : LinkPlacement) (t : Stage1CarveTree) :
    SepPersistent (t.loadedCtx pl) := by
  induction t with
  | empty => dsimp only [Stage1CarveTree.loadedCtx]; infer_instance
  | leaf e => dsimp only [Stage1CarveTree.loadedCtx]; infer_instance
  | node l r ihl ihr => dsimp only [Stage1CarveTree.loadedCtx]; infer_instance

/-! ## 4. Soundness of `Stage1CarveTree` (`hfrozen`, `NoSvcInMem`, and `memPool` Carving) -/

private theorem dataAtomRealizesBytes_self_noRelocs {atom : ObjDataAtom} {pl : LinkPlacement}
    {base : BitVec 64} (hnorel : atom.relocs = []) :
    ∀ (fuel off : Nat) (rest : List (BitVec 8)),
      atom.size ≤ off + fuel →
      AtomSep.ObjLink.dataAtomRealizesBytes atom pl base fuel off rest rest = true
  | 0, off, _, hle => by
    unfold AtomSep.ObjLink.dataAtomRealizesBytes
    exact decide_eq_true (by omega)
  | fuel + 1, off, rest, hle => by
    unfold AtomSep.ObjLink.dataAtomRealizesBytes
    by_cases hge : off ≥ atom.size
    · simp only [hge, ↓reduceIte]
    · simp only [hge, ↓reduceIte]
      have hnone : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
      rw [hnone]
      simp only [beq_self_eq_true, Bool.true_and]
      exact dataAtomRealizesBytes_self_noRelocs hnorel fuel (off + 1) rest.tail (by omega)

/-- Zero-copy `dataAtomRealizesSlice` for any relocation-free `ObjDataAtom` using `atom.bytes`. -/
theorem dataAtomRealizesSlice_self_noRelocs {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [])
    (hlen : atom.bytes.length = atom.size)
    (halign : (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0)
    (hbnd : (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48) :
    dataAtomRealizesSlice atom pl atom.bytes = true := by
  unfold dataAtomRealizesSlice
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨hlen, halign⟩, hbnd⟩,
    dataAtomRealizesBytes_self_noRelocs hnorel atom.size 0 atom.bytes (by omega)⟩

private theorem keepsFrozen_isLazyFree {m0 m : Memory} {a : BitVec 64}
    (hkf : m0.KeepsFrozen m) (hfrz : m0.Frozen a) :
    m.isLazyFree a = m0.isLazyFree a := by
  have hvm := (hkf a hfrz).2.2
  simp only [Mem.isLazyFree, Mem.vmMeta] at hvm ⊢
  cases hc0 : m0.cells a with
  | none =>
    rw [hc0] at hvm
    cases hcm : m.cells a with
    | none => rfl
    | some cb =>
      rcases cb with ⟨_ | ⟨p, v⟩, b⟩
      · rfl
      · rw [hcm] at hvm; cases hvm
  | some cb0 =>
    rcases cb0 with ⟨_ | ⟨p0, v0⟩, b0⟩
    · rw [hc0] at hvm
      cases hcm : m.cells a with
      | none => rfl
      | some cb =>
        rcases cb with ⟨_ | ⟨p, v⟩, b⟩
        · rfl
        · rw [hcm] at hvm; cases hvm
    · rw [hc0] at hvm
      cases hcm : m.cells a with
      | none => rw [hcm] at hvm; cases hvm
      | some cb =>
        rcases cb with ⟨_ | ⟨p, v⟩, b⟩
        · rw [hcm] at hvm; cases hvm
        · rw [hcm] at hvm
          injection hvm with hv
          rw [hv]

private theorem entry_pointwise_of_checks
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {s0 s : State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat} {pl : LinkPlacement} {e : Stage1CarveEntry}
    (hparse : ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hkf : s0.mem.KeepsFrozen s.mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hmatch : AllSlicesMatch elfBytes e.toSliceTree)
    (hcheck : e.check ePhnum hdrBytes pl = true)
    (hnosvc : e.noSvc = true) :
    let r := e.toFrozenRange pl
    r.vaddr.toNat + r.len ≤ 2 ^ 64 ∧
    (∀ i, i < r.len →
      (if r.isRx then s.mem.perm (r.vaddr + BitVec.ofNat 64 i) = some Perm.rx
       else s.mem.perm (r.vaddr + BitVec.ofNat 64 i) = some Perm.ro) ∧
      s.mem.isLazyFree (r.vaddr + BitVec.ofNat 64 i) = false) ∧
    (r.isRx = true →
      r.vaddr.toNat % 4 = 0 ∧ r.len % 4 = 0 ∧
      ∀ (off : Nat), off % 4 = 0 → off + 4 ≤ r.len →
        s.mem.read32 (r.vaddr + BitVec.ofNat 64 off) ≠ 0xd4000001#32) ∧
    (∀ (m : Memory) (dom : BitVec 64 → Bool),
      (∀ a, inFrozenRange r a = true → dom a = true) →
      (∀ a, inFrozenRange r a = true → m.cells a = s.mem.cells a) →
      memPool m dom ⊢ e.loadedCtx pl) := by
  cases e with
  | code fileOff len atom slice =>
    dsimp only [Stage1CarveEntry.toSliceTree, Stage1CarveEntry.toFrozenRange,
      Stage1CarveEntry.check, Stage1CarveEntry.noSvc, Stage1CarveEntry.loadedCtx] at hmatch hcheck hnosvc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨hlen_eq, halign4⟩, hphdr⟩, hreal⟩ := hcheck
    obtain ⟨hbrk, hslen, _, hpt0⟩ :=
      phdrMapsFileSlice_rx_sound hparse hload hhdr hmatch.2 hphdr
    have hnoWrap : (pl.atomAddr atom.id).toNat + len ≤ 2 ^ 64 :=
      Nat.le_trans hbrk (Nat.le_of_lt img.brkStart.isLt)
    have hpt : ∀ i (hi : i < len),
        s.mem.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.rx ∧
        s.mem.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
        s.mem.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'(by omega) := by
      intro i hi
      obtain ⟨hp0, hnlf0, hr0⟩ := hpt0 i hi
      have hfrz : s0.mem.Frozen (pl.atomAddr atom.id + BitVec.ofNat 64 i) := by
        simp [Mem.Frozen, hp0, Perm.rx, Perm.frozen]
      obtain ⟨hr_eq, hp_eq, _⟩ := hkf _ hfrz
      have hnlf_eq := keepsFrozen_isLazyFree hkf hfrz
      exact ⟨hp_eq.trans hp0, hnlf_eq.trans hnlf0, hr_eq.trans hr0⟩
    obtain ⟨hslen4, hnosvc_word⟩ := sliceNoSvc_sound slice hnosvc
    refine ⟨hnoWrap, fun i hi => ⟨(hpt i hi).1, (hpt i hi).2.1⟩, ?_, ?_⟩
    · intro _
      refine ⟨halign4, by omega, ?_⟩
      intro off hoff4 h4
      have haddr_k : ∀ k : Nat,
          (pl.atomAddr atom.id + BitVec.ofNat 64 off) + BitVec.ofNat 64 k =
            pl.atomAddr atom.id + BitVec.ofNat 64 (off + k) := fun k => by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      have h0 := (hpt off (by omega)).2.2
      have h1 := (hpt (off + 1) (by omega)).2.2
      have h2 := (hpt (off + 2) (by omega)).2.2
      have h3 := (hpt (off + 3) (by omega)).2.2
      simp only [Mem.read32, BitVec.add_zero, haddr_k 1, haddr_k 2, haddr_k 3, h0, h1, h2, h3]
      exact hnosvc_word off hoff4 (by omega)
    · intro m dom hdom hm
      have hsub : ∀ a, addrRangeDom (pl.atomAddr atom.id) slice.length a = true → dom a = true := by
        intro a ha
        apply hdom
        exact inFrozenRange_of_addrRangeDom (r := ⟨pl.atomAddr atom.id, len, true⟩) hnoWrap
          (by rwa [hslen] at ha)
      have hm_rx : ∀ i (hi : i < slice.length),
          m.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.rx ∧
          m.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
          m.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'hi := by
        intro i hi
        have hi_len : i < len := by omega
        have ha_in : inFrozenRange ⟨pl.atomAddr atom.id, len, true⟩
            (pl.atomAddr atom.id + BitVec.ofNat 64 i) = true := by
          apply (inFrozenRange_eq_true_iff _ _).mpr
          dsimp only
          have htoNat : (pl.atomAddr atom.id + BitVec.ofNat 64 i).toNat =
              (pl.atomAddr atom.id).toNat + i := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hc := hm _ ha_in
        obtain ⟨hp, hnlf, hr⟩ := hpt i hi_len
        exact ⟨by simp only [Mem.perm, hc]; exact hp,
               by simp only [Mem.isLazyFree, hc]; exact hnlf,
               by simp only [Mem.read8, hc]; exact hr⟩
      have hpool := memPool_range_rx m (pl.atomAddr atom.id) slice (by omega) hm_rx
      unfold CodeAtomLoaded
      refine Entails.trans (memPool_sub m hsub) ?_
      rw [hpool]
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
        (sepExists_intro (fun sl => ⌜codeAtomRealizesSlice atom pl sl = true⌝ ∗
          codeAt (pl.atomAddr atom.id) sl) slice)
  | ro fileOff len atom slice =>
    dsimp only [Stage1CarveEntry.toSliceTree, Stage1CarveEntry.toFrozenRange,
      Stage1CarveEntry.check, Stage1CarveEntry.noSvc, Stage1CarveEntry.loadedCtx] at hmatch hcheck hnosvc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨hlen_eq, _⟩, hphdr⟩, hreal⟩ := hcheck
    obtain ⟨hbrk, hslen, _, hpt0⟩ :=
      phdrMapsFileSlice_ro_strict_sound hparse hload hhdr hmatch.2 hphdr
    have hnoWrap : (pl.atomAddr atom.id).toNat + len ≤ 2 ^ 64 :=
      Nat.le_trans hbrk (Nat.le_of_lt img.brkStart.isLt)
    have hpt : ∀ i (hi : i < len),
        s.mem.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.ro ∧
        s.mem.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
        s.mem.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'(by omega) := by
      intro i hi
      obtain ⟨hp0, hnlf0, hr0⟩ := hpt0 i hi
      have hfrz : s0.mem.Frozen (pl.atomAddr atom.id + BitVec.ofNat 64 i) := by
        simp [Mem.Frozen, hp0, Perm.ro, Perm.frozen]
      obtain ⟨hr_eq, hp_eq, _⟩ := hkf _ hfrz
      have hnlf_eq := keepsFrozen_isLazyFree hkf hfrz
      exact ⟨hp_eq.trans hp0, hnlf_eq.trans hnlf0, hr_eq.trans hr0⟩
    refine ⟨hnoWrap, fun i hi => ⟨(hpt i hi).1, (hpt i hi).2.1⟩, (fun h => by cases h), ?_⟩
    intro m dom hdom hm
    have hsub : ∀ a, addrRangeDom (pl.atomAddr atom.id) slice.length a = true → dom a = true := by
      intro a ha
      apply hdom
      exact inFrozenRange_of_addrRangeDom (r := ⟨pl.atomAddr atom.id, len, false⟩) hnoWrap
        (by rwa [hslen] at ha)
    have hm_ro : ∀ i (hi : i < slice.length),
        m.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.ro ∧
        m.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
        m.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'hi := by
      intro i hi
      have hi_len : i < len := by omega
      have ha_in : inFrozenRange ⟨pl.atomAddr atom.id, len, false⟩
          (pl.atomAddr atom.id + BitVec.ofNat 64 i) = true := by
        apply (inFrozenRange_eq_true_iff _ _).mpr
        dsimp only
        have htoNat : (pl.atomAddr atom.id + BitVec.ofNat 64 i).toNat =
            (pl.atomAddr atom.id).toNat + i := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hc := hm _ ha_in
      obtain ⟨hp, hnlf, hr⟩ := hpt i hi_len
      exact ⟨by simp only [Mem.perm, hc]; exact hp,
             by simp only [Mem.isLazyFree, hc]; exact hnlf,
             by simp only [Mem.read8, hc]; exact hr⟩
    have hpool := memPool_range_ro m (pl.atomAddr atom.id) slice (by omega) hm_ro
    unfold RODataAtomLoaded
    refine Entails.trans (memPool_sub m hsub) ?_
    rw [hpool]
    exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
      (sepExists_intro (fun sl => ⌜dataAtomRealizesSlice atom pl sl = true⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded sl) slice)
  | roSelf fileOff len atom =>
    dsimp only [Stage1CarveEntry.toSliceTree, Stage1CarveEntry.toFrozenRange,
      Stage1CarveEntry.check, Stage1CarveEntry.noSvc, Stage1CarveEntry.loadedCtx] at hmatch hcheck hnosvc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨hlen_eq, hnorel_b⟩, _⟩, halign⟩, hbnd⟩, hphdr⟩ := hcheck
    have hnorel : atom.relocs = [] := List.isEmpty_iff.mp hnorel_b
    obtain ⟨hbrk, hslen, _, hpt0⟩ :=
      phdrMapsFileSlice_ro_strict_sound hparse hload hhdr hmatch.2 hphdr
    have hreal : dataAtomRealizesSlice atom pl atom.bytes = true :=
      dataAtomRealizesSlice_self_noRelocs hnorel (hslen.trans hlen_eq) halign hbnd
    have hnoWrap : (pl.atomAddr atom.id).toNat + len ≤ 2 ^ 64 :=
      Nat.le_trans hbrk (Nat.le_of_lt img.brkStart.isLt)
    have hpt : ∀ i (hi : i < len),
        s.mem.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.ro ∧
        s.mem.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
        s.mem.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = atom.bytes[i]'(by omega) := by
      intro i hi
      obtain ⟨hp0, hnlf0, hr0⟩ := hpt0 i hi
      have hfrz : s0.mem.Frozen (pl.atomAddr atom.id + BitVec.ofNat 64 i) := by
        simp [Mem.Frozen, hp0, Perm.ro, Perm.frozen]
      obtain ⟨hr_eq, hp_eq, _⟩ := hkf _ hfrz
      have hnlf_eq := keepsFrozen_isLazyFree hkf hfrz
      exact ⟨hp_eq.trans hp0, hnlf_eq.trans hnlf0, hr_eq.trans hr0⟩
    refine ⟨hnoWrap, fun i hi => ⟨(hpt i hi).1, (hpt i hi).2.1⟩, (fun h => by cases h), ?_⟩
    intro m dom hdom hm
    have hsub : ∀ a, addrRangeDom (pl.atomAddr atom.id) atom.bytes.length a = true → dom a = true := by
      intro a ha
      apply hdom
      exact inFrozenRange_of_addrRangeDom (r := ⟨pl.atomAddr atom.id, len, false⟩) hnoWrap
        (by rwa [hslen] at ha)
    have hm_ro : ∀ i (hi : i < atom.bytes.length),
        m.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.ro ∧
        m.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
        m.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = atom.bytes[i]'hi := by
      intro i hi
      have hi_len : i < len := by omega
      have ha_in : inFrozenRange ⟨pl.atomAddr atom.id, len, false⟩
          (pl.atomAddr atom.id + BitVec.ofNat 64 i) = true := by
        apply (inFrozenRange_eq_true_iff _ _).mpr
        dsimp only
        have htoNat : (pl.atomAddr atom.id + BitVec.ofNat 64 i).toNat =
            (pl.atomAddr atom.id).toNat + i := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hc := hm _ ha_in
      obtain ⟨hp, hnlf, hr⟩ := hpt i hi_len
      exact ⟨by simp only [Mem.perm, hc]; exact hp,
             by simp only [Mem.isLazyFree, hc]; exact hnlf,
             by simp only [Mem.read8, hc]; exact hr⟩
    have hpool := memPool_range_ro m (pl.atomAddr atom.id) atom.bytes (by omega) hm_ro
    unfold RODataAtomLoaded
    refine Entails.trans (memPool_sub m hsub) ?_
    rw [hpool]
    exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
      (sepExists_intro (fun sl => ⌜dataAtomRealizesSlice atom pl sl = true⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded sl) atom.bytes)

private theorem tree_invariants_of_checks
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {s0 s : State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hkf : s0.mem.KeepsFrozen s.mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum)) :
    ∀ (t : Stage1CarveTree),
      AllSlicesMatch elfBytes t.toSliceTree →
      t.checkAll ePhnum hdrBytes pl = true →
      sliceTreeNoSvc t = true →
      (∀ r ∈ t.toFrozenRanges pl,
        r.vaddr.toNat + r.len ≤ 2 ^ 64 ∧
        (∀ i, i < r.len →
          (if r.isRx then s.mem.perm (r.vaddr + BitVec.ofNat 64 i) = some Perm.rx
           else s.mem.perm (r.vaddr + BitVec.ofNat 64 i) = some Perm.ro) ∧
          s.mem.isLazyFree (r.vaddr + BitVec.ofNat 64 i) = false) ∧
        (r.isRx = true →
          r.vaddr.toNat % 4 = 0 ∧ r.len % 4 = 0 ∧
          ∀ (off : Nat), off % 4 = 0 → off + 4 ≤ r.len →
            s.mem.read32 (r.vaddr + BitVec.ofNat 64 off) ≠ 0xd4000001#32)) ∧
      (∀ (m : Memory) (dom : BitVec 64 → Bool),
        (∀ a, dom a = true →
          (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false) →
        (∀ a, inFrozenRanges (t.toFrozenRanges pl) a = true → dom a = true) →
        (∀ a, inFrozenRanges (t.toFrozenRanges pl) a = true → m.cells a = s.mem.cells a) →
        memPool m dom ⊢ t.loadedCtx pl)
  | .empty, _, _, _ => by
    refine ⟨(fun _ hr => by cases hr), fun m dom _ _ _ => ?_⟩
    dsimp only [Stage1CarveTree.loadedCtx]
    have hsub : ∀ a, (fun _ => false) a = true → dom a = true := fun _ h => by cases h
    have h := memPool_sub m hsub
    rwa [memPool_false] at h
  | .leaf e, hmatch, hcheck, hnosvc => by
    obtain ⟨hnoWrap, hperm, hsvc, hcarve⟩ :=
      entry_pointwise_of_checks hparse hload hkf hhdr hmatch hcheck hnosvc
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [Stage1CarveTree.toFrozenRanges, List.mem_singleton] at hr
      subst hr
      exact ⟨hnoWrap, hperm, hsvc⟩
    · intro m dom _ hdom hm
      dsimp only [Stage1CarveTree.loadedCtx]
      exact hcarve m dom
        (fun a ha => hdom a (by simp [Stage1CarveTree.toFrozenRanges, inFrozenRanges, ha]))
        (fun a ha => hm a (by simp [Stage1CarveTree.toFrozenRanges, inFrozenRanges, ha]))
  | .node l r, hmatch, hcheck, hnosvc => by
    dsimp only [Stage1CarveTree.toSliceTree, AllSlicesMatch, Stage1CarveTree.checkAll,
      sliceTreeNoSvc] at hmatch hcheck hnosvc
    simp only [Bool.and_eq_true] at hcheck hnosvc
    obtain ⟨hl_inv, hl_carve⟩ :=
      tree_invariants_of_checks hparse hload hkf hhdr l hmatch.1 hcheck.1 hnosvc.1
    obtain ⟨hr_inv, hr_carve⟩ :=
      tree_invariants_of_checks hparse hload hkf hhdr r hmatch.2 hcheck.2 hnosvc.2
    refine ⟨?_, ?_⟩
    · intro rng hrng
      simp only [Stage1CarveTree.toFrozenRanges, List.mem_append] at hrng
      rcases hrng with hl | hr
      · exact hl_inv rng hl
      · exact hr_inv rng hr
    · intro m dom hfrz_dom hdom hm
      dsimp only [Stage1CarveTree.loadedCtx]
      rw [memPool_frozen_dup m hfrz_dom]
      refine sepConj_mono ?_ ?_
      · exact hl_carve m dom hfrz_dom
          (fun a ha => hdom a (by
            simp only [Stage1CarveTree.toFrozenRanges, inFrozenRanges_append, ha, Bool.true_or]))
          (fun a ha => hm a (by
            simp only [Stage1CarveTree.toFrozenRanges, inFrozenRanges_append, ha, Bool.true_or]))
      · exact hr_carve m dom hfrz_dom
          (fun a ha => hdom a (by
            simp only [Stage1CarveTree.toFrozenRanges, inFrozenRanges_append, ha, Bool.or_true]))
          (fun a ha => hm a (by
            simp only [Stage1CarveTree.toFrozenRanges, inFrozenRanges_append, ha, Bool.or_true]))

private theorem add_sub_toNat_eq {v a : BitVec 64} (hle : v.toNat ≤ a.toNat) :
    v + BitVec.ofNat 64 (a.toNat - v.toNat) = a := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hv := v.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Master Stage-1 carving theorem: given a single `checkSliceTree` proof, a `Stage1CarveTree.checkAll`
    proof, and a `sliceTreeNoSvc` proof, discharges simultaneously:
    1. `hfrozen`: every byte in `inFrozenRanges ranges` is `Perm.rx` or `Perm.ro` and non-`lazyFree`.
    2. `NoSvcInMem (maskMem s.mem (fun a => inFrozenRanges ranges a = true))`.
    3. `memPool m (inFrozenRanges ranges) ⊢ |==> t.loadedCtx pl` for every memory `m` agreeing with
       `s.mem` on `inFrozenRanges ranges`. -/
theorem stage1CarveTree_sound
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {s0 s : State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {pl : LinkPlacement} {t : Stage1CarveTree} {ranges : List FrozenRange}
    (hparse : ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hkf : s0.mem.KeepsFrozen s.mem)
    (hsliceTree : checkSliceTree elfBytes
      (.node (.leaf 0 (64 + 56 * ePhnum) hdrBytes) t.toSliceTree) = true)
    (hcheck : t.checkAll ePhnum hdrBytes pl = true)
    (hnosvc : sliceTreeNoSvc t = true)
    (hranges : ranges = t.toFrozenRanges pl := by rfl) :
    (∀ a, inFrozenRanges ranges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false) ∧
    NoSvcInMem (maskMem s.mem (fun a => inFrozenRanges ranges a = true)) ∧
    (∀ m : Memory,
      (∀ a, inFrozenRanges ranges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges ranges) ⊢ |==> t.loadedCtx pl) := by
  subst hranges
  have hmatch := checkSliceTree_sound hsliceTree
  have hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum) := by
    simpa only [List.drop_zero] using hmatch.1.2
  obtain ⟨hinv, hcarve⟩ :=
    tree_invariants_of_checks hparse hload hkf hhdr t hmatch.2 hcheck hnosvc
  have hfrozen : ∀ a, inFrozenRanges (t.toFrozenRanges pl) a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false := by
    intro a ha
    obtain ⟨r, hr_mem, hlo, hhi⟩ := (inFrozenRanges_eq_true_iff _ a).mp ha
    obtain ⟨_, hperm, _⟩ := hinv r hr_mem
    have hi : a.toNat - r.vaddr.toNat < r.len := by omega
    obtain ⟨hp, hnlf⟩ := hperm (a.toNat - r.vaddr.toNat) hi
    rw [add_sub_toNat_eq hlo] at hp hnlf
    cases hrx : r.isRx
    · simp only [hrx, Bool.false_eq_true, ↓reduceIte] at hp
      exact ⟨Or.inr hp, hnlf⟩
    · simp only [hrx, ↓reduceIte] at hp
      exact ⟨Or.inl hp, hnlf⟩
  have hns : NoSvcInMem (maskMem s.mem (fun a => inFrozenRanges (t.toFrozenRanges pl) a = true)) := by
    intro pc halign hce
    simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true] at hce
    obtain ⟨hx0, _, _, _⟩ := hce
    have hpc_in : inFrozenRanges (t.toFrozenRanges pl) pc = true := by
      cases hf : inFrozenRanges (t.toFrozenRanges pl) pc with
      | true => rfl
      | false =>
        have hnot : ¬ (inFrozenRanges (t.toFrozenRanges pl) pc = true) := by simp [hf]
        rw [maskMem_perm_of_not_mem hnot] at hx0
        exact False.elim (Bool.false_ne_true hx0)
    obtain ⟨r, hr_mem, hlo, hhi⟩ := (inFrozenRanges_eq_true_iff _ pc).mp hpc_in
    obtain ⟨hnoWrap, hperm, hsvc⟩ := hinv r hr_mem
    have hrx : r.isRx = true := by
      cases hrb : r.isRx with
      | true => rfl
      | false =>
        have hi : pc.toNat - r.vaddr.toNat < r.len := by omega
        have hp := (hperm (pc.toNat - r.vaddr.toNat) hi).1
        simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hp
        rw [add_sub_toNat_eq hlo] at hp
        rw [maskMem_perm_of_mem hpc_in, hp] at hx0
        exact False.elim (Bool.false_ne_true hx0)
    obtain ⟨hv4, hlen4, hne_svc⟩ := hsvc hrx
    let off := pc.toNat - r.vaddr.toNat
    have hoff4 : off % 4 = 0 := by omega
    have hoff_lt : off + 4 ≤ r.len := by omega
    have hpc_eq : r.vaddr + BitVec.ofNat 64 off = pc := add_sub_toNat_eq hlo
    have hbyte_in : ∀ k : Nat, k < 4 →
        inFrozenRanges (t.toFrozenRanges pl) (pc + BitVec.ofNat 64 k) = true := by
      intro k hk
      apply (inFrozenRanges_eq_true_iff _ _).mpr
      refine ⟨r, hr_mem, ?_⟩
      have hpc_lt := pc.isLt
      have htoNat : (pc + BitVec.ofNat 64 k).toNat = pc.toNat + k := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hread_eq :
        (maskMem s.mem (fun a => inFrozenRanges (t.toFrozenRanges pl) a = true)).read32 pc =
          s.mem.read32 pc := by
      let d : BitVec 64 → Prop := fun a => inFrozenRanges (t.toFrozenRanges pl) a = true
      have hr0 : (maskMem s.mem d).read8 (pc + 0#64) = s.mem.read8 (pc + 0#64) :=
        maskMem_read8_of_mem (dom := d) (hbyte_in 0 (by decide))
      have hr1 : (maskMem s.mem d).read8 (pc + 1#64) = s.mem.read8 (pc + 1#64) :=
        maskMem_read8_of_mem (dom := d) (hbyte_in 1 (by decide))
      have hr2 : (maskMem s.mem d).read8 (pc + 2#64) = s.mem.read8 (pc + 2#64) :=
        maskMem_read8_of_mem (dom := d) (hbyte_in 2 (by decide))
      have hr3 : (maskMem s.mem d).read8 (pc + 3#64) = s.mem.read8 (pc + 3#64) :=
        maskMem_read8_of_mem (dom := d) (hbyte_in 3 (by decide))
      dsimp only [d] at hr0 hr1 hr2 hr3
      simp only [Mem.read32, hr0, hr1, hr2, hr3]
    intro hdec
    have hword := decode_eq_svc0_imp _ hdec
    rw [hread_eq, ← hpc_eq] at hword
    exact hne_svc off hoff4 hoff_lt hword
  refine ⟨hfrozen, hns, ?_⟩
  intro m hm
  have hm_frz : ∀ a, inFrozenRanges (t.toFrozenRanges pl) a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
    intro a ha
    have hc := hm a ha
    obtain ⟨hp, hnlf⟩ := hfrozen a ha
    exact ⟨by simp only [Mem.perm, hc]; exact hp, by simp only [Mem.isLazyFree, hc]; exact hnlf⟩
  exact Entails.trans (hcarve m (inFrozenRanges (t.toFrozenRanges pl)) hm_frz (fun _ h => h) hm)
    (bupd_intro _)

/-- Convenience corollary for masked memory `maskMem s.mem keepDom` whenever `frozenDom ⊆ keepDom`. -/
theorem stage1CarveTree_masked_carve
    {s : State} {frozenDom : BitVec 64 → Bool} {keepDom : BitVec 64 → Prop} {ctx : SepProp}
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s.mem.cells a) →
      memPool m frozenDom ⊢ |==> ctx)
    (hsub : ∀ a, frozenDom a = true → keepDom a) :
    memPool (maskMem s.mem keepDom) frozenDom ⊢ |==> ctx :=
  hctx (maskMem s.mem keepDom) (fun _ ha => maskMem_cells_of_mem (hsub _ ha))

/-- Lift an entailment `A ⊢ B` through the `hctx` signature expected by `Stage1HookRules`. -/
theorem stage1CarveTree_ctx_mono
    {s : State} {frozenDom : BitVec 64 → Bool} {A B : SepProp}
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s.mem.cells a) →
      memPool m frozenDom ⊢ |==> A)
    (hAB : A ⊢ B) :
    ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s.mem.cells a) →
      memPool m frozenDom ⊢ |==> B :=
  fun m hm => Entails.trans (hctx m hm) (bupd_mono hAB)

/-! ## 5. O(depth) Persistent Projection & Alias Helpers for Generated `Stage1Carve.lean` -/

/-- Duplicate a persistent context `ctx` across two derived sub-contexts `A` and `B`. -/
theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

/-- Project left through a separating conjunction (`O(1)` proof term). -/
theorem proj_l {A B C : SepProp} (h : A ⊢ C) : A ∗ B ⊢ C :=
  Entails.trans (sepConj_elim_left A B) h

/-- Project right through a separating conjunction (`O(1)` proof term). -/
theorem proj_r {A B C : SepProp} (h : B ⊢ C) : A ∗ B ⊢ C :=
  Entails.trans (sepConj_elim_right A B) h

private theorem dataAtomRealizesBytes_eq_noRelocs {sec prim : ObjDataAtom} {pl : LinkPlacement}
    {base : BitVec 64} (hsize : sec.size = prim.size)
    (hrel1 : prim.relocs = []) (hrel2 : sec.relocs = []) :
    ∀ (fuel off : Nat) (aRest sRest : List (BitVec 8)),
      AtomSep.ObjLink.dataAtomRealizesBytes sec pl base fuel off aRest sRest =
        AtomSep.ObjLink.dataAtomRealizesBytes prim pl base fuel off aRest sRest
  | 0, off, _, _ => by simp [AtomSep.ObjLink.dataAtomRealizesBytes, hsize]
  | fuel + 1, off, aRest, sRest => by
    unfold AtomSep.ObjLink.dataAtomRealizesBytes
    rw [hsize]
    split
    · rfl
    · have hr1 : AtomSep.ObjLink.relocSiteAt prim.relocs off = none := by rw [hrel1]; rfl
      have hr2 : AtomSep.ObjLink.relocSiteAt sec.relocs off = none := by rw [hrel2]; rfl
      rw [hr1, hr2]
      dsimp only
      rw [dataAtomRealizesBytes_eq_noRelocs hsize hrel1 hrel2 fuel (off + 1) aRest.tail sRest.tail]

/-- Transfer `RODataAtomLoaded` between two relocation-free atoms placed at the same address
    (e.g. `SHF_MERGE` `.rodata.cst16` aliases). -/
theorem roDataAtomLoaded_of_eq_addr {pl : LinkPlacement} {sec prim : ObjDataAtom}
    (haddr : pl.atomAddr sec.id = pl.atomAddr prim.id)
    (halign : sec.align = prim.align := by rfl)
    (hsize : sec.size = prim.size := by rfl)
    (hbytes : sec.bytes = prim.bytes := by rfl)
    (hrel1 : prim.relocs = [] := by rfl)
    (hrel2 : sec.relocs = [] := by rfl) :
    RODataAtomLoaded prim pl ⊢ RODataAtomLoaded sec pl := by
  unfold RODataAtomLoaded
  refine AtomSep.sepExists_elim fun sl => ?_
  refine AtomSep.pure_sepConj_elim_left fun hreal => ?_
  have hreal' : dataAtomRealizesSlice sec pl sl = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    dsimp only at hreal ⊢
    rw [haddr, halign, hsize, hbytes,
      dataAtomRealizesBytes_eq_noRelocs hsize hrel1 hrel2 prim.size 0 prim.bytes sl]
    exact hreal
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal' Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice sec pl s = true⌝ ∗
      ptsTo (pl.atomAddr sec.id) .discarded s) sl)

/-! ## 6. Fast Byte-Trie Helpers for Generated `LinkPlacement` Lookups -/

/-- Drop 4 elements from a `List UInt8` via direct `List.casesOn` (zero `Nat` counters). -/
def plD4 (bs : List UInt8) : List UInt8 :=
  List.casesOn bs [] fun _ bs1 =>
  List.casesOn bs1 [] fun _ bs2 =>
  List.casesOn bs2 [] fun _ bs3 =>
  List.casesOn bs3 [] fun _ bs4 => bs4

/-- Drop 16 elements from a `List UInt8` in four `plD4` steps. -/
def plD16 (bs : List UInt8) : List UInt8 :=
  plD4 (plD4 (plD4 (plD4 bs)))

/-- First byte code (`0` if empty, `b + 1` otherwise) for radix-trie branching. -/
def plHcode (bs : List UInt8) : Nat :=
  List.casesOn bs 0 fun b _ => Nat.succ b.toBitVec.toFin.val

/-- Force `n : Nat` to WHNF before passing to `k`, preventing call-by-name thunk duplication. -/
def plWithNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) fun m => k (Nat.succ m)

/-- Force `bs : List UInt8` to WHNF before passing to `k`. -/
def plWithU8 {α : Type} (bs : List UInt8) (k : List UInt8 → α) : α :=
  List.casesOn bs (k []) fun b rest => k (b :: rest)

/-- Exact equality check between a `List UInt8` and a literal `List Nat` of byte codes. -/
def plEqBytes : List UInt8 → List Nat → Bool
  | [], [] => true
  | b :: bs, c :: cs => bif Nat.beq b.toBitVec.toFin.val c then plEqBytes bs cs else false
  | _, _ => false

/-- Match a literal byte-code prefix and invoke `k` on the remaining suffix (or return `d`). -/
def plMatchPfx {α : Type} : List UInt8 → List Nat → (List UInt8 → α) → α → α
  | bs, [], k, _ => k bs
  | [], _ :: _, _, d => d
  | b :: bs, c :: cs, k, d =>
    bif Nat.beq b.toBitVec.toFin.val c then plMatchPfx bs cs k d else d

/-! ## 7. Re-exported SVC-Free `Stage1HookRules` Contexts & Placements -/

export Symbolic.BugInjection.Proofs.CliExec.Stage1HookRules (
  VerifySigLeafPlacement VerifySigPlacement VerifySigLeafCtx VerifySigLoadedCtx
  sha512HwStorageAddr
)

end Symbolic.BugInjection.Proofs.CliExec.Stage1CarveSupport

end
