/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Effects.ABI
public import VerifiedLibraries.Mallocng.Generated.MallocngAtoms
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe

import ProofLib.Arm64.Sep.Tactics

/-!
# Shared Constant-Time `mallocng` Definitions, Placement Contexts, & Cyclic Arena Predicates

Position-independent strict-`FEAT_DIT` (`ReachesEffAt` / `ctTraceOwn`) and Track-2 erased
(`effErased` / `Reaches`) vocabulary for `VerifiedLibraries.Mallocng.Proofs.Ct`:
1. `AllocEffMode` (`.ct` vs. `.erased`), `allocModeCtx`, `allocTrace`, `codeWords`, `ctCodeCtx`,
   and `CodeAtomLoaded` / `RODataAtomLoaded` placement-generic transport bridges;
2. Data-oblivious byte regions (`ptsToAny`, `StackAny`) and register preservation masks
   (`GprMaskEq`, `calleeSavedGprMask`);
3. Minimal placement structure `MallocngCtPlacement pl` covering the 6 fast-path code atoms
   (`mallocAtom`, `mallocng_malloc_libc_malloc_implAtom`, `alloc_slotAtom`, `freeAtom`,
   `libc_freeAtom`, `unlockAtom`), 2 `.rodata` tables (`malloc_size_classesAtom`,
   `debruijn32_4681Atom`), and 3 globals (`__malloc_context`, `__malloc_lock`, `__libc`),
   automatically handling both unrelaxed `ADRP + ADD` and `ld.lld`-relaxed `NOP + ADR`;
4. Pure `mallocng` size-class, stride, and cyclic-offset arithmetic (`mallocngSizeClass`,
   `mallocngStride`, `allocMetaFlags`, `nextAllocOff`, `allocRawPtr`, `allocRem`);
5. Pre-warmed 3-slot cyclic arena predicates (`AllocArenaValid`, `allocGlobalsOwn`,
   `allocMetaOwn`, `allocEnvOwn`, `allocEnvExclMid`, `allocHeldOwn`, `AllocMallocExclStack`,
   `AllocMallocExclRegs`) parameterized over arbitrary `(arenaBase, metaAddr, group)` and
   symbolic size class `sc : Fin 48` (`1 ≤ sc.val`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Proofs.Ct

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Effects AtomSep.ABI.V2
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Effect Mode, Word-List Encoding, & `CodeAtomLoaded` Transport -/

/-- Execution mode shared across allocator CT proofs: `.ct` tracks exact strict-`FEAT_DIT`
    effect traces under `PSTATE.DIT = true`; `.erased` runs under `effErased` for Track-2
    `Reaches` / `AbiCallOk`. -/
public inductive AllocEffMode where
  | ct
  | erased
  deriving DecidableEq, Repr

/-- Persistent effect-mode resource for `AllocEffMode`. -/
@[expose] public def allocModeCtx : AllocEffMode → SepProp
  | .ct => effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded
  | .erased => effErased

public instance instSepPersistentAllocModeCtx (m : AllocEffMode) :
    SepPersistent (allocModeCtx m) := by
  cases m <;> dsimp only [allocModeCtx] <;> infer_instance

/-- Trace ownership resource for `AllocEffMode`. -/
@[expose] public def allocTrace : AllocEffMode → List Effect → SepProp
  | .ct, ct => ctTraceOwn ct
  | .erased, _ => emp

/-- Little-endian byte encoding of a list of 32-bit AArch64 instruction words. -/
@[expose] public def codeWords : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws => leBytes32 w ++ codeWords ws

public theorem codeWords_length (ws : List (BitVec 32)) :
    (codeWords ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [codeWords, List.length_append, leBytes32, List.length_cons, List.length_nil, ih]
    omega

public theorem codeWords_append (ws1 ws2 : List (BitVec 32)) :
    codeWords (ws1 ++ ws2) = codeWords ws1 ++ codeWords ws2 := by
  induction ws1 with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.cons_append, codeWords, ih, List.append_assoc]

public theorem codeWords_take_append_drop (ws : List (BitVec 32)) (k : Nat) :
    codeWords ws = codeWords (ws.take k) ++ codeWords (ws.drop k) := by
  rw [← codeWords_append, List.take_append_drop]

public theorem codeWords_slice_word (ws : List (BitVec 32)) (idx : Nat) (h : idx < ws.length) :
    ((codeWords ws).drop (4 * idx)).take 4 = leBytes32 (ws[idx]'h) := by
  induction ws generalizing idx with
  | nil => cases h
  | cons w rest ih =>
    cases idx with
    | zero => simp [codeWords, leBytes32]
    | succ j =>
      have h4 : 4 * (j + 1) = (leBytes32 w).length + 4 * j := by simp [leBytes32]; omega
      simp only [codeWords, h4, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.nil_append, List.getElem_cons_succ]
      exact ih j (Nat.lt_of_succ_lt_succ h)

public theorem pc_add_4_idx_align {base : BitVec 64} (hbase : base.toNat % 4 = 0) (idx : Nat) :
    (base + BitVec.ofNat 64 (4 * idx)).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hpow : 4 ∣ 2 ^ 64 := ⟨2 ^ 62, by decide⟩
  have hm1 : (4 * idx) % 2 ^ 64 % 4 = 0 := by
    rw [Nat.mod_mod_of_dvd _ hpow]
    omega
  rw [Nat.mod_mod_of_dvd _ hpow]
  omega

public theorem pc_add_off_align {base : BitVec 64} {off : Nat}
    (hbase : base.toNat % 4 = 0) (hoff : off % 4 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  have h4 : off = 4 * (off / 4) := by omega
  rw [h4]
  exact pc_add_4_idx_align hbase (off / 4)

public theorem pc_add_4_succ (base : BitVec 64) (idx : Nat) :
    (base + BitVec.ofNat 64 (4 * idx)) + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 2

/-- Persistent CT-mode code and resource bundle for a function stored as `ws` at `base`. -/
@[expose] public def ctCodeCtx (base : BitVec 64) (ws : List (BitVec 32)) : SepProp :=
  codeAt base (codeWords ws) ∗ effectsIgnored ∗ ditOwn .discarded true ∗ memCreditsUnbounded

public instance instSepPersistentCtCodeCtx (base : BitVec 64) (ws : List (BitVec 32)) :
    SepPersistent (ctCodeCtx base ws) := by
  unfold ctCodeCtx; infer_instance

/-- Transport any concrete `codeAt (pl.atomAddr atom.id) slice` realizing `atom` under `pl`
    (including normal PC-rel relocations and `ld.lld`-relaxed `NOP + ADR` pairs) into
    `CodeAtomLoaded atom pl`. -/
public theorem codeAtomLoaded_of_realizes {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    codeAt (pl.atomAddr atom.id) slice ⊢ CodeAtomLoaded atom pl := by
  unfold CodeAtomLoaded
  exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
    (sepExists_intro (Φ := fun s => ⌜codeAtomRealizesSlice atom pl s = true⌝ ∗
      codeAt (pl.atomAddr atom.id) s) slice)

/-- Transport any concrete `codeAt (pl.atomAddr atom.id) (codeWords ws)` realizing `atom` under
    `pl` directly into `CodeAtomLoaded atom pl`. -/
public theorem codeAtomLoaded_of_realizes_words {atom : CodeAtom} {pl : LinkPlacement}
    {ws : List (BitVec 32)}
    (hreal : codeAtomRealizesSlice atom pl (codeWords ws) = true) :
    codeAt (pl.atomAddr atom.id) (codeWords ws) ⊢ CodeAtomLoaded atom pl :=
  codeAtomLoaded_of_realizes hreal

/-- Transport any concrete read-only `ptsTo (pl.atomAddr atom.id) .discarded slice` realizing
    `atom` under `pl` into `RODataAtomLoaded atom pl`. -/
public theorem roDataAtomLoaded_of_realizes {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ RODataAtomLoaded atom pl := by
  unfold RODataAtomLoaded
  exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
    (sepExists_intro (Φ := fun s => ⌜dataAtomRealizesSlice atom pl s = true⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded s) slice)

/-- Transport `ctCodeCtx (pl.atomAddr atom.id) ws` into `CodeAtomLoaded atom pl ∗ allocModeCtx .ct`
    whenever `codeWords ws` realizes `atom` under `pl`. -/
public theorem codeAtomLoaded_ctMode_of_ctCodeCtx {atom : CodeAtom} {pl : LinkPlacement}
    {ws : List (BitVec 32)}
    (hreal : codeAtomRealizesSlice atom pl (codeWords ws) = true) :
    ctCodeCtx (pl.atomAddr atom.id) ws ⊢ CodeAtomLoaded atom pl ∗ allocModeCtx .ct := by
  unfold ctCodeCtx allocModeCtx
  exact sepConj_mono_left _ (codeAtomLoaded_of_realizes hreal)

/-- Decidable check that a zero-relocation `CodeAtom` has exact machine bytes `codeWords ws`
    and effective 4-byte alignment. -/
@[expose] public def matchesCtWords (ws : List (BitVec 32)) (atom : CodeAtom) : Bool :=
  atom.bytes == codeWords ws && atom.relocs.isEmpty && (Nat.max atom.align 4 % 4 == 0)

/-! ## 2. Data-Oblivious Regions (`ptsToAny`, `StackAny`) -/

/-- Data-oblivious exclusive ownership of `n` initialized readable/writable bytes at `addr`. -/
@[expose] public def ptsToAny (addr : BitVec 64) (n : Nat) : SepProp :=
  ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ ptsTo addr .full bs

public instance instSepNoStopPtsToAny (addr : BitVec 64) (n : Nat) :
    SepNoStop (ptsToAny addr n) := by
  unfold ptsToAny; infer_instance

public theorem ptsTo_to_ptsToAny (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ ptsToAny addr bs.length := by
  unfold ptsToAny
  exact Entails.trans
    (pure_sepConj_intro_left (φ := bs.length = bs.length) rfl Entails.rfl)
    (sepExists_intro (Φ := fun b : List (BitVec 8) => ⌜b.length = bs.length⌝ ∗ ptsTo addr .full b) bs)

public theorem ptsTo_to_ptsToAny_len (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hlen : bs.length = n) :
    ptsTo addr .full bs ⊢ ptsToAny addr n := by
  subst hlen; exact ptsTo_to_ptsToAny addr bs

public theorem ptsToAny_to_ptsToUninit (addr : BitVec 64) (n : Nat) :
    ptsToAny addr n ⊢ |==> ptsToUninit addr n := by
  unfold ptsToAny
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_
  rw [← hlen]
  exact ptsTo_uninit_of_full addr bs

public theorem ptsToAny_zero (addr : BitVec 64) : emp ⊢ ptsToAny addr 0 := by
  unfold ptsToAny
  refine Entails.trans (pure_sepConj_intro_left (φ := ([] : List (BitVec 8)).length = 0) rfl ?_)
    (sepExists_intro (Φ := fun b : List (BitVec 8) => ⌜b.length = 0⌝ ∗ ptsTo addr .full b) [])
  rw [ptsTo_nil]; exact Entails.rfl

public theorem ptsToAny_zero_elim (addr : BitVec 64) : ptsToAny addr 0 ⊢ emp := by
  unfold ptsToAny
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_
  cases bs with
  | nil => rw [ptsTo_nil]; exact Entails.rfl
  | cons _ _ => simp at hlen

public theorem ptsToAny_split {addr : BitVec 64} {m n : Nat} (h64 : m + n ≤ 2 ^ 64) :
    ptsToAny addr (m + n) ⊢ ptsToAny addr m ∗ ptsToAny (addr + BitVec.ofNat 64 m) n := by
  unfold ptsToAny
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_
  rw [ptsTo_split_prefix (n := m) (by omega) (by omega)]
  refine sepConj_mono ?_ ?_
  · exact Entails.trans
      (pure_sepConj_intro_left (φ := (bs.take m).length = m) (by simp [hlen]) Entails.rfl)
      (sepExists_intro (Φ := fun b : List (BitVec 8) => ⌜b.length = m⌝ ∗ ptsTo addr .full b) (bs.take m))
  · exact Entails.trans
      (pure_sepConj_intro_left (φ := (bs.drop m).length = n) (by simp [hlen]) Entails.rfl)
      (sepExists_intro
        (Φ := fun b : List (BitVec 8) => ⌜b.length = n⌝ ∗ ptsTo (addr + BitVec.ofNat 64 m) .full b)
        (bs.drop m))

public theorem ptsToAny_join {addr : BitVec 64} {m n : Nat} (h64 : m + n ≤ 2 ^ 64) :
    (ptsToAny addr m ∗ ptsToAny (addr + BitVec.ofNat 64 m) n) ⊢ ptsToAny addr (m + n) := by
  unfold ptsToAny
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun bs1 => ?_
  rw [sepConj_comm, sepExists_sepConj_left]
  refine sepExists_elim fun bs2 => ?_
  refine Entails.trans (by sep_perm :
      ((⌜bs2.length = n⌝ ∗ ptsTo (addr + BitVec.ofNat 64 m) .full bs2) ∗
        (⌜bs1.length = m⌝ ∗ ptsTo addr .full bs1)) ⊢
      (⌜bs1.length = m⌝ ∗ ⌜bs2.length = n⌝ ∗
        (ptsTo addr .full bs1 ∗ ptsTo (addr + BitVec.ofNat 64 m) .full bs2))) ?_
  refine pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun h2 => ?_
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have ha : addr + BitVec.ofNat 64 m = addr + BitVec.ofNat 64 bs1.length := by rw [h1]
  rw [ha, ← ptsTo_append hlen]
  exact Entails.trans
    (pure_sepConj_intro_left (φ := (bs1 ++ bs2).length = m + n) (by simp [h1, h2]) Entails.rfl)
    (sepExists_intro (Φ := fun b : List (BitVec 8) => ⌜b.length = m + n⌝ ∗ ptsTo addr .full b)
      (bs1 ++ bs2))

/-- Data-oblivious stack scratch space `[sp - cap, sp)` with no-underflow guard `cap ≤ sp.toNat`. -/
@[expose] public def StackAny (sp : BitVec 64) (cap : Nat) : SepProp :=
  ⌜cap ≤ sp.toNat⌝ ∗ ptsToAny (sp - BitVec.ofNat 64 cap) cap

public instance instSepNoStopStackAny (sp : BitVec 64) (cap : Nat) :
    SepNoStop (StackAny sp cap) := by
  unfold StackAny; infer_instance

public theorem stackAny_split {sp : BitVec 64} {cap frame : Nat} (hle : frame ≤ cap) :
    StackAny sp cap ⊢
      ⌜cap ≤ sp.toNat ∧ frame ≤ sp.toNat⌝ ∗
      StackAny (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
      ptsToAny (sp - BitVec.ofNat 64 frame) frame := by
  unfold StackAny
  refine pure_sepConj_elim_left fun hcap => ?_
  have hcap64 : cap < 2 ^ 64 := by have := sp.isLt; omega
  have hsub_eq : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub]
    have hfr : (BitVec.ofNat 64 frame).toNat = frame := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : frame < 2 ^ 64)]
    rw [hfr]
    have h2 : (2 ^ 64 - frame + sp.toNat) = 2 ^ 64 + (sp.toNat - frame) := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have haddr1 :
      (sp - BitVec.ofNat 64 frame) - BitVec.ofNat 64 (cap - frame) = sp - BitVec.ofNat 64 cap := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hsub_eq, BitVec.toNat_sub]
    have hcf : (BitVec.ofNat 64 (cap - frame)).toNat = cap - frame := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap - frame < 2 ^ 64)]
    have hc : (BitVec.ofNat 64 cap).toNat = cap := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]
    rw [hcf, hc]
    have h1 : 2 ^ 64 - (cap - frame) + (sp.toNat - frame) = 2 ^ 64 + (sp.toNat - cap) := by omega
    have h2 : 2 ^ 64 - cap + sp.toNat = 2 ^ 64 + (sp.toNat - cap) := by omega
    rw [h1, h2]
  have haddr2 : (sp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - frame) =
      sp - BitVec.ofNat 64 frame := by
    rw [← haddr1, BitVec.sub_add_cancel]
  have hsplit := ptsToAny_split (addr := sp - BitVec.ofNat 64 cap) (m := cap - frame) (n := frame)
    (by omega)
  rw [show (cap - frame) + frame = cap by omega, haddr2] at hsplit
  refine Entails.trans hsplit ?_
  rw [← haddr1]
  refine pure_sepConj_intro_left ⟨hcap, by omega⟩ ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl)

public theorem stackAny_join {sp : BitVec 64} {cap frame : Nat}
    (hle : frame ≤ cap) (hcap : cap ≤ sp.toNat) :
    (StackAny (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
      ptsToAny (sp - BitVec.ofNat 64 frame) frame) ⊢ StackAny sp cap := by
  unfold StackAny
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
  have hcap64 : cap < 2 ^ 64 := by have := sp.isLt; omega
  have haddr1 :
      (sp - BitVec.ofNat 64 frame) - BitVec.ofNat 64 (cap - frame) = sp - BitVec.ofNat 64 cap := by
    apply BitVec.eq_of_toNat_eq
    have hsub_eq : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
      rw [BitVec.toNat_sub]
      have hfr : (BitVec.ofNat 64 frame).toNat = frame := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : frame < 2 ^ 64)]
      rw [hfr]
      have h2 : (2 ^ 64 - frame + sp.toNat) = 2 ^ 64 + (sp.toNat - frame) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub, hsub_eq, BitVec.toNat_sub]
    have hcf : (BitVec.ofNat 64 (cap - frame)).toNat = cap - frame := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap - frame < 2 ^ 64)]
    have hc : (BitVec.ofNat 64 cap).toNat = cap := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]
    rw [hcf, hc]
    have h1 : 2 ^ 64 - (cap - frame) + (sp.toNat - frame) = 2 ^ 64 + (sp.toNat - cap) := by omega
    have h2 : 2 ^ 64 - cap + sp.toNat = 2 ^ 64 + (sp.toNat - cap) := by omega
    rw [h1, h2]
  have haddr2 : (sp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - frame) =
      sp - BitVec.ofNat 64 frame := by
    rw [← haddr1, BitVec.sub_add_cancel]
  rw [haddr1, ← haddr2]
  have hjoin := ptsToAny_join (addr := sp - BitVec.ofNat 64 cap) (m := cap - frame) (n := frame)
    (by omega)
  rw [show (cap - frame) + frame = cap by omega] at hjoin
  exact Entails.trans hjoin (pure_sepConj_intro_left hcap Entails.rfl)

/-! ## 3. Register Preservation Masks (`GprMaskEq`) -/

/-- Protected GPR/SP register mask equality: bit `i < 31` protects `x_i`; bit `31` protects `sp`. -/
@[expose] public def GprMaskEq (mask : BitVec 32) (rb rb' : MachineRegs) : Prop :=
  (∀ i : BitVec 5, i.toNat < 31 → mask.getLsbD i.toNat = true →
    rb'.readGpr i = rb.readGpr i) ∧
  (mask.getLsbD 31 = true → rb'.sp = rb.sp)

/-- Mask protecting AAPCS64 callee-saved GPRs `X19..X30` and `SP`. -/
@[expose] public def calleeSavedGprMask : BitVec 32 := 0xfff80000#32

public theorem gprMaskEq_refl (mask : BitVec 32) (rb : MachineRegs) : GprMaskEq mask rb rb :=
  ⟨fun _ _ _ => rfl, fun _ => rfl⟩

public theorem gprMaskEq_trans {mask : BitVec 32} {a b c : MachineRegs}
    (h1 : GprMaskEq mask a b) (h2 : GprMaskEq mask b c) : GprMaskEq mask a c :=
  ⟨fun i hi hm => (h2.1 i hi hm).trans (h1.1 i hi hm),
   fun hm => (h2.2 hm).trans (h1.2 hm)⟩

public theorem gprMaskEq_callee_of_eq {rb rb' : MachineRegs}
    (h19 : rb'.x19 = rb.x19) (h20 : rb'.x20 = rb.x20) (h21 : rb'.x21 = rb.x21)
    (h22 : rb'.x22 = rb.x22) (h23 : rb'.x23 = rb.x23) (h24 : rb'.x24 = rb.x24)
    (h25 : rb'.x25 = rb.x25) (h26 : rb'.x26 = rb.x26) (h27 : rb'.x27 = rb.x27)
    (h28 : rb'.x28 = rb.x28) (h29 : rb'.x29 = rb.x29) (h30 : rb'.x30 = rb.x30)
    (hsp : rb'.sp = rb.sp) :
    GprMaskEq calleeSavedGprMask rb rb' := by
  refine ⟨fun i hi hbit => ?_, fun _ => hsp⟩
  have hge19 : 19 ≤ i.toNat := by
    have hlt := i.isLt
    have hbits : ∀ p : Fin 32, (calleeSavedGprMask.getLsbD p.val = true) → 19 ≤ p.val := by
      decide
    exact hbits ⟨i.toNat, by omega⟩ hbit
  have hcases : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨
      i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by
    have hlt : i.toNat < 31 := hi
    have h19' : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
        i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨
        i.toNat = 29 ∨ i.toNat = 30 := by omega
    rcases h19' with h | h | h | h | h | h | h | h | h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; right; right; right; right; right; right; right; right; exact BitVec.eq_of_toNat_eq h
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [MachineRegs.readGpr]

public theorem gprMaskEq_callee_to_calleeSavedPreserved {rb rb' : MachineRegs}
    (hg : GprMaskEq calleeSavedGprMask rb rb') (hsimd : rb'.simd = rb.simd) :
    CalleeSavedPreservedFor .sysv rb rb' := by
  have hr : ∀ (i : BitVec 5), i.toNat < 31 → calleeSavedGprMask.getLsbD i.toNat = true →
      rb'.readGpr i = rb.readGpr i := hg.1
  refine ⟨hr 19#5 (by decide) (by decide), hr 20#5 (by decide) (by decide),
    hr 21#5 (by decide) (by decide), hr 22#5 (by decide) (by decide),
    hr 23#5 (by decide) (by decide), hr 24#5 (by decide) (by decide),
    hr 25#5 (by decide) (by decide), hr 26#5 (by decide) (by decide),
    hr 27#5 (by decide) (by decide), hr 28#5 (by decide) (by decide),
    hr 29#5 (by decide) (by decide), hg.2 (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [hsimd]

/-! ## 4. Placement-Generic `mallocng` CT Contexts (`MallocngCtPlacement`) -/

/-- Minimal static link-placement hypotheses for constant-time `free(NULL)` (`free` + `__libc_free`). -/
public structure FreeNullCtPlacement (pl : LinkPlacement) : Prop where
  sym_free : pl.symAddr "free" = pl.atomAddr freeAtom.id
  sym_libc_free : pl.symAddr "__libc_free" = pl.atomAddr libc_freeAtom.id
  ven_free : pl.veneerAt freeAtom.id 0x0 = none

/-- Placement-generic persistent code context for `free(NULL)` / `__libc_free(NULL)`. -/
@[expose] public def freeNullCtRawCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded freeAtom pl ∗ CodeAtomLoaded libc_freeAtom pl

public instance instSepPersistentFreeNullCtRawCtx (pl : LinkPlacement) :
    SepPersistent (freeNullCtRawCtx pl) := by
  unfold freeNullCtRawCtx; infer_instance

/-- Mode-polymorphic code + effect-mode context for `free(NULL)`. -/
@[expose] public def freeNullCtCodeCtx (m : AllocEffMode) (pl : LinkPlacement) : SepProp :=
  freeNullCtRawCtx pl ∗ allocModeCtx m

public instance instSepPersistentFreeNullCtCodeCtx (m : AllocEffMode) (pl : LinkPlacement) :
    SepPersistent (freeNullCtCodeCtx m pl) := by
  unfold freeNullCtCodeCtx; infer_instance

/-- Minimal static link-placement hypotheses for constant-time fast-path `mallocng`
    (`malloc`, `__libc_malloc_impl`, `alloc_slot`, `__unlock`, `free`, `__libc_free`). -/
public structure MallocngCtPlacement (pl : LinkPlacement) : Prop where
  sym_malloc : pl.symAddr "malloc" = pl.atomAddr mallocAtom.id
  sym_libc_malloc_impl :
    pl.symAddr "__libc_malloc_impl" = pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  ndef_libc_malloc_impl : pl.undefWeak "__libc_malloc_impl" = false
  sym_alloc_slot : pl.symAddr "alloc_slot" = pl.atomAddr alloc_slotAtom.id
  sym_free : pl.symAddr "free" = pl.atomAddr freeAtom.id
  sym_libc_free : pl.symAddr "__libc_free" = pl.atomAddr libc_freeAtom.id
  sym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id
  sym_size_classes : pl.symAddr "__malloc_size_classes" = pl.atomAddr malloc_size_classesAtom.id
  sym_malloc_context : pl.symAddr "__malloc_context" = pl.atomAddr malloc_contextAtom.id
  sym_malloc_lock : pl.symAddr "__malloc_lock" = pl.atomAddr malloc_lockAtom.id
  ctx_align : (pl.atomAddr malloc_contextAtom.id).toNat % 8 = 0
  ctx_bound : (pl.atomAddr malloc_contextAtom.id).toNat + 928 ≤ USER_VA_LIMIT
  lock_align : (pl.atomAddr malloc_lockAtom.id).toNat % 4 = 0
  lock_bound : (pl.atomAddr malloc_lockAtom.id).toNat + 4 ≤ USER_VA_LIMIT
  libc_align : (pl.symAddr "__libc").toNat % 8 = 0
  libc_bound : (pl.symAddr "__libc").toNat + 0x38 ≤ USER_VA_LIMIT
  sc_ro_align : (pl.atomAddr malloc_size_classesAtom.id).toNat % 2 = 0
  sc_ro_bound : (pl.atomAddr malloc_size_classesAtom.id).toNat + 96 ≤ USER_VA_LIMIT
  deb_ro_bound : (pl.atomAddr debruijn32_4681Atom.id).toNat + 32 ≤ USER_VA_LIMIT
  ven_malloc : pl.veneerAt mallocAtom.id 0x0 = none
  ven_free : pl.veneerAt freeAtom.id 0x0 = none
  ven_mi_unlock1 : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x1a0 = none
  ven_mi_as : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x2fc = none

public theorem MallocngCtPlacement.toFreeNull {pl : LinkPlacement}
    (h : MallocngCtPlacement pl) : FreeNullCtPlacement pl :=
  ⟨h.sym_free, h.sym_libc_free, h.ven_free⟩

/-- Placement-generic persistent code + `.rodata` bundle for fast-path CT `mallocng`. -/
@[expose] public def mallocngCtRawCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded mallocAtom pl ∗
  CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl ∗
  CodeAtomLoaded alloc_slotAtom pl ∗
  CodeAtomLoaded unlockAtom pl ∗
  CodeAtomLoaded freeAtom pl ∗
  CodeAtomLoaded libc_freeAtom pl ∗
  RODataAtomLoaded malloc_size_classesAtom pl ∗
  RODataAtomLoaded debruijn32_4681Atom pl

public instance instSepPersistentMallocngCtRawCtx (pl : LinkPlacement) :
    SepPersistent (mallocngCtRawCtx pl) := by
  unfold mallocngCtRawCtx; infer_instance

/-- Mode-polymorphic code + `.rodata` + effect-mode bundle for fast-path CT `mallocng`. -/
@[expose] public def mallocngCtCodeCtx (m : AllocEffMode) (pl : LinkPlacement) : SepProp :=
  mallocngCtRawCtx pl ∗ allocModeCtx m

public instance instSepPersistentMallocngCtCodeCtx (m : AllocEffMode) (pl : LinkPlacement) :
    SepPersistent (mallocngCtCodeCtx m pl) := by
  unfold mallocngCtCodeCtx; infer_instance

public theorem mallocngCtCodeCtx_to_freeNull (m : AllocEffMode) (pl : LinkPlacement) :
    mallocngCtCodeCtx m pl ⊢ freeNullCtCodeCtx m pl := by
  unfold mallocngCtCodeCtx mallocngCtRawCtx freeNullCtCodeCtx freeNullCtRawCtx
  sep_frame

/-! ## 5. Pure `mallocng` Size-Class, Stride, & Cycling-Offset Arithmetic -/

/-- Exact `Fin 48` size class for any slotted request `n < Pure.MMAP_THRESHOLD` (`131052`). -/
@[expose] public def mallocngSizeClass (n : Nat) : Fin 48 :=
  let sc := Pure.sizeToClass n
  if h : sc < 48 then ⟨sc, h⟩ else ⟨47, by decide⟩

public theorem mallocngSizeClass_val {n : Nat} (hn : n < Pure.MMAP_THRESHOLD) :
    (mallocngSizeClass n).val = Pure.sizeToClass n := by
  unfold mallocngSizeClass
  simp [Pure.sizeToClass_lt_48 hn]

/-- Byte stride `16 * sizeClassUnits sc` of size class `sc : Fin 48`. -/
@[expose] public def mallocngStride (sc : Fin 48) : Nat :=
  Pure.sizeClassStride sc.val

/-- Packed 64-bit `meta.flags` word for a pre-warmed 3-slot cyclic group
    (`last_idx = 2`, `freeable = true`, `sizeclass = sc`, `maplen = 0`). -/
@[expose] public def allocMetaFlags (sc : Fin 48) : BitVec 64 :=
  Pure.packMetaFlags 2 true sc.val 0

/-- Next cycling offset (in 16-byte units) written by `enframe` on request `n` from prior offset `off`. -/
@[expose] public def nextAllocOff (n : Nat) (off : BitVec 8) : BitVec 8 :=
  let sc := mallocngSizeClass n
  let maxSlack := mallocngStride sc - 4 - n
  BitVec.ofNat 8 (Pure.reduceCyclingOff maxSlack (off + 1#8))

/-- Slot-1 start address `group + 0x10 + stride`. -/
@[expose] public def allocSlotStart (group : BitVec 64) (sc : Fin 48) : BitVec 64 :=
  group + 0x10#64 + BitVec.ofNat 64 (mallocngStride sc)

/-- Slot-1 end address `allocSlotStart group sc + (stride - 4)`. -/
@[expose] public def allocSlotEnd (group : BitVec 64) (sc : Fin 48) : BitVec 64 :=
  allocSlotStart group sc + BitVec.ofNat 64 (mallocngStride sc - 4)

/-- Raw pointer returned by `malloc(n)` from slot 1 of `group` at prior offset `off`. -/
@[expose] public def allocRawPtr (group : BitVec 64) (n : Nat) (off : BitVec 8) : BitVec 64 :=
  allocSlotStart group (mallocngSizeClass n) + BitVec.ofNat 64 (16 * (nextAllocOff n off).toNat)

/-- Remaining trailing slack `stride - 4 - 16 * nextAllocOff - n` after `enframe`. -/
@[expose] public def allocRem (n : Nat) (off : BitVec 8) : Nat :=
  mallocngStride (mallocngSizeClass n) - 4 - 16 * (nextAllocOff n off).toNat - n

/-- In-band `[rawPtr - 3]` header tag byte for slot `1` with trailing slack `rem`. -/
@[expose] public def allocHdrTag (n : Nat) (off : BitVec 8) : BitVec 8 :=
  if allocRem n off = 4 then 0x81#8 else 0xa1#8

public theorem mallocngStride_bounds (sc : Fin 48) (h1 : 1 ≤ sc.val) :
    32 ≤ mallocngStride sc ∧ mallocngStride sc ≤ 131056 ∧
    mallocngStride sc % 16 = 0 ∧
    2 ≤ Pure.sizeClassUnits sc.val ∧ Pure.sizeClassUnits sc.val ≤ 8191 := by
  have hle := Pure.sizeClassUnits_le sc.isLt
  have hge2 : ∀ s : Fin 48, 1 ≤ s.val → 2 ≤ Pure.sizeClassUnits s.val := by decide
  have hu2 := hge2 sc h1
  unfold mallocngStride Pure.sizeClassStride Pure.UNIT
  exact ⟨by omega, by omega, by omega, hu2, hle⟩

public theorem mallocngSizeClass_ge1 {n : Nat} (hlo : 16 ≤ n) (hhi : n ≤ 131048) :
    1 ≤ (mallocngSizeClass n).val := by
  have hlt : n < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
  rw [mallocngSizeClass_val hlt]
  unfold Pure.sizeToClass Pure.sizeToClassFromQ
  have hq : 1 ≤ (n + 3) / 16 := by omega
  by_cases h9 : (n + 3) / 16 ≤ 9
  · simp [h9]; omega
  · simp only [h9, ↓reduceIte]
    have hq_lt : (n + 3) / 16 < 8191 := by omega
    have hb := Pure.sizeToClassFromQ_large_bounds (q := (n + 3) / 16) (by omega) hq_lt
    dsimp only at hb
    split <;> split <;> omega

public theorem mallocngSizeClass_stride_ge {n : Nat} (hhi : n ≤ 131048) :
    n + 4 ≤ mallocngStride (mallocngSizeClass n) := by
  have hlt : n < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
  unfold mallocngStride
  rw [mallocngSizeClass_val hlt]
  exact Pure.sizeToClass_stride_ge hlt

public theorem allocMetaFlags_lo8 (sc : Fin 48) :
    (allocMetaFlags sc).truncate 8 = BitVec.ofNat 8 (0x22 ||| ((sc.val % 4) <<< 6)) := by
  revert sc; decide

public theorem allocMetaFlags_lo16 (sc : Fin 48) :
    (allocMetaFlags sc).truncate 16 = BitVec.ofNat 16 (0x22 ||| (sc.val <<< 6)) := by
  revert sc; decide

public theorem allocMetaFlags_hi52_zero (sc : Fin 48) :
    allocMetaFlags sc &&& 0xfffffffffffff000#64 = 0#64 := by
  revert sc; decide

public theorem allocMetaFlags_sc_extract (sc : Fin 48) :
    (((allocMetaFlags sc).truncate 16).zeroExtend 64 >>> 6) &&& 0x3f#64 = BitVec.ofNat 64 sc.val := by
  revert sc; decide

public theorem nextAllocOff_le_maxOff {n : Nat} (off : BitVec 8)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) :
    (nextAllocOff n off).toNat ≤ (mallocngStride (mallocngSizeClass n) - 4 - n) / 16 ∧
    (nextAllocOff n off).toNat < 256 := by
  have hred := Pure.reduceCyclingOff_le_maxOff (mallocngStride (mallocngSizeClass n) - 4 - n) (off + 1#8)
  have hlt256 : Pure.reduceCyclingOff (mallocngStride (mallocngSizeClass n) - 4 - n) (off + 1#8) < 256 := by
    unfold Pure.reduceCyclingOff
    dsimp only
    split
    · exact (off + 1#8).isLt
    · have h1 : (off + 1#8).toNat &&&
          (((((mallocngStride (mallocngSizeClass n) - 4 - n) / 16 |||
              (mallocngStride (mallocngSizeClass n) - 4 - n) / 32) % 256 |||
            ((mallocngStride (mallocngSizeClass n) - 4 - n) / 16 |||
              (mallocngStride (mallocngSizeClass n) - 4 - n) / 32) % 256 / 4) |||
          (((mallocngStride (mallocngSizeClass n) - 4 - n) / 16 |||
              (mallocngStride (mallocngSizeClass n) - 4 - n) / 32) % 256 |||
            ((mallocngStride (mallocngSizeClass n) - 4 - n) / 16 |||
              (mallocngStride (mallocngSizeClass n) - 4 - n) / 32) % 256 / 4) / 16)) ≤
          (off + 1#8).toNat := Nat.and_le_left
      have h2 := (off + 1#8).isLt
      split <;> omega
  have _ := hlo; have _ := hhi
  unfold nextAllocOff
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
  exact ⟨hred, hlt256⟩

public theorem allocRem_props {n : Nat} (off : BitVec 8)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let off' := (nextAllocOff n off).toNat
    let rem := allocRem n off
    16 * off' ≤ stride - 4 - n ∧
    4 ≤ rem ∧
    (rem = 4 ∨ 12 ≤ rem) ∧
    rem < stride ∧
    16 * off' + n + rem = stride - 4 := by
  intro sc stride off' rem
  have hsc1 := mallocngSizeClass_ge1 hlo hhi
  have hstr := mallocngStride_bounds sc hsc1
  have hge := mallocngSizeClass_stride_ge hhi
  have hoff := (nextAllocOff_le_maxOff off hlo hhi).1
  dsimp only [sc, stride, off', rem] at *
  have h16 : 16 * (nextAllocOff n off).toNat ≤ mallocngStride (mallocngSizeClass n) - 4 - n := by omega
  have hrem_def : allocRem n off = mallocngStride (mallocngSizeClass n) - 4 - 16 * (nextAllocOff n off).toNat - n := rfl
  have hmod8 : (mallocngStride (mallocngSizeClass n) - 4 - 16 * (nextAllocOff n off).toNat - n) % 8 = 4 := by omega
  refine ⟨h16, by omega, by omega, by omega, by omega⟩

/-! ## 6. Pre-Warmed 3-Slot Cyclic Arena Predicates -/

/-- Exact stack space required by fast-path `malloc` / `__libc_malloc_impl` (`0x50 + 0x60 = 176` B). -/
@[expose] public def ctMallocStackNeed : Nat := 176

/-- Exact stack space required by fast-path non-null `free` / `__libc_free` (`0x30 = 48` B). -/
@[expose] public def ctFreeStackNeed : Nat := 48

/-- Validity conditions for a pre-warmed 3-slot cyclic arena `(arenaBase, metaAddr, group)` for
    size class `sc : Fin 48` (`1 ≤ sc.val`). Subsumes single-class (`group = arenaBase + 0x1000`),
    multi-class shared `meta_area` page (`metaAddr = arenaBase + 0x40 * k`), and split `(brk, grp)`
    arenas uniformly. -/
@[expose] public def AllocArenaValid (arenaBase metaAddr group : BitVec 64) (sc : Fin 48) : Prop :=
  1 ≤ sc.val ∧
  arenaBase.toNat % 4096 = 0 ∧
  arenaBase ≠ 0#64 ∧
  arenaBase.toNat + 4096 ≤ USER_VA_LIMIT ∧
  (metaAddr &&& 0xfffffffffffff000#64) = arenaBase ∧
  metaAddr.toNat % 8 = 0 ∧
  metaAddr ≠ 0#64 ∧
  metaAddr.toNat + 0x28 ≤ USER_VA_LIMIT ∧
  group.toNat % 16 = 0 ∧
  group ≠ 0#64 ∧
  group.toNat + 0x10 + 2 * mallocngStride sc ≤ USER_VA_LIMIT

public theorem allocRawPtr_props {arenaBase metaAddr group : BitVec 64} {n : Nat} {off : BitVec 8}
    (hva : AllocArenaValid arenaBase metaAddr group (mallocngSizeClass n))
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let rawPtr := allocRawPtr group n off
    rawPtr ≠ 0#64 ∧
    rawPtr.toNat % 16 = 0 ∧
    rawPtr.toNat = group.toNat + 0x10 + stride + 16 * (nextAllocOff n off).toNat ∧
    rawPtr.toNat + n ≤ USER_VA_LIMIT := by
  intro sc stride rawPtr
  rcases hva with ⟨hsc1, _, _, _, _, _, _, _, hgal, _, hgbnd⟩
  have hstr := mallocngStride_bounds sc hsc1
  have hrem := allocRem_props off hlo hhi hn8
  have hge := mallocngSizeClass_stride_ge hhi
  have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
  rw [hlim] at hgbnd ⊢
  dsimp only [sc, stride, rawPtr] at *
  have hraw_nat : (allocRawPtr group n off).toNat = group.toNat + 0x10 + mallocngStride (mallocngSizeClass n) + 16 * (nextAllocOff n off).toNat := by
    dsimp only [allocRawPtr, allocSlotStart]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h0 : 16 % 2 ^ 64 = 16 := rfl
    have h1 : mallocngStride (mallocngSizeClass n) < 2 ^ 64 := by omega
    have h2 : 16 * (nextAllocOff n off).toNat < 2 ^ 64 := by omega
    rw [h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, hraw_nat, ?_⟩
  · intro h0; have := congrArg BitVec.toNat h0; rw [hraw_nat] at this; change _ = 0 at this; omega
  · rw [hraw_nat]; omega
  · rw [hraw_nat]; omega

/-- Fast-path `mallocng` globals owned for size class `sc`:
    - `ctx.secret = 0`, `ctx.mmap_counter = 0`, `ctx.active[sc] = metaAddr`,
      and `ctx.bounces[sc - 7] = 0` when `7 ≤ sc ≤ 38`;
    - `__libc.need_locks = 0` (`__libc + 3`);
    - `__malloc_lock = 0`. -/
@[expose] public def allocGlobalsOwn (pl : LinkPlacement) (metaAddr : BitVec 64)
    (sc : Fin 48) (dq : Dfrac := .full) : SepProp :=
  let ctx := pl.atomAddr malloc_contextAtom.id
  ptsToU64 ctx dq 0#64 ∗
  ptsToU32 (ctx + 0xc#64) dq 0#32 ∗
  ptsToU64 (ctx + BitVec.ofNat 64 (0x50 + 8 * sc.val)) .full metaAddr ∗
  (if 7 ≤ sc.val ∧ sc.val ≤ 38 then
    ptsToU8 (ctx + BitVec.ofNat 64 (0x370 + (sc.val - 7))) dq 0#8
   else emp) ∗
  ptsToU8 (pl.symAddr "__libc" + 3#64) dq 0#8 ∗
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) dq 0#32

public instance instSepNoStopAllocGlobalsOwn (pl : LinkPlacement) (metaAddr : BitVec 64)
    (sc : Fin 48) (dq : Dfrac) : SepNoStop (allocGlobalsOwn pl metaAddr sc dq) := by
  unfold allocGlobalsOwn ptsToU64 ptsToU32 ptsToU8
  split <;> infer_instance

/-- Metadata & group header for a pre-warmed 3-slot cyclic group with parameterized `availMask`
    and `freedMask`. -/
@[expose] public def allocMetaOwn2 (arenaBase metaAddr group : BitVec 64) (sc : Fin 48)
    (availMask freedMask : BitVec 32) : SepProp :=
  ptsToU64 arenaBase .full 0#64 ∗
  ptsToU64 metaAddr .full metaAddr ∗
  ptsToU64 (metaAddr + 8#64) .full metaAddr ∗
  ptsToU64 (metaAddr + 0x10#64) .full group ∗
  ptsToU32 (metaAddr + 0x18#64) .full availMask ∗
  ptsToU32 (metaAddr + 0x1c#64) .full freedMask ∗
  ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗
  ptsToU64 group .full metaAddr ∗
  ptsToU8 (group + 8#64) .full 1#8

/-- Metadata & group header with `availMask = 0` and parameterized `freedMask`. -/
@[expose] public def allocMetaOwn (arenaBase metaAddr group : BitVec 64) (sc : Fin 48)
    (freedMask : BitVec 32) : SepProp :=
  allocMetaOwn2 arenaBase metaAddr group sc 0#32 freedMask

public instance instSepNoStopAllocMetaOwn2 (arenaBase metaAddr group : BitVec 64) (sc : Fin 48)
    (a f : BitVec 32) : SepNoStop (allocMetaOwn2 arenaBase metaAddr group sc a f) := by
  unfold allocMetaOwn2 ptsToU64 ptsToU32 ptsToU8; infer_instance

public instance instSepNoStopAllocMetaOwn (arenaBase metaAddr group : BitVec 64) (sc : Fin 48)
    (f : BitVec 32) : SepNoStop (allocMetaOwn arenaBase metaAddr group sc f) := by
  unfold allocMetaOwn; infer_instance

/-- Idle pre-warmed 3-slot cyclic allocator environment (slot 1 free, `freed_mask = 6`,
    prior cycling offset `off`). -/
@[expose] public def allocEnvOwn (pl : LinkPlacement) (arenaBase metaAddr group : BitVec 64)
    (sc : Fin 48) (off : BitVec 8) (dq : Dfrac := .full) : SepProp :=
  let start := allocSlotStart group sc
  let slotEnd := allocSlotEnd group sc
  ⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
  allocGlobalsOwn pl metaAddr sc dq ∗
  allocMetaOwn arenaBase metaAddr group sc 6#32 ∗
  ptsToU8 (start - 4#64) .full 0#8 ∗
  (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) ∗
  ptsTo (start - 2#64) .full [off, 0#8] ∗
  ptsToAny start (mallocngStride sc - 4) ∗
  ptsToU8 slotEnd .full 0#8

/-- Mid-allocation environment right after the `alloc_slot` LL/SC loop commits `freed_mask = 4`. -/
@[expose] public def allocEnvExclMid (pl : LinkPlacement) (arenaBase metaAddr group : BitVec 64)
    (sc : Fin 48) (off : BitVec 8) (dq : Dfrac := .full) : SepProp :=
  let start := allocSlotStart group sc
  let slotEnd := allocSlotEnd group sc
  ⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
  allocGlobalsOwn pl metaAddr sc dq ∗
  allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
  ptsToU8 (start - 4#64) .full 0#8 ∗
  (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) ∗
  ptsTo (start - 2#64) .full [off, 0#8] ∗
  ptsToAny start (mallocngStride sc - 4) ∗
  ptsToU8 slotEnd .full 0#8

/-- Allocator environment minus `meta.freed_mask` (for framing around the `alloc_slot` LL/SC loop). -/
@[expose] public def allocEnvWithoutFreedMask (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (sc : Fin 48) (off : BitVec 8)
    (dq : Dfrac := .full) : SepProp :=
  let start := allocSlotStart group sc
  let slotEnd := allocSlotEnd group sc
  ⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
  allocGlobalsOwn pl metaAddr sc dq ∗
  ptsToU64 arenaBase .full 0#64 ∗
  ptsToU64 metaAddr .full metaAddr ∗
  ptsToU64 (metaAddr + 8#64) .full metaAddr ∗
  ptsToU64 (metaAddr + 0x10#64) .full group ∗
  ptsToU32 (metaAddr + 0x18#64) .full 0#32 ∗
  ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗
  ptsToU64 group .full metaAddr ∗
  ptsToU8 (group + 8#64) .full 1#8 ∗
  ptsToU8 (start - 4#64) .full 0#8 ∗
  (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) ∗
  ptsTo (start - 2#64) .full [off, 0#8] ∗
  ptsToAny start (mallocngStride sc - 4) ∗
  ptsToU8 slotEnd .full 0#8

public theorem allocEnvOwn_split_freedMask (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (sc : Fin 48) (off : BitVec 8) (dq : Dfrac) :
    allocEnvOwn pl arenaBase metaAddr group sc off dq =
      (ptsToU32 (metaAddr + 0x1c#64) .full 6#32 ∗
        allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq) := by
  unfold allocEnvOwn allocEnvWithoutFreedMask allocMetaOwn allocMetaOwn2
  dsimp only; sep_perm

public theorem allocEnvExclMid_split_freedMask (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (sc : Fin 48) (off : BitVec 8) (dq : Dfrac) :
    allocEnvExclMid pl arenaBase metaAddr group sc off dq =
      (ptsToU32 (metaAddr + 0x1c#64) .full 4#32 ∗
        allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq) := by
  unfold allocEnvExclMid allocEnvWithoutFreedMask allocMetaOwn allocMetaOwn2
  dsimp only; sep_perm

/-- Held allocator metadata + in-band framing bytes surrounding a live `n`-byte block at `rawPtr`
    returned by `malloc(n)` (caller separately owns `ptsToAny rawPtr n`). -/
@[expose] public def allocHeldOwn (pl : LinkPlacement) (arenaBase metaAddr group : BitVec 64)
    (sc : Fin 48) (off : BitVec 8) (n : Nat) (rawPtr : BitVec 64)
    (dq : Dfrac := .full) : SepProp :=
  let stride := mallocngStride sc
  let start := allocSlotStart group sc
  let slotEnd := allocSlotEnd group sc
  let offB := nextAllocOff n off
  let off' := offB.toNat
  let rem := allocRem n off
  let tag := allocHdrTag n off
  ⌜AllocArenaValid arenaBase metaAddr group sc ∧
    sc = mallocngSizeClass n ∧ 16 ≤ n ∧ n ≤ 131048 ∧ n % 8 = 0 ∧
    rawPtr = allocRawPtr group n off⌝ ∗
  allocGlobalsOwn pl metaAddr sc dq ∗
  allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
  (if off' = 0 then emp
   else
     ptsToU8 (start - 4#64) .full 0#8 ∗
     ptsToU8 (start - 3#64) .full 0xe0#8 ∗
     ptsTo (start - 2#64) .full [offB, 0#8] ∗
     ptsToAny start (16 * off' - 4)) ∗
  ptsToU8 (rawPtr - 4#64) .full 0#8 ∗
  ptsToU8 (rawPtr - 3#64) .full tag ∗
  ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗
  ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
  (if rem = 4 then
     ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
   else
     ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
     ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
     ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem)) ∗
  ptsToU8 slotEnd .full 0#8

/-- Saved 176-byte (`0xb0`) call-stack frame across the `alloc_slot` LL/SC loop
    (`0x50` for `__libc_malloc_impl` + `0x60` for `alloc_slot`). -/
@[expose] public def AllocMallocExclStack (pl : LinkPlacement) (sp : BitVec 64)
    (rb0 : MachineRegs) (metaAddr : BitVec 64) (n : Nat) : SepProp :=
  let sc := mallocngSizeClass n
  let sp1 := sp - 0x50#64
  let sp2 := sp - 0xb0#64
  let ctxPage := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)
  let lockPage := Arm64.Obj.pageOf (pl.atomAddr malloc_lockAtom.id)
  let retFromAllocSlot := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x300#64
  ptsTo sp2 .full (leBytes64 sp1 ++ leBytes64 retFromAllocSlot) ∗
  ptsTo (sp2 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 sc.val) ++ leBytes64 (BitVec.ofNat 64 n)) ∗
  ptsTo (sp2 + 0x20#64) .full (leBytes64 (BitVec.ofNat 64 sc.val) ++ leBytes64 metaAddr) ∗
  ptsTo (sp2 + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 lockPage) ∗
  ptsTo (sp2 + 0x40#64) .full (leBytes64 ctxPage ++ leBytes64 rb0.x26) ∗
  ptsTo (sp2 + 0x50#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
  ptsTo sp1 .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp1 + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsTo (sp1 + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
  ptsTo (sp1 + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
  ptsToU64 (sp1 + 0x40#64) .full rb0.x25 ∗
  ptsToAny (sp1 + 0x48#64) 8

public instance instSepNoStopAllocMallocExclStack (pl : LinkPlacement) (sp : BitVec 64)
    (rb0 : MachineRegs) (metaAddr : BitVec 64) (n : Nat) :
    SepNoStop (AllocMallocExclStack pl sp rb0 metaAddr n) := by
  unfold AllocMallocExclStack ptsToU64 ptsToAny; infer_instance

/-- Register invariant at `alloc_slot` LL/SC loop entry (`+0x1cc`) and exit (`+0x1e0`). -/
@[expose] public def AllocMallocExclRegs (pl : LinkPlacement) (rb0 rb : MachineRegs)
    (metaAddr : BitVec 64) : Prop :=
  rb.x0 = 3#64 ∧
  rb.x1 = 6#64 ∧
  rb.x2 = metaAddr ∧
  rb.x4 = 4#64 ∧
  rb.x5 = metaAddr + 0x1c#64 ∧
  rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) ∧
  rb.sp = rb0.sp - 0xb0#64 ∧
  rb.simd = rb0.simd

end VerifiedLibraries.Mallocng.Proofs.Ct
