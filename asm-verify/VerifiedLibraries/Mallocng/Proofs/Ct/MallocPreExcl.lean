/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Ct.MallocDelta
import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Effects.Tactics
import ProofLib.Core.BV.FlagsCore
import ProofLib.Core.BV.Bitfield
import ProofLib.Core.BV.Solve
meta import Lean

/-!
# Fast-Path Pre-Excl CT & Erased Symbolic Proofs (`VerifiedLibraries.Mallocng.Proofs.Ct.MallocPreExcl`)

Placement-generic, mode-polymorphic (`AllocEffMode`: `.ct` under `PSTATE.DIT = true` and `.erased`
for Track-2 `Reaches`) symbolic execution proofs from `malloc` / `__libc_malloc_impl` entry through
inlined `size_to_class(n)` and `alloc_slot` prologue up to the `alloc_slot` LL/SC loop entry
(`alloc_slot + 0x1cc`), establishing `AllocMallocExclStack` and `AllocMallocExclRegs`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Proofs.Ct

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Effects
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

local macro "ct_eval" : tactic =>
  `(tactic| (try dsimp only [evalPureInstrs, evalCondComparePure]; eff_eval_gpr; try simp only [beq_self_eq_true, ite_true]))

private meta def normBvLits (e : Lean.Expr) : Lean.Meta.MetaM Lean.Expr :=
  Lean.Meta.transform e fun sub => do
    if sub.isAppOfArity ``BitVec.ofFin 2 then
      let w := sub.getArg! 0; let fin := sub.getArg! 1
      if fin.isAppOfArity ``Fin.mk 3 then
        if let (some wn, some kn) := (← Lean.Meta.getNatValue? w, ← Lean.Meta.getNatValue? (fin.getArg! 1)) then
          return .done (← Lean.Meta.mkAppM ``BitVec.ofNat #[Lean.mkRawNatLit wn, Lean.mkRawNatLit kn])
    return .continue

private meta def decodeRflImpl : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, lhs, rhs) := (← g.getType).eq? | throwError "decode_rfl: expected equality"
  let lhsNorm ← normBvLits (← Lean.Meta.reduce lhs (explicitOnly := false) (skipTypes := true) (skipProofs := true))
  if ← Lean.Meta.isDefEq lhsNorm rhs then
    g.assign (← Lean.Meta.mkDecideProof (← Lean.Meta.mkEq lhs lhsNorm))
  else throwError "decode_rfl: failed to unify {lhsNorm} with {rhs}"

local elab "decode_rfl" : tactic => decodeRflImpl

/-! ## 1. Private Atom, Decode, RODATA, BitVec, Focus, & Stack Combinators -/

private theorem malloc_align : mallocAtom.align.max 4 % 4 = 0 := by decide +kernel
private theorem mi_align : mallocng_malloc_libc_malloc_implAtom.align.max 4 % 4 = 0 := by decide +kernel
private theorem as_align : alloc_slotAtom.align.max 4 % 4 = 0 := by decide +kernel
private theorem mi_bytes_len : mallocng_malloc_libc_malloc_implAtom.bytes.length = 1112 := by decide +kernel
private theorem as_bytes_len : alloc_slotAtom.bytes.length = 2360 := by decide +kernel
private theorem deb_bytes_eq : debruijn32_4681Atom.bytes = Pure.debruijn32Bytes := by decide +kernel
private theorem sc_bytes_eq : malloc_size_classesAtom.bytes = Pure.sizeClassBytes := by decide +kernel
private theorem deb_relocs : debruijn32_4681Atom.relocs = [] := by decide +kernel
private theorem sc_relocs : malloc_size_classesAtom.relocs = [] := by decide +kernel
private theorem deb_size : debruijn32_4681Atom.bytes.length = debruijn32_4681Atom.size := by decide +kernel
private theorem sc_size : malloc_size_classesAtom.bytes.length = malloc_size_classesAtom.size := by decide +kernel
private theorem deb_len_le : debruijn32_4681Atom.bytes.length ≤ 2 ^ 64 := by decide +kernel
private theorem sc_len_le : malloc_size_classesAtom.bytes.length ≤ 2 ^ 64 := by decide +kernel

private theorem dec_of_word {atom : CodeAtom} {off : Nat} (w : BitVec 32) {inst : Instr}
    (hw : word32OfBytesLE atom.bytes off = w) (hdec : Arm64.decode w = some inst) :
    Arm64.decode (word32OfBytesLE atom.bytes off) = some inst := by rw [hw]; exact hdec

private def decodeWordsPureRun : List (BitVec 32) → Option (List Instr)
  | [] => some []
  | w :: ws =>
    match Arm64.decode w with
    | some inst =>
      if isCtPureNoEff inst && isZeroMemNoSvc inst && !isMsrDitInstr inst &&
          instrSupportedBy .baseline inst then
        match decodeWordsPureRun ws with | some rest => some (inst :: rest) | none => none
      else none
    | none => none

private def atomWordsMatch (atom : CodeAtom) (off : Nat) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws =>
    (off % 4 == 0) && decide (off + 4 ≤ atom.bytes.length) && (relocSiteAt atom.relocs off).isNone &&
    (word32OfBytesLE atom.bytes off == w) && atomWordsMatch atom (off + 4) ws

private theorem decodeAtomPureRun_of_words {atom : CodeAtom} {off : Nat}
    (ws : List (BitVec 32)) {insts : List Instr}
    (hm : atomWordsMatch atom off ws = true) (hdec : decodeWordsPureRun ws = some insts) :
    decodeAtomPureRun atom off ws.length = some insts := by
  induction ws generalizing off insts with
  | nil => cases hdec; rfl
  | cons w ws ih =>
    simp only [atomWordsMatch, Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with ⟨⟨⟨⟨hal, hbnd⟩, hrel⟩, hw⟩, hrest⟩
    simp only [decodeWordsPureRun] at hdec
    simp only [List.length_cons, decodeAtomPureRun, hal, hbnd, hrel, hw, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    cases hdw : Arm64.decode w with
    | none => simp [hdw] at hdec
    | some inst =>
      simp only [hdw] at hdec ⊢
      split at hdec
      · rename_i hok; simp only [hok, ↓reduceIte]
        cases hrest_dec : decodeWordsPureRun ws with
        | none => simp [hrest_dec] at hdec
        | some rest =>
          simp only [hrest_dec, Option.some.injEq] at hdec; subst hdec; rw [ih hrest hrest_dec]
      · simp at hdec

private theorem rodata_debruijn_slice {idx : Nat} (h : idx < 32) :
    List.take 1 (List.drop idx debruijn32_4681Atom.bytes) = [Pure.debruijn32Bytes.getD idx 0#8] := by
  rw [deb_bytes_eq]
  have hf : ∀ i : Fin 32, List.take 1 (List.drop i.val Pure.debruijn32Bytes) = [Pure.debruijn32Bytes.getD i.val 0#8] := by decide +kernel
  exact hf ⟨idx, h⟩

private theorem rodata_sc_slice {sc : Nat} (h : sc < 48) :
    List.take 2 (List.drop (2 * sc) malloc_size_classesAtom.bytes) = leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) := by
  rw [sc_bytes_eq]
  have hf : ∀ s : Fin 48, List.take 2 (List.drop (2 * s.val) Pure.sizeClassBytes) = leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val)) := by decide +kernel
  exact hf ⟨sc, h⟩

private theorem bv32_signExtend_ofNat {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  have hlt : BitVec.ofNat 32 n < 0x80000000#32 := by rw [BitVec.lt_def]; simp [BitVec.toNat_ofNat]; omega
  have h : ∀ y : BitVec 32, y < 0x80000000#32 → y.signExtend 64 = y.zeroExtend 64 := by intro y hy; bv_solve
  rw [h _ hlt]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem bv64_extract32_ofNat {n : Nat} (_hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
private theorem bv64_sxtw_ofNat {n : Nat} (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 = BitVec.ofNat 64 n := by
  rw [bv64_extract32_ofNat (by omega), bv32_signExtend_ofNat hn]
private theorem bv64_truncate32_zext64_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
private theorem bv16_zext64_tr32_zext64_ofNat {n : Nat} (hn : n < 2 ^ 16) :
    (((word16OfBytesLE (leBytes16 (BitVec.ofNat 16 n)) 0).zeroExtend 64).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
  rw [decodeMem_u16]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
private theorem bv8_zext64_tr32_zext64 (b : BitVec 8) : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by ext i; simp
private theorem bv32_bic_zext_tr (a b : BitVec 32) : (a.zeroExtend 64 &&& ~~~b.zeroExtend 64).truncate 32 = a &&& ~~~b := by ext i; simp
private theorem bv32_or_zext_tr (a b : BitVec 32) : (a.zeroExtend 64 ||| b.zeroExtend 64).truncate 32 = a ||| b := by ext i; simp
private theorem bv32_zext64_tr32 (y : BitVec 32) : (y.zeroExtend 64).truncate 32 = y := by ext i; simp
private theorem bv64_add_off_4 (base : BitVec 64) (off : Nat) :
    base + BitVec.ofNat 64 off + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]

private theorem evalBitfield_lsr32_2 (dst : BitVec 64) (x : BitVec 32) :
    evalBitfield .W32 .UBFM dst (x.zeroExtend 64) 2 31 = (x >>> 2).zeroExtend 64 := by
  rw [AtomSep.BV.evalBitfield_W32_UBFM_lsr dst (x.zeroExtend 64) 2 (by decide)]; simp [BitVec.setWidth_setWidth_of_le]
private theorem evalBitfield_lsr32_27 (dst : BitVec 64) (x : BitVec 32) :
    evalBitfield .W32 .UBFM dst (x.zeroExtend 64) 27 31 = (x >>> 27).zeroExtend 64 := by
  rw [AtomSep.BV.evalBitfield_W32_UBFM_lsr dst (x.zeroExtend 64) 27 (by decide)]; simp [BitVec.setWidth_setWidth_of_le]
private theorem evalBitfield_lsl32_2 (dst : BitVec 64) (x : BitVec 32) :
    evalBitfield .W32 .UBFM dst (x.zeroExtend 64) 30 29 = (x <<< 2).zeroExtend 64 := by
  rw [AtomSep.BV.evalBitfield_W32_UBFM_lsl dst (x.zeroExtend 64) 30 29 2 (by decide) (by decide) (by decide)]
  simp [BitVec.setWidth_setWidth_of_le]
private theorem evalBitfield_sxtw (dst rn : BitVec 64) :
    evalBitfield .W64 .SBFM dst rn 0 31 = (rn.truncate 32).signExtend 64 := AtomSep.BV.evalBitfield_W64_SBFM_sxtw dst rn
private theorem evalBitfield_ubfx64_0_5 (dst rn : BitVec 64) :
    evalBitfield .W64 .UBFM dst rn 0 4 = rn &&& 0x1f#64 := by change (rn >>> 0) &&& 0x1f#64 = _; simp
private theorem evalBitfield_lsr64_4 (dst rn : BitVec 64) :
    evalBitfield .W64 .UBFM dst rn 4 63 = rn >>> 4 := rfl

private theorem ctxActive_addr_eq (base : BitVec 64) (sc : Fin 48) :
    base + extendVal .W64 (BitVec.ofNat 64 sc.val + 0xa#64) .UXTX 3 = base + BitVec.ofNat 64 (0x50 + 8 * sc.val) := by
  change base + (BitVec.ofNat 64 sc.val + 0xa#64) <<< 3 = _
  congr 1; have hlt := sc.isLt; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem entails_exists_regs {Φ : MachineRegs → Prop} (rb : MachineRegs) (h : Φ rb) :
    regsOwn rb ⊢ ∃ₛ r, ⌜Φ r⌝ ∗ regsOwn r :=
  Entails.trans (pure_sepConj_intro_left h Entails.rfl) (sepExists_intro (Φ := fun r => ⌜Φ r⌝ ∗ regsOwn r) rb)

private theorem cps_unpack_regs {onExit : ProcessOutcome → List Effect → Prop}
    {pc targetPc : BitVec 64} {Φ : MachineRegs → Prop} {A B F Q : SepProp}
    (h : ∀ rb, Φ rb → ReachesEffAt onExit pc (A ∗ B ∗ regsOwn rb ∗ F) targetPc Q) :
    ReachesEffAt onExit pc (A ∗ B ∗ (∃ₛ rb, ⌜Φ rb⌝ ∗ regsOwn rb) ∗ F) targetPc Q := by
  refine ReachesEffAt.conseq (by sep_perm :
      (A ∗ B ∗ (∃ₛ rb, ⌜Φ rb⌝ ∗ regsOwn rb) ∗ F) ⊢ ((∃ₛ rb, ⌜Φ rb⌝ ∗ regsOwn rb) ∗ (A ∗ B ∗ F))) ?_ Entails.rfl
  rw [sepExists_sepConj_left]
  refine ReachesEffAt.exists_left fun rb => ?_
  refine ReachesEffAt.conseq (by sep_perm :
      ((⌜Φ rb⌝ ∗ regsOwn rb) ∗ (A ∗ B ∗ F)) ⊢ (⌜Φ rb⌝ ∗ (A ∗ B ∗ regsOwn rb ∗ F))) ?_ Entails.rfl
  exact ReachesEffAt.pure_left (h rb)

private def Focus (H P : SepProp) : Prop := ∃ R, (H ⊢ P ∗ R) ∧ ((P ∗ R) ⊢ H)

private theorem Focus.left {H1 H2 P : SepProp} (h : Focus H1 P) : Focus (H1 ∗ H2) P := by
  rcases h with ⟨R, h1, h2⟩
  exact ⟨R ∗ H2, Entails.trans (sepConj_mono_left _ h1) (by sep_perm),
    Entails.trans (by sep_perm) (sepConj_mono_left _ h2)⟩

private theorem Focus.right {H1 H2 P : SepProp} (h : Focus H2 P) : Focus (H1 ∗ H2) P := by
  rcases h with ⟨R, h1, h2⟩
  exact ⟨H1 ∗ R, Entails.trans (sepConj_mono_right _ h1) (by sep_perm),
    Entails.trans (by sep_perm) (sepConj_mono_right _ h2)⟩

private theorem ptsToU64_split_byte0 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v = (ptsTo addr dq [v.truncate 8] ∗ ptsTo (addr + 1#64) dq (leBytes64 v).tail) := by
  have h := ptsTo_append (addr := addr) (dq := dq) (bs1 := [v.truncate 8]) (bs2 := (leBytes64 v).tail) (by simp [leBytes64])
  exact h

private theorem allocMetaFlags_lo8_and1f (sc : Fin 48) :
    ((allocMetaFlags sc).truncate 8).zeroExtend 64 &&& 0x1f#64 = 2#64 := by revert sc; decide

private theorem focus_globals_libc (pl : LinkPlacement) (metaAddr : BitVec 64) (sc : Fin 48) (dq : Dfrac) :
    Focus (allocGlobalsOwn pl metaAddr sc dq) (ptsTo (pl.symAddr "__libc" + 3#64) dq [0#8]) :=
  let ctx := pl.atomAddr malloc_contextAtom.id
  ⟨ptsToU64 ctx dq 0#64 ∗ ptsToU32 (ctx + 0xc#64) dq 0#32 ∗
      ptsToU64 (ctx + BitVec.ofNat 64 (0x50 + 8 * sc.val)) .full metaAddr ∗
      (if 7 ≤ sc.val ∧ sc.val ≤ 38 then ptsToU8 (ctx + BitVec.ofNat 64 (0x370 + (sc.val - 7))) dq 0#8 else emp) ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) dq 0#32,
    by unfold allocGlobalsOwn; dsimp only [ptsToU8]; sep_perm,
    by unfold allocGlobalsOwn; dsimp only [ptsToU8]; sep_perm⟩

private theorem focus_globals_active (pl : LinkPlacement) (metaAddr : BitVec 64) (sc : Fin 48) (dq : Dfrac) :
    Focus (allocGlobalsOwn pl metaAddr sc dq)
      (ptsTo (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x50 + 8 * sc.val)) .full (leBytes64 metaAddr)) :=
  let ctx := pl.atomAddr malloc_contextAtom.id
  ⟨ptsToU64 ctx dq 0#64 ∗ ptsToU32 (ctx + 0xc#64) dq 0#32 ∗
      (if 7 ≤ sc.val ∧ sc.val ≤ 38 then ptsToU8 (ctx + BitVec.ofNat 64 (0x370 + (sc.val - 7))) dq 0#8 else emp) ∗
      ptsToU8 (pl.symAddr "__libc" + 3#64) dq 0#8 ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) dq 0#32,
    by unfold allocGlobalsOwn; dsimp only [ptsToU64]; sep_perm,
    by unfold allocGlobalsOwn; dsimp only [ptsToU64]; sep_perm⟩

private theorem focus_meta_next (arenaBase metaAddr group : BitVec 64) (sc : Fin 48) (f : BitVec 32) :
    Focus (allocMetaOwn arenaBase metaAddr group sc f) (ptsTo (metaAddr + 8#64) .full (leBytes64 metaAddr)) :=
  ⟨ptsToU64 arenaBase .full 0#64 ∗ ptsToU64 metaAddr .full metaAddr ∗
      ptsToU64 (metaAddr + 0x10#64) .full group ∗ ptsToU32 (metaAddr + 0x18#64) .full 0#32 ∗
      ptsToU32 (metaAddr + 0x1c#64) .full f ∗ ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗
      ptsToU64 group .full metaAddr ∗ ptsToU8 (group + 8#64) .full 1#8,
    by unfold allocMetaOwn allocMetaOwn2; dsimp only [ptsToU64]; sep_perm,
    by unfold allocMetaOwn allocMetaOwn2; dsimp only [ptsToU64]; sep_perm⟩

private theorem focus_meta_mem (arenaBase metaAddr group : BitVec 64) (sc : Fin 48) (f : BitVec 32) :
    Focus (allocMetaOwn arenaBase metaAddr group sc f) (ptsTo (metaAddr + 0x10#64) .full (leBytes64 group)) :=
  ⟨ptsToU64 arenaBase .full 0#64 ∗ ptsToU64 metaAddr .full metaAddr ∗
      ptsToU64 (metaAddr + 8#64) .full metaAddr ∗ ptsToU32 (metaAddr + 0x18#64) .full 0#32 ∗
      ptsToU32 (metaAddr + 0x1c#64) .full f ∗ ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗
      ptsToU64 group .full metaAddr ∗ ptsToU8 (group + 8#64) .full 1#8,
    by unfold allocMetaOwn allocMetaOwn2; dsimp only [ptsToU64]; sep_perm,
    by unfold allocMetaOwn allocMetaOwn2; dsimp only [ptsToU64]; sep_perm⟩

private theorem focus_meta_avail (arenaBase metaAddr group : BitVec 64) (sc : Fin 48) (f : BitVec 32) :
    Focus (allocMetaOwn arenaBase metaAddr group sc f) (ptsTo (metaAddr + 0x18#64) .full (leBytes32 0#32)) :=
  ⟨ptsToU64 arenaBase .full 0#64 ∗ ptsToU64 metaAddr .full metaAddr ∗
      ptsToU64 (metaAddr + 8#64) .full metaAddr ∗ ptsToU64 (metaAddr + 0x10#64) .full group ∗
      ptsToU32 (metaAddr + 0x1c#64) .full f ∗ ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗
      ptsToU64 group .full metaAddr ∗ ptsToU8 (group + 8#64) .full 1#8,
    by unfold allocMetaOwn allocMetaOwn2; dsimp only [ptsToU32]; sep_perm,
    by unfold allocMetaOwn allocMetaOwn2; dsimp only [ptsToU32]; sep_perm⟩

private theorem focus_meta_freed (arenaBase metaAddr group : BitVec 64) (sc : Fin 48) (f : BitVec 32) :
    Focus (allocMetaOwn arenaBase metaAddr group sc f) (ptsTo (metaAddr + 0x1c#64) .full (leBytes32 f)) :=
  ⟨ptsToU64 arenaBase .full 0#64 ∗ ptsToU64 metaAddr .full metaAddr ∗
      ptsToU64 (metaAddr + 8#64) .full metaAddr ∗ ptsToU64 (metaAddr + 0x10#64) .full group ∗
      ptsToU32 (metaAddr + 0x18#64) .full 0#32 ∗ ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗
      ptsToU64 group .full metaAddr ∗ ptsToU8 (group + 8#64) .full 1#8,
    by unfold allocMetaOwn allocMetaOwn2; dsimp only [ptsToU32]; sep_perm,
    by unfold allocMetaOwn allocMetaOwn2; dsimp only [ptsToU32]; sep_perm⟩

private theorem focus_meta_flags0 (arenaBase metaAddr group : BitVec 64) (sc : Fin 48) (f : BitVec 32) :
    Focus (allocMetaOwn arenaBase metaAddr group sc f) (ptsTo (metaAddr + 0x20#64) .full [(allocMetaFlags sc).truncate 8]) :=
  ⟨ptsToU64 arenaBase .full 0#64 ∗ ptsToU64 metaAddr .full metaAddr ∗
      ptsToU64 (metaAddr + 8#64) .full metaAddr ∗ ptsToU64 (metaAddr + 0x10#64) .full group ∗
      ptsToU32 (metaAddr + 0x18#64) .full 0#32 ∗ ptsToU32 (metaAddr + 0x1c#64) .full f ∗
      ptsTo ((metaAddr + 0x20#64) + 1#64) .full (leBytes64 (allocMetaFlags sc)).tail ∗
      ptsToU64 group .full metaAddr ∗ ptsToU8 (group + 8#64) .full 1#8,
    by unfold allocMetaOwn allocMetaOwn2; rw [ptsToU64_split_byte0 (metaAddr + 0x20#64)]; sep_perm,
    by unfold allocMetaOwn allocMetaOwn2; rw [ptsToU64_split_byte0 (metaAddr + 0x20#64)]; sep_perm⟩

private theorem focus_meta_groupActive (arenaBase metaAddr group : BitVec 64) (sc : Fin 48) (f : BitVec 32) :
    Focus (allocMetaOwn arenaBase metaAddr group sc f) (ptsTo (group + 8#64) .full [1#8]) :=
  ⟨ptsToU64 arenaBase .full 0#64 ∗ ptsToU64 metaAddr .full metaAddr ∗
      ptsToU64 (metaAddr + 8#64) .full metaAddr ∗ ptsToU64 (metaAddr + 0x10#64) .full group ∗
      ptsToU32 (metaAddr + 0x18#64) .full 0#32 ∗ ptsToU32 (metaAddr + 0x1c#64) .full f ∗
      ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗ ptsToU64 group .full metaAddr,
    by unfold allocMetaOwn allocMetaOwn2; dsimp only [ptsToU8]; sep_perm,
    by unfold allocMetaOwn allocMetaOwn2; dsimp only [ptsToU8]; sep_perm⟩

private theorem cps_atom_read_focus {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx H R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off width : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hmode : ctx ⊢ allocModeCtx m)
    (hoff : off % 4 = 0) (hbnd : off + 4 ≤ atom.bytes.length)
    (hrel : relocSiteAt atom.relocs off = none) (hal : atom.align.max 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (haddr : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some effs)
    (hdit : isDitCovered inst = true) (hfocus : Focus H (ptsTo ea dq bs))
    (hk : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ .pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs) ∗ regsOwn rb' ∗ H) pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  rcases hfocus with ⟨F, hf, hu⟩
  refine ReachesEffAt.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hf))) ?_ Entails.rfl
  refine cps_atom_read hcode hmode hoff hbnd hrel hal hdec hsp haddr hlen hfin heff hdit ?_
  exact hk.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hu))) Entails.rfl

private theorem cps_atom_write_same_focus {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx H R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hmode : ctx ⊢ allocModeCtx m)
    (hoff : off % 4 = 0) (hbnd : off + 4 ≤ atom.bytes.length)
    (hrel : relocSiteAt atom.relocs off = none) (hal : atom.align.max 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (hw : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (ea, bs, nextPc, rb'))
    (heff : evalMemWriteEff? inst rb = some effs) (hfocus : Focus H (ptsTo ea .full bs))
    (hk : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ .pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs) ∗ regsOwn rb' ∗ H) pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  rcases hfocus with ⟨F, hf, hu⟩
  refine ReachesEffAt.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hf))) ?_ Entails.rfl
  refine cps_atom_write hcode hmode hoff hbnd hrel hal hdec hsp hw rfl heff ?_
  exact hk.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hu))) Entails.rfl

private theorem bv32_tr_zext64 (x : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_omega

private theorem cps_atom_stp_head_pre {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx Acc F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rt1 rt2 : Reg} {imm ea v1 v2 pcEnd : BitVec 64} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hmode : ctx ⊢ allocModeCtx m)
    (hoff : off % 4 = 0) (hbnd : off + 4 ≤ atom.bytes.length)
    (hrel : relocSiteAt atom.relocs off = none) (hal : atom.align.max 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.stp .W64 rt1 rt2 (.PreIndex .sp imm)))
    (hsp : rb.sp.toNat % 16 = 0) (hea : rb.sp + imm = ea)
    (hv1 : rb.readReg64 rt1 = v1) (hv2 : rb.readReg64 rt2 = v2)
    (hk : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off),
        .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗ regsOwn { rb with sp := ea } ∗
        (ptsTo ea .full (leBytes64 v1 ++ leBytes64 v2) ∗ Acc) ∗ F) pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ Acc ∗ ptsToAny ea 16 ∗ F) pcEnd (ctx ∗ R) := by
  refine (cps_atom_writeAny (F := Acc ∗ F) (n := 16) (ct0 := ct0) hcode hmode hoff hbnd hrel hal hdec
    (newBs := leBytes64 v1 ++ leBytes64 v2) (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
    (rb' := { rb with sp := ea })
    (effs := [.memWrite ea 8, .memWrite (ea + 8#64) 8])
    (by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, AddrMode.baseReg, checkRegSPAlignedPure, MachineRegs.spAligned]
        exact checkSP_aligned_sp rb.sp hsp)
    (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure, pairMemWidth, MachineRegs.writeReg64]
        rw [show rb.readReg64 .sp = rb.sp from rfl, hea, hv1, hv2, bv64_add_off_4])
    (by simp [leBytes64])
    (by dsimp only [evalMemWriteEff?, evalAddrModePure, pairMemWidth, MemWidth.bytes]
        rw [show rb.readReg64 .sp = rb.sp from rfl, hea]; rfl) ?_).conseq (by sep_perm) Entails.rfl
  exact hk.conseq (by sep_perm) Entails.rfl

private theorem cps_atom_stp_head_off {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx Acc F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rt1 rt2 : Reg} {imm ea v1 v2 pcEnd : BitVec 64} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hmode : ctx ⊢ allocModeCtx m)
    (hoff : off % 4 = 0) (hbnd : off + 4 ≤ atom.bytes.length)
    (hrel : relocSiteAt atom.relocs off = none) (hal : atom.align.max 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.stp .W64 rt1 rt2 (.Offset .sp imm)))
    (hsp : rb.sp.toNat % 16 = 0) (hea : rb.sp + imm = ea)
    (hv1 : rb.readReg64 rt1 = v1) (hv2 : rb.readReg64 rt2 = v2)
    (hk : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off),
        .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗ regsOwn rb ∗
        (ptsTo ea .full (leBytes64 v1 ++ leBytes64 v2) ∗ Acc) ∗ F) pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ Acc ∗ ptsToAny ea 16 ∗ F) pcEnd (ctx ∗ R) := by
  refine (cps_atom_writeAny (F := Acc ∗ F) (n := 16) (ct0 := ct0) hcode hmode hoff hbnd hrel hal hdec
    (newBs := leBytes64 v1 ++ leBytes64 v2) (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
    (rb' := rb)
    (effs := [.memWrite ea 8, .memWrite (ea + 8#64) 8])
    (by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, AddrMode.baseReg, checkRegSPAlignedPure, MachineRegs.spAligned]
        exact checkSP_aligned_sp rb.sp hsp)
    (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure, pairMemWidth]
        rw [show rb.readReg64 .sp = rb.sp from rfl, hea, hv1, hv2, bv64_add_off_4])
    (by simp [leBytes64])
    (by dsimp only [evalMemWriteEff?, evalAddrModePure, pairMemWidth, MemWidth.bytes]
        rw [show rb.readReg64 .sp = rb.sp from rfl, hea]; rfl) ?_).conseq (by sep_perm) Entails.rfl
  exact hk.conseq (by sep_perm) Entails.rfl

private theorem cps_atom_str64_head_off {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx Acc F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rt : Reg} {imm ea v pcEnd : BitVec 64} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hmode : ctx ⊢ allocModeCtx m)
    (hoff : off % 4 = 0) (hbnd : off + 4 ≤ atom.bytes.length)
    (hrel : relocSiteAt atom.relocs off = none) (hal : atom.align.max 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.str .X64 rt (.Offset .sp imm)))
    (hsp : rb.sp.toNat % 16 = 0) (hea : rb.sp + imm = ea) (hv : rb.readReg64 rt = v)
    (hk : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off),
        .memWrite ea 8]) ∗ regsOwn rb ∗ (ptsToU64 ea .full v ∗ Acc) ∗ F) pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ Acc ∗ ptsToAny ea 8 ∗ F) pcEnd (ctx ∗ R) := by
  refine (cps_atom_writeAny (F := Acc ∗ F) (n := 8) (ct0 := ct0) hcode hmode hoff hbnd hrel hal hdec
    (newBs := leBytes64 v) (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
    (rb' := rb)
    (effs := [.memWrite ea 8])
    (by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, AddrMode.baseReg, checkRegSPAlignedPure, MachineRegs.spAligned]
        exact checkSP_aligned_sp rb.sp hsp)
    (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure]
        rw [show rb.readReg64 .sp = rb.sp from rfl, hea, hv, bv64_add_off_4])
    (by simp [leBytes64])
    (by dsimp only [evalMemWriteEff?, evalAddrModePure, MemWidth.bytes]
        rw [show rb.readReg64 .sp = rb.sp from rfl, hea]) ?_).conseq (by sep_perm) Entails.rfl
  exact hk.conseq (by unfold ptsToU64; sep_perm) Entails.rfl

private theorem stackAny_split_malloc {sp : BitVec 64} {cap : Nat} (hcap : ctMallocStackNeed ≤ cap) :
    StackAny sp cap ⊢
      StackAny (sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ ptsToAny (sp - 0xb0#64) 0x60 ∗ ptsToAny (sp - 0x50#64) 0x50 := by
  have h1 := stackAny_split (sp := sp) (cap := cap) (frame := ctMallocStackNeed) hcap
  have hsp_eq : sp - BitVec.ofNat 64 ctMallocStackNeed = sp - 0xb0#64 := rfl
  have hsp1_eq : (sp - 0xb0#64) + 0x60#64 = sp - 0x50#64 := by bv_omega
  rw [hsp_eq] at h1
  refine Entails.trans h1 (pure_sepConj_elim_left fun _ => sepConj_mono_right _ ?_)
  have h2 := ptsToAny_split (addr := sp - 0xb0#64) (m := 0x60) (n := 0x50) (by decide)
  rw [hsp1_eq] at h2; exact h2

private theorem ptsToAny_split_80 (sp1 : BitVec 64) :
    ptsToAny sp1 0x50 ⊢
      ptsToAny sp1 16 ∗ ptsToAny (sp1 + 0x10#64) 16 ∗ ptsToAny (sp1 + 0x20#64) 16 ∗
      ptsToAny (sp1 + 0x30#64) 16 ∗ ptsToAny (sp1 + 0x40#64) 8 ∗ ptsToAny (sp1 + 0x48#64) 8 := by
  have h1 := ptsToAny_split (addr := sp1) (m := 16) (n := 64) (by decide)
  have h2 := ptsToAny_split (addr := sp1 + 0x10#64) (m := 16) (n := 48) (by decide)
  have h3 := ptsToAny_split (addr := sp1 + 0x20#64) (m := 16) (n := 32) (by decide)
  have h4 := ptsToAny_split (addr := sp1 + 0x30#64) (m := 16) (n := 16) (by decide)
  have h5 := ptsToAny_split (addr := sp1 + 0x40#64) (m := 8) (n := 8) (by decide)
  rw [show sp1 + 0x10#64 + 16#64 = sp1 + 0x20#64 by bv_omega] at h2
  rw [show sp1 + 0x20#64 + 16#64 = sp1 + 0x30#64 by bv_omega] at h3
  rw [show sp1 + 0x30#64 + 16#64 = sp1 + 0x40#64 by bv_omega] at h4
  rw [show sp1 + 0x40#64 + 8#64 = sp1 + 0x48#64 by bv_omega] at h5
  exact Entails.trans h1 (sepConj_mono_right _ (Entails.trans h2 (sepConj_mono_right _
    (Entails.trans h3 (sepConj_mono_right _ (Entails.trans h4 (sepConj_mono_right _ h5)))))))

private theorem ptsToAny_split_96_allocOrder (sp2 : BitVec 64) :
    ptsToAny sp2 0x60 ⊢
      ptsToAny sp2 16 ∗ ptsToAny (sp2 + 0x30#64) 16 ∗ ptsToAny (sp2 + 0x20#64) 16 ∗
      ptsToAny (sp2 + 0x40#64) 16 ∗ ptsToAny (sp2 + 0x10#64) 16 ∗ ptsToAny (sp2 + 0x50#64) 16 := by
  have h1 := ptsToAny_split (addr := sp2) (m := 16) (n := 80) (by decide)
  have h2 := ptsToAny_split (addr := sp2 + 0x10#64) (m := 16) (n := 64) (by decide)
  have h3 := ptsToAny_split (addr := sp2 + 0x20#64) (m := 16) (n := 48) (by decide)
  have h4 := ptsToAny_split (addr := sp2 + 0x30#64) (m := 16) (n := 32) (by decide)
  have h5 := ptsToAny_split (addr := sp2 + 0x40#64) (m := 16) (n := 16) (by decide)
  rw [show sp2 + 0x10#64 + 16#64 = sp2 + 0x20#64 by bv_omega] at h2
  rw [show sp2 + 0x20#64 + 16#64 = sp2 + 0x30#64 by bv_omega] at h3
  rw [show sp2 + 0x30#64 + 16#64 = sp2 + 0x40#64 by bv_omega] at h4
  rw [show sp2 + 0x40#64 + 16#64 = sp2 + 0x50#64 by bv_omega] at h5
  exact Entails.trans (Entails.trans h1 (sepConj_mono_right _ (Entails.trans h2 (sepConj_mono_right _
    (Entails.trans h3 (sepConj_mono_right _ (Entails.trans h4 (sepConj_mono_right _ h5)))))))) (by sep_perm)

private theorem allocEnvOwn_split (pl : LinkPlacement) (arenaBase metaAddr group : BitVec 64)
    (sc : Fin 48) (off : BitVec 8) (dq : Dfrac) :
    ∃ T, (allocEnvOwn pl arenaBase metaAddr group sc off dq ⊢
            ⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
            allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ T) ∧
         ((⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
            allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ T) ⊢
            allocEnvOwn pl arenaBase metaAddr group sc off dq) :=
  ⟨ptsToU8 (allocSlotStart group sc - 4#64) .full 0#8 ∗
      (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (allocSlotStart group sc - 3#64) .full tag) ∗
      ptsTo (allocSlotStart group sc - 2#64) .full [off, 0#8] ∗
      ptsToAny (allocSlotStart group sc) (mallocngStride sc - 4) ∗
      ptsToU8 (allocSlotEnd group sc) .full 0#8,
    by dsimp only [allocEnvOwn]; sep_perm,
    by dsimp only [allocEnvOwn]; sep_perm⟩

/-! ## 2. Inlined `size_to_class(n)` (`__libc_malloc_impl + 0x048 .. +0x0c4`) -/

private def smT0 (u : Nat) : BitVec 32 := let x := BitVec.ofNat 32 (u + 1); (x >>> 2) ||| (x >>> 1)
private def smT1 (u : Nat) : BitVec 32 := smT0 u ||| (smT0 u >>> 2)
private def smT2 (u : Nat) : BitVec 32 := smT1 u ||| (smT1 u >>> 4)
private def smT3 (u : Nat) : BitVec 32 := smT2 u ||| (smT2 u >>> 8)
private def smW5 (u : Nat) : BitVec 32 := smT3 u + 1#32

private theorem bv_sc_debIdx_eval (u : Nat) :
    (((smW5 u &&& ~~~smT3 u) * 0x076be629#32) >>> 27).zeroExtend 64 =
      BitVec.ofNat 64 (Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (u + 1))) := by
  have heq : (((smW5 u &&& ~~~smT3 u) * 0x076be629#32) >>> 27).toNat =
      Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (u + 1)) := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← heq, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

private def ScRegsPost (sc : Fin 48) (rb rb' : MachineRegs) : Prop :=
  rb'.x19 = BitVec.ofNat 64 sc.val ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = BitVec.ofNat 64 sc.val ∧
  rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧
  rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧
  rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.simd = rb.simd

private theorem libcMallocImpl_sc_part1_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {u : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hmode : ctx ⊢ allocModeCtx m) (hu_hi : u ≤ 8190)
    (hdb_lt : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (u + 1)) < 32)
    (hx19 : rb.x19 = BitVec.ofNat 64 u) :
    let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    let debIdx := Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (u + 1))
    ReachesEffAt onExit (mi + 0x4c#64) (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) (mi + 0x8c#64)
      (ctx ∗ allocTrace m (ct0 ++ pcRangeEffects mi 0x4c 16) ∗
        regsOwn { rb with
          x0 := BitVec.ofNat 64 debIdx, x1 := BitVec.ofNat 64 (u + 1),
          x2 := pl.atomAddr malloc_size_classesAtom.id, x3 := pl.atomAddr debruijn32_4681Atom.id,
          x4 := 0x076be629#64, x5 := (smW5 u).zeroExtend 64 } ∗ F) := by
  intro mi debIdx
  have hu1_64 : BitVec.ofNat 64 u + 1#64 = BitVec.ofNat 64 (u + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hu1_32 : (BitVec.ofNat 64 (u + 1)).truncate 32 = BitVec.ofNat 32 (u + 1) := bv64_extract32_ofNat (by omega)
  have hlsr1 : ∀ x : BitVec 32, shift32 x .LSR 1 = x >>> 1 := fun _ => rfl
  have hlsr2 : ∀ x : BitVec 32, shift32 x .LSR 2 = x >>> 2 := fun _ => rfl
  have hlsr4 : ∀ x : BitVec 32, shift32 x .LSR 4 = x >>> 4 := fun _ => rfl
  have hlsr8 : ∀ x : BitVec 32, shift32 x .LSR 8 = x >>> 8 := fun _ => rfl
  let rb1 : MachineRegs := { rb with x1 := BitVec.ofNat 64 (u + 1), x4 := 0x076be629#64 }
  refine cps_atom_pureSeq hcode hmode (off := 0x4c) (n := 3) mi_align
    (decodeAtomPureRun_of_words [0x91000661#32, 0x529cc524#32, 0x72a0ed64#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb1) (by
      ct_eval
      have hmovk : BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 58921#16 <<< 0)) &&& ~~~(65535#64 <<< 16) |||
            BitVec.zeroExtend 64 1899#16 <<< 16)) = 0x076be629#64 := by decide
      simp only [rb1, hx19, show BitVec.zeroExtend 64 1#12 = 1#64 from rfl, hu1_64, bv32_zext64_tr32, hmovk]) ?_
  refine cps_atom_single_adrp hcode hmode (off := 0x58) rfl (by decide) (by decide +kernel) (by decide +kernel) mi_align ?_
  have hreg_x3 : Reg.fromZRBits (BitVec.extractLsb' 0 5 (word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x58)) = .x3 := by decide +kernel
  have hres_deb : pl.resolveTarget (.atom debruijn32_4681AtomId 0) 0 = pl.atomAddr debruijn32_4681Atom.id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, debruijn32_4681Atom]
  rw [hreg_x3, hres_deb]
  let rb1a : MachineRegs := { rb with x1 := BitVec.ofNat 64 (u + 1), x3 := pageOf (pl.atomAddr debruijn32_4681Atom.id), x4 := 0x076be629#64 }
  have hrb1_x3 : rb1.writeReg64 .x3 (pageOf (pl.atomAddr debruijn32_4681Atom.id)) = rb1a := by dsimp only [rb1, rb1a]; eff_eval_gpr
  rw [hrb1_x3]
  let rb2 : MachineRegs := { rb1a with x0 := (BitVec.ofNat 32 (u + 1) >>> 2).zeroExtend 64 }
  refine cps_atom_pure hcode hmode (off := 0x5c) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x53027c20#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0x60#64) (rb' := rb2)
    (by ct_eval; simp only [rb1a, rb2, hu1_32, evalBitfield_lsr32_2, bv32_zext64_tr32, bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  refine cps_atom_single_addLo12 hcode hmode (off := 0x60) rfl (by decide) (by decide +kernel) (by decide +kernel) mi_align ?_
  have hreg_x3d : Reg.fromSPBits (BitVec.extractLsb' 0 5 (word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x60)) = .x3 := by decide +kernel
  have hreg_x3n : Reg.fromSPBits (BitVec.extractLsb' 5 5 (word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x60)) = .x3 := by decide +kernel
  rw [hreg_x3d, hreg_x3n, hres_deb]
  let rb2a : MachineRegs := { rb with
    x0 := (BitVec.ofNat 32 (u + 1) >>> 2).zeroExtend 64, x1 := BitVec.ofNat 64 (u + 1),
    x3 := pl.atomAddr debruijn32_4681Atom.id, x4 := 0x076be629#64 }
  have hrb2_x3 : rb2.writeReg64 .x3 (rb2.readReg64 .x3 + lo12Of (pl.atomAddr debruijn32_4681Atom.id)) = rb2a := by
    eff_eval_gpr; simp only [rb2, rb1a, rb2a, pageOf_add_lo12Of]
  rw [hrb2_x3]
  let rb3 : MachineRegs := { rb2a with x0 := (smT0 u).zeroExtend 64 }
  refine cps_atom_pure hcode hmode (off := 0x64) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x2a410400#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0x68#64) (rb' := rb3)
    (by ct_eval; simp only [rb2a, rb3, hu1_32, bv32_zext64_tr32, hlsr1, bv32_or_zext_tr, bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  refine cps_atom_adrpAdd hcode hmode (off := 0x68)
    (rdBits := 2#32) (r1 := ⟨0x68, .adrpHi21, .atom malloc_size_classesAtomId 0, 0⟩) (by decide +kernel) mi_align ?_
  have hres_sc : pl.resolveTarget (.atom malloc_size_classesAtomId 0) 0 = pl.atomAddr malloc_size_classesAtom.id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, malloc_size_classesAtom]
  let rb3a : MachineRegs := { rb with
    x0 := (smT0 u).zeroExtend 64, x1 := BitVec.ofNat 64 (u + 1),
    x2 := pl.atomAddr malloc_size_classesAtom.id, x3 := pl.atomAddr debruijn32_4681Atom.id, x4 := 0x076be629#64 }
  have hrb3_x2 : rb3.writeReg64 (Reg.fromZRBits (BitVec.setWidth 5 2#32))
      (pl.resolveTarget (.atom malloc_size_classesAtomId 0) 0) = rb3a := by rw [hres_sc]; rfl
  rw [hrb3_x2]
  let rb3b : MachineRegs := { rb3a with x0 := (smT3 u).zeroExtend 64 }
  refine cps_atom_pureSeq hcode hmode (off := 0x70) (n := 3) mi_align
    (decodeAtomPureRun_of_words [0x2a400800#32, 0x2a401000#32, 0x2a402000#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb3b) (by
      ct_eval; simp only [rb3a, rb3b, bv32_zext64_tr32, hlsr2, hlsr4, hlsr8, bv32_or_zext_tr,
        show smT0 u ||| (smT0 u >>> 2) = smT1 u from rfl, show smT1 u ||| (smT1 u >>> 4) = smT2 u from rfl,
        show smT2 u ||| (smT2 u >>> 8) = smT3 u from rfl]) ?_
  let rb4 : MachineRegs := { rb3a with x0 := BitVec.ofNat 64 debIdx, x5 := (smW5 u).zeroExtend 64 }
  refine cps_atom_pureSeq hcode hmode (off := 0x7c) (n := 4) mi_align
    (decodeAtomPureRun_of_words [0x11000405#32, 0x0a2000a0#32, 0x1b047c00#32, 0x531b7c00#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb4) (by
      ct_eval; simp only [rb3b, rb3a, rb4, bv32_zext64_tr32, bv32_bic_zext_tr, evalBitfield_lsr32_27,
        show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_add,
        show BitVec.truncate 32 (BitVec.zeroExtend 64 1#12) = 1#32 from rfl,
        show (0x076be629#64 : BitVec 64).truncate 32 = 0x076be629#32 from rfl,
        show smT3 u + 1#32 = smW5 u from rfl, bv_sc_debIdx_eval, debIdx, bv64_truncate32_zext64_ofNat (n := debIdx) (by omega)]) ?_
  refine cps_finish_trace ?_ Entails.rfl
  simp only [pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]; rfl

private theorem libcMallocImpl_sc_part2_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {u dbIdx c1 c2 : Nat} {sc : Fin 48} {brB8 : Bool}
    {rb rb35 : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hro_sc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hro_deb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl) (hmode : ctx ⊢ allocModeCtx m)
    (hu_hi : u ≤ 8190) (hdb_lt : dbIdx < 32) (hb_ge1 : 1 ≤ (Pure.debruijn32Bytes.getD dbIdx 0#8).toNat)
    (hc1_def : c1 = ((Pure.debruijn32Bytes.getD dbIdx 0#8).toNat - 1) * 4) (hc1_lt : c1 + 2 < 48)
    (hc2_def : c2 = if Pure.sizeClassUnits (c1 + 1) < u + 1 then c1 + 2 else c1) (hc2_lt : c2 < 48)
    (hbrB8_def : brB8 = decide (u + 1 ≤ Pure.sizeClassUnits c2)) (hsc_fin : (if brB8 then c2 else c2 + 1) = sc.val)
    (h35_x0 : rb35.x0 = BitVec.ofNat 64 dbIdx) (h35_x1 : rb35.x1 = BitVec.ofNat 64 (u + 1))
    (h35_x2 : rb35.x2 = pl.atomAddr malloc_size_classesAtom.id) (h35_x3 : rb35.x3 = pl.atomAddr debruijn32_4681Atom.id)
    (h35_20 : rb35.x20 = rb.x20) (h35_22 : rb35.x22 = rb.x22) (h35_23 : rb35.x23 = rb.x23)
    (h35_24 : rb35.x24 = rb.x24) (h35_25 : rb35.x25 = rb.x25) (h35_26 : rb35.x26 = rb.x26)
    (h35_27 : rb35.x27 = rb.x27) (h35_28 : rb35.x28 = rb.x28) (h35_29 : rb35.x29 = rb.x29)
    (h35_30 : rb35.x30 = rb.x30) (h35_sp : rb35.sp = rb.sp) (h35_simd : rb35.simd = rb.simd) :
    let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    let roSc := pl.atomAddr malloc_size_classesAtom.id
    let roDeb := pl.atomAddr debruijn32_4681Atom.id
    let tailDelta : List Effect :=
      [.pc (mi + 0x8c#64), .memRead (roDeb + BitVec.ofNat 64 dbIdx) 1] ++ pcRangeEffects mi 0x90 4 ++
      [.pc (mi + 0xa0#64), .memRead (roSc + BitVec.ofNat 64 (2 * (c1 + 1))) 2] ++ pcRangeEffects mi 0xa4 3 ++
      [.pc (mi + 0xb0#64), .memRead (roSc + BitVec.ofNat 64 (2 * c2)) 2, .pc (mi + 0xb4#64)] ++
      (if brB8 then [.pc (mi + 0xb8#64), .branch true]
       else [.pc (mi + 0xb8#64), .branch false, .pc (mi + 0xbc#64), .pc (mi + 0xc0#64)])
    ReachesEffAt onExit (mi + 0x8c#64) (ctx ∗ allocTrace m ct0 ∗ regsOwn rb35 ∗ F) (mi + 0xc4#64)
      (ctx ∗ allocTrace m (ct0 ++ tailDelta) ∗ (∃ₛ rb', ⌜ScRegsPost sc rb rb'⌝ ∗ regsOwn rb') ∗ F) := by
  intro mi roSc roDeb tailDelta
  let dbByte : BitVec 8 := Pure.debruijn32Bytes.getD dbIdx 0#8
  let rb36 : MachineRegs := { rb35 with x19 := dbByte.zeroExtend 64 }
  have hdb_uxtw : extendVal .W64 (BitVec.ofNat 64 dbIdx) .UXTW 0 = BitVec.ofNat 64 dbIdx := by
    unfold extendVal; simp only [BitVec.shiftLeft_zero]; exact bv64_truncate32_zext64_ofNat (by omega)
  refine cps_atom_roRead hcode hro_deb hmode (off := 0x8c) (roOff := dbIdx)
    deb_relocs deb_size (by rw [deb_bytes_eq, Pure.debruijn32Bytes_length]; omega) deb_len_le
    rfl (rodata_debruijn_slice hdb_lt) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x38604873#32 (by decide +kernel) (by decode_rfl))
    rfl (by ct_eval; simp only [h35_x0, h35_x3, hdb_uxtw]) (nextPc := mi + 0x90#64) (rb' := rb36)
    (by ct_eval; simp only [rb36, dbByte, decodeMem_u8, bv8_zext64_tr32_zext64, bv64_add_off_4]; rfl)
    (effs := [.memRead (roDeb + BitVec.ofNat 64 dbIdx) 1]) (by ct_eval; simp only [h35_x0, h35_x3, hdb_uxtw, roDeb]) (by decide) ?_
  let rb40 : MachineRegs := { rb35 with x0 := BitVec.ofNat 64 (c1 + 2), x3 := BitVec.ofNat 64 (c1 + 1), x19 := BitVec.ofNat 64 c1 }
  have hb_ge1' : 1 ≤ dbByte.toNat := hb_ge1
  have hb_lt256 : dbByte.toNat < 256 := dbByte.isLt
  refine cps_atom_pureSeq hcode hmode (off := 0x90) (n := 4) mi_align
    (decodeAtomPureRun_of_words [0x51000673#32, 0x531e7673#32, 0x11000663#32, 0x11000a60#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb40) (by
      ct_eval
      have hsub1 : (dbByte.zeroExtend 64).truncate 32 - 1#32 = BitVec.ofNat 32 (dbByte.toNat - 1) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_setWidth]; omega)]
        simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hlsl2 : (BitVec.ofNat 32 (dbByte.toNat - 1) <<< 2) = BitVec.ofNat 32 c1 := by
        rw [hc1_def]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, dbByte]; omega
      have hc1_64 : (BitVec.ofNat 32 c1).zeroExtend 64 = BitVec.ofNat 64 c1 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have ha1 : (BitVec.ofNat 32 c1 + 1#32).zeroExtend 64 = BitVec.ofNat 64 (c1 + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have ha2 : (BitVec.ofNat 32 c1 + 2#32).zeroExtend 64 = BitVec.ofNat 64 (c1 + 2) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [rb36, rb40, show BitVec.truncate 32 (BitVec.zeroExtend 64 1#12) = 1#32 from rfl,
        show BitVec.truncate 32 (BitVec.zeroExtend 64 2#12) = 2#32 from rfl, hsub1, evalBitfield_lsl32_2,
        bv32_zext64_tr32, hlsl2, hc1_64, bv64_extract32_ofNat (n := c1) (by omega), ha1, ha2,
        bv64_truncate32_zext64_ofNat (n := c1 + 1) (by omega), bv64_truncate32_zext64_ofNat (n := c1 + 2) (by omega)]) ?_
  let sc1Val : Nat := Pure.sizeClassUnits (c1 + 1)
  have hsc1_le : sc1Val ≤ 8191 := Pure.sizeClassUnits_le (by omega)
  let rb41 : MachineRegs := { rb40 with x3 := BitVec.ofNat 64 sc1Val }
  have hsc1_ext : extendVal .W64 (BitVec.ofNat 64 (c1 + 1)) .SXTW 1 = BitVec.ofNat 64 (2 * (c1 + 1)) := by
    change ((BitVec.ofNat 64 (c1 + 1)).truncate 32).signExtend 64 <<< 1 = _
    rw [bv64_sxtw_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  refine cps_atom_roRead hcode hro_sc hmode (off := 0xa0) (roOff := 2 * (c1 + 1))
    sc_relocs sc_size (by rw [sc_bytes_eq, Pure.sizeClassBytes_length]; omega) sc_len_le
    rfl (rodata_sc_slice (by omega)) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x7863d843#32 (by decide +kernel) (by decode_rfl))
    rfl (by ct_eval; simp only [rb40, h35_x2, hsc1_ext]) (nextPc := mi + 0xa4#64) (rb' := rb41)
    (by ct_eval; simp only [rb41, sc1Val, bv16_zext64_tr32_zext64_ofNat (n := sc1Val) (by omega), bv64_add_off_4]; rfl)
    (effs := [.memRead (roSc + BitVec.ofNat 64 (2 * (c1 + 1))) 2]) (by ct_eval; simp only [rb40, h35_x2, hsc1_ext, roSc]) (by decide) ?_
  let ps41 := subPState (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 sc1Val)
  let rb44 : MachineRegs := { rb41 with x19 := BitVec.ofNat 64 c2, x21 := BitVec.ofNat 64 c2, pstate := ps41 }
  have hhi41 : ConditionHolds .HI ps41 = decide (sc1Val < u + 1) := by
    dsimp only [ps41, subPState]
    simp only [AtomSep.conditionHolds_HI_sub, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : u + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sc1Val < 2 ^ 64)]
  have hcsel : ((if ConditionHolds .HI ps41 then ((BitVec.ofNat 64 (c1 + 2)).truncate 32).zeroExtend 64
        else ((BitVec.ofNat 64 c1).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 = BitVec.ofNat 64 c2 := by
    rw [hhi41, hc2_def]; dsimp only [sc1Val]
    by_cases h : Pure.sizeClassUnits (c1 + 1) < u + 1
    · simp only [h, decide_true, ↓reduceIte, bv32_zext64_tr32]; exact bv64_truncate32_zext64_ofNat (by omega)
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, bv32_zext64_tr32]; exact bv64_truncate32_zext64_ofNat (by omega)
  refine cps_atom_pureSeq hcode hmode (off := 0xa4) (n := 3) mi_align
    (decodeAtomPureRun_of_words [0xeb03003f#32, 0x1a938013#32, 0x93407e75#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb44) (by
      ct_eval; simp only [rb44, rb41, rb40, h35_x1,
        show subPState (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 sc1Val) = ps41 from rfl,
        evalBitfield_sxtw, hcsel, bv64_sxtw_ofNat (n := c2) (by omega)]) ?_
  let sc2Val : Nat := Pure.sizeClassUnits c2
  have hsc2_le : sc2Val ≤ 8191 := Pure.sizeClassUnits_le hc2_lt
  let rb45 : MachineRegs := { rb44 with x0 := BitVec.ofNat 64 sc2Val }
  have hsc2_ext : extendVal .W64 (BitVec.ofNat 64 c2) .SXTW 1 = BitVec.ofNat 64 (2 * c2) := by
    change ((BitVec.ofNat 64 c2).truncate 32).signExtend 64 <<< 1 = _
    rw [bv64_sxtw_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  refine cps_atom_roRead hcode hro_sc hmode (off := 0xb0) (roOff := 2 * c2)
    sc_relocs sc_size (by rw [sc_bytes_eq, Pure.sizeClassBytes_length]; omega) sc_len_le
    rfl (rodata_sc_slice hc2_lt) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x7873d840#32 (by decide +kernel) (by decode_rfl))
    rfl (by ct_eval; simp only [rb44, rb41, rb40, h35_x2, hsc2_ext]) (nextPc := mi + 0xb4#64) (rb' := rb45)
    (by ct_eval; simp only [rb45, sc2Val, bv16_zext64_tr32_zext64_ofNat (n := sc2Val) (by omega), bv64_add_off_4]; rfl)
    (effs := [.memRead (roSc + BitVec.ofNat 64 (2 * c2)) 2]) (by ct_eval; simp only [rb44, rb41, rb40, h35_x2, hsc2_ext, roSc]) (by decide) ?_
  let ps45 := subPState (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 sc2Val)
  let rb46 : MachineRegs := { rb45 with pstate := ps45 }
  refine cps_atom_pure hcode hmode (off := 0xb4) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0xeb00003f#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0xb8#64) (rb' := rb46)
    (by ct_eval; simp only [rb46, rb45, rb44, rb41, rb40, h35_x1, ps45, bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  have hls45 : ConditionHolds .LS ps45 = brB8 := by
    rw [hbrB8_def]; dsimp only [ps45, sc2Val, subPState]
    simp only [AtomSep.conditionHolds_LS_sub, BitVec.le_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : u + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits c2 < 2 ^ 64)]
  cases hbr : brB8 with
  | true =>
    have hsc_c2 : sc.val = c2 := by simp [hbr] at hsc_fin; exact hsc_fin.symm
    refine cps_atom_condBr hcode hmode (off := 0xb8) (by decide) (by rw [mi_bytes_len]; omega)
      (by decide +kernel) mi_align (dec_of_word 0x54000069#32 (by decide +kernel) (by decode_rfl))
      (nextPc := mi + 0xc4#64) (rb' := rb46) (taken := true)
      (by ct_eval; have hpc : pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0xb8#64 + 0xc#64 = mi + 0xc4#64 := by dsimp only [mi]; bv_omega
          simp only [rb46, hls45, hbr, ↓reduceIte, hpc])
      (by simp [condBrTaken?, rb46, hls45, hbr]) (by decide) (by decide) ?_
    refine cps_finish_trace (ct2 := ct0 ++ tailDelta)
      (by dsimp only [tailDelta, mi, roSc, roDeb]; simp only [hbr, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (entails_exists_regs rb46 (by dsimp only [ScRegsPost]; rw [hsc_c2]; exact ⟨rfl, h35_20, rfl, h35_22, h35_23, h35_24, h35_25, h35_26, h35_27, h35_28, h35_29, h35_30, h35_sp, h35_simd⟩))))
  | false =>
    have hsc_c2 : sc.val = c2 + 1 := by simp [hbr] at hsc_fin; exact hsc_fin.symm
    refine cps_atom_condBr hcode hmode (off := 0xb8) (by decide) (by rw [mi_bytes_len]; omega)
      (by decide +kernel) mi_align (dec_of_word 0x54000069#32 (by decide +kernel) (by decode_rfl))
      (nextPc := mi + 0xbc#64) (rb' := rb46) (taken := false)
      (by ct_eval; simp only [rb46, hls45, hbr, Bool.false_eq_true, ↓reduceIte, bv64_add_off_4]; rfl)
      (by simp [condBrTaken?, rb46, hls45, hbr]) (by decide) (by decide) ?_
    let rb49 : MachineRegs := { rb46 with x19 := BitVec.ofNat 64 (c2 + 1), x21 := BitVec.ofNat 64 (c2 + 1) }
    refine cps_atom_pureSeq hcode hmode (off := 0xbc) (n := 2) mi_align
      (decodeAtomPureRun_of_words [0x11000673#32, 0x93407e75#32] (by decide +kernel) (by decode_rfl))
      (rb' := rb49) (by
        ct_eval
        have ha : ((BitVec.ofNat 64 c2).truncate 32 + 1#32).zeroExtend 64 = BitVec.ofNat 64 (c2 + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        simp only [rb49, rb46, rb45, rb44, evalBitfield_sxtw,
          show BitVec.truncate 32 (BitVec.zeroExtend 64 1#12) = 1#32 from rfl, bv32_zext64_tr32, ha,
          bv64_truncate32_zext64_ofNat (n := c2 + 1) (by omega), bv64_sxtw_ofNat (n := c2 + 1) (by omega)]) ?_
    refine cps_finish_trace (ct2 := ct0 ++ tailDelta)
      (by dsimp only [tailDelta, mi, roSc, roDeb]; simp only [hbr, Bool.false_eq_true, ↓reduceIte, pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (entails_exists_regs rb49 (by dsimp only [ScRegsPost]; rw [hsc_c2]; exact ⟨rfl, h35_20, rfl, h35_22, h35_23, h35_24, h35_25, h35_26, h35_27, h35_28, h35_29, h35_30, h35_sp, h35_simd⟩))))

/-- Mode-polymorphic symbolic proof of the inlined `size_to_class(n)` segment of
    `__libc_malloc_impl` (`+0x048 .. +0x0c0` landing at `+0x0c4`), covering both the small
    (`q ≤ 9`) and large (`q > 9`) branches over abstract `LinkPlacement`. -/
public theorem libcMallocImpl_sizeToClass_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hro_sc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hro_deb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hmode : ctx ⊢ allocModeCtx m) (hlo : 16 ≤ n) (hhi : n ≤ 131048)
    (hx19 : rb.x19 = BitVec.ofNat 64 ((n + 3) / 16))
    (hps : rb.pstate = subPState (BitVec.ofNat 64 (n + 3)) 0x9f#64) :
    let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    let sc := mallocngSizeClass n
    ReachesEffAt onExit (mi + 0x48#64) (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F) (mi + 0xc4#64)
      (ctx ∗ allocTrace m (ct0 ++ libcMallocImplSizeClassCtDelta pl n) ∗
        (∃ₛ rb', ⌜rb'.x19 = BitVec.ofNat 64 sc.val ∧ rb'.x20 = rb.x20 ∧
                  rb'.x21 = BitVec.ofNat 64 sc.val ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
                  rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧
                  rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
                  rb'.sp = rb.sp ∧ rb'.simd = rb.simd⌝ ∗ regsOwn rb') ∗ F) := by
  intro mi sc; let q := (n + 3) / 16; change rb.x19 = BitVec.ofNat 64 q at hx19
  have hq_hi : q ≤ 8190 := by dsimp [q]; omega
  have hn_lt : n < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
  have hsc_eq : sc.val = Pure.sizeToClassFromQ q := by dsimp only [sc]; rw [mallocngSizeClass_val hn_lt]; rfl
  have hls : ConditionHolds .LS rb.pstate = decide (q ≤ 9) := by
    rw [hps]; dsimp only [subPState]; have h9f : (0x9f#64 : BitVec 64).toNat = 159 := rfl
    simp only [AtomSep.conditionHolds_LS_sub, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 3 < 2 ^ 64), h9f]
    by_cases hq9 : q ≤ 9
    · have : n + 3 ≤ 159 := by dsimp [q] at hq9; omega
      simp [hq9, this]
    · have : ¬ (n + 3 ≤ 159) := by dsimp [q] at hq9; omega
      simp [hq9, this]
  by_cases hq9 : q ≤ 9
  · have hsc_q : sc.val = q := by rw [hsc_eq]; unfold Pure.sizeToClassFromQ; simp [hq9]
    refine cps_atom_condBr hcode hmode (off := 0x48) (by decide) (by rw [mi_bytes_len]; omega)
      (by decide +kernel) mi_align (dec_of_word 0x540003c9#32 (by decide +kernel) (by decode_rfl))
      (nextPc := mi + 0xc0#64) (rb' := rb) (taken := true)
      (by ct_eval; have hpc : pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x48#64 + 0x78#64 = mi + 0xc0#64 := by dsimp only [mi]; bv_omega
          simp only [hls, hq9, decide_true, ↓reduceIte, hpc])
      (by simp [condBrTaken?, hls, hq9]) (by decide) (by decide) ?_
    let rb49 : MachineRegs := { rb with x21 := BitVec.ofNat 64 q }
    refine cps_atom_pure hcode hmode (off := 0xc0) (by decide) (by rw [mi_bytes_len]; omega)
      (by decide +kernel) mi_align (dec_of_word 0x93407e75#32 (by decide +kernel) (by decode_rfl))
      (nextPc := mi + 0xc4#64) (rb' := rb49)
      (by ct_eval; simp only [rb49, hx19, evalBitfield_sxtw, bv64_sxtw_ofNat (n := q) (by omega), bv64_add_off_4]; rfl)
      (by decide) (by decide) (by decide) ?_
    refine cps_finish_trace (ct2 := ct0 ++ libcMallocImplSizeClassCtDelta pl n)
      (by have hq9' : (n + 3) / 16 ≤ 9 := hq9; unfold libcMallocImplSizeClassCtDelta; dsimp only [mi, q]
          simp only [hq9', ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (entails_exists_regs rb49 (by rw [hsc_q]; exact ⟨hx19, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))
  · have hlg := Pure.sizeToClassFromQ_large_bounds (q := q) (by omega) (by omega); dsimp only [] at hlg
    let w1 : BitVec 32 := BitVec.ofNat 32 (q + 1); let dbIdx := Pure.sizeClassDebruijnIdx w1
    let k := (Pure.debruijn32Bytes.getD dbIdx 0#8).toNat; let c1 := (k - 1) * 4
    let c2 := if Pure.sizeClassUnits (c1 + 1) < q + 1 then c1 + 2 else c1
    let brB8 := decide (q + 1 ≤ Pure.sizeClassUnits c2)
    have hdb_lt : dbIdx < 32 := hlg.1; have hk_ge3 : 3 ≤ k := hlg.2.1
    have hc1_lt : c1 + 2 < 48 := by dsimp only [c1, k, dbIdx, w1]; exact Nat.lt_of_succ_lt hlg.2.2.2.1
    have hc2_lt : c2 < 48 := by dsimp [c2]; split <;> omega
    have hsc_fin : (if brB8 then c2 else c2 + 1) = sc.val := by
      rw [hsc_eq]; unfold Pure.sizeToClassFromQ; simp only [hq9, ↓reduceIte]
      change (if brB8 then c2 else c2 + 1) = if Pure.sizeClassUnits c2 < q + 1 then c2 + 1 else c2
      dsimp only [brB8]; by_cases hlt : Pure.sizeClassUnits c2 < q + 1
      · simp [hlt, Nat.not_le.mpr hlt]
      · simp [hlt, Nat.le_of_not_lt hlt]
    refine cps_atom_condBr hcode hmode (off := 0x48) (by decide) (by rw [mi_bytes_len]; omega)
      (by decide +kernel) mi_align (dec_of_word 0x540003c9#32 (by decide +kernel) (by decode_rfl))
      (nextPc := mi + 0x4c#64) (rb' := rb) (taken := false)
      (by ct_eval; simp only [hls, hq9, decide_false, Bool.false_eq_true, ↓reduceIte, bv64_add_off_4]; rfl)
      (by simp [condBrTaken?, hls, hq9]) (by decide) (by decide) ?_
    refine (libcMallocImpl_sc_part1_m_ok hcode hmode hq_hi hdb_lt hx19).bind ?_
    let rb35 : MachineRegs :=
      { rb with
        x0 := BitVec.ofNat 64 dbIdx, x1 := BitVec.ofNat 64 (q + 1),
        x2 := pl.atomAddr malloc_size_classesAtom.id, x3 := pl.atomAddr debruijn32_4681Atom.id,
        x4 := 0x076be629#64, x5 := (smW5 q).zeroExtend 64 }
    refine (libcMallocImpl_sc_part2_m_ok hcode hro_sc hro_deb hmode
      (u := q) (dbIdx := dbIdx) (c1 := c1) (c2 := c2) (sc := sc) (brB8 := brB8) (rb := rb) (rb35 := rb35)
      hq_hi hdb_lt (by omega) rfl hc1_lt rfl hc2_lt rfl hsc_fin
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).conseq Entails.rfl ?_
    have htr :
        ((ct0 ++ [.pc (mi + 0x48#64), .branch false]) ++ pcRangeEffects mi 0x4c 16) ++
          ([.pc (mi + 0x8c#64), .memRead (pl.atomAddr debruijn32_4681Atom.id + BitVec.ofNat 64 dbIdx) 1] ++
           pcRangeEffects mi 0x90 4 ++
           [.pc (mi + 0xa0#64), .memRead (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * (c1 + 1))) 2] ++
           pcRangeEffects mi 0xa4 3 ++
           [.pc (mi + 0xb0#64), .memRead (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * c2)) 2, .pc (mi + 0xb4#64)] ++
           if brB8 then [.pc (mi + 0xb8#64), .branch true]
           else [.pc (mi + 0xb8#64), .branch false, .pc (mi + 0xbc#64), .pc (mi + 0xc0#64)]) =
        ct0 ++ libcMallocImplSizeClassCtDelta pl n := by
      have hq9' : ¬ (n + 3) / 16 ≤ 9 := hq9
      unfold libcMallocImplSizeClassCtDelta; dsimp only [brB8, c2, c1, k, dbIdx, w1, q, mi]; simp only [hq9', ↓reduceIte]
      by_cases hle : (n + 3) / 16 + 1 ≤ Pure.sizeClassUnits
          (if Pure.sizeClassUnits (((Pure.debruijn32Bytes.getD (Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 ((n + 3) / 16 + 1))) 0#8).toNat - 1) * 4 + 1) < (n + 3) / 16 + 1
           then ((Pure.debruijn32Bytes.getD (Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 ((n + 3) / 16 + 1))) 0#8).toNat - 1) * 4 + 2
           else ((Pure.debruijn32Bytes.getD (Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 ((n + 3) / 16 + 1))) 0#8).toNat - 1) * 4)
      · simp only [hle, decide_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
    rw [htr]; exact Entails.rfl

/-! ## 3. `alloc_slot` Pre-Excl (`alloc_slot + 0x000 .. +0x1cc`) -/

private theorem allocSlot_preExcl_part2a_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64} {sc : Fin 48} {dq : Dfrac}
    {rbM : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hmode : ctx ⊢ allocModeCtx m)
    (hMx0 : rbM.x0 = metaAddr) (hMx1 : rbM.x1 = BitVec.ofNat 64 sc.val + 0xa#64)
    (hMx3 : rbM.x3 = pl.atomAddr malloc_contextAtom.id) :
    let a := pl.atomAddr alloc_slotAtom.id
    let activeAddr := pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x50 + 8 * sc.val)
    let part2aDelta : List Effect :=
      [.pc (a + 0xa0#64), .pc (a + 0xa4#64), .memWrite activeAddr 8,
       .pc (a + 0xa8#64), .memRead (metaAddr + 0x20#64) 1,
       .pc (a + 0xac#64), .pc (a + 0xb0#64), .memRead (metaAddr + 0x1c#64) 4] ++
      pcRangeEffects a 0xb4 4 ++
      [.pc (a + 0xc4#64), .branch false, .pc (a + 0xc8#64), .memRead (metaAddr + 0x10#64) 8,
       .pc (a + 0xcc#64), .pc (a + 0xd0#64), .memRead (group + 0x08#64) 1] ++
      pcRangeEffects a 0xd4 5 ++ [.pc (a + 0xe8#64), .branch true]
    ReachesEffAt onExit (a + 0xa0#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbM ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ F)
      (a + 0x108#64)
      (ctx ∗ allocTrace m (ct0 ++ part2aDelta) ∗
        regsOwn { rbM with x0 := 3#64, x1 := 1#64, x2 := metaAddr, x3 := 1#64, x4 := 6#64, x5 := group, pstate := logicalPState 2#32 } ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ F) := by
  intro a activeAddr part2aDelta
  have hact_ea := ctxActive_addr_eq (pl.atomAddr malloc_contextAtom.id) sc
  let rb41 : MachineRegs := { rbM with x2 := metaAddr }
  refine cps_atom_pure hcode hmode (off := 0xa0) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xaa0003e2#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0xa4#64) (rb' := rb41) (by ct_eval; simp only [rb41, hMx0, BitVec.zero_or, bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  refine cps_atom_write_same_focus hcode hmode (off := 0xa4) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xf8217860#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := activeAddr) (bs := leBytes64 metaAddr) (nextPc := a + 0xa8#64) (rb' := rb41)
    (by ct_eval; simp only [rb41, hMx0, hMx1, hMx3, hact_ea, activeAddr, bv64_add_off_4]; rfl)
    (effs := [.memWrite activeAddr 8]) (by ct_eval; simp only [rb41, hMx1, hMx3, hact_ea, activeAddr])
    (focus_globals_active pl metaAddr sc dq).left ?_
  let fl0 : BitVec 8 := (allocMetaFlags sc).truncate 8
  let rb43 : MachineRegs := { rbM with x1 := fl0.zeroExtend 64, x2 := metaAddr }
  refine cps_atom_read_focus hcode hmode (off := 0xa8) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x39408041#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := metaAddr + 0x20#64) (width := 1) (by ct_eval; rfl) (bs := [fl0]) rfl
    (nextPc := a + 0xac#64) (rb' := rb43) (by ct_eval; simp only [rb43, rb41, decodeMem_u8, bv8_zext64_tr32_zext64, bv64_add_off_4]; rfl)
    (effs := [.memRead (metaAddr + 0x20#64) 1]) (by ct_eval; rfl) (by decide)
    (focus_meta_flags0 arenaBase metaAddr group sc 6#32).left.right ?_
  let rb44 : MachineRegs := { rbM with x0 := 2#64, x1 := fl0.zeroExtend 64, x2 := metaAddr }
  refine cps_atom_pure hcode hmode (off := 0xac) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x52800040#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0xb0#64) (rb' := rb44) (by ct_eval; simp only [rb44, rb43, bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  let rb45 : MachineRegs := { rbM with x0 := 2#64, x1 := fl0.zeroExtend 64, x2 := metaAddr, x4 := 6#64 }
  refine cps_atom_read_focus hcode hmode (off := 0xb0) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xb9401c44#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := metaAddr + 0x1c#64) (width := 4) (by ct_eval; rfl) (bs := leBytes32 6#32) (by decide)
    (nextPc := a + 0xb4#64) (rb' := rb45) (by ct_eval; simp only [rb45, rb44, decodeMem_u32, bv64_add_off_4]; rfl)
    (effs := [.memRead (metaAddr + 0x1c#64) 4]) (by ct_eval; rfl) (by decide)
    (focus_meta_freed arenaBase metaAddr group sc 6#32).left.right ?_
  let rb46 : MachineRegs := { rbM with x0 := 2#64, x1 := fl0.zeroExtend 64, x2 := metaAddr, x3 := 2#64, x4 := 6#64 }
  refine cps_atom_pure hcode hmode (off := 0xb4) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xd3401023#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0xb8#64) (rb' := rb46)
    (by ct_eval; simp only [rb46, rb45, fl0, evalBitfield_ubfx64_0_5, allocMetaFlags_lo8_and1f sc, bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  let rb49 : MachineRegs := { rbM with x0 := 7#64, x1 := fl0.zeroExtend 64, x2 := metaAddr, x3 := 2#64, x4 := 6#64, pstate := subPState 6#32 7#32 }
  refine cps_atom_pureSeq hcode hmode (off := 0xb8) (n := 3) as_align
    (decodeAtomPureRun_of_words [0x1ac32000#32, 0x51000400#32, 0x6b00009f#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb49) (by
      ct_eval; simp only [rb49, rb46, bv32_tr_zext64,
        show shift32 (BitVec.truncate 32 2#64) .LSL (BitVec.truncate 32 2#64).toNat - BitVec.truncate 32 (BitVec.zeroExtend 64 1#12) = 7#32 by decide +kernel,
        show BitVec.zeroExtend 64 7#32 = 7#64 from rfl, show BitVec.truncate 32 6#64 = 6#32 from rfl]; rfl) ?_
  refine cps_atom_condBr hcode hmode (off := 0xc4) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x54000380#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0xc8#64) (rb' := rb49) (taken := false)
    (by ct_eval; simp only [rb49, show ConditionHolds .EQ (subPState 6#32 7#32) = false by decide, Bool.false_eq_true, ↓reduceIte, bv64_add_off_4]; rfl)
    (by simp [condBrTaken?, rb49, subPState, ConditionHolds, AddWithCarry]) (by decide) (by decide) ?_
  let rb51 : MachineRegs := { rbM with x0 := 7#64, x1 := fl0.zeroExtend 64, x2 := metaAddr, x3 := 2#64, x4 := 6#64, x5 := group, pstate := subPState 6#32 7#32 }
  refine cps_atom_read_focus hcode hmode (off := 0xc8) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xf9400845#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := metaAddr + 0x10#64) (width := 8) (by ct_eval; rfl) (bs := leBytes64 group) (by simp [leBytes64])
    (nextPc := a + 0xcc#64) (rb' := rb51) (by ct_eval; simp only [rb51, rb49, decodeMem_u64, bv64_add_off_4]; rfl)
    (effs := [.memRead (metaAddr + 0x10#64) 8]) (by ct_eval; rfl) (by decide)
    (focus_meta_mem arenaBase metaAddr group sc 6#32).left.right ?_
  let rb52 : MachineRegs := { rbM with x0 := 2#64, x1 := fl0.zeroExtend 64, x2 := metaAddr, x3 := 2#64, x4 := 6#64, x5 := group, pstate := subPState 6#32 7#32 }
  refine cps_atom_pure hcode hmode (off := 0xcc) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x52800040#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0xd0#64) (rb' := rb52) (by ct_eval; simp only [rb52, rb51, bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  let rb53 : MachineRegs := { rbM with x0 := 2#64, x1 := 1#64, x2 := metaAddr, x3 := 2#64, x4 := 6#64, x5 := group, pstate := subPState 6#32 7#32 }
  refine cps_atom_read_focus hcode hmode (off := 0xd0) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x394020a1#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := group + 8#64) (width := 1) (by ct_eval; rfl) (bs := [1#8]) rfl
    (nextPc := a + 0xd4#64) (rb' := rb53) (by ct_eval; simp only [rb53, rb52, bv64_add_off_4]; rfl)
    (effs := [.memRead (group + 8#64) 1]) (by ct_eval; rfl) (by decide)
    (focus_meta_groupActive arenaBase metaAddr group sc 6#32).left.right ?_
  let rb55 : MachineRegs := { rbM with x0 := 2#64, x1 := 1#64, x2 := metaAddr, x3 := 1#64, x4 := 6#64, x5 := group, pstate := subPState 6#32 7#32 }
  refine cps_atom_pureSeq hcode hmode (off := 0xd4) (n := 2) as_align
    (decodeAtomPureRun_of_words [0x12001023#32, 0xd3401021#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb55) (by
      ct_eval; simp only [rb55, rb53, evalBitfield_ubfx64_0_5,
        show (1#64 &&& 31#64 : BitVec 64) = 1#64 by decide +kernel,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&& 133143986207#64)) = 1#64 by decide +kernel]; rfl) ?_
  let rb58 : MachineRegs := { rbM with x0 := 3#64, x1 := 1#64, x2 := metaAddr, x3 := 1#64, x4 := 6#64, x5 := group, pstate := logicalPState 2#32 }
  refine cps_atom_pureSeq hcode hmode (off := 0xdc) (n := 3) as_align
    (decodeAtomPureRun_of_words [0x1ac12000#32, 0x51000400#32, 0x6a04001f#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb58) (by
      ct_eval; simp only [rb58, rb55, bv32_tr_zext64,
        show shift32 (BitVec.truncate 32 2#64) .LSL (BitVec.truncate 32 1#64).toNat - BitVec.truncate 32 (BitVec.zeroExtend 64 1#12) = 3#32 by decide +kernel,
        show BitVec.zeroExtend 64 3#32 = 3#64 from rfl]; rfl) ?_
  refine cps_atom_condBr hcode hmode (off := 0xe8) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x54000101#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0x108#64) (rb' := rb58) (taken := true)
    (by ct_eval; have hpc : pl.atomAddr alloc_slotAtom.id + 0xe8#64 + 0x20#64 = a + 0x108#64 := by dsimp only [a]; bv_omega
        simp only [rb58, logicalPState, ConditionHolds, hpc, show (!2#32 == 0#32) = true by decide, ↓reduceIte])
    (by simp [condBrTaken?, rb58, logicalPState, ConditionHolds]) (by decide) (by decide) ?_
  refine cps_finish_trace (ct2 := ct0 ++ part2aDelta)
    (by dsimp only [part2aDelta, activeAddr, a]; simp only [pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append])
    Entails.rfl

private theorem allocSlot_preExcl_part2b_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64} {sc : Fin 48} {dq : Dfrac}
    {rb0 rbM : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hmode : ctx ⊢ allocModeCtx m)
    (hMx22 : rbM.x22 = pageOf (pl.atomAddr malloc_contextAtom.id))
    (hMsp : rbM.sp = rb0.sp - 0xb0#64) (hMsimd : rbM.simd = rb0.simd) :
    let a := pl.atomAddr alloc_slotAtom.id
    let part2bDelta : List Effect :=
      [.pc (a + 0x108#64), .memRead (metaAddr + 0x18#64) 4,
       .pc (a + 0x10c#64), .branch false, .pc (a + 0x110#64), .memRead (metaAddr + 0x10#64) 8] ++
      pcRangeEffects a 0x114 2 ++ [.pc (a + 0x11c#64), .memRead (group + 0x08#64) 1] ++
      pcRangeEffects a 0x120 5 ++ [.pc (a + 0x1c4#64), .memRead (metaAddr + 0x1c#64) 4, .pc (a + 0x1c8#64)]
    ReachesEffAt onExit (a + 0x108#64)
      (ctx ∗ allocTrace m ct0 ∗
        regsOwn { rbM with x0 := 3#64, x1 := 1#64, x2 := metaAddr, x3 := 1#64, x4 := 6#64, x5 := group, pstate := logicalPState 2#32 } ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ F)
      (a + 0x1cc#64)
      (ctx ∗ allocTrace m (ct0 ++ part2bDelta) ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗
        (∃ₛ rbExcl, ⌜AllocMallocExclRegs pl rb0 rbExcl metaAddr⌝ ∗ regsOwn rbExcl) ∗ F) := by
  intro a part2bDelta
  let rb67 : MachineRegs := { rbM with x0 := 0#64, x1 := 1#64, x2 := metaAddr, x3 := 1#64, x4 := 6#64, x5 := group, pstate := logicalPState 2#32 }
  refine cps_atom_read_focus hcode hmode (off := 0x108) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xb9401840#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := metaAddr + 0x18#64) (width := 4) (by ct_eval) (bs := leBytes32 0#32) (by decide)
    (nextPc := a + 0x10c#64) (rb' := rb67) (by ct_eval; simp only [rb67, decodeMem_u32, bv64_add_off_4]; rfl)
    (effs := [.memRead (metaAddr + 0x18#64) 4]) (by ct_eval) (by decide)
    (focus_meta_avail arenaBase metaAddr group sc 6#32).left.right ?_
  refine cps_atom_condBr hcode hmode (off := 0x10c) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x350020e0#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0x110#64) (rb' := rb67) (taken := false)
    (by ct_eval; simp only [rb67, bv64_add_off_4]; rfl)
    (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, eff_readGpr_0, rb67])
    (by decide) (by decide) ?_
  let rb69 : MachineRegs := { rbM with x0 := group, x1 := 1#64, x2 := metaAddr, x3 := 1#64, x4 := 6#64, x5 := group, pstate := logicalPState 2#32 }
  refine cps_atom_read_focus hcode hmode (off := 0x110) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xf9400840#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := metaAddr + 0x10#64) (width := 8) (by ct_eval; rfl) (bs := leBytes64 group) (by simp [leBytes64])
    (nextPc := a + 0x114#64) (rb' := rb69) (by ct_eval; simp only [rb69, rb67, decodeMem_u64, bv64_add_off_4]; rfl)
    (effs := [.memRead (metaAddr + 0x10#64) 8]) (by ct_eval; rfl) (by decide)
    (focus_meta_mem arenaBase metaAddr group sc 6#32).left.right ?_
  let rb71 : MachineRegs := { rbM with x0 := group, x1 := 1#64, x2 := metaAddr, x3 := 2#64, x4 := 6#64, x5 := metaAddr + 0x1c#64, pstate := logicalPState 2#32 }
  refine cps_atom_pureSeq hcode hmode (off := 0x114) (n := 2) as_align
    (decodeAtomPureRun_of_words [0x52800043#32, 0x91007045#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb71) (by ct_eval; simp only [rb71, rb69, show BitVec.zeroExtend 64 28#12 = 0x1c#64 from rfl]; rfl) ?_
  let rb72 : MachineRegs := { rbM with x0 := 1#64, x1 := 1#64, x2 := metaAddr, x3 := 2#64, x4 := 6#64, x5 := metaAddr + 0x1c#64, pstate := logicalPState 2#32 }
  refine cps_atom_read_focus hcode hmode (off := 0x11c) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x39402000#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := group + 8#64) (width := 1) (by ct_eval; rfl) (bs := [1#8]) rfl
    (nextPc := a + 0x120#64) (rb' := rb72) (by ct_eval; simp only [rb72, rb71, bv64_add_off_4]; rfl)
    (effs := [.memRead (group + 8#64) 1]) (by ct_eval; rfl) (by decide)
    (focus_meta_groupActive arenaBase metaAddr group sc 6#32).left.right ?_
  refine cps_atom_pure hcode hmode (off := 0x120) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xd3401000#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0x124#64) (rb' := rb72)
    (by ct_eval; simp only [rb72, evalBitfield_ubfx64_0_5, bv64_add_off_4, show (1#64 &&& 31#64 : BitVec 64) = 1#64 by decide +kernel]; rfl)
    (by decide) (by decide) (by decide) ?_
  let rb74 : MachineRegs := { rbM with x0 := 1#64, x1 := 1#64, x2 := metaAddr, x3 := 4#64, x4 := 6#64, x5 := metaAddr + 0x1c#64, pstate := logicalPState 2#32 }
  refine cps_atom_pure hcode hmode (off := 0x124) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x1ac02063#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0x128#64) (rb' := rb74)
    (by ct_eval; simp only [rb74, rb72, bv64_add_off_4, bv32_tr_zext64,
        show shift32 (BitVec.truncate 32 2#64) .LSL (BitVec.truncate 32 1#64).toNat = 4#32 by decide +kernel]; rfl)
    (by decide) (by decide) (by decide) ?_
  let rb76 : MachineRegs := { rbM with x0 := 3#64, x1 := 1#64, x2 := metaAddr, x3 := 0xfffffffc#64, x4 := 6#64, x5 := metaAddr + 0x1c#64, pstate := logicalPState 2#32 }
  refine cps_atom_pureSeq hcode hmode (off := 0x128) (n := 2) as_align
    (decodeAtomPureRun_of_words [0x51000460#32, 0x4b0303e3#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb76) (by
      ct_eval; simp only [rb76, rb74, bv32_tr_zext64,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 4#64 - BitVec.truncate 32 (BitVec.zeroExtend 64 1#12)) = 3#64 by decide +kernel,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 4#64) = 0xfffffffc#64 by decide +kernel]; rfl) ?_
  refine cps_atom_pure hcode hmode (off := 0x130) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x14000025#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0x1c4#64) (rb' := rb76)
    (by ct_eval; have hpc : pl.atomAddr alloc_slotAtom.id + 0x130#64 + 0x94#64 = a + 0x1c4#64 := by dsimp only [a]; bv_omega
        rw [hpc]) (by decide) (by decide) (by decide) ?_
  let rb114 : MachineRegs := { rbM with x0 := 3#64, x1 := 6#64, x2 := metaAddr, x3 := 0xfffffffc#64, x4 := 6#64, x5 := metaAddr + 0x1c#64, pstate := logicalPState 2#32 }
  refine cps_atom_read_focus hcode hmode (off := 0x1c4) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xb9401c41#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := metaAddr + 0x1c#64) (width := 4) (by ct_eval; rfl) (bs := leBytes32 6#32) (by decide)
    (nextPc := a + 0x1c8#64) (rb' := rb114) (by ct_eval; simp only [rb114, rb76, decodeMem_u32, bv64_add_off_4]; rfl)
    (effs := [.memRead (metaAddr + 0x1c#64) 4]) (by ct_eval; rfl) (by decide)
    (focus_meta_freed arenaBase metaAddr group sc 6#32).left.right ?_
  let rb115 : MachineRegs := { rbM with x0 := 3#64, x1 := 6#64, x2 := metaAddr, x3 := 0xfffffffc#64, x4 := 4#64, x5 := metaAddr + 0x1c#64, pstate := logicalPState 2#32 }
  refine cps_atom_pure hcode hmode (off := 0x1c8) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x0a030024#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0x1cc#64) (rb' := rb115)
    (by ct_eval; simp only [rb115, rb114, bv64_add_off_4, bv32_tr_zext64,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 6#64) &&&
          BitVec.zeroExtend 64 (BitVec.truncate 32 0xfffffffc#64))) = 4#64 by decide +kernel]; rfl)
    (by decide) (by decide) (by decide) ?_
  refine cps_finish_trace (ct2 := ct0 ++ part2bDelta)
    (by dsimp only [part2bDelta, a]; simp only [pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]) ?_
  have hexcl : AllocMallocExclRegs pl rb0 rb115 metaAddr := ⟨rfl, rfl, rfl, rfl, rfl, hMx22, hMsp, hMsimd⟩
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_left _ (entails_exists_regs rb115 hexcl))))))
  sep_perm

private theorem allocSlot_preExcl_part2_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64} {sc : Fin 48} {dq : Dfrac}
    {rb0 rbM : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hmode : ctx ⊢ allocModeCtx m)
    (hMx0 : rbM.x0 = metaAddr) (hMx1 : rbM.x1 = BitVec.ofNat 64 sc.val + 0xa#64)
    (hMx3 : rbM.x3 = pl.atomAddr malloc_contextAtom.id)
    (hMx22 : rbM.x22 = pageOf (pl.atomAddr malloc_contextAtom.id))
    (hMsp : rbM.sp = rb0.sp - 0xb0#64) (hMsimd : rbM.simd = rb0.simd) :
    let a := pl.atomAddr alloc_slotAtom.id
    let activeAddr := pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x50 + 8 * sc.val)
    let part2Delta : List Effect :=
      [.pc (a + 0xa0#64), .pc (a + 0xa4#64), .memWrite activeAddr 8,
       .pc (a + 0xa8#64), .memRead (metaAddr + 0x20#64) 1,
       .pc (a + 0xac#64), .pc (a + 0xb0#64), .memRead (metaAddr + 0x1c#64) 4] ++
      pcRangeEffects a 0xb4 4 ++
      [.pc (a + 0xc4#64), .branch false, .pc (a + 0xc8#64), .memRead (metaAddr + 0x10#64) 8,
       .pc (a + 0xcc#64), .pc (a + 0xd0#64), .memRead (group + 0x08#64) 1] ++
      pcRangeEffects a 0xd4 5 ++
      [.pc (a + 0xe8#64), .branch true, .pc (a + 0x108#64), .memRead (metaAddr + 0x18#64) 4,
       .pc (a + 0x10c#64), .branch false, .pc (a + 0x110#64), .memRead (metaAddr + 0x10#64) 8] ++
      pcRangeEffects a 0x114 2 ++ [.pc (a + 0x11c#64), .memRead (group + 0x08#64) 1] ++
      pcRangeEffects a 0x120 5 ++ [.pc (a + 0x1c4#64), .memRead (metaAddr + 0x1c#64) 4, .pc (a + 0x1c8#64)]
    ReachesEffAt onExit (a + 0xa0#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbM ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ F)
      (a + 0x1cc#64)
      (ctx ∗ allocTrace m (ct0 ++ part2Delta) ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗
        (∃ₛ rbExcl, ⌜AllocMallocExclRegs pl rb0 rbExcl metaAddr⌝ ∗ regsOwn rbExcl) ∗ F) := by
  intro a activeAddr part2Delta
  refine (allocSlot_preExcl_part2a_m_ok hcode hmode hMx0 hMx1 hMx3).bind ?_
  refine (allocSlot_preExcl_part2b_m_ok hcode hmode hMx22 hMsp hMsimd).conseq Entails.rfl ?_
  rw [show ((ct0 ++ _) ++ _) = ct0 ++ part2Delta by
    dsimp only [part2Delta, activeAddr, a]; simp only [List.append_assoc, List.cons_append, List.nil_append]]
  exact Entails.rfl

/-- Mode-polymorphic symbolic proof of `alloc_slot` entry (`+0x000`) up to the LL/SC loop entry
    (`+0x1cc`) over abstract `LinkPlacement`, establishing the 96-byte `alloc_slot` saved stack
    frame and `AllocMallocExclRegs`. -/
public theorem allocSlot_preExcl_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64} {sc : Fin 48} {dq : Dfrac}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hmode : ctx ⊢ allocModeCtx m)
    (hmeta_nz : metaAddr ≠ 0#64) (hsp : rb0.sp.toNat % 16 = 0)
    (hx0 : rbIn.x0 = BitVec.ofNat 64 sc.val) (hsp_in : rbIn.sp = rb0.sp - 0x50#64) (hsimd_in : rbIn.simd = rb0.simd) :
    let a := pl.atomAddr alloc_slotAtom.id
    let sp2 := rb0.sp - 0xb0#64
    ReachesEffAt onExit a
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗ ptsToAny sp2 0x60 ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ F)
      (a + 0x1cc#64)
      (ctx ∗ allocTrace m (ct0 ++ allocSlotPreExclCtDelta pl metaAddr group sc sp2) ∗
        (ptsTo sp2 .full (leBytes64 rbIn.x29 ++ leBytes64 rbIn.x30) ∗
         ptsTo (sp2 + 0x10#64) .full (leBytes64 rbIn.x19 ++ leBytes64 rbIn.x20) ∗
         ptsTo (sp2 + 0x20#64) .full (leBytes64 rbIn.x21 ++ leBytes64 rbIn.x22) ∗
         ptsTo (sp2 + 0x30#64) .full (leBytes64 rbIn.x23 ++ leBytes64 rbIn.x24) ∗
         ptsTo (sp2 + 0x40#64) .full (leBytes64 rbIn.x25 ++ leBytes64 rbIn.x26) ∗
         ptsTo (sp2 + 0x50#64) .full (leBytes64 rbIn.x27 ++ leBytes64 rbIn.x28)) ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗
        (∃ₛ rbExcl, ⌜AllocMallocExclRegs pl rb0 rbExcl metaAddr⌝ ∗ regsOwn rbExcl) ∗ F) := by
  intro a sp2
  have hsp1_al : rbIn.sp.toNat % 16 = 0 := by rw [hsp_in]; exact mod16_sub_aligned hsp (by decide)
  have hsp2_al : sp2.toNat % 16 = 0 := mod16_sub_aligned hsp (by decide)
  have hsp1_sub60 : rbIn.sp + 0xffffffffffffffa0#64 = sp2 := by rw [hsp_in]; dsimp only [sp2]; bv_omega
  have hact_ea := ctxActive_addr_eq (pl.atomAddr malloc_contextAtom.id) sc
  let activeAddr := pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x50 + 8 * sc.val)
  have h0eq : a = a + BitVec.ofNat 64 0 := by simp
  suffices h : ReachesEffAt onExit (a + BitVec.ofNat 64 0) _ (a + 0x1cc#64) _ by rw [← h0eq] at h; exact h
  refine ReachesEffAt.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (ptsToAny_split_96_allocOrder sp2))))) ?_ Entails.rfl
  refine ReachesEffAt.conseq (by sep_perm :
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        (ptsToAny sp2 16 ∗ ptsToAny (sp2 + 0x30#64) 16 ∗ ptsToAny (sp2 + 0x20#64) 16 ∗
         ptsToAny (sp2 + 0x40#64) 16 ∗ ptsToAny (sp2 + 0x10#64) 16 ∗ ptsToAny (sp2 + 0x50#64) 16) ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ F) ⊢
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗ emp ∗ ptsToAny sp2 16 ∗
        ptsToAny (sp2 + 0x30#64) 16 ∗ ptsToAny (sp2 + 0x20#64) 16 ∗ ptsToAny (sp2 + 0x40#64) 16 ∗
        ptsToAny (sp2 + 0x10#64) 16 ∗ ptsToAny (sp2 + 0x50#64) 16 ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ F)) ?_ Entails.rfl
  -- +0x00: stp x29, x30, [sp, #-0x60]!
  refine cps_atom_stp_head_pre hcode hmode (off := 0x0) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xa9ba7bfd#32 (by decide +kernel) (by decode_rfl))
    hsp1_al hsp1_sub60 (v1 := rbIn.x29) (v2 := rbIn.x30) rfl rfl ?_
  -- +0x04: mov x29, sp
  let rb2 : MachineRegs := { rbIn with x29 := sp2, sp := sp2 }
  refine cps_atom_pure hcode hmode (off := 0x4) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x910003fd#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0x8#64) (rb' := rb2)
    (by ct_eval; simp only [rb2, show sp2 + BitVec.zeroExtend 64 0#12 = sp2 by bv_omega, bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  -- +0x08: stp x23, x24, [sp, #0x30]
  refine cps_atom_stp_head_off hcode hmode (off := 0x8) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xa90363f7#32 (by decide +kernel) (by decode_rfl))
    hsp2_al (ea := sp2 + 0x30#64) rfl (v1 := rbIn.x23) (v2 := rbIn.x24) rfl rfl ?_
  -- +0x0c: sxtw x23, w0
  let rb4 : MachineRegs := { rb2 with x23 := BitVec.ofNat 64 sc.val }
  refine cps_atom_pure hcode hmode (off := 0xc) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x93407c17#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0x10#64) (rb' := rb4)
    (by ct_eval; simp only [rb4, rb2, hx0, evalBitfield_sxtw, bv64_sxtw_ofNat (n := sc.val) (by omega), bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  -- +0x10: stp x21, x22, [sp, #0x20]
  refine cps_atom_stp_head_off hcode hmode (off := 0x10) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xa9025bf5#32 (by decide +kernel) (by decode_rfl))
    hsp2_al (ea := sp2 + 0x20#64) rfl (v1 := rbIn.x21) (v2 := rbIn.x22) rfl rfl ?_
  -- +0x14: adrp x22, malloc_context; +0x18: add x3, x22, :lo12:malloc_context
  refine cps_atom_single_adrp hcode hmode (off := 0x14) rfl (by decide) (by decide +kernel) (by decide +kernel) as_align ?_
  have hreg_x22 : Reg.fromZRBits (BitVec.extractLsb' 0 5 (word32OfBytesLE alloc_slotAtom.bytes 0x14)) = .x22 := by decide +kernel
  have hres_ctx : pl.resolveTarget (.atom malloc_contextAtomId 0) 0 = pl.atomAddr malloc_contextAtom.id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, malloc_contextAtom]
  rw [hreg_x22, hres_ctx]
  let rb6 : MachineRegs := { rb4 with x22 := pageOf (pl.atomAddr malloc_contextAtom.id) }
  have hrb4_22 : rb4.writeReg64 .x22 (pageOf (pl.atomAddr malloc_contextAtom.id)) = rb6 := by dsimp only [rb6]; eff_eval_gpr
  rw [hrb4_22]
  refine cps_atom_single_addLo12 hcode hmode (off := 0x18) rfl (by decide) (by decide +kernel) (by decide +kernel) as_align ?_
  have hreg_x3d : Reg.fromSPBits (BitVec.extractLsb' 0 5 (word32OfBytesLE alloc_slotAtom.bytes 0x18)) = .x3 := by decide +kernel
  have hreg_x22n : Reg.fromSPBits (BitVec.extractLsb' 5 5 (word32OfBytesLE alloc_slotAtom.bytes 0x18)) = .x22 := by decide +kernel
  rw [hreg_x3d, hreg_x22n, hres_ctx]
  let rb7 : MachineRegs := { rb6 with x3 := pl.atomAddr malloc_contextAtom.id }
  have hrb6_3 : rb6.writeReg64 .x3 (rb6.readReg64 .x22 + lo12Of (pl.atomAddr malloc_contextAtom.id)) = rb7 := by
    eff_eval_gpr; simp only [rb6, rb7, pageOf_add_lo12Of]
  rw [hrb6_3]
  -- +0x1c: stp x25, x26, [sp, #0x40]
  refine cps_atom_stp_head_off hcode hmode (off := 0x1c) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xa9046bf9#32 (by decide +kernel) (by decode_rfl))
    hsp2_al (ea := sp2 + 0x40#64) rfl (v1 := rbIn.x25) (v2 := rbIn.x26) rfl rfl ?_
  -- +0x20..+0x28 (3 insns): mov x25, x1; add x1, x23, #0xa; mov x21, x23
  let rb11 : MachineRegs := { rb7 with x1 := BitVec.ofNat 64 sc.val + 0xa#64, x21 := BitVec.ofNat 64 sc.val, x25 := rbIn.x1 }
  refine cps_atom_pureSeq hcode hmode (off := 0x20) (n := 3) as_align
    (decodeAtomPureRun_of_words [0xaa0103f9#32, 0x91002ae1#32, 0xaa1703f5#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb11) (by ct_eval; simp only [rb11, rb7, rb6, rb4, rb2, BitVec.zero_or, show BitVec.zeroExtend 64 10#12 = 0xa#64 from rfl]) ?_
  -- +0x2c: ldr x2, [x3, x1, lsl #3]
  let rb12 : MachineRegs := { rb11 with x2 := metaAddr }
  refine cps_atom_read_focus hcode hmode (off := 0x2c) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xf8617862#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := activeAddr) (width := 8) (by ct_eval; simp only [rb11, rb7, hact_ea, activeAddr])
    (bs := leBytes64 metaAddr) (by simp [leBytes64]) (nextPc := a + 0x30#64) (rb' := rb12)
    (by ct_eval; simp only [rb12, decodeMem_u64, bv64_add_off_4]; rfl)
    (effs := [.memRead activeAddr 8]) (by ct_eval; simp only [rb11, rb7, hact_ea, activeAddr]) (by decide)
    (focus_globals_active pl metaAddr sc dq).left.right.right.right ?_
  -- +0x30: cbz x2, 0x278 (not taken)
  refine cps_atom_condBr hcode hmode (off := 0x30) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xb4001242#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0x34#64) (rb' := rb12) (taken := false)
    (by ct_eval; simp only [rb12, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hmeta_nz, bv64_add_off_4]; rfl)
    (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, eff_readGpr_2, rb12, hmeta_nz])
    (by decide) (by decide) ?_
  -- +0x34: ldr w0, [x2, #0x18] (avail_mask = 0)
  let rb14 : MachineRegs := { rb12 with x0 := 0#64 }
  refine cps_atom_read_focus hcode hmode (off := 0x34) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xb9401840#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := metaAddr + 0x18#64) (width := 4) (by ct_eval; rfl) (bs := leBytes32 0#32) (by decide)
    (nextPc := a + 0x38#64) (rb' := rb14) (by ct_eval; simp only [rb14, decodeMem_u32, bv64_add_off_4]; rfl)
    (effs := [.memRead (metaAddr + 0x18#64) 4]) (by ct_eval; rfl) (by decide)
    (focus_meta_avail arenaBase metaAddr group sc 6#32).left.right.right.right.right ?_
  -- +0x38: cbnz w0, 0x208 (not taken)
  refine cps_atom_condBr hcode hmode (off := 0x38) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x35000e80#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0x3c#64) (rb' := rb14) (taken := false)
    (by ct_eval; simp only [rb14, bv64_add_off_4]; rfl)
    (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, eff_readGpr_0, rb14])
    (by decide) (by decide) ?_
  -- +0x3c: stp x19, x20, [sp, #0x10]; +0x40: stp x27, x28, [sp, #0x50]
  refine cps_atom_stp_head_off hcode hmode (off := 0x3c) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xa90153f3#32 (by decide +kernel) (by decode_rfl))
    hsp2_al (ea := sp2 + 0x10#64) rfl (v1 := rbIn.x19) (v2 := rbIn.x20) rfl rfl ?_
  refine cps_atom_stp_head_off hcode hmode (off := 0x40) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xa90573fb#32 (by decide +kernel) (by decode_rfl))
    hsp2_al (ea := sp2 + 0x50#64) rfl (v1 := rbIn.x27) (v2 := rbIn.x28) rfl rfl ?_
  -- +0x44: ldr w4, [x2, #0x1c] (freed_mask = 6); +0x48: ldr x0, [x2, #8] (meta.next = metaAddr)
  let rb18 : MachineRegs := { rb14 with x4 := 6#64 }
  refine cps_atom_read_focus hcode hmode (off := 0x44) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xb9401c44#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := metaAddr + 0x1c#64) (width := 4) (by ct_eval; rfl) (bs := leBytes32 6#32) (by decide)
    (nextPc := a + 0x48#64) (rb' := rb18) (by ct_eval; simp only [rb18, decodeMem_u32, bv64_add_off_4]; rfl)
    (effs := [.memRead (metaAddr + 0x1c#64) 4]) (by ct_eval; rfl) (by decide)
    (focus_meta_freed arenaBase metaAddr group sc 6#32).left.right.right ?_
  let rb19 : MachineRegs := { rb18 with x0 := metaAddr }
  refine cps_atom_read_focus hcode hmode (off := 0x48) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0xf9400440#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := metaAddr + 8#64) (width := 8) (by ct_eval; rfl) (bs := leBytes64 metaAddr) (by simp [leBytes64])
    (nextPc := a + 0x4c#64) (rb' := rb19) (by ct_eval; simp only [rb19, decodeMem_u64, bv64_add_off_4]; rfl)
    (effs := [.memRead (metaAddr + 8#64) 8]) (by ct_eval; rfl) (by decide)
    (focus_meta_next arenaBase metaAddr group sc 6#32).left.right.right ?_
  -- +0x4c: cbnz w4, 0xa0 (taken!)
  refine cps_atom_condBr hcode hmode (off := 0x4c) (by decide) (by rw [as_bytes_len]; omega)
    (by decide +kernel) as_align (dec_of_word 0x350002a4#32 (by decide +kernel) (by decode_rfl))
    (nextPc := a + 0xa0#64) (rb' := rb19) (taken := true)
    (by ct_eval; have hpc : pl.atomAddr alloc_slotAtom.id + 0x4c#64 + 0x54#64 = a + 0xa0#64 := by dsimp only [a]; bv_omega
        simp only [rb19, rb18, show ((BitVec.zeroExtend 64 (BitVec.truncate 32 6#64) == 0#64) != true) = true by decide, ↓reduceIte, hpc])
    (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, eff_readGpr_4, rb19, rb18])
    (by decide) (by decide) ?_
  let asStack : SepProp :=
    ptsTo sp2 .full (leBytes64 rbIn.x29 ++ leBytes64 rbIn.x30) ∗
    ptsTo (sp2 + 0x10#64) .full (leBytes64 rbIn.x19 ++ leBytes64 rbIn.x20) ∗
    ptsTo (sp2 + 0x20#64) .full (leBytes64 rbIn.x21 ++ leBytes64 rbIn.x22) ∗
    ptsTo (sp2 + 0x30#64) .full (leBytes64 rbIn.x23 ++ leBytes64 rbIn.x24) ∗
    ptsTo (sp2 + 0x40#64) .full (leBytes64 rbIn.x25 ++ leBytes64 rbIn.x26) ∗
    ptsTo (sp2 + 0x50#64) .full (leBytes64 rbIn.x27 ++ leBytes64 rbIn.x28)
  refine (allocSlot_preExcl_part2_m_ok (F := asStack ∗ F)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group) (dq := dq)
    hcode hmode (rb0 := rb0) (rbM := rb19) rfl rfl rfl rfl rfl hsimd_in).conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (by dsimp only [asStack]; sep_perm))) ?_
  have htr :
      ((((((((((((((((((ct0 ++ [.pc (a + 0#64), .memWrite sp2 8, .memWrite (sp2 + 8#64) 8]) ++ [.pc (a + 4#64)]) ++
        [.pc (a + 8#64), .memWrite (sp2 + 0x30#64) 8, .memWrite (sp2 + 0x30#64 + 8#64) 8]) ++ [.pc (a + 0xc#64)]) ++
        [.pc (a + 0x10#64), .memWrite (sp2 + 0x20#64) 8, .memWrite (sp2 + 0x20#64 + 8#64) 8]) ++ [.pc (a + 0x14#64)]) ++
        [.pc (a + 0x18#64)]) ++ [.pc (a + 0x1c#64), .memWrite (sp2 + 0x40#64) 8, .memWrite (sp2 + 0x40#64 + 8#64) 8]) ++
        pcRangeEffects a 0x20 3) ++ [.pc (a + 0x2c#64), .memRead activeAddr 8]) ++ [.pc (a + 0x30#64), .branch false]) ++
        [.pc (a + 0x34#64), .memRead (metaAddr + 0x18#64) 4]) ++ [.pc (a + 0x38#64), .branch false]) ++
        [.pc (a + 0x3c#64), .memWrite (sp2 + 0x10#64) 8, .memWrite (sp2 + 0x10#64 + 8#64) 8]) ++
        [.pc (a + 0x40#64), .memWrite (sp2 + 0x50#64) 8, .memWrite (sp2 + 0x50#64 + 8#64) 8]) ++
        [.pc (a + 0x44#64), .memRead (metaAddr + 0x1c#64) 4]) ++
        [.pc (a + 0x48#64), .memRead (metaAddr + 8#64) 8]) ++ [.pc (a + 0x4c#64), .branch true]) ++
      ([.pc (a + 0xa0#64), .pc (a + 0xa4#64), .memWrite activeAddr 8, .pc (a + 0xa8#64), .memRead (metaAddr + 0x20#64) 1,
        .pc (a + 0xac#64), .pc (a + 0xb0#64), .memRead (metaAddr + 0x1c#64) 4] ++ pcRangeEffects a 0xb4 4 ++
       [.pc (a + 0xc4#64), .branch false, .pc (a + 0xc8#64), .memRead (metaAddr + 0x10#64) 8,
        .pc (a + 0xcc#64), .pc (a + 0xd0#64), .memRead (group + 0x08#64) 1] ++ pcRangeEffects a 0xd4 5 ++
       [.pc (a + 0xe8#64), .branch true, .pc (a + 0x108#64), .memRead (metaAddr + 0x18#64) 4,
        .pc (a + 0x10c#64), .branch false, .pc (a + 0x110#64), .memRead (metaAddr + 0x10#64) 8] ++
       pcRangeEffects a 0x114 2 ++ [.pc (a + 0x11c#64), .memRead (group + 0x08#64) 1] ++
       pcRangeEffects a 0x120 5 ++ [.pc (a + 0x1c4#64), .memRead (metaAddr + 0x1c#64) 4, .pc (a + 0x1c8#64)]) =
      ct0 ++ allocSlotPreExclCtDelta pl metaAddr group sc sp2 := by
    unfold allocSlotPreExclCtDelta; dsimp only [activeAddr, a]
    rw [show sp2 + 0x10#64 + 8#64 = sp2 + 0x18#64 by bv_omega,
        show sp2 + 0x20#64 + 8#64 = sp2 + 0x28#64 by bv_omega,
        show sp2 + 0x30#64 + 8#64 = sp2 + 0x38#64 by bv_omega,
        show sp2 + 0x40#64 + 8#64 = sp2 + 0x48#64 by bv_omega,
        show sp2 + 0x50#64 + 8#64 = sp2 + 0x58#64 by bv_omega, BitVec.add_zero]
    simp only [pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]
  rw [htr]; dsimp only [asStack]; sep_perm

/-! ## 4. `__libc_malloc_impl` & `malloc` Pre-Excl (`+0x000 .. alloc_slot + 0x1cc`) -/

/-- Mode-polymorphic symbolic proof from `__libc_malloc_impl + 0x000` through `size_to_class(n)`
    and `BL alloc_slot` up to `alloc_slot + 0x1cc`. -/
public theorem libcMallocImpl_preExcl_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac} {rb : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl)
    (hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hcode_as : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hro_sc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hro_deb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048)
    (hx0 : rb.x0 = BitVec.ofNat 64 n) (hsp : rb.sp.toNat % 16 = 0) (hcap : ctMallocStackNeed ≤ cap) :
    let sc := mallocngSizeClass n
    ReachesEffAt onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗ StackAny rb.sp cap ∗ F)
      (pl.atomAddr alloc_slotAtom.id + 0x1cc#64)
      (ctx ∗ allocTrace m (ct0 ++ libcMallocImplPreExclCtDelta pl metaAddr group n rb.sp) ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗
        AllocMallocExclStack pl rb.sp rb metaAddr n ∗
        StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗
        (∃ₛ rbExcl, ⌜AllocMallocExclRegs pl rb rbExcl metaAddr⌝ ∗ regsOwn rbExcl) ∗ F) := by
  intro sc
  let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  let sp1 := rb.sp - 0x50#64; let sp2 := rb.sp - 0xb0#64
  let activeAddr := pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x50 + 8 * sc.val)
  obtain ⟨EnvT, hEnvF, hEnvU⟩ := allocEnvOwn_split pl arenaBase metaAddr group sc off dq
  refine ReachesEffAt.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono hEnvF (sepConj_mono_left _ (stackAny_split_malloc hcap)))))) ?_ Entails.rfl
  refine ReachesEffAt.conseq (by sep_perm :
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗
        (⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
          allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ EnvT) ∗
        (StackAny sp2 (cap - ctMallocStackNeed) ∗ ptsToAny sp2 0x60 ∗ ptsToAny sp1 0x50) ∗ F) ⊢
      (⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
        (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsToAny sp1 0x50 ∗
          allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗
          ptsToAny sp2 0x60 ∗ StackAny sp2 (cap - ctMallocStackNeed) ∗ EnvT ∗ F))) ?_ Entails.rfl
  refine ReachesEffAt.pure_left fun hva => ?_
  have hmeta_nz : metaAddr ≠ 0#64 := hva.2.2.2.2.2.2.1
  have hsp1_al : sp1.toNat % 16 = 0 := mod16_sub_aligned hsp (by decide)
  have hsp_sub50 : rb.sp + 0xffffffffffffffb0#64 = sp1 := by dsimp only [sp1]; bv_omega
  have h0eq : mi = mi + BitVec.ofNat 64 0 := by simp
  let Tail : SepProp := ptsToAny sp2 0x60 ∗ StackAny sp2 (cap - ctMallocStackNeed) ∗ EnvT ∗ F
  refine ReachesEffAt.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (ptsToAny_split_80 sp1))))) ?_ Entails.rfl
  refine ReachesEffAt.conseq (by dsimp only [Tail]; sep_perm :
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗
        (ptsToAny sp1 16 ∗ ptsToAny (sp1 + 0x10#64) 16 ∗ ptsToAny (sp1 + 0x20#64) 16 ∗
         ptsToAny (sp1 + 0x30#64) 16 ∗ ptsToAny (sp1 + 0x40#64) 8 ∗ ptsToAny (sp1 + 0x48#64) 8) ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ Tail) ⊢
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ emp ∗ ptsToAny sp1 16 ∗ ptsToAny (sp1 + 0x10#64) 16 ∗
        ptsToAny (sp1 + 0x20#64) 16 ∗ ptsToAny (sp1 + 0x30#64) 16 ∗ ptsToAny (sp1 + 0x40#64) 8 ∗
        ptsToAny (sp1 + 0x48#64) 8 ∗ allocGlobalsOwn pl metaAddr sc dq ∗
        allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ Tail)) ?_ Entails.rfl
  change ReachesEffAt onExit mi _ _ _; rw [h0eq]
  -- +0x00: stp x29, x30, [sp, #-0x50]!
  refine cps_atom_stp_head_pre hcode_mi hmode (off := 0x0) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0xa9bb7bfd#32 (by decide +kernel) (by decode_rfl))
    hsp hsp_sub50 (v1 := rb.x29) (v2 := rb.x30) rfl rfl ?_
  -- +0x04..+0x10 (4 insns): mov x1, #-0x1002; movk x1, #0x7fff, lsl #48; mov x29, sp; cmp x0, x1
  let maxAlloc : BitVec 64 := 0x7fffffffffffeffe#64
  let rb5 : MachineRegs := { rb with x1 := maxAlloc, x29 := sp1, sp := sp1, pstate := subPState (BitVec.ofNat 64 n) maxAlloc }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x4) (n := 4) mi_align
    (decodeAtomPureRun_of_words [0x92820021#32, 0xf2efffe1#32, 0x910003fd#32, 0xeb01001f#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb5) (by
      ct_eval; simp only [rb5, hx0, show sp1 + BitVec.zeroExtend 64 0#12 = sp1 by bv_omega,
        show (~~~(BitVec.zeroExtend 64 4097#16 <<< 0) &&& ~~~(65535#64 <<< 48)) ||| (BitVec.zeroExtend 64 32767#16 <<< 48) = maxAlloc by decide]) ?_
  -- +0x14: b.hi 0x1c8 (not taken)
  have hhi5 : ConditionHolds .HI (subPState (BitVec.ofNat 64 n) maxAlloc) = false := by
    dsimp only [subPState]; have hmax : maxAlloc.toNat = 0x7fffffffffffeffe := rfl
    simp only [AtomSep.conditionHolds_HI_sub, BitVec.lt_def, hmax, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; simp; omega
  refine cps_atom_condBr hcode_mi hmode (off := 0x14) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x54000da8#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0x18#64) (rb' := rb5) (taken := false)
    (by ct_eval; simp only [rb5, hhi5, Bool.false_eq_true, ↓reduceIte, bv64_add_off_4]; rfl)
    (by simp [condBrTaken?, rb5, hhi5]) (by decide) (by decide) ?_
  -- +0x18: stp x19, x20, [sp, #0x10]
  refine cps_atom_stp_head_off hcode_mi hmode (off := 0x18) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0xa90153f3#32 (by decide +kernel) (by decode_rfl))
    hsp1_al (ea := sp1 + 0x10#64) rfl (v1 := rb.x19) (v2 := rb.x20) rfl rfl ?_
  -- +0x1c..+0x20 (2 insns): mov x20, x0; mov x0, #0xffeb
  let rb9 : MachineRegs := { rb5 with x0 := 0xffeb#64, x20 := BitVec.ofNat 64 n }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x1c) (n := 2) mi_align
    (decodeAtomPureRun_of_words [0xaa0003f4#32, 0xd29ffd60#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb9) (by ct_eval; simp only [rb9, rb5, hx0, BitVec.zero_or]; rfl) ?_
  -- +0x24: stp x21, x22, [sp, #0x20]
  refine cps_atom_stp_head_off hcode_mi hmode (off := 0x24) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0xa9025bf5#32 (by decide +kernel) (by decode_rfl))
    hsp1_al (ea := sp1 + 0x20#64) rfl (v1 := rb.x21) (v2 := rb.x22) rfl rfl ?_
  -- +0x28..+0x2c (2 insns): movk x0, #1, lsl #16; cmp x20, x0
  let rb12 : MachineRegs := { rb9 with x0 := 0x1ffeb#64, pstate := subPState (BitVec.ofNat 64 n) 0x1ffeb#64 }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x28) (n := 2) mi_align
    (decodeAtomPureRun_of_words [0xf2a00020#32, 0xeb00029f#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb12) (by
      ct_eval; simp only [rb12, rb9,
        show (0xffeb#64 &&& ~~~(0xffff#64 <<< 16)) ||| (BitVec.zeroExtend 64 1#16 <<< 16) = 0x1ffeb#64 by decide]) ?_
  -- +0x30: stp x23, x24, [sp, #0x30]; +0x34: str x25, [sp, #0x40]
  refine cps_atom_stp_head_off hcode_mi hmode (off := 0x30) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0xa90363f7#32 (by decide +kernel) (by decode_rfl))
    hsp1_al (ea := sp1 + 0x30#64) rfl (v1 := rb.x23) (v2 := rb.x24) rfl rfl ?_
  refine cps_atom_str64_head_off hcode_mi hmode (off := 0x34) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0xf90023f9#32 (by decide +kernel) (by decode_rfl))
    hsp1_al (ea := sp1 + 0x40#64) rfl (v := rb.x25) rfl ?_
  -- +0x38: b.hi 0x1e0 (not taken)
  have hhi14 : ConditionHolds .HI (subPState (BitVec.ofNat 64 n) 0x1ffeb#64) = false := by
    dsimp only [subPState]; have hm : (0x1ffeb#64 : BitVec 64).toNat = 131051 := rfl
    simp only [AtomSep.conditionHolds_HI_sub, BitVec.lt_def, hm, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; simp; omega
  refine cps_atom_condBr hcode_mi hmode (off := 0x38) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x54000d48#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0x3c#64) (rb' := rb12) (taken := false)
    (by ct_eval; simp only [rb12, hhi14, Bool.false_eq_true, ↓reduceIte, bv64_add_off_4]; rfl)
    (by simp [condBrTaken?, rb12, hhi14]) (by decide) (by decide) ?_
  -- +0x3c..+0x44 (3 insns): add x19, x20, #3; cmp x19, #0x9f; lsr x19, x19, #4
  let rb18 : MachineRegs := { rb12 with x19 := BitVec.ofNat 64 ((n + 3) / 16), pstate := subPState (BitVec.ofNat 64 (n + 3)) 0x9f#64 }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x3c) (n := 3) mi_align
    (decodeAtomPureRun_of_words [0x91000e93#32, 0xf1027e7f#32, 0xd344fe73#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb18) (by
      ct_eval
      have hadd3 : BitVec.ofNat 64 n + 3#64 = BitVec.ofNat 64 (n + 3) := by
        rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ← BitVec.ofNat_add]
      have hbf : BitVec.ofNat 64 (n + 3) >>> 4 = BitVec.ofNat 64 ((n + 3) / 16) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : n + 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (n + 3) / 16 < 2 ^ 64)]
        exact Nat.shiftRight_eq_div_pow (n + 3) 4
      simp only [rb18, rb12, rb9, evalBitfield_lsr64_4, show BitVec.zeroExtend 64 3#12 = 3#64 from rfl,
        show BitVec.zeroExtend 64 159#12 = 0x9f#64 from rfl, hadd3, hbf]) ?_
  -- +0x48..+0xc4: libcMallocImpl_sizeToClass_m_ok
  refine (libcMallocImpl_sizeToClass_m_ok hcode_mi hro_sc hro_deb hmode hlo hhi rfl rfl).bind
    (cps_unpack_regs fun rb49 ⟨h49_19, h49_20, h49_21, _, h49_23, _, _, h49_26, h49_27, h49_28, h49_29, _, h49_sp, h49_simd⟩ => ?_)
  -- +0xc4..+0xc8: adrp + add x0, __libc; +0xcc: adrp x24, __malloc_lock
  refine cps_atom_adrpAdd hcode_mi hmode (off := 0xc4)
    (rdBits := 0#32) (r1 := ⟨0xc4, .adrpHi21, .sym "__libc" false, 0⟩) (by decide +kernel) mi_align ?_
  have hres_libc : pl.resolveTarget (.sym "__libc" false) 0 = pl.symAddr "__libc" := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  let rb51 : MachineRegs := { rb49 with x0 := pl.symAddr "__libc" }
  have hrb49_0 : rb49.writeReg64 (Reg.fromZRBits (BitVec.setWidth 5 0#32))
      (pl.resolveTarget (.sym "__libc" false) 0) = rb51 := by rw [hres_libc]; rfl
  rw [hrb49_0]
  refine cps_atom_single_adrp hcode_mi hmode (off := 0xcc) rfl (by decide) (by decide +kernel) (by decide +kernel) mi_align ?_
  have hreg_x24 : Reg.fromZRBits (BitVec.extractLsb' 0 5 (word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0xcc)) = .x24 := by decide +kernel
  have hres_lock : pl.resolveTarget (.sym "__malloc_lock" false) 0 = pl.atomAddr malloc_lockAtom.id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hpl.sym_malloc_lock]
  rw [hreg_x24, hres_lock]
  let rb52 : MachineRegs := { rb51 with x24 := pageOf (pl.atomAddr malloc_lockAtom.id) }
  have hrb51_24 : rb51.writeReg64 .x24 (pageOf (pl.atomAddr malloc_lockAtom.id)) = rb52 := by dsimp only [rb52]; eff_eval_gpr
  rw [hrb51_24]
  -- +0xd0: ldrb w0, [x0, #3] (__libc.need_locks = 0)
  let rb53 : MachineRegs := { rb52 with x0 := 0#64 }
  refine cps_atom_read_focus hcode_mi hmode (off := 0xd0) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x39400c00#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := pl.symAddr "__libc" + 3#64) (width := 1) (by ct_eval; rfl) (bs := [0#8]) rfl
    (nextPc := mi + 0xd4#64) (rb' := rb53) (by ct_eval; simp only [rb53, bv64_add_off_4]; rfl)
    (effs := [.memRead (pl.symAddr "__libc" + 3#64) 1]) (by ct_eval; rfl) (by decide)
    (focus_globals_libc pl metaAddr sc dq).left.right.right ?_
  -- +0xd4: tst w0, #0xff; +0xd8: b.ne 0x2e8 (not taken)
  let rb54 : MachineRegs := { rb53 with pstate := logicalPState 0#32 }
  refine cps_atom_pure hcode_mi hmode (off := 0xd4) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x72001c1f#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0xd8#64) (rb' := rb54) (by ct_eval; simp only [rb54, rb53, bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  refine cps_atom_condBr hcode_mi hmode (off := 0xd8) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x54001081#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0xdc#64) (rb' := rb54) (taken := false)
    (by ct_eval; simp only [rb54, logicalPState, ConditionHolds, bv64_add_off_4]; rfl)
    (by simp [condBrTaken?, rb54, logicalPState, ConditionHolds]) (by decide) (by decide) ?_
  -- +0xdc: add x0, x21, #0xa; +0xe0: adrp x25, malloc_context; +0xe4: add x1, x25, :lo12:malloc_context
  let rb56 : MachineRegs := { rb54 with x0 := BitVec.ofNat 64 sc.val + 0xa#64 }
  refine cps_atom_pure hcode_mi hmode (off := 0xdc) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x91002aa0#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0xe0#64) (rb' := rb56)
    (by ct_eval; simp only [rb56, rb54, rb53, rb52, rb51, h49_21, show BitVec.zeroExtend 64 10#12 = 0xa#64 from rfl, bv64_add_off_4]; rfl)
    (by decide) (by decide) (by decide) ?_
  refine cps_atom_single_adrp hcode_mi hmode (off := 0xe0) rfl (by decide) (by decide +kernel) (by decide +kernel) mi_align ?_
  have hreg_x25 : Reg.fromZRBits (BitVec.extractLsb' 0 5 (word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0xe0)) = .x25 := by decide +kernel
  have hres_ctx : pl.resolveTarget (.atom malloc_contextAtomId 0) 0 = pl.atomAddr malloc_contextAtom.id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, malloc_contextAtom]
  rw [hreg_x25, hres_ctx]
  let rb57 : MachineRegs := { rb56 with x25 := pageOf (pl.atomAddr malloc_contextAtom.id) }
  have hrb56_25 : rb56.writeReg64 .x25 (pageOf (pl.atomAddr malloc_contextAtom.id)) = rb57 := by dsimp only [rb57]; eff_eval_gpr
  rw [hrb56_25]
  refine cps_atom_single_addLo12 hcode_mi hmode (off := 0xe4) rfl (by decide) (by decide +kernel) (by decide +kernel) mi_align ?_
  have hreg_x1d : Reg.fromSPBits (BitVec.extractLsb' 0 5 (word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0xe4)) = .x1 := by decide +kernel
  have hreg_x25n : Reg.fromSPBits (BitVec.extractLsb' 5 5 (word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0xe4)) = .x25 := by decide +kernel
  rw [hreg_x1d, hreg_x25n, hres_ctx]
  let rb58 : MachineRegs := { rb57 with x1 := pl.atomAddr malloc_contextAtom.id }
  have hrb57_1 : rb57.writeReg64 .x1 (rb57.readReg64 .x25 + lo12Of (pl.atomAddr malloc_contextAtom.id)) = rb58 := by
    eff_eval_gpr; simp only [rb57, rb58, pageOf_add_lo12Of]
  rw [hrb57_1]
  -- +0xe8: ldr x22, [x1, x0, lsl #3] (ctx.active[sc] = metaAddr)
  have hact_ea := ctxActive_addr_eq (pl.atomAddr malloc_contextAtom.id) sc
  let rb59 : MachineRegs := { rb58 with x22 := metaAddr }
  refine cps_atom_read_focus hcode_mi hmode (off := 0xe8) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0xf8607836#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := activeAddr) (width := 8) (by ct_eval; simp only [rb58, rb57, rb56, hact_ea, activeAddr])
    (bs := leBytes64 metaAddr) (by simp [leBytes64]) (nextPc := mi + 0xec#64) (rb' := rb59)
    (by ct_eval; simp only [rb59, decodeMem_u64, bv64_add_off_4]; rfl)
    (effs := [.memRead activeAddr 8]) (by ct_eval; simp only [rb58, rb57, rb56, hact_ea, activeAddr]) (by decide)
    (focus_globals_active pl metaAddr sc dq).left.right.right ?_
  -- +0xec..+0xf0 (2 insns): cmp x22, #0; ccmp w19, #3, #4, eq
  have heq59 : ConditionHolds .EQ (subPState metaAddr 0#64) = false := by
    simp [AtomSep.conditionHolds_EQ_subPState, hmeta_nz]
  let ps60 : PState := { n := false, z := true, c := false, v := false }
  let rb61 : MachineRegs := { rb59 with pstate := ps60 }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0xec) (n := 2) mi_align
    (decodeAtomPureRun_of_words [0xf10002df#32, 0x7a430a64#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb61) (by
      ct_eval
      simp only [evalCondComparePure_unpack, rb61, rb59, MachineRegs.setPState, PState.ofBits4,
        show BitVec.zeroExtend 64 0#12 = 0#64 from rfl, heq59, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, ps60]; rfl) ?_
  -- +0xf4: b.le 0x150 (taken!); +0x150: cbz x22, 0x2f4 (not taken)
  refine cps_atom_condBr hcode_mi hmode (off := 0xf4) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x540002ed#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0x150#64) (rb' := rb61) (taken := true)
    (by ct_eval; have hpc : pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0xf4#64 + 0x5c#64 = mi + 0x150#64 := by dsimp only [mi]; bv_omega
        simp only [rb61, show ConditionHolds .LE ps60 = true by decide, ↓reduceIte, hpc])
    (by simp [condBrTaken?, rb61, ps60, ConditionHolds]) (by decide) (by decide) ?_
  refine cps_atom_condBr hcode_mi hmode (off := 0x150) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0xb4000d36#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0x154#64) (rb' := rb61) (taken := false)
    (by ct_eval; simp only [rb61, rb59, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hmeta_nz, bv64_add_off_4]; rfl)
    (by simp [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, eff_readGpr_22, rb61, rb59, hmeta_nz])
    (by decide) (by decide) ?_
  -- +0x154: ldr w1, [x22, #0x18] (avail_mask = 0); +0x158..+0x15c: neg w2, w1; ands w2, w2, w1
  let rb86 : MachineRegs := { rb61 with x1 := 0#64 }
  refine cps_atom_read_focus hcode_mi hmode (off := 0x154) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0xb9401ac1#32 (by decide +kernel) (by decode_rfl))
    rfl (ea := metaAddr + 0x18#64) (width := 4) (by ct_eval; rfl) (bs := leBytes32 0#32) (by decide)
    (nextPc := mi + 0x158#64) (rb' := rb86) (by ct_eval; simp only [rb86, decodeMem_u32, bv64_add_off_4]; rfl)
    (effs := [.memRead (metaAddr + 0x18#64) 4]) (by ct_eval; rfl) (by decide)
    (focus_meta_avail arenaBase metaAddr group sc 6#32).left.right.right.right ?_
  let rb88 : MachineRegs := { rb86 with x2 := 0#64, pstate := logicalPState 0#32 }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x158) (n := 2) mi_align
    (decodeAtomPureRun_of_words [0x4b0103e2#32, 0x6a010042#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb88) (by ct_eval; simp only [rb88, rb86]; rfl) ?_
  -- +0x160: b.eq 0x2f4 (taken!)
  refine cps_atom_condBr hcode_mi hmode (off := 0x160) (by decide) (by rw [mi_bytes_len]; omega)
    (by decide +kernel) mi_align (dec_of_word 0x54000ca0#32 (by decide +kernel) (by decode_rfl))
    (nextPc := mi + 0x2f4#64) (rb' := rb88) (taken := true)
    (by ct_eval; have hpc : pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x160#64 + 0x194#64 = mi + 0x2f4#64 := by dsimp only [mi]; bv_omega
        simp only [rb88, logicalPState, ConditionHolds, hpc, show (0#32 == 0#32) = true by decide, ↓reduceIte])
    (by simp [condBrTaken?, rb88, logicalPState, ConditionHolds]) (by decide) (by decide) ?_
  -- +0x2f4..+0x2f8: mov x1, x20; mov w0, w19
  let rb191 : MachineRegs := { rb88 with x0 := BitVec.ofNat 64 sc.val, x1 := BitVec.ofNat 64 n }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x2f4) (n := 2) mi_align
    (decodeAtomPureRun_of_words [0xaa1403e1#32, 0x2a1303e0#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb191) (by
      ct_eval; simp only [rb191, rb88, rb86, rb61, rb59, rb58, rb57, rb56, rb54, rb53, rb52, rb51,
        rb18, rb12, rb9, h49_19, h49_20, BitVec.zero_or, sc,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
        bv64_truncate32_zext64_ofNat (n := (mallocngSizeClass n).val) (by omega)]) ?_
  -- +0x2fc: bl alloc_slot
  refine cps_atom_call26 hcode_mi hmode (off := 0x2fc) rfl (by decide) (by decide)
    (by simp [LinkPlacement.isUndefWeakTarget]) hpl.ven_mi_as
    (dest := pl.atomAddr alloc_slotAtom.id) (by simp only [LinkPlacement.targetBase, BitVec.add_zero]; rfl)
    (by decide +kernel) (by decide +kernel) mi_align ?_
  -- alloc_slot +0x000 .. +0x1cc
  let rbCall : MachineRegs := { rb191 with x30 := mi + BitVec.ofNat 64 (0x2fc + 4) }
  let miSaved : SepProp :=
    ptsTo sp1 .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (sp1 + 0x10#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
    ptsTo (sp1 + 0x20#64) .full (leBytes64 rb.x21 ++ leBytes64 rb.x22) ∗
    ptsTo (sp1 + 0x30#64) .full (leBytes64 rb.x23 ++ leBytes64 rb.x24) ∗
    ptsToU64 (sp1 + 0x40#64) .full rb.x25 ∗ ptsToAny (sp1 + 0x48#64) 8
  refine (allocSlot_preExcl_m_ok (F := miSaved ∗ StackAny sp2 (cap - ctMallocStackNeed) ∗ EnvT ∗ F)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group) (dq := dq)
    hcode_as hmode hmeta_nz hsp (rb0 := rb) (rbIn := rbCall) rfl h49_sp h49_simd).conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (by dsimp only [miSaved, Tail, rbCall, rb191, mi, sp2]; sep_perm))) ?_
  have htr :
      ((((((((((((((((((((((ct0 ++ [.pc (mi + 0#64), .memWrite sp1 8, .memWrite (sp1 + 8#64) 8]) ++
        pcRangeEffects mi 4 4) ++ [.pc (mi + 0x14#64), .branch false]) ++
        [.pc (mi + 0x18#64), .memWrite (sp1 + 0x10#64) 8, .memWrite (sp1 + 0x10#64 + 8#64) 8]) ++
        pcRangeEffects mi 0x1c 2) ++
        [.pc (mi + 0x24#64), .memWrite (sp1 + 0x20#64) 8, .memWrite (sp1 + 0x20#64 + 8#64) 8]) ++
        pcRangeEffects mi 0x28 2) ++
        [.pc (mi + 0x30#64), .memWrite (sp1 + 0x30#64) 8, .memWrite (sp1 + 0x30#64 + 8#64) 8]) ++
        [.pc (mi + 0x34#64), .memWrite (sp1 + 0x40#64) 8]) ++ [.pc (mi + 0x38#64), .branch false]) ++
        pcRangeEffects mi 0x3c 3) ++ libcMallocImplSizeClassCtDelta pl n) ++
        [.pc (mi + 0xc4#64), .pc (mi + 0xc8#64)]) ++ [.pc (mi + 0xcc#64)]) ++
        [.pc (mi + 0xd0#64), .memRead (pl.symAddr "__libc" + 3#64) 1]) ++ [.pc (mi + 0xd4#64)]) ++
        [.pc (mi + 0xd8#64), .branch false]) ++ [.pc (mi + 0xdc#64)]) ++ [.pc (mi + 0xe0#64)]) ++
        [.pc (mi + 0xe4#64)]) ++ [.pc (mi + 0xe8#64), .memRead activeAddr 8]) ++
        pcRangeEffects mi 0xec 2) ++ [.pc (mi + 0xf4#64), .branch true] ++
        [.pc (mi + 0x150#64), .branch false] ++ [.pc (mi + 0x154#64), .memRead (metaAddr + 0x18#64) 4] ++
        pcRangeEffects mi 0x158 2 ++ [.pc (mi + 0x160#64), .branch true] ++
        pcRangeEffects mi 0x2f4 2 ++ [.pc (mi + 0x2fc#64)] ++
      allocSlotPreExclCtDelta pl metaAddr group sc sp2 =
      ct0 ++ libcMallocImplPreExclCtDelta pl metaAddr group n rb.sp := by
    unfold libcMallocImplPreExclCtDelta; dsimp only [mi, sp1, sp2, activeAddr, sc]
    rw [show sp1 + 0x10#64 + 8#64 = sp1 + 0x18#64 by bv_omega,
        show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega,
        show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega, BitVec.add_zero]
    simp only [pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]; rfl
  rw [htr]
  have hcall_regs : rbCall.x19 = BitVec.ofNat 64 sc.val ∧ rbCall.x20 = BitVec.ofNat 64 n ∧
      rbCall.x21 = BitVec.ofNat 64 sc.val ∧ rbCall.x22 = metaAddr ∧ rbCall.x23 = rb.x23 ∧
      rbCall.x24 = pageOf (pl.atomAddr malloc_lockAtom.id) ∧
      rbCall.x25 = pageOf (pl.atomAddr malloc_contextAtom.id) ∧ rbCall.x26 = rb.x26 ∧
      rbCall.x27 = rb.x27 ∧ rbCall.x28 = rb.x28 ∧ rbCall.x29 = sp1 ∧ rbCall.x30 = mi + 0x300#64 :=
    ⟨h49_19, h49_20, h49_21, rfl, h49_23, rfl, rfl, h49_26, h49_27, h49_28, h49_29, rfl⟩
  rcases hcall_regs with ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩
  rw [c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left hva Entails.rfl) hEnvU))))
  unfold AllocMallocExclStack; dsimp only [miSaved, sc, sp1, sp2, mi]; sep_perm

/-- Mode-polymorphic symbolic proof from `pl.symAddr "malloc"` (`b __libc_malloc_impl`) up to
    `alloc_slot + 0x1cc`, establishing `AllocMallocExclStack` and `AllocMallocExclRegs`. -/
public theorem malloc_preExcl_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac} {rb : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl)
    (hraw : ctx ⊢ mallocngCtRawCtx pl) (hmode : ctx ⊢ allocModeCtx m)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048)
    (hx0 : rb.x0 = BitVec.ofNat 64 n) (hsp : rb.sp.toNat % 16 = 0) (hcap : ctMallocStackNeed ≤ cap) :
    let sc := mallocngSizeClass n
    ReachesEffAt onExit (pl.symAddr "malloc")
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗ StackAny rb.sp cap ∗ F)
      (pl.atomAddr alloc_slotAtom.id + 0x1cc#64)
      (ctx ∗ allocTrace m (ct0 ++ mallocPreExclCtDelta pl metaAddr group n rb.sp) ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗
        AllocMallocExclStack pl rb.sp rb metaAddr n ∗
        StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗
        (∃ₛ rbExcl, ⌜AllocMallocExclRegs pl rb rbExcl metaAddr⌝ ∗ regsOwn rbExcl) ∗ F) := by
  intro sc
  have hcode_m : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hraw (by unfold mallocngCtRawCtx; sep_frame)
  have hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans hraw (by unfold mallocngCtRawCtx; sep_frame)
  have hcode_as : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl :=
    Entails.trans hraw (by unfold mallocngCtRawCtx; sep_frame)
  have hro_sc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hraw (by unfold mallocngCtRawCtx; sep_frame)
  have hro_deb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl :=
    Entails.trans hraw (by unfold mallocngCtRawCtx; sep_frame)
  rw [hpl.sym_malloc, show pl.atomAddr mallocAtom.id = pl.atomAddr mallocAtom.id + BitVec.ofNat 64 0 by simp]
  refine cps_atom_jump26 hcode_m hmode (off := 0x0) rfl (by decide) (by decide)
    (by simp [LinkPlacement.isUndefWeakTarget, hpl.ndef_libc_malloc_impl]) hpl.ven_malloc
    (dest := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
    (by simp [LinkPlacement.targetBase, hpl.sym_libc_malloc_impl])
    (by decide +kernel) (by decide +kernel) malloc_align ?_
  refine (libcMallocImpl_preExcl_m_ok hpl hcode_mi hcode_as hro_sc hro_deb hmode
    hlo hhi hx0 hsp hcap).conseq Entails.rfl ?_
  have htr : (ct0 ++ [.pc (pl.atomAddr mallocAtom.id + 0#64)]) ++
      libcMallocImplPreExclCtDelta pl metaAddr group n rb.sp =
      ct0 ++ mallocPreExclCtDelta pl metaAddr group n rb.sp := by
    unfold mallocPreExclCtDelta; rw [BitVec.add_zero]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [htr]; exact Entails.rfl

/-! ## 5. Convenience Specializations (CT & Track-2 Erased) -/

/-- CT-mode (`m := .ct`) pre-excl symbolic proof for `malloc` over `mallocngCtCodeCtx .ct pl`. -/
public theorem malloc_preExcl_reachesEff_ct
    {onExit : ProcessOutcome → List Effect → Prop}
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac} {rb : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl) (hlo : 16 ≤ n) (hhi : n ≤ 131048)
    (hx0 : rb.x0 = BitVec.ofNat 64 n) (hsp : rb.sp.toNat % 16 = 0) (hcap : ctMallocStackNeed ≤ cap) :
    let sc := mallocngSizeClass n
    ReachesEffAt onExit (pl.symAddr "malloc")
      (mallocngCtCodeCtx .ct pl ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗ StackAny rb.sp cap)
      (pl.atomAddr alloc_slotAtom.id + 0x1cc#64)
      (mallocngCtCodeCtx .ct pl ∗ ctTraceOwn (ct0 ++ mallocPreExclCtDelta pl metaAddr group n rb.sp) ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗
        AllocMallocExclStack pl rb.sp rb metaAddr n ∗
        StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗
        ∃ₛ rbExcl, ⌜AllocMallocExclRegs pl rb rbExcl metaAddr⌝ ∗ regsOwn rbExcl) := by
  intro sc
  refine (malloc_preExcl_m_ok (m := .ct) (ctx := mallocngCtCodeCtx .ct pl) (F := emp)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group) (off := off) (dq := dq) (ct0 := ct0)
    hpl (by unfold mallocngCtCodeCtx; sep_frame) (by unfold mallocngCtCodeCtx; sep_frame)
    hlo hhi hx0 hsp hcap).conseq (by dsimp only [allocTrace]; sep_perm) (by dsimp only [allocTrace]; sep_perm)

/-- CT-mode (`m := .ct`) pre-excl symbolic proof for `__libc_malloc_impl` over `mallocngCtCodeCtx .ct pl`. -/
public theorem libcMallocImpl_preExcl_reachesEff_ct
    {onExit : ProcessOutcome → List Effect → Prop}
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac} {rb : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl) (hlo : 16 ≤ n) (hhi : n ≤ 131048)
    (hx0 : rb.x0 = BitVec.ofNat 64 n) (hsp : rb.sp.toNat % 16 = 0) (hcap : ctMallocStackNeed ≤ cap) :
    let sc := mallocngSizeClass n
    ReachesEffAt onExit (pl.symAddr "__libc_malloc_impl")
      (mallocngCtCodeCtx .ct pl ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗ StackAny rb.sp cap)
      (pl.atomAddr alloc_slotAtom.id + 0x1cc#64)
      (mallocngCtCodeCtx .ct pl ∗ ctTraceOwn (ct0 ++ libcMallocImplPreExclCtDelta pl metaAddr group n rb.sp) ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗
        AllocMallocExclStack pl rb.sp rb metaAddr n ∗
        StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗
        ∃ₛ rbExcl, ⌜AllocMallocExclRegs pl rb rbExcl metaAddr⌝ ∗ regsOwn rbExcl) := by
  intro sc
  rw [hpl.sym_libc_malloc_impl]
  refine (libcMallocImpl_preExcl_m_ok (m := .ct) (ctx := mallocngCtCodeCtx .ct pl) (F := emp)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group) (off := off) (dq := dq) (ct0 := ct0)
    hpl (by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_frame)
    (by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_frame)
    (by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_frame)
    (by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_frame)
    (by unfold mallocngCtCodeCtx; sep_frame)
    hlo hhi hx0 hsp hcap).conseq (by dsimp only [allocTrace]; sep_perm) (by dsimp only [allocTrace]; sep_perm)

/-- Track-2 erased-mode (`Reaches`) pre-excl symbolic proof for `malloc` over `mallocngCtRawCtx pl`. -/
public theorem malloc_preExcl_erased_ok
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac} {rb : MachineRegs}
    (hpl : MallocngCtPlacement pl) (hlo : 16 ≤ n) (hhi : n ≤ 131048)
    (hx0 : rb.x0 = BitVec.ofNat 64 n) (hsp : rb.sp.toNat % 16 = 0) (hcap : ctMallocStackNeed ≤ cap) :
    let sc := mallocngSizeClass n
    Reaches onExit (pl.symAddr "malloc")
      (mallocngCtRawCtx pl ∗ regsOwn rb ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗ StackAny rb.sp cap)
      (fun pc' =>
        ⌜pc' = pl.atomAddr alloc_slotAtom.id + 0x1cc#64⌝ ∗
        mallocngCtRawCtx pl ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗
        AllocMallocExclStack pl rb.sp rb metaAddr n ∗
        StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗
        ∃ₛ rbExcl, ⌜AllocMallocExclRegs pl rb rbExcl metaAddr⌝ ∗ regsOwn rbExcl) := by
  intro sc
  refine reaches_of_reachesEffAt_erased ?_
  refine (malloc_preExcl_m_ok (m := .erased) (onExit := fun out _ => onExit out)
    (ctx := mallocngCtCodeCtx .erased pl) (F := emp)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group) (off := off) (dq := dq) (ct0 := [])
    hpl (by unfold mallocngCtCodeCtx; sep_frame) (by unfold mallocngCtCodeCtx; sep_frame)
    hlo hhi hx0 hsp hcap).conseq
    (by dsimp only [mallocngCtCodeCtx, allocModeCtx, allocTrace]; sep_perm)
    (by dsimp only [mallocngCtCodeCtx, allocModeCtx, allocTrace]; sep_frame)

end VerifiedLibraries.Mallocng.Proofs.Ct
