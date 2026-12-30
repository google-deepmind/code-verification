/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Ct.FreeFastDelta

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Bitfield
import ProofLib.Core.BV.FlagsCore
import ProofLib.Core.Pure.Align
import ProofLib.Arm64.BV.Decode
meta import Lean

/-!
# Placement-Generic Constant-Time Fast-Path `free` (`VerifiedLibraries.Mallocng.Proofs.Ct.FreeFast`)

Mode-polymorphic (`AllocEffMode`: `.ct` strict-`FEAT_DIT` and `.erased` Track-2 `Reaches`)
proofs for fast-path non-null `__libc_free` and `free` over abstract `(pl : LinkPlacement)`
and pre-warmed 3-slot cyclic arenas (`AllocArenaValid arenaBase metaAddr group sc`,
`16 ≤ n ≤ 131048`, `n % 8 = 0`, arbitrary cycling offset `off : BitVec 8`):

1. `libcFree_fast_stage1_m_ok`: `__libc_free + 0x000 → +0x100` (alignment check, 48-byte stack
   prologue, header/group/meta validation, and `meta_area.check == ctx.secret` via
   `cps_atom_single_adrp` + `cps_atom_ldst64Lo12_read`);
2. `libcFree_fast_stage2_m_ok`: `+0x100 → +0x1bc` (`size_classes[sc]` `.rodata` lookups, offset
   bounds, `maplen == 0` fast path, and `allocRem n off = 4` vs. `≥ 12` footer validation);
3. `libcFree_fast_stage3_m_ok`: `+0x1bc → rb0.x30` (canary checks, header vacate,
   `__libc.need_locks == 0`, non-atomic `str w2, [x19, #0x1c]` updating `freed_mask : 4 → 6`,
   epilogue restore, and slot/stack reassembly into `allocEnvOwn` + `StackAny`);
4. `libcFree_fast_m_ok`, `free_fast_m_ok`, and `.ct` / `.erased` specializations.
-/

set_option autoImplicit false

private meta def freeNormBvLits (e : Lean.Expr) : Lean.Meta.MetaM Lean.Expr :=
  Lean.Meta.transform e fun sub => do
    if sub.isAppOfArity ``BitVec.ofFin 2 then
      let w := sub.getArg! 0
      let fin := sub.getArg! 1
      if fin.isAppOfArity ``Fin.mk 3 then
        let k := fin.getArg! 1
        if let (some wn, some kn) := (← Lean.Meta.getNatValue? w, ← Lean.Meta.getNatValue? k) then
          let lit ← Lean.Meta.mkAppM ``BitVec.ofNat #[Lean.mkRawNatLit wn, Lean.mkRawNatLit kn]
          return .done lit
    return .continue

private meta def freeDecodeRflImpl : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  let some (_, lhs, rhs) := ty.eq? | throwError "decode_rfl: expected equality"
  let lhsRed ← Lean.Meta.reduce lhs (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  let lhsNorm ← freeNormBvLits lhsRed
  if ← Lean.Meta.isDefEq lhsNorm rhs then
    let prf ← Lean.Meta.mkDecideProof (← Lean.Meta.mkEq lhs lhsNorm)
    g.assign prf
  else
    throwError "decode_rfl: failed to unify {lhsNorm} with {rhs}"

local elab "decode_rfl" : tactic => freeDecodeRflImpl

namespace VerifiedLibraries.Mallocng.Proofs.Ct

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Effects AtomSep.BV
open VerifiedLibraries.Mallocng

/-! ## 1. Atom Metadata, Pure-Eval, & BitVec Helpers -/

private theorem libcFreeAtom_len : libc_freeAtom.bytes.length = 860 := by decide +kernel
private theorem libcFreeAtom_align : Nat.max libc_freeAtom.align 4 % 4 = 0 := by decide +kernel
private theorem freeAtom_align : Nat.max freeAtom.align 4 % 4 = 0 := by decide +kernel
private theorem scAtom_relocs : malloc_size_classesAtom.relocs = [] := by decide +kernel
private theorem scAtom_len :
    malloc_size_classesAtom.bytes.length = malloc_size_classesAtom.size := by decide +kernel
private theorem scAtom_len_eq : malloc_size_classesAtom.bytes.length = 96 := by decide +kernel
private theorem scAtom_len64 : malloc_size_classesAtom.bytes.length ≤ 2 ^ 64 := by
  rw [scAtom_len_eq]; decide

private theorem scAtom_u16_at (sc : Fin 48) :
    (malloc_size_classesAtom.bytes.drop (2 * sc.val)).take 2 =
      leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc.val)) := by
  revert sc; decide +kernel

private theorem evalPureInstrs_nil {pc : BitVec 64} {rb : MachineRegs} :
    evalPureInstrs pc [] rb = some rb := rfl

private theorem evalPureInstrs_cons {pc : BitVec 64} {inst : Instr} {rest : List Instr}
    {rb rb1 rb2 : MachineRegs}
    (h1 : evalPureInstr? pc inst rb = some (pc + 4#64, rb1))
    (h2 : evalPureInstrs (pc + 4#64) rest rb1 = some rb2) :
    evalPureInstrs pc (inst :: rest) rb = some rb2 := by
  simp only [evalPureInstrs, h1, beq_self_eq_true, ↓reduceIte, h2]

private theorem atom_decode_of_word {atom : CodeAtom} {off : Nat} (w : BitVec 32) {inst : Instr}
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some inst) :
    Arm64.decode (word32OfBytesLE atom.bytes off) = some inst := by
  rw [hw]; exact hdec

private def decodeWordsPureRun : List (BitVec 32) → Option (List Instr)
  | [] => some []
  | w :: ws =>
    match Arm64.decode w with
    | some inst =>
      if isCtPureNoEff inst && isZeroMemNoSvc inst && !isMsrDitInstr inst &&
          instrSupportedBy .baseline inst then
        match decodeWordsPureRun ws with
        | some rest => some (inst :: rest)
        | none => none
      else none
    | none => none

private theorem decodeAtomPureRun_of_words {atom : CodeAtom} {off : Nat}
    (ws : List (BitVec 32)) {insts : List Instr}
    (hmatch : decodeAtomPureRun atom off ws.length = decodeWordsPureRun ws)
    (hdec : decodeWordsPureRun ws = some insts) :
    decodeAtomPureRun atom off ws.length = some insts := by
  rw [hmatch]; exact hdec

private theorem bv64_pc_add_const (base : BitVec 64) (a b : Nat) (d : BitVec 64)
    (h : BitVec.ofNat 64 a + d = BitVec.ofNat 64 b) :
    (base + BitVec.ofNat 64 a) + d = base + BitVec.ofNat 64 b := by
  rw [BitVec.add_assoc, h]

private theorem lf_add (pl : LinkPlacement) (a b : Nat) (d : BitVec 64)
    (h : BitVec.ofNat 64 a + d = BitVec.ofNat 64 b) :
    (pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 a) + d =
      pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 b :=
  bv64_pc_add_const (pl.atomAddr libc_freeAtom.id) a b d h

private theorem bv64_add_neg30 (x : BitVec 64) : x + 0xffffffffffffffd0#64 = x - 0x30#64 := by
  rw [show (0xffffffffffffffd0#64 : BitVec 64) = -0x30#64 by decide, ← BitVec.sub_eq_add_neg]

private theorem bv64_add_neg5 (x : BitVec 64) : x + 0xfffffffffffffffb#64 = x - 5#64 := by
  rw [show (0xfffffffffffffffb#64 : BitVec 64) = -5#64 by decide, ← BitVec.sub_eq_add_neg]

private theorem bv64_add_neg4 (x : BitVec 64) : x + 0xfffffffffffffffc#64 = x - 4#64 := by
  rw [show (0xfffffffffffffffc#64 : BitVec 64) = -4#64 by decide, ← BitVec.sub_eq_add_neg]

private theorem bv64_add_neg3 (x : BitVec 64) : x + 0xfffffffffffffffd#64 = x - 3#64 := by
  rw [show (0xfffffffffffffffd#64 : BitVec 64) = -3#64 by decide, ← BitVec.sub_eq_add_neg]

private theorem bv64_add_neg2 (x : BitVec 64) : x + 0xfffffffffffffffe#64 = x - 2#64 := by
  rw [show (0xfffffffffffffffe#64 : BitVec 64) = -2#64 by decide, ← BitVec.sub_eq_add_neg]

private theorem bv64_and15_zero_of_mod16 {x : BitVec 64} (h : x.toNat % 16 = 0) :
    x &&& 0xf#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

private theorem bv_zext64_tr32_zext64_b8 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (b.zeroExtend 64)) = b.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

private theorem bv16_ofNat_zext64 {k : Nat} (hk : k < 2 ^ 16) :
    (BitVec.ofNat 16 k).zeroExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem bv32_ofNat_zext64 {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k).zeroExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem bv64_zext_tr32_ofNat {k : Nat} (hk : k < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem bv64_tr32_ofNat (k : Nat) :
    (BitVec.ofNat 64 k).truncate 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem extendVal_uxtx0 (x : BitVec 64) : extendVal .W64 x .UXTX 0 = x := by
  change x <<< 0 = x; exact BitVec.shiftLeft_zero x

private theorem extendVal_sxtw0_ofNat {k : Nat} (hk : k < 2 ^ 31) :
    extendVal .W64 (BitVec.ofNat 64 k) .SXTW 0 = BitVec.ofNat 64 k := by
  change (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k))) <<< 0 = BitVec.ofNat 64 k
  rw [BitVec.shiftLeft_zero]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have h1 : (BitVec.truncate 32 (BitVec.ofNat 64 k)).toNat = k := by
    simp [BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 64 k).toNat = k := by
    simp [BitVec.toNat_ofNat]; omega
  rw [h1, h2]
  have hc1 : 2 * k < 2 ^ 32 := by omega
  have hc2 : 2 * k < 2 ^ 64 := by omega
  simp only [hc1, hc2, ↓reduceIte]

private theorem extendVal_sxtw1_sc (sc : Fin 48) :
    extendVal .W64 (BitVec.ofNat 64 sc.val) .SXTW 1 = BitVec.ofNat 64 (2 * sc.val) := by
  revert sc; decide

private theorem bv64_group_of_rawPtr (group : BitVec 64) (stride off' : Nat) :
    let rawPtr := group + 0x10#64 + BitVec.ofNat 64 stride + BitVec.ofNat 64 (16 * off')
    let x3 := 0xfffffffffffffff0#64 - BitVec.ofNat 64 (stride + 16 * off')
    rawPtr + x3 = group := by
  intro rawPtr x3
  dsimp only [rawPtr, x3]
  have hneg16 : (0xfffffffffffffff0#64 : BitVec 64) = -0x10#64 := by decide
  rw [hneg16, BitVec.ofNat_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [BitVec.add_comm (-0x10#64) (-BitVec.ofNat 64 stride + -BitVec.ofNat 64 (16 * off')),
    ← BitVec.add_assoc (BitVec.ofNat 64 (16 * off')),
    BitVec.add_comm (-BitVec.ofNat 64 stride) (-BitVec.ofNat 64 (16 * off')),
    ← BitVec.add_assoc (BitVec.ofNat 64 (16 * off')),
    show BitVec.ofNat 64 (16 * off') + -BitVec.ofNat 64 (16 * off') = 0#64 by
      rw [← BitVec.sub_eq_add_neg, BitVec.sub_self],
    BitVec.zero_add,
    ← BitVec.add_assoc (BitVec.ofNat 64 stride),
    show BitVec.ofNat 64 stride + -BitVec.ofNat 64 stride = 0#64 by
      rw [← BitVec.sub_eq_add_neg, BitVec.sub_self],
    BitVec.zero_add,
    show (0x10#64 : BitVec 64) + -0x10#64 = 0#64 by decide,
    BitVec.add_zero]

private theorem allocMetaFlags_lo8_and1f (sc : Fin 48) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (((allocMetaFlags sc).truncate 8).zeroExtend 64)) &&&
          0x1f0000001f#64)) = 2#64 := by
  revert sc; decide

private theorem allocMetaFlags_lo8_ubfx (sc : Fin 48) (dst : BitVec 64) :
    evalBitfield .W64 .UBFM dst (((allocMetaFlags sc).truncate 8).zeroExtend 64) 0 4 = 2#64 := by
  rw [evalBitfield_W64_UBFM_ubfx_zero dst _ 4 5 (by decide) rfl]
  revert sc; decide

private theorem allocMetaFlags_lo16_ubfx (sc : Fin 48) (dst : BitVec 64) :
    evalBitfield .W64 .UBFM dst (((allocMetaFlags sc).truncate 16).zeroExtend 64) 6 11 =
      BitVec.ofNat 64 sc.val := by
  rw [evalBitfield_W64_UBFM_ubfx dst _ 6 11 6 (by decide) (by decide) rfl]
  revert sc; decide

private theorem evalBitfield_lsl32_4 (dst src : BitVec 64) :
    evalBitfield .W32 .UBFM dst src 28 27 = ((src.setWidth 32) <<< 4).setWidth 64 :=
  evalBitfield_W32_UBFM_lsl dst src 28 27 4 (by decide) rfl rfl

private theorem evalBitfield_ubfiz64_4_16 (dst src : BitVec 64) :
    evalBitfield .W64 .UBFM dst src 60 15 = ((src.setWidth 16).setWidth 64) <<< 4 :=
  evalBitfield_W64_UBFM_ubfiz dst src 60 15 16 4 (by decide) (by decide) (by decide) rfl rfl

private theorem evalBitfield_lsr32_5 (dst src : BitVec 64) :
    evalBitfield .W32 .UBFM dst src 5 31 = ((src.setWidth 32) >>> 5).setWidth 64 :=
  evalBitfield_W32_UBFM_lsr dst src 5 (by decide)

private theorem evalBitfield_ubfx64_5_3 (dst src : BitVec 64) :
    evalBitfield .W64 .UBFM dst src 5 7 = ((src >>> 5).setWidth 3).setWidth 64 :=
  evalBitfield_W64_UBFM_ubfx dst src 5 7 3 (by decide) (by decide) rfl

private theorem bv_tr32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  simp

private theorem ptsToU64_split_lo8 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsTo addr dq [v.truncate 8] ∗ ptsTo (addr + 1#64) dq ((leBytes64 v).drop 1)) := by
  unfold ptsToU64
  rw [ptsTo_split_prefix (n := 1) (by simp [leBytes64]) (by simp [leBytes64])]
  have h0 : v.extractLsb' 0 8 = v.truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have htake : (leBytes64 v).take 1 = [v.truncate 8] := by
    simp [leBytes64, h0]
  rw [htake]

private theorem ptsToU64_split_lo16 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsTo addr dq (leBytes16 (v.truncate 16)) ∗ ptsTo (addr + 2#64) dq ((leBytes64 v).drop 2)) := by
  unfold ptsToU64
  rw [ptsTo_split_prefix (n := 2) (by simp [leBytes64]) (by simp [leBytes64])]
  have h0 : v.extractLsb' 0 8 = (v.truncate 16).extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 16 by omega]
  have h1 : v.extractLsb' 8 8 = (v.truncate 16).extractLsb' 8 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega]
  have htake : (leBytes64 v).take 2 = leBytes16 (v.truncate 16) := by
    simp [leBytes64, leBytes16, h0, h1]
  rw [htake]

/-! ## 2. Stack Frame, Ownership Focus, & Slot-Reassembly Helpers -/

/-- Saved 48-byte `__libc_free` call-stack frame (`[sp - 0x30, sp)`). -/
@[expose] public def LibcFreeSavedStack (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  let spFree := sp - 0x30#64
  ptsTo spFree .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFree + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsToU64 (spFree + 0x20#64) .full rb0.x21 ∗
  ptsToAny (spFree + 0x28#64) 8

private theorem ptsToAny_split_48 (spFree : BitVec 64) :
    ptsToAny spFree 0x30 ⊢
      (ptsToAny spFree 16 ∗ ptsToAny (spFree + 0x10#64) 16 ∗
       ptsToAny (spFree + 0x20#64) 8 ∗ ptsToAny (spFree + 0x28#64) 8) := by
  have h1 : ptsToAny spFree (16 + 32) ⊢ ptsToAny spFree 16 ∗ ptsToAny (spFree + 0x10#64) 32 :=
    ptsToAny_split (by decide)
  have h2 : ptsToAny (spFree + 0x10#64) (16 + 16) ⊢
      ptsToAny (spFree + 0x10#64) 16 ∗ ptsToAny (spFree + 0x20#64) 16 := by
    have h := ptsToAny_split (addr := spFree + 0x10#64) (m := 16) (n := 16) (by decide)
    rw [BitVec.add_assoc, show (0x10#64 : BitVec 64) + BitVec.ofNat 64 16 = 0x20#64 by decide] at h
    exact h
  have h3 : ptsToAny (spFree + 0x20#64) (8 + 8) ⊢
      ptsToAny (spFree + 0x20#64) 8 ∗ ptsToAny (spFree + 0x28#64) 8 := by
    have h := ptsToAny_split (addr := spFree + 0x20#64) (m := 8) (n := 8) (by decide)
    rw [BitVec.add_assoc, show (0x20#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x28#64 by decide] at h
    exact h
  exact Entails.trans h1 (sepConj_mono Entails.rfl (Entails.trans h2 (sepConj_mono Entails.rfl h3)))

private theorem libcFreeSavedStack_to_any (sp : BitVec 64) (rb0 : MachineRegs) :
    LibcFreeSavedStack sp rb0 ⊢ ptsToAny (sp - 0x30#64) 0x30 := by
  unfold LibcFreeSavedStack ptsToU64
  dsimp only []
  let spFree := sp - 0x30#64
  have h1 : (ptsToAny (spFree + 0x20#64) 8 ∗ ptsToAny (spFree + 0x28#64) 8) ⊢
      ptsToAny (spFree + 0x20#64) 16 := by
    have h := ptsToAny_join (addr := spFree + 0x20#64) (m := 8) (n := 8) (by decide)
    rw [BitVec.add_assoc, show (0x20#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x28#64 by decide] at h
    exact h
  have h2 : (ptsToAny (spFree + 0x10#64) 16 ∗ ptsToAny (spFree + 0x20#64) 16) ⊢
      ptsToAny (spFree + 0x10#64) 32 := by
    have h := ptsToAny_join (addr := spFree + 0x10#64) (m := 16) (n := 16) (by decide)
    rw [BitVec.add_assoc, show (0x10#64 : BitVec 64) + BitVec.ofNat 64 16 = 0x20#64 by decide] at h
    exact h
  have h3 : (ptsToAny spFree 16 ∗ ptsToAny (spFree + 0x10#64) 32) ⊢ ptsToAny spFree 0x30 :=
    ptsToAny_join (addr := spFree) (m := 16) (n := 32) (by decide)
  exact Entails.trans
    (sepConj_mono (ptsTo_to_ptsToAny_len _ _ 16 (by simp [leBytes64]))
      (sepConj_mono (ptsTo_to_ptsToAny_len _ _ 16 (by simp [leBytes64]))
        (sepConj_mono (ptsTo_to_ptsToAny_len _ _ 8 (by simp [leBytes64])) Entails.rfl)))
    (Entails.trans (sepConj_mono Entails.rfl (Entails.trans (sepConj_mono Entails.rfl h1) h2)) h3)

private theorem allocGlobalsOwn_focus_secret (pl : LinkPlacement) (metaAddr : BitVec 64)
    (sc : Fin 48) (dq : Dfrac) :
    ∃ R : SepProp,
      allocGlobalsOwn pl metaAddr sc dq =
        (ptsToU64 (pl.atomAddr malloc_contextAtom.id) dq 0#64 ∗ R) :=
  ⟨_, by unfold allocGlobalsOwn; rfl⟩

private theorem allocGlobalsOwn_focus_needLocks (pl : LinkPlacement) (metaAddr : BitVec 64)
    (sc : Fin 48) (dq : Dfrac) :
    ∃ R : SepProp,
      allocGlobalsOwn pl metaAddr sc dq =
        (ptsToU8 (pl.symAddr "__libc" + 3#64) dq 0#8 ∗ R) :=
  ⟨_, by unfold allocGlobalsOwn; dsimp only; sep_perm⟩

private theorem allocMetaOwn_focus_check (arenaBase metaAddr group : BitVec 64)
    (sc : Fin 48) (f : BitVec 32) :
    ∃ R : SepProp,
      allocMetaOwn arenaBase metaAddr group sc f = (ptsToU64 arenaBase .full 0#64 ∗ R) :=
  ⟨_, by unfold allocMetaOwn allocMetaOwn2; rfl⟩

private theorem allocMetaOwn_focus_groupMeta (arenaBase metaAddr group : BitVec 64)
    (sc : Fin 48) (f : BitVec 32) :
    ∃ R : SepProp,
      allocMetaOwn arenaBase metaAddr group sc f = (ptsToU64 group .full metaAddr ∗ R) :=
  ⟨_, by unfold allocMetaOwn allocMetaOwn2; sep_perm⟩

private theorem allocMetaOwn_focus_mem (arenaBase metaAddr group : BitVec 64)
    (sc : Fin 48) (f : BitVec 32) :
    ∃ R : SepProp,
      allocMetaOwn arenaBase metaAddr group sc f = (ptsToU64 (metaAddr + 0x10#64) .full group ∗ R) :=
  ⟨_, by unfold allocMetaOwn allocMetaOwn2; sep_perm⟩

private theorem allocMetaOwn_focus_avail (arenaBase metaAddr group : BitVec 64)
    (sc : Fin 48) (f : BitVec 32) :
    ∃ R : SepProp,
      allocMetaOwn arenaBase metaAddr group sc f = (ptsToU32 (metaAddr + 0x18#64) .full 0#32 ∗ R) :=
  ⟨_, by unfold allocMetaOwn allocMetaOwn2; sep_perm⟩

private theorem allocMetaOwn_focus_freed (arenaBase metaAddr group : BitVec 64)
    (sc : Fin 48) :
    ∃ R : SepProp,
      ∀ f : BitVec 32,
        allocMetaOwn arenaBase metaAddr group sc f = (ptsToU32 (metaAddr + 0x1c#64) .full f ∗ R) :=
  ⟨ptsToU64 arenaBase .full 0#64 ∗ ptsToU64 metaAddr .full metaAddr ∗
    ptsToU64 (metaAddr + 8#64) .full metaAddr ∗ ptsToU64 (metaAddr + 0x10#64) .full group ∗
    ptsToU32 (metaAddr + 0x18#64) .full 0#32 ∗
    ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗
    ptsToU64 group .full metaAddr ∗ ptsToU8 (group + 8#64) .full 1#8,
   fun _ => by unfold allocMetaOwn allocMetaOwn2; sep_perm⟩

private theorem allocMetaOwn_focus_flags (arenaBase metaAddr group : BitVec 64)
    (sc : Fin 48) (f : BitVec 32) :
    ∃ R : SepProp,
      allocMetaOwn arenaBase metaAddr group sc f =
        (ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗ R) :=
  ⟨_, by unfold allocMetaOwn allocMetaOwn2; sep_perm⟩

private theorem cps_atom_read_in {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {width : Nat} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some effs)
    (hditCov : isDitCovered inst = true)
    (hfocus : ∃ F : SepProp, H = (ptsTo ea dq bs ∗ F))
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ H)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  rcases hfocus with ⟨F, hF⟩
  rw [hF]
  exact cps_atom_read hcode hmode hoff_align hoff_bound hnone halign_atom hdec hsp had hlen hfin heff hditCov
    (by rw [← hF]; exact hcont)

private theorem cps_atom_ldst64Lo12_read_in {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .ldst64Lo12)
    (hnot_pair : isStandaloneRelocOffset atom off = true)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : decodeLo12MemWord? 3 (word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (ea, 8))
    (hlen : bs.length = 8)
    (hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb bs =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb'))
    (heff : evalMemReadEff? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some effs)
    (hditCov : isDitCovered inst = true)
    (hfocus : ∃ F : SepProp, H = (ptsTo ea dq bs ∗ F))
    (hcont : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ H)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  rcases hfocus with ⟨F, hF⟩
  rw [hF]
  exact cps_atom_ldst64Lo12_read hcode hmode hrel hkind hnot_pair halign_atom hdec hsp had hlen hfin heff hditCov
    (by rw [← hF]; exact hcont)

private theorem cps_atom_write_in {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H H' R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs)
    (F : SepProp)
    (hpre : H = (ptsTo ea .full oldBs ∗ F))
    (hpost : (ptsTo ea .full newBs ∗ F) = H')
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ H')
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  rw [hpre]
  exact cps_atom_write hcode hmode hoff_align hoff_bound hnone halign_atom hdec hsp heval hlen heff
    (by rw [hpost]; exact hcont)

private theorem cps_atom_writeAny_in {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H H' R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off n : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (ea, newBs, nextPc, rb'))
    (hlen : n = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs)
    (F : SepProp)
    (hpre : H = (ptsToAny ea n ∗ F))
    (hpost : (ptsTo ea .full newBs ∗ F) = H')
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ H')
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  rw [hpre]
  exact cps_atom_writeAny hcode hmode hoff_align hoff_bound hnone halign_atom hdec hsp heval hlen heff
    (by rw [hpost]; exact hcont)

private theorem entails_exists_regs {P : MachineRegs → Prop} (rb : MachineRegs) (h : P rb) :
    regsOwn rb ⊢ (∃ₛ rb', ⌜P rb'⌝ ∗ regsOwn rb') :=
  Entails.trans (pure_sepConj_intro_left h Entails.rfl)
    (sepExists_intro (fun rb' => ⌜P rb'⌝ ∗ regsOwn rb') rb)

private theorem sepConj_reassoc_3 {A B C : SepProp} : (A ∗ B ∗ C) ⊢ ((A ∗ B) ∗ C) := by
  sep_perm

private theorem reachesEffAt_bind_exists_regs
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc0 pc1 pc2 : BitVec 64} {P0 ctx A R2 : SepProp} {Q : MachineRegs → Prop}
    (h1 : ReachesEffAt onExit pc0 P0 pc1 (ctx ∗ A ∗ ∃ₛ rb, ⌜Q rb⌝ ∗ regsOwn rb))
    (h2 : ∀ rb : MachineRegs, Q rb → ReachesEffAt onExit pc1 (ctx ∗ A ∗ regsOwn rb) pc2 R2) :
    ReachesEffAt onExit pc0 P0 pc2 R2 := by
  refine ReachesEffAt.bind h1 ?_
  refine ReachesEffAt.conseq
    (by
      have hcomm : (ctx ∗ A ∗ ∃ₛ rb, ⌜Q rb⌝ ∗ regsOwn rb) =
          ((∃ₛ rb, ⌜Q rb⌝ ∗ regsOwn rb) ∗ (ctx ∗ A)) := by sep_perm
      rw [hcomm, sepExists_sepConj_left]; exact Entails.rfl) ?_ Entails.rfl
  refine ReachesEffAt.exists_left fun rb => ?_
  refine ReachesEffAt.conseq
    (by sep_perm : ((⌜Q rb⌝ ∗ regsOwn rb) ∗ (ctx ∗ A)) ⊢ (⌜Q rb⌝ ∗ (ctx ∗ A ∗ regsOwn rb))) ?_ Entails.rfl
  exact ReachesEffAt.pure_left fun hq => h2 rb hq

local macro "ct_eval" : tactic =>
  `(tactic| (
    try eff_eval
    try dsimp only [evalBitfieldPure, evalExtrPure, decodeMemSizedPure]
    try eff_eval
    try simp only [
      eff_readGpr_0, eff_readGpr_1, eff_readGpr_2, eff_readGpr_3,
      eff_readGpr_4, eff_readGpr_5, eff_readGpr_6, eff_readGpr_7,
      eff_readGpr_8, eff_readGpr_9, eff_readGpr_10, eff_readGpr_11,
      eff_readGpr_19, eff_readGpr_20, eff_readGpr_21, eff_readGpr_29,
      eff_readGpr_30, eff_readGpr_31,
      eff_writeGpr_0, eff_writeGpr_1, eff_writeGpr_2, eff_writeGpr_3,
      eff_writeGpr_4, eff_writeGpr_5, eff_writeGpr_6, eff_writeGpr_7,
      eff_writeGpr_8, eff_writeGpr_9, eff_writeGpr_19, eff_writeGpr_20,
      eff_writeGpr_21, eff_writeGpr_29, eff_writeGpr_30, eff_writeGpr_31,
      eff_shift64_lsl_zero, eff_shift32_lsl_zero,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]))

local macro "sp_chk_unfold" : tactic =>
  `(tactic| dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, AddrMode.baseReg,
      checkRegSPAlignedPure, MachineRegs.spAligned])

/-! ## 3. Stage 1: `__libc_free + 0x000 → +0x100` -/

private def libcFreeFastStage1aCtDelta (pl : LinkPlacement)
    (group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) : List Effect :=
  let lf := pl.atomAddr libc_freeAtom.id
  let rawPtr := allocRawPtr group n off
  let spFree := sp - 0x30#64
  [.pc lf, .branch false,
   .pc (lf + 0x04#64),
   .pc (lf + 0x08#64), .branch true,
   .pc (lf + 0x18#64), .memWrite spFree 8, .memWrite (spFree + 8#64) 8,
   .pc (lf + 0x1c#64),
   .pc (lf + 0x20#64), .memWrite (spFree + 0x10#64) 8, .memWrite (spFree + 0x18#64) 8,
   .pc (lf + 0x24#64), .memWrite (spFree + 0x20#64) 8,
   .pc (lf + 0x28#64), .memRead (rawPtr - 4#64) 1,
   .pc (lf + 0x2c#64), .memRead (rawPtr - 3#64) 1,
   .pc (lf + 0x30#64), .memRead (rawPtr - 2#64) 2,
   .pc (lf + 0x34#64),
   .pc (lf + 0x38#64), .branch true] ++
  pcRangeEffects lf 0x60 4

private def libcFreeFastStage1bCtDelta (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) : List Effect :=
  let lf := pl.atomAddr libc_freeAtom.id
  let ctx := pl.atomAddr malloc_contextAtom.id
  [.pc (lf + 0x70#64), .memRead group 8,
   .pc (lf + 0x74#64), .memRead (metaAddr + 0x10#64) 8,
   .pc (lf + 0x78#64),
   .pc (lf + 0x7c#64), .branch true,
   .pc (lf + 0x8c#64), .memRead (metaAddr + 0x20#64) 1] ++
  pcRangeEffects lf 0x90 3 ++
  [.pc (lf + 0x9c#64), .branch true,
   .pc (lf + 0xac#64), .memRead (metaAddr + 0x18#64) 4,
   .pc (lf + 0xb0#64),
   .pc (lf + 0xb4#64), .branch true,
   .pc (lf + 0xc4#64), .memRead (metaAddr + 0x1c#64) 4,
   .pc (lf + 0xc8#64),
   .pc (lf + 0xcc#64), .branch true,
   .pc (lf + 0xdc#64),
   .pc (lf + 0xe0#64),
   .pc (lf + 0xe4#64), .memRead ctx 8,
   .pc (lf + 0xe8#64), .memRead arenaBase 8,
   .pc (lf + 0xec#64),
   .pc (lf + 0xf0#64), .branch true]

private theorem libcFree_fast_stage1a_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hva : AllocArenaValid arenaBase metaAddr group (mallocngSizeClass n))
    (hsp : rb0.sp.toNat % 16 = 0)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hin_x0 : rbIn.x0 = allocRawPtr group n off)
    (hin_x19 : rbIn.x19 = rb0.x19) (hin_x20 : rbIn.x20 = rb0.x20) (hin_x21 : rbIn.x21 = rb0.x21)
    (hin_x22 : rbIn.x22 = rb0.x22) (hin_x23 : rbIn.x23 = rb0.x23) (hin_x24 : rbIn.x24 = rb0.x24)
    (hin_x25 : rbIn.x25 = rb0.x25) (hin_x26 : rbIn.x26 = rb0.x26) (hin_x27 : rbIn.x27 = rb0.x27)
    (hin_x28 : rbIn.x28 = rb0.x28) (hin_x29 : rbIn.x29 = rb0.x29) (hin_x30 : rbIn.x30 = rb0.x30)
    (hin_sp : rbIn.sp = rb0.sp) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let off' := (nextAllocOff n off).toNat
    let rawPtr := allocRawPtr group n off
    let tag := allocHdrTag n off
    let spFree := rb0.sp - 0x30#64
    ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        ptsToAny spFree 0x30 ∗ allocGlobalsOwn pl metaAddr sc dq ∗
        allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
        ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full tag ∗
        ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗ H)
      (pl.atomAddr libc_freeAtom.id + 0x70#64)
      (ctx ∗ (allocTrace m (ct0 ++ libcFreeFastStage1aCtDelta pl group n off rb0.sp) ∗
        (LibcFreeSavedStack rb0.sp rb0 ∗ allocGlobalsOwn pl metaAddr sc dq ∗
         allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
         ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full tag ∗
         ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗ H)) ∗
        ∃ₛ rbMid, ⌜rbMid.x0 = rawPtr ∧
                   rbMid.x2 = tag.zeroExtend 64 ∧
                   rbMid.x3 = 0xfffffffffffffff0#64 - BitVec.ofNat 64 (stride + 16 * off') ∧
                   rbMid.x4 = BitVec.ofNat 64 (stride / 16 + off') ∧
                   rbMid.x6 = group ∧
                   rbMid.x20 = 1#64 ∧
                   rbMid.x22 = rb0.x22 ∧ rbMid.x23 = rb0.x23 ∧ rbMid.x24 = rb0.x24 ∧
                   rbMid.x25 = rb0.x25 ∧ rbMid.x26 = rb0.x26 ∧ rbMid.x27 = rb0.x27 ∧
                   rbMid.x28 = rb0.x28 ∧ rbMid.sp = spFree ∧ rbMid.simd = rbIn.simd⌝ ∗
          regsOwn rbMid) := by
  intro sc stride off' rawPtr tag spFree
  have hsc1 : 1 ≤ sc.val := mallocngSizeClass_ge1 hlo hhi
  have hstr := mallocngStride_bounds sc hsc1
  have hremP := allocRem_props off hlo hhi hn8
  have hptrP := allocRawPtr_props (off := off) hva hlo hhi hn8
  have hsp_chk : ((rb0.sp &&& 15#64) == 0#64) = true := checkSP_aligned_sp rb0.sp hsp
  have hspF_chk : ((spFree &&& 15#64) == 0#64) = true :=
    checkSP_aligned_sp spFree (mod16_sub_aligned hsp (by decide))
  have hsp_sub30 : rb0.sp + 0xffffffffffffffd0#64 = spFree := bv64_add_neg30 rb0.sp
  refine ReachesEffAt.conseq
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono (ptsToAny_split_48 spFree) Entails.rfl)))) ?_ Entails.rfl
  rw [show pl.atomAddr libc_freeAtom.id = pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0 from
    (BitVec.add_zero _).symm]
  let Htail0 : SepProp :=
    allocGlobalsOwn pl metaAddr sc dq ∗
    allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
    ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full tag ∗
    ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗ H
  -- +0x000: cbz x0, +0x358 (not taken)
  have hraw_beq : (allocRawPtr group n off == 0#64) = false := beq_eq_false_iff_ne.mpr hptrP.1
  refine cps_atom_condBr hcode hmode (off := 0x0) (by decide) (by rw [libcFreeAtom_len]; decide) (by decide +kernel)
    libcFreeAtom_align (atom_decode_of_word 0xb4001ac0#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x4) (rb' := rbIn) (taken := false)
    (by
      ct_eval
      simp only [hin_x0, hraw_beq, Bool.false_eq_true, ↓reduceIte,
        lf_add pl 0x0 0x4 4#64 (by decide)])
    (by simp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, eff_readGpr_0,
          hin_x0, hraw_beq, Bool.false_eq_true, ↓reduceIte])
    (by decide) (by decide) ?_
  -- +0x004: ands x5, x0, #0xf
  have hraw_and15 : rawPtr &&& 0xf#64 = 0#64 := bv64_and15_zero_of_mod16 hptrP.2.1
  let rb2 : MachineRegs := { rbIn with x5 := 0#64, pstate := logicalPState 0#64 }
  refine cps_atom_pure hcode hmode (off := 0x4) (by decide) (by rw [libcFreeAtom_len]; decide) (by decide +kernel)
    libcFreeAtom_align (atom_decode_of_word 0xf2400c05#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x8) (rb' := rb2)
    (by
      ct_eval
      simp only [rb2, hin_x0, hraw_and15, rawPtr, logicalPState,
        lf_add pl 0x4 0x8 4#64 (by decide)])
    (by decide) (by decide) (by decide) ?_
  -- +0x008: b.eq +0x18 (taken)
  refine cps_atom_condBr hcode hmode (off := 0x8) (by decide) (by rw [libcFreeAtom_len]; decide) (by decide +kernel)
    libcFreeAtom_align (atom_decode_of_word 0x54000080#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x18) (rb' := rb2) (taken := true)
    (by
      ct_eval
      simp only [rb2, conditionHolds_EQ_logicalPState, beq_self_eq_true, ↓reduceIte,
        lf_add pl 0x8 0x18 0x10#64 (by decide)])
    (by simp only [condBrTaken?, rb2, conditionHolds_EQ_logicalPState, beq_self_eq_true])
    (by decide) (by decide) ?_
  -- +0x018: stp x29, x30, [sp, #-0x30]!
  let rb7 : MachineRegs := { rb2 with sp := spFree }
  refine cps_atom_writeAny_in hcode hmode (off := 0x18) (n := 16) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xa9bd7bfd#32 (by decide +kernel) (by decode_rfl))
    (by sp_chk_unfold; rw [show rb2.sp = rb0.sp from hin_sp]; exact hsp_chk)
    (ea := spFree) (newBs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30)
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x1c) (rb' := rb7)
    (by
      ct_eval
      simp only [rb7, show rb2.sp = rb0.sp from hin_sp, show rb2.x29 = rb0.x29 from hin_x29,
        show rb2.x30 = rb0.x30 from hin_x30, hsp_sub30,
        lf_add pl 0x18 0x1c 4#64 (by decide)])
    (by simp [leBytes64])
    (effs := [.memWrite spFree 8, .memWrite (spFree + 8#64) 8])
    (by ct_eval; simp only [rb2, hin_sp, hsp_sub30])
    (F := ptsToAny (spFree + 0x10#64) 16 ∗ ptsToAny (spFree + 0x20#64) 8 ∗
          ptsToAny (spFree + 0x28#64) 8 ∗ Htail0)
    (by unfold Htail0; sep_perm)
    (H' := ptsTo spFree .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsToAny (spFree + 0x10#64) 16 ∗ ptsToAny (spFree + 0x20#64) 8 ∗
          ptsToAny (spFree + 0x28#64) 8 ∗ Htail0)
    (by sep_perm) ?_
  -- +0x01c: mov x29, sp
  let rb8 : MachineRegs := { rb7 with x29 := spFree }
  refine cps_atom_pure hcode hmode (off := 0x1c) (by decide) (by rw [libcFreeAtom_len]; decide) (by decide +kernel)
    libcFreeAtom_align (atom_decode_of_word 0x910003fd#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x20) (rb' := rb8)
    (by
      ct_eval
      simp only [rb8, rb7, show BitVec.zeroExtend 64 0#12 = 0#64 by decide, BitVec.add_zero,
        lf_add pl 0x1c 0x20 4#64 (by decide)])
    (by decide) (by decide) (by decide) ?_
  -- +0x020: stp x19, x20, [sp, #0x10]
  refine cps_atom_writeAny_in hcode hmode (off := 0x20) (n := 16) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xa90153f3#32 (by decide +kernel) (by decode_rfl))
    (by sp_chk_unfold; exact hspF_chk)
    (ea := spFree + 0x10#64) (newBs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20)
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x24) (rb' := rb8)
    (by
      ct_eval
      simp only [rb8, rb7, rb2, hin_x19, hin_x20,
        lf_add pl 0x20 0x24 4#64 (by decide)])
    (by simp [leBytes64])
    (effs := [.memWrite (spFree + 0x10#64) 8, .memWrite (spFree + 0x18#64) 8])
    (by ct_eval; simp only [rb8, rb7, BitVec.add_assoc, show (0x10#64 : BitVec 64) + 8#64 = 0x18#64 by decide])
    (F := ptsTo spFree .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsToAny (spFree + 0x20#64) 8 ∗ ptsToAny (spFree + 0x28#64) 8 ∗ Htail0)
    (by sep_perm)
    (H' := ptsTo spFree .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (spFree + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToAny (spFree + 0x20#64) 8 ∗ ptsToAny (spFree + 0x28#64) 8 ∗ Htail0)
    (by sep_perm) ?_
  -- +0x024: str x21, [sp, #0x20]
  let Hrest1 : SepProp := LibcFreeSavedStack rb0.sp rb0 ∗ Htail0
  refine cps_atom_writeAny_in hcode hmode (off := 0x24) (n := 8) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xf90013f5#32 (by decide +kernel) (by decode_rfl))
    (by sp_chk_unfold; exact hspF_chk)
    (ea := spFree + 0x20#64) (newBs := leBytes64 rb0.x21)
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x28) (rb' := rb8)
    (by
      ct_eval
      simp only [rb8, rb7, rb2, hin_x21,
        lf_add pl 0x24 0x28 4#64 (by decide)])
    (by simp [leBytes64])
    (effs := [.memWrite (spFree + 0x20#64) 8])
    (by ct_eval)
    (F := ptsTo spFree .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (spFree + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToAny (spFree + 0x28#64) 8 ∗ Htail0)
    (by sep_perm)
    (H' := Hrest1)
    (by unfold Hrest1 LibcFreeSavedStack ptsToU64; dsimp only [spFree]; sep_perm) ?_
  -- +0x028: ldurb w3, [x0, #-0x4]
  let rb11 : MachineRegs := { rb8 with x3 := 0#64 }
  refine cps_atom_read_in hcode hmode (off := 0x28) (dq := .full) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x385fc003#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := rawPtr - 4#64) (width := 1)
    (by ct_eval; simp only [rb8, rb7, rb2, hin_x0, bv64_add_neg4, rawPtr])
    (bs := [0#8]) rfl
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x2c) (rb' := rb11)
    (by ct_eval; simp only [rb11, lf_add pl 0x28 0x2c 4#64 (by decide)]; rfl)
    (effs := [.memRead (rawPtr - 4#64) 1])
    (by ct_eval; simp only [rb8, rb7, rb2, hin_x0, bv64_add_neg4, rawPtr]) (by decide)
    ⟨_, by unfold Hrest1 Htail0 ptsToU8; sep_perm⟩ ?_
  -- +0x02c: ldurb w2, [x0, #-0x3]
  let rb12 : MachineRegs := { rb11 with x2 := tag.zeroExtend 64 }
  refine cps_atom_read_in hcode hmode (off := 0x2c) (dq := .full) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x385fd002#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := rawPtr - 3#64) (width := 1)
    (by ct_eval; simp only [rb11, rb8, rb7, rb2, hin_x0, bv64_add_neg3, rawPtr])
    (bs := [tag]) rfl
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x30) (rb' := rb12)
    (by
      ct_eval
      simp only [List.getD_cons_zero, rb12, bv_zext64_tr32_zext64_b8,
        lf_add pl 0x2c 0x30 4#64 (by decide)])
    (effs := [.memRead (rawPtr - 3#64) 1])
    (by ct_eval; simp only [rb11, rb8, rb7, rb2, hin_x0, bv64_add_neg3, rawPtr]) (by decide)
    ⟨_, by unfold Hrest1 Htail0 ptsToU8; sep_perm⟩ ?_
  -- +0x030: ldurh w4, [x0, #-0x2]
  have hst_mod : stride % 16 = 0 := hstr.2.2.1
  have hst_hi : stride ≤ 131056 := hstr.2.1
  have hoff_le : 16 * off' ≤ stride - 4 - n := hremP.1
  have hoff_lt : off' < stride / 16 := by omega
  have hsum_u16 : stride / 16 + off' < 65536 := by omega
  let rb13 : MachineRegs := { rb12 with x4 := BitVec.ofNat 64 (stride / 16 + off') }
  refine cps_atom_read_in hcode hmode (off := 0x30) (dq := .full) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x785fe004#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := rawPtr - 2#64) (width := 2)
    (by ct_eval; simp only [rb12, rb11, rb8, rb7, rb2, hin_x0, bv64_add_neg2, rawPtr])
    (bs := leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) (by simp [leBytes16])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x34) (rb' := rb13)
    (by
      ct_eval
      simp only [rb13, decodeMem_u16, bv16_ofNat_zext64 hsum_u16,
        bv64_zext_tr32_ofNat (by omega : stride / 16 + off' < 2 ^ 32),
        lf_add pl 0x30 0x34 4#64 (by decide)])
    (effs := [.memRead (rawPtr - 2#64) 2])
    (by ct_eval; simp only [rb12, rb11, rb8, rb7, rb2, hin_x0, bv64_add_neg2, rawPtr]) (by decide)
    ⟨_, by unfold Hrest1 Htail0; sep_perm⟩ ?_
  -- +0x034: and w20, w2, #0x1f (w20 := 1)
  have htag_and :
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (tag.zeroExtend 64)) &&& 0x1f0000001f#64)) = 1#64 := by
    dsimp only [tag, allocHdrTag]; split <;> decide
  let rb14 : MachineRegs := { rb13 with x20 := 1#64 }
  refine cps_atom_pure hcode hmode (off := 0x34) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x12001054#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x38) (rb' := rb14)
    (by
      ct_eval
      simp only [rb14, rb13, rb12, htag_and,
        lf_add pl 0x34 0x38 4#64 (by decide)]
      rfl)
    (by decide) (by decide) (by decide) ?_
  -- +0x038: cbz w3, +0x60 (taken)
  refine cps_atom_condBr hcode hmode (off := 0x38) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x34000143#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x60) (rb' := rb14) (taken := true)
    (by
      ct_eval
      simp only [rb14, rb13, rb12, rb11,
        show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) == 0#64) = true by decide, ↓reduceIte,
        lf_add pl 0x38 0x60 0x28#64 (by decide)])
    (by simp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, eff_readGpr_3, rb14, rb13, rb12, rb11]; rfl)
    (by decide) (by decide) ?_
  -- +0x060..+0x06c: lsl w3, w4, #4; mov x5, #-0x10; sub x3, x5, w3, sxtw; add x6, x0, x3
  have hlsl_eq :
      evalBitfield .W32 .UBFM 0#64 (BitVec.ofNat 64 (stride / 16 + off')) 28 27 =
        BitVec.ofNat 64 (stride + 16 * off') := by
    rw [evalBitfield_lsl32_4]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : stride / 16 + off' < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : stride / 16 + off' < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (stride / 16 + off') * 2 ^ 4 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (stride / 16 + off') * 2 ^ 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : stride + 16 * off' < 2 ^ 64)]
    omega
  have hsxtw_eq : extendVal .W64 (BitVec.ofNat 64 (stride + 16 * off')) .SXTW 0 =
      BitVec.ofNat 64 (stride + 16 * off') :=
    extendVal_sxtw0_ofNat (by omega)
  let x3Off : BitVec 64 := 0xfffffffffffffff0#64 - BitVec.ofNat 64 (stride + 16 * off')
  have hgrp_eq : rawPtr + x3Off = group :=
    bv64_group_of_rawPtr group stride off'
  let rb25 : MachineRegs := { rb14 with x3 := BitVec.ofNat 64 (stride + 16 * off') }
  let rb26 : MachineRegs := { rb25 with x5 := 0xfffffffffffffff0#64 }
  let rb27 : MachineRegs := { rb26 with x3 := x3Off }
  let rb28 : MachineRegs := { rb27 with x6 := group }
  refine cps_atom_pureSeq hcode hmode (off := 0x60) (n := 4) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0x531c6c83#32, 0x928001e5#32, 0xcb23c0a3#32, 0x8b030006#32]
      (by decide +kernel) (by decode_rfl)) (rb' := rb28)
    (by
      refine evalPureInstrs_cons (rb1 := rb25) ?_
        (evalPureInstrs_cons (rb1 := rb26) ?_
          (evalPureInstrs_cons (rb1 := rb27) ?_
            (evalPureInstrs_cons (rb1 := rb28) ?_ evalPureInstrs_nil)))
      · ct_eval
        simp only [rb25, rb14, rb13, rb12, rb11,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 by decide,
          bv64_zext_tr32_ofNat (by omega : stride / 16 + off' < 2 ^ 32), hlsl_eq,
          bv64_zext_tr32_ofNat (by omega : stride + 16 * off' < 2 ^ 32)]
      · ct_eval; rfl
      · ct_eval; simp only [rb27, rb26, rb25, hsxtw_eq, x3Off]
      · ct_eval; simp only [rb28, rb27, rb26, rb25, rb14, rb13, rb12, rb11, rb8, rb7, rb2, hin_x0, rawPtr, hgrp_eq]) ?_
  -- Finish Stage 1a at +0x070
  rw [show pl.atomAddr libc_freeAtom.id + 0#64 + 0x70#64 =
      pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 (0x60 + 4 * 4) by
    rw [BitVec.add_zero]]
  refine cps_finish_trace
    (ct2 := ct0 ++ libcFreeFastStage1aCtDelta pl group n off rb0.sp)
    (by
      unfold libcFreeFastStage1aCtDelta
      dsimp only [rawPtr, spFree]
      simp only [BitVec.add_zero, List.append_assoc, List.cons_append, List.nil_append]) ?_
  have hrbMid :
      rb28.x0 = rawPtr ∧ rb28.x2 = tag.zeroExtend 64 ∧
      rb28.x3 = x3Off ∧ rb28.x4 = BitVec.ofNat 64 (stride / 16 + off') ∧
      rb28.x6 = group ∧ rb28.x20 = 1#64 ∧
      rb28.x22 = rb0.x22 ∧ rb28.x23 = rb0.x23 ∧ rb28.x24 = rb0.x24 ∧
      rb28.x25 = rb0.x25 ∧ rb28.x26 = rb0.x26 ∧ rb28.x27 = rb0.x27 ∧
      rb28.x28 = rb0.x28 ∧ rb28.sp = spFree ∧ rb28.simd = rbIn.simd :=
    ⟨hin_x0, rfl, rfl, rfl, rfl, rfl,
     hin_x22, hin_x23, hin_x24, hin_x25, hin_x26, hin_x27, hin_x28, rfl, rfl⟩
  refine Entails.trans (by unfold Hrest1 Htail0; sep_perm :
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage1aCtDelta pl group n off rb0.sp) ∗
        regsOwn rb28 ∗ Hrest1) ⊢
      (ctx ∗ (allocTrace m (ct0 ++ libcFreeFastStage1aCtDelta pl group n off rb0.sp) ∗
        (LibcFreeSavedStack rb0.sp rb0 ∗ Htail0)) ∗ regsOwn rb28)) ?_
  exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (entails_exists_regs rb28 hrbMid))

private theorem libcFree_fast_stage1b_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hsym_ctx : pl.symAddr "__malloc_context" = pl.atomAddr malloc_contextAtom.id)
    (hva : AllocArenaValid arenaBase metaAddr group (mallocngSizeClass n))
    (hin_x0 : rbIn.x0 = allocRawPtr group n off)
    (hin_x2 : rbIn.x2 = (allocHdrTag n off).zeroExtend 64)
    (hin_x3 : rbIn.x3 = 0xfffffffffffffff0#64 -
        BitVec.ofNat 64 (mallocngStride (mallocngSizeClass n) + 16 * (nextAllocOff n off).toNat))
    (hin_x4 : rbIn.x4 = BitVec.ofNat 64 (mallocngStride (mallocngSizeClass n) / 16 + (nextAllocOff n off).toNat))
    (hin_x6 : rbIn.x6 = group)
    (hin_x20 : rbIn.x20 = 1#64)
    (hin_x22 : rbIn.x22 = rb0.x22) (hin_x23 : rbIn.x23 = rb0.x23) (hin_x24 : rbIn.x24 = rb0.x24)
    (hin_x25 : rbIn.x25 = rb0.x25) (hin_x26 : rbIn.x26 = rb0.x26) (hin_x27 : rbIn.x27 = rb0.x27)
    (hin_x28 : rbIn.x28 = rb0.x28) (hin_sp : rbIn.sp = rb0.sp - 0x30#64) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let off' := (nextAllocOff n off).toNat
    let rawPtr := allocRawPtr group n off
    let tag := allocHdrTag n off
    let spFree := rb0.sp - 0x30#64
    ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + 0x70#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        allocGlobalsOwn pl metaAddr sc dq ∗
        allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ H)
      (pl.atomAddr libc_freeAtom.id + 0x100#64)
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage1bCtDelta pl arenaBase metaAddr group) ∗
        (allocGlobalsOwn pl metaAddr sc dq ∗
         allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ H) ∗
        ∃ₛ rbOut, ⌜rbOut.x0 = rawPtr ∧
                   rbOut.x2 = tag.zeroExtend 64 ∧
                   rbOut.x4 = BitVec.ofNat 64 (stride / 16 + off') ∧
                   rbOut.x5 = group ∧
                   rbOut.x9 = 2#64 ∧
                   rbOut.x19 = metaAddr ∧
                   rbOut.x20 = 1#64 ∧
                   rbOut.x22 = rb0.x22 ∧ rbOut.x23 = rb0.x23 ∧ rbOut.x24 = rb0.x24 ∧
                   rbOut.x25 = rb0.x25 ∧ rbOut.x26 = rb0.x26 ∧ rbOut.x27 = rb0.x27 ∧
                   rbOut.x28 = rb0.x28 ∧ rbOut.sp = spFree ∧ rbOut.simd = rbIn.simd⌝ ∗
          regsOwn rbOut) := by
  intro sc stride off' rawPtr tag spFree
  have hpage_mask : (metaAddr &&& 0xfffffffffffff000#64) = arenaBase := hva.2.2.2.2.1
  have hgrp_eq : rawPtr + rbIn.x3 = group := by
    rw [hin_x3]; exact bv64_group_of_rawPtr group stride off'
  let Hrest1b : SepProp :=
    allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ H
  -- +0x070: ldr x19, [x0, x3] (group -> metaAddr)
  obtain ⟨Fm0, hFm0⟩ := allocMetaOwn_focus_groupMeta arenaBase metaAddr group sc 4#32
  let rb29 : MachineRegs := { rbIn with x19 := metaAddr }
  refine cps_atom_read_in hcode hmode (off := 0x70) (dq := .full) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xf8636813#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := group) (width := 8)
    (by ct_eval; simp only [hin_x0, rawPtr, extendVal_uxtx0, hgrp_eq])
    (bs := leBytes64 metaAddr) (by simp [leBytes64])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x74) (rb' := rb29)
    (by ct_eval; simp only [rb29, decodeMem_u64, lf_add pl 0x70 0x74 4#64 (by decide)])
    (effs := [.memRead group 8])
    (by ct_eval; simp only [hin_x0, rawPtr, extendVal_uxtx0, hgrp_eq])
    (by decide) ⟨_, by rw [hFm0]; unfold ptsToU64; sep_perm⟩ ?_
  -- +0x074: ldr x5, [x19, #0x10] (meta->mem = group)
  obtain ⟨Fm1, hFm1⟩ := allocMetaOwn_focus_mem arenaBase metaAddr group sc 4#32
  let rb30 : MachineRegs := { rb29 with x5 := group }
  refine cps_atom_read_in hcode hmode (off := 0x74) (dq := .full) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xf9400a65#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := metaAddr + 0x10#64) (width := 8) (by ct_eval; rfl)
    (bs := leBytes64 group) (by simp [leBytes64])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x78) (rb' := rb30)
    (by ct_eval; simp only [rb30, decodeMem_u64, lf_add pl 0x74 0x78 4#64 (by decide)])
    (effs := [.memRead (metaAddr + 0x10#64) 8]) (by ct_eval; rfl) (by decide)
    ⟨_, by rw [hFm1]; unfold ptsToU64; sep_perm⟩ ?_
  -- +0x078: cmp x6, x5
  let rb31 : MachineRegs := { rb30 with pstate := subPState group group }
  refine cps_atom_pure hcode hmode (off := 0x78) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xeb0500df#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x7c) (rb' := rb31)
    (by ct_eval; simp only [rb31, rb30, rb29, hin_x6, subPState, lf_add pl 0x78 0x7c 4#64 (by decide)])
    (by decide) (by decide) (by decide) ?_
  -- +0x07c: b.eq +0x8c (taken)
  refine cps_atom_condBr hcode hmode (off := 0x7c) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54000080#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x8c) (rb' := rb31) (taken := true)
    (by
      ct_eval
      simp only [rb31, conditionHolds_EQ_subPState, beq_self_eq_true, ↓reduceIte,
        lf_add pl 0x7c 0x8c 0x10#64 (by decide)])
    (by simp only [condBrTaken?, rb31, conditionHolds_EQ_subPState, beq_self_eq_true])
    (by decide) (by decide) ?_
  -- +0x08c: ldrb w7, [x19, #0x20]
  obtain ⟨Fm2, hFm2⟩ := allocMetaOwn_focus_flags arenaBase metaAddr group sc 4#32
  let fl8 : BitVec 64 := ((allocMetaFlags sc).truncate 8).zeroExtend 64
  let rb36 : MachineRegs := { rb31 with x7 := fl8 }
  refine cps_atom_read_in hcode hmode (off := 0x8c) (dq := .full) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x39408267#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := metaAddr + 0x20#64) (width := 1) (by ct_eval; rfl)
    (bs := [(allocMetaFlags sc).truncate 8]) rfl
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x90) (rb' := rb36)
    (by
      ct_eval
      simp only [List.getD_cons_zero, rb36, fl8, bv_zext64_tr32_zext64_b8,
        lf_add pl 0x8c 0x90 4#64 (by decide)])
    (effs := [.memRead (metaAddr + 0x20#64) 1]) (by ct_eval; rfl) (by decide)
    ⟨_, by rw [hFm2, ptsToU64_split_lo8]; sep_perm⟩ ?_
  -- +0x090..+0x098: and w3, w7, #0x1f; cmp w20, w3; ubfx x9, x7, #0, #5
  have hfl_and :
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 fl8) &&& 0x1f0000001f#64)) = 2#64 :=
    allocMetaFlags_lo8_and1f sc
  have hfl_ubfx : evalBitfield .W64 .UBFM rb31.x9 fl8 0 4 = 2#64 :=
    allocMetaFlags_lo8_ubfx sc rb31.x9
  let rb37 : MachineRegs := { rb36 with x3 := 2#64 }
  let rb38 : MachineRegs := { rb37 with pstate := subPState 1#32 2#32 }
  let rb39 : MachineRegs := { rb38 with x9 := 2#64 }
  refine cps_atom_pureSeq hcode hmode (off := 0x90) (n := 3) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0x120010e3#32, 0x6b03029f#32, 0xd34010e9#32]
      (by decide +kernel) (by decode_rfl)) (rb' := rb39)
    (by
      refine evalPureInstrs_cons (rb1 := rb37) ?_
        (evalPureInstrs_cons (rb1 := rb38) ?_
          (evalPureInstrs_cons (rb1 := rb39) ?_ evalPureInstrs_nil))
      · ct_eval; simp only [rb37, rb36, hfl_and]; rfl
      · ct_eval; simp only [rb38, rb37, rb36, rb31, rb30, rb29, hin_x20, subPState]; rfl
      · ct_eval; simp only [rb39, rb38, rb37, rb36, hfl_ubfx]) ?_
  -- +0x09c: b.le +0xac (taken: 1 ≤ 2)
  refine cps_atom_condBr hcode hmode (off := 0x9c) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x5400008d#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xac) (rb' := rb39) (taken := true)
    (by
      ct_eval
      simp only [rb39, rb38, conditionHolds_LE_subPState,
        show BitVec.sle 1#32 2#32 = true by decide, ↓reduceIte,
        lf_add pl 0x9c 0xac 0x10#64 (by decide)])
    (by simp only [condBrTaken?, rb39, rb38, conditionHolds_LE_subPState]; decide)
    (by decide) (by decide) ?_
  -- +0x0ac: ldr w3, [x19, #0x18] (avail_mask = 0#32)
  obtain ⟨Fm3, hFm3⟩ := allocMetaOwn_focus_avail arenaBase metaAddr group sc 4#32
  let rb44 : MachineRegs := { rb39 with x3 := 0#64 }
  refine cps_atom_read_in hcode hmode (off := 0xac) (dq := .full) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xb9401a63#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := metaAddr + 0x18#64) (width := 4) (by ct_eval; rfl)
    (bs := leBytes32 0#32) (by simp [leBytes32])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xb0) (rb' := rb44)
    (by ct_eval; simp only [rb44, decodeMem_u32, lf_add pl 0xac 0xb0 4#64 (by decide)]; rfl)
    (effs := [.memRead (metaAddr + 0x18#64) 4]) (by ct_eval; rfl) (by decide)
    ⟨_, by rw [hFm3]; unfold ptsToU32; sep_perm⟩ ?_
  -- +0x0b0: lsr w3, w3, w20 (0 >>> 1 = 0)
  refine cps_atom_pure hcode hmode (off := 0xb0) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x1ad42463#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xb4) (rb' := rb44)
    (by
      ct_eval
      simp only [rb44, rb39, rb38, rb37, rb36, rb31, rb30, rb29, hin_x20,
        lf_add pl 0xb0 0xb4 4#64 (by decide)]
      rfl)
    (by decide) (by decide) (by decide) ?_
  -- +0x0b4: tbz w3, #0, +0xc4 (taken)
  refine cps_atom_condBr hcode hmode (off := 0xb4) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x36000083#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xc4) (rb' := rb44) (taken := true)
    (by
      ct_eval
      simp only [rb44, show ((0#64 : BitVec 64).getLsbD 0 == false) = true by decide, ↓reduceIte,
        lf_add pl 0xb4 0xc4 0x10#64 (by decide)])
    (by simp only [condBrTaken?, MachineRegs.readReg64, eff_readGpr_3, rb44]; decide)
    (by decide) (by decide) ?_
  -- +0x0c4: ldr w3, [x19, #0x1c] (freed_mask = 4#32)
  obtain ⟨Fm4, hFm4⟩ := allocMetaOwn_focus_freed arenaBase metaAddr group sc
  let rb50 : MachineRegs := { rb44 with x3 := 4#64 }
  refine cps_atom_read_in hcode hmode (off := 0xc4) (dq := .full) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xb9401e63#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := metaAddr + 0x1c#64) (width := 4) (by ct_eval; rfl)
    (bs := leBytes32 4#32) (by simp [leBytes32])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xc8) (rb' := rb50)
    (by ct_eval; simp only [rb50, decodeMem_u32, lf_add pl 0xc4 0xc8 4#64 (by decide)]; rfl)
    (effs := [.memRead (metaAddr + 0x1c#64) 4]) (by ct_eval; rfl) (by decide)
    ⟨_, by rw [hFm4 4#32]; unfold ptsToU32; sep_perm⟩ ?_
  -- +0x0c8: lsr w3, w3, w20 (4 >>> 1 = 2)
  let rb51 : MachineRegs := { rb50 with x3 := 2#64 }
  refine cps_atom_pure hcode hmode (off := 0xc8) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x1ad42463#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xcc) (rb' := rb51)
    (by
      ct_eval
      simp only [rb51, rb50, rb44, rb39, rb38, rb37, rb36, rb31, rb30, rb29, hin_x20,
        lf_add pl 0xc8 0xcc 4#64 (by decide)]
      rfl)
    (by decide) (by decide) (by decide) ?_
  -- +0x0cc: tbz w3, #0, +0xdc (taken)
  refine cps_atom_condBr hcode hmode (off := 0xcc) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x36000083#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xdc) (rb' := rb51) (taken := true)
    (by
      ct_eval
      simp only [rb51, show ((2#64 : BitVec 64).getLsbD 0 == false) = true by decide, ↓reduceIte,
        lf_add pl 0xcc 0xdc 0x10#64 (by decide)])
    (by simp only [condBrTaken?, MachineRegs.readReg64, eff_readGpr_3, rb51]; decide)
    (by decide) (by decide) ?_
  -- +0x0dc: and x3, x19, #~0xfff (x3 := arenaBase)
  let rb56 : MachineRegs := { rb51 with x3 := arenaBase }
  refine cps_atom_pure hcode hmode (off := 0xdc) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x9274ce63#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xe0) (rb' := rb56)
    (by
      ct_eval
      simp only [rb56, rb51, rb50, rb44, rb39, rb38, rb37, rb36, rb31, rb30, rb29, hpage_mask,
        lf_add pl 0xdc 0xe0 4#64 (by decide)])
    (by decide) (by decide) (by decide) ?_
  -- +0x0e0: adrp x6, __malloc_context
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  have hrel_e0 : relocSiteAt libc_freeAtom.relocs 0xe0 =
      some { offset := 0xe0, kind := .adrpHi21, target := .sym "__malloc_context" false, addend := 0 } := by
    decide +kernel
  refine cps_atom_single_adrp hcode hmode (off := 0xe0) hrel_e0 (by decide)
    (by decide +kernel) (by decide +kernel) libcFreeAtom_align ?_
  have hreg_e0 : Reg.fromZRBits ((word32OfBytesLE libc_freeAtom.bytes 0xe0).extractLsb' 0 5) = .x6 := by
    decide +kernel
  have htgt_ctx : pl.resolveTarget (.sym "__malloc_context" false) 0 = ctxAddr := by
    rw [LinkPlacement.resolveTarget_zero]; exact hsym_ctx
  rw [hreg_e0, htgt_ctx]
  -- +0x0e4: ldr x6, [x6, :lo12:__malloc_context] (ctx.secret = 0#64)
  let rb57 : MachineRegs := { rb56 with x6 := Arm64.Obj.pageOf ctxAddr }
  change ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xe4)
    (ctx ∗ allocTrace m _ ∗ regsOwn rb57 ∗ Hrest1b) _ _
  have hrel_e4 : relocSiteAt libc_freeAtom.relocs 0xe4 =
      some { offset := 0xe4, kind := .ldst64Lo12, target := .sym "__malloc_context" false, addend := 0 } := by
    decide +kernel
  have hw_e4 : word32OfBytesLE libc_freeAtom.bytes 0xe4 = 0xf94000c6#32 := by decide +kernel
  have hdec_e4 : decodeLo12MemWord? 3 (word32OfBytesLE libc_freeAtom.bytes 0xe4)
      (pl.resolveTarget (.sym "__malloc_context" false) 0) =
      some (.ldr .W64 .X64 false .x6 (.Offset .x6 (ctxAddr &&& 0xfff#64))) := by
    rw [hw_e4, htgt_ctx]; rfl
  have hpage_lo12_ctx : Arm64.Obj.pageOf ctxAddr + (ctxAddr &&& 0xfff#64) = ctxAddr :=
    AtomSep.Pure.pageOf_add_lo12Of ctxAddr
  obtain ⟨Fg0, hFg0⟩ := allocGlobalsOwn_focus_secret pl metaAddr sc dq
  let rb58 : MachineRegs := { rb57 with x6 := 0#64 }
  refine cps_atom_ldst64Lo12_read_in hcode hmode (off := 0xe4) (dq := dq) hrel_e4 (by decide)
    (by decide +kernel) libcFreeAtom_align hdec_e4 rfl
    (ea := ctxAddr)
    (by ct_eval; simp only [rb57, hpage_lo12_ctx])
    (bs := leBytes64 0#64) (by simp [leBytes64])
    (rb' := rb58)
    (by ct_eval; simp only [rb58, decodeMem_u64, lf_add pl 0xe4 0xe8 4#64 (by decide)])
    (effs := [.memRead ctxAddr 8])
    (by ct_eval; simp only [rb57, hpage_lo12_ctx])
    rfl ⟨_, by unfold Hrest1b; rw [hFg0]; unfold ptsToU64; sep_perm⟩ ?_
  -- +0x0e8: ldr x3, [x3] (meta_area.check = 0#64)
  obtain ⟨Fm5, hFm5⟩ := allocMetaOwn_focus_check arenaBase metaAddr group sc 4#32
  let rb59 : MachineRegs := { rb58 with x3 := 0#64 }
  refine cps_atom_read_in hcode hmode (off := 0xe8) (dq := .full) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xf9400063#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := arenaBase) (width := 8)
    (by ct_eval; simp only [rb58, rb57, rb56, BitVec.add_zero])
    (bs := leBytes64 0#64) (by simp [leBytes64])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xec) (rb' := rb59)
    (by ct_eval; simp only [rb59, decodeMem_u64, lf_add pl 0xe8 0xec 4#64 (by decide)])
    (effs := [.memRead arenaBase 8])
    (by ct_eval; simp only [rb58, rb57, rb56, BitVec.add_zero]) (by decide)
    ⟨_, by unfold Hrest1b; rw [hFm5]; unfold ptsToU64; sep_perm⟩ ?_
  -- +0x0ec: cmp x3, x6
  let rb60 : MachineRegs := { rb59 with pstate := subPState 0#64 0#64 }
  refine cps_atom_pure hcode hmode (off := 0xec) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xeb06007f#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0xf0) (rb' := rb60)
    (by ct_eval; simp only [rb60, rb59, rb58, subPState, lf_add pl 0xec 0xf0 4#64 (by decide)])
    (by decide) (by decide) (by decide) ?_
  -- +0x0f0: b.eq +0x100 (taken)
  refine cps_atom_condBr hcode hmode (off := 0xf0) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54000080#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x100) (rb' := rb60) (taken := true)
    (by
      ct_eval
      simp only [rb60, conditionHolds_EQ_subPState, beq_self_eq_true, ↓reduceIte,
        lf_add pl 0xf0 0x100 0x10#64 (by decide)])
    (by simp only [condBrTaken?, rb60, conditionHolds_EQ_subPState, beq_self_eq_true])
    (by decide) (by decide) ?_
  -- Finish Stage 1b at +0x100
  refine cps_finish_trace
    (ct2 := ct0 ++ libcFreeFastStage1bCtDelta pl arenaBase metaAddr group)
    (by
      unfold libcFreeFastStage1bCtDelta
      dsimp only [ctxAddr]
      simp only [List.append_assoc, List.cons_append, List.nil_append]) ?_
  have hrbOut :
      rb60.x0 = rawPtr ∧ rb60.x2 = tag.zeroExtend 64 ∧
      rb60.x4 = BitVec.ofNat 64 (stride / 16 + off') ∧ rb60.x5 = group ∧
      rb60.x9 = 2#64 ∧ rb60.x19 = metaAddr ∧ rb60.x20 = 1#64 ∧
      rb60.x22 = rb0.x22 ∧ rb60.x23 = rb0.x23 ∧ rb60.x24 = rb0.x24 ∧
      rb60.x25 = rb0.x25 ∧ rb60.x26 = rb0.x26 ∧ rb60.x27 = rb0.x27 ∧
      rb60.x28 = rb0.x28 ∧ rb60.sp = spFree ∧ rb60.simd = rbIn.simd :=
    ⟨hin_x0, hin_x2, hin_x4, rfl, rfl, rfl, hin_x20,
     hin_x22, hin_x23, hin_x24, hin_x25, hin_x26, hin_x27, hin_x28, hin_sp, rfl⟩
  refine Entails.trans (by unfold Hrest1b; sep_perm :
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage1bCtDelta pl arenaBase metaAddr group) ∗
        regsOwn rb60 ∗ Hrest1b) ⊢
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage1bCtDelta pl arenaBase metaAddr group) ∗
        (allocGlobalsOwn pl metaAddr sc dq ∗
         allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ H) ∗ regsOwn rb60)) ?_
  exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (entails_exists_regs rb60 hrbOut)))

/-- Mode-polymorphic (`AllocEffMode`: `.ct` or `.erased`) proof of fast-path `__libc_free`
    Stage 1 (`+0x000 → +0x100`), verifying non-null aligned `rawPtr`, saving the 48-byte
    stack frame, validating header/group/meta fields, and checking `meta_area.check == ctx.secret`
    via `cps_atom_single_adrp` + `cps_atom_ldst64Lo12_read`. -/
public theorem libcFree_fast_stage1_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hsym_ctx : pl.symAddr "__malloc_context" = pl.atomAddr malloc_contextAtom.id)
    (hva : AllocArenaValid arenaBase metaAddr group (mallocngSizeClass n))
    (hsp : rb0.sp.toNat % 16 = 0)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hin_x0 : rbIn.x0 = allocRawPtr group n off)
    (hin_x19 : rbIn.x19 = rb0.x19) (hin_x20 : rbIn.x20 = rb0.x20) (hin_x21 : rbIn.x21 = rb0.x21)
    (hin_x22 : rbIn.x22 = rb0.x22) (hin_x23 : rbIn.x23 = rb0.x23) (hin_x24 : rbIn.x24 = rb0.x24)
    (hin_x25 : rbIn.x25 = rb0.x25) (hin_x26 : rbIn.x26 = rb0.x26) (hin_x27 : rbIn.x27 = rb0.x27)
    (hin_x28 : rbIn.x28 = rb0.x28) (hin_x29 : rbIn.x29 = rb0.x29) (hin_x30 : rbIn.x30 = rb0.x30)
    (hin_sp : rbIn.sp = rb0.sp) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let off' := (nextAllocOff n off).toNat
    let rawPtr := allocRawPtr group n off
    let tag := allocHdrTag n off
    let spFree := rb0.sp - 0x30#64
    ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        ptsToAny spFree 0x30 ∗ allocGlobalsOwn pl metaAddr sc dq ∗
        allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
        ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full tag ∗
        ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗ H)
      (pl.atomAddr libc_freeAtom.id + 0x100#64)
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage1CtDelta pl arenaBase metaAddr group n off rb0.sp) ∗
        (LibcFreeSavedStack rb0.sp rb0 ∗ allocGlobalsOwn pl metaAddr sc dq ∗
         allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
         ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full tag ∗
         ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗ H) ∗
        ∃ₛ rbOut, ⌜rbOut.x0 = rawPtr ∧
                   rbOut.x2 = tag.zeroExtend 64 ∧
                   rbOut.x4 = BitVec.ofNat 64 (stride / 16 + off') ∧
                   rbOut.x5 = group ∧
                   rbOut.x9 = 2#64 ∧
                   rbOut.x19 = metaAddr ∧
                   rbOut.x20 = 1#64 ∧
                   rbOut.x22 = rb0.x22 ∧ rbOut.x23 = rb0.x23 ∧ rbOut.x24 = rb0.x24 ∧
                   rbOut.x25 = rb0.x25 ∧ rbOut.x26 = rb0.x26 ∧ rbOut.x27 = rb0.x27 ∧
                   rbOut.x28 = rb0.x28 ∧ rbOut.sp = spFree ∧ rbOut.simd = rbIn.simd⌝ ∗
          regsOwn rbOut) := by
  intro sc stride off' rawPtr tag spFree
  refine reachesEffAt_bind_exists_regs
    (libcFree_fast_stage1a_m_ok hcode hmode hva hsp hlo hhi hn8 hin_x0
      hin_x19 hin_x20 hin_x21 hin_x22 hin_x23 hin_x24 hin_x25 hin_x26 hin_x27 hin_x28
      hin_x29 hin_x30 hin_sp) ?_
  intro rbMid hMid
  rcases hMid with ⟨hx0, hx2, hx3, hx4, hx6, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hspM, hsimdM⟩
  have h1b := libcFree_fast_stage1b_m_ok (m := m) (onExit := onExit) (ctx := ctx) (dq := dq)
    (H := LibcFreeSavedStack rb0.sp rb0 ∗ ptsToU8 (rawPtr - 4#64) .full 0#8 ∗
      ptsToU8 (rawPtr - 3#64) .full tag ∗
      ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗ H)
    (ct0 := ct0 ++ libcFreeFastStage1aCtDelta pl group n off rb0.sp)
    hcode hmode hsym_ctx hva hx0 hx2 hx3 hx4 hx6 hx20
    hx22 hx23 hx24 hx25 hx26 hx27 hx28 hspM
  have hdelta :
      ct0 ++ libcFreeFastStage1aCtDelta pl group n off rb0.sp ++
        libcFreeFastStage1bCtDelta pl arenaBase metaAddr group =
      ct0 ++ libcFreeFastStage1CtDelta pl arenaBase metaAddr group n off rb0.sp := by
    unfold libcFreeFastStage1aCtDelta libcFreeFastStage1bCtDelta libcFreeFastStage1CtDelta
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hdelta, hsimdM] at h1b
  exact ReachesEffAt.conseq (by sep_perm) h1b (by sep_perm)

/-! ## 4. Stage 2: `__libc_free + 0x100 → +0x1bc` -/

private theorem mallocngStride_div16 (sc : Fin 48) :
    mallocngStride sc / 16 = Pure.sizeClassUnits sc.val := by
  unfold mallocngStride Pure.sizeClassStride
  change (Pure.sizeClassUnits sc.val * 16) / 16 = Pure.sizeClassUnits sc.val
  exact Nat.mul_div_cancel _ (by decide)

private theorem bv32_sle_ofNat_lt {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have h1 : (BitVec.ofNat 32 a).toNat = a := by simp [BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 32 b).toNat = b := by simp [BitVec.toNat_ofNat]; omega
  rw [h1, h2]
  have hc1 : 2 * a < 2 ^ 32 := by omega
  have hc2 : 2 * b < 2 ^ 32 := by omega
  simp only [hc1, hc2, ↓reduceIte]
  by_cases h : a ≤ b <;> simp [h]

private theorem bv32_slt_ofNat_lt {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have h1 : (BitVec.ofNat 32 a).toNat = a := by simp [BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 32 b).toNat = b := by simp [BitVec.toNat_ofNat]; omega
  rw [h1, h2]
  have hc1 : 2 * a < 2 ^ 32 := by omega
  have hc2 : 2 * b < 2 ^ 32 := by omega
  simp only [hc1, hc2, ↓reduceIte]
  by_cases h : a < b <;> simp [h]

private theorem bv64_group10_add_slotEndOff (group : BitVec 64) (stride : Nat) :
    (group + 0x10#64) + BitVec.ofNat 64 (stride + (stride - 4)) =
      (group + 0x10#64 + BitVec.ofNat 64 stride) + BitVec.ofNat 64 (stride - 4) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

private def libcFreeFastStage2aCtDelta (pl : LinkPlacement) (metaAddr : BitVec 64) (n : Nat) :
    List Effect :=
  let lf := pl.atomAddr libc_freeAtom.id
  let roSc := pl.atomAddr malloc_size_classesAtom.id
  let sc := mallocngSizeClass n
  [.pc (lf + 0x100#64), .memRead (metaAddr + 0x20#64) 2] ++
  pcRangeEffects lf 0x104 2 ++
  [.pc (lf + 0x10c#64), .branch false] ++
  pcRangeEffects lf 0x110 2 ++
  [.pc (lf + 0x118#64), .memRead (roSc + BitVec.ofNat 64 (2 * sc.val)) 2] ++
  pcRangeEffects lf 0x11c 2 ++
  [.pc (lf + 0x124#64), .branch true] ++
  pcRangeEffects lf 0x134 2 ++
  [.pc (lf + 0x13c#64), .branch true,
   .pc (lf + 0x164#64), .memRead (metaAddr + 0x20#64) 8,
   .pc (lf + 0x168#64),
   .pc (lf + 0x16c#64), .branch true]

private def libcFreeFastStage2bCtDelta (pl : LinkPlacement)
    (group : BitVec 64) (n : Nat) (off : BitVec 8) : List Effect :=
  let lf := pl.atomAddr libc_freeAtom.id
  let roSc := pl.atomAddr malloc_size_classesAtom.id
  let sc := mallocngSizeClass n
  let slotEnd := allocSlotEnd group sc
  let rem := allocRem n off
  pcRangeEffects lf 0x310 2 ++
  [.pc (lf + 0x318#64), .memRead (roSc + BitVec.ofNat 64 (2 * sc.val)) 2] ++
  pcRangeEffects lf 0x31c 9 ++
  (if rem = 4 then
     [.pc (lf + 0x340#64), .branch true]
   else
     [.pc (lf + 0x340#64), .branch false,
      .pc (lf + 0x344#64),
      .pc (lf + 0x348#64), .branch true,
      .pc (lf + 0x190#64), .memRead (slotEnd - 4#64) 4,
      .pc (lf + 0x194#64),
      .pc (lf + 0x198#64), .branch true,
      .pc (lf + 0x1a8#64), .memRead (slotEnd - 5#64) 1,
      .pc (lf + 0x1ac#64), .branch true])

private theorem libcFree_fast_stage2a_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n : Nat} {off : BitVec 8}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hsym_sc : pl.symAddr "__malloc_size_classes" = pl.atomAddr malloc_size_classesAtom.id)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hin_x0 : rbIn.x0 = allocRawPtr group n off)
    (hin_x2 : rbIn.x2 = (allocHdrTag n off).zeroExtend 64)
    (hin_x4 : rbIn.x4 = BitVec.ofNat 64 (mallocngStride (mallocngSizeClass n) / 16 + (nextAllocOff n off).toNat))
    (hin_x5 : rbIn.x5 = group)
    (hin_x9 : rbIn.x9 = 2#64)
    (hin_x19 : rbIn.x19 = metaAddr)
    (hin_x20 : rbIn.x20 = 1#64)
    (hin_x22 : rbIn.x22 = rb0.x22) (hin_x23 : rbIn.x23 = rb0.x23) (hin_x24 : rbIn.x24 = rb0.x24)
    (hin_x25 : rbIn.x25 = rb0.x25) (hin_x26 : rbIn.x26 = rb0.x26) (hin_x27 : rbIn.x27 = rb0.x27)
    (hin_x28 : rbIn.x28 = rb0.x28) (hin_sp : rbIn.sp = rb0.sp - 0x30#64) :
    let sc := mallocngSizeClass n
    let rawPtr := allocRawPtr group n off
    let tag := allocHdrTag n off
    ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + 0x100#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ H)
      (pl.atomAddr libc_freeAtom.id + 0x310#64)
      (ctx ∗ (allocTrace m (ct0 ++ libcFreeFastStage2aCtDelta pl metaAddr n) ∗
        (allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ H)) ∗
        ∃ₛ rbMid, ⌜rbMid.x0 = rawPtr ∧
                   rbMid.x2 = tag.zeroExtend 64 ∧
                   rbMid.x5 = group ∧
                   rbMid.x8 = BitVec.ofNat 64 sc.val ∧
                   rbMid.x9 = 2#64 ∧
                   rbMid.x19 = metaAddr ∧
                   rbMid.x20 = 1#64 ∧
                   rbMid.x22 = rb0.x22 ∧ rbMid.x23 = rb0.x23 ∧ rbMid.x24 = rb0.x24 ∧
                   rbMid.x25 = rb0.x25 ∧ rbMid.x26 = rb0.x26 ∧ rbMid.x27 = rb0.x27 ∧
                   rbMid.x28 = rb0.x28 ∧ rbMid.sp = rb0.sp - 0x30#64 ∧ rbMid.simd = rbIn.simd⌝ ∗
          regsOwn rbMid) := by
  intro sc rawPtr tag
  have hsc1 : 1 ≤ sc.val := mallocngSizeClass_ge1 hlo hhi
  have hstr := mallocngStride_bounds sc hsc1
  have hremP := allocRem_props off hlo hhi hn8
  let stride := mallocngStride sc
  let off' := (nextAllocOff n off).toNat
  have hst_hi : stride ≤ 131056 := hstr.2.1
  have hst_mod : stride % 16 = 0 := hstr.2.2.1
  have hst_div : stride / 16 = Pure.sizeClassUnits sc.val := mallocngStride_div16 sc
  have hoff_le : 16 * off' ≤ stride - 4 - n := hremP.1
  have hoff_lt : off' < stride / 16 := by omega
  have hsc_lt48 : sc.val < 48 := sc.isLt
  -- +0x100: ldrh w3, [x19, #0x20]
  obtain ⟨Fm0, hFm0⟩ := allocMetaOwn_focus_flags arenaBase metaAddr group sc 4#32
  let fl16 : BitVec 64 := ((allocMetaFlags sc).truncate 16).zeroExtend 64
  have hfl16_zext : BitVec.zeroExtend 64 (BitVec.truncate 32 fl16) = fl16 := by
    have h : ∀ s : Fin 48,
        BitVec.zeroExtend 64 (BitVec.truncate 32 (((allocMetaFlags s).truncate 16).zeroExtend 64)) =
          ((allocMetaFlags s).truncate 16).zeroExtend 64 := by
      decide
    exact h sc
  let rb65 : MachineRegs := { rbIn with x3 := fl16 }
  refine cps_atom_read_in hcode hmode (off := 0x100) (dq := .full) (by decide)
    (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0x79404263#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := metaAddr + 0x20#64) (width := 2) (by ct_eval; simp only [hin_x19])
    (bs := leBytes16 ((allocMetaFlags sc).truncate 16)) (by simp [leBytes16])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x104) (rb' := rb65)
    (by
      ct_eval
      simp only [rb65, decodeMem_u16, hfl16_zext, fl16, lf_add pl 0x100 0x104 4#64 (by decide)])
    (effs := [.memRead (metaAddr + 0x20#64) 2]) (by ct_eval; simp only [hin_x19]) (by decide)
    ⟨_, by rw [hFm0, ptsToU64_split_lo16]; sep_perm⟩ ?_
  -- +0x104..+0x108: ubfx x8, x3, #6, #6; cmp w8, #0x2f
  have hubfx65 : evalBitfield .W64 .UBFM rb65.x8 fl16 6 11 = BitVec.ofNat 64 sc.val :=
    allocMetaFlags_lo16_ubfx sc rb65.x8
  let rb66 : MachineRegs := { rb65 with x8 := BitVec.ofNat 64 sc.val }
  let rb67 : MachineRegs := { rb66 with pstate := subPState (BitVec.ofNat 32 sc.val) 0x2f#32 }
  refine cps_atom_pureSeq hcode hmode (off := 0x104) (n := 2) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0xd3462c68#32, 0x7100bd1f#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb67)
    (by
      refine evalPureInstrs_cons (rb1 := rb66) ?_
        (evalPureInstrs_cons (rb1 := rb67) ?_ evalPureInstrs_nil)
      · ct_eval; simp only [rb66, rb65, hubfx65]
      · ct_eval
        simp only [rb67, rb66, bv64_tr32_ofNat, bv_tr32_zext64,
          show BitVec.truncate 32 (BitVec.zeroExtend 64 47#12) = 0x2f#32 by decide, subPState]) ?_
  -- +0x10c: b.hi +0x14c (not taken: sc ≤ 47)
  have hhi67 : ConditionHolds .HI (subPState (BitVec.ofNat 32 sc.val) 0x2f#32) = false := by
    have h : ∀ s : Fin 48, ConditionHolds .HI (subPState (BitVec.ofNat 32 s.val) 0x2f#32) = false := by
      decide
    exact h sc
  refine cps_atom_condBr hcode hmode (off := 0x10c) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54000208#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x110) (rb' := rb67) (taken := false)
    (by
      ct_eval
      simp only [rb67, hhi67, Bool.false_eq_true, ↓reduceIte, lf_add pl 0x10c 0x110 4#64 (by decide)])
    (by simp only [condBrTaken?, rb67, hhi67])
    (by decide) (by decide) ?_
  -- +0x110..+0x114: adrp/add x3, __malloc_size_classes
  let roSc := pl.atomAddr malloc_size_classesAtom.id
  have hpair_110 : relaxableAdrpAddAt libc_freeAtom 0x110 =
      some (3#32, { offset := 0x110, kind := .adrpHi21, target := .sym "__malloc_size_classes" false, addend := 0 }) := by
    decide +kernel
  refine cps_atom_adrpAdd hcode hmode (off := 0x110) hpair_110 libcFreeAtom_align ?_
  have htgt_sc : pl.resolveTarget (.sym "__malloc_size_classes" false) 0 = roSc := by
    rw [LinkPlacement.resolveTarget_zero]; exact hsym_sc
  rw [htgt_sc]
  let rb70 : MachineRegs := { rb67 with x3 := roSc }
  change ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x118)
    (ctx ∗ allocTrace m _ ∗ regsOwn rb70 ∗ _) _ _
  -- +0x118: ldrh w3, [x3, w8, sxtw #1]
  have hsxtw_sc : extendVal .W64 (BitVec.ofNat 64 sc.val) .SXTW 1 = BitVec.ofNat 64 (2 * sc.val) :=
    extendVal_sxtw1_sc sc
  let rb71 : MachineRegs := { rb70 with x3 := BitVec.ofNat 64 (stride / 16) }
  refine cps_atom_roRead hcode hro hmode (roAtom := malloc_size_classesAtom) (off := 0x118)
    (roOff := 2 * sc.val) (width := 2) (subBs := leBytes16 (BitVec.ofNat 16 (stride / 16)))
    scAtom_relocs scAtom_len (by rw [scAtom_len_eq]; omega) scAtom_len64
    (ea := roSc + BitVec.ofNat 64 (2 * sc.val)) rfl
    (by rw [hst_div]; exact scAtom_u16_at sc)
    (by decide) (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0x7868d863#32 (by decide +kernel) (by decode_rfl)) rfl
    (by ct_eval; simp only [rb70, rb67, rb66, hsxtw_sc])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x11c) (rb' := rb71)
    (by
      ct_eval
      simp only [rb71, decodeMem_u16, bv16_ofNat_zext64 (by omega : stride / 16 < 2 ^ 16),
        bv64_zext_tr32_ofNat (by omega : stride / 16 < 2 ^ 32),
        lf_add pl 0x118 0x11c 4#64 (by decide)])
    (effs := [.memRead (roSc + BitVec.ofNat 64 (2 * sc.val)) 2])
    (by ct_eval; simp only [rb70, rb67, rb66, hsxtw_sc]) (by decide) ?_
  -- +0x11c..+0x120: mul w6, w20, w3; cmp w4, w6
  have hmul71 :
      BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64 +
          BitVec.truncate 32 1#64 * BitVec.truncate 32 (BitVec.ofNat 64 (stride / 16))) =
        BitVec.ofNat 64 (stride / 16) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  let ps72 := subPState (BitVec.ofNat 32 (stride / 16 + off')) (BitVec.ofNat 32 (stride / 16))
  let rb72 : MachineRegs := { rb71 with x6 := BitVec.ofNat 64 (stride / 16) }
  let rb73 : MachineRegs := { rb72 with pstate := ps72 }
  refine cps_atom_pureSeq hcode hmode (off := 0x11c) (n := 2) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0x1b037e86#32, 0x6b06009f#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb73)
    (by
      refine evalPureInstrs_cons (rb1 := rb72) ?_
        (evalPureInstrs_cons (rb1 := rb73) ?_ evalPureInstrs_nil)
      · ct_eval
        simp only [rb72, rb71, rb70, rb67, rb66, rb65, hin_x20, hmul71,
          bv64_zext_tr32_ofNat (by omega : stride / 16 < 2 ^ 32)]
      · ct_eval
        simp only [rb73, rb72, rb71, rb70, rb67, rb66, rb65, hin_x4, bv64_tr32_ofNat,
          bv_tr32_zext64, ps72, subPState]; rfl) ?_
  -- +0x124: b.ge +0x134 (taken)
  have hge73 : ConditionHolds .GE ps72 = true := by
    dsimp only [ps72]
    rw [conditionHolds_GE_subPState, bv32_sle_ofNat_lt (by omega) (by omega)]
    exact decide_eq_true (by omega)
  refine cps_atom_condBr hcode hmode (off := 0x124) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x5400008a#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x134) (rb' := rb73) (taken := true)
    (by
      ct_eval
      simp only [rb73, hge73, ↓reduceIte, lf_add pl 0x124 0x134 0x10#64 (by decide)])
    (by simp only [condBrTaken?, rb73, hge73])
    (by decide) (by decide) ?_
  -- +0x134..+0x138: add w3, w3, w6; cmp w4, w3
  have hadd77 :
      BitVec.zeroExtend 64
        ((BitVec.ofNat 64 (stride / 16)).truncate 32 + (BitVec.ofNat 64 (stride / 16)).truncate 32) =
        BitVec.ofNat 64 (2 * (stride / 16)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let ps78 := subPState (BitVec.ofNat 32 (stride / 16 + off')) (BitVec.ofNat 32 (2 * (stride / 16)))
  let rb78 : MachineRegs := { rb73 with x3 := BitVec.ofNat 64 (2 * (stride / 16)) }
  let rb79 : MachineRegs := { rb78 with pstate := ps78 }
  refine cps_atom_pureSeq hcode hmode (off := 0x134) (n := 2) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0x0b060063#32, 0x6b03009f#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb79)
    (by
      refine evalPureInstrs_cons (rb1 := rb78) ?_
        (evalPureInstrs_cons (rb1 := rb79) ?_ evalPureInstrs_nil)
      · ct_eval
        simp only [rb78, rb73, rb72, rb71, bv64_zext_tr32_ofNat (by omega : stride / 16 < 2 ^ 32),
          hadd77, bv64_zext_tr32_ofNat (by omega : 2 * (stride / 16) < 2 ^ 32)]
      · ct_eval
        simp only [rb79, rb78, rb73, rb72, rb71, rb70, rb67, rb66, rb65, hin_x4, bv64_tr32_ofNat,
          bv_tr32_zext64, ps78, subPState]; rfl) ?_
  -- +0x13c: b.lt +0x164 (taken)
  have hlt79 : ConditionHolds .LT ps78 = true := by
    dsimp only [ps78]
    rw [conditionHolds_LT_subPState, bv32_slt_ofNat_lt (by omega) (by omega)]
    exact decide_eq_true (by omega)
  refine cps_atom_condBr hcode hmode (off := 0x13c) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x5400014b#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x164) (rb' := rb79) (taken := true)
    (by
      ct_eval
      simp only [rb79, hlt79, ↓reduceIte, lf_add pl 0x13c 0x164 0x28#64 (by decide)])
    (by simp only [condBrTaken?, rb79, hlt79])
    (by decide) (by decide) ?_
  -- +0x164: ldr x3, [x19, #0x20]
  let rb90 : MachineRegs := { rb79 with x3 := allocMetaFlags sc }
  refine cps_atom_read_in hcode hmode (off := 0x164) (dq := .full) (by decide)
    (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0xf9401263#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := metaAddr + 0x20#64) (width := 8)
    (by ct_eval; simp only [rb79, rb78, rb73, rb72, rb71, rb70, rb67, rb66, rb65, hin_x19])
    (bs := leBytes64 (allocMetaFlags sc)) (by simp [leBytes64])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x168) (rb' := rb90)
    (by ct_eval; simp only [rb90, decodeMem_u64, lf_add pl 0x164 0x168 4#64 (by decide)])
    (effs := [.memRead (metaAddr + 0x20#64) 8])
    (by ct_eval; simp only [rb79, rb78, rb73, rb72, rb71, rb70, rb67, rb66, rb65, hin_x19])
    (by decide) ⟨_, by rw [hFm0]; unfold ptsToU64; sep_perm⟩ ?_
  -- +0x168: tst x3, #0xfffffffffffff000
  have hmaplen0 : allocMetaFlags sc &&& 0xfffffffffffff000#64 = 0#64 := allocMetaFlags_hi52_zero sc
  let rb91 : MachineRegs := { rb90 with pstate := logicalPState 0#64 }
  refine cps_atom_pure hcode hmode (off := 0x168) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xf274cc7f#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x16c) (rb' := rb91)
    (by
      ct_eval
      simp only [rb91, rb90, hmaplen0, logicalPState, lf_add pl 0x168 0x16c 4#64 (by decide)])
    (by decide) (by decide) (by decide) ?_
  -- +0x16c: b.eq +0x310 (taken)
  refine cps_atom_condBr hcode hmode (off := 0x16c) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54000d20#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x310) (rb' := rb91) (taken := true)
    (by
      ct_eval
      simp only [rb91, conditionHolds_EQ_logicalPState, beq_self_eq_true, ↓reduceIte,
        lf_add pl 0x16c 0x310 0x1a4#64 (by decide)])
    (by simp only [condBrTaken?, rb91, conditionHolds_EQ_logicalPState, beq_self_eq_true])
    (by decide) (by decide) ?_
  -- Finish Stage 2a at +0x310
  refine cps_finish_trace
    (ct2 := ct0 ++ libcFreeFastStage2aCtDelta pl metaAddr n)
    (by
      unfold libcFreeFastStage2aCtDelta
      dsimp only [roSc, sc]
      simp only [pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]) ?_
  have hrbMid :
      rb91.x0 = rawPtr ∧ rb91.x2 = tag.zeroExtend 64 ∧ rb91.x5 = group ∧
      rb91.x8 = BitVec.ofNat 64 sc.val ∧ rb91.x9 = 2#64 ∧
      rb91.x19 = metaAddr ∧ rb91.x20 = 1#64 ∧
      rb91.x22 = rb0.x22 ∧ rb91.x23 = rb0.x23 ∧ rb91.x24 = rb0.x24 ∧
      rb91.x25 = rb0.x25 ∧ rb91.x26 = rb0.x26 ∧ rb91.x27 = rb0.x27 ∧
      rb91.x28 = rb0.x28 ∧ rb91.sp = rb0.sp - 0x30#64 ∧ rb91.simd = rbIn.simd :=
    ⟨hin_x0, hin_x2, hin_x5, rfl, hin_x9, hin_x19, hin_x20,
     hin_x22, hin_x23, hin_x24, hin_x25, hin_x26, hin_x27, hin_x28, hin_sp, rfl⟩
  refine Entails.trans (by sep_perm :
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage2aCtDelta pl metaAddr n) ∗
        regsOwn rb91 ∗ allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ H) ⊢
      (ctx ∗ (allocTrace m (ct0 ++ libcFreeFastStage2aCtDelta pl metaAddr n) ∗
        (allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ H)) ∗ regsOwn rb91)) ?_
  exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (entails_exists_regs rb91 hrbMid))

private theorem libcFree_fast_stage2b_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {metaAddr group : BitVec 64}
    {n : Nat} {off : BitVec 8}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hsym_sc : pl.symAddr "__malloc_size_classes" = pl.atomAddr malloc_size_classesAtom.id)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hin_x0 : rbIn.x0 = allocRawPtr group n off)
    (hin_x2 : rbIn.x2 = (allocHdrTag n off).zeroExtend 64)
    (hin_x5 : rbIn.x5 = group)
    (hin_x8 : rbIn.x8 = BitVec.ofNat 64 (mallocngSizeClass n).val)
    (hin_x9 : rbIn.x9 = 2#64)
    (hin_x19 : rbIn.x19 = metaAddr)
    (hin_x20 : rbIn.x20 = 1#64)
    (hin_x22 : rbIn.x22 = rb0.x22) (hin_x23 : rbIn.x23 = rb0.x23) (hin_x24 : rbIn.x24 = rb0.x24)
    (hin_x25 : rbIn.x25 = rb0.x25) (hin_x26 : rbIn.x26 = rb0.x26) (hin_x27 : rbIn.x27 = rb0.x27)
    (hin_x28 : rbIn.x28 = rb0.x28) (hin_sp : rbIn.sp = rb0.sp - 0x30#64) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let slotEnd := allocSlotEnd group sc
    let rawPtr := allocRawPtr group n off
    let rem := allocRem n off
    let sufRest : SepProp :=
      if rem = 4 then ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
      else ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
        ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem)
    ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + 0x310#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗ sufRest ∗ H)
      (pl.atomAddr libc_freeAtom.id + 0x1bc#64)
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage2bCtDelta pl group n off) ∗
        (sufRest ∗ H) ∗
        ∃ₛ rbOut, ⌜rbOut.x0 = rawPtr ∧
                   rbOut.x2 = BitVec.ofNat 64 rem ∧
                   rbOut.x3 = BitVec.ofNat 64 (stride + (stride - 4)) ∧
                   rbOut.x4 = slotEnd ∧
                   rbOut.x5 = group + 0x10#64 ∧
                   rbOut.x9 = 2#64 ∧
                   rbOut.x19 = metaAddr ∧
                   rbOut.x20 = 1#64 ∧
                   rbOut.x22 = rb0.x22 ∧ rbOut.x23 = rb0.x23 ∧ rbOut.x24 = rb0.x24 ∧
                   rbOut.x25 = rb0.x25 ∧ rbOut.x26 = rb0.x26 ∧ rbOut.x27 = rb0.x27 ∧
                   rbOut.x28 = rb0.x28 ∧ rbOut.sp = rb0.sp - 0x30#64 ∧ rbOut.simd = rbIn.simd⌝ ∗
          regsOwn rbOut) := by
  intro sc stride slotEnd rawPtr rem sufRest
  have hsc1 : 1 ≤ sc.val := mallocngSizeClass_ge1 hlo hhi
  have hstr := mallocngStride_bounds sc hsc1
  have hremP := allocRem_props off hlo hhi hn8
  have hst_lo : 32 ≤ stride := hstr.1
  have hst_hi : stride ≤ 131056 := hstr.2.1
  have hst_mod : stride % 16 = 0 := hstr.2.2.1
  have hst_div : stride / 16 = Pure.sizeClassUnits sc.val := mallocngStride_div16 sc
  have hrem_cases : rem = 4 ∨ 12 ≤ rem := hremP.2.2.1
  have hrem_lt : rem < stride := hremP.2.2.2.1
  have hsc_lt48 : sc.val < 48 := sc.isLt
  let tag := allocHdrTag n off
  -- +0x310..+0x314: adrp/add x3, __malloc_size_classes
  let roSc := pl.atomAddr malloc_size_classesAtom.id
  have hpair_310 : relaxableAdrpAddAt libc_freeAtom 0x310 =
      some (3#32, { offset := 0x310, kind := .adrpHi21, target := .sym "__malloc_size_classes" false, addend := 0 }) := by
    decide +kernel
  refine cps_atom_adrpAdd hcode hmode (off := 0x310) hpair_310 libcFreeAtom_align ?_
  have htgt_sc : pl.resolveTarget (.sym "__malloc_size_classes" false) 0 = roSc := by
    rw [LinkPlacement.resolveTarget_zero]; exact hsym_sc
  rw [htgt_sc]
  let rb198 : MachineRegs := { rbIn with x3 := roSc }
  change ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x318)
    (ctx ∗ allocTrace m _ ∗ regsOwn rb198 ∗ _) _ _
  -- +0x318: ldrh w3, [x3, w8, sxtw #1]
  have hsxtw_sc : extendVal .W64 (BitVec.ofNat 64 (mallocngSizeClass n).val) .SXTW 1 =
      BitVec.ofNat 64 (2 * sc.val) :=
    extendVal_sxtw1_sc (mallocngSizeClass n)
  let rb199 : MachineRegs := { rb198 with x3 := BitVec.ofNat 64 (stride / 16) }
  refine cps_atom_roRead hcode hro hmode (roAtom := malloc_size_classesAtom) (off := 0x318)
    (roOff := 2 * sc.val) (width := 2) (subBs := leBytes16 (BitVec.ofNat 16 (stride / 16)))
    scAtom_relocs scAtom_len (by rw [scAtom_len_eq]; omega) scAtom_len64
    (ea := roSc + BitVec.ofNat 64 (2 * sc.val)) rfl
    (by rw [hst_div]; exact scAtom_u16_at sc)
    (by decide) (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0x7868d863#32 (by decide +kernel) (by decode_rfl)) rfl
    (by ct_eval; simp only [rb198, hin_x8, hsxtw_sc])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x31c) (rb' := rb199)
    (by
      ct_eval
      simp only [rb199, decodeMem_u16, bv16_ofNat_zext64 (by omega : stride / 16 < 2 ^ 16),
        bv64_zext_tr32_ofNat (by omega : stride / 16 < 2 ^ 32),
        lf_add pl 0x318 0x31c 4#64 (by decide)])
    (effs := [.memRead (roSc + BitVec.ofNat 64 (2 * sc.val)) 2])
    (by ct_eval; simp only [rb198, hin_x8, hsxtw_sc]) (by decide) ?_
  -- +0x31c..+0x33c: 9 pure insns
  have hubfiz199 : evalBitfield .W64 .UBFM (BitVec.ofNat 64 (stride / 16))
      (BitVec.ofNat 64 (stride / 16)) 60 15 = BitVec.ofNat 64 stride := by
    rw [evalBitfield_ubfiz64_4_16]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : stride / 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : stride / 16 < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : stride / 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : stride / 16 * 2 ^ 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : stride < 2 ^ 64)]
    omega
  have hsub201 : BitVec.ofNat 64 stride - 4#64 = BitVec.ofNat 64 (stride - 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hmadd206 : BitVec.ofNat 64 (stride - 4) + 1#64 * BitVec.ofNat 64 stride =
      BitVec.ofNat 64 (stride + (stride - 4)) := by
    rw [BitVec.one_mul, BitVec.add_comm, ← BitVec.ofNat_add]
  have hslotEnd_eq : (group + 0x10#64) + BitVec.ofNat 64 (stride + (stride - 4)) = slotEnd :=
    bv64_group10_add_slotEndOff group stride
  let tagHi : BitVec 64 := if allocRem n off = 4 then 4#64 else 5#64
  have hlsr204 (d : BitVec 64) :
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (evalBitfield .W32 .UBFM d
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (tag.zeroExtend 64))) 5 31)) = tagHi := by
    rw [evalBitfield_lsr32_5]; dsimp only [tag, allocHdrTag, tagHi]; split <;> decide
  have hubfx205 : evalBitfield .W64 .UBFM (tag.zeroExtend 64) (tag.zeroExtend 64) 5 7 = tagHi := by
    rw [evalBitfield_ubfx64_5_3]; dsimp only [tag, allocHdrTag, tagHi]; split <;> decide
  let ps203 := subPState ((tag.zeroExtend 64).truncate 32) 0x9f#32
  let rb200 : MachineRegs := { rb199 with x3 := BitVec.ofNat 64 stride }
  let rb201 : MachineRegs := { rb200 with x4 := 1#64 }
  let rb202 : MachineRegs := { rb201 with x6 := BitVec.ofNat 64 (stride - 4) }
  let rb203 : MachineRegs := { rb202 with x5 := group + 0x10#64 }
  let rb204 : MachineRegs := { rb203 with pstate := ps203 }
  let rb205 : MachineRegs := { rb204 with x7 := tagHi }
  let rb206 : MachineRegs := { rb205 with x2 := tagHi }
  let rb207 : MachineRegs := { rb206 with x3 := BitVec.ofNat 64 (stride + (stride - 4)) }
  let rb208 : MachineRegs := { rb207 with x4 := slotEnd }
  have h199_x3 : rb199.x3 = BitVec.ofNat 64 (stride / 16) := rfl
  have h200_x20 : rb200.x20 = 1#64 := hin_x20
  have h201_x3 : rb201.x3 = BitVec.ofNat 64 stride := rfl
  have h202_x5 : rb202.x5 = group := hin_x5
  have h203_x2 : rb203.x2 = tag.zeroExtend 64 := hin_x2
  have h204_x2 : rb204.x2 = tag.zeroExtend 64 := hin_x2
  have h205_x2 : rb205.x2 = tag.zeroExtend 64 := hin_x2
  have h206_x6 : rb206.x6 = BitVec.ofNat 64 (stride - 4) := rfl
  have h206_x4 : rb206.x4 = 1#64 := rfl
  have h206_x3 : rb206.x3 = BitVec.ofNat 64 stride := rfl
  have h207_x5 : rb207.x5 = group + 0x10#64 := rfl
  have h207_x3 : rb207.x3 = BitVec.ofNat 64 (stride + (stride - 4)) := rfl
  refine cps_atom_pureSeq hcode hmode (off := 0x31c) (n := 9) libcFreeAtom_align
    (decodeAtomPureRun_of_words
      [0xd37c3c63#32, 0x92401e84#32, 0xd1001066#32, 0x910040a5#32, 0x71027c5f#32,
       0x53057c47#32, 0xd3451c42#32, 0x9b031883#32, 0x8b0300a4#32]
      (by decide +kernel) (by decode_rfl)) (rb' := rb208)
    (by
      refine evalPureInstrs_cons (rb1 := rb200) ?_
        (evalPureInstrs_cons (rb1 := rb201) ?_
          (evalPureInstrs_cons (rb1 := rb202) ?_
            (evalPureInstrs_cons (rb1 := rb203) ?_
              (evalPureInstrs_cons (rb1 := rb204) ?_
                (evalPureInstrs_cons (rb1 := rb205) ?_
                  (evalPureInstrs_cons (rb1 := rb206) ?_
                    (evalPureInstrs_cons (rb1 := rb207) ?_
                      (evalPureInstrs_cons (rb1 := rb208) ?_ evalPureInstrs_nil))))))))
      · ct_eval; simp only [h199_x3, hubfiz199]; rfl
      · ct_eval; simp only [rb201, h200_x20, show (1#64 : BitVec 64) &&& 255#64 = 1#64 by decide]
      · ct_eval; simp only [h201_x3, show BitVec.zeroExtend 64 4#12 = 4#64 by decide, hsub201]; rfl
      · ct_eval; simp only [h202_x5, show BitVec.zeroExtend 64 16#12 = 0x10#64 by decide]; rfl
      · ct_eval; simp only [rb204, h203_x2, bv_tr32_zext64, show BitVec.truncate 32 (BitVec.zeroExtend 64 159#12) = 0x9f#32 by decide, ps203, subPState]
      · ct_eval; simp only [rb205, h204_x2, hlsr204]
      · ct_eval; simp only [h205_x2, hubfx205]; rfl
      · ct_eval; simp only [h206_x6, h206_x4, h206_x3, hmadd206]; rfl
      · ct_eval; simp only [h207_x5, h207_x3, hslotEnd_eq]; rfl) ?_
  -- +0x340: b.ls +0x1bc (taken iff rem = 4)
  have h208_ps : rb208.pstate = ps203 := rfl
  have h208_x7 : rb208.x7 = tagHi := rfl
  have h208_x4 : rb208.x4 = slotEnd := rfl
  by_cases hrem4 : allocRem n off = 4
  · have hps_ls : ConditionHolds .LS ps203 = true := by
      dsimp only [ps203, tag, allocHdrTag]; simp only [hrem4, ↓reduceIte]; decide
    refine cps_atom_condBr hcode hmode (off := 0x340) (by decide) (by rw [libcFreeAtom_len]; decide)
      (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54fff3e9#32 (by decide +kernel) (by decode_rfl))
      (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x1bc) (rb' := rb208) (taken := true)
      (by
        ct_eval
        simp only [h208_ps, hps_ls, ↓reduceIte,
          lf_add pl 0x340 0x1bc 0xfffffffffffffe7c#64 (by decide)])
      (by simp only [condBrTaken?, h208_ps, hps_ls]) (by decide) (by decide) ?_
    refine cps_finish_trace
      (ct2 := ct0 ++ libcFreeFastStage2bCtDelta pl group n off)
      (by
        unfold libcFreeFastStage2bCtDelta
        dsimp only [roSc, sc, slotEnd]
        simp only [hrem4, ↓reduceIte, pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]) ?_
    have hx2_eq : rb208.x2 = BitVec.ofNat 64 rem := by
      change tagHi = BitVec.ofNat 64 (allocRem n off)
      dsimp only [tagHi]; simp only [hrem4, ↓reduceIte]
    have hrbOut :
        rb208.x0 = rawPtr ∧ rb208.x2 = BitVec.ofNat 64 rem ∧
        rb208.x3 = BitVec.ofNat 64 (stride + (stride - 4)) ∧ rb208.x4 = slotEnd ∧
        rb208.x5 = group + 0x10#64 ∧ rb208.x9 = 2#64 ∧
        rb208.x19 = metaAddr ∧ rb208.x20 = 1#64 ∧
        rb208.x22 = rb0.x22 ∧ rb208.x23 = rb0.x23 ∧ rb208.x24 = rb0.x24 ∧
        rb208.x25 = rb0.x25 ∧ rb208.x26 = rb0.x26 ∧ rb208.x27 = rb0.x27 ∧
        rb208.x28 = rb0.x28 ∧ rb208.sp = rb0.sp - 0x30#64 ∧ rb208.simd = rbIn.simd :=
      ⟨hin_x0, hx2_eq, rfl, rfl, rfl, hin_x9, hin_x19, hin_x20,
       hin_x22, hin_x23, hin_x24, hin_x25, hin_x26, hin_x27, hin_x28, hin_sp, rfl⟩
    refine Entails.trans (by sep_perm :
        (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage2bCtDelta pl group n off) ∗
          regsOwn rb208 ∗ sufRest ∗ H) ⊢
        (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage2bCtDelta pl group n off) ∗
          (sufRest ∗ H) ∗ regsOwn rb208)) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (entails_exists_regs rb208 hrbOut)))
  · have hrem12 : 12 ≤ rem := hrem_cases.resolve_left hrem4
    have hps_ls : ConditionHolds .LS ps203 = false := by
      dsimp only [ps203, tag, allocHdrTag]; simp only [hrem4, ↓reduceIte]; decide
    have htagHi5 : tagHi = 5#64 := by dsimp only [tagHi]; simp only [hrem4, ↓reduceIte]
    refine cps_atom_condBr hcode hmode (off := 0x340) (by decide) (by rw [libcFreeAtom_len]; decide)
      (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54fff3e9#32 (by decide +kernel) (by decode_rfl))
      (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x344) (rb' := rb208) (taken := false)
      (by
        ct_eval
        simp only [h208_ps, hps_ls, Bool.false_eq_true, ↓reduceIte,
          lf_add pl 0x340 0x344 4#64 (by decide)])
      (by simp only [condBrTaken?, h208_ps, hps_ls]) (by decide) (by decide) ?_
    -- +0x344: cmp w7, #0x5
    let rb210 : MachineRegs := { rb208 with pstate := subPState 5#32 5#32 }
    refine cps_atom_pure hcode hmode (off := 0x344) (by decide) (by rw [libcFreeAtom_len]; decide)
      (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x710014ff#32 (by decide +kernel) (by decode_rfl))
      (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x348) (rb' := rb210)
      (by
        ct_eval
        simp only [rb210, h208_x7, htagHi5, bv_tr32_zext64,
          show BitVec.truncate 32 5#64 = 5#32 by decide,
          show BitVec.truncate 32 (BitVec.zeroExtend 64 5#12) = 5#32 by decide, subPState,
          lf_add pl 0x344 0x348 4#64 (by decide)])
      (by decide) (by decide) (by decide) ?_
    -- +0x348: b.eq +0x190 (taken)
    have h210_ps : rb210.pstate = subPState 5#32 5#32 := rfl
    refine cps_atom_condBr hcode hmode (off := 0x348) (by decide) (by rw [libcFreeAtom_len]; decide)
      (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54fff240#32 (by decide +kernel) (by decode_rfl))
      (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x190) (rb' := rb210) (taken := true)
      (by
        ct_eval
        simp only [h210_ps, conditionHolds_EQ_subPState, beq_self_eq_true, ↓reduceIte,
          lf_add pl 0x348 0x190 0xfffffffffffffe48#64 (by decide)])
      (by simp only [condBrTaken?, h210_ps, conditionHolds_EQ_subPState, beq_self_eq_true])
      (by decide) (by decide) ?_
    -- +0x190: ldur w2, [x4, #-0x4] (reads rem : u32 at slotEnd - 4)
    have h210_x4 : rb210.x4 = slotEnd := h208_x4
    let rb101 : MachineRegs := { rb210 with x2 := BitVec.ofNat 64 rem }
    refine cps_atom_read_in hcode hmode (off := 0x190) (dq := .full) (by decide)
      (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
      (atom_decode_of_word 0xb85fc082#32 (by decide +kernel) (by decode_rfl)) rfl
      (ea := slotEnd - 4#64) (width := 4) (by ct_eval; simp only [h210_x4, bv64_add_neg4])
      (bs := leBytes32 (BitVec.ofNat 32 rem)) (by simp [leBytes32])
      (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x194) (rb' := rb101)
      (by
        ct_eval
        simp only [rb101, decodeMem_u32, bv32_ofNat_zext64 (by omega : rem < 2 ^ 32),
          bv64_zext_tr32_ofNat (by omega : rem < 2 ^ 32),
          lf_add pl 0x190 0x194 4#64 (by decide)])
      (effs := [.memRead (slotEnd - 4#64) 4])
      (by ct_eval; simp only [h210_x4, bv64_add_neg4]) (by decide)
      ⟨_, by unfold sufRest ptsToU32; dsimp only [rem]; simp only [hrem4, ↓reduceIte]; sep_perm⟩ ?_
    -- +0x194: cmp x2, #0x4
    have h101_x2 : rb101.x2 = BitVec.ofNat 64 rem := rfl
    let ps101 := subPState (BitVec.ofNat 64 rem) 4#64
    let rb102 : MachineRegs := { rb101 with pstate := ps101 }
    refine cps_atom_pure hcode hmode (off := 0x194) (by decide) (by rw [libcFreeAtom_len]; decide)
      (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xf100105f#32 (by decide +kernel) (by decode_rfl))
      (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x198) (rb' := rb102)
      (by
        ct_eval
        simp only [rb102, h101_x2, show BitVec.zeroExtend 64 4#12 = 4#64 by decide, ps101, subPState,
          lf_add pl 0x194 0x198 4#64 (by decide)])
      (by decide) (by decide) (by decide) ?_
    -- +0x198: b.hi +0x1a8 (taken: 4 < rem)
    have hhi102 : ConditionHolds .HI ps101 = true := by
      dsimp only [ps101]
      rw [conditionHolds_HI_subPState]
      exact decide_eq_true (by
        rw [BitVec.lt_def, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
        omega)
    have h102_ps : rb102.pstate = ps101 := rfl
    have h102_x4 : rb102.x4 = slotEnd := h210_x4
    refine cps_atom_condBr hcode hmode (off := 0x198) (by decide) (by rw [libcFreeAtom_len]; decide)
      (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54000088#32 (by decide +kernel) (by decode_rfl))
      (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x1a8) (rb' := rb102) (taken := true)
      (by
        ct_eval
        simp only [h102_ps, hhi102, ↓reduceIte, lf_add pl 0x198 0x1a8 0x10#64 (by decide)])
      (by simp only [condBrTaken?, h102_ps, hhi102]) (by decide) (by decide) ?_
    -- +0x1a8: ldurb w6, [x4, #-0x5] (reads 0#8 at slotEnd - 5)
    let rb107 : MachineRegs := { rb102 with x6 := 0#64 }
    refine cps_atom_read_in hcode hmode (off := 0x1a8) (dq := .full) (by decide)
      (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
      (atom_decode_of_word 0x385fb086#32 (by decide +kernel) (by decode_rfl)) rfl
      (ea := slotEnd - 5#64) (width := 1) (by ct_eval; simp only [h102_x4, bv64_add_neg5])
      (bs := [0#8]) rfl
      (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x1ac) (rb' := rb107)
      (by ct_eval; simp only [rb107, lf_add pl 0x1a8 0x1ac 4#64 (by decide)]; rfl)
      (effs := [.memRead (slotEnd - 5#64) 1])
      (by ct_eval; simp only [h102_x4, bv64_add_neg5]) (by decide)
      ⟨_, by unfold sufRest ptsToU8; dsimp only [rem]; simp only [hrem4, ↓reduceIte]; sep_perm⟩ ?_
    -- +0x1ac: cbz w6, +0x1bc (taken)
    have h107_x6 : rb107.x6 = 0#64 := rfl
    refine cps_atom_condBr hcode hmode (off := 0x1ac) (by decide) (by rw [libcFreeAtom_len]; decide)
      (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x34000086#32 (by decide +kernel) (by decode_rfl))
      (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x1bc) (rb' := rb107) (taken := true)
      (by
        ct_eval
        simp only [h107_x6, show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) == 0#64) = true by decide,
          ↓reduceIte, lf_add pl 0x1ac 0x1bc 0x10#64 (by decide)])
      (by simp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, eff_readGpr_6, h107_x6]; rfl)
      (by decide) (by decide) ?_
    refine cps_finish_trace
      (ct2 := ct0 ++ libcFreeFastStage2bCtDelta pl group n off)
      (by
        unfold libcFreeFastStage2bCtDelta
        dsimp only [roSc, sc, slotEnd]
        simp only [hrem4, ↓reduceIte, pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]) ?_
    have hrbOut :
        rb107.x0 = rawPtr ∧ rb107.x2 = BitVec.ofNat 64 rem ∧
        rb107.x3 = BitVec.ofNat 64 (stride + (stride - 4)) ∧ rb107.x4 = slotEnd ∧
        rb107.x5 = group + 0x10#64 ∧ rb107.x9 = 2#64 ∧
        rb107.x19 = metaAddr ∧ rb107.x20 = 1#64 ∧
        rb107.x22 = rb0.x22 ∧ rb107.x23 = rb0.x23 ∧ rb107.x24 = rb0.x24 ∧
        rb107.x25 = rb0.x25 ∧ rb107.x26 = rb0.x26 ∧ rb107.x27 = rb0.x27 ∧
        rb107.x28 = rb0.x28 ∧ rb107.sp = rb0.sp - 0x30#64 ∧ rb107.simd = rbIn.simd :=
      ⟨hin_x0, rfl, rfl, rfl, rfl, hin_x9, hin_x19, hin_x20,
       hin_x22, hin_x23, hin_x24, hin_x25, hin_x26, hin_x27, hin_x28, hin_sp, rfl⟩
    refine Entails.trans (by sep_perm :
        (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage2bCtDelta pl group n off) ∗
          regsOwn rb107 ∗ sufRest ∗ H) ⊢
        (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage2bCtDelta pl group n off) ∗
          (sufRest ∗ H) ∗ regsOwn rb107)) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (entails_exists_regs rb107 hrbOut)))

/-- Mode-polymorphic (`AllocEffMode`: `.ct` or `.erased`) proof of fast-path `__libc_free`
    Stage 2 (`+0x100 → +0x1bc`), checking `size_classes[sc]` `.rodata` bounds, `maplen == 0`,
    and both `allocRem n off = 4` vs. `≥ 12` trailing-slack footer layouts. -/
public theorem libcFree_fast_stage2_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n : Nat} {off : BitVec 8}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hsym_sc : pl.symAddr "__malloc_size_classes" = pl.atomAddr malloc_size_classesAtom.id)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hin_x0 : rbIn.x0 = allocRawPtr group n off)
    (hin_x2 : rbIn.x2 = (allocHdrTag n off).zeroExtend 64)
    (hin_x4 : rbIn.x4 = BitVec.ofNat 64 (mallocngStride (mallocngSizeClass n) / 16 + (nextAllocOff n off).toNat))
    (hin_x5 : rbIn.x5 = group)
    (hin_x9 : rbIn.x9 = 2#64)
    (hin_x19 : rbIn.x19 = metaAddr)
    (hin_x20 : rbIn.x20 = 1#64)
    (hin_x22 : rbIn.x22 = rb0.x22) (hin_x23 : rbIn.x23 = rb0.x23) (hin_x24 : rbIn.x24 = rb0.x24)
    (hin_x25 : rbIn.x25 = rb0.x25) (hin_x26 : rbIn.x26 = rb0.x26) (hin_x27 : rbIn.x27 = rb0.x27)
    (hin_x28 : rbIn.x28 = rb0.x28) (hin_sp : rbIn.sp = rb0.sp - 0x30#64) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let slotEnd := allocSlotEnd group sc
    let rawPtr := allocRawPtr group n off
    let rem := allocRem n off
    let sufRest : SepProp :=
      if rem = 4 then ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
      else ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
        ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem)
    ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + 0x100#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ sufRest ∗ H)
      (pl.atomAddr libc_freeAtom.id + 0x1bc#64)
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage2CtDelta pl metaAddr group n off) ∗
        (allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ sufRest ∗ H) ∗
        ∃ₛ rbOut, ⌜rbOut.x0 = rawPtr ∧
                   rbOut.x2 = BitVec.ofNat 64 rem ∧
                   rbOut.x3 = BitVec.ofNat 64 (stride + (stride - 4)) ∧
                   rbOut.x4 = slotEnd ∧
                   rbOut.x5 = group + 0x10#64 ∧
                   rbOut.x9 = 2#64 ∧
                   rbOut.x19 = metaAddr ∧
                   rbOut.x20 = 1#64 ∧
                   rbOut.x22 = rb0.x22 ∧ rbOut.x23 = rb0.x23 ∧ rbOut.x24 = rb0.x24 ∧
                   rbOut.x25 = rb0.x25 ∧ rbOut.x26 = rb0.x26 ∧ rbOut.x27 = rb0.x27 ∧
                   rbOut.x28 = rb0.x28 ∧ rbOut.sp = rb0.sp - 0x30#64 ∧ rbOut.simd = rbIn.simd⌝ ∗
          regsOwn rbOut) := by
  intro sc stride slotEnd rawPtr rem sufRest
  refine reachesEffAt_bind_exists_regs
    (libcFree_fast_stage2a_m_ok (H := sufRest ∗ H) hcode hro hmode hsym_sc hlo hhi hn8
      hin_x0 hin_x2 hin_x4 hin_x5 hin_x9 hin_x19 hin_x20
      hin_x22 hin_x23 hin_x24 hin_x25 hin_x26 hin_x27 hin_x28 hin_sp) ?_
  intro rbMid hMid
  rcases hMid with ⟨hx0, hx2, hx5, hx8, hx9, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hspM, hsimdM⟩
  have h2b := libcFree_fast_stage2b_m_ok (m := m) (onExit := onExit) (ctx := ctx)
    (H := allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ H)
    (ct0 := ct0 ++ libcFreeFastStage2aCtDelta pl metaAddr n)
    hcode hro hmode hsym_sc hlo hhi hn8
    hx0 hx2 hx5 hx8 hx9 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hspM
  have hdelta :
      ct0 ++ libcFreeFastStage2aCtDelta pl metaAddr n ++ libcFreeFastStage2bCtDelta pl group n off =
      ct0 ++ libcFreeFastStage2CtDelta pl metaAddr group n off := by
    unfold libcFreeFastStage2aCtDelta libcFreeFastStage2bCtDelta libcFreeFastStage2CtDelta
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hdelta, hsimdM] at h2b
  exact ReachesEffAt.conseq (by sep_perm) h2b (by sep_perm)

/-! ## 5. Stage 3 (`__libc_free` `+0x1bc → rb0.x30`) -/

private theorem bv64_slotEnd_eq_rawPtr_add (start : BitVec 64) {stride off' n rem : Nat}
    (hsum : 16 * off' + n + rem = stride - 4) :
    start + BitVec.ofNat 64 (stride - 4) =
      (start + BitVec.ofNat 64 (16 * off')) + BitVec.ofNat 64 n + BitVec.ofNat 64 rem := by
  rw [← hsum, BitVec.ofNat_add, BitVec.ofNat_add]
  simp only [BitVec.add_assoc]

private theorem bv64_slotEnd_sub_rawPtr (start : BitVec 64) {stride off' n rem : Nat}
    (hsum : 16 * off' + n + rem = stride - 4) :
    (start + BitVec.ofNat 64 (stride - 4)) - (start + BitVec.ofNat 64 (16 * off')) =
      BitVec.ofNat 64 (n + rem) := by
  rw [bv64_slotEnd_eq_rawPtr_add start hsum, BitVec.add_assoc,
    BitVec.add_comm (start + BitVec.ofNat 64 (16 * off')), BitVec.add_sub_cancel,
    ← BitVec.ofNat_add]

private theorem bv64_slotEnd_sub_rem (start : BitVec 64) {stride off' n rem : Nat}
    (hsum : 16 * off' + n + rem = stride - 4) :
    (start + BitVec.ofNat 64 (stride - 4)) - BitVec.ofNat 64 rem =
      (start + BitVec.ofNat 64 (16 * off')) + BitVec.ofNat 64 n := by
  rw [bv64_slotEnd_eq_rawPtr_add start hsum, BitVec.add_sub_cancel]

private theorem conditionHolds_CS_subPState_64 (a b : BitVec 64) :
    ConditionHolds .CS (subPState a b) = decide (b.toNat ≤ a.toNat) := by
  unfold ConditionHolds subPState AddWithCarry
  simp only [↓reduceIte, BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_not]
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : b.toNat ≤ a.toNat <;> simp [h] <;> omega

private theorem word64OfBytesLE_pair_lo (a b : BitVec 64) :
    Arm64.word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a :=
  AtomSep.word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

private theorem word64OfBytesLE_pair_hi (a b : BitVec 64) :
    Arm64.word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by
  rw [AtomSep.word64OfBytesLE_append_leBytes64_eight, ← List.append_nil (leBytes64 b)]
  exact AtomSep.word64OfBytesLE_append_leBytes64_zero b []

private theorem allocFree_reassemble_slot
    {group : BitVec 64} {n : Nat} {off : BitVec 8}
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let start := allocSlotStart group sc
    let slotEnd := allocSlotEnd group sc
    let offB := nextAllocOff n off
    let off' := offB.toNat
    let rawPtr := allocRawPtr group n off
    let rem := allocRem n off
    ((if off' = 0 then emp
      else
        ptsToU8 (start - 4#64) .full 0#8 ∗
        ptsToU8 (start - 3#64) .full 0xe0#8 ∗
        ptsTo (start - 2#64) .full [offB, 0#8] ∗
        ptsToAny start (16 * off' - 4)) ∗
     ptsToU8 (rawPtr - 4#64) .full 0#8 ∗
     ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗
     ptsTo (rawPtr - 2#64) .full [0#8, 0#8] ∗
     ptsToAny rawPtr n ∗
     ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
     (if rem = 4 then
        ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
      else
        ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
        ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
        ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem))) ⊢
    (ptsToU8 (start - 4#64) .full 0#8 ∗
     (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) ∗
     ptsTo (start - 2#64) .full [offB, 0#8] ∗
     ptsToAny start (stride - 4)) := by
  intro sc stride start slotEnd offB off' rawPtr rem
  have hsc1 : 1 ≤ sc.val := mallocngSizeClass_ge1 hlo hhi
  have hstr := mallocngStride_bounds sc hsc1
  have hremP := allocRem_props off hlo hhi hn8
  have hst_hi : stride ≤ 131056 := hstr.2.1
  have hrem_ge4 : 4 ≤ rem := hremP.2.1
  have hrem_cases : rem = 4 ∨ 12 ≤ rem := hremP.2.2.1
  have hsum_body : 16 * off' + n + rem = stride - 4 := hremP.2.2.2.2
  have htail :
      (if rem = 4 then
         ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
       else
         ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
         ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
         ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem)) ⊢
      ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 1) := by
    by_cases hrem4 : rem = 4
    · simp only [hrem4, ↓reduceIte]; exact Entails.rfl
    · simp only [hrem4, ↓reduceIte]
      have hrem12 : 12 ≤ rem := hrem_cases.resolve_left hrem4
      have hfoot1 : (slotEnd - 5#64) + BitVec.ofNat 64 1 = slotEnd - 4#64 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rw [show (-5#64 : BitVec 64) + BitVec.ofNat 64 1 = -4#64 by decide]
      have hfoot5 : (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
          ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem)) ⊢
          ptsToAny (slotEnd - 5#64) 5 := by
        have hj := ptsToAny_join (addr := slotEnd - 5#64) (m := 1) (n := 4) (by decide)
        rw [hfoot1] at hj
        exact Entails.trans
          (sepConj_mono (ptsTo_to_ptsToAny_len _ _ 1 rfl)
            (ptsTo_to_ptsToAny_len _ _ 4 (by simp [leBytes32]))) hj
      have hend_eq : (rawPtr + BitVec.ofNat 64 (n + 1)) + BitVec.ofNat 64 (rem - 6) =
          slotEnd - 5#64 := by
        have hse : slotEnd = rawPtr + BitVec.ofNat 64 n + BitVec.ofNat 64 rem :=
          bv64_slotEnd_eq_rawPtr_add start hsum_body
        rw [hse, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show n + 1 + (rem - 6) = n + rem - 5 by omega,
          show (rawPtr + BitVec.ofNat 64 (n + rem)) - 5#64 =
            rawPtr + (BitVec.ofNat 64 (n + rem) - 5#64) by
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
        simp [BitVec.toNat_ofNat]; omega
      have hjoin := ptsToAny_join (addr := rawPtr + BitVec.ofNat 64 (n + 1))
        (m := rem - 6) (n := 5) (by omega)
      rw [hend_eq, show (rem - 6) + 5 = rem - 1 by omega] at hjoin
      exact Entails.trans (sepConj_mono Entails.rfl hfoot5) hjoin
  have hbody :
      (ptsToAny rawPtr n ∗
       ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
       (if rem = 4 then
          ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
        else
          ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
          ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
          ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem))) ⊢
      ptsToAny rawPtr (stride - 4 - 16 * off') := by
    have h1_addr : (rawPtr + BitVec.ofNat 64 n) + BitVec.ofNat 64 1 =
        rawPtr + BitVec.ofNat 64 (n + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrem_join := ptsToAny_join (addr := rawPtr + BitVec.ofNat 64 n)
      (m := 1) (n := rem - 1) (by omega)
    rw [h1_addr, show 1 + (rem - 1) = rem by omega] at hrem_join
    have hfull_join := ptsToAny_join (addr := rawPtr) (m := n) (n := rem) (by omega)
    rw [show n + rem = stride - 4 - 16 * off' by omega] at hfull_join
    have hsuf :
        (ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
         (if rem = 4 then
            ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
          else
            ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
            ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
            ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem))) ⊢
        ptsToAny (rawPtr + BitVec.ofNat 64 n) rem :=
      Entails.trans (sepConj_mono (ptsTo_to_ptsToAny_len _ _ 1 rfl) htail) hrem_join
    exact Entails.trans (sepConj_mono Entails.rfl hsuf) hfull_join
  by_cases hoff0 : off' = 0
  · simp only [hoff0, ↓reduceIte]
    have hoffB0 : offB = 0#8 := BitVec.eq_of_toNat_eq hoff0
    have hraw_eq : rawPtr = start := by
      dsimp only [rawPtr, allocRawPtr, start, sc]
      rw [show (nextAllocOff n off).toNat = 0 from hoff0]
      simp
    have hlen_eq : stride - 4 - 16 * off' = stride - 4 := by omega
    rw [hraw_eq, hlen_eq] at hbody
    rw [hraw_eq, hoffB0]
    have htag_ex : ptsToU8 (start - 3#64) .full 0xff#8 ⊢
        (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) :=
      Entails.trans (pure_sepConj_intro_left (by decide : (0xff#8 : BitVec 8) ≠ 0#8) Entails.rfl)
        (sepExists_intro (Φ := fun tag : BitVec 8 => ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) 0xff#8)
    refine Entails.trans (by sep_perm :
        (emp ∗ ptsToU8 (start - 4#64) .full 0#8 ∗ ptsToU8 (start - 3#64) .full 0xff#8 ∗
         ptsTo (start - 2#64) .full [0#8, 0#8] ∗
         ptsToAny start n ∗ ptsToU8 (start + BitVec.ofNat 64 n) .full 0#8 ∗ _) ⊢
        (ptsToU8 (start - 4#64) .full 0#8 ∗ ptsToU8 (start - 3#64) .full 0xff#8 ∗
         ptsTo (start - 2#64) .full [0#8, 0#8] ∗
         (ptsToAny start n ∗ ptsToU8 (start + BitVec.ofNat 64 n) .full 0#8 ∗ _))) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono htag_ex (sepConj_mono Entails.rfl hbody))
  · simp only [hoff0, ↓reduceIte]
    have hoff_pos : 0 < off' := Nat.pos_of_ne_zero hoff0
    have htag_ex : ptsToU8 (start - 3#64) .full 0xe0#8 ⊢
        (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) :=
      Entails.trans (pure_sepConj_intro_left (by decide : (0xe0#8 : BitVec 8) ≠ 0#8) Entails.rfl)
        (sepExists_intro (Φ := fun tag : BitVec 8 => ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) 0xe0#8)
    have hhdr2 : (ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full 0xff#8) ⊢
        ptsToAny (rawPtr - 4#64) 2 := by
      have hj := ptsToAny_join (addr := rawPtr - 4#64) (m := 1) (n := 1) (by decide)
      rw [show (rawPtr - 4#64) + BitVec.ofNat 64 1 = rawPtr - 3#64 by
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rw [show (-4#64 : BitVec 64) + BitVec.ofNat 64 1 = -3#64 by decide]] at hj
      exact Entails.trans
        (sepConj_mono (ptsTo_to_ptsToAny_len _ _ 1 rfl) (ptsTo_to_ptsToAny_len _ _ 1 rfl)) hj
    have hhdr4 : ((ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full 0xff#8) ∗
        ptsTo (rawPtr - 2#64) .full [0#8, 0#8]) ⊢ ptsToAny (rawPtr - 4#64) 4 := by
      have hj := ptsToAny_join (addr := rawPtr - 4#64) (m := 2) (n := 2) (by decide)
      rw [show (rawPtr - 4#64) + BitVec.ofNat 64 2 = rawPtr - 2#64 by
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rw [show (-4#64 : BitVec 64) + BitVec.ofNat 64 2 = -2#64 by decide]] at hj
      exact Entails.trans (sepConj_mono hhdr2 (ptsTo_to_ptsToAny_len _ _ 2 rfl)) hj
    have hpre_addr : start + BitVec.ofNat 64 (16 * off' - 4) = rawPtr - 4#64 := by
      dsimp only [rawPtr, allocRawPtr]
      rw [show (start + BitVec.ofNat 64 (16 * off')) - 4#64 =
        start + (BitVec.ofNat 64 (16 * off') - 4#64) by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
      simp [BitVec.toNat_ofNat]; omega
    have hpre_join := ptsToAny_join (addr := start) (m := 16 * off' - 4) (n := 4) (by omega)
    rw [hpre_addr, show (16 * off' - 4) + 4 = 16 * off' by omega] at hpre_join
    have hall_join := ptsToAny_join (addr := start) (m := 16 * off')
      (n := stride - 4 - 16 * off') (by omega)
    rw [show 16 * off' + (stride - 4 - 16 * off') = stride - 4 by omega] at hall_join
    let sufRest : SepProp :=
      if rem = 4 then ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
      else ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
        ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem)
    have hslot_any :
        (ptsToAny start (16 * off' - 4) ∗
         ((ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full 0xff#8) ∗
          ptsTo (rawPtr - 2#64) .full [0#8, 0#8]) ∗
         (ptsToAny rawPtr n ∗ ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ sufRest)) ⊢
        ptsToAny start (stride - 4) := by
      have hleft : (ptsToAny start (16 * off' - 4) ∗
          ((ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full 0xff#8) ∗
           ptsTo (rawPtr - 2#64) .full [0#8, 0#8])) ⊢ ptsToAny start (16 * off') :=
        Entails.trans (sepConj_mono Entails.rfl hhdr4) hpre_join
      refine Entails.trans (by sep_perm :
          (ptsToAny start (16 * off' - 4) ∗
           ((ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full 0xff#8) ∗
            ptsTo (rawPtr - 2#64) .full [0#8, 0#8]) ∗
           (ptsToAny rawPtr n ∗ ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ sufRest)) ⊢
          ((ptsToAny start (16 * off' - 4) ∗
            ((ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full 0xff#8) ∗
             ptsTo (rawPtr - 2#64) .full [0#8, 0#8])) ∗
           (ptsToAny rawPtr n ∗ ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ sufRest))) ?_
      exact Entails.trans (sepConj_mono hleft hbody) hall_join
    refine Entails.trans (by unfold sufRest; sep_perm :
        ((ptsToU8 (start - 4#64) .full 0#8 ∗ ptsToU8 (start - 3#64) .full 0xe0#8 ∗
          ptsTo (start - 2#64) .full [offB, 0#8] ∗ ptsToAny start (16 * off' - 4)) ∗
         ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗
         ptsTo (rawPtr - 2#64) .full [0#8, 0#8] ∗
         ptsToAny rawPtr n ∗ ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ sufRest) ⊢
        (ptsToU8 (start - 4#64) .full 0#8 ∗ ptsToU8 (start - 3#64) .full 0xe0#8 ∗
         ptsTo (start - 2#64) .full [offB, 0#8] ∗
         (ptsToAny start (16 * off' - 4) ∗
          ((ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full 0xff#8) ∗
           ptsTo (rawPtr - 2#64) .full [0#8, 0#8]) ∗
          (ptsToAny rawPtr n ∗ ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ sufRest)))) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono htag_ex (sepConj_mono Entails.rfl hslot_any))

private def libcFreeFastStage3aCtDelta (pl : LinkPlacement)
    (group : BitVec 64) (n : Nat) (off : BitVec 8) : List Effect :=
  let lf := pl.atomAddr libc_freeAtom.id
  let sc := mallocngSizeClass n
  let rawPtr := allocRawPtr group n off
  let slotEnd := allocSlotEnd group sc
  pcRangeEffects lf 0x1bc 2 ++
  [.pc (lf + 0x1c4#64), .branch true,
   .pc (lf + 0x1d4#64),
   .pc (lf + 0x1d8#64), .memRead (rawPtr + BitVec.ofNat 64 n) 1,
   .pc (lf + 0x1dc#64), .branch true,
   .pc (lf + 0x1ec#64), .memRead slotEnd 1,
   .pc (lf + 0x1f0#64), .branch true] ++
  pcRangeEffects lf 0x200 8 ++
  [.pc (lf + 0x220#64), .memWrite (rawPtr - 3#64) 1,
   .pc (lf + 0x224#64), .memWrite (rawPtr - 2#64) 2]

private def libcFreeFastStage3bCtDelta (pl : LinkPlacement)
    (metaAddr sp : BitVec 64) : List Effect :=
  let lf := pl.atomAddr libc_freeAtom.id
  let libc := pl.symAddr "__libc"
  let spFree := sp - 0x30#64
  [.pc (lf + 0x228#64), .memRead (metaAddr + 0x1c#64) 4,
   .pc (lf + 0x22c#64), .memRead (metaAddr + 0x18#64) 4] ++
  pcRangeEffects lf 0x230 2 ++
  [.pc (lf + 0x238#64), .branch true,
   .pc (lf + 0x248#64), .branch false] ++
  pcRangeEffects lf 0x24c 2 ++
  [.pc (lf + 0x254#64), .branch false,
   .pc (lf + 0x258#64), .memRead (libc + 3#64) 1] ++
  pcRangeEffects lf 0x25c 2 ++
  [.pc (lf + 0x264#64), .branch true,
   .pc (lf + 0x290#64), .memWrite (metaAddr + 0x1c#64) 4,
   .pc (lf + 0x294#64),
   .pc (lf + 0x280#64), .memRead (spFree + 0x10#64) 8, .memRead (spFree + 0x18#64) 8,
   .pc (lf + 0x284#64), .memRead (spFree + 0x20#64) 8,
   .pc (lf + 0x288#64), .memRead spFree 8, .memRead (spFree + 8#64) 8,
   .pc (lf + 0x28c#64)]

private theorem libcFree_fast_stage3a_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {metaAddr group : BitVec 64}
    {n : Nat} {off : BitVec 8}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hin_x0 : rbIn.x0 = allocRawPtr group n off)
    (hin_x2 : rbIn.x2 = BitVec.ofNat 64 (allocRem n off))
    (hin_x3 : rbIn.x3 = BitVec.ofNat 64
      (mallocngStride (mallocngSizeClass n) + (mallocngStride (mallocngSizeClass n) - 4)))
    (hin_x4 : rbIn.x4 = allocSlotEnd group (mallocngSizeClass n))
    (hin_x5 : rbIn.x5 = group + 0x10#64)
    (hin_x9 : rbIn.x9 = 2#64)
    (hin_x19 : rbIn.x19 = metaAddr)
    (hin_x20 : rbIn.x20 = 1#64)
    (hin_x22 : rbIn.x22 = rb0.x22) (hin_x23 : rbIn.x23 = rb0.x23) (hin_x24 : rbIn.x24 = rb0.x24)
    (hin_x25 : rbIn.x25 = rb0.x25) (hin_x26 : rbIn.x26 = rb0.x26) (hin_x27 : rbIn.x27 = rb0.x27)
    (hin_x28 : rbIn.x28 = rb0.x28) (hin_sp : rbIn.sp = rb0.sp - 0x30#64) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let slotEnd := allocSlotEnd group sc
    let off' := (nextAllocOff n off).toNat
    let rawPtr := allocRawPtr group n off
    let tag := allocHdrTag n off
    ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + 0x1bc#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        ptsToU8 (rawPtr - 3#64) .full tag ∗
        ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗
        ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
        ptsToU8 slotEnd .full 0#8 ∗ H)
      (pl.atomAddr libc_freeAtom.id + 0x228#64)
      (ctx ∗
        (allocTrace m (ct0 ++ libcFreeFastStage3aCtDelta pl group n off) ∗
          ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗
          ptsTo (rawPtr - 2#64) .full [0#8, 0#8] ∗
          ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
          ptsToU8 slotEnd .full 0#8 ∗ H) ∗
        ∃ₛ rbMid, ⌜rbMid.x5 = 2#64 ∧
                   rbMid.x6 = 7#64 ∧
                   rbMid.x7 = pl.symAddr "__libc" ∧
                   rbMid.x19 = metaAddr ∧
                   rbMid.x22 = rb0.x22 ∧ rbMid.x23 = rb0.x23 ∧ rbMid.x24 = rb0.x24 ∧
                   rbMid.x25 = rb0.x25 ∧ rbMid.x26 = rb0.x26 ∧ rbMid.x27 = rb0.x27 ∧
                   rbMid.x28 = rb0.x28 ∧ rbMid.sp = rb0.sp - 0x30#64 ∧ rbMid.simd = rbIn.simd⌝ ∗
          regsOwn rbMid) := by
  intro sc stride slotEnd off' rawPtr tag
  have hsc1 : 1 ≤ sc.val := mallocngSizeClass_ge1 hlo hhi
  have hstr := mallocngStride_bounds sc hsc1
  have hremP := allocRem_props off hlo hhi hn8
  have hst_hi : stride ≤ 131056 := hstr.2.1
  let rem := allocRem n off
  have hrem_lt : rem < stride := hremP.2.2.2.1
  have hsum_body : 16 * off' + n + rem = stride - 4 := hremP.2.2.2.2
  let start := allocSlotStart group sc
  -- +0x1bc..+0x1c0: sub x6, x4, x0; cmp x6, x2
  have hsub111 : allocSlotEnd group (mallocngSizeClass n) - allocRawPtr group n off =
      BitVec.ofNat 64 (n + rem) :=
    bv64_slotEnd_sub_rawPtr start hsum_body
  let ps112 := subPState (BitVec.ofNat 64 (n + rem)) (BitVec.ofNat 64 rem)
  let rb112 : MachineRegs := { rbIn with x6 := BitVec.ofNat 64 (n + rem) }
  let rb113 : MachineRegs := { rb112 with pstate := ps112 }
  refine cps_atom_pureSeq hcode hmode (off := 0x1bc) (n := 2) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0xcb000086#32, 0xeb0200df#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb113)
    (by
      refine evalPureInstrs_cons (rb1 := rb112) ?_
        (evalPureInstrs_cons (rb1 := rb113) ?_ evalPureInstrs_nil)
      · ct_eval; simp only [rb112, hin_x4, hin_x0, hsub111]
      · ct_eval; simp only [rb113, rb112, hin_x2, ps112, subPState]; rfl) ?_
  -- +0x1c4: b.hs +0x1d4 (taken: rem ≤ n + rem)
  have hhs113 : ConditionHolds .CS ps112 = true := by
    dsimp only [ps112]
    rw [conditionHolds_CS_subPState_64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n + rem < 2 ^ 64)]
    exact decide_eq_true (by omega)
  refine cps_atom_condBr hcode hmode (off := 0x1c4) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54000082#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x1d4) (rb' := rb113) (taken := true)
    (by
      ct_eval
      simp only [rb113, hhs113, ↓reduceIte, lf_add pl 0x1c4 0x1d4 0x10#64 (by decide)])
    (by simp only [condBrTaken?, rb113, hhs113]) (by decide) (by decide) ?_
  -- +0x1d4: sub x4, x4, x2  (x4 := rawPtr + n)
  have hsub117 : allocSlotEnd group (mallocngSizeClass n) - BitVec.ofNat 64 (allocRem n off) =
      rawPtr + BitVec.ofNat 64 n :=
    bv64_slotEnd_sub_rem start hsum_body
  let rb118 : MachineRegs := { rb113 with x4 := rawPtr + BitVec.ofNat 64 n }
  refine cps_atom_pure hcode hmode (off := 0x1d4) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xcb020084#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x1d8) (rb' := rb118)
    (by
      ct_eval
      simp only [rb118, rb113, rb112, hin_x4, hin_x2, hsub117,
        lf_add pl 0x1d4 0x1d8 4#64 (by decide)])
    (by decide) (by decide) (by decide) ?_
  -- +0x1d8: ldrb w2, [x4] (reads canary 0#8 at rawPtr + n)
  have h118_x4 : rb118.x4 = rawPtr + BitVec.ofNat 64 n := rfl
  let rb119 : MachineRegs := { rb118 with x2 := 0#64 }
  refine cps_atom_read_in hcode hmode (off := 0x1d8) (dq := .full) (by decide)
    (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0x39400082#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := rawPtr + BitVec.ofNat 64 n) (width := 1) (by ct_eval; simp only [h118_x4, BitVec.add_zero])
    (bs := [0#8]) rfl
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x1dc) (rb' := rb119)
    (by ct_eval; simp only [rb119, lf_add pl 0x1d8 0x1dc 4#64 (by decide)]; rfl)
    (effs := [.memRead (rawPtr + BitVec.ofNat 64 n) 1])
    (by ct_eval; simp only [h118_x4, BitVec.add_zero]) (by decide)
    ⟨_, by unfold ptsToU8; sep_perm⟩ ?_
  -- +0x1dc: cbz w2, +0x1ec (taken)
  have h119_x2 : rb119.x2 = 0#64 := rfl
  have h119_x5 : rb119.x5 = group + 0x10#64 := hin_x5
  have h119_x3 : rb119.x3 = BitVec.ofNat 64 (stride + (stride - 4)) := hin_x3
  refine cps_atom_condBr hcode hmode (off := 0x1dc) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x34000082#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x1ec) (rb' := rb119) (taken := true)
    (by
      ct_eval
      simp only [h119_x2, show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) == 0#64) = true by decide,
        ↓reduceIte, lf_add pl 0x1dc 0x1ec 0x10#64 (by decide)])
    (by simp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, eff_readGpr_2, h119_x2]; rfl)
    (by decide) (by decide) ?_
  -- +0x1ec: ldrb w2, [x5, x3] (reads canary 0#8 at slotEnd)
  have hslotEnd_ea : (group + 0x10#64) + BitVec.ofNat 64 (stride + (stride - 4)) = slotEnd :=
    bv64_group10_add_slotEndOff group stride
  refine cps_atom_read_in hcode hmode (off := 0x1ec) (dq := .full) (by decide)
    (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0x386368a2#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := slotEnd) (width := 1)
    (by ct_eval; simp only [h119_x5, h119_x3, extendVal_uxtx0, hslotEnd_ea])
    (bs := [0#8]) rfl
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x1f0) (rb' := rb119)
    (by
      ct_eval
      simp only [rb119, lf_add pl 0x1ec 0x1f0 4#64 (by decide)]
      rfl)
    (effs := [.memRead slotEnd 1])
    (by ct_eval; simp only [h119_x5, h119_x3, extendVal_uxtx0, hslotEnd_ea]) (by decide)
    ⟨_, by unfold ptsToU8; sep_perm⟩ ?_
  -- +0x1f0: cbz w2, +0x200 (taken)
  refine cps_atom_condBr hcode hmode (off := 0x1f0) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x34000082#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x200) (rb' := rb119) (taken := true)
    (by
      ct_eval
      simp only [h119_x2, show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) == 0#64) = true by decide,
        ↓reduceIte, lf_add pl 0x1f0 0x200 0x10#64 (by decide)])
    (by simp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, eff_readGpr_2, h119_x2]; rfl)
    (by decide) (by decide) ?_
  -- +0x200..+0x208: mov w6, #2; mov w5, #1; lsl w6, w6, w9
  let rb129 : MachineRegs := { rb119 with x6 := 2#64 }
  let rb130 : MachineRegs := { rb129 with x5 := 1#64 }
  let rb131 : MachineRegs := { rb130 with x6 := 8#64 }
  have h130_x6 : rb130.x6 = 2#64 := rfl
  have h130_x9 : rb130.x9 = 2#64 := hin_x9
  refine cps_atom_pureSeq hcode hmode (off := 0x200) (n := 3) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0x52800046#32, 0x52800025#32, 0x1ac920c6#32]
      (by decide +kernel) (by decode_rfl)) (rb' := rb131)
    (by
      refine evalPureInstrs_cons (rb1 := rb129) (by ct_eval; rfl)
        (evalPureInstrs_cons (rb1 := rb130) (by ct_eval; rfl)
          (evalPureInstrs_cons (rb1 := rb131) (by ct_eval; simp only [rb131, h130_x6, h130_x9]; rfl)
            evalPureInstrs_nil))) ?_
  -- +0x20c: adrp x7, __libc
  have hrel_20c : relocSiteAt libc_freeAtom.relocs 0x20c =
      some { offset := 0x20c, kind := .adrpHi21, target := .sym "__libc" false, addend := 0 } := by
    decide +kernel
  refine cps_atom_single_adrp hcode hmode (off := 0x20c) hrel_20c (by decide)
    (by decide +kernel) (by decide +kernel) libcFreeAtom_align ?_
  have hreg_20c : Reg.fromZRBits ((word32OfBytesLE libc_freeAtom.bytes 0x20c).extractLsb' 0 5) = .x7 := by
    decide +kernel
  have htgt_libc : pl.resolveTarget (.sym "__libc" false) 0 = pl.symAddr "__libc" :=
    LinkPlacement.resolveTarget_zero pl (.sym "__libc" false)
  rw [hreg_20c, htgt_libc]
  let rb132 : MachineRegs := { rb131 with x7 := Arm64.Obj.pageOf (pl.symAddr "__libc") }
  change ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x210)
    (ctx ∗ allocTrace m _ ∗ regsOwn rb132 ∗ _) _ _
  -- +0x210: sub w6, w6, #1
  have h132_x6 : rb132.x6 = 8#64 := rfl
  let rb133 : MachineRegs := { rb132 with x6 := 7#64 }
  refine cps_atom_pure hcode hmode (off := 0x210) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x510004c6#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x214) (rb' := rb133)
    (by ct_eval; simp only [rb133, h132_x6, lf_add pl 0x210 0x214 4#64 (by decide)]; rfl)
    (by decide) (by decide) (by decide) ?_
  -- +0x214: add x7, x7, :lo12:__libc
  have hrel_214 : relocSiteAt libc_freeAtom.relocs 0x214 =
      some { offset := 0x214, kind := .addLo12, target := .sym "__libc" false, addend := 0 } := by
    decide +kernel
  refine cps_atom_single_addLo12 hcode hmode (off := 0x214) hrel_214 (by decide)
    (by decide +kernel) (by decide +kernel) libcFreeAtom_align ?_
  have hreg_214_d : Reg.fromSPBits ((word32OfBytesLE libc_freeAtom.bytes 0x214).extractLsb' 0 5) = .x7 := by
    decide +kernel
  have hreg_214_n : Reg.fromSPBits ((word32OfBytesLE libc_freeAtom.bytes 0x214).extractLsb' 5 5) = .x7 := by
    decide +kernel
  rw [hreg_214_d, hreg_214_n, htgt_libc]
  have h133_x7 : rb133.readReg64 .x7 + Arm64.Obj.lo12Of (pl.symAddr "__libc") = pl.symAddr "__libc" :=
    AtomSep.Pure.pageOf_add_lo12Of (pl.symAddr "__libc")
  rw [h133_x7]
  let rb134 : MachineRegs := { rb133 with x7 := pl.symAddr "__libc" }
  change ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x218)
    (ctx ∗ allocTrace m _ ∗ regsOwn rb134 ∗ _) _ _
  -- +0x218..+0x21c: mov w2, #-1; lsl w5, w5, w20
  let rb135 : MachineRegs := { rb134 with x2 := 0xffffffff#64 }
  let rb136 : MachineRegs := { rb135 with x5 := 2#64 }
  have h135_x5 : rb135.x5 = 1#64 := rfl
  have h135_x20 : rb135.x20 = 1#64 := hin_x20
  refine cps_atom_pureSeq hcode hmode (off := 0x218) (n := 2) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0x12800002#32, 0x1ad420a5#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb136)
    (by
      refine evalPureInstrs_cons (rb1 := rb135) (by ct_eval; rfl)
        (evalPureInstrs_cons (rb1 := rb136) (by ct_eval; simp only [rb136, h135_x5, h135_x20]; rfl)
          evalPureInstrs_nil)) ?_
  -- +0x220: sturb w2, [x0, #-0x3] (writes 0xff#8 to rawPtr - 3)
  have h136_x0 : rb136.x0 = rawPtr := hin_x0
  have h136_x2 : rb136.x2 = 0xffffffff#64 := rfl
  refine cps_atom_write_in hcode hmode (off := 0x220) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x381fd002#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := rawPtr - 3#64) (oldBs := [tag]) (newBs := [0xff#8])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x224) (rb' := rb136)
    (by ct_eval; simp only [h136_x0, h136_x2, bv64_add_neg3, lf_add pl 0x220 0x224 4#64 (by decide)]; rfl)
    rfl (effs := [.memWrite (rawPtr - 3#64) 1])
    (by ct_eval; simp only [h136_x0, bv64_add_neg3])
    (F := ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗
          ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ ptsToU8 slotEnd .full 0#8 ∗ H)
    (by unfold ptsToU8; sep_perm)
    (H' := ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗
           ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗
           ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ ptsToU8 slotEnd .full 0#8 ∗ H)
    (by unfold ptsToU8; sep_perm) ?_
  -- +0x224: sturh wzr, [x0, #-0x2] (writes [0#8, 0#8] to rawPtr - 2)
  refine cps_atom_write_in hcode hmode (off := 0x224) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x781fe01f#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := rawPtr - 2#64) (oldBs := leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) (newBs := [0#8, 0#8])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x228) (rb' := rb136)
    (by ct_eval; simp only [h136_x0, bv64_add_neg2, lf_add pl 0x224 0x228 4#64 (by decide)]; rfl)
    (by simp [leBytes16]) (effs := [.memWrite (rawPtr - 2#64) 2])
    (by ct_eval; simp only [h136_x0, bv64_add_neg2])
    (F := ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗
          ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ ptsToU8 slotEnd .full 0#8 ∗ H)
    (by sep_perm)
    (H' := ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗
           ptsTo (rawPtr - 2#64) .full [0#8, 0#8] ∗
           ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ ptsToU8 slotEnd .full 0#8 ∗ H)
    (by sep_perm) ?_
  -- Finish Stage 3a at +0x228
  refine cps_finish_trace
    (ct2 := ct0 ++ libcFreeFastStage3aCtDelta pl group n off)
    (by
      unfold libcFreeFastStage3aCtDelta
      dsimp only [sc, rawPtr, slotEnd]
      simp only [pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]) ?_
  have hrbMid :
      rb136.x5 = 2#64 ∧ rb136.x6 = 7#64 ∧ rb136.x7 = pl.symAddr "__libc" ∧
      rb136.x19 = metaAddr ∧
      rb136.x22 = rb0.x22 ∧ rb136.x23 = rb0.x23 ∧ rb136.x24 = rb0.x24 ∧
      rb136.x25 = rb0.x25 ∧ rb136.x26 = rb0.x26 ∧ rb136.x27 = rb0.x27 ∧
      rb136.x28 = rb0.x28 ∧ rb136.sp = rb0.sp - 0x30#64 ∧ rb136.simd = rbIn.simd :=
    ⟨rfl, rfl, rfl, hin_x19, hin_x22, hin_x23, hin_x24, hin_x25, hin_x26, hin_x27, hin_x28, hin_sp, rfl⟩
  refine Entails.trans (by sep_perm :
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage3aCtDelta pl group n off) ∗
        regsOwn rb136 ∗
        ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗ ptsTo (rawPtr - 2#64) .full [0#8, 0#8] ∗
        ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ ptsToU8 slotEnd .full 0#8 ∗ H) ⊢
      (ctx ∗
        (allocTrace m (ct0 ++ libcFreeFastStage3aCtDelta pl group n off) ∗
          ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗ ptsTo (rawPtr - 2#64) .full [0#8, 0#8] ∗
          ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ ptsToU8 slotEnd .full 0#8 ∗ H) ∗
        regsOwn rb136)) ?_
  exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (entails_exists_regs rb136 hrbMid))

private theorem libcFree_fast_stage3b_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {sc : Fin 48} {dq : Dfrac}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hin_x5 : rbIn.x5 = 2#64)
    (hin_x6 : rbIn.x6 = 7#64)
    (hin_x7 : rbIn.x7 = pl.symAddr "__libc")
    (hin_x19 : rbIn.x19 = metaAddr)
    (hin_x22 : rbIn.x22 = rb0.x22) (hin_x23 : rbIn.x23 = rb0.x23) (hin_x24 : rbIn.x24 = rb0.x24)
    (hin_x25 : rbIn.x25 = rb0.x25) (hin_x26 : rbIn.x26 = rb0.x26) (hin_x27 : rbIn.x27 = rb0.x27)
    (hin_x28 : rbIn.x28 = rb0.x28) (hin_sp : rbIn.sp = rb0.sp - 0x30#64) :
    ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + 0x228#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        LibcFreeSavedStack rb0.sp rb0 ∗
        allocGlobalsOwn pl metaAddr sc dq ∗
        allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ H)
      rb0.x30
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage3bCtDelta pl metaAddr rb0.sp) ∗
        (LibcFreeSavedStack rb0.sp rb0 ∗
          allocGlobalsOwn pl metaAddr sc dq ∗
          allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ H) ∗
        ∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
                   rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧ rbOut.simd = rbIn.simd⌝ ∗
          regsOwn rbOut) := by
  let spFree := rb0.sp - 0x30#64
  have hspF_chk : ((spFree &&& 15#64) == 0#64) = true :=
    checkSP_aligned_sp spFree (mod16_sub_aligned hsp (by decide))
  have hspF_add30 : spFree + 0x30#64 = rb0.sp := BitVec.sub_add_cancel rb0.sp 0x30#64
  -- +0x228: ldr w4, [x19, #0x1c] (freed_mask = 4#32)
  obtain ⟨FmF, hFmF⟩ := allocMetaOwn_focus_freed arenaBase metaAddr group sc
  let rb139 : MachineRegs := { rbIn with x4 := 4#64 }
  refine cps_atom_read_in hcode hmode (off := 0x228) (dq := .full) (by decide)
    (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0xb9401e64#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := metaAddr + 0x1c#64) (width := 4) (by ct_eval; simp only [hin_x19])
    (bs := leBytes32 4#32) (by simp [leBytes32])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x22c) (rb' := rb139)
    (by ct_eval; simp only [rb139, lf_add pl 0x228 0x22c 4#64 (by decide)]; rfl)
    (effs := [.memRead (metaAddr + 0x1c#64) 4]) (by ct_eval; simp only [hin_x19]) (by decide)
    ⟨_, by rw [hFmF 4#32]; unfold ptsToU32; sep_perm⟩ ?_
  -- +0x22c: ldr w0, [x19, #0x18] (avail_mask = 0#32)
  have h139_x19 : rb139.x19 = metaAddr := hin_x19
  obtain ⟨FmA, hFmA⟩ := allocMetaOwn_focus_avail arenaBase metaAddr group sc 4#32
  let rb140 : MachineRegs := { rb139 with x0 := 0#64 }
  refine cps_atom_read_in hcode hmode (off := 0x22c) (dq := .full) (by decide)
    (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0xb9401a60#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := metaAddr + 0x18#64) (width := 4) (by ct_eval; simp only [h139_x19])
    (bs := leBytes32 0#32) (by simp [leBytes32])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x230) (rb' := rb140)
    (by ct_eval; simp only [rb140, lf_add pl 0x22c 0x230 4#64 (by decide)]; rfl)
    (effs := [.memRead (metaAddr + 0x18#64) 4]) (by ct_eval; simp only [h139_x19]) (by decide)
    ⟨_, by rw [hFmA]; unfold ptsToU32; sep_perm⟩ ?_
  -- +0x230..+0x234: orr w0, w0, w4; tst w5, w0
  let rb141 : MachineRegs := { rb140 with x0 := 4#64 }
  let rb142 : MachineRegs := { rb141 with pstate := logicalPState 0#32 }
  have h140_x0 : rb140.x0 = 0#64 := rfl
  have h140_x4 : rb140.x4 = 4#64 := rfl
  have h141_x0 : rb141.x0 = 4#64 := rfl
  have h141_x5 : rb141.x5 = 2#64 := hin_x5
  refine cps_atom_pureSeq hcode hmode (off := 0x230) (n := 2) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0x2a040000#32, 0x6a0000bf#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb142)
    (by
      refine evalPureInstrs_cons (rb1 := rb141) (by ct_eval; simp only [rb141, h140_x0, h140_x4]; rfl)
        (evalPureInstrs_cons (rb1 := rb142) (by ct_eval; simp only [rb142, h141_x5, h141_x0]; rfl)
          evalPureInstrs_nil)) ?_
  -- +0x238: b.eq +0x248 (taken)
  have h142_ps : rb142.pstate = logicalPState 0#32 := rfl
  have h142_x4 : rb142.x4 = 4#64 := rfl
  have h142_x5 : rb142.x5 = 2#64 := hin_x5
  have h142_x0 : rb142.x0 = 4#64 := rfl
  refine cps_atom_condBr hcode hmode (off := 0x238) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54000080#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x248) (rb' := rb142) (taken := true)
    (by
      ct_eval
      simp only [h142_ps, conditionHolds_EQ_logicalPState, beq_self_eq_true, ↓reduceIte,
        lf_add pl 0x238 0x248 0x10#64 (by decide)])
    (by simp only [condBrTaken?, h142_ps, conditionHolds_EQ_logicalPState, beq_self_eq_true])
    (by decide) (by decide) ?_
  -- +0x248: cbz w4, +0x2a0 (not taken: w4 = 4)
  refine cps_atom_condBr hcode hmode (off := 0x248) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x340002c4#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x24c) (rb' := rb142) (taken := false)
    (by
      ct_eval
      simp only [h142_x4, show (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) == 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte, lf_add pl 0x248 0x24c 4#64 (by decide)])
    (by simp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, eff_readGpr_4, h142_x4]; rfl)
    (by decide) (by decide) ?_
  -- +0x24c..+0x250: add w0, w5, w0; cmp w0, w6
  let rb148 : MachineRegs := { rb142 with x0 := 6#64 }
  let rb149 : MachineRegs := { rb148 with pstate := subPState 6#32 7#32 }
  have h148_x0 : rb148.x0 = 6#64 := rfl
  have h148_x6 : rb148.x6 = 7#64 := hin_x6
  refine cps_atom_pureSeq hcode hmode (off := 0x24c) (n := 2) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0x0b0000a0#32, 0x6b06001f#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb149)
    (by
      refine evalPureInstrs_cons (rb1 := rb148) (by ct_eval; simp only [rb148, h142_x5, h142_x0]; rfl)
        (evalPureInstrs_cons (rb1 := rb149) (by ct_eval; simp only [rb149, h148_x0, h148_x6]; rfl)
          evalPureInstrs_nil)) ?_
  -- +0x254: b.eq +0x2a0 (not taken: 6 ≠ 7)
  have h149_ps : rb149.pstate = subPState 6#32 7#32 := rfl
  have h149_x7 : rb149.x7 = pl.symAddr "__libc" := hin_x7
  refine cps_atom_condBr hcode hmode (off := 0x254) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54000260#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x258) (rb' := rb149) (taken := false)
    (by
      ct_eval
      simp only [h149_ps, conditionHolds_EQ_subPState, show ((6#32 : BitVec 32) == 7#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, lf_add pl 0x254 0x258 4#64 (by decide)])
    (by simp only [condBrTaken?, h149_ps, conditionHolds_EQ_subPState]; rfl)
    (by decide) (by decide) ?_
  -- +0x258: ldrb w0, [x7, #0x3] (__libc.need_locks = 0#8)
  obtain ⟨FgT, hFgT⟩ := allocGlobalsOwn_focus_needLocks pl metaAddr sc dq
  let rb151 : MachineRegs := { rb149 with x0 := 0#64 }
  refine cps_atom_read_in hcode hmode (off := 0x258) (dq := dq) (by decide)
    (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0x39400ce0#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := pl.symAddr "__libc" + 3#64) (width := 1) (by ct_eval; simp only [h149_x7])
    (bs := [0#8]) rfl
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x25c) (rb' := rb151)
    (by ct_eval; simp only [rb151, lf_add pl 0x258 0x25c 4#64 (by decide)]; rfl)
    (effs := [.memRead (pl.symAddr "__libc" + 3#64) 1]) (by ct_eval; simp only [h149_x7]) (by decide)
    ⟨_, by rw [hFgT]; unfold ptsToU8; sep_perm⟩ ?_
  -- +0x25c..+0x260: add w2, w5, w4 (w2 := 6); tst w0, #0xff
  let rb152 : MachineRegs := { rb151 with x2 := 6#64 }
  let rb153 : MachineRegs := { rb152 with pstate := logicalPState 0#32 }
  have h151_x5 : rb151.x5 = 2#64 := hin_x5
  have h151_x4 : rb151.x4 = 4#64 := rfl
  have h152_x0 : rb152.x0 = 0#64 := rfl
  refine cps_atom_pureSeq hcode hmode (off := 0x25c) (n := 2) libcFreeAtom_align
    (decodeAtomPureRun_of_words [0x0b0400a2#32, 0x72001c1f#32] (by decide +kernel) (by decode_rfl))
    (rb' := rb153)
    (by
      refine evalPureInstrs_cons (rb1 := rb152) (by ct_eval; simp only [rb152, h151_x5, h151_x4]; rfl)
        (evalPureInstrs_cons (rb1 := rb153) (by ct_eval; simp only [rb153, h152_x0]; rfl)
          evalPureInstrs_nil)) ?_
  -- +0x264: b.eq +0x290 (taken: single-threaded fast store!)
  have h153_ps : rb153.pstate = logicalPState 0#32 := rfl
  have h153_x2 : rb153.x2 = 6#64 := rfl
  have h153_x19 : rb153.x19 = metaAddr := hin_x19
  refine cps_atom_condBr hcode hmode (off := 0x264) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x54000160#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x290) (rb' := rb153) (taken := true)
    (by
      ct_eval
      simp only [h153_ps, conditionHolds_EQ_logicalPState, beq_self_eq_true, ↓reduceIte,
        lf_add pl 0x264 0x290 0x2c#64 (by decide)])
    (by simp only [condBrTaken?, h153_ps, conditionHolds_EQ_logicalPState, beq_self_eq_true])
    (by decide) (by decide) ?_
  -- +0x290: str w2, [x19, #0x1c] (non-atomic fast-path update: freed_mask 4 → 6!)
  refine cps_atom_write_in hcode hmode (off := 0x290) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0xb9001e62#32 (by decide +kernel) (by decode_rfl)) rfl
    (ea := metaAddr + 0x1c#64) (oldBs := leBytes32 4#32) (newBs := leBytes32 6#32)
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x294) (rb' := rb153)
    (by ct_eval; simp only [h153_x19, h153_x2, lf_add pl 0x290 0x294 4#64 (by decide)]; rfl)
    rfl (effs := [.memWrite (metaAddr + 0x1c#64) 4])
    (by ct_eval; simp only [h153_x19])
    (F := LibcFreeSavedStack rb0.sp rb0 ∗ allocGlobalsOwn pl metaAddr sc dq ∗ FmF ∗ H)
    (by rw [hFmF 4#32]; unfold ptsToU32; sep_perm)
    (H' := LibcFreeSavedStack rb0.sp rb0 ∗ allocGlobalsOwn pl metaAddr sc dq ∗
           allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ H)
    (by rw [hFmF 6#32]; unfold ptsToU32; sep_perm) ?_
  -- +0x294: b +0x280
  refine cps_atom_pure hcode hmode (off := 0x294) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align (atom_decode_of_word 0x17fffffb#32 (by decide +kernel) (by decode_rfl))
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x280) (rb' := rb153)
    (by ct_eval; simp only [lf_add pl 0x294 0x280 0xffffffffffffffec#64 (by decide)])
    (by decide) (by decide) (by decide) ?_
  -- +0x280: ldp x19, x20, [sp, #0x10]
  have h153_sp : rb153.sp = spFree := hin_sp
  let rb161 : MachineRegs := { rb153 with x19 := rb0.x19, x20 := rb0.x20 }
  refine cps_atom_read_in hcode hmode (off := 0x280) (dq := .full) (by decide)
    (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0xa94153f3#32 (by decide +kernel) (by decode_rfl))
    (by sp_chk_unfold; rw [h153_sp]; exact hspF_chk)
    (ea := spFree + 0x10#64) (width := 16) (by ct_eval; simp only [h153_sp]; rfl)
    (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (by simp [leBytes64])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x284) (rb' := rb161)
    (by
      ct_eval
      simp only [rb161, word64OfBytesLE_pair_lo, word64OfBytesLE_pair_hi,
        lf_add pl 0x280 0x284 4#64 (by decide)])
    (effs := [.memRead (spFree + 0x10#64) 8, .memRead (spFree + 0x18#64) 8])
    (by ct_eval; simp only [h153_sp, BitVec.add_assoc, show (0x10#64 : BitVec 64) + 8#64 = 0x18#64 by decide])
    (by decide) ⟨_, by unfold LibcFreeSavedStack; dsimp only [spFree]; sep_perm⟩ ?_
  -- +0x284: ldr x21, [sp, #0x20]
  have h161_sp : rb161.sp = spFree := hin_sp
  let rb162 : MachineRegs := { rb161 with x21 := rb0.x21 }
  refine cps_atom_read_in hcode hmode (off := 0x284) (dq := .full) (by decide)
    (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0xf94013f5#32 (by decide +kernel) (by decode_rfl))
    (by sp_chk_unfold; rw [h161_sp]; exact hspF_chk)
    (ea := spFree + 0x20#64) (width := 8) (by ct_eval; simp only [h161_sp])
    (bs := leBytes64 rb0.x21) (by simp [leBytes64])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x288) (rb' := rb162)
    (by
      ct_eval
      simp only [rb162, decodeMem_u64, lf_add pl 0x284 0x288 4#64 (by decide)])
    (effs := [.memRead (spFree + 0x20#64) 8]) (by ct_eval; simp only [h161_sp]) (by decide)
    ⟨_, by unfold LibcFreeSavedStack ptsToU64; dsimp only [spFree]; sep_perm⟩ ?_
  -- +0x288: ldp x29, x30, [sp], #0x30
  have h162_sp : rb162.sp = spFree := hin_sp
  let rb163 : MachineRegs := { rb162 with x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp }
  refine cps_atom_read_in hcode hmode (off := 0x288) (dq := .full) (by decide)
    (by rw [libcFreeAtom_len]; decide) (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0xa8c37bfd#32 (by decide +kernel) (by decode_rfl))
    (by sp_chk_unfold; rw [h162_sp]; exact hspF_chk)
    (ea := spFree) (width := 16) (by ct_eval; simp only [h162_sp]; rfl)
    (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (by simp [leBytes64])
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x28c) (rb' := rb163)
    (by
      ct_eval
      simp only [rb163, h162_sp, hspF_add30, word64OfBytesLE_pair_lo, word64OfBytesLE_pair_hi,
        lf_add pl 0x288 0x28c 4#64 (by decide)])
    (effs := [.memRead spFree 8, .memRead (spFree + 8#64) 8]) (by ct_eval; simp only [h162_sp]) (by decide)
    ⟨_, by unfold LibcFreeSavedStack; dsimp only [spFree]; sep_perm⟩ ?_
  -- +0x28c: ret
  refine cps_atom_ret hcode hmode (off := 0x28c) (by decide) (by rw [libcFreeAtom_len]; decide)
    (by decide +kernel) libcFreeAtom_align
    (atom_decode_of_word 0xd65f03c0#32 (by decide +kernel) (by decode_rfl)) ?_
  change ReachesEffAt onExit rb0.x30 _ _ _
  refine cps_finish_trace
    (ct2 := ct0 ++ libcFreeFastStage3bCtDelta pl metaAddr rb0.sp)
    (by
      unfold libcFreeFastStage3bCtDelta
      dsimp only [spFree]
      simp only [pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]) ?_
  have hmask : GprMaskEq calleeSavedGprMask rb0 rb163 :=
    gprMaskEq_callee_of_eq rfl rfl rfl hin_x22 hin_x23 hin_x24 hin_x25 hin_x26 hin_x27 hin_x28
      rfl rfl rfl
  have hrbOut : GprMaskEq calleeSavedGprMask rb0 rb163 ∧
      rb163.sp = rb0.sp ∧ rb163.x30 = rb0.x30 ∧ rb163.simd = rbIn.simd :=
    ⟨hmask, rfl, rfl, rfl⟩
  refine Entails.trans (by sep_perm :
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage3bCtDelta pl metaAddr rb0.sp) ∗
        regsOwn rb163 ∗
        LibcFreeSavedStack rb0.sp rb0 ∗ allocGlobalsOwn pl metaAddr sc dq ∗
        allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ H) ⊢
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage3bCtDelta pl metaAddr rb0.sp) ∗
        (LibcFreeSavedStack rb0.sp rb0 ∗ allocGlobalsOwn pl metaAddr sc dq ∗
         allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ H) ∗ regsOwn rb163)) ?_
  exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (entails_exists_regs rb163 hrbOut)))

/-- Mode-polymorphic (`AllocEffMode`: `.ct` or `.erased`) proof of fast-path `__libc_free`
    Stage 3 (`+0x1bc → rb0.x30`), verifying end-of-allocation and end-of-slot canaries,
    vacating header bytes at `rawPtr - 3..rawPtr`, checking `__libc.need_locks == 0`,
    executing the single non-atomic `str w2, [x19, #0x1c]` (`freed_mask : 4 → 6`),
    restoring callee-saved registers & the 48-byte stack frame, and reassembling
    `allocEnvOwn pl arenaBase metaAddr group (mallocngSizeClass n) (nextAllocOff n off) dq`
    and `StackAny rb0.sp cap`. -/
public theorem libcFree_fast_stage3_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hva : AllocArenaValid arenaBase metaAddr group (mallocngSizeClass n))
    (hsp : rb0.sp.toNat % 16 = 0)
    (hcap : ctFreeStackNeed ≤ cap) (hspCap : cap ≤ rb0.sp.toNat)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hin_x0 : rbIn.x0 = allocRawPtr group n off)
    (hin_x2 : rbIn.x2 = BitVec.ofNat 64 (allocRem n off))
    (hin_x3 : rbIn.x3 = BitVec.ofNat 64
      (mallocngStride (mallocngSizeClass n) + (mallocngStride (mallocngSizeClass n) - 4)))
    (hin_x4 : rbIn.x4 = allocSlotEnd group (mallocngSizeClass n))
    (hin_x5 : rbIn.x5 = group + 0x10#64)
    (hin_x9 : rbIn.x9 = 2#64)
    (hin_x19 : rbIn.x19 = metaAddr)
    (hin_x20 : rbIn.x20 = 1#64)
    (hin_x22 : rbIn.x22 = rb0.x22) (hin_x23 : rbIn.x23 = rb0.x23) (hin_x24 : rbIn.x24 = rb0.x24)
    (hin_x25 : rbIn.x25 = rb0.x25) (hin_x26 : rbIn.x26 = rb0.x26) (hin_x27 : rbIn.x27 = rb0.x27)
    (hin_x28 : rbIn.x28 = rb0.x28) (hin_sp : rbIn.sp = rb0.sp - 0x30#64) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let start := allocSlotStart group sc
    let slotEnd := allocSlotEnd group sc
    let offB := nextAllocOff n off
    let off' := offB.toNat
    let rawPtr := allocRawPtr group n off
    let rem := allocRem n off
    let tag := allocHdrTag n off
    let sufRest : SepProp :=
      if rem = 4 then ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
      else ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
        ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem)
    ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id + 0x1bc#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        StackAny (rb0.sp - 0x30#64) (cap - 0x30) ∗ LibcFreeSavedStack rb0.sp rb0 ∗
        allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
        (if off' = 0 then emp
         else
           ptsToU8 (start - 4#64) .full 0#8 ∗
           ptsToU8 (start - 3#64) .full 0xe0#8 ∗
           ptsTo (start - 2#64) .full [offB, 0#8] ∗
           ptsToAny start (16 * off' - 4)) ∗
        ptsToU8 (rawPtr - 4#64) .full 0#8 ∗
        ptsToU8 (rawPtr - 3#64) .full tag ∗
        ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗
        ptsToAny rawPtr n ∗
        ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
        sufRest ∗ ptsToU8 slotEnd .full 0#8 ∗ H)
      rb0.x30
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage3CtDelta pl metaAddr group n off rb0.sp) ∗
        allocEnvOwn pl arenaBase metaAddr group sc offB dq ∗ StackAny rb0.sp cap ∗ H ∗
        ∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
                   rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧ rbOut.simd = rbIn.simd⌝ ∗
          regsOwn rbOut) := by
  intro sc stride start slotEnd offB off' rawPtr rem tag sufRest
  let preSlot : SepProp :=
    if off' = 0 then emp
    else
      ptsToU8 (start - 4#64) .full 0#8 ∗
      ptsToU8 (start - 3#64) .full 0xe0#8 ∗
      ptsTo (start - 2#64) .full [offB, 0#8] ∗
      ptsToAny start (16 * off' - 4)
  let H3a : SepProp :=
    StackAny (rb0.sp - 0x30#64) (cap - 0x30) ∗ LibcFreeSavedStack rb0.sp rb0 ∗
    allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
    preSlot ∗ ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToAny rawPtr n ∗ sufRest ∗ H
  have h3a := libcFree_fast_stage3a_m_ok (m := m) (onExit := onExit) (ctx := ctx) (H := H3a)
    (metaAddr := metaAddr) (group := group) (n := n) (off := off)
    (rb0 := rb0) (rbIn := rbIn) (ct0 := ct0)
    hcode hmode hlo hhi hn8
    hin_x0 hin_x2 hin_x3 hin_x4 hin_x5 hin_x9 hin_x19 hin_x20
    hin_x22 hin_x23 hin_x24 hin_x25 hin_x26 hin_x27 hin_x28 hin_sp
  refine reachesEffAt_bind_exists_regs
    (ReachesEffAt.conseq (by unfold H3a preSlot; sep_perm) h3a Entails.rfl) ?_
  intro rbMid hMid
  rcases hMid with ⟨hx5, hx6, hx7, hx19, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hspM, hsimdM⟩
  let H3b : SepProp :=
    StackAny (rb0.sp - 0x30#64) (cap - 0x30) ∗
    preSlot ∗ ptsToU8 (rawPtr - 4#64) .full 0#8 ∗
    ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗ ptsTo (rawPtr - 2#64) .full [0#8, 0#8] ∗
    ptsToAny rawPtr n ∗ ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
    sufRest ∗ ptsToU8 slotEnd .full 0#8 ∗ H
  have h3b := libcFree_fast_stage3b_m_ok (m := m) (onExit := onExit) (ctx := ctx) (H := H3b)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group) (sc := sc) (dq := dq)
    (rb0 := rb0) (rbIn := rbMid) (ct0 := ct0 ++ libcFreeFastStage3aCtDelta pl group n off)
    hcode hmode hsp hx5 hx6 hx7 hx19 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hspM
  have hdelta :
      ct0 ++ libcFreeFastStage3aCtDelta pl group n off ++ libcFreeFastStage3bCtDelta pl metaAddr rb0.sp =
      ct0 ++ libcFreeFastStage3CtDelta pl metaAddr group n off rb0.sp := by
    unfold libcFreeFastStage3aCtDelta libcFreeFastStage3bCtDelta libcFreeFastStage3CtDelta
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hdelta, hsimdM] at h3b
  have hslot := allocFree_reassemble_slot (group := group) (n := n) (off := off) hlo hhi hn8
  have hstk : (StackAny (rb0.sp - 0x30#64) (cap - 0x30) ∗ LibcFreeSavedStack rb0.sp rb0) ⊢
      StackAny rb0.sp cap :=
    Entails.trans (sepConj_mono Entails.rfl (libcFreeSavedStack_to_any rb0.sp rb0))
      (stackAny_join (sp := rb0.sp) (cap := cap) (frame := 0x30) hcap hspCap)
  refine ReachesEffAt.conseq (by unfold H3a H3b; sep_perm) h3b ?_
  let postRegs : SepProp :=
    ∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
               rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧ rbOut.simd = rbIn.simd⌝ ∗
      regsOwn rbOut
  refine Entails.trans (by unfold H3b preSlot sufRest postRegs; sep_perm :
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage3CtDelta pl metaAddr group n off rb0.sp) ∗
        (LibcFreeSavedStack rb0.sp rb0 ∗ allocGlobalsOwn pl metaAddr sc dq ∗
         allocMetaOwn arenaBase metaAddr group sc 6#32 ∗ H3b) ∗ postRegs) ⊢
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastStage3CtDelta pl metaAddr group n off rb0.sp) ∗
        (allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗
         ((if off' = 0 then emp
           else
             ptsToU8 (start - 4#64) .full 0#8 ∗ ptsToU8 (start - 3#64) .full 0xe0#8 ∗
             ptsTo (start - 2#64) .full [offB, 0#8] ∗ ptsToAny start (16 * off' - 4)) ∗
          ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗
          ptsTo (rawPtr - 2#64) .full [0#8, 0#8] ∗ ptsToAny rawPtr n ∗
          ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
          (if rem = 4 then ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
           else ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem))) ∗
         ptsToU8 slotEnd .full 0#8) ∗
        (StackAny (rb0.sp - 0x30#64) (cap - 0x30) ∗ LibcFreeSavedStack rb0.sp rb0) ∗ H ∗ postRegs)) ?_
  have hEnv :
      (allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 6#32 ∗
        ((if off' = 0 then emp
          else
            ptsToU8 (start - 4#64) .full 0#8 ∗ ptsToU8 (start - 3#64) .full 0xe0#8 ∗
            ptsTo (start - 2#64) .full [offB, 0#8] ∗ ptsToAny start (16 * off' - 4)) ∗
         ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full 0xff#8 ∗
         ptsTo (rawPtr - 2#64) .full [0#8, 0#8] ∗ ptsToAny rawPtr n ∗
         ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
         (if rem = 4 then ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
          else ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
            ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem))) ∗
        ptsToU8 slotEnd .full 0#8) ⊢
      allocEnvOwn pl arenaBase metaAddr group sc offB dq := by
    unfold allocEnvOwn
    dsimp only [sc, stride, start, slotEnd, offB]
    refine Entails.trans (pure_sepConj_intro_left hva Entails.rfl) ?_
    exact sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl
          (Entails.trans (sepConj_mono hslot Entails.rfl) (by sep_perm))))
  exact sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl
      (sepConj_mono hEnv (sepConj_mono hstk Entails.rfl)))

/-! ## 6. Combined `__libc_free` / `free` Fast-Path Theorems & Specializations -/

/-- Mode-polymorphic (`AllocEffMode`: `.ct` or `.erased`) end-to-end proof of fast-path
    `__libc_free` (`pl.symAddr "__libc_free" → rb.x30`) over arbitrary `LinkPlacement`,
    symbolic size class `sc = mallocngSizeClass n` (`16 ≤ n ≤ 131048`, `8 ∣ n`), and
    arbitrary cycling offset `off : BitVec 8`. Produces exact deterministic trace delta
    `libcFreeFastCtDelta pl arenaBase metaAddr group n off rb.sp` (zero `stxr`, zero
    syscalls), restores `allocEnvOwn ... (nextAllocOff n off) dq` and `StackAny rb.sp cap`,
    and preserves all callee-saved GPRs, `sp`, `x30`, and `simd`. -/
public theorem libcFree_fast_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group rawPtr : BitVec 64}
    {sc : Fin 48} {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hsym_lf : pl.symAddr "__libc_free" = pl.atomAddr libc_freeAtom.id)
    (hsym_ctx : pl.symAddr "__malloc_context" = pl.atomAddr malloc_contextAtom.id)
    (hsym_sc : pl.symAddr "__malloc_size_classes" = pl.atomAddr malloc_size_classesAtom.id)
    (hx0 : rb.x0 = rawPtr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : ctFreeStackNeed ≤ cap) :
    ReachesEffAt onExit (pl.symAddr "__libc_free")
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗
        ptsToAny rawPtr n ∗ allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb.sp cap ∗ F)
      rb.x30
      (ctx ∗ allocTrace m (ct0 ++ libcFreeFastCtDelta pl arenaBase metaAddr group n off rb.sp) ∗
        allocEnvOwn pl arenaBase metaAddr group sc (nextAllocOff n off) dq ∗
        StackAny rb.sp cap ∗ F ∗
        ∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb rbOut ∧
                   rbOut.sp = rb.sp ∧ rbOut.x30 = rb.x30 ∧ rbOut.simd = rb.simd⌝ ∗
          regsOwn rbOut) := by
  rw [hsym_lf]
  -- Extract pure invariants from `allocHeldOwn` and stack capacity from `StackAny rb.sp cap`
  refine ReachesEffAt.conseq
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono (stackAny_split (sp := rb.sp) (cap := cap) (frame := 0x30) hcap) Entails.rfl))))))
    ?_ Entails.rfl
  refine ReachesEffAt.conseq
    (by unfold allocHeldOwn; dsimp only []; sep_perm :
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsToAny rawPtr n ∗
        allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        (⌜cap ≤ rb.sp.toNat ∧ 0x30 ≤ rb.sp.toNat⌝ ∗
         StackAny (rb.sp - 0x30#64) (cap - 0x30) ∗ ptsToAny (rb.sp - 0x30#64) 0x30) ∗ F) ⊢
      (⌜AllocArenaValid arenaBase metaAddr group sc ∧
         sc = mallocngSizeClass n ∧ 16 ≤ n ∧ n ≤ 131048 ∧ n % 8 = 0 ∧
         rawPtr = allocRawPtr group n off⌝ ∗
       ⌜cap ≤ rb.sp.toNat ∧ 0x30 ≤ rb.sp.toNat⌝ ∗
       ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗
       ptsToAny (rb.sp - 0x30#64) 0x30 ∗ StackAny (rb.sp - 0x30#64) (cap - 0x30) ∗
       allocGlobalsOwn pl metaAddr sc dq ∗ allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
       (if (nextAllocOff n off).toNat = 0 then emp
        else
          ptsToU8 (allocSlotStart group sc - 4#64) .full 0#8 ∗
          ptsToU8 (allocSlotStart group sc - 3#64) .full 0xe0#8 ∗
          ptsTo (allocSlotStart group sc - 2#64) .full [nextAllocOff n off, 0#8] ∗
          ptsToAny (allocSlotStart group sc) (16 * (nextAllocOff n off).toNat - 4)) ∗
       ptsToU8 (rawPtr - 4#64) .full 0#8 ∗
       ptsToU8 (rawPtr - 3#64) .full (allocHdrTag n off) ∗
       ptsTo (rawPtr - 2#64) .full
         (leBytes16 (BitVec.ofNat 16 (mallocngStride sc / 16 + (nextAllocOff n off).toNat))) ∗
       ptsToAny rawPtr n ∗
       ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
       (if allocRem n off = 4 then ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
        else ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (allocRem n off - 6) ∗
          ptsToU8 (allocSlotEnd group sc - 5#64) .full 0#8 ∗
          ptsToU32 (allocSlotEnd group sc - 4#64) .full (BitVec.ofNat 32 (allocRem n off))) ∗
       ptsToU8 (allocSlotEnd group sc) .full 0#8 ∗ F))
    ?_ Entails.rfl
  refine ReachesEffAt.pure_left ?_
  intro ⟨hva, hsc, hlo, hhi, hn8, hraw⟩
  refine ReachesEffAt.pure_left ?_
  intro ⟨hspCap, _⟩
  subst hsc; subst hraw
  let sc := mallocngSizeClass n
  let stride := mallocngStride sc
  let start := allocSlotStart group sc
  let slotEnd := allocSlotEnd group sc
  let offB := nextAllocOff n off
  let off' := offB.toNat
  let rawPtr := allocRawPtr group n off
  let rem := allocRem n off
  let tag := allocHdrTag n off
  let preSlot : SepProp :=
    if off' = 0 then emp
    else
      ptsToU8 (start - 4#64) .full 0#8 ∗
      ptsToU8 (start - 3#64) .full 0xe0#8 ∗
      ptsTo (start - 2#64) .full [offB, 0#8] ∗
      ptsToAny start (16 * off' - 4)
  let sufRest : SepProp :=
    if rem = 4 then ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
    else ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
      ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem)
  let H1 : SepProp :=
    StackAny (rb.sp - 0x30#64) (cap - 0x30) ∗ preSlot ∗
    ptsToAny rawPtr n ∗
    ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗ sufRest ∗ ptsToU8 slotEnd .full 0#8 ∗ F
  -- Stage 1: +0x000 → +0x100
  have h1 := libcFree_fast_stage1_m_ok (m := m) (onExit := onExit) (ctx := ctx) (H := H1)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
    (n := n) (off := off) (dq := dq) (rb0 := rb) (rbIn := rb) (ct0 := ct0)
    hcode hmode hsym_ctx hva hsp hlo hhi hn8
    hx0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine reachesEffAt_bind_exists_regs
    (ReachesEffAt.conseq (by unfold H1 preSlot sufRest; dsimp only [sc, stride, start, slotEnd, offB, off', rawPtr, rem, tag]; sep_perm)
      h1 (sepConj_mono Entails.rfl sepConj_reassoc_3)) ?_
  intro rb1 hrb1
  rcases hrb1 with ⟨h1_x0, h1_x2, h1_x4, h1_x5, h1_x9, h1_x19, h1_x20,
    h1_x22, h1_x23, h1_x24, h1_x25, h1_x26, h1_x27, h1_x28, h1_sp, h1_simd⟩
  -- Stage 2: +0x100 → +0x1bc
  let H2 : SepProp :=
    StackAny (rb.sp - 0x30#64) (cap - 0x30) ∗ LibcFreeSavedStack rb.sp rb ∗
    allocGlobalsOwn pl metaAddr sc dq ∗ preSlot ∗
    ptsToU8 (rawPtr - 4#64) .full 0#8 ∗ ptsToU8 (rawPtr - 3#64) .full tag ∗
    ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗
    ptsToAny rawPtr n ∗ ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
    ptsToU8 slotEnd .full 0#8 ∗ F
  have h2 := libcFree_fast_stage2_m_ok (m := m) (onExit := onExit) (ctx := ctx) (H := H2)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
    (n := n) (off := off) (rb0 := rb) (rbIn := rb1)
    (ct0 := ct0 ++ libcFreeFastStage1CtDelta pl arenaBase metaAddr group n off rb.sp)
    hcode hro hmode hsym_sc hlo hhi hn8
    h1_x0 h1_x2 h1_x4 h1_x5 h1_x9 h1_x19 h1_x20
    h1_x22 h1_x23 h1_x24 h1_x25 h1_x26 h1_x27 h1_x28 h1_sp
  refine reachesEffAt_bind_exists_regs
    (ReachesEffAt.conseq (by unfold H1 H2; sep_perm)
      h2 (sepConj_mono Entails.rfl sepConj_reassoc_3)) ?_
  intro rb2 hrb2
  rcases hrb2 with ⟨h2_x0, h2_x2, h2_x3, h2_x4, h2_x5, h2_x9, h2_x19, h2_x20,
    h2_x22, h2_x23, h2_x24, h2_x25, h2_x26, h2_x27, h2_x28, h2_sp, h2_simd⟩
  -- Stage 3: +0x1bc → rb.x30
  have h3 := libcFree_fast_stage3_m_ok (m := m) (onExit := onExit) (ctx := ctx) (H := F)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
    (n := n) (cap := cap) (off := off) (dq := dq) (rb0 := rb) (rbIn := rb2)
    (ct0 := ct0 ++ libcFreeFastStage1CtDelta pl arenaBase metaAddr group n off rb.sp ++
            libcFreeFastStage2CtDelta pl metaAddr group n off)
    hcode hmode hva hsp hcap hspCap hlo hhi hn8
    h2_x0 h2_x2 h2_x3 h2_x4 h2_x5 h2_x9 h2_x19 h2_x20
    h2_x22 h2_x23 h2_x24 h2_x25 h2_x26 h2_x27 h2_x28 h2_sp
  have hdelta :
      ct0 ++ libcFreeFastStage1CtDelta pl arenaBase metaAddr group n off rb.sp ++
        libcFreeFastStage2CtDelta pl metaAddr group n off ++
        libcFreeFastStage3CtDelta pl metaAddr group n off rb.sp =
      ct0 ++ libcFreeFastCtDelta pl arenaBase metaAddr group n off rb.sp := by
    unfold libcFreeFastCtDelta
    simp only [List.append_assoc]
  rw [hdelta, h2_simd, h1_simd] at h3
  exact ReachesEffAt.conseq
    (by unfold H2 preSlot; dsimp only [sc, stride, start, slotEnd, offB, off', rawPtr, rem, tag]; sep_perm)
    h3 Entails.rfl

/-- Mode-polymorphic (`AllocEffMode`: `.ct` or `.erased`) end-to-end proof of fast-path `free`
    (`pl.symAddr "free" → pl.symAddr "__libc_free" → rb.x30`) producing `freeFastCtDelta`. -/
public theorem free_fast_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group rawPtr : BitVec 64}
    {sc : Fin 48} {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl)
    (hcode_f : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hx0 : rb.x0 = rawPtr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : ctFreeStackNeed ≤ cap) :
    ReachesEffAt onExit (pl.symAddr "free")
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗
        ptsToAny rawPtr n ∗ allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb.sp cap ∗ F)
      rb.x30
      (ctx ∗ allocTrace m (ct0 ++ freeFastCtDelta pl arenaBase metaAddr group n off rb.sp) ∗
        allocEnvOwn pl arenaBase metaAddr group sc (nextAllocOff n off) dq ∗
        StackAny rb.sp cap ∗ F ∗
        ∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb rbOut ∧
                   rbOut.sp = rb.sp ∧ rbOut.x30 = rb.x30 ∧ rbOut.simd = rb.simd⌝ ∗
          regsOwn rbOut) := by
  rw [hpl.sym_free, show pl.atomAddr freeAtom.id = pl.atomAddr freeAtom.id + BitVec.ofNat 64 0 by simp]
  have hrel_f : relocSiteAt freeAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym "__libc_free" false, addend := 0 } := by
    decide +kernel
  refine cps_atom_jump26 hcode_f hmode (off := 0) hrel_f (by decide)
    (by decide +kernel) rfl hpl.ven_free (dest := pl.symAddr "__libc_free") rfl
    (by decide +kernel) (by decide +kernel) freeAtom_align ?_
  have hlf := libcFree_fast_m_ok (m := m) (onExit := onExit) (ctx := ctx) (F := F)
    (pl := pl) (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group) (rawPtr := rawPtr)
    (sc := sc) (n := n) (cap := cap) (off := off) (dq := dq) (rb := rb)
    (ct0 := ct0 ++ [.pc (pl.atomAddr freeAtom.id + BitVec.ofNat 64 0)])
    hcode_lf hro hmode hpl.sym_libc_free hpl.sym_malloc_context hpl.sym_size_classes
    hx0 hsp hcap
  have hdelta :
      ct0 ++ [.pc (pl.atomAddr freeAtom.id + BitVec.ofNat 64 0)] ++
        libcFreeFastCtDelta pl arenaBase metaAddr group n off rb.sp =
      ct0 ++ freeFastCtDelta pl arenaBase metaAddr group n off rb.sp := by
    unfold freeFastCtDelta
    simp only [BitVec.add_zero, List.append_assoc, List.cons_append, List.nil_append]
  rw [hdelta] at hlf
  exact hlf

/-- CT-mode specialization (`m := .ct`) of `libcFree_fast_m_ok` over `mallocngCtCodeCtx .ct pl`. -/
public theorem libc_free_fast_ct
    {onExit : ProcessOutcome → List Effect → Prop}
    {F : SepProp} {pl : LinkPlacement} {arenaBase metaAddr group rawPtr : BitVec 64}
    {sc : Fin 48} {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl)
    (hx0 : rb.x0 = rawPtr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : ctFreeStackNeed ≤ cap) :
    ReachesEffAt onExit (pl.symAddr "__libc_free")
      (mallocngCtCodeCtx .ct pl ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny rawPtr n ∗ allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb.sp cap ∗ F)
      rb.x30
      (mallocngCtCodeCtx .ct pl ∗
        ctTraceOwn (ct0 ++ libcFreeFastCtDelta pl arenaBase metaAddr group n off rb.sp) ∗
        allocEnvOwn pl arenaBase metaAddr group sc (nextAllocOff n off) dq ∗
        StackAny rb.sp cap ∗ F ∗
        ∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb rbOut ∧
                   rbOut.sp = rb.sp ∧ rbOut.x30 = rb.x30 ∧ rbOut.simd = rb.simd⌝ ∗
          regsOwn rbOut) :=
  libcFree_fast_m_ok (m := .ct)
    (hcode := by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_perm)
    (hro := by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_perm)
    (hmode := by unfold mallocngCtCodeCtx; sep_perm)
    hpl.sym_libc_free hpl.sym_malloc_context hpl.sym_size_classes hx0 hsp hcap

/-- CT-mode specialization (`m := .ct`) of `free_fast_m_ok` over `mallocngCtCodeCtx .ct pl`. -/
public theorem free_fast_reachesEff_ct
    {onExit : ProcessOutcome → List Effect → Prop}
    {F : SepProp} {pl : LinkPlacement} {arenaBase metaAddr group rawPtr : BitVec 64}
    {sc : Fin 48} {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl)
    (hx0 : rb.x0 = rawPtr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : ctFreeStackNeed ≤ cap) :
    ReachesEffAt onExit (pl.symAddr "free")
      (mallocngCtCodeCtx .ct pl ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗
        ptsToAny rawPtr n ∗ allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb.sp cap ∗ F)
      rb.x30
      (mallocngCtCodeCtx .ct pl ∗
        ctTraceOwn (ct0 ++ freeFastCtDelta pl arenaBase metaAddr group n off rb.sp) ∗
        allocEnvOwn pl arenaBase metaAddr group sc (nextAllocOff n off) dq ∗
        StackAny rb.sp cap ∗ F ∗
        ∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb rbOut ∧
                   rbOut.sp = rb.sp ∧ rbOut.x30 = rb.x30 ∧ rbOut.simd = rb.simd⌝ ∗
          regsOwn rbOut) :=
  free_fast_m_ok (m := .ct) hpl
    (hcode_f := by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_perm)
    (hcode_lf := by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_perm)
    (hro := by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_perm)
    (hmode := by unfold mallocngCtCodeCtx; sep_perm)
    hx0 hsp hcap

/-- Erased `Reaches` specialization of `libcFree_fast_m_ok` over `mallocngCtRawCtx pl`. -/
public theorem libc_free_fast_erased_ok
    {onExit : ProcessOutcome → Prop}
    {F : SepProp} {pl : LinkPlacement} {arenaBase metaAddr group rawPtr : BitVec 64}
    {sc : Fin 48} {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb : MachineRegs}
    (hpl : MallocngCtPlacement pl)
    (hx0 : rb.x0 = rawPtr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : ctFreeStackNeed ≤ cap) :
    Reaches onExit (pl.symAddr "__libc_free")
      (mallocngCtRawCtx pl ∗ regsOwn rb ∗
        ptsToAny rawPtr n ∗ allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb.sp cap ∗ F)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        mallocngCtRawCtx pl ∗
        allocEnvOwn pl arenaBase metaAddr group sc (nextAllocOff n off) dq ∗
        StackAny rb.sp cap ∗ F ∗
        ∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb rbOut ∧
                   rbOut.sp = rb.sp ∧ rbOut.x30 = rb.x30 ∧ rbOut.simd = rb.simd⌝ ∗
          regsOwn rbOut) := by
  refine reaches_of_reachesEffAt_erased ?_
  have h := libcFree_fast_m_ok (m := .erased) (onExit := fun out _ => onExit out)
    (ctx := mallocngCtCodeCtx .erased pl) (F := F)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group) (rawPtr := rawPtr)
    (sc := sc) (n := n) (cap := cap) (off := off) (dq := dq) (rb := rb) (ct0 := [])
    (hcode := by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_perm)
    (hro := by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_perm)
    (hmode := by unfold mallocngCtCodeCtx; sep_perm)
    hpl.sym_libc_free hpl.sym_malloc_context hpl.sym_size_classes hx0 hsp hcap
  exact ReachesEffAt.conseq
    (by unfold mallocngCtCodeCtx allocModeCtx allocTrace; dsimp only []; sep_perm) h
    (by
      unfold mallocngCtCodeCtx allocModeCtx allocTrace; dsimp only []
      exact Entails.trans (by sep_perm : _ ⊢ effErased ∗ _) (sepConj_elim_right _ _))

/-- Erased `Reaches` specialization of `free_fast_m_ok` over `mallocngCtRawCtx pl`. -/
public theorem free_fast_erased_ok
    {onExit : ProcessOutcome → Prop}
    {F : SepProp} {pl : LinkPlacement} {arenaBase metaAddr group rawPtr : BitVec 64}
    {sc : Fin 48} {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb : MachineRegs}
    (hpl : MallocngCtPlacement pl)
    (hx0 : rb.x0 = rawPtr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : ctFreeStackNeed ≤ cap) :
    Reaches onExit (pl.symAddr "free")
      (mallocngCtRawCtx pl ∗ regsOwn rb ∗
        ptsToAny rawPtr n ∗ allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb.sp cap ∗ F)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        mallocngCtRawCtx pl ∗
        allocEnvOwn pl arenaBase metaAddr group sc (nextAllocOff n off) dq ∗
        StackAny rb.sp cap ∗ F ∗
        ∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb rbOut ∧
                   rbOut.sp = rb.sp ∧ rbOut.x30 = rb.x30 ∧ rbOut.simd = rb.simd⌝ ∗
          regsOwn rbOut) := by
  refine reaches_of_reachesEffAt_erased ?_
  have h := free_fast_m_ok (m := .erased) (onExit := fun out _ => onExit out)
    (ctx := mallocngCtCodeCtx .erased pl) (F := F)
    (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group) (rawPtr := rawPtr)
    (sc := sc) (n := n) (cap := cap) (off := off) (dq := dq) (rb := rb) (ct0 := []) hpl
    (hcode_f := by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_perm)
    (hcode_lf := by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_perm)
    (hro := by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_perm)
    (hmode := by unfold mallocngCtCodeCtx; sep_perm)
    hx0 hsp hcap
  exact ReachesEffAt.conseq
    (by unfold mallocngCtCodeCtx allocModeCtx allocTrace; dsimp only []; sep_perm) h
    (by
      unfold mallocngCtCodeCtx allocModeCtx allocTrace; dsimp only []
      exact Entails.trans (by sep_perm : _ ⊢ effErased ∗ _) (sepConj_elim_right _ _))

end VerifiedLibraries.Mallocng.Proofs.Ct
