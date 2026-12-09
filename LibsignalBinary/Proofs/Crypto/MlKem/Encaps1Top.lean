/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1TopSer
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase
meta import Lean
meta import ProofLib

/-!
# Top-Level `mlkem768::incremental::encapsulate1` Contract (`Encaps1Top`)

Verifies the 28-instruction wrapper `encapsulate1Atom` (`mlkemEncaps1Sym`, `+0x00 .. +0x6c`),
handling both the `< 64`-byte short-header `Err` branch (`+0x00 .. +0x10`) and the `≥ 64`-byte
128-byte stack staging byte-shuffle + `bl encapsulate1_serialized` path (`+0x14 .. +0x6c`), and
exports `mlkem_encaps1_ok` (`18,336` B stack) and `mlkem_encaps1_call_ok` matching
`Cli.SpqrSendExtDeps.mlkemEncaps1CallSpec mlkem768Incremental` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top

open Arm64 (ConditionHolds leBytes16 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepProp StackBelow emp pers_dup ptsTo ptsToU8 ptsToUninit ptsTo_append
  ptsTo_uninit_of_full ptsToUninit_add pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  stackBelow_alloc stackBelow_free_uninit subPState
)
open AtomSep.Pure (
  readSlice writeSlice readSlice_length writeSlice_length leBytes128_word128OfBytesLE
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement step_atom_call26_frameX30)
open CryptoGames.MLKEM (
  Mlkem768Encaps1Terminates Shake128MatrixTerminates sampleNtt
  mlkem768Encaps1With toByteVec mlkem768Incremental
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  toByteVec_toList_of_length
)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemEncaps1Sym)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1Atom encapsulate1SerializedAtom
  Encaps1Placement Encaps1LoadedCtx ctx_encaps1
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1TopSer (
  encaps1SerTriple encaps1SerTriple_lengths mlkem768Encaps1With_eq_serTriple
  encapsulate1SerializedSpec encapsulate1SerializedSpec_frameX30 encapsulate1_serialized_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base (forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (stackBelow_sp_bound)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (sp_sub_mod16)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (MlkemEncaps1OutOwn mlkemEncaps1CallSpec)

/-! ## 1. Pure `writeSlice` / `readSlice` Byte-Shuffle Lemmas (`+0x20 .. +0x5c`) -/

private theorem writeSlice_len_of_eq {bs patch : List (BitVec 8)} {off n : Nat}
    (hprev : bs.length = n) (hw : off + patch.length ≤ n) :
    (writeSlice bs off patch).length = n := by
  rw [writeSlice_length (hprev ▸ hw), hprev]

syntax (name := encaps1WsLenTac) "encaps1_ws_len" ppSpace colGt num : tactic

@[tactic encaps1WsLenTac]
meta def evalEncaps1WsLen : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let `(tactic| encaps1_ws_len $nStx:num) := stx
      | Lean.Elab.throwUnsupportedSyntax
    let nExpr := Lean.mkNatLit nStx.getNat
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt ← Lean.instantiateMVars (← g.getType)
    let pre := tgt.getArg! 2
    let pts := ((pre.getArg! 1).getArg! 1).getArg! 0
    let ws := pts.getArg! 2
    let bs := ws.getArg! 0
    let off := ws.getArg! 1
    let patch := ws.getArg! 2
    let expectedPrevTy ← Lean.Meta.mkEq (← Lean.Meta.mkAppM ``List.length #[bs]) nExpr
    let mut hprev? : Option Lean.Expr := none
    let mut prevFVar? : Option Lean.FVarId := none
    for decl in (← Lean.getLCtx) do
      if !decl.isImplementationDetail then
        if (← Lean.instantiateMVars decl.type) == expectedPrevTy then
          hprev? := some decl.toExpr
          if decl.userName.eraseMacroScopes == `hws_len then
            prevFVar? := some decl.fvarId
    let some hprev := hprev?
      | Lean.Meta.throwTacticEx `encaps1_ws_len g m!"missing length hyp for `{bs}`"
    let hwGoalTy ← Lean.Meta.mkAppM ``LE.le
      #[← Lean.Meta.mkAppM ``HAdd.hAdd #[off, ← Lean.Meta.mkAppM ``List.length #[patch]], nExpr]
    let hwMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar hwGoalTy
    let _ ← Lean.Elab.Tactic.run hwMVar.mvarId! do
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        simp (config := { failIfUnchanged := false }) only [
          AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length,
          AtomSep.Pure.leBytes32_length, List.length_append, List.length_cons, List.length_nil] <;>
        decide))
    let prf := Lean.mkApp6 (Lean.mkConst ``writeSlice_len_of_eq)
      bs patch off nExpr hprev (← Lean.instantiateMVars hwMVar)
    let newTy ← Lean.Meta.mkEq (← Lean.Meta.mkAppM ``List.length #[ws]) nExpr
    let (_, g') ← (← g.assert `hws_len newTy prf).intro1P
    let gFinal ← match prevFVar? with
      | some fid => g'.tryClear fid
      | none => Pure.pure g'
    Lean.Elab.Tactic.replaceMainGoal [gFinal]

private theorem leBytes128_w128_slice {bs : List (BitVec 8)} {off len k : Nat}
    (hb : off + len ≤ bs.length) (hk : k + 16 ≤ len) :
    leBytes128 (word128OfBytesLE (readSlice bs off len) k) = readSlice bs (off + k) 16 := by
  have hrl : (readSlice bs off len).length = len := readSlice_length hb
  rw [leBytes128_word128OfBytesLE (by omega)]
  unfold readSlice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

private theorem getElem?_readSlice {bs : List (BitVec 8)} {off len i : Nat} (hi : i < len) :
    (readSlice bs off len)[i]? = bs[off + i]? := by
  simp only [readSlice, List.getElem?_take, hi, ite_true, List.getElem?_drop]

private theorem getElem?_writeSlice {bs patch : List (BitVec 8)} {off i : Nat}
    (hw : off + patch.length ≤ bs.length) :
    (writeSlice bs off patch)[i]? =
      if off ≤ i ∧ i < off + patch.length then patch[i - off]? else bs[i]? := by
  have ht : (bs.take off).length = off := List.length_take_of_le (by omega)
  unfold writeSlice
  rw [List.append_assoc, List.getElem?_append]
  by_cases h1 : i < off
  · have h1' : i < (bs.take off).length := by omega
    have hn : ¬ (off ≤ i ∧ i < off + patch.length) := by omega
    simp only [hn, h1', ite_true, ite_false, List.getElem?_take_of_lt h1]
  · simp only [Nat.not_lt.mp h1, true_and, ht, show ¬ i < off from h1, ite_false, List.getElem?_append]
    by_cases h2 : i < off + patch.length
    · have h2' : i - off < patch.length := by omega
      simp only [h2, h2', ite_true]
    · have h2' : ¬ i - off < patch.length := by omega
      simp only [h2, h2', ite_false, List.getElem?_drop,
        show off + patch.length + (i - off - patch.length) = i by omega]

private theorem ite_pos {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_neg {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem getElem?_writeSlice_in {bs patch : List (BitVec 8)} {off n i : Nat}
    (hlen : patch.length = n) (hw : off + n ≤ bs.length) (hin : off ≤ i ∧ i < off + n) :
    (writeSlice bs off patch)[i]? = patch[i - off]? := by
  rw [getElem?_writeSlice (hlen ▸ hw), ite_pos (by omega)]

private theorem getElem?_writeSlice_other {bs patch : List (BitVec 8)} {off n i : Nat}
    (hlen : patch.length = n) (hw : off + n ≤ bs.length) (hout : i < off ∨ off + n ≤ i) :
    (writeSlice bs off patch)[i]? = bs[i]? := by
  rw [getElem?_writeSlice (hlen ▸ hw), ite_neg (by omega)]

local elab "clear_let_vals" xs:(ppSpace colGt ident)+ : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let fvars ← xs.mapM Lean.Elab.Tactic.getFVarId
    let g ← fvars.foldlM (fun g fv => g.clearValue fv) (← Lean.Elab.Tactic.getMainGoal)
    Lean.Elab.Tactic.replaceMainGoal [g]

private theorem trunc8_zext_getD0 {bs : List (BitVec 8)} (h : 1 ≤ bs.length) :
    (BitVec.zeroExtend 64 ((readSlice bs 0 1).getD 0 0#8)).truncate 8 = bs.getD 0 0#8 := by
  have htr : ∀ b : BitVec 8, (b.zeroExtend 64).truncate 8 = b := by
    intro b; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]
  rw [htr]
  rcases bs with _ | ⟨b0, rest⟩
  · simp at h
  · rfl

private theorem wrap_shuffle_take64 (hdr64 stk0 : List (BitVec 8)) {b0 : BitVec 8}
    (hhdr : hdr64.length = 64) (hstk : stk0.length = 128) (hb0 : [b0] = [hdr64.getD 0 0#8]) :
    let q0_a := word128OfBytesLE (readSlice hdr64 16 32) 0
    let q2_a := word128OfBytesLE (readSlice hdr64 16 32) 16
    let q1_a := word128OfBytesLE (readSlice hdr64 1 16) 0
    let q0_b := word128OfBytesLE (readSlice hdr64 48 16) 0
    let s1 := writeSlice stk0 79 (leBytes128 q0_a)
    let s2 := writeSlice s1 95 (leBytes128 q2_a)
    let s3 := writeSlice s2 111 (leBytes128 q0_b)
    let s4 := writeSlice s3 48 (leBytes128 q0_b ++ leBytes128 q1_a)
    let q0_c := word128OfBytesLE (readSlice s4 80 32) 0
    let q1_c := word128OfBytesLE (readSlice s4 80 32) 16
    let s5 := writeSlice s4 0 [b0]
    let s6 := writeSlice s5 33 (leBytes128 q1_c)
    let q1_d := word128OfBytesLE (readSlice s6 64 16) 0
    let s7 := writeSlice s6 17 (leBytes128 q0_c)
    let s8 := writeSlice s7 1 (leBytes128 q1_d)
    s8.length = 128 ∧ s8.take 64 = hdr64 := by
  dsimp only
  set p0a := leBytes128 (word128OfBytesLE (readSlice hdr64 16 32) 0)
  set p2a := leBytes128 (word128OfBytesLE (readSlice hdr64 16 32) 16)
  set p1a := leBytes128 (word128OfBytesLE (readSlice hdr64 1 16) 0)
  set p0b := leBytes128 (word128OfBytesLE (readSlice hdr64 48 16) 0)
  have hp0a : p0a = readSlice hdr64 16 16 := leBytes128_w128_slice (by omega) (by decide)
  have hp2a : p2a = readSlice hdr64 32 16 := leBytes128_w128_slice (by omega) (by decide)
  have hp1a : p1a = readSlice hdr64 1 16 := leBytes128_w128_slice (by omega) (by decide)
  have hp0b : p0b = readSlice hdr64 48 16 := leBytes128_w128_slice (by omega) (by decide)
  have lp0a : p0a.length = 16 := AtomSep.Pure.leBytes128_length _
  have lp2a : p2a.length = 16 := AtomSep.Pure.leBytes128_length _
  have lp1a : p1a.length = 16 := AtomSep.Pure.leBytes128_length _
  have lp0b : p0b.length = 16 := AtomSep.Pure.leBytes128_length _
  have lp01 : (p0b ++ p1a).length = 32 := by rw [List.length_append, lp0b, lp1a]
  have lb0 : ([b0] : List (BitVec 8)).length = 1 := rfl
  set s1 := writeSlice stk0 79 p0a with hs1_def
  have hs1 : s1.length = 128 := writeSlice_len_of_eq hstk (by omega)
  set s2 := writeSlice s1 95 p2a with hs2_def
  have hs2 : s2.length = 128 := writeSlice_len_of_eq hs1 (by omega)
  set s3 := writeSlice s2 111 p0b with hs3_def
  have hs3 : s3.length = 128 := writeSlice_len_of_eq hs2 (by omega)
  set s4 := writeSlice s3 48 (p0b ++ p1a) with hs4_def
  have hs4 : s4.length = 128 := writeSlice_len_of_eq hs3 (by omega)
  set p0c := leBytes128 (word128OfBytesLE (readSlice s4 80 32) 0)
  set p1c := leBytes128 (word128OfBytesLE (readSlice s4 80 32) 16)
  have hp0c : p0c = readSlice s4 80 16 := leBytes128_w128_slice (by omega) (by decide)
  have hp1c : p1c = readSlice s4 96 16 := leBytes128_w128_slice (by omega) (by decide)
  have lp0c : p0c.length = 16 := AtomSep.Pure.leBytes128_length _
  have lp1c : p1c.length = 16 := AtomSep.Pure.leBytes128_length _
  set s5 := writeSlice s4 0 [b0] with hs5_def
  have hs5 : s5.length = 128 := writeSlice_len_of_eq hs4 (by omega)
  set s6 := writeSlice s5 33 p1c with hs6_def
  have hs6 : s6.length = 128 := writeSlice_len_of_eq hs5 (by omega)
  set p1d := leBytes128 (word128OfBytesLE (readSlice s6 64 16) 0)
  have hp1d : p1d = readSlice s6 64 16 := leBytes128_w128_slice (by omega) (by decide)
  have lp1d : p1d.length = 16 := AtomSep.Pure.leBytes128_length _
  set s7 := writeSlice s6 17 p0c with hs7_def
  have hs7 : s7.length = 128 := writeSlice_len_of_eq hs6 (by omega)
  set s8 := writeSlice s7 1 p1d with hs8_def
  have hs8 : s8.length = 128 := writeSlice_len_of_eq hs7 (by omega)
  clear_let_vals s8 s7 p1d s6 s5 p1c p0c s4 s3 s2 s1 p0b p1a p2a p0a
  refine ⟨hs8, List.ext_getElem? fun i => ?_⟩
  by_cases hi64 : i < 64
  · rw [List.getElem?_take_of_lt hi64]
    by_cases h0 : i = 0
    · subst h0
      rw [hs8_def, getElem?_writeSlice_other lp1d (by omega) (by omega),
          hs7_def, getElem?_writeSlice_other lp0c (by omega) (by omega),
          hs6_def, getElem?_writeSlice_other lp1c (by omega) (by omega),
          hs5_def, getElem?_writeSlice_in lb0 (by omega) (by omega), hb0]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < hdr64.length)]
    · by_cases h17 : i < 17
      · rw [hs8_def, getElem?_writeSlice_in lp1d (by omega) (by omega), hp1d,
            getElem?_readSlice (by omega),
            hs6_def, getElem?_writeSlice_other lp1c (by omega) (by omega),
            hs5_def, getElem?_writeSlice_other lb0 (by omega) (by omega),
            hs4_def, getElem?_writeSlice_in lp01 (by omega) (by omega),
            List.getElem?_append_right (by omega), lp0b, hp1a, getElem?_readSlice (by omega)]
        exact congrArg (hdr64[·]?) (by omega)
      · by_cases h33 : i < 33
        · rw [hs8_def, getElem?_writeSlice_other lp1d (by omega) (by omega),
              hs7_def, getElem?_writeSlice_in lp0c (by omega) (by omega), hp0c,
              getElem?_readSlice (by omega),
              hs4_def, getElem?_writeSlice_other lp01 (by omega) (by omega),
              hs3_def, getElem?_writeSlice_other lp0b (by omega) (by omega)]
          by_cases h32 : i < 32
          · rw [hs2_def, getElem?_writeSlice_other lp2a (by omega) (by omega),
                hs1_def, getElem?_writeSlice_in lp0a (by omega) (by omega), hp0a,
                getElem?_readSlice (by omega)]
            exact congrArg (hdr64[·]?) (by omega)
          · have hi32 : i = 32 := by omega
            subst hi32
            rw [hs2_def, getElem?_writeSlice_in lp2a (by omega) (by omega), hp2a,
                getElem?_readSlice (by omega)]
        · by_cases h49 : i < 49
          · rw [hs8_def, getElem?_writeSlice_other lp1d (by omega) (by omega),
                hs7_def, getElem?_writeSlice_other lp0c (by omega) (by omega),
                hs6_def, getElem?_writeSlice_in lp1c (by omega) (by omega), hp1c,
                getElem?_readSlice (by omega),
                hs4_def, getElem?_writeSlice_other lp01 (by omega) (by omega)]
            by_cases h48 : i < 48
            · rw [hs3_def, getElem?_writeSlice_other lp0b (by omega) (by omega),
                  hs2_def, getElem?_writeSlice_in lp2a (by omega) (by omega), hp2a,
                  getElem?_readSlice (by omega)]
              exact congrArg (hdr64[·]?) (by omega)
            · have hi48 : i = 48 := by omega
              subst hi48
              rw [hs3_def, getElem?_writeSlice_in lp0b (by omega) (by omega), hp0b,
                  getElem?_readSlice (by omega)]
          · rw [hs8_def, getElem?_writeSlice_other lp1d (by omega) (by omega),
                hs7_def, getElem?_writeSlice_other lp0c (by omega) (by omega),
                hs6_def, getElem?_writeSlice_other lp1c (by omega) (by omega),
                hs5_def, getElem?_writeSlice_other lb0 (by omega) (by omega),
                hs4_def, getElem?_writeSlice_in lp01 (by omega) (by omega),
                List.getElem?_append_left (by omega), hp0b, getElem?_readSlice (by omega)]
            exact congrArg (hdr64[·]?) (by omega)
  · rw [List.getElem?_eq_none (by simp [hs8]; omega), List.getElem?_eq_none (by omega)]

/-! ## 2. Arithmetic & Specification Bridges -/

private theorem cond_hi_of_lt64 {n : Nat} (hlt : n < 64) :
    ConditionHolds .HI (subPState (BitVec.ofNat 64 n) 0x3f#64) = false := by
  rw [AtomSep.conditionHolds_HI_subPState, decide_eq_false_iff_not, BitVec.lt_def,
      show (0x3f#64 : BitVec 64).toNat = 63 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem cond_hi_of_ge64 {n : Nat} (hge : 64 ≤ n) (hbnd : n < 2 ^ 64) :
    ConditionHolds .HI (subPState (BitVec.ofNat 64 n) 0x3f#64) = true := by
  rw [AtomSep.conditionHolds_HI_subPState, decide_eq_true_iff, BitVec.lt_def,
      show (0x3f#64 : BitVec 64).toNat = 63 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbnd]
  omega

private theorem sp_wrap_bnd {sp0 : BitVec 64} (hle : 18336 ≤ sp0.toNat) :
    (sp0 - 0x90#64).toNat + 144 ≤ 2 ^ 64 := by
  have hlt := sp0.isLt
  have hbv : sp0 - 0x90#64 = sp0 - BitVec.ofNat 64 144 := rfl
  rw [hbv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 144 < 2 ^ 64)]
  omega

private theorem outOwn_of_lt64 (sretPtr esPtr ssPtr : BitVec 64)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (hlt : hdr.length < 64) :
    MlkemEncaps1OutOwn sretPtr esPtr ssPtr (mlkem768Incremental.encaps1 hdr rand) =
      (ptsToU8 sretPtr .full 1#8 ∗ ptsToUninit (sretPtr + 1#64) 960 ∗
       ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32) := by
  have hnone : mlkem768Incremental.encaps1 hdr rand = none := by
    simp [mlkem768Incremental, mlkem768Encaps1With, hlt]
  rw [hnone]; rfl

private theorem outOwn_of_ge64 (sretPtr esPtr ssPtr : BitVec 64)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32)
    (hge : 64 ≤ hdr.length) :
    (ptsTo sretPtr .full ([0#8] ++ (encaps1SerTriple (hdr.take 64) rand.toList).1) ∗
     ptsTo esPtr .full (encaps1SerTriple (hdr.take 64) rand.toList).2.1 ∗
     ptsTo ssPtr .full (encaps1SerTriple (hdr.take 64) rand.toList).2.2) =
      MlkemEncaps1OutOwn sretPtr esPtr ssPtr (mlkem768Incremental.encaps1 hdr rand) := by
  have hrl : rand.toList.length = 32 := rand.2
  obtain ⟨hct1, hes, hss⟩ := encaps1SerTriple_lengths (hdr64 := hdr.take 64) hrl
  have henc : mlkem768Incremental.encaps1 hdr rand =
      some (toByteVec 960 (encaps1SerTriple (hdr.take 64) rand.toList).1,
            toByteVec 2080 (encaps1SerTriple (hdr.take 64) rand.toList).2.1,
            toByteVec 32 (encaps1SerTriple (hdr.take 64) rand.toList).2.2) := by
    unfold mlkem768Incremental; dsimp only
    rw [mlkem768Encaps1With_eq_serTriple hge hrl]; rfl
  rw [henc]
  dsimp only [MlkemEncaps1OutOwn, ptsToU8]
  rw [toByteVec_toList_of_length hct1, toByteVec_toList_of_length hes, toByteVec_toList_of_length hss,
      ptsTo_append (by simp [hct1])]
  simp only [List.length_singleton]
  rw [sepConj_assoc]

/-! ## 3. Standalone `mlkemEncaps1Spec` & `mlkemEncaps1CallSpec` Proofs -/

/-- Standalone `18,336`-byte AAPCS64 specification for `mlkem768::incremental::encapsulate1`
(`144` B wrapper frame + `18,192` B `encapsulate1_serialized` frame). -/
noncomputable abbrev mlkemEncaps1Spec
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) : AbiSpec :=
  mlkemEncaps1CallSpec mlkem768Incremental
    hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand 18336

section TopProof

attribute [local irreducible] AtomSep.Pure.writeSlice Encaps1LoadedCtx encaps1SerTriple mlkem768Incremental

private theorem intro_regsOwn_eq {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A : SepProp} {rb : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb1 : MachineRegs, rb1 = rb → Reaches onExit pc (A ∗ regsOwn rb1 ∗ Rest) post) :
    Reaches onExit pc (A ∗ regsOwn rb ∗ Rest) post :=
  h rb rfl

/-- End-to-end `AbiCallOk` for `mlkemEncaps1Sym` at exact `18,336`-byte stack budget. -/
theorem mlkem_encaps1_ok (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : Encaps1Placement pl)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) (Encaps1LoadedCtx pl)
      (mlkemEncaps1Spec hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand) := by
  rw [hpl.sym_encaps1]
  refine AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_
  dsimp only [mlkemEncaps1Spec, mlkemEncaps1CallSpec]
  have hdup : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded encapsulate1Atom pl ∗ Encaps1LoadedCtx pl := by
    conv_lhs => rw [pers_dup (Encaps1LoadedCtx pl)]
    exact sepConj_mono_left _ (ctx_encaps1 pl)
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = hdrPtr ∧ rb0.x1 = BitVec.ofNat 64 hdr.length ∧
      rb0.x2 = randPtr ∧ rb0.x3 = esPtr ∧ rb0.x4 = 2080#64 ∧
      rb0.x5 = ssPtr ∧ rb0.x6 = 32#64 ∧ rb0.x8 = sretPtr ∧
      Mlkem768Encaps1Terminates hdr ∧
      hdr.length < 2 ^ 64 ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
      randPtr.toNat + 32 ≤ 2 ^ 64 ∧ esPtr.toNat + 2080 ≤ 2 ^ 64 ∧
      ssPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 961 ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded encapsulate1Atom pl ∗ Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗
        StackBelow rb0.sp 18336 ∗ ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗
        ptsToUninit ssPtr 32 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList))
    (by
      refine Entails.trans (sepConj_mono hdup (.refl _)) ?_
      sep_perm)
    (Reaches.pure_left fun hpre0 => ?_)
  rcases hpre0 with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8,
    hterm, hhdr_lt64w, hhdr_bnd, hrand_bnd, hes_bnd, hss_bnd, hsret_bnd⟩
  by_cases hge : 64 ≤ hdr.length
  · -- Valid `≥ 64`-byte header path (`+0x00 -> +0x14 .. +0x6c`)
    have hmat_full : Shake128MatrixTerminates (hdr.take 32) 3 := by
      rcases hterm with hlt | hmat
      · omega
      · exact hmat
    set hdr64 := hdr.take 64
    have hhdr64_len : hdr64.length = 64 := List.length_take_of_le hge
    have hhdr64_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64 := by omega
    have hmat64 : Shake128MatrixTerminates (hdr64.take 32) 3 := by
      have ht32 : hdr64.take 32 = hdr.take 32 := by
        dsimp only [hdr64]; rw [List.take_take, Nat.min_eq_left (by decide)]
      rw [ht32]; exact hmat_full
    have hhdr_split : ptsTo hdrPtr dqHdr hdr =
        (ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo (hdrPtr + 64#64) dqHdr (hdr.drop 64)) := by
      conv_lhs => rw [← List.take_append_drop 64 hdr]
      rw [ptsTo_append (by rw [← List.length_append, List.take_append_drop]; omega), hhdr64_len]
    refine Reaches.mono_pre
      (P' := ⌜18336 ≤ rb0.sp.toNat⌝ ∗
        (CodeAtomLoaded encapsulate1Atom pl ∗ regsOwn rb0 ∗
          StackBelow (rb0.sp - 0x90#64) 18192 ∗
          ptsToUninit (rb0.sp - 0x90#64) 128 ∗ ptsToUninit ((rb0.sp - 0x90#64) + 0x80#64) 16 ∗
          ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo (hdrPtr + 64#64) dqHdr (hdr.drop 64) ∗
          Encaps1LoadedCtx pl ∗ ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗
          ptsToUninit ssPtr 32 ∗ ptsTo randPtr dqRand rand.toList))
      (by
        have halloc : StackBelow rb0.sp 18336 ⊢
            ⌜18336 ≤ rb0.sp.toNat⌝ ∗ StackBelow (rb0.sp - 0x90#64) 18192 ∗
              (ptsToUninit (rb0.sp - 0x90#64) 128 ∗ ptsToUninit ((rb0.sp - 0x90#64) + 0x80#64) 16) := by
          refine Entails.trans (stackBelow_sp_bound rb0.sp 18336) ?_
          refine AtomSep.pure_sepConj_elim_left fun hcap => ?_
          refine pure_sepConj_intro_left hcap ?_
          refine Entails.trans (stackBelow_alloc (sp := rb0.sp) (by decide : 144 ≤ 18336))
            (AtomSep.pure_sepConj_elim_left fun _ => ?_)
          rw [show (144 : Nat) = 128 + 16 from rfl, ptsToUninit_add (by decide)]
          exact Entails.rfl
        refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢ StackBelow rb0.sp 18336 ∗ _) ?_
        rw [hhdr_split]
        refine Entails.trans (sepConj_mono_left _ halloc) ?_
        sep_perm)
      (Reaches.pure_left fun hsp0_cap => ?_)
    let sp := rb0.sp - 0x90#64
    have hsp16 : sp.toNat % 16 = 0 := sp_sub_mod16 hsp0 (by decide) (by omega)
    have hsp_bnd : sp.toNat + 144 ≤ 2 ^ 64 := sp_wrap_bnd hsp0_cap
    have hsp128_bnd : sp.toNat + 128 ≤ 2 ^ 64 := by omega
    refine Reaches.mono_pre
      (P' := ptsToUninit sp 128 ∗
        (ptsToUninit (sp + 0x80#64) 16 ∗ CodeAtomLoaded encapsulate1Atom pl ∗ regsOwn rb0 ∗
          ptsTo hdrPtr dqHdr hdr64 ∗
          StackBelow sp 18192 ∗ ptsTo (hdrPtr + 64#64) dqHdr (hdr.drop 64) ∗
          Encaps1LoadedCtx pl ∗ ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗
          ptsToUninit ssPtr 32 ∗ ptsTo randPtr dqRand rand.toList))
      (by dsimp only [sp]; sep_perm) ?_
    refine Reaches.materialize_uninit sp 128 fun stk0 hws_len => ?_
    refine Reaches.mono_pre
      (P' := ptsToUninit (sp + 0x80#64) 16 ∗
        (CodeAtomLoaded encapsulate1Atom pl ∗ regsOwn rb0 ∗
          ptsTo sp .full stk0 ∗ ptsTo hdrPtr dqHdr hdr64 ∗
          StackBelow sp 18192 ∗ ptsTo (hdrPtr + 64#64) dqHdr (hdr.drop 64) ∗
          Encaps1LoadedCtx pl ∗ ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗
          ptsToUninit ssPtr 32 ∗ ptsTo randPtr dqRand rand.toList))
      (by sep_perm) ?_
    refine Reaches.materialize_uninit (sp + 0x80#64) 16 fun save0 hsave0_len => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded encapsulate1Atom pl ∗ regsOwn rb0 ∗
        ptsTo sp .full stk0 ∗ ptsTo (sp + 0x80#64) .full save0 ∗ ptsTo hdrPtr dqHdr hdr64 ∗
        StackBelow sp 18192 ∗ ptsTo (hdrPtr + 64#64) dqHdr (hdr.drop 64) ∗
        Encaps1LoadedCtx pl ∗ ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗
        ptsToUninit ssPtr 32 ∗ ptsTo randPtr dqRand rand.toList)
      (by sep_perm) ?_
    have hcond : ConditionHolds .HI (subPState rb0.x1 0x3f#64) = true := by
      rw [hx1]; exact cond_hi_of_ge64 hge hhdr_lt64w
    dsimp only [sp] at hsp16 hsp_bnd hsp128_bnd ⊢
    cases rb0; rename_i x29_0 x30_0 sp0 pstate0 fpsr0 simd0; cases simd0
    dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8 hcond hsp0 hsp0_cap hsp16 hsp_bnd hsp128_bnd ⊢
    rw [hx0, hx2, hx3, hx4, hx5, hx6, hx8]
    have hstk0_len : stk0.length = 128 := hws_len
    sym_step
    sym_branch hcond
    sym_steps to 0x34; encaps1_ws_len 128
    sym_steps to 0x40; encaps1_ws_len 128
    sym_steps to 0x44; encaps1_ws_len 128
    sym_steps to 0x48; encaps1_ws_len 128
    sym_steps to 0x50; encaps1_ws_len 128
    sym_steps to 0x54; encaps1_ws_len 128
    sym_steps to 0x5c; encaps1_ws_len 128
    sym_steps to 0x60; encaps1_ws_len 128
    obtain ⟨hstkF_len, hstkF_take64⟩ :=
      wrap_shuffle_take64 hdr64 stk0 hhdr64_len hstk0_len
        (congrArg (· :: []) (trunc8_zext_getD0 (by omega : 1 ≤ hdr64.length)))
    generalize hstkF_def : writeSlice _ 1 _ = stkF at hstkF_len hstkF_take64 ⊢
    have hstkF_split : ∀ spSub : BitVec 64,
        ptsTo spSub .full stkF =
          (ptsTo spSub .full hdr64 ∗ ptsTo (spSub + 64#64) .full (stkF.drop 64)) := by
      intro spSub
      conv_lhs => rw [← List.take_append_drop 64 stkF, hstkF_take64]
      rw [ptsTo_append (by rw [← hstkF_take64, ← List.length_append, List.take_append_drop, hstkF_len]; decide),
          hhdr64_len]
    rw [hstkF_split]
    let spSub := sp0 - 0x90#64
    have hok_ser : AbiCallOk onExit
        (pl.callTarget encapsulate1Atom.id 0x60 (.atom encapsulate1SerializedAtom.id 0))
        (Encaps1LoadedCtx pl)
        (encapsulate1SerializedSpec sretPtr spSub randPtr esPtr 2080#64 ssPtr 32#64
          .full dqRand hdr64 rand.toList) := by
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_wrap_ser]
      simpa [LinkPlacement.targetBase] using
        encapsulate1_serialized_ok onExit hpl sretPtr spSub randPtr esPtr 2080#64 ssPtr 32#64
          .full dqRand hdr64 rand.toList
    refine intro_regsOwn_eq fun rb1 hrb1 => ?_
    have hrb1_sp : rb1.sp = spSub := by subst hrb1; rfl
    have hsp1_16 : rb1.sp.toNat % 16 = 0 := by rw [hrb1_sp]; exact hsp16
    have hpre1 :
        rb1.x0 = sretPtr ∧ rb1.x1 = spSub ∧ rb1.x2 = randPtr ∧
        rb1.x3 = esPtr ∧ rb1.x4 = 2080#64 ∧ rb1.x5 = ssPtr ∧ rb1.x6 = 32#64 ∧
        2080 ≤ (2080#64 : BitVec 64).toNat ∧ 32 ≤ (32#64 : BitVec 64).toNat ∧
        sretPtr.toNat + 961 ≤ 2 ^ 64 ∧ hdr64.length = 64 ∧ rand.toList.length = 32 ∧
        Shake128MatrixTerminates (hdr64.take 32) 3 := by
      subst hrb1
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, hsret_bnd, hhdr64_len, rand.2, hmat64⟩
    refine Reaches.mono_pre
      (P' := Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow rb1.sp 18192 ∗
        (encapsulate1SerializedSpec sretPtr spSub randPtr esPtr 2080#64 ssPtr 32#64
          .full dqRand hdr64 rand.toList).pre rb1 ∗
        (CodeAtomLoaded encapsulate1Atom pl ∗
          ptsTo (spSub + 0x80#64) .full (leBytes64 x29_0 ++ leBytes64 x30_0) ∗
          ptsTo (spSub + 64#64) .full (stkF.drop 64) ∗
          ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo (hdrPtr + 64#64) dqHdr (hdr.drop 64)))
      (by
        dsimp only [encapsulate1SerializedSpec, spSub]
        rw [hrb1_sp]
        dsimp only [spSub]
        refine Entails.trans ?_
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ (pure_sepConj_intro_left hpre1 Entails.rfl)))))
        sep_perm) ?_
    refine step_atom_call26_frameX30
      (encapsulate1SerializedSpec_frameX30 sretPtr spSub randPtr esPtr 2080#64 ssPtr 32#64
        .full dqRand hdr64 rand.toList)
      (ctx_encaps1 pl)
      (r := { offset := 0x60, kind := .call26, target := .atom encapsulate1SerializedAtom.id 0, addend := 0 })
      (by decide) rfl rfl rfl (by decide) (by decide) hsp1_16 (Nat.le_refl _) hok_ser ?_
    intro rbS hcsS
    subst hrb1
    have hx19S := hcsS.x19_eq; have hx20S := hcsS.x20_eq
    have hx21S := hcsS.x21_eq; have hx22S := hcsS.x22_eq
    have hx23S := hcsS.x23_eq; have hx24S := hcsS.x24_eq
    have hx25S := hcsS.x25_eq; have hx26S := hcsS.x26_eq
    have hx27S := hcsS.x27_eq; have hx28S := hcsS.x28_eq
    have hspS := hcsS.sp_eq
    have hd8 := hcsS.d8_eq; have hd9 := hcsS.d9_eq
    have hd10 := hcsS.d10_eq; have hd11 := hcsS.d11_eq
    have hd12 := hcsS.d12_eq; have hd13 := hcsS.d13_eq
    have hd14 := hcsS.d14_eq; have hd15 := hcsS.d15_eq
    clear hcsS
    rw [AtomSep.atomAddr_add_off_add4]
    dsimp only [encapsulate1SerializedSpec, spSub] at *
    cases rbS; rename_i simdS; cases simdS
    dsimp only at *
    rw [hspS, hx19S, hx20S, hx21S, hx22S, hx23S, hx24S, hx25S, hx26S, hx27S, hx28S]
    refine intro_regsOwn_eq fun rbPost hrbPost => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded encapsulate1Atom pl ∗ regsOwn rbPost ∗
        ptsTo ((sp0 - 0x90#64) + 0x80#64) .full (leBytes64 x29_0 ++ leBytes64 x30_0) ∗
        ptsTo (sp0 - 0x90#64) .full hdr64 ∗
        ptsTo ((sp0 - 0x90#64) + 64#64) .full (stkF.drop 64) ∗
        StackBelow (sp0 - 0x90#64) 18192 ∗
        ptsTo sretPtr .full ([0#8] ++ (encaps1SerTriple hdr64 rand.toList).1) ∗
        ptsTo esPtr .full (encaps1SerTriple hdr64 rand.toList).2.1 ∗
        ptsTo ssPtr .full (encaps1SerTriple hdr64 rand.toList).2.2 ∗
        ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo (hdrPtr + 64#64) dqHdr (hdr.drop 64) ∗
        ptsTo randPtr dqRand rand.toList ∗ Encaps1LoadedCtx pl)
      (by sep_perm) ?_
    subst hrbPost
    sym_steps to 0x6c
    sym_step
    refine intro_regsOwn_eq fun rbRetG hrbRetG => ?_
    refine forget_ptsTo_at (addr := (sp0 - 0x90#64) + 0x80#64) (bs := leBytes64 x29_0 ++ leBytes64 x30_0) ?_
    refine forget_ptsTo_at (addr := sp0 - 0x90#64) (bs := hdr64) ?_
    refine forget_ptsTo_at (addr := (sp0 - 0x90#64) + 64#64) (bs := stkF.drop 64) ?_
    have hl_drop64 : (stkF.drop 64).length = 64 := by simp [hstkF_len]
    have hl_save16 : (leBytes64 x29_0 ++ leBytes64 x30_0).length = 16 := by simp
    rw [hhdr64_len, hl_drop64, hl_save16]
    have hfree144 :
        (StackBelow (sp0 - 0x90#64) 18192 ∗
         ptsToUninit (sp0 - 0x90#64) 64 ∗
         ptsToUninit ((sp0 - 0x90#64) + 64#64) 64 ∗
         ptsToUninit ((sp0 - 0x90#64) + 0x80#64) 16) =
        StackBelow sp0 18336 := by
      have hm80 :
          (ptsToUninit ((sp0 - 0x90#64) + 64#64) 64 ∗
           ptsToUninit ((sp0 - 0x90#64) + 0x80#64) 16) =
          ptsToUninit ((sp0 - 0x90#64) + 64#64) 80 := by
        rw [show (80 : Nat) = 64 + 16 from rfl, ptsToUninit_add (by decide)]
        simp only [BitVec.add_assoc]; rfl
      have hm144 :
          (ptsToUninit (sp0 - 0x90#64) 64 ∗
           ptsToUninit ((sp0 - 0x90#64) + 64#64) 80) =
          ptsToUninit (sp0 - 0x90#64) 144 := by
        rw [show (144 : Nat) = 64 + 80 from rfl, ptsToUninit_add (by decide)]
      rw [hm80, hm144]
      exact stackBelow_free_uninit (by omega : 144 ≤ sp0.toNat)
    have hout_eq := outOwn_of_ge64 sretPtr esPtr ssPtr hdr rand hge
    dsimp only [hdr64] at *
    refine @AtomSep.Reaches.ret _ _ _ _ rbRetG _ _ rfl
      (by
        subst hrbRetG
        exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hd8, d9_eq := hd9, d10_eq := hd10, d11_eq := hd11,
                d12_eq := hd12, d13_eq := hd13, d14_eq := hd14, d15_eq := hd15 }) ?_
    rw [← hfree144, ← hout_eq, hhdr_split]
    sep_frame
  · -- Short `< 64`-byte header error path (`+0x00 .. +0x10`)
    have hlt : hdr.length < 64 := Nat.lt_of_not_ge hge
    have hcond : ConditionHolds .HI (subPState rb0.x1 0x3f#64) = false := by
      rw [hx1]; exact cond_hi_of_lt64 hlt
    have hsret2 : ptsToUninit sretPtr 961 = (ptsToUninit sretPtr 2 ∗ ptsToUninit (sretPtr + 2#64) 959) := by
      rw [show (961 : Nat) = 2 + 959 from rfl, ptsToUninit_add (by decide)]
    rw [hsret2]
    refine Reaches.mono_pre
      (P' := ptsToUninit sretPtr 2 ∗
        (CodeAtomLoaded encapsulate1Atom pl ∗ regsOwn rb0 ∗
          ptsToUninit (sretPtr + 2#64) 959 ∗ StackBelow rb0.sp 18336 ∗
          ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
          ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList ∗ Encaps1LoadedCtx pl))
      (by sep_perm) ?_
    refine Reaches.materialize_uninit sretPtr 2 fun sret2 hsret2_len => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded encapsulate1Atom pl ∗ regsOwn rb0 ∗ ptsTo sretPtr .full sret2 ∗
        ptsToUninit (sretPtr + 2#64) 959 ∗ StackBelow rb0.sp 18336 ∗
        ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
        ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList ∗ Encaps1LoadedCtx pl)
      (by sep_perm) ?_
    cases rb0; rename_i simd0; cases simd0
    dsimp only at hx8 hcond ⊢
    rw [hx8]
    sym_step
    sym_branch hcond
    sym_steps to 0x10
    sym_step
    refine intro_regsOwn_eq fun rbRet hrbRet => ?_
    have h16_eq : leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
        [1#8] ++ [0#8] := rfl
    rw [h16_eq, ptsTo_append (by decide)]
    simp only [List.length_singleton]
    refine forget_ptsTo_at (addr := sretPtr + 1#64) (bs := [0#8]) ?_
    simp only [List.length_singleton]
    have hm960 : (ptsToUninit (sretPtr + 1#64) 1 ∗ ptsToUninit (sretPtr + 2#64) 959) =
        ptsToUninit (sretPtr + 1#64) 960 := by
      have had2 : (sretPtr + 1#64) + 1#64 = sretPtr + 2#64 := by rw [BitVec.add_assoc]; rfl
      rw [show (960 : Nat) = 1 + 959 from rfl, ptsToUninit_add (by decide), had2]
    refine @AtomSep.Reaches.ret _ _ _ _ rbRet _ _ rfl
      (by
        subst hrbRet
        exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
                d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }) ?_
    rw [outOwn_of_lt64 sretPtr esPtr ssPtr hdr rand hlt]
    dsimp only [ptsToU8]
    rw [← hm960]
    sep_frame

/-- Generalized `AbiCallOk` matching `Cli.SpqrSendExtDeps.mlkemEncaps1CallSpec mlkem768Incremental`
for any caller `stackNeed ≥ 18336`. -/
theorem mlkem_encaps1_call_ok (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : Encaps1Placement pl)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32)
    (stackNeed : Nat) (hstack : 18336 ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) (Encaps1LoadedCtx pl)
      (mlkemEncaps1CallSpec mlkem768Incremental
        hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed) :=
  AbiCallOk.conseq
    (spec := mlkemEncaps1Spec hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (mlkem_encaps1_ok onExit hpl hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand)

end TopProof

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top
