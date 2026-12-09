/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# Auxiliary Leaf Proofs for `Cli.Coins` (`LibsignalBinary.Proofs.Cli.Coins1`)

Internal machine-code proof bodies for `signal_session_coins_fill` and
`hex::BytesToHexChars::{next,size_hint}` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Coins1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  CodeAtomLoaded StackBelow Reaches
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open LibsignalBinary.Generated.Cli (
  signal_session_coins_fillAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom
  rNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator4nextAtom
  rNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator9size_hintAtom
)

abbrev nextGlobalAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
abbrev leftGlobalAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom
abbrev hexNextAtom :=
  rNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator4nextAtom
abbrev hexSizeHintAtom :=
  rNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator9size_hintAtom

/-! ## 1. Pure & Layout Mirror Definitions -/

@[expose] def coinsDraw1 (tape : List (BitVec 8)) (len : Nat) :
    List (BitVec 8) × List (BitVec 8) :=
  let nowLen := min tape.length len
  (tape.take nowLen ++ List.replicate (len - nowLen) 0#8, tape.drop nowLen)

@[expose] def CoinsGlobalsOwn1 (pl : LinkPlacement) (nextPtr : BitVec 64) (leftLen : Nat) :
    SepProp :=
  ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full nextPtr ∗
  ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full (BitVec.ofNat 64 leftLen)

@[expose] def CoinsState1 (pl : LinkPlacement) (dqTape : Dfrac)
    (nextPtr : BitVec 64) (tape : List (BitVec 8)) : SepProp :=
  ⌜tape.length < 2 ^ 64 ∧ nextPtr.toNat + tape.length ≤ 2 ^ 64⌝ ∗
  CoinsGlobalsOwn1 pl nextPtr tape.length ∗
  ptsTo nextPtr dqTape tape

@[expose] def coinsFillUninitSpec1 (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1.toNat = len ∧ dstPtr.toNat + len ≤ 2 ^ 64⌝ ∗
    ptsToUninit dstPtr len ∗
    CoinsState1 pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length len
    ptsTo dstPtr .full (coinsDraw1 tape len).1 ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState1 pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

@[expose] def encodeOptHexChar1 (opt : Option (BitVec 8)) : BitVec 32 :=
  match opt with
  | none => 0xffffffff#32
  | some c => c.zeroExtend 32

@[expose] def hexIterNextPure1 (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    Option (BitVec 8) × List (BitVec 8) × Option (BitVec 8) :=
  match cached with
  | some c => (some c, rem, none)
  | none =>
    match rem with
    | [] => (none, [], none)
    | b :: rest =>
      let hi := table.getD (b >>> 4).toNat 0#8
      let lo := table.getD (b &&& 0xf#8).toNat 0#8
      (some hi, rest, some lo)

@[expose] def encodeOptHexRet641 (opt : Option (BitVec 8)) : BitVec 64 :=
  (encodeOptHexChar1 opt).zeroExtend 64

@[expose] def BytesToHexCharsOwn1 (iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    SepProp :=
  ⌜iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 28 ≤ 2 ^ 64 ∧
    curPtr.toNat + rem.length ≤ 2 ^ 64 ∧ rem.length < 2 ^ 63 ∧
    table.length = 16 ∧ tablePtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 iterPtr .full curPtr ∗
  ptsToU64 (iterPtr + 8#64) .full (curPtr + BitVec.ofNat 64 rem.length) ∗
  ptsToU64 (iterPtr + 16#64) .full tablePtr ∗
  ptsToU32 (iterPtr + 24#64) .full (encodeOptHexChar1 cached) ∗
  ptsTo curPtr dqSlice rem ∗
  ptsTo tablePtr dqTab table

@[expose] def hexNextSpec1 (iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = iterPtr⌝ ∗
    BytesToHexCharsOwn1 iterPtr curPtr tablePtr dqSlice dqTab table rem cached
  post := fun _ rb' =>
    let (out, rem', cached') := hexIterNextPure1 table rem cached
    let adv := if cached.isNone && !rem.isEmpty then 1 else 0
    ⌜rb'.x0 = encodeOptHexRet641 out⌝ ∗
    ptsTo curPtr dqSlice (rem.take adv) ∗
    BytesToHexCharsOwn1 iterPtr (curPtr + BitVec.ofNat 64 adv) tablePtr
      dqSlice dqTab table rem' cached'

@[expose] def hexIterLenPure1 (rem : List (BitVec 8)) (cached : Option (BitVec 8)) : Nat :=
  2 * rem.length + (if cached.isSome then 1 else 0)

@[expose] def hexSizeHintSpec1 (sretPtr iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = iterPtr ∧ sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ rem.length < 2 ^ 62⌝ ∗
    ptsToUninit sretPtr 24 ∗
    BytesToHexCharsOwn1 iterPtr curPtr tablePtr dqSlice dqTab table rem cached
  post := fun _ _ =>
    let n := BitVec.ofNat 64 (hexIterLenPure1 rem cached)
    ptsToU64 sretPtr .full n ∗
    ptsToU64 (sretPtr + 8#64) .full 1#64 ∗
    ptsToU64 (sretPtr + 16#64) .full n ∗
    BytesToHexCharsOwn1 iterPtr curPtr tablePtr dqSlice dqTab table rem cached

/-! ## 2. Arithmetic & Framing Helpers -/

@[local simp]
private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[local simp]
private theorem readSlice_zero_leBytes64_pair_append (a b : BitVec 64) (rest : List (BitVec 8)) :
    AtomSep.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem bv_min_if {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if BitVec.ofNat 64 a < BitVec.ofNat 64 b then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (min a b) := by
  have hlt_iff : (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hlt : a < b
  · simp [hlt_iff.mpr hlt, Nat.min_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 a < BitVec.ofNat 64 b) from fun h => hlt (hlt_iff.mp h),
          Nat.min_eq_right (Nat.le_of_not_lt hlt)]

private theorem bv_sub_of_le {a b : Nat} (ha : a < 2 ^ 64) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hle ha
  rw [BitVec.toNat_sub_of_le]
  · simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact hle

private theorem list_eq_take_getD_drop {α : Type} (inh : α) (bs : List α) {i : Nat}
    (hi : i < bs.length) :
    bs = bs.take i ++ [bs.getD i inh] ++ bs.drop (i + 1) := by
  induction bs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.getD]
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.take_succ_cons, List.getD_cons_succ, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih hj)

private theorem ptsTo_focus_byte {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {i : Nat}
    (hi : i < bs.length) (hbnd : p.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take i) ∗
       ptsToU8 (p + BitVec.ofNat 64 i) dq (bs.getD i 0#8) ∗
       ptsTo (p + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1))) := by
  have htl : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hdl : (bs.drop (i + 1)).length = bs.length - (i + 1) := List.length_drop
  have hsplit1 := ptsTo_append (addr := p) (dq := dq)
    (bs1 := bs.take i) (bs2 := [bs.getD i 0#8] ++ bs.drop (i + 1))
    (by rw [htl, List.length_append, List.length_singleton, hdl]; omega)
  have hsplit2 := ptsTo_append (addr := p + BitVec.ofNat 64 i) (dq := dq)
    (bs1 := [bs.getD i 0#8]) (bs2 := bs.drop (i + 1))
    (by rw [List.length_singleton, hdl]; omega)
  rw [htl] at hsplit1; rw [List.length_singleton] at hsplit2
  have hbs_eq : bs = bs.take i ++ ([bs.getD i 0#8] ++ bs.drop (i + 1)) := by
    simpa [List.append_assoc] using list_eq_take_getD_drop 0#8 bs hi
  rw [congrArg (ptsTo p dq) hbs_eq, hsplit1, hsplit2]; rfl

private theorem reaches_focus_byte {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {i : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < bs.length) (hbnd : p.toNat + bs.length ≤ 2 ^ 64)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsTo p dq (bs.take i) ∗
        ptsToU8 (p + BitVec.ofNat 64 i) dq (bs.getD i 0#8) ∗
        ptsTo (p + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1)) ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo p dq bs ∗ rest) post :=
  Reaches.mono_pre (by rw [ptsTo_focus_byte hi hbnd]; sep_cancel) hk

private theorem reaches_unfocus_byte {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {i : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < bs.length) (hbnd : p.toNat + bs.length ≤ 2 ^ 64)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo p dq bs ∗ rest) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsToU8 (p + BitVec.ofNat 64 i) dq (bs.getD i 0#8) ∗
        ptsTo p dq (bs.take i) ∗ ptsTo (p + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1)) ∗
        rest) post :=
  Reaches.mono_pre (by rw [ptsTo_focus_byte hi hbnd]; sep_cancel) hk

/-! ## 3. `signal_session_coins_fillAtom` Proof Body -/

theorem coins_fill_uninit_atom_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (_hcode : ctx ⊢ CodeAtomLoaded signal_session_coins_fillAtom pl)
    (_hnext_al : (pl.atomAddr nextGlobalAtom.id).toNat % 8 = 0)
    (_hleft_al : (pl.atomAddr leftGlobalAtom.id).toNat % 8 = 0)
    (_hven_mc : pl.veneerAt signal_session_coins_fillAtom.id 0x44 = none)
    (_hven_ms : pl.veneerAt signal_session_coins_fillAtom.id 0x54 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dqTape (tape.take (min tape.length len))))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr signal_session_coins_fillAtom.id) ctx
      (coinsFillUninitSpec1 pl dqTape dstPtr nextPtr len tape) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [coinsFillUninitSpec1, CoinsState1, CoinsGlobalsOwn1]
  refine Reaches.mono_pre (P' :=
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp 80 ∗
      ⌜(rb.x0 = dstPtr ∧ rb.x1.toNat = len ∧ dstPtr.toNat + len ≤ 2 ^ 64) ∧
        (tape.length < 2 ^ 64 ∧ nextPtr.toNat + tape.length ≤ 2 ^ 64)⌝ ∗
      (ptsToUninit dstPtr len ∗
        ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full nextPtr ∗
        ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full (BitVec.ofNat 64 tape.length) ∗
        ptsTo nextPtr dqTape tape))
    (by sep_frame) ?_
  refine reaches_pure_4th fun ⟨⟨hx0, hx1_len, hdst_bnd⟩, ⟨htape_lt, hnext_bnd⟩⟩ => ?_
  have hlen_lt : len < 2 ^ 64 := by rw [← hx1_len]; exact rb.x1.isLt
  have hx1_eq : rb.x1 = BitVec.ofNat 64 len := by rw [← hx1_len]; simp
  have hnow_le_len : min tape.length len ≤ len := Nat.min_le_right _ _
  have hnow_le_tape : min tape.length len ≤ tape.length := Nat.min_le_left _ _
  have hnow_lt : min tape.length len < 2 ^ 64 := Nat.lt_of_le_of_lt hnow_le_len hlen_lt
  have hnow_toNat : (BitVec.ofNat 64 (min tape.length len)).toNat = min tape.length len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnow_lt]
  have hrem_lt : len - min tape.length len < 2 ^ 64 := by omega
  have hrem_toNat : (BitVec.ofNat 64 (len - min tape.length len)).toNat =
      len - min tape.length len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
  have htl : (tape.take (min tape.length len)).length = min tape.length len :=
    List.length_take_of_le hnow_le_tape
  have hdst_split : ptsToUninit dstPtr len =
      (ptsToUninit dstPtr (BitVec.ofNat 64 (min tape.length len)).toNat ∗
       ptsToUninit (dstPtr + BitVec.ofNat 64 (min tape.length len))
         (BitVec.ofNat 64 len - BitVec.ofNat 64 (min tape.length len)).toNat) := by
    rw [bv_sub_of_le hlen_lt hnow_le_len, hnow_toNat, hrem_toNat,
        ← ptsToUninit_add (m := min tape.length len) (n := len - min tape.length len) (by omega),
        Nat.add_sub_of_le hnow_le_len]
  have htape_split : ptsTo nextPtr dqTape tape =
      (ptsTo nextPtr dqTape (tape.take (min tape.length len)) ∗
       ptsTo (nextPtr + BitVec.ofNat 64 (min tape.length len)) dqTape
         (tape.drop (min tape.length len))) := by
    have hsp_app := ptsTo_append (addr := nextPtr) (dq := dqTape)
      (bs1 := tape.take (min tape.length len)) (bs2 := tape.drop (min tape.length len))
      (by rw [htl, List.length_drop]; omega)
    rw [List.take_append_drop, htl] at hsp_app
    exact hsp_app
  rw [hdst_split, htape_split]
  sym_stack_alloc 80
  sym_steps
  simp only [hx0, hx1_eq, decide_eq_true_eq, bv_min_if htape_lt hlen_lt]
  have hpure_mc :
      (tape.take (min tape.length len)).length = (BitVec.ofNat 64 (min tape.length len)).toNat ∧
      dstPtr.toNat + (BitVec.ofNat 64 (min tape.length len)).toNat ≤ 2 ^ 64 ∧
      nextPtr.toNat + (BitVec.ofNat 64 (min tape.length len)).toNat ≤ 2 ^ 64 := by
    rw [hnow_toNat, htl]; exact ⟨rfl, by omega, by omega⟩
  sym_call hmemcpy
  sym_steps
  have hdst_add_bnd :
      (dstPtr + BitVec.ofNat 64 (min tape.length len)).toNat +
        (BitVec.ofNat 64 len - BitVec.ofNat 64 (min tape.length len)).toNat ≤ 2 ^ 64 := by
    rw [bv_sub_of_le hlen_lt hnow_le_len, hrem_toNat]
    by_cases hlt_now : min tape.length len < len
    · have hmod : dstPtr.toNat + min tape.length len < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, hnow_toNat, Nat.mod_eq_of_lt hmod]; omega
    · have hz : len - min tape.length len = 0 := by omega
      rw [hz, Nat.add_zero]
      exact Nat.le_of_lt (dstPtr + BitVec.ofNat 64 (min tape.length len)).isLt
  sym_call hmemset
  sym_steps
  sym_stack_free
  have hzero8 :
      BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
             BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))) = 0#8 := rfl
  have hrem_sub_toNat :
      (BitVec.ofNat 64 len - BitVec.ofNat 64 (min tape.length len)).toNat =
        len - min tape.length len := by
    rw [bv_sub_of_le hlen_lt hnow_le_len, hrem_toNat]
  have htape_sub_eq :
      BitVec.ofNat 64 tape.length - BitVec.ofNat 64 (min tape.length len) =
        BitVec.ofNat 64 (tape.drop (min tape.length len)).length := by
    rw [bv_sub_of_le htape_lt hnow_le_tape, List.length_drop]
  simp only [hrem_sub_toNat, hzero8, htape_sub_eq, readSlice_zero_leBytes64_pair,
    word64OfBytesLE_leBytes64_pair_0, word64OfBytesLE_leBytes64_pair_8]
  have hmerge_dst :
      (ptsTo dstPtr .full (tape.take (min tape.length len)) ∗
       ptsTo (dstPtr + BitVec.ofNat 64 (min tape.length len)) .full
         (List.replicate (len - min tape.length len) 0#8)) =
      ptsTo dstPtr .full (coinsDraw1 tape len).1 := by
    dsimp only [coinsDraw1]
    rw [ptsTo_append (by rw [htl, List.length_replicate]; omega), htl]
  have hdrop_lt : (tape.drop (min tape.length len)).length < 2 ^ 64 := by
    rw [List.length_drop]; omega
  have hnext_add_bnd :
      (nextPtr + BitVec.ofNat 64 (min tape.length len)).toNat +
        (tape.drop (min tape.length len)).length ≤ 2 ^ 64 := by
    rw [List.length_drop]
    by_cases hlt_now : min tape.length len < tape.length
    · have hmod : nextPtr.toNat + min tape.length len < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, hnow_toNat, Nat.mod_eq_of_lt hmod]; omega
    · have hz : tape.length - min tape.length len = 0 := by omega
      rw [hz, Nat.add_zero]
      exact Nat.le_of_lt (nextPtr + BitVec.ofNat 64 (min tape.length len)).isLt
  refine Reaches.mono_post
    (post' := fun pc' =>
      ⌜pc' = rb.x30⌝ ∗
        AtomSep.sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
              StackBelow rb.sp 80 ∗
                ((ptsTo dstPtr .full (tape.take (min tape.length len)) ∗
                  ptsTo (dstPtr + BitVec.ofNat 64 (min tape.length len)) .full
                    (List.replicate (len - min tape.length len) 0#8)) ∗
                 ptsTo nextPtr dqTape (tape.take (min tape.length len)) ∗
                 (⌜(tape.drop (min tape.length len)).length < 2 ^ 64 ∧
                   (nextPtr + BitVec.ofNat 64 (min tape.length len)).toNat +
                     (tape.drop (min tape.length len)).length ≤ 2 ^ 64⌝ ∗
                  (ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full
                     (nextPtr + BitVec.ofNat 64 (min tape.length len)) ∗
                   ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full
                     (BitVec.ofNat 64 (tape.drop (min tape.length len)).length)) ∗
                  ptsTo (nextPtr + BitVec.ofNat 64 (min tape.length len)) dqTape
                    (tape.drop (min tape.length len)))))
    (fun _ => by rw [hmerge_dst]; exact Entails.rfl) ?_
  sym_ret

/-! ## 4. `hex::BytesToHexChars::{next,size_hint}` Proof Bodies -/

private theorem nib_lo_lt (b : BitVec 8) : (b &&& 0xf#8).toNat < 16 := by
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem nib_hi_lt (b : BitVec 8) : (b >>> 4).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := b.isLt; omega

private theorem nib_lo_eq (b : BitVec 8) :
    (b.zeroExtend 64) &&& 0xf#64 = BitVec.ofNat 64 (b &&& 0xf#8).toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb64 : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
  have hlo64 : (b &&& 0xf#8).toNat < 2 ^ 64 := Nat.lt_trans (nib_lo_lt b) (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo64, BitVec.toNat_and, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt hb64, BitVec.toNat_and]
  rfl

private theorem nib_hi_eq (b : BitVec 8) :
    (b.zeroExtend 64) >>> 4 = BitVec.ofNat 64 (b >>> 4).toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb64 : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
  have hhi64 : (b >>> 4).toNat < 2 ^ 64 := Nat.lt_trans (nib_hi_lt b) (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi64, BitVec.toNat_ushiftRight,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt hb64, BitVec.toNat_ushiftRight]

theorem hex_next_atom_ok_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr hexNextAtom.id)
      (CodeAtomLoaded hexNextAtom pl)
      (hexNextSpec1 iterPtr curPtr tablePtr dqSlice dqTab table rem cached) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [hexNextSpec1, BytesToHexCharsOwn1]
  refine Reaches.mono_pre (P' :=
      CodeAtomLoaded hexNextAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
      ⌜rb.x0 = iterPtr ∧
        (iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 28 ≤ 2 ^ 64 ∧
          curPtr.toNat + rem.length ≤ 2 ^ 64 ∧ rem.length < 2 ^ 63 ∧
          table.length = 16 ∧ tablePtr.toNat + 16 ≤ 2 ^ 64)⌝ ∗
      (ptsToU64 iterPtr .full curPtr ∗
        ptsToU64 (iterPtr + 8#64) .full (curPtr + BitVec.ofNat 64 rem.length) ∗
        ptsToU64 (iterPtr + 16#64) .full tablePtr ∗
        ptsToU32 (iterPtr + 24#64) .full (encodeOptHexChar1 cached) ∗
        ptsTo curPtr dqSlice rem ∗
        ptsTo tablePtr dqTab table))
    (by sep_frame) ?_
  refine reaches_pure_4th
    fun ⟨hx0, hiter_al, hiter_bnd, hcur_bnd, hrem_lt, htab_len, htab_bnd⟩ => ?_
  cases cached with
  | some c =>
    have hpost_some :
        (fun pc' =>
          ⌜pc' = rb.x30⌝ ∗
            AtomSep.sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 0 ∗
                (let (out, rem', cached') := hexIterNextPure1 table rem (some c)
                 let adv := if (some c).isNone && !rem.isEmpty then 1 else 0
                 ⌜rb'.x0 = encodeOptHexRet641 out⌝ ∗
                 ptsTo curPtr dqSlice (rem.take adv) ∗
                 (⌜iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 28 ≤ 2 ^ 64 ∧
                   (curPtr + BitVec.ofNat 64 adv).toNat + rem'.length ≤ 2 ^ 64 ∧
                   rem'.length < 2 ^ 63 ∧ table.length = 16 ∧ tablePtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
                  ptsToU64 iterPtr .full (curPtr + BitVec.ofNat 64 adv) ∗
                  ptsToU64 (iterPtr + 8#64) .full
                    (curPtr + BitVec.ofNat 64 adv + BitVec.ofNat 64 rem'.length) ∗
                  ptsToU64 (iterPtr + 16#64) .full tablePtr ∗
                  ptsToU32 (iterPtr + 24#64) .full (encodeOptHexChar1 cached') ∗
                  ptsTo (curPtr + BitVec.ofNat 64 adv) dqSlice rem' ∗
                  ptsTo tablePtr dqTab table))) =
        (fun pc' =>
          ⌜pc' = rb.x30⌝ ∗
            AtomSep.sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 0 ∗
                (⌜rb'.x0 = (c.zeroExtend 32).zeroExtend 64⌝ ∗ AtomSep.emp ∗
                 (⌜iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 28 ≤ 2 ^ 64 ∧
                   curPtr.toNat + rem.length ≤ 2 ^ 64 ∧
                   rem.length < 2 ^ 63 ∧ table.length = 16 ∧ tablePtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
                  ptsToU64 iterPtr .full curPtr ∗
                  ptsToU64 (iterPtr + 8#64) .full (curPtr + BitVec.ofNat 64 rem.length) ∗
                  ptsToU64 (iterPtr + 16#64) .full tablePtr ∗
                  ptsToU32 (iterPtr + 24#64) .full 0xffffffff#32 ∗
                  ptsTo curPtr dqSlice rem ∗
                  ptsTo tablePtr dqTab table))) := by
      funext pc'
      simp [hexIterNextPure1, encodeOptHexRet641, encodeOptHexChar1, AtomSep.ptsTo_nil]
    rw [hpost_some]
    dsimp only [encodeOptHexChar1]
    sym_steps
    sym_branch hbr_eq
    · exfalso
      have heq : BitVec.zeroExtend 32 c + 1#32 = 0#32 := of_decide_eq_true hbr_eq
      have hnat := congrArg BitVec.toNat heq
      have hc32 : c.toNat < 2 ^ 32 := Nat.lt_trans c.isLt (by decide)
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hc32] at hnat
      change (c.toNat + 1) % 4294967296 = 0 at hnat
      have := c.isLt; omega
    · sym_steps; sym_ret
  | none =>
    cases rem with
    | nil =>
      have hpost_nil :
          (fun pc' =>
            ⌜pc' = rb.x30⌝ ∗
              AtomSep.sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 0 ∗
                  (let (out, rem', cached') := hexIterNextPure1 table [] none
                   let adv := if (none : Option (BitVec 8)).isNone && !([] : List (BitVec 8)).isEmpty then 1 else 0
                   ⌜rb'.x0 = encodeOptHexRet641 out⌝ ∗
                   ptsTo curPtr dqSlice (([] : List (BitVec 8)).take adv) ∗
                   (⌜iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 28 ≤ 2 ^ 64 ∧
                     (curPtr + BitVec.ofNat 64 adv).toNat + rem'.length ≤ 2 ^ 64 ∧
                     rem'.length < 2 ^ 63 ∧ table.length = 16 ∧ tablePtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
                    ptsToU64 iterPtr .full (curPtr + BitVec.ofNat 64 adv) ∗
                    ptsToU64 (iterPtr + 8#64) .full
                      (curPtr + BitVec.ofNat 64 adv + BitVec.ofNat 64 rem'.length) ∗
                    ptsToU64 (iterPtr + 16#64) .full tablePtr ∗
                    ptsToU32 (iterPtr + 24#64) .full (encodeOptHexChar1 cached') ∗
                    ptsTo (curPtr + BitVec.ofNat 64 adv) dqSlice rem' ∗
                    ptsTo tablePtr dqTab table))) =
          (fun pc' =>
            ⌜pc' = rb.x30⌝ ∗
              AtomSep.sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 0 ∗
                  (⌜rb'.x0 = 0xffffffff#64⌝ ∗ AtomSep.emp ∗
                   (⌜iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 28 ≤ 2 ^ 64 ∧
                     curPtr.toNat + 0 ≤ 2 ^ 64 ∧
                     0 < 2 ^ 63 ∧ table.length = 16 ∧ tablePtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
                    ptsToU64 iterPtr .full curPtr ∗
                    ptsToU64 (iterPtr + 8#64) .full (curPtr + 0#64) ∗
                    ptsToU64 (iterPtr + 16#64) .full tablePtr ∗
                    ptsToU32 (iterPtr + 24#64) .full 0xffffffff#32 ∗
                    AtomSep.emp ∗
                    ptsTo tablePtr dqTab table))) := by
        funext pc'
        simp [hexIterNextPure1, encodeOptHexRet641, encodeOptHexChar1, AtomSep.ptsTo_nil]
      rw [hpost_nil]
      dsimp only [encodeOptHexChar1, List.length_nil]
      simp only [AtomSep.ptsTo_nil]
      sym_steps
      sym_branch hbr_eq
      · sym_steps; sym_ret
      · exfalso; simp at hbr_eq
    | cons b rest =>
      dsimp only [encodeOptHexChar1, hexIterNextPure1, Option.isNone, List.isEmpty_cons,
        encodeOptHexRet641]
      simp only [Bool.not_false, Bool.and_true, ↓reduceIte, List.take_succ_cons]
      have hne_end : (curPtr == curPtr + BitVec.ofNat 64 (b :: rest).length) = false := by
        apply beq_false_of_ne; intro heq
        have hlt64 : (b :: rest).length < 2 ^ 64 := by omega
        have h0 : BitVec.ofNat 64 (b :: rest).length = 0#64 := by
          have hsub : (curPtr + BitVec.ofNat 64 (b :: rest).length) - curPtr =
              BitVec.ofNat 64 (b :: rest).length := by bv_omega
          rw [← hsub, ← heq, BitVec.sub_self]
        have hz : (BitVec.ofNat 64 (b :: rest).length).toNat = 0 := by rw [h0]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hz; simp at hz
      have hcons_split : ptsTo curPtr dqSlice (b :: rest) =
          (ptsToU8 curPtr dqSlice b ∗ ptsTo (curPtr + 1#64) dqSlice rest) := by
        change ptsTo curPtr dqSlice ([b] ++ rest) = _
        rw [ptsTo_append (by simp at hcur_bnd ⊢; omega)]; rfl
      have hlo_lt : (b &&& 0xf#8).toNat < table.length := by rw [htab_len]; exact nib_lo_lt b
      have hhi_lt : (b >>> 4).toNat < table.length := by rw [htab_len]; exact nib_hi_lt b
      have htab_bnd' : tablePtr.toNat + table.length ≤ 2 ^ 64 := by rw [htab_len]; exact htab_bnd
      rw [hcons_split]
      sym_steps
      sym_branch hbr_end
      · exfalso
        simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_leBytes64_pair_0,
          word64OfBytesLE_leBytes64_pair_8] at hbr_end
        have hne_end' : (curPtr == curPtr + BitVec.ofNat 64 (rest.length + 1)) = false := hne_end
        rw [hne_end'] at hbr_end; exact Bool.false_ne_true hbr_end
      · simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_leBytes64_pair_0,
          word64OfBytesLE_leBytes64_pair_8]
        sym_steps 5
        simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide, ↓reduceIte,
          nib_lo_eq, nib_hi_eq]
        let iterFrame : SepProp :=
          StackBelow rb.sp 0 ∗
          ptsToU64 iterPtr .full (curPtr + 1#64) ∗
          ptsToU64 (iterPtr + 8#64) .full (curPtr + BitVec.ofNat 64 (b :: rest).length) ∗
          ptsToU64 (iterPtr + 16#64) .full tablePtr ∗
          ptsToU32 (iterPtr + 24#64) .full (BitVec.truncate 32 4294967295#64) ∗
          ptsToU8 curPtr dqSlice b ∗
          ptsTo (curPtr + 1#64) dqSlice rest
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded hexNextAtom pl ∗ regsOwn _ ∗ ptsTo tablePtr dqTab table ∗ iterFrame)
          (by dsimp only [iterFrame]; sep_cancel) ?_
        refine reaches_focus_byte hlo_lt htab_bnd' ?_
        sym_step
        refine reaches_unfocus_byte hlo_lt htab_bnd' ?_
        refine reaches_focus_byte hhi_lt htab_bnd' ?_
        sym_step
        refine reaches_unfocus_byte hhi_lt htab_bnd' ?_
        dsimp only [iterFrame]
        sym_steps
        have hend_eq : curPtr + BitVec.ofNat 64 1 + BitVec.ofNat 64 rest.length =
            curPtr + BitVec.ofNat 64 (b :: rest).length := by
          rw [BitVec.add_assoc]; congr 1; simp only [List.length_cons]
          apply BitVec.eq_of_toNat_eq
          have hrlt : rest.length + 1 < 2 ^ 64 := by simp at hrem_lt; omega
          simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrlt,
                Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hrlt)]
          omega
        have hcur1_bnd : (curPtr + BitVec.ofNat 64 1).toNat + rest.length ≤ 2 ^ 64 := by
          simp only [List.length_cons] at hcur_bnd
          by_cases hrest0 : rest.length = 0
          · rw [hrest0, Nat.add_zero]; exact Nat.le_of_lt (curPtr + BitVec.ofNat 64 1).isLt
          · rw [BitVec.toNat_add]
            change (curPtr.toNat + 1) % 2 ^ 64 + rest.length ≤ 2 ^ 64
            rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hrest_lt : rest.length < 2 ^ 63 := by simp only [List.length_cons] at hrem_lt; omega
        rw [← hend_eq]
        sym_ret

private theorem shl1_eq_two_mul {n : Nat} (hn : n < 2 ^ 62) :
    BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  have hn64 : n < 2 ^ 64 := by omega
  have h2n64 : 2 * n < 2 ^ 64 := by omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h2n64,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2n64]

private theorem nat_one_or_two_mul (n : Nat) : (1 ||| (2 * n)) = 2 * n + 1 := by
  rw [Nat.or_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) n).symm

private theorem shl1_orr_zero {n : Nat} (hn : n < 2 ^ 62) :
    (0#64 ||| (BitVec.ofNat 64 n <<< 1)) = BitVec.ofNat 64 (2 * n + 0) := by
  rw [shl1_eq_two_mul hn, BitVec.zero_or, Nat.add_zero]

private theorem shl1_orr_one {n : Nat} (hn : n < 2 ^ 62) :
    (1#64 ||| (BitVec.ofNat 64 n <<< 1)) = BitVec.ofNat 64 (2 * n + 1) := by
  rw [shl1_eq_two_mul hn]
  apply BitVec.eq_of_toNat_eq
  have hlt1 : 2 * n < 2 ^ 64 := by omega
  have hlt2 : 2 * n + 1 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
    show 1 % 2 ^ 64 = 1 from rfl]
  exact nat_one_or_two_mul n

theorem hex_size_hint_atom_ok_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sretPtr iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr hexSizeHintAtom.id)
      (CodeAtomLoaded hexSizeHintAtom pl)
      (hexSizeHintSpec1 sretPtr iterPtr curPtr tablePtr dqSlice dqTab table rem cached) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [hexSizeHintSpec1, BytesToHexCharsOwn1]
  refine Reaches.mono_pre (P' :=
      CodeAtomLoaded hexSizeHintAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
      ⌜(rb.x8 = sretPtr ∧ rb.x0 = iterPtr ∧ sretPtr.toNat % 8 = 0 ∧
          sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ rem.length < 2 ^ 62) ∧
        (iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 28 ≤ 2 ^ 64 ∧
          curPtr.toNat + rem.length ≤ 2 ^ 64 ∧ rem.length < 2 ^ 63 ∧
          table.length = 16 ∧ tablePtr.toNat + 16 ≤ 2 ^ 64)⌝ ∗
      (ptsToUninit sretPtr 24 ∗
        ptsToU64 iterPtr .full curPtr ∗
        ptsToU64 (iterPtr + 8#64) .full (curPtr + BitVec.ofNat 64 rem.length) ∗
        ptsToU64 (iterPtr + 16#64) .full tablePtr ∗
        ptsToU32 (iterPtr + 24#64) .full (encodeOptHexChar1 cached) ∗
        ptsTo curPtr dqSlice rem ∗
        ptsTo tablePtr dqTab table))
    (by sep_frame) ?_
  refine reaches_pure_4th
    fun ⟨⟨hx8, hx0, hsret_al, hsret_bnd, hrem62⟩,
      ⟨hiter_al, hiter_bnd, hcur_bnd, hrem_lt, htab_len, htab_bnd⟩⟩ => ?_
  have hsub_eq : (curPtr + BitVec.ofNat 64 rem.length) - curPtr = BitVec.ofNat 64 rem.length := by
    bv_omega
  have hbit63 : (BitVec.ofNat 64 rem.length).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]; exact Nat.testBit_lt_two_pow (by omega)
  sym_steps 2
  sym_branch hbr_mi
  · exfalso
    simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_leBytes64_pair_0,
      word64OfBytesLE_leBytes64_pair_8, hsub_eq, hbit63] at hbr_mi
    exact Bool.false_ne_true hbr_mi
  · simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_leBytes64_pair_0,
      word64OfBytesLE_leBytes64_pair_8, hsub_eq]
    cases cached with
    | none =>
      dsimp only [encodeOptHexChar1, Option.isSome, hexIterLenPure1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sym_steps
      have hflag0 :
          BitVec.zeroExtend 64
            (BitVec.truncate 32
              (if (BitVec.truncate 32 4294967295#64 + BitVec.truncate 32 1#64 == 0#32) = true then
                BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
              else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 0#64 := rfl
      simp only [hflag0, shl1_orr_zero hrem62,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
      have hsret_eq :
          ptsTo sretPtr .full
            (leBytes64 (BitVec.ofNat 64 (2 * rem.length + 0)) ++ leBytes64 1#64) =
          (ptsToU64 sretPtr .full (BitVec.ofNat 64 (2 * rem.length + 0)) ∗
           ptsToU64 (sretPtr + 8#64) .full 1#64) := by
        rw [ptsTo_append (by simp only [AtomSep.length_leBytes64]; omega)]; rfl
      rw [hsret_eq]
      sym_ret
    | some c =>
      dsimp only [encodeOptHexChar1, Option.isSome, hexIterLenPure1]
      simp only [↓reduceIte]
      sym_steps
      have hc_ne : (BitVec.zeroExtend 32 c + BitVec.truncate 32 1#64 == 0#32) = false := by
        apply beq_false_of_ne; intro heq
        have hnat := congrArg BitVec.toNat heq
        have hc32 : c.toNat < 2 ^ 32 := Nat.lt_trans c.isLt (by decide)
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hc32] at hnat
        change (c.toNat + 1) % 4294967296 = 0 at hnat; have := c.isLt; omega
      have hflag1 :
          BitVec.zeroExtend 64
            (BitVec.truncate 32
              (if (BitVec.zeroExtend 32 c + BitVec.truncate 32 1#64 == 0#32) = true then
                BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
              else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 1#64 := by
        rw [hc_ne]; rfl
      simp only [hflag1, shl1_orr_one hrem62,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
      have hsret_eq :
          ptsTo sretPtr .full
            (leBytes64 (BitVec.ofNat 64 (2 * rem.length + 1)) ++ leBytes64 1#64) =
          (ptsToU64 sretPtr .full (BitVec.ofNat 64 (2 * rem.length + 1)) ∗
           ptsToU64 (sretPtr + 8#64) .full 1#64) := by
        rw [ptsTo_append (by simp only [AtomSep.length_leBytes64]; omega)]; rfl
      rw [hsret_eq]
      sym_ret

end LibsignalBinary.Proofs.Cli.Coins1
