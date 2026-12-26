/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.RoTables

import CaseStudies.Ryu.Generated.RyuX86LeafCerts
import CaseStudies.Ryu.Proofs.Shared.Format64.PrettyLemmas
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proof of `memmove` (`CaseStudies.Ryu.Proofs.X86.Memmove`)

Verifies `memmoveAtom` over arbitrary `pl : LinkPlacement` from `memmoveCert` (`MidProg`).
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Ryu.Generated.RyuX86LeafCerts
open CaseStudies.Ryu.Format64Pretty (getD_writeSlice getD_readSlice)
open scoped X86.SepNotation

private def fwdState (bs : List (BitVec 8)) (dstOff srcOff i : Nat) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice bs dstOff (AtomSep.Pure.readSlice bs srcOff i)

private def bwdState (bs : List (BitVec 8)) (dstOff srcOff rem cnt : Nat) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice bs (dstOff + rem) (AtomSep.Pure.readSlice bs (srcOff + rem) (cnt - rem))

private theorem list_ext_getD {xs ys : List (BitVec 8)}
    (hlen : xs.length = ys.length) (hget : ∀ i < xs.length, xs.getD i 0#8 = ys.getD i 0#8) : xs = ys := by
  apply List.ext_getElem hlen; intro i h1 h2
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using hget i h1

private theorem getD_set_eq (xs : List (BitVec 8)) (k i : Nat) (v : BitVec 8) (hk : k < xs.length) :
    (xs.set k v).getD i 0#8 = if i = k then v else xs.getD i 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases heq : i = k
  · subst heq; simp [hk]
  · simp [heq, show k ≠ i by omega]

private theorem getElem_eq_getD {xs : List (BitVec 8)} {i : Nat} (hi : i < xs.length) :
    xs[i] = xs.getD i 0#8 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem fwdState_length {bs : List (BitVec 8)} {dstOff srcOff i : Nat}
    (hd : dstOff + i ≤ bs.length) (hs : srcOff + i ≤ bs.length) :
    (fwdState bs dstOff srcOff i).length = bs.length := by
  unfold fwdState; rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.readSlice_length hs]; exact hd)]

private theorem fwdState_zero (bs : List (BitVec 8)) (dstOff srcOff : Nat) :
    fwdState bs dstOff srcOff 0 = bs := by
  unfold fwdState AtomSep.Pure.writeSlice AtomSep.Pure.readSlice; simp

private theorem fwdState_getElem_src {bs : List (BitVec 8)} {dstOff srcOff i : Nat}
    (hLe : dstOff ≤ srcOff) (hd : dstOff + i ≤ bs.length) (hs : srcOff + i < bs.length) :
    (fwdState bs dstOff srcOff i)[srcOff + i]'(by rw [fwdState_length hd (by omega)]; exact hs) = bs[srcOff + i] := by
  rw [getElem_eq_getD, getElem_eq_getD]; unfold fwdState
  have hr : (AtomSep.Pure.readSlice bs srcOff i).length = i := AtomSep.Pure.readSlice_length (by omega)
  rw [getD_writeSlice _ _ _ _ _ (by rw [hr]; exact hd), hr, ite_eq_right (by omega)]

private theorem fwdState_set_succ {bs : List (BitVec 8)} {dstOff srcOff i : Nat}
    (hd : dstOff + i < bs.length) (hs : srcOff + i < bs.length) :
    (fwdState bs dstOff srcOff i).set (dstOff + i) bs[srcOff + i] = fwdState bs dstOff srcOff (i + 1) := by
  apply list_ext_getD
  · rw [List.length_set, fwdState_length (by omega) (by omega), fwdState_length (by omega) (by omega)]
  · intro j hj
    rw [List.length_set, fwdState_length (by omega) (by omega)] at hj
    rw [getD_set_eq _ _ _ _ (by rw [fwdState_length (by omega) (by omega)]; exact hd), getElem_eq_getD]
    unfold fwdState
    have hr1 : (AtomSep.Pure.readSlice bs srcOff i).length = i := AtomSep.Pure.readSlice_length (by omega)
    have hr2 : (AtomSep.Pure.readSlice bs srcOff (i + 1)).length = i + 1 := AtomSep.Pure.readSlice_length (by omega)
    rw [getD_writeSlice _ _ _ _ _ (by rw [hr1]; omega), getD_writeSlice _ _ _ _ _ (by rw [hr2]; omega), hr1, hr2]
    by_cases hEq : j = dstOff + i
    · subst hEq; simp only [↓reduceIte, show dstOff ≤ dstOff + i ∧ dstOff + i < dstOff + (i + 1) by omega, and_self]
      rw [getD_readSlice _ _ _ _ _ (by omega)]; congr 1; omega
    · simp only [hEq, ↓reduceIte]
      by_cases h1 : dstOff ≤ j ∧ j < dstOff + i
      · rw [ite_eq_left h1, ite_eq_left (by omega), getD_readSlice _ _ _ _ _ (by omega), getD_readSlice _ _ _ _ _ (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

private theorem bwdState_length {bs : List (BitVec 8)} {dstOff srcOff rem cnt : Nat}
    (hd : dstOff + cnt ≤ bs.length) (hs : srcOff + cnt ≤ bs.length) (hrem : rem ≤ cnt) :
    (bwdState bs dstOff srcOff rem cnt).length = bs.length := by
  unfold bwdState; rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega)]

private theorem bwdState_self (bs : List (BitVec 8)) (dstOff srcOff cnt : Nat) :
    bwdState bs dstOff srcOff cnt cnt = bs := by
  unfold bwdState AtomSep.Pure.writeSlice AtomSep.Pure.readSlice; simp

private theorem bwdState_zero (bs : List (BitVec 8)) (dstOff srcOff cnt : Nat) :
    bwdState bs dstOff srcOff 0 cnt = listMove bs dstOff srcOff cnt := by
  unfold bwdState listMove; simp

private theorem bwdState_getElem_src {bs : List (BitVec 8)} {dstOff srcOff rem cnt : Nat}
    (hLt : srcOff < dstOff) (hd : dstOff + cnt ≤ bs.length) (hs : srcOff + cnt ≤ bs.length)
    (hpos : 0 < rem) (hle : rem ≤ cnt) :
    (bwdState bs dstOff srcOff rem cnt)[srcOff + (rem - 1)]'(by rw [bwdState_length hd hs hle]; omega) =
      bs[srcOff + (rem - 1)]'(by omega) := by
  rw [getElem_eq_getD, getElem_eq_getD]; unfold bwdState
  have hr : (AtomSep.Pure.readSlice bs (srcOff + rem) (cnt - rem)).length = cnt - rem :=
    AtomSep.Pure.readSlice_length (by omega)
  rw [getD_writeSlice _ _ _ _ _ (by rw [hr]; omega), hr, ite_eq_right (by omega)]

private theorem bwdState_set_pred {bs : List (BitVec 8)} {dstOff srcOff rem cnt : Nat}
    (hd : dstOff + cnt ≤ bs.length) (hs : srcOff + cnt ≤ bs.length)
    (hpos : 0 < rem) (hle : rem ≤ cnt) :
    (bwdState bs dstOff srcOff rem cnt).set (dstOff + (rem - 1)) (bs[srcOff + (rem - 1)]'(by omega)) =
      bwdState bs dstOff srcOff (rem - 1) cnt := by
  apply list_ext_getD
  · rw [List.length_set, bwdState_length hd hs hle, bwdState_length hd hs (by omega)]
  · intro j hj
    rw [List.length_set, bwdState_length hd hs hle] at hj
    rw [getD_set_eq _ _ _ _ (by rw [bwdState_length hd hs hle]; omega), getElem_eq_getD]
    unfold bwdState
    have hr1 : (AtomSep.Pure.readSlice bs (srcOff + rem) (cnt - rem)).length = cnt - rem :=
      AtomSep.Pure.readSlice_length (by omega)
    have hr2 : (AtomSep.Pure.readSlice bs (srcOff + (rem - 1)) (cnt - (rem - 1))).length = cnt - (rem - 1) :=
      AtomSep.Pure.readSlice_length (by omega)
    rw [getD_writeSlice _ _ _ _ _ (by rw [hr1]; omega), getD_writeSlice _ _ _ _ _ (by rw [hr2]; omega), hr1, hr2]
    by_cases hEq : j = dstOff + (rem - 1)
    · subst hEq; simp only [↓reduceIte, show dstOff + (rem - 1) ≤ dstOff + (rem - 1) ∧
          dstOff + (rem - 1) < dstOff + (rem - 1) + (cnt - (rem - 1)) by omega, and_self]
      rw [getD_readSlice _ _ _ _ _ (by omega)]; congr 1; omega
    · simp only [hEq, ↓reduceIte]
      by_cases h1 : dstOff + rem ≤ j ∧ j < dstOff + rem + (cnt - rem)
      · rw [ite_eq_left h1, ite_eq_left (by omega), getD_readSlice _ _ _ _ _ (by omega), getD_readSlice _ _ _ _ _ (by omega)]
        congr 1; omega
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

private theorem bv64_and3_toNat (x : BitVec 64) : (x &&& 3#64).toNat = x.toNat % 4 := by
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (3 : Nat) % 2 ^ 64 = 3 from rfl, show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv32_and3_toNat (x : BitVec 64) : ((x.truncate 32 &&& 3#32).zeroExtend 64).toNat = x.toNat % 4 := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.truncate, BitVec.toNat_ofNat]
  rw [show (3 : Nat) % 2 ^ 32 = 3 from rfl, show (3 : Nat) = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : x.toNat % 4 < 2 ^ 64)]

private theorem bv64_and_not3_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffffc#64).toNat = 4 * (x.toNat / 4) := by
  have hEq : x &&& 0xfffffffffffffffc#64 = BitVec.ofNat 64 (4 * (x.toNat / 4)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
    match i with
    | 0 =>
      rw [show (0xfffffffffffffffc#64).getLsbD 0 = false from rfl, Bool.and_false, BitVec.getLsbD_ofNat]
      simp [Nat.testBit_zero]; omega
    | 1 =>
      rw [show (0xfffffffffffffffc#64).getLsbD 1 = false from rfl, Bool.and_false, BitVec.getLsbD_ofNat]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    | i' + 2 =>
      have h3 : (3#64).getLsbD (i' + 2) = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt : 3 < 2 ^ (i' + 2) := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i' + 2); omega
        rw [show (3 : Nat) % 2 ^ 64 = 3 from rfl, Nat.div_eq_of_lt hlt]; rfl
      have h1 : (0xfffffffffffffffc#64).getLsbD (i' + 2) = true := by
        rw [show (0xfffffffffffffffc#64 : BitVec 64) = ~~~(3#64) from rfl, BitVec.getLsbD_not, h3]; simp [hi]
      rw [h1, Bool.and_true, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
      have hpow : 2 ^ (i' + 2) = 4 * 2 ^ i' := by rw [Nat.pow_add, Nat.mul_comm]
      have htb : (4 * (x.toNat / 4)).testBit (i' + 2) = x.toNat.testBit (i' + 2) := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow]
        rw [Nat.mul_div_mul_left _ _ (by decide : 0 < 4), Nat.div_div_eq_div_mul]
      rw [htb]; rfl
  rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem bv64_ule_of_add {buf : BitVec 64} {a b n : Nat}
    (ha : a < n) (hb : b < n) (hwrap : buf.toNat + n ≤ 2 ^ 64) :
    (buf + BitVec.ofNat 64 a).ule (buf + BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : buf.toNat + a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : buf.toNat + b < 2 ^ 64)]
  by_cases h : a ≤ b <;> simp [h] <;> omega

private theorem bv64_sub_ofNat {x : BitVec 64} {k : Nat} (hk : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
  have := x.isLt; rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega

private theorem bv64_add_ofNat_lt {x : BitVec 64} {k : Nat} (h : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem bv8_zext64_trunc8 (b : BitVec 8) :
    ((b.zeroExtend 32).zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv64_addr_fwd0 (buf i : BitVec 64) (off : Nat) :
    buf + BitVec.ofNat 64 off + i = buf + BitVec.ofNat 64 (off + i.toNat) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_addr_fwd (buf i : BitVec 64) (off k : Nat) :
    buf + BitVec.ofNat 64 off + i + BitVec.ofNat 64 k =
      buf + BitVec.ofNat 64 (off + (i.toNat + k)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_addr_fwd_tail (buf i : BitVec 64) (off base : Nat) :
    buf + BitVec.ofNat 64 (off + base) + i = buf + BitVec.ofNat 64 (off + (base + i.toNat)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_addr_bwd (buf rcx : BitVec 64) (off k : Nat) (hk : k ≤ rcx.toNat) :
    buf + BitVec.ofNat 64 off + rcx + BitVec.ofNat 64 (2 ^ 64 - k) =
      buf + BitVec.ofNat 64 (off + (rcx.toNat - k)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  have := rcx.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

local macro "step_fwd_byte" "(" A:ident "," buf:ident "," bs:ident "," dstOff:ident "," srcOff:ident ","
    idx:term "," hLe:term "," hSrcAddr:term "," hDstAddr:term ")" : tactic =>
  `(tactic| (
    prog_steps
    refine X86.Entails.trans (by sep_perm : X86.ptsTo $buf .full (fwdState $bs $dstOff $srcOff $idx) ⊢
      (X86.ptsTo $buf .full (fwdState $bs $dstOff $srcOff $idx) ∗ X86.emp)) ?_
    refine wpOps_load_slice_u8_erased (A := $A) (base := $buf) (dq := .full)
      (bs := fwdState $bs $dstOff $srcOff $idx) (off := $srcOff + $idx) (F := X86.emp)
      (by simp only [envGet, Val.as64, Val.asInt]; norm_l2; exact $hSrcAddr)
      (by rw [fwdState_length (by omega) (by omega)]; omega) ?_
    rw [fwdState_getElem_src $hLe (by omega) (by omega)]
    prog_steps
    refine wpOps_store_slice_u8_erased (A := $A) (base := $buf)
      (bs := fwdState $bs $dstOff $srcOff $idx) (off := $dstOff + $idx) (b := $bs[$srcOff + $idx]'(by omega))
      (F := X86.emp) (by simp only [envGet, Val.as64, Val.asInt]; norm_l2; exact $hDstAddr)
      (by simp only [envGet, Val.encodeLE, Val.asInt]; norm_l2; try exact congrArg List.singleton (bv8_zext64_trunc8 _))
      (by rw [fwdState_length (by omega) (by omega)]; omega) ?_
    rw [fwdState_set_succ (by omega) (by omega)]
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_))

local macro "step_bwd_byte" "(" A:ident "," buf:ident "," bs:ident "," dstOff:ident "," srcOff:ident ","
    rem:term "," cntN:term "," hLt:term "," hHd:term "," hHs:term "," hPos:term "," hLe:term ","
    hSrcAddr:term "," hDstAddr:term ")" : tactic =>
  `(tactic| (
    prog_steps
    refine X86.Entails.trans (by sep_perm : X86.ptsTo $buf .full (bwdState $bs $dstOff $srcOff $rem $cntN) ⊢
      (X86.ptsTo $buf .full (bwdState $bs $dstOff $srcOff $rem $cntN) ∗ X86.emp)) ?_
    refine wpOps_load_slice_u8_erased (A := $A) (base := $buf) (dq := .full)
      (bs := bwdState $bs $dstOff $srcOff $rem $cntN) (off := $srcOff + ($rem - 1)) (F := X86.emp)
      (by simp only [envGet, Val.as64, Val.asInt]; norm_l2; exact $hSrcAddr)
      (by rw [bwdState_length $hHd $hHs $hLe]; omega) ?_
    rw [bwdState_getElem_src $hLt $hHd $hHs $hPos $hLe]
    prog_steps
    refine wpOps_store_slice_u8_erased (A := $A) (base := $buf)
      (bs := bwdState $bs $dstOff $srcOff $rem $cntN) (off := $dstOff + ($rem - 1))
      (b := $bs[$srcOff + ($rem - 1)]'(by omega)) (F := X86.emp)
      (by simp only [envGet, Val.as64, Val.asInt]; norm_l2; exact $hDstAddr)
      (by simp only [envGet, Val.encodeLE, Val.asInt]; norm_l2; try exact congrArg List.singleton (bv8_zext64_trunc8 _))
      (by rw [bwdState_length $hHd $hHs $hLe]; omega) ?_
    rw [bwdState_set_pred $hHd $hHs $hPos $hLe]
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_))

public section

set_option maxRecDepth 2000 in
theorem memmove_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (buf : BitVec 64) (bs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded memmoveAtom pl) (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr memmoveAtom.id) ctx (memmoveFnSpec buf bs dstOff srcOff tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr memmoveAtom.id, calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False, ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => 0, tls := tls }
  let P : MidProg := MidProg.empty.add 0 memmoveCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_sysv6Cc
      (fun _ _ _ _ => memmoveLowerCert (calleeStack := env.stackOf) (X86AtomEnvOk.leaf hCode rfl rfl hNoExt))
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [memmoveSpec]; split
  · rename_i dst src cnt a3 a4 a5
    refine X86.pure_sepConj_elim_left fun ⟨hdst, hsrc, hdb, hsb, hwrap⟩ => ?_
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    let A := progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    let Post : List Val → X86.SepProp :=
      fun rets => ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo buf .full (listMove bs dstOff srcOff cnt.toNat)
    have hCntLt : cnt.toNat < 2 ^ 64 := cnt.isLt
    have hDone17 : X86.ptsTo buf .full (listMove bs dstOff srcOff cnt.toNat) ⊢
        wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
          (fun o _ => runCfg.onExit o) 17 [.int .w64 dst] := by
      prog_steps; norm_l2; exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl
    have hZeroDone : cnt = 0#64 → X86.ptsTo buf .full bs ⊢
        wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
          (fun o _ => runCfg.onExit o) 17 [.int .w64 dst] := by
      intro hc0; subst hc0
      rw [show listMove bs dstOff srcOff (0#64).toNat = bs from fwdState_zero bs dstOff srcOff] at hDone17
      exact hDone17
    prog_steps; split
    · rename_i hUle
      prog_steps; norm_l2; split
      · rename_i hc0
        exact hZeroDone (by simpa [BitVec.and_self] using hc0)
      · rename_i hcNz
        have hCntPos : 0 < cnt.toNat := Nat.pos_of_ne_zero fun h0 =>
          hcNz (by simp [BitVec.and_self, show cnt = 0#64 from BitVec.eq_of_toNat_eq (by simpa using h0)])
        have hLe : dstOff ≤ srcOff := by
          have h := bv64_ule_of_add (buf := buf) (a := dstOff) (b := srcOff) (n := bs.length)
            (by omega) (by omega) hwrap
          rw [← hdst, ← hsrc, hUle] at h; exact of_decide_eq_true h.symm
        have hFwdTailLoop : ∀ (rem : Nat) (baseOff : Nat) (i : BitVec 64) (rcx : BitVec 64),
            baseOff + rcx.toNat = cnt.toNat → i.toNat + rem = rcx.toNat → 0 < rem →
            X86.ptsTo buf .full (fwdState bs dstOff srcOff (baseOff + i.toNat)) ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                (fun o _ => runCfg.onExit o) 16
                [.int .w64 dst, .int .w64 rcx, .int .w64 (buf + BitVec.ofNat 64 (dstOff + baseOff)),
                 .int .w64 (buf + BitVec.ofNat 64 (srcOff + baseOff)), .int .w64 i] := by
          intro rem; induction rem with
          | zero => intro _ _ _ _ _ h; omega
          | succ rem' ih =>
            intro baseOff i rcx hBase hRem _
            have hAdd1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add_ofNat_lt (by omega)
            step_fwd_byte (A, buf, bs, dstOff, srcOff, baseOff + i.toNat, hLe,
              bv64_addr_fwd_tail buf i srcOff baseOff,
              bv64_addr_fwd_tail buf i dstOff baseOff)
            prog_steps; split
            · rename_i hNe
              cases rem' with
              | zero =>
                exfalso; have hEq : i + 1#64 = rcx := BitVec.eq_of_toNat_eq (by rw [hAdd1]; omega)
                simp [evalCmpPred, L2.cmpPredInvert, hEq] at hNe
              | succ rem'' =>
                rw [show baseOff + i.toNat + 1 = baseOff + (i + 1#64).toNat by rw [hAdd1]; omega]
                exact ih baseOff (i + 1#64) rcx hBase (by rw [hAdd1]; omega) (by omega)
            · rename_i hEq
              have hEq' : rcx = i + 1#64 := by
                simp only [evalCmpPred, L2.cmpPredInvert, bne_iff_ne, ne_eq] at hEq
                exact Decidable.of_not_not hEq
              have hDoneIdx : baseOff + i.toNat + 1 = cnt.toNat := by
                have := congrArg BitVec.toNat hEq'; rw [hAdd1] at this; omega
              rw [hDoneIdx]; exact hDone17
        have hFwdTail : ∀ (baseOff : BitVec 64) (rcx : BitVec 64),
            baseOff.toNat + rcx.toNat = cnt.toNat → 0 < rcx.toNat →
            X86.ptsTo buf .full (fwdState bs dstOff srcOff baseOff.toNat) ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                (fun o _ => runCfg.onExit o) 15
                [.int .w64 dst, .int .w64 rcx, .int .w64 src, .int .w64 baseOff] := by
          intro baseOff rcx hSum hPos
          prog_steps_block; norm_l2
          have h1 : dst + baseOff = buf + BitVec.ofNat 64 (dstOff + baseOff.toNat) := by
            rw [hdst, BitVec.add_assoc]; congr 1; simp [BitVec.ofNat_add]
          have h2 : src + baseOff = buf + BitVec.ofNat 64 (srcOff + baseOff.toNat) := by
            rw [hsrc, BitVec.add_assoc]; congr 1; simp [BitVec.ofNat_add]
          rw [h1, h2]
          simpa using hFwdTailLoop rcx.toNat baseOff.toNat 0#64 rcx hSum (by simp) hPos
        have hFwd4Step : ∀ (i rcx rdx : BitVec 64),
            rcx.toNat = cnt.toNat % 4 → rdx.toNat = 4 * (cnt.toNat / 4) → i.toNat + 4 ≤ rdx.toNat →
            ((i + 4#64 ≠ rdx → X86.ptsTo buf .full (fwdState bs dstOff srcOff (i.toNat + 4)) ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                (fun o _ => runCfg.onExit o) 13
                [.int .w64 dst, .int .w64 rcx, .int .w64 rdx, .int .w64 src, .int .w64 (i + 4#64)]) ∧
             (i + 4#64 = rdx → X86.ptsTo buf .full (fwdState bs dstOff srcOff (i.toNat + 4)) ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                (fun o _ => runCfg.onExit o) 14
                [.int .w64 dst, .int .w64 rcx, .int .w64 src, .int .w64 (i + 4#64)])) →
            X86.ptsTo buf .full (fwdState bs dstOff srcOff i.toNat) ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                (fun o _ => runCfg.onExit o) 13
                [.int .w64 dst, .int .w64 rcx, .int .w64 rdx, .int .w64 src, .int .w64 i] := by
          intro i rcx rdx hRcx hRdx hLe4 ⟨hCont, hExit⟩
          step_fwd_byte (A, buf, bs, dstOff, srcOff, i.toNat, hLe,
            by rw [hsrc]; exact bv64_addr_fwd0 buf i srcOff,
            by rw [hdst]; exact bv64_addr_fwd0 buf i dstOff)
          step_fwd_byte (A, buf, bs, dstOff, srcOff, i.toNat + 1, hLe,
            by rw [hsrc]; exact bv64_addr_fwd buf i srcOff 1,
            by rw [hdst]; exact bv64_addr_fwd buf i dstOff 1)
          step_fwd_byte (A, buf, bs, dstOff, srcOff, i.toNat + 2, hLe,
            by rw [hsrc]; exact bv64_addr_fwd buf i srcOff 2,
            by rw [hdst]; exact bv64_addr_fwd buf i dstOff 2)
          step_fwd_byte (A, buf, bs, dstOff, srcOff, i.toNat + 3, hLe,
            by rw [hsrc]; exact bv64_addr_fwd buf i srcOff 3,
            by rw [hdst]; exact bv64_addr_fwd buf i dstOff 3)
          prog_steps; split
          · rename_i hNe
            have hNe' : i + 4#64 ≠ rdx := by
              intro h; simp [evalCmpPred, L2.cmpPredInvert, h] at hNe
            exact hCont hNe'
          · rename_i hEq
            have hEq' : i + 4#64 = rdx := by
              simp only [evalCmpPred, L2.cmpPredInvert, bne_iff_ne, ne_eq] at hEq
              exact (Decidable.of_not_not hEq).symm
            exact hExit hEq'
        have hFwd4Loop : ∀ (k : Nat) (i rcx rdx : BitVec 64),
            rcx.toNat = cnt.toNat % 4 → rdx.toNat = 4 * (cnt.toNat / 4) →
            i.toNat + 4 * (k + 1) = rdx.toNat →
            X86.ptsTo buf .full (fwdState bs dstOff srcOff i.toNat) ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                (fun o _ => runCfg.onExit o) 13
                [.int .w64 dst, .int .w64 rcx, .int .w64 rdx, .int .w64 src, .int .w64 i] := by
          intro k; induction k with
          | zero =>
            intro i rcx rdx hRcx hRdx hIdx
            have hAdd4 : (i + 4#64).toNat = i.toNat + 4 := bv64_add_ofNat_lt (by omega)
            refine hFwd4Step i rcx rdx hRcx hRdx (by omega) ⟨fun hNe => ?_, fun _ => ?_⟩
            · exfalso; exact hNe (BitVec.eq_of_toNat_eq (by rw [hAdd4]; omega))
            · prog_steps; norm_l2; split
              · rename_i hRcx0
                have hMod0 : rcx.toNat = 0 := by
                  have h0 : rcx = 0#64 := by simpa [BitVec.and_self] using hRcx0
                  rw [h0]; rfl
                rw [show i.toNat + 4 = cnt.toNat by omega]; exact hDone17
              · rename_i hRcxNz
                have hRcxPos : 0 < rcx.toNat := Nat.pos_of_ne_zero fun h0 =>
                  hRcxNz (by simp [BitVec.and_self, show rcx = 0#64 from BitVec.eq_of_toNat_eq (by simpa using h0)])
                rw [← hAdd4]; exact hFwdTail (i + 4#64) rcx (by rw [hAdd4]; omega) hRcxPos
          | succ k' ih =>
            intro i rcx rdx hRcx hRdx hIdx
            have hAdd4 : (i + 4#64).toNat = i.toNat + 4 := bv64_add_ofNat_lt (by omega)
            refine hFwd4Step i rcx rdx hRcx hRdx (by omega) ⟨fun _ => ?_, fun hEq => ?_⟩
            · rw [← hAdd4]; exact ih (i + 4#64) rcx rdx hRcx hRdx (by rw [hAdd4]; omega)
            · exfalso; have := congrArg BitVec.toNat hEq; rw [hAdd4] at this; omega
        prog_steps; split
        · rename_i hGe4
          have hGe4' : 4 ≤ cnt.toNat := by
            simp only [evalCmpPred, L2.cmpPredInvert, BitVec.ule, decide_eq_true_eq] at hGe4
            exact hGe4
          prog_steps_block; norm_l2
          refine X86.Entails.trans (X86.Entails.of_eq
            (show X86.ptsTo buf .full bs = X86.ptsTo buf .full (fwdState bs dstOff srcOff (0#64).toNat) by
              simp [fwdState_zero])) ?_
          exact hFwd4Loop (cnt.toNat / 4 - 1) 0#64 ((cnt.truncate 32 &&& 3#32).zeroExtend 64)
            (cnt &&& 0xfffffffffffffffc#64) (bv32_and3_toNat cnt) (bv64_and_not3_toNat cnt)
            (by rw [bv64_and_not3_toNat]; simp; omega)
        · rename_i hLt4
          have hLt4' : cnt.toNat < 4 := by
            simp only [evalCmpPred, L2.cmpPredInvert, BitVec.ule, decide_eq_true_eq, Nat.not_le] at hLt4
            exact hLt4
          prog_steps_block; norm_l2
          refine X86.Entails.trans (X86.Entails.of_eq
            (show X86.ptsTo buf .full bs = X86.ptsTo buf .full (fwdState bs dstOff srcOff (0#64).toNat) by
              simp [fwdState_zero])) ?_
          exact hFwdTail 0#64 ((cnt.truncate 32 &&& 3#32).zeroExtend 64)
            (by rw [bv32_and3_toNat]; simp; omega) (by rw [bv32_and3_toNat]; omega)
    · rename_i hGt
      prog_steps; norm_l2; split
      · rename_i hc0
        exact hZeroDone (by simpa [BitVec.and_self] using hc0)
      · rename_i hcNz
        have hCntPos : 0 < cnt.toNat := Nat.pos_of_ne_zero fun h0 =>
          hcNz (by simp [BitVec.and_self, show cnt = 0#64 from BitVec.eq_of_toNat_eq (by simpa using h0)])
        have hLt : srcOff < dstOff := by
          have h := bv64_ule_of_add (buf := buf) (a := dstOff) (b := srcOff) (n := bs.length)
            (by omega) (by omega) hwrap
          rw [← hdst, ← hsrc] at h
          have hF : decide (dstOff ≤ srcOff) = false := by cases hB : decide (dstOff ≤ srcOff) <;> simp_all
          have := of_decide_eq_false hF; omega
        have hBwd4Step : ∀ (rcx : BitVec 64), 4 ≤ rcx.toNat → rcx.toNat ≤ cnt.toNat →
            ((rcx + 0xfffffffffffffffc#64 ≠ 0#64 →
              X86.ptsTo buf .full (bwdState bs dstOff srcOff (rcx.toNat - 4) cnt.toNat) ⊢
                wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                  (fun o _ => runCfg.onExit o) 7
                  [.int .w64 dst, .int .w64 (rcx + 0xfffffffffffffffc#64),
                   .int .w64 (rcx + 0xfffffffffffffffc#64), .int .w64 src]) ∧
             (rcx + 0xfffffffffffffffc#64 = 0#64 →
              X86.ptsTo buf .full (bwdState bs dstOff srcOff (rcx.toNat - 4) cnt.toNat) ⊢
                wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                  (fun o _ => runCfg.onExit o) 17 [.int .w64 dst])) →
            X86.ptsTo buf .full (bwdState bs dstOff srcOff rcx.toNat cnt.toNat) ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                (fun o _ => runCfg.onExit o) 7
                [.int .w64 dst, .int .w64 rcx, .int .w64 rcx, .int .w64 src] := by
          intro rcx hGe4 hLeCnt ⟨hCont, hExit⟩
          step_bwd_byte (A, buf, bs, dstOff, srcOff, rcx.toNat, cnt.toNat, hLt, hdb, hsb, by omega, hLeCnt,
            by rw [hsrc]; exact bv64_addr_bwd buf rcx srcOff 1 (by omega),
            by rw [hdst]; exact bv64_addr_bwd buf rcx dstOff 1 (by omega))
          step_bwd_byte (A, buf, bs, dstOff, srcOff, rcx.toNat - 1, cnt.toNat, hLt, hdb, hsb, by omega, by omega,
            by rw [hsrc, show rcx.toNat - 1 - 1 = rcx.toNat - 2 by omega]; exact bv64_addr_bwd buf rcx srcOff 2 (by omega),
            by rw [hdst, show rcx.toNat - 1 - 1 = rcx.toNat - 2 by omega]; exact bv64_addr_bwd buf rcx dstOff 2 (by omega))
          step_bwd_byte (A, buf, bs, dstOff, srcOff, rcx.toNat - 2, cnt.toNat, hLt, hdb, hsb, by omega, by omega,
            by rw [hsrc, show rcx.toNat - 2 - 1 = rcx.toNat - 3 by omega]; exact bv64_addr_bwd buf rcx srcOff 3 (by omega),
            by rw [hdst, show rcx.toNat - 2 - 1 = rcx.toNat - 3 by omega]; exact bv64_addr_bwd buf rcx dstOff 3 (by omega))
          step_bwd_byte (A, buf, bs, dstOff, srcOff, rcx.toNat - 3, cnt.toNat, hLt, hdb, hsb, by omega, by omega,
            by rw [hsrc, show rcx.toNat - 3 - 1 = rcx.toNat - 4 by omega]; exact bv64_addr_bwd buf rcx srcOff 4 (by omega),
            by rw [hdst, show rcx.toNat - 3 - 1 = rcx.toNat - 4 by omega]; exact bv64_addr_bwd buf rcx dstOff 4 (by omega))
          prog_steps; split
          · rename_i hNe
            rw [show rcx.toNat - 3 - 1 = rcx.toNat - 4 by omega]
            exact hCont (fun h0 => by simp [evalCmpPred, L2.cmpPredInvert, h0] at hNe)
          · rename_i hEq
            have h0 : rcx + 0xfffffffffffffffc#64 = 0#64 := by
              simp only [evalCmpPred, L2.cmpPredInvert, bne_iff_ne, ne_eq] at hEq
              exact Decidable.of_not_not hEq
            rw [show rcx.toNat - 3 - 1 = rcx.toNat - 4 by omega]
            prog_steps_block; exact hExit h0
        have hBwd4Loop : ∀ (k : Nat) (rcx : BitVec 64),
            rcx.toNat = 4 * (k + 1) → rcx.toNat ≤ cnt.toNat →
            X86.ptsTo buf .full (bwdState bs dstOff srcOff rcx.toNat cnt.toNat) ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                (fun o _ => runCfg.onExit o) 7
                [.int .w64 dst, .int .w64 rcx, .int .w64 rcx, .int .w64 src] := by
          intro k; induction k with
          | zero =>
            intro rcx hRcx hLeCnt
            have hSub4 : (rcx + 0xfffffffffffffffc#64).toNat = 0 := by
              have hEq : rcx + 0xfffffffffffffffc#64 = rcx - 4#64 := by bv_omega
              rw [hEq, bv64_sub_ofNat (by omega)]; omega
            refine hBwd4Step rcx (by omega) hLeCnt ⟨fun hNe => ?_, fun _ => ?_⟩
            · exfalso; exact hNe (BitVec.eq_of_toNat_eq hSub4)
            · rw [show rcx.toNat - 4 = 0 by omega, bwdState_zero]; exact hDone17
          | succ k' ih =>
            intro rcx hRcx hLeCnt
            have hSub4 : (rcx + 0xfffffffffffffffc#64).toNat = rcx.toNat - 4 := by
              have hEq : rcx + 0xfffffffffffffffc#64 = rcx - 4#64 := by bv_omega
              rw [hEq, bv64_sub_ofNat (by omega)]
            refine hBwd4Step rcx (by omega) hLeCnt ⟨fun _ => ?_, fun h0 => ?_⟩
            · rw [← hSub4]; exact ih (rcx + 0xfffffffffffffffc#64) (by rw [hSub4]; omega) (by rw [hSub4]; omega)
            · exfalso; have hNat := congrArg BitVec.toNat h0; rw [hSub4] at hNat; simp only [BitVec.toNat_ofNat] at hNat; omega
        have hBwdAfterHead : ∀ (rcx : BitVec 64), rcx.toNat = 4 * (cnt.toNat / 4) →
            X86.ptsTo buf .full (bwdState bs dstOff srcOff rcx.toNat cnt.toNat) ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                (fun o _ => runCfg.onExit o) 5 [.int .w64 dst, .int .w64 rcx, .int .w64 cnt, .int .w64 src] := by
          intro rcx hRcx
          prog_steps; split
          · rename_i hLt4
            have hLt4' : cnt.toNat < 4 := by
              simp only [BitVec.ult, decide_eq_true_eq] at hLt4; exact hLt4
            rw [show rcx.toNat = 0 by omega, bwdState_zero]; exact hDone17
          · rename_i hGe4
            have hGe4' : 4 ≤ cnt.toNat := by
              simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt] at hGe4; exact hGe4
            prog_steps_block
            exact hBwd4Loop (cnt.toNat / 4 - 1) rcx (by omega) (by omega)
        have hBwdHeadLoop : ∀ (rem : Nat) (rcx rdi : BitVec 64),
            rdi.toNat = rem → 0 < rem → rcx.toNat = 4 * (cnt.toNat / 4) + rem → rcx.toNat ≤ cnt.toNat →
            X86.ptsTo buf .full (bwdState bs dstOff srcOff rcx.toNat cnt.toNat) ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg memmoveCert.toMidFn.fn ab Post Post
                (fun o _ => runCfg.onExit o) 4
                [.int .w64 dst, .int .w64 rcx, .int .w64 cnt, .int .w64 src, .int .w64 rdi] := by
          intro rem; induction rem with
          | zero => intro _ _ _ h; omega
          | succ rem' ih =>
            intro rcx rdi hRdi _ hRcx hLeCnt
            have hRcxSub : (rcx - 1#64).toNat = rcx.toNat - 1 := bv64_sub_ofNat (by omega)
            have hRdiSub : (rdi - 1#64).toNat = rem' := by rw [bv64_sub_ofNat (by omega)]; omega
            step_bwd_byte (A, buf, bs, dstOff, srcOff, rcx.toNat, cnt.toNat, hLt, hdb, hsb, by omega, hLeCnt,
              by rw [hsrc]; exact bv64_addr_bwd buf rcx srcOff 1 (by omega),
              by rw [hdst]; exact bv64_addr_bwd buf rcx dstOff 1 (by omega))
            prog_steps; split
            · rename_i hNe
              cases rem' with
              | zero =>
                exfalso; have h1 : rdi = 1#64 := BitVec.eq_of_toNat_eq (by simpa using hRdi)
                simp [evalCmpPred, L2.cmpPredInvert, h1] at hNe
              | succ rem'' =>
                rw [show rcx.toNat - 1 = (rcx - 1#64).toNat by rw [hRcxSub]]
                exact ih (rcx - 1#64) (rdi - 1#64) hRdiSub (by omega) (by rw [hRcxSub]; omega) (by rw [hRcxSub]; omega)
            · rename_i hEq
              have h1 : rdi = 1#64 := by
                simp only [evalCmpPred, L2.cmpPredInvert, bne_iff_ne, ne_eq] at hEq
                exact Decidable.of_not_not hEq
              have hRem0 : rem' = 0 := by
                have hNat := congrArg BitVec.toNat h1; rw [hRdi] at hNat; simp only [BitVec.toNat_ofNat] at hNat; omega
              rw [show rcx.toNat - 1 = (rcx - 1#64).toNat by rw [hRcxSub]]
              exact hBwdAfterHead (rcx - 1#64) (by rw [hRcxSub]; omega)
        prog_steps; split
        · rename_i hMod0
          have hMod0' : cnt.toNat % 4 = 0 := by
            have h0 : cnt &&& 3#64 = 0#64 := by simpa using hMod0
            have := congrArg BitVec.toNat h0; rw [bv64_and3_toNat] at this; exact this
          refine X86.Entails.trans (X86.Entails.of_eq
            (show X86.ptsTo buf .full bs = X86.ptsTo buf .full (bwdState bs dstOff srcOff cnt.toNat cnt.toNat) by
              rw [bwdState_self])) ?_
          exact hBwdAfterHead cnt (by omega)
        · rename_i hModNz
          have hModPos : 0 < cnt.toNat % 4 := Nat.pos_of_ne_zero fun h0 =>
            hModNz (by simp [show cnt &&& 3#64 = 0#64 from BitVec.eq_of_toNat_eq (by rw [bv64_and3_toNat]; simpa using h0)])
          prog_steps_block
          refine X86.Entails.trans (X86.Entails.of_eq
            (show X86.ptsTo buf .full bs = X86.ptsTo buf .full (bwdState bs dstOff srcOff cnt.toNat cnt.toNat) by
              rw [bwdState_self])) ?_
          exact hBwdHeadLoop (cnt.toNat % 4) cnt (cnt &&& 3#64) (bv64_and3_toNat cnt) hModPos (by omega) (Nat.le_refl _)
  · exact X86.pure_elim False.elim

end

end CaseStudies.Ryu.X86
