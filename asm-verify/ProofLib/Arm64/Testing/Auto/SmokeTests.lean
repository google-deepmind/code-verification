/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.Auto

/-!
# Smoke Tests for `ProofLibCoreAuto` & `ProofLibArm64Auto`

Exercises all core solver, Diaframe separation-logic, and native-IPM V5 primitives with zero extra
axioms (strictly `[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.Auto

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5

/-! ## 1. Pillar 2: `bv_nat`, `v5_bv_solve`, `byte_slice_solve`, `auto_pure` -/

example (endPos : Nat) :
    BitVec.ofNat 64 (endPos + 1) - 1#64 = BitVec.ofNat 64 endPos := by
  bv_nat

example (bufPos : Nat) (h : 0 < bufPos) :
    BitVec.ofNat 64 bufPos - 1#64 = BitVec.ofNat 64 (bufPos - 1) := by
  bv_nat

example (remNext : Nat) (h : remNext + 1 < 2 ^ 32) :
    BitVec.zeroExtend 64 ((BitVec.ofNat 64 (remNext + 1)).truncate 32 - 1#32) =
      BitVec.ofNat 64 remNext := by
  bv_nat

example (remNext : Nat) (h : remNext + 1 < 2 ^ 32)
    (hbr : ((BitVec.ofNat 64 (remNext + 1)).truncate 32 - 1#32 != 0#32) = false) :
    remNext = 0 := by
  bv_nat

example (keyLen : BitVec 64) (key : List (BitVec 8))
    (hk : keyLen.toNat = key.length) (hb : key.length + 58 < 2 ^ 64) :
    evalOvfPred .addU .w64 keyLen 58#64 = false := by
  bv_nat

example (p : BitVec 64) : p + 18446744073709551615#64 = p - 1#64 := by
  bv_nat

example (cur keyLen : BitVec 64) (key : List (BitVec 8)) (hk : keyLen.toNat = key.length) :
    cur + 8#64 + 8#64 + 40#64 + BitVec.ofNat 64 key.length = (cur + 56#64) + keyLen := by
  bv_nat

example (cur : BitVec 64) (n : Nat)
    (hb : cur ≠ 0#64 ∧ True ∧ True ∧ cur.toNat + (56 + n + 1) ≤ 2 ^ 48) :
    (cur + 56#64).toNat + n ≤ 2 ^ 48 := by
  bv_nat

example (ret : BitVec 64)
    (h : ((BitVec.zeroExtend 64 (BitVec.truncate 32 ret) &&& 1#64) != 0#64) = true) :
    ((ret &&& 1#64) != 0#64) = true := by
  bv_nat

example (dst src : BitVec 32) :
    bvInsertBits 18 3 dst src = (dst &&& 0xffe3ffff#32) ||| ((src &&& 0x7#32) <<< 18#32) := by
  v5_bv_solve

example (v : BitVec 64) (k : Nat) (hk : v.toNat = k) :
    Val.encodeLE .w64 (.int .w64 v) = AsmCore.leBytes64 (BitVec.ofNat 64 k) := by
  byte_slice_solve

example (bs : List (BitVec 8)) (off len : Nat) :
    bs.take off ++ (AtomSep.Pure.readSlice bs off len ++ bs.drop (off + len)) = bs := by
  byte_slice_solve

example (x : BitVec 64) (h : x.toNat < 10) :
    (if (x.ult 20#64) = true then 1 else 2) = 1 := by
  auto_pure

/-! ## 2. Pillar 1: Diaframe SL (`sl_auto`, carving, coalescing, reclaim, `∃ₛ`, structs, wands) -/

/-- 32-byte alloca split in 1 line. -/
example (a : BitVec 64) :
    ptsToUninit a 32 ⊢
      ptsToUninit a 4 ∗ ptsToUninit (a + 4#64) 4 ∗ ptsToUninit (a + 8#64) 8 ∗
      ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 4 ∗
      ptsToUninit (a + 28#64) 1 ∗ ptsToUninit (a + 29#64) 3 := by
  sl_auto!

/-- Mixed `ptsToU*` + `ptsToUninit` teardown & coalesce into `ptsToUninit a 32` under `|==>`. -/
example (a : BitVec 64) (v0 : BitVec 32) (v1 v2 : BitVec 64) (b : BitVec 8) :
    (ptsToU32 a .full v0 ∗ ptsToUninit (a + 4#64) 4 ∗ ptsToU64 (a + 8#64) .full v1 ∗
     ptsTo (a + 16#64) .full (Val.encodeLE .w64 (.int .w64 v2)) ∗
     ptsToUninit (a + 24#64) 4 ∗ ptsToU8 (a + 28#64) .full b ∗ ptsToUninit (a + 29#64) 3) ⊢
      |==> ptsToUninit a 32 := by
  sl_auto!

/-- Symbolic `ptsToUninit` carving (56 + key.length + 1) + affine offsets. -/
example (cur keyLen : BitVec 64) (key : List (BitVec 8)) (hk : keyLen.toNat = key.length) :
    ptsToUninit cur (56 + key.length + 1) ⊢
      ptsToUninit (cur + 32#64) 8 ∗
      ptsToUninit (cur + 40#64) 8 ∗
      ptsToUninit (cur + 40#64 + 8#64) 8 ∗
      ptsToUninit (cur + 56#64) keyLen.toNat ∗
      ptsToUninit ((cur + 56#64) + keyLen) 1 ∗
      ptsToUninit cur 32 := by
  sl_auto!

/-- Symbolic `ptsTo` coalescing (`key` + `[0#8]` → `key ++ [0#8]`). -/
example (cur keyLen : BitVec 64) (key : List (BitVec 8)) (hk : keyLen.toNat = key.length) :
    (ptsTo (cur + 56#64) .full key ∗
     ptsTo ((cur + 56#64) + keyLen) .full (Val.encodeLE .w8 (.int .w8 (BitVec.truncate 8 0#64)))) ⊢
      ptsTo (cur + 56#64) .full (key ++ [0#8]) := by
  sl_auto!

/-- Two's-complement negative offset matching (`p + 0xffff... = p - 1#64`). -/
example (p : BitVec 64) (b : BitVec 8) :
    ptsToU8 (p - 1#64) .full b ⊢ ptsTo (p + 18446744073709551615#64) .full [b] := by
  sl_auto!

/-- Empty `ptsTo` from `emp` + non-consuming `.discarded` read-only slice. -/
example (emptyPtr base : BitVec 64) (bs : List (BitVec 8)) (h : 4 ≤ bs.length) :
    ptsTo base .discarded bs ⊢
      ptsTo emptyPtr .discarded [] ∗
      ptsTo (base + 1#64) .discarded ((bs.drop 1).take 2) ∗
      ptsTo base .discarded bs := by
  sl_auto!

/-- Nested struct predicates with `@[sl_unfold]`, `∃ₛ` auto-instantiation, and wand restoration. -/
@[local sl_unfold]
private def WidgetHead (p : BitVec 64) (a b : BitVec 64) : SepProp :=
  ⌜p ≠ 0#64⌝ ∗ ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b

@[local sl_unfold]
private def WidgetOwn (p : BitVec 64) (a b : BitVec 64) (tag : BitVec 32) : SepProp :=
  WidgetHead p a b ∗ ptsToU32 (p + 16#64) .full tag

example (p a b : BitVec 64) (tag : BitVec 32) :
    WidgetOwn p a b tag ⊢
      ∃ₛ x : BitVec 64, ∃ₛ y : BitVec 64,
        ⌜p ≠ 0#64⌝ ∗ ptsTo (p + 8#64) .full (leBytes64 y) ∗
        ptsToU64 p .full x ∗ ptsToU32 (p + 16#64) .full tag := by
  sl_auto!

/-- Wand restoration (`A ∗ (A -∗ B) ⊢ B`). -/
example (p : BitVec 64) (b : BitVec 8) (B : SepProp) :
    (ptsTo (p + 18446744073709551615#64) .full [b] ∗ (ptsToU8 (p - 1#64) .full b -∗ B)) ⊢ B := by
  sl_auto!

/-- Same-head argument congruence (`Block cur (k + 1)` vs `Block cur (1 + k)`). -/
example (Block : BitVec 64 → Nat → SepProp) (cur keyLen : BitVec 64) (n : Nat)
    (hk : keyLen.toNat = n) (hb : n + 57 < 2 ^ 64) :
    Block cur (keyLen + 57#64).toNat ⊢ Block cur (56 + n + 1) := by
  sl_auto!

/-- Partial framing + `sl_pack`. -/
example (p a b : BitVec 64) (tag : BitVec 32) (hp : p ≠ 0#64) :
    (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b) ∗
     ptsTo (p + 16#64) .full (leBytes32 tag)) ⊢
      ∃ₛ x : BitVec 64, WidgetOwn p x b tag := by
  sl_auto!

/-! ## 3. Native-IPM V5: `v5_steps` (load/store/uninit carve/struct open) & `v5_call!` -/

private def writeOutSpec (outPtr : BitVec 64) : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun x0 => ⌜x0 = outPtr⌝ ∗ ptsToUninit outPtr 8)
    (post := fun _ ret => ⌜ret = 0#64⌝ ∗ ptsToU64 outPtr .full 42#64)

/-- `v5_call!` reclaims an initialized `ptsToU64` out-param into `ptsToUninit` on `progArch`
    (no `ZeroCallSpec` wrapper needed!), carves from a 16-byte alloca, unpacks `ret`, and
    reclaims everything back to `ptsToUninit a 16` at the end! -/
example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (a : BitVec 64)
    (hP : P.fns 3 = none)
    (hCall : ext.calls 3 1 (V4CallSpec.ofCallSpecExact 1 1 1 (writeOutSpec (a + 8#64)))) :
    (ptsToUninit a 8 ∗ ptsToU64 (a + 8#64) .full 0#64) ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 3 1 [0]] [.int .w64 (a + 8#64)]
        (fun env' => |==> (⌜env' = [.int .w64 0#64, .int .w64 (a + 8#64)]⌝ ∗ ptsToUninit a 16)) := by
  v5_call! hCall => r
  have _hr : r = 0#64 := by assumption
  v5_steps
  sl_auto!

/-- `v5_steps` stores into `ptsToUninit cur 24` at `cur + 8#64` and `cur + 16#64` (normalizing
    `Val.encodeLE` to `leBytes64`), loads back, and packs `WidgetOwn`! -/
example {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (cur v0 v1 : BitVec 64) (tag : BitVec 32) (hcur : cur ≠ 0#64) :
    ptsToUninit cur 24 ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.store .w64 0 3, .store .w64 1 4, .store .w32 2 5, .load .w64 1]
        [.int .w64 cur, .int .w64 (cur + 8#64), .int .w64 (cur + 16#64),
         .int .w64 v0, .int .w64 v1, .int .w32 tag]
        (fun env' => ⌜env'.head? = some (.int .w64 v1)⌝ ∗ WidgetOwn cur v0 v1 tag ∗
          ptsToUninit (cur + 20#64) 4) := by
  v5_steps
  sl_auto!

/-- `v5_call!` normalizes `CallSpec.ofAbiSpec (.c 2 1 0 .sysv)` via `regsOfVals_gprs*` without
    leaving `CallSig.regsOfVals` in the unpacked postcondition, and `v5_steps` handles `Op.undef`. -/
@[local sl_call_unfold]
private def readOutAbiSpec (p outPtr : BitVec 64) (ok : Bool) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = p ∧ rb.x1 = outPtr⌝ ∗ ptsToUninit outPtr 8
  post := fun _ rb' =>
    if ok then ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ ptsToU64 outPtr .full 7#64
    else ⌜rb'.x0.truncate 32 = 1#32⌝ ∗ ptsToUninit outPtr 8

example {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} (p outPtr : BitVec 64) (ok : Bool)
    (hP : P.fns 4 = none)
    (hCall : ext.calls 4 1 (V4CallSpec.ofCallSpecExact 1 2 1
      (CallSpec.ofAbiSpec (.c 2 1 0 .sysv) (readOutAbiSpec p outPtr ok)))) :
    ptsToU64 outPtr .full 0#64 ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.undef .v128, .call 4 1 [1, 2]] [.int .w64 p, .int .w64 outPtr]
        (fun env' => |==> (⌜ok = true → (envGet env' 0).as64.truncate 32 = 0#32⌝ ∗
          ptsToUninit outPtr 8)) := by
  v5_steps
  v5_call! hCall => r
  cases ok with
  | true =>
    v5_steps
    have _hr : (r.truncate 32 == 0#32) = true := by simp [*]
    sl_auto!
  | false =>
    v5_steps
    have _hr : (r.truncate 32 == 1#32) = true := by simp [*]
    sl_auto!

end ProofLib.Arm64.Testing.Auto
