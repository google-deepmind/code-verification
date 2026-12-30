/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec

import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import VerifiedLibraries.RustStdX86.Generated.RustStdX86BuiltinsCerts

/-!
# Verified 128-bit `compiler_builtins` Leaves (`VerifiedLibraries.RustStdX86.Proofs.BuiltinsLeaves`)

Placement-generic ProofLib V5 proofs for the x86-64 128-bit `compiler_builtins` leaves:
- `__multi3(aLo, aHi, bLo, bHi)` (`multi3Atom`): exact 128-bit product `(aHi ++ aLo) * (bHi ++ bLo)`.
- `__muloti4(aLo, aHi, bLo, bHi, overflowPtr)` (`muloti4Atom`): exact 128-bit signed product
  and signed overflow flag (`BitVec.smulOverflow`) stored as a 32-bit word at `overflowPtr`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering VerifiedLibraries.RustStdX86.Generated.RustStdX86BuiltinsCerts
open scoped X86.SepNotation

private theorem lookup_ccSysv6Ret2 :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp])

public section

/-- Calling-convention ID for `sysv6Ret2Cc` (`x86CertCallConvTable`, `rdi..r9 -> (rax, rdx)`). -/
abbrev ccSysv6Ret2Id : CallConvId := 10

/-- Canonical `ABI.FnSpec` for `__multi3(aLo, aHi, bLo, bHi)`: returns `(prod.truncate 64,
    (prod >>> 64).truncate 64)` in `(rax, rdx)` where `prod = mul128 aLo aHi bLo bHi`. -/
@[expose] def multi3FnSpec (aLo aHi bLo bHi : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := 0
  tls := tls
  spec :=
    { cc := ccSysv6Ret2Id
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, _, _] =>
          ⌜x0 = aLo ∧ x1 = aHi ∧ x2 = bLo ∧ x3 = bHi⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        let prod := mul128 aLo aHi bLo bHi
        ⌜rets = [.int .w64 (prod.truncate 64), .int .w64 ((prod >>> 64).truncate 64)]⌝ }

/-- Exact signed 128-bit overflow predicate for `(aHi ++ aLo) * (bHi ++ bLo)`. -/
@[expose] def smulOverflow128 (aLo aHi bLo bHi : BitVec 64) : Bool :=
  (aHi ++ aLo).smulOverflow (bHi ++ bLo)

/-- Canonical `ABI.FnSpec` for `__muloti4(aLo, aHi, bLo, bHi, overflowPtr)`:
    returns `(prod.truncate 64, (prod >>> 64).truncate 64)` in `(rax, rdx)` and stores
    `if smulOverflow128 aLo aHi bLo bHi then 1#32 else 0#32` at `overflowPtr`. -/
@[expose] def muloti4FnSpec (aLo aHi bLo bHi overflowPtr : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := 8
  tls := tls
  spec :=
    { cc := ccSysv6Ret2Id
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, _] =>
          ⌜x0 = aLo ∧ x1 = aHi ∧ x2 = bLo ∧ x3 = bHi ∧ x4 = overflowPtr⌝ ∗
          X86.ptsToUninit overflowPtr 4
        | _ => ⌜False⌝
      post := fun _ rets =>
        let prod := mul128 aLo aHi bLo bHi
        let ov : BitVec 32 := if smulOverflow128 aLo aHi bLo bHi then 1#32 else 0#32
        ⌜rets = [.int .w64 (prod.truncate 64), .int .w64 ((prod >>> 64).truncate 64)]⌝ ∗
        X86.ptsToU32 overflowPtr .full ov }

end

private theorem nat_two_pow_mul_or_eq_add {n a b : Nat} (hb : b < 2 ^ n) :
    (a * 2 ^ n) ||| b = a * 2 ^ n + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < n
  · have h1 : (a * 2 ^ n).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(n ≤ i) by omega]
    have h2 : (a * 2 ^ n + b).testBit i = b.testBit i := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]; simp [hi]
    rw [h1, h2, Bool.false_or]
  · have h1 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : (a * 2 ^ n + b).testBit i = a.testBit (i - n) := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]; simp [hi]
    have h3 : (a * 2 ^ n).testBit i = a.testBit (i - n) := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show n ≤ i by omega]
    rw [h1, h2, h3, Bool.or_false]

private theorem bv128_append_toNat (hi lo : BitVec 64) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ 64 + lo.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  exact nat_two_pow_mul_or_eq_add lo.isLt

private theorem bv64_shl32_or_shr32 (c m : BitVec 64) (hc : c.toNat < 2 ^ 32) :
    ((c <<< 32) ||| (m >>> 32)).toNat = c.toNat * 2 ^ 32 + m.toNat / 2 ^ 32 := by
  have hm : (m >>> 32).toNat = m.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hmLt : m.toNat / 2 ^ 32 < 2 ^ 32 := by have := m.isLt; omega
  have hcShl : (c <<< 32).toNat = c.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_or, hcShl, hm]
  exact nat_two_pow_mul_or_eq_add hmLt

private theorem bvInsertBits_0_8_flag (c : Bool) :
    bvInsertBits 0 8 0#64 (if c then 1#64 else 0#64) = if c then 1#64 else 0#64 := by
  cases c <;> decide

private theorem multi3_lo_hi_eq (x0 x1 x2 x3 : BitVec 64) :
    let z0 := BitVec.zeroExtend 64 (BitVec.truncate 32 x0)
    let z2 := BitVec.zeroExtend 64 (BitVec.truncate 32 x2)
    let h0 := x0 >>> 32
    let h2 := x2 >>> 32
    let mid := h2 * z0 + z2 * h0
    let c1 : Bool := evalOvfPred .addU .w64 (h2 * z0) (z2 * h0)
    let loMid := mid <<< 32
    let r8 := z2 * z0
    let c2 : Bool := evalOvfPred .addU .w64 loMid r8
    let hi1 := ((bvInsertBits 0 8 0#64 (if c1 = true then 1#64 else 0#64)) <<< 32) ||| (mid >>> 32)
    let prod := mul128 x0 x1 x2 x3
    loMid + r8 = prod.truncate 64 ∧
      x2 * x1 + x3 * x0 + evalAdc .w64 hi1 (h2 * h0) c2 = (prod >>> 64).truncate 64 := by
  intro z0 z2 h0 h2 mid c1 loMid r8 c2 hi1 prod
  have ha0 : z0.toNat = x0.toNat % 2 ^ 32 := by
    simp [z0, BitVec.truncate, BitVec.toNat_setWidth]
    omega
  have hb0 : z2.toNat = x2.toNat % 2 ^ 32 := by
    simp [z2, BitVec.truncate, BitVec.toNat_setWidth]
    omega
  have ha1 : h0.toNat = x0.toNat / 2 ^ 32 := by
    simp [h0, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hb1 : h2.toNat = x2.toNat / 2 ^ 32 := by
    simp [h2, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  let a0 := x0.toNat % 2 ^ 32
  let a1 := x0.toNat / 2 ^ 32
  let b0 := x2.toNat % 2 ^ 32
  let b1 := x2.toNat / 2 ^ 32
  have ha0Lt : a0 < 2 ^ 32 := Nat.mod_lt _ (by omega)
  have ha1Lt : a1 < 2 ^ 32 := by have := x0.isLt; omega
  have hb0Lt : b0 < 2 ^ 32 := Nat.mod_lt _ (by omega)
  have hb1Lt : b1 < 2 ^ 32 := by have := x2.isLt; omega
  have hx0Eq : x0.toNat = a0 + 2 ^ 32 * a1 := by omega
  have hx2Eq : x2.toNat = b0 + 2 ^ 32 * b1 := by omega
  have mul32 : ∀ {u v : Nat}, u < 2 ^ 32 → v < 2 ^ 32 → u * v < 2 ^ 64 := fun hu hv =>
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hu hv) (by decide)
  have hp1 : (h2 * z0).toNat = b1 * a0 := by
    rw [BitVec.toNat_mul, hb1, ha0]; exact Nat.mod_eq_of_lt (mul32 hb1Lt ha0Lt)
  have hp2 : (z2 * h0).toNat = b0 * a1 := by
    rw [BitVec.toNat_mul, hb0, ha1]; exact Nat.mod_eq_of_lt (mul32 hb0Lt ha1Lt)
  have hr8 : r8.toNat = b0 * a0 := by
    rw [BitVec.toNat_mul, hb0, ha0]; exact Nat.mod_eq_of_lt (mul32 hb0Lt ha0Lt)
  have h11 : (h2 * h0).toNat = b1 * a1 := by
    rw [BitVec.toNat_mul, hb1, ha1]; exact Nat.mod_eq_of_lt (mul32 hb1Lt ha1Lt)
  have hMid : mid.toNat = (b1 * a0 + b0 * a1) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hp1, hp2]
  have hC1 : (if c1 = true then 1 else 0) = (b1 * a0 + b0 * a1) / 2 ^ 64 := by
    have hlt1 : b1 * a0 < 2 ^ 64 := mul32 hb1Lt ha0Lt
    have hlt2 : b0 * a1 < 2 ^ 64 := mul32 hb0Lt ha1Lt
    simp only [c1, evalOvfPred, W.bits, decide_eq_true_eq, hp1, hp2]
    split <;> omega
  have hLoMid : loMid.toNat = ((b1 * a0 + b0 * a1) % 2 ^ 32) * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hMid]
    omega
  have hHi1 : hi1.toNat = (b1 * a0 + b0 * a1) / 2 ^ 32 := by
    have hIns : bvInsertBits 0 8 0#64 (if c1 = true then 1#64 else 0#64) =
        if c1 = true then 1#64 else 0#64 := bvInsertBits_0_8_flag c1
    have hInsLt : (if c1 = true then (1#64 : BitVec 64) else 0#64).toNat < 2 ^ 32 := by
      cases c1 <;> decide
    have hInsVal : (if c1 = true then (1#64 : BitVec 64) else 0#64).toNat =
        if c1 = true then 1 else 0 := by cases c1 <;> rfl
    dsimp only [hi1]
    rw [hIns, bv64_shl32_or_shr32 _ _ hInsLt, hInsVal, hC1, hMid]
    omega
  have hC2 : (if c2 = true then 1 else 0) = (loMid.toNat + r8.toNat) / 2 ^ 64 := by
    have h1 := loMid.isLt; have h2 := r8.isLt
    simp only [c2, evalOvfPred, W.bits, decide_eq_true_eq]
    split <;> omega
  have hLowMul : x0.toNat * x2.toNat =
      b0 * a0 + 2 ^ 32 * (b1 * a0 + b0 * a1) + 2 ^ 64 * (b1 * a1) := by
    have h2 : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
    calc x0.toNat * x2.toNat
        = (a0 + 2 ^ 32 * a1) * (b0 + 2 ^ 32 * b1) := by rw [hx0Eq, hx2Eq]
      _ = a0 * b0 + 2 ^ 32 * (a0 * b1) + 2 ^ 32 * (a1 * b0) + (2 ^ 32 * 2 ^ 32) * (a1 * b1) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]; omega
      _ = b0 * a0 + 2 ^ 32 * (b1 * a0 + b0 * a1) + 2 ^ 64 * (b1 * a1) := by
          rw [h2, Nat.mul_add, Nat.mul_comm a0 b0, Nat.mul_comm a0 b1,
            Nat.mul_comm a1 b0, Nat.mul_comm a1 b1]; omega
  have hProdNat : prod.toNat =
      (x0.toNat * x2.toNat + 2 ^ 64 * (x2.toNat * x1.toNat + x3.toNat * x0.toNat)) % 2 ^ 128 := by
    dsimp only [prod, mul128]
    rw [BitVec.toNat_mul, bv128_append_toNat, bv128_append_toNat]
    have h2 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
    have hExp : (x1.toNat * 2 ^ 64 + x0.toNat) * (x3.toNat * 2 ^ 64 + x2.toNat) =
        (x0.toNat * x2.toNat + 2 ^ 64 * (x2.toNat * x1.toNat + x3.toNat * x0.toNat)) +
          2 ^ 128 * (x1.toNat * x3.toNat) := by
      calc (x1.toNat * 2 ^ 64 + x0.toNat) * (x3.toNat * 2 ^ 64 + x2.toNat)
          = (2 ^ 64 * x1.toNat + x0.toNat) * (2 ^ 64 * x3.toNat + x2.toNat) := by
            rw [Nat.mul_comm x1.toNat (2 ^ 64), Nat.mul_comm x3.toNat (2 ^ 64)]
        _ = (2 ^ 64 * 2 ^ 64) * (x1.toNat * x3.toNat) + 2 ^ 64 * (x1.toNat * x2.toNat) +
              2 ^ 64 * (x0.toNat * x3.toNat) + x0.toNat * x2.toNat := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]; omega
        _ = (x0.toNat * x2.toNat + 2 ^ 64 * (x2.toNat * x1.toNat + x3.toNat * x0.toNat)) +
              2 ^ 128 * (x1.toNat * x3.toNat) := by
            rw [h2, Nat.mul_add, Nat.mul_comm x1.toNat x2.toNat,
              Nat.mul_comm x0.toNat x3.toNat]; omega
    rw [hExp, Nat.add_mul_mod_self_left]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hLoMid, hr8, BitVec.truncate, BitVec.toNat_setWidth, hProdNat]
    have hMod : (x0.toNat * x2.toNat + 2 ^ 64 * (x2.toNat * x1.toNat + x3.toNat * x0.toNat)) % 2 ^ 128 % 2 ^ 64 =
        (x0.toNat * x2.toNat) % 2 ^ 64 := by omega
    rw [hMod, hLowMul]
    omega
  · apply BitVec.eq_of_toNat_eq
    have hAdc : (evalAdc .w64 hi1 (h2 * h0) c2).toNat =
        (hi1.toNat + (h2 * h0).toNat + if c2 = true then 1 else 0) % 2 ^ 64 := by
      simp only [evalAdc]; cases c2 <;> simp [BitVec.toNat_add, W.bits] <;> omega
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
      hAdc, hHi1, h11, hC2, hLoMid, hr8, BitVec.truncate, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hProdNat]
    have hCarrySum : (b1 * a0 + b0 * a1) / 2 ^ 32 + b1 * a1 +
        (((b1 * a0 + b0 * a1) % 2 ^ 32) * 2 ^ 32 + b0 * a0) / 2 ^ 64 =
        (x0.toNat * x2.toNat) / 2 ^ 64 := by
      rw [hLowMul]; omega
    rw [Nat.add_mod_mod, Nat.mod_add_mod, hCarrySum]
    have hDiv : (x0.toNat * x2.toNat + 2 ^ 64 * (x2.toNat * x1.toNat + x3.toNat * x0.toNat)) % 2 ^ 128 / 2 ^ 64 % 2 ^ 64 =
        ((x2.toNat * x1.toNat + x3.toNat * x0.toNat) + (x0.toNat * x2.toNat) / 2 ^ 64) % 2 ^ 64 := by
      omega
    rw [hDiv]
    have hMulMod : (x2.toNat * x1.toNat % 2 ^ 64 + x3.toNat * x0.toNat % 2 ^ 64 +
        (x0.toNat * x2.toNat) / 2 ^ 64) % 2 ^ 64 =
        (x2.toNat * x1.toNat + x3.toNat * x0.toNat + (x0.toNat * x2.toNat) / 2 ^ 64) % 2 ^ 64 := by
      omega
    exact hMulMod

set_option maxRecDepth 4000 in
public theorem multi3_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (aLo aHi bLo bHi : BitVec 64)
    (hAddr : pl.symAddr multi3Sym = pl.atomAddr multi3Atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded multi3Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.symAddr multi3Sym) ctx (multi3FnSpec aLo aHi bLo bHi tls) := by
  rw [hAddr]
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr multi3Atom.id
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => 0, tls := tls }
  let P : MidProg := MidProg.empty.add 0 multi3Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_ccSysv6Ret2
      (fun _ _ _ _ => multi3LowerCert (calleeStack := env.stackOf)
        (X86AtomEnvExtOk.leaf hCode rfl rfl hNoExt))
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6Ret2 fun args => ?_
  dsimp only [multi3FnSpec]; split
  · rename_i x0 x1 x2 x3 _ _
    refine X86.pure_elim fun ⟨hx0, hx1, hx2, hx3⟩ => ?_
    subst hx0; subst hx1; subst hx2; subst hx3
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps
    refine X86.pure_intro ?_
    norm_l2
    have hShift : (BitVec.ofNat 64 (32#8).toNat).toNat % W.w64.bits = 32 := rfl
    have hShift2 : (BitVec.ofNat 64 ((32#8).toNat &&& 63)).toNat % 64 = 32 := rfl
    have hShift3 : (BitVec.ofNat 64 (64 - ((32#8).toNat &&& 63))).toNat % 64 = 32 := rfl
    simp only [hShift, hShift2, hShift3]
    have ⟨hLo, hHi⟩ := multi3_lo_hi_eq x0 x1 x2 x3
    simp only [W.bits] at hLo hHi ⊢
    rw [hLo, hHi]
  · exact X86.pure_elim False.elim

private theorem bv128_toInt_eq (hi lo : BitVec 64) :
    (hi ++ lo).toInt =
      if hi.msb then ((hi ++ lo).toNat : Int) - (2 ^ 128 : Int)
      else ((hi ++ lo).toNat : Int) := by
  have hMsb : (hi ++ lo).msb = hi.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
    simp
  rw [BitVec.toInt_eq_msb_cond, hMsb]
  cases hi.msb <;> simp

private theorem bv64_sshiftRight_63 (x : BitVec 64) :
    x.sshiftRight 63 = if x.msb then 0xffffffffffffffff#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  by_cases h0 : i = 0
  · subst h0
    simp only [
      show 63 + 0 < 64 by decide, ↓reduceIte]
    have h63 : x.getLsbD 63 = x.msb := by simp [BitVec.msb, BitVec.getMsbD]
    rw [h63]; cases x.msb <;> decide
  · have hGe : ¬(63 + i < 64) := by omega
    simp only [hGe, ↓reduceIte]
    cases x.msb
    · simp [BitVec.getLsbD_zero]
    · simp only [↓reduceIte]
      rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
        BitVec.getLsbD_allOnes]; simp [hi]

private theorem muloti4_abs128 (lo hi : BitVec 64) :
    let s := hi.sshiftRight 63
    let lo' := (lo ^^^ s) - s
    let hi' := evalSbb .w64 (hi ^^^ s) s (evalOvfPred .subU .w64 (lo ^^^ s) s)
    (hi' ++ lo').toNat = (hi ++ lo).toInt.natAbs := by
  intro s lo' hi'
  have hs : s = if hi.msb then 0xffffffffffffffff#64 else 0#64 := bv64_sshiftRight_63 hi
  rw [bv128_toInt_eq]
  cases hMsb : hi.msb
  · simp only [hMsb, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    have hlo' : lo' = lo := by simp [lo', hs]
    have hhi' : hi' = hi := by
      simp [hi', evalSbb, evalOvfPred, hs]
    rw [hlo', hhi']; exact Int.natAbs_natCast _
  · simp only [hMsb, ↓reduceIte] at hs ⊢
    have h128 : (hi ++ lo).toNat = hi.toNat * 2 ^ 64 + lo.toNat := bv128_append_toNat hi lo
    have hHiGe : 2 ^ 63 ≤ hi.toNat := by
      rw [BitVec.msb_eq_decide] at hMsb; simp [decide_eq_true_eq] at hMsb; omega
    have hNatAbs : (((hi ++ lo).toNat : Int) - (2 ^ 128 : Int)).natAbs = 2 ^ 128 - (hi ++ lo).toNat := by
      have hLt : (hi ++ lo).toNat < 2 ^ 128 := (hi ++ lo).isLt
      omega
    rw [hNatAbs, bv128_append_toNat, h128]
    have hXor : ∀ v : BitVec 64, (v ^^^ 0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 - v.toNat := by
      intro v
      have hNot : v ^^^ 0xffffffffffffffff#64 = ~~~v := by
        rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes]
      rw [hNot, BitVec.toNat_not]
    have hSub : ∀ u : BitVec 64, (u - 0xffffffffffffffff#64).toNat = (u.toNat + 1) % 2 ^ 64 := by
      intro u
      rw [BitVec.toNat_sub]; have := u.isLt; simp only [BitVec.toNat_ofNat]; omega
    have hLo'Nat : lo'.toNat = (2 ^ 64 - lo.toNat) % 2 ^ 64 := by
      dsimp only [lo']; rw [hs, hSub, hXor]; have := lo.isLt; omega
    have hBorrow : evalOvfPred .subU .w64 (lo ^^^ s) s = decide (lo ≠ 0#64) := by
      simp only [evalOvfPred, hs, W.bits, decide_eq_decide, hXor]
      have hloLt := lo.isLt
      have hNe : lo ≠ 0#64 ↔ lo.toNat ≠ 0 := by
        constructor
        · intro h h0; exact h (BitVec.eq_of_toNat_eq (by simpa using h0))
        · intro h h0; exact h (by simp [h0])
      rw [hNe]; simp only [BitVec.toNat_ofNat]; omega
    have hHi'Nat : hi'.toNat = (2 ^ 64 - 1 - hi.toNat + if lo = 0#64 then 1 else 0) % 2 ^ 64 := by
      dsimp only [hi']
      rw [hBorrow]
      by_cases h0 : lo = 0#64
      · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, evalSbb, W.bits, hs]
        have := hi.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_sub, hXor]; simp only [BitVec.toNat_ofNat]; omega
      · simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, evalSbb, W.bits, hs]
        have := hi.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_sub, hXor]; simp only [BitVec.toNat_ofNat]; omega
    rw [hHi'Nat, hLo'Nat]
    by_cases h0 : lo = 0#64
    · simp only [h0, ↓reduceIte, BitVec.toNat_ofNat]
      have hHiLt := hi.isLt
      have hMod1 : (2 ^ 64 - 1 - hi.toNat + 1) % 2 ^ 64 = 2 ^ 64 - hi.toNat := by omega
      rw [hMod1]; omega
    · have hloPos : 0 < lo.toNat := Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      simp only [h0, ↓reduceIte]
      have hHiLt := hi.isLt; have hLoLt := lo.isLt
      have hMod1 : (2 ^ 64 - 1 - hi.toNat + 0) % 2 ^ 64 = 2 ^ 64 - 1 - hi.toNat := Nat.mod_eq_of_lt (by omega)
      have hMod2 : (2 ^ 64 - lo.toNat) % 2 ^ 64 = 2 ^ 64 - lo.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hMod1, hMod2]; omega

private theorem muloti4_sign_fixup (x0 x1 x2 x3 r9 r11 : BitVec 64)
    (hNzA : x0 ||| x1 ≠ 0#64) (hNzB : x2 ||| x3 ≠ 0#64)
    (hR9 : r9.toNat = ((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs) % 2 ^ 64)
    (hR11 : r11.toNat = (((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs) / 2 ^ 64) % 2 ^ 64) :
    let signXor := x1 ^^^ x3
    let negLo := 0#64 - r9
    let negHi := evalSbb .w64 0#64 r11 (evalOvfPred .subU .w64 0#64 r9)
    let resLo := if signXor.msb = false then r9 else negLo
    let resHi := if signXor.msb = false then r11 else negHi
    let ov0 := decide (2 ^ 128 ≤ (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs)
    let prod := mul128 x0 x1 x2 x3
    resLo = prod.truncate 64 ∧
    resHi = (prod >>> 64).truncate 64 ∧
    (ov0 || (resHi ^^^ signXor).msb) = smulOverflow128 x0 x1 x2 x3 := by
  intro signXor negLo negHi resLo resHi ov0 prod
  have haNz : (x1 ++ x0).toNat ≠ 0 := by
    intro h0; apply hNzA
    rw [bv128_append_toNat] at h0
    have hlo0 : x0 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
    have hhi0 : x1 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
    rw [hlo0, hhi0]; rfl
  have hbNz : (x3 ++ x2).toNat ≠ 0 := by
    intro h0; apply hNzB
    rw [bv128_append_toNat] at h0
    have hlo0 : x2 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
    have hhi0 : x3 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
    rw [hlo0, hhi0]; rfl
  have hMagPos : 1 ≤ (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs := by
    have hA : (x1 ++ x0).toInt ≠ 0 := by
      rw [bv128_toInt_eq]; have := (x1 ++ x0).isLt; cases x1.msb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hB : (x3 ++ x2).toInt ≠ 0 := by
      rw [bv128_toInt_eq]; have := (x3 ++ x2).isLt; cases x3.msb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    exact Nat.mul_pos (Int.natAbs_pos.mpr hA) (Int.natAbs_pos.mpr hB)
  have hSignXorMsb : signXor.msb = (x1.msb ^^ x3.msb) := by
    simp [signXor, BitVec.msb_xor]
  have hSignInt : (x1 ++ x0).toInt * (x3 ++ x2).toInt =
      if signXor.msb = false then (((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs : Nat) : Int)
      else -(((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs : Nat) : Int) := by
    have hAbs : ∀ z : Int, (z.natAbs : Int) = if z < 0 then -z else z := fun z => by omega
    have hNegA : ((x1 ++ x0).toInt < 0) ↔ x1.msb = true := by
      rw [bv128_toInt_eq]; have := (x1 ++ x0).isLt
      cases x1.msb
      · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; omega
      · simp only [↓reduceIte, iff_true]; omega
    have hNegB : ((x3 ++ x2).toInt < 0) ↔ x3.msb = true := by
      rw [bv128_toInt_eq]; have := (x3 ++ x2).isLt
      cases x3.msb
      · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; omega
      · simp only [↓reduceIte, iff_true]; omega
    rw [hSignXorMsb, Int.natCast_mul, hAbs, hAbs]
    cases hx1 : x1.msb <;> cases hx3 : x3.msb
    · have h1 : ¬((x1 ++ x0).toInt < 0) := by rw [hNegA, hx1]; decide
      have h2 : ¬((x3 ++ x2).toInt < 0) := by rw [hNegB, hx3]; decide
      simp [h1, h2]
    · have h1 : ¬((x1 ++ x0).toInt < 0) := by rw [hNegA, hx1]; decide
      have h2 : (x3 ++ x2).toInt < 0 := by rw [hNegB, hx3]
      simp [h1, h2, Int.mul_neg]
    · have h1 : (x1 ++ x0).toInt < 0 := by rw [hNegA, hx1]
      have h2 : ¬((x3 ++ x2).toInt < 0) := by rw [hNegB, hx3]; decide
      simp [h1, h2, Int.neg_mul]
    · have h1 : (x1 ++ x0).toInt < 0 := by rw [hNegA, hx1]
      have h2 : (x3 ++ x2).toInt < 0 := by rw [hNegB, hx3]
      simp [h1, h2, Int.neg_mul_neg]
  have hMag128 : (r11 ++ r9).toNat = ((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs) % 2 ^ 128 := by
    rw [bv128_append_toNat, hR11, hR9]; omega
  have hNeg128 : (negHi ++ negLo).toNat = (2 ^ 128 - (r11 ++ r9).toNat) % 2 ^ 128 := by
    rw [bv128_append_toNat, bv128_append_toNat]
    have hBorrow : evalOvfPred .subU .w64 0#64 r9 = decide (r9 ≠ 0#64) := by
      simp only [evalOvfPred, W.bits, decide_eq_decide]
      have hNe : r9 ≠ 0#64 ↔ r9.toNat ≠ 0 :=
        ⟨fun h h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0)), fun h h0 => h (by simp [h0])⟩
      rw [hNe]; simp only [BitVec.toNat_ofNat]; have := r9.isLt; omega
    have hNegLo : negLo.toNat = (2 ^ 64 - r9.toNat) % 2 ^ 64 := by
      dsimp only [negLo]; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := r9.isLt; omega
    have hNegHi : negHi.toNat = (2 ^ 64 - r11.toNat - if r9 = 0#64 then 0 else 1) % 2 ^ 64 := by
      dsimp only [negHi]; rw [hBorrow]
      by_cases h0 : r9 = 0#64
      · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, evalSbb, W.bits]
        rw [BitVec.toNat_sub, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := r11.isLt; omega
      · simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, evalSbb, W.bits]
        rw [BitVec.toNat_sub, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := r11.isLt; omega
    rw [hNegHi, hNegLo]
    by_cases h0 : r9 = 0#64
    · simp only [h0, ↓reduceIte, BitVec.toNat_ofNat]; have := r11.isLt; omega
    · have hr9p : 0 < r9.toNat := Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      simp only [h0, ↓reduceIte]; have := r9.isLt; have := r11.isLt; omega
  have hRes128 : resHi ++ resLo = prod := by
    apply BitVec.eq_of_toNat_eq
    have hProdIntMod : (prod.toNat : Int) = ((x1 ++ x0).toInt * (x3 ++ x2).toInt) % (2 ^ 128 : Int) := by
      dsimp only [prod, mul128]
      have hEq : (x1 ++ x0) * (x3 ++ x2) = BitVec.ofInt 128 ((x1 ++ x0).toInt * (x3 ++ x2).toInt) := by
        rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
      have hNonneg : 0 ≤ ((x1 ++ x0).toInt * (x3 ++ x2).toInt) % (2 ^ 128 : Int) := Int.emod_nonneg _ (by omega)
      rw [hEq, BitVec.toNat_ofInt]
      exact Int.toNat_of_nonneg hNonneg
    dsimp only [resHi, resLo]
    cases hS : signXor.msb
    · simp only [↓reduceIte, hS] at hSignInt ⊢
      rw [hMag128]; omega
    · simp only [Bool.true_eq_false, ↓reduceIte, hS] at hSignInt ⊢
      rw [hNeg128, hMag128]
      have hNegMod : (-(((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs : Nat) : Int)) % (2 ^ 128 : Int) =
          (((2 ^ 128 - ((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs) % 2 ^ 128) % 2 ^ 128 : Nat) : Int) := by
        omega
      omega
  have hLo : resLo = prod.truncate 64 := by
    rw [← hRes128]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate, BitVec.toNat_setWidth, bv128_append_toNat]; have := resLo.isLt; omega
  have hHi : resHi = (prod >>> 64).truncate 64 := by
    rw [← hRes128]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, bv128_append_toNat]; have := resLo.isLt; have := resHi.isLt; omega
  refine ⟨hLo, hHi, ?_⟩
  dsimp only [smulOverflow128]
  have hSmul : (x1 ++ x0).smulOverflow (x3 ++ x2) =
      decide ((x1 ++ x0).toInt * (x3 ++ x2).toInt ≥ 2 ^ 127 ∨ (x1 ++ x0).toInt * (x3 ++ x2).toInt < -(2 ^ 127)) := by
    simp only [BitVec.smulOverflow]
    rw [show (2 ^ (64 + 64 - 1) : Int) = 2 ^ 127 by decide, ← Bool.decide_or]
  rw [hSmul, hSignInt]
  by_cases hOv : 2 ^ 128 ≤ (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs
  · have hOvTrue : ov0 = true := by simp [ov0, hOv]
    rw [hOvTrue, Bool.true_or]
    cases signXor.msb
    · simp only [↓reduceIte]; exact (decide_eq_true (by omega)).symm
    · simp only [Bool.true_eq_false, ↓reduceIte]; exact (decide_eq_true (by omega)).symm
  · have hOvFalse : ov0 = false := by simp [ov0, hOv]
    rw [hOvFalse, Bool.false_or, BitVec.msb_xor]
    have hSmall : (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs < 2 ^ 128 := by omega
    have hResHiMsb : resHi.msb = decide (2 ^ 63 ≤ resHi.toNat) := BitVec.msb_eq_decide resHi
    cases hS : signXor.msb
    · simp only [Bool.xor_false, ↓reduceIte]
      have hEqMag : resHi.toNat * 2 ^ 64 + resLo.toNat = (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs := by
        dsimp only [resHi, resLo]; simp only [hS, ↓reduceIte]; rw [← bv128_append_toNat, hMag128]
        exact Nat.mod_eq_of_lt hSmall
      rw [hResHiMsb]; simp only [decide_eq_decide]; have := resLo.isLt; omega
    · simp only [Bool.xor_true, Bool.true_eq_false, ↓reduceIte]
      have hEqNeg : resHi.toNat * 2 ^ 64 + resLo.toNat = 2 ^ 128 - (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs := by
        dsimp only [resHi, resLo]; simp only [hS, Bool.true_eq_false, ↓reduceIte]
        rw [← bv128_append_toNat, hNeg128, hMag128, Nat.mod_eq_of_lt hSmall]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hResHiMsb]; have := resLo.isLt
      by_cases hGt : 2 ^ 127 < (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs
      · have h1 : decide (2 ^ 63 ≤ resHi.toNat) = false := decide_eq_false (by omega)
        have h2 : decide (-(((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs : Nat) : Int) ≥ 2 ^ 127 ∨
            -(((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs : Nat) : Int) < -(2 ^ 127)) = true :=
          decide_eq_true (by omega)
        rw [h1, h2]; rfl
      · have h1 : decide (2 ^ 63 ≤ resHi.toNat) = true := decide_eq_true (by omega)
        have h2 : decide (-(((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs : Nat) : Int) ≥ 2 ^ 127 ∨
            -(((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs : Nat) : Int) < -(2 ^ 127)) = false :=
          decide_eq_false (by omega)
        rw [h1, h2]; rfl

set_option maxRecDepth 4000 in
public theorem muloti4_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (aLo aHi bLo bHi overflowPtr : BitVec 64)
    (hAddr : pl.symAddr muloti4Sym = pl.atomAddr muloti4Atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded muloti4Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.symAddr muloti4Sym) ctx (muloti4FnSpec aLo aHi bLo bHi overflowPtr tls) := by
  rw [hAddr]
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr muloti4Atom.id
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => muloti4Cert.stackNeed, tls := tls }
  let P : MidProg := MidProg.empty.add 0 muloti4Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_ccSysv6Ret2
      (fun _ _ _ _ => muloti4LowerCert (calleeStack := env.stackOf)
        (X86AtomEnvExtOk.leaf hCode rfl rfl hNoExt))
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6Ret2 fun args => ?_
  dsimp only [muloti4FnSpec]; split
  · rename_i x0 x1 x2 x3 x4 _
    refine X86.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4⟩ => ?_
    subst hx0; subst hx1; subst hx2; subst hx3; subst hx4
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    let A := progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    let prod := mul128 x0 x1 x2 x3
    let ov : BitVec 32 := if smulOverflow128 x0 x1 x2 x3 then 1#32 else 0#32
    let Post : List Val → X86.SepProp := fun rets =>
      ⌜rets = [.int .w64 (prod.truncate 64), .int .w64 ((prod >>> 64).truncate 64)]⌝ ∗
      X86.ptsToU32 x4 .full ov
    have hBlk12 : ∀ (rax r9 r10 : BitVec 64),
        rax = prod.truncate 64 →
        r10 = (prod >>> 64).truncate 64 →
        r9.truncate 32 = ov →
        X86.ptsToUninit x4 4 ⊢
          wpBlockTerm A .erased env.toV4 env.callCfg muloti4Cert.toMidFn.fn ab Post Post
            (fun o _ => runCfg.onExit o) 12
            [.int .w64 rax, .int .w64 x4, .int .w64 r9, .int .w64 r10] := by
      intro rax r9 r10 hLo hHi hOv
      prog_steps
      dsimp only [Post]; subst hLo; subst hHi; rw [← hOv]
      exact X86.Entails.trans (X86.sepConj_elim_left _ _)
        (X86.pure_sepConj_intro_left rfl X86.Entails.rfl)
    have hBlk13 : ∀ (rax r10 : BitVec 64),
        rax = prod.truncate 64 →
        r10 = (prod >>> 64).truncate 64 →
        ov = 1#32 →
        X86.ptsToUninit x4 4 ⊢
          wpBlockTerm A .erased env.toV4 env.callCfg muloti4Cert.toMidFn.fn ab Post Post
            (fun o _ => runCfg.onExit o) 13
            [.int .w64 rax, .int .w64 x4, .int .w64 r10] := by
      intro rax r10 hLo hHi hOv
      prog_steps
      dsimp only [Post]; subst hLo; subst hHi; rw [hOv]
      exact X86.Entails.trans (X86.sepConj_elim_left _ _)
        (X86.pure_sepConj_intro_left rfl X86.Entails.rfl)
    have hBlk10 : ∀ (rcx rdx r9 r11 : BitVec 64),
        rcx = x1 ^^^ x3 →
        (x0 ||| x1 ≠ 0#64) → (x2 ||| x3 ≠ 0#64) →
        r9.toNat = ((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs) % 2 ^ 64 →
        r11.toNat = (((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs) / 2 ^ 64) % 2 ^ 64 →
        rdx.truncate 8 = (if 2 ^ 128 ≤ (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs then 1#8 else 0#8) →
        X86.ptsToUninit x4 4 ⊢
          wpBlockTerm A .erased env.toV4 env.callCfg muloti4Cert.toMidFn.fn ab Post Post
            (fun o _ => runCfg.onExit o) 10
            [.int .w64 rcx, .int .w64 rdx, .int .w64 x4, .int .w64 r9, .int .w64 r11] := by
      intro rcx rdx r9 r11 hRcx hNzA hNzB hR9 hR11 hOv0
      subst hRcx
      have ⟨hLo, hHi, hSmul⟩ := muloti4_sign_fixup x0 x1 x2 x3 r9 r11 hNzA hNzB hR9 hR11
      have hSge0 : ∀ v : BitVec 64,
          evalCmpPred (L2.cmpPredInvert .slt) .w64 (v &&& v) 0#64 = !(v.msb) := by
        intro v
        simp only [evalCmpPred, L2.cmpPredInvert, BitVec.and_self, BitVec.sle, BitVec.toInt_zero]
        rw [BitVec.toInt_eq_msb_cond]
        have := v.isLt
        cases hM : v.msb
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, W.bits]
          exact decide_eq_true (by omega)
        · simp only [↓reduceIte, Bool.not_true, W.bits]
          exact decide_eq_false (by omega)
      have hSlt0 : ∀ v : BitVec 64,
          evalCmpPred .slt .w64 v 0#64 = v.msb := by
        intro v
        simp only [evalCmpPred, BitVec.slt, BitVec.toInt_zero]
        rw [BitVec.toInt_eq_msb_cond]
        have := v.isLt
        cases hM : v.msb
        · simp only [Bool.false_eq_true, ↓reduceIte, W.bits]
          exact decide_eq_false (by omega)
        · simp only [↓reduceIte, W.bits]
          exact decide_eq_true (by omega)
      have hSubU0 : evalOvfPred .subU .w64 0#64 r9 = (r9 != 0#64) := by
        simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat]
        by_cases h0 : r9 = 0#64
        · simp [h0]
        · have hp : 0 < r9.toNat := Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
          rw [bne_iff_ne.mpr h0]; exact decide_eq_true (by omega)
      have hSltZero : ∀ v : BitVec 64, v.slt 0#64 = v.msb := by
        intro v; simp only [BitVec.slt, BitVec.toInt_zero]
        rw [BitVec.toInt_eq_msb_cond]; have := v.isLt
        cases v.msb
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact decide_eq_false (by omega)
        · simp only [↓reduceIte]; exact decide_eq_true (by omega)
      prog_steps
      rw [hSge0, ← hSubU0]
      have hNegEq : -r9 = 0#64 - r9 := (BitVec.zero_sub r9).symm
      have hCondEq : (if (!(x1 ^^^ x3).msb) = true then r9 else -r9) =
          (if (x1 ^^^ x3).msb = false then r9 else 0#64 - r9) := by
        rw [hNegEq]; cases (x1 ^^^ x3).msb <;> rfl
      have hCondEqHi : (if (!(x1 ^^^ x3).msb) = true then r11 else evalSbb .w64 0#64 r11 (evalOvfPred .subU .w64 0#64 r9)) =
          (if (x1 ^^^ x3).msb = false then r11 else evalSbb .w64 0#64 r11 (evalOvfPred .subU .w64 0#64 r9)) := by
        cases (x1 ^^^ x3).msb <;> rfl
      rw [hCondEq, hCondEqHi, hSltZero, BitVec.xor_comm (x1 ^^^ x3)]
      by_cases hJs : ((if (x1 ^^^ x3).msb = false then r11 else evalSbb .w64 0#64 r11 (evalOvfPred .subU .w64 0#64 r9)) ^^^ (x1 ^^^ x3)).msb = true
      · simp only [hJs, ↓reduceIte]
        refine hBlk13 _ _ hLo hHi ?_
        dsimp only [ov]; rw [← hSmul, hJs, Bool.or_true]; rfl
      · have hJsFalse : ((if (x1 ^^^ x3).msb = false then r11 else evalSbb .w64 0#64 r11 (evalOvfPred .subU .w64 0#64 r9)) ^^^ (x1 ^^^ x3)).msb = false := by
          cases h : ((if (x1 ^^^ x3).msb = false then r11 else evalSbb .w64 0#64 r11 (evalOvfPred .subU .w64 0#64 r9)) ^^^ (x1 ^^^ x3)).msb
          · rfl
          · exact absurd h hJs
        simp only [hJsFalse, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block; norm_l2
        refine hBlk12 _ _ _ hLo hHi ?_
        dsimp only [ov]; rw [← hSmul, hJsFalse, Bool.or_false]
        have hTrunc : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 rdx)) =
            BitVec.zeroExtend 32 (BitVec.truncate 8 rdx) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
          have := (rdx.truncate 8).isLt; omega
        rw [hTrunc, hOv0]
        by_cases hOv : 2 ^ 128 ≤ (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs <;> simp [hOv]
    have hBlk8 : ∀ (rax rcx rdx rbx r9 r11 : BitVec 64) (cf : Bool),
        rcx = x1 ^^^ x3 →
        (x0 ||| x1 ≠ 0#64) → (x2 ||| x3 ≠ 0#64) →
        r9.toNat = ((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs) % 2 ^ 64 →
        r11.toNat = (((x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs) / 2 ^ 64) % 2 ^ 64 →
        (cf = true ∨ (rdx + rbx ≠ 0#64) ↔ 2 ^ 128 ≤ (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs) →
        X86.ptsToUninit x4 4 ⊢
          wpBlockTerm A .erased env.toV4 env.callCfg muloti4Cert.toMidFn.fn ab Post Post
            (fun o _ => runCfg.onExit o) 8
            [.int .w64 rax, .int .w64 rcx, .int .w64 rdx, .int .w64 rbx, .int .w64 x4,
              .int .w64 r9, .int .w64 r11, .bool cf] := by
      intro rax rcx rdx rbx r9 r11 cf hRcx hNzA hNzB hR9 hR11 hOvIff
      prog_steps_block
      refine hBlk10 rcx _ r9 r11 hRcx hNzA hNzB hR9 hR11 ?_
      have hInsByte : ∀ (v : BitVec 64) (b : BitVec 8),
          (bvInsertBits 0 8 v (BitVec.zeroExtend 64 b)).truncate 8 = b := by
        intro v b; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hM1 : (~~~(BitVec.ofNat 64 (2 ^ 8 - 1) <<< 0)).getLsbD i = false := by revert i hi; decide
        have hM2 : (BitVec.ofNat 64 (2 ^ 8 - 1)).getLsbD i = true := by revert i hi; decide
        have hi64 : i < 64 := by omega
        rw [BitVec.truncate, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
        unfold bvInsertBits
        rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hM1, Bool.and_false, Bool.false_or,
          BitVec.getLsbD_shiftLeft]
        simp [hi64, hM2, BitVec.zeroExtend]
      rw [hInsByte]
      have hNePred : evalCmpPred (L2.cmpPredInvert .eq) .w64 (rdx + rbx) 0#64 = (rdx + rbx != 0#64) := by
        simp [evalCmpPred, L2.cmpPredInvert]
      rw [hNePred]
      by_cases hOv : 2 ^ 128 ≤ (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs
      · simp only [hOv, ↓reduceIte]
        rcases hOvIff.mpr hOv with hCf | hNe
        · subst hCf; cases (rdx + rbx != 0#64) <;> decide
        · have hBne : (rdx + rbx != 0#64) = true := bne_iff_ne.mpr hNe
          rw [hBne]; cases cf <;> decide
      · simp only [hOv, ↓reduceIte]
        have hNot : ¬(cf = true ∨ rdx + rbx ≠ 0#64) := fun h => hOv (hOvIff.mp h)
        have hCfF : cf = false := by cases cf <;> simp_all
        have hEq0 : rdx + rbx = 0#64 := Classical.not_not.mp fun h => hNot (Or.inr h)
        rw [hCfF, hEq0]; decide
    prog_steps
    by_cases hA0 : (x0 ||| x1 == 0#64) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hA0 h)]
      have hx0 : x0 = 0#64 := by
        have hOr : x0 ||| x1 = 0#64 := by simpa using hA0
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun v => v.getLsbD i) hOr
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa [BitVec.getLsbD_zero] using this.1
      have hx1 : x1 = 0#64 := by
        have hOr : x0 ||| x1 = 0#64 := by simpa using hA0
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun v => v.getLsbD i) hOr
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa [BitVec.getLsbD_zero] using this.2
      subst hx0; subst hx1
      refine hBlk12 0#64 0#64 0#64 ?_ ?_ ?_
      · dsimp only [prod, mul128]; simp [BitVec.zero_mul]
      · dsimp only [prod, mul128]; simp [BitVec.zero_mul]
      · dsimp only [ov, smulOverflow128]; simp [BitVec.smulOverflow]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hA0)]
      have hNzA : x0 ||| x1 ≠ 0#64 := fun h => hA0 (by simp [h])
      prog_steps; norm_l2
      by_cases hB0 : (x2 ||| x3 == 0#64) = true
      · rw [ite_eq_left_iff.mpr (fun h => absurd hB0 h)]
        have hx2 : x2 = 0#64 := by
          have hOr : x2 ||| x3 = 0#64 := by simpa using hB0
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have := congrArg (fun v => v.getLsbD i) hOr
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
          simpa [BitVec.getLsbD_zero] using this.1
        have hx3 : x3 = 0#64 := by
          have hOr : x2 ||| x3 = 0#64 := by simpa using hB0
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have := congrArg (fun v => v.getLsbD i) hOr
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
          simpa [BitVec.getLsbD_zero] using this.2
        subst hx2; subst hx3
        refine hBlk12 0#64 0#64 0#64 ?_ ?_ ?_
        · dsimp only [prod, mul128]; simp [BitVec.mul_zero]
        · dsimp only [prod, mul128]; simp [BitVec.mul_zero]
        · dsimp only [ov, smulOverflow128]; simp [BitVec.smulOverflow]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hB0)]
        have hNzB : x2 ||| x3 ≠ 0#64 := fun h => hB0 (by simp [h])
        prog_steps; norm_l2
        have hSh63 : (BitVec.ofNat 64 (63#8).toNat).toNat % W.w64.bits = 63 := rfl
        have hUltSubU : ∀ u v : BitVec 64, u.ult v = evalOvfPred .subU .w64 u v := fun u v => by
          simp [BitVec.ult, evalOvfPred, W.bits]
        simp only [hSh63, hUltSubU]
        have hAbsA : ((evalSbb .w64 (x1 ^^^ x1.sshiftRight 63) (x1.sshiftRight 63)
            (evalOvfPred .subU .w64 (x0 ^^^ x1.sshiftRight 63) (x1.sshiftRight 63))).toNat * 2 ^ 64 +
            ((x0 ^^^ x1.sshiftRight 63) - x1.sshiftRight 63).toNat) = (x1 ++ x0).toInt.natAbs := by
          rw [← bv128_append_toNat]; exact muloti4_abs128 x0 x1
        have hAbsB : ((evalSbb .w64 (x3 ^^^ x3.sshiftRight 63) (x3.sshiftRight 63)
            (evalOvfPred .subU .w64 (x2 ^^^ x3.sshiftRight 63) (x3.sshiftRight 63))).toNat * 2 ^ 64 +
            ((x2 ^^^ x3.sshiftRight 63) - x3.sshiftRight 63).toNat) = (x3 ++ x2).toInt.natAbs := by
          rw [← bv128_append_toNat]; exact muloti4_abs128 x2 x3
        generalize haLo : (x0 ^^^ x1.sshiftRight 63) - x1.sshiftRight 63 = aLo' at hAbsA ⊢
        generalize haHi : evalSbb .w64 (x1 ^^^ x1.sshiftRight 63) (x1.sshiftRight 63)
            (evalOvfPred .subU .w64 (x0 ^^^ x1.sshiftRight 63) (x1.sshiftRight 63)) = aHi' at hAbsA ⊢
        generalize hbLo : (x2 ^^^ x3.sshiftRight 63) - x3.sshiftRight 63 = bLo' at hAbsB ⊢
        generalize hbHi : evalSbb .w64 (x3 ^^^ x3.sshiftRight 63) (x3.sshiftRight 63)
            (evalOvfPred .subU .w64 (x2 ^^^ x3.sshiftRight 63) (x3.sshiftRight 63)) = bHi' at hAbsB ⊢
        have hMulExpand : (x1 ++ x0).toInt.natAbs * (x3 ++ x2).toInt.natAbs =
            bLo'.toNat * aLo'.toNat +
            2 ^ 64 * (bLo'.toNat * aHi'.toNat + aLo'.toNat * bHi'.toNat) +
            2 ^ 128 * (aHi'.toNat * bHi'.toNat) := by
          rw [← hAbsA, ← hAbsB]
          have h2 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
          calc (aHi'.toNat * 2 ^ 64 + aLo'.toNat) * (bHi'.toNat * 2 ^ 64 + bLo'.toNat)
              = (2 ^ 64 * aHi'.toNat + aLo'.toNat) * (2 ^ 64 * bHi'.toNat + bLo'.toNat) := by
                rw [Nat.mul_comm aHi'.toNat (2 ^ 64), Nat.mul_comm bHi'.toNat (2 ^ 64)]
            _ = (2 ^ 64 * 2 ^ 64) * (aHi'.toNat * bHi'.toNat) +
                2 ^ 64 * (aHi'.toNat * bLo'.toNat) +
                2 ^ 64 * (aLo'.toNat * bHi'.toNat) + aLo'.toNat * bLo'.toNat := by
                simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]; omega
            _ = bLo'.toNat * aLo'.toNat +
                2 ^ 64 * (bLo'.toNat * aHi'.toNat + aLo'.toNat * bHi'.toNat) +
                2 ^ 128 * (aHi'.toNat * bHi'.toNat) := by
                rw [h2, Nat.mul_add, Nat.mul_comm aLo'.toNat bLo'.toNat,
                  Nat.mul_comm aHi'.toNat bLo'.toNat]; omega
        by_cases hAHi0 : (aHi' == 0#64) = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd hAHi0 h)]
          have hAHiEq : aHi' = 0#64 := by simpa using hAHi0
          have hAHiNat : aHi'.toNat = 0 := by simp [hAHiEq]
          prog_steps; norm_l2; rw [BitVec.and_self]
          by_cases hBHi0 : (bHi' == 0#64) = true
          · rw [ite_eq_left_iff.mpr (fun h => absurd hBHi0 h)]
            have hBHiEq : bHi' = 0#64 := by simpa using hBHi0
            have hBHiNat : bHi'.toNat = 0 := by simp [hBHiEq]
            prog_steps_block; norm_l2
            refine hBlk10 _ _ _ _ (BitVec.xor_comm x3 x1) hNzA hNzB ?_ ?_ ?_
            · rw [hMulExpand, hAHiNat, hBHiNat]; simp [BitVec.toNat_mul]
            · rw [hMulExpand, hAHiNat, hBHiNat]
              simp only [Nat.mul_zero, Nat.add_zero, BitVec.toNat_add, BitVec.toNat_mul,
                BitVec.toNat_ofNat, W.bits, hAHiEq, hBHiEq]
              have hLt : bLo'.toNat * aLo'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt bLo'.isLt aLo'.isLt) (by decide)
              omega
            · rw [hMulExpand, hAHiNat, hBHiNat]
              have hLt : bLo'.toNat * aLo'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt bLo'.isLt aLo'.isLt) (by decide)
              simp only [Nat.mul_zero, Nat.add_zero, show ¬(2 ^ 128 ≤ bLo'.toNat * aLo'.toNat) by omega,
                ↓reduceIte]; rfl
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hBHi0)]
            prog_steps_block; norm_l2
            refine hBlk8 _ _ _ _ _ _ _ (BitVec.xor_comm x3 x1) hNzA hNzB ?_ ?_ ?_
            · rw [hMulExpand, hAHiNat]
              simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero, BitVec.toNat_mul]
              omega
            · rw [hMulExpand, hAHiNat]
              simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
                BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, W.bits, hAHiEq,
                Nat.mul_comm bHi'.toNat aLo'.toNat]
              have hLt1 : bLo'.toNat * aLo'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt bLo'.isLt aLo'.isLt) (by decide)
              have hLt2 : aLo'.toNat * bHi'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt aLo'.isLt bHi'.isLt) (by decide)
              omega
            · rw [hMulExpand, hAHiNat]
              simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
                evalOvfPred, W.bits, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_mul,
                BitVec.toNat_ofNat, hAHiEq, Nat.mul_comm bHi'.toNat aLo'.toNat]
              have hLt1 : bLo'.toNat * aLo'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt bLo'.isLt aLo'.isLt) (by decide)
              have hLt2 : aLo'.toNat * bHi'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt aLo'.isLt bHi'.isLt) (by decide)
              have hNe' : (BitVec.ofNat 64 (aLo'.toNat * bHi'.toNat / 2 ^ 64) + 0#64 * bHi' ≠ 0#64) ↔
                  aLo'.toNat * bHi'.toNat / 2 ^ 64 ≠ 0 := by
                rw [BitVec.zero_mul, BitVec.add_zero]
                constructor
                · intro h h0; apply h; apply BitVec.eq_of_toNat_eq; simp [h0]
                · intro h h0; apply h; have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega
              rw [BitVec.mul_comm bHi' 0#64, hNe']
              omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hAHi0)]
          have hAHiPos : 1 ≤ aHi'.toNat := Nat.pos_of_ne_zero fun h => hAHi0 (by
            have : aHi' = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
            simp [this])
          prog_steps; norm_l2; rw [BitVec.and_self]
          by_cases hBHi0 : (bHi' == 0#64) = true
          · rw [ite_eq_left_iff.mpr (fun h => absurd hBHi0 h)]
            have hBHiEq : bHi' = 0#64 := by simpa using hBHi0
            have hBHiNat : bHi'.toNat = 0 := by simp [hBHiEq]
            prog_steps_block; norm_l2
            refine hBlk8 _ _ _ _ _ _ _ (BitVec.xor_comm x3 x1) hNzA hNzB ?_ ?_ ?_
            · rw [hMulExpand, hBHiNat]
              simp only [Nat.mul_zero, Nat.add_zero, BitVec.toNat_mul, Nat.mul_comm aLo'.toNat bLo'.toNat]
              omega
            · rw [hMulExpand, hBHiNat]
              simp only [Nat.mul_zero, Nat.add_zero, BitVec.toNat_add, BitVec.toNat_mul,
                BitVec.toNat_ofNat, W.bits, hBHiEq, Nat.mul_comm aLo'.toNat bLo'.toNat,
                Nat.mul_comm aHi'.toNat bLo'.toNat]
              have hLt1 : bLo'.toNat * aLo'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt bLo'.isLt aLo'.isLt) (by decide)
              have hLt2 : bLo'.toNat * aHi'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt bLo'.isLt aHi'.isLt) (by decide)
              omega
            · rw [hMulExpand, hBHiNat]
              simp only [Nat.mul_zero, Nat.add_zero, evalOvfPred, W.bits, decide_eq_true_eq,
                BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hBHiEq,
                Nat.mul_comm aLo'.toNat bLo'.toNat, Nat.mul_comm aHi'.toNat bLo'.toNat]
              have hLt1 : bLo'.toNat * aLo'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt bLo'.isLt aLo'.isLt) (by decide)
              have hLt2 : bLo'.toNat * aHi'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt bLo'.isLt aHi'.isLt) (by decide)
              have hNe' : (BitVec.ofNat 64 (bLo'.toNat * aHi'.toNat / 2 ^ 64) + 0#64 * aHi' ≠ 0#64) ↔
                  bLo'.toNat * aHi'.toNat / 2 ^ 64 ≠ 0 := by
                rw [BitVec.zero_mul, BitVec.add_zero]
                constructor
                · intro h h0; apply h; apply BitVec.eq_of_toNat_eq; simp [h0]
                · intro h h0; apply h; have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega
              rw [BitVec.mul_comm aHi' 0#64, hNe']
              omega
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hBHi0)]
            have hBHiPos : 1 ≤ bHi'.toNat := Nat.pos_of_ne_zero fun h => hBHi0 (by
              have : bHi' = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
              simp [this])
            prog_steps_block; norm_l2
            refine hBlk10 _ _ _ _ (BitVec.xor_comm x3 x1) hNzA hNzB ?_ ?_ ?_
            · rw [hMulExpand]; simp only [BitVec.toNat_mul]; omega
            · rw [hMulExpand]
              simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, W.bits,
                Nat.mul_comm aHi'.toNat bLo'.toNat, Nat.mul_comm bHi'.toNat aLo'.toNat]
              have hLt1 : bLo'.toNat * aLo'.toNat < 2 ^ 128 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt bLo'.isLt aLo'.isLt) (by decide)
              omega
            · rw [hMulExpand]
              have hGe : 2 ^ 128 ≤ bLo'.toNat * aLo'.toNat +
                  2 ^ 64 * (bLo'.toNat * aHi'.toNat + aLo'.toNat * bHi'.toNat) +
                  2 ^ 128 * (aHi'.toNat * bHi'.toNat) := by
                have h1 : 1 ≤ aHi'.toNat * bHi'.toNat := Nat.mul_pos hAHiPos hBHiPos
                omega
              simp only [hGe, ↓reduceIte]
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              have hM1 : (~~~(BitVec.ofNat 64 (2 ^ 8 - 1) <<< 0)).getLsbD i = false := by revert i hi; decide
              have hi64 : i < 64 := by omega
              rw [BitVec.truncate, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
              unfold bvInsertBits
              rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hM1, Bool.and_false, Bool.false_or,
                BitVec.getLsbD_shiftLeft]
              simp [hi64]
  · exact X86.pure_elim False.elim

end VerifiedLibraries.RustStdX86
