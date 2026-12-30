/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.RoTables

import CaseStudies.Ryu.Generated.RyuX86LeafCerts
import CaseStudies.Ryu.Proofs.Shared.WriteMantissaDigits
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proof of `write_mantissa_long` (`CaseStudies.Ryu.Proofs.X86.WriteMantissaLong`)

Verifies `rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longAtom` over arbitrary
`pl : LinkPlacement` from `rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longCert`
(`MidProg`), reusing all pure arithmetic and decimal-digit lemmas from
`CaseStudies.Ryu.Proofs.Shared.WriteMantissaDigits`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Ryu.Generated.RyuX86LeafCerts
open CaseStudies.Ryu.Wml
open scoped X86.SepNotation

private theorem evalBinOp_lshr64 (x : BitVec 64) (s : Nat) :
    evalBinOp BinOp.lshr W.w64 x (BitVec.ofNat 64 s) = x >>> (s % 64) := by
  simp [evalBinOp, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (⟨2 ^ 58, by omega⟩ : 64 ∣ 2 ^ 64)]

private theorem evalBinOp_lshr32 (x : BitVec 32) (s : Nat) :
    evalBinOp BinOp.lshr W.w32 x (BitVec.ofNat 32 s) = x >>> (s % 32) := by
  simp [evalBinOp, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (⟨2 ^ 27, by omega⟩ : 32 ∣ 2 ^ 32)]

private theorem bv64_shr32_zero_iff {d : Nat} (hd : d < 10 ^ 17) :
    ((BitVec.ofNat 64 d >>> 32) == 0#64) = true ↔ d < 2 ^ 32 := by
  simp only [beq_iff_eq]
  have h1 : (BitVec.ofNat 64 d >>> 32).toNat = d / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
        Nat.shiftRight_eq_div_pow]
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [h1] at this; simp at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h1]; simp; omega

private theorem bv64_addr_sub (buf : BitVec 64) (p k : Nat) (hk : k ≤ p) :
    buf + BitVec.ofNat 64 p + (-BitVec.ofNat 64 k) = buf + BitVec.ofNat 64 (p - k) := by
  rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg]; congr 1
  have h : BitVec.ofNat 64 p = BitVec.ofNat 64 (p - k) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hk]
  rw [h, BitVec.add_sub_cancel]

private theorem neg1_eq : (18446744073709551615#64 : BitVec 64) = -BitVec.ofNat 64 1 := by decide
private theorem neg2_eq : (18446744073709551614#64 : BitVec 64) = -BitVec.ofNat 64 2 := by decide
private theorem neg4_eq : (18446744073709551612#64 : BitVec 64) = -BitVec.ofNat 64 4 := by decide
private theorem neg6_eq : (18446744073709551610#64 : BitVec 64) = -BitVec.ofNat 64 6 := by decide
private theorem neg8_eq : (18446744073709551608#64 : BitVec 64) = -BitVec.ofNat 64 8 := by decide

private theorem bv32_ule_iff {m k : Nat} (hm : m < 2 ^ 32) (hk : k < 2 ^ 32) :
    ((BitVec.truncate 32 (BitVec.ofNat 64 m)).ule (BitVec.truncate 32 (BitVec.ofNat 64 k)) = true) ↔ m ≤ k := by
  simp only [BitVec.ule, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt hm,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

private theorem bv32_ult_iff {m k : Nat} (hm : m < 2 ^ 32) (hk : k < 2 ^ 32) :
    ((BitVec.truncate 32 (BitVec.ofNat 64 m)).ult (BitVec.truncate 32 (BitVec.ofNat 64 k)) = true) ↔ m < k := by
  simp only [BitVec.ult, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt hm,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

private theorem bv8_or48 {m : Nat} (hm : m < 10) :
    (BitVec.truncate 8 (BitVec.ofNat 64 m) ||| 48#8) = BitVec.ofNat 8 (48 + m) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.truncate 8 (BitVec.ofNat 64 m)).toNat = m := by
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m < 2 ^ 8)]
  have h2 : ∀ n < 10, (BitVec.ofNat 8 n ||| 48#8).toNat = 48 + n := by decide
  have h3 : BitVec.truncate 8 (BitVec.ofNat 64 m) = BitVec.ofNat 8 m := by
    apply BitVec.eq_of_toNat_eq; rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h3, h2 m hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_dt_idx (dt : BitVec 64) (i : Nat) :
    BitVec.ofNat 64 i + BitVec.ofNat 64 i + dt = dt + BitVec.ofNat 64 (2 * i) := by
  rw [BitVec.add_comm _ dt]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem encodeLE_decodeLE_digit_pair (i : Nat) (hi : i < 100) :
    Val.encodeLE .w16 (Val.decodeLE .w16 ((digitTableBytes.drop (2 * i)).take 2)) = pr i := by
  have hSlice : (digitTableBytes.drop (2 * i)).take 2 = pr i := digitTable_readSlice i hi
  rw [hSlice]
  simp only [pr, Val.decodeLE, Val.encodeLE, Val.asInt, AsmCore.word16OfBytesLE, AsmCore.leBytes16,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  have hlo : ∀ a b : BitVec 8, BitVec.extractLsb' 0 8 (b ++ a) = a := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hk]
  have hhi : ∀ a b : BitVec 8, BitVec.extractLsb' 8 8 (b ++ a) = b := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hk, show ¬(8 + k < 8) by omega]
  rw [hlo, hhi]

private theorem bv32_div100_shr2 {m : Nat} (hm : m < 10000) :
    ((BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.ofNat 64 m)) >>> 2) * 5243#32) >>> 17 =
      BitVec.ofNat 32 (m / 100) := by
  have h1 : BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.ofNat 64 m)) = BitVec.ofNat 32 m := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]
  rw [h1]
  have h2 : (BitVec.ofNat 32 m >>> 2).toNat = m / 4 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32),
        Nat.shiftRight_eq_div_pow]
  have h3 : (m / 4) * 5243 / 2 ^ 17 = m / 100 := by
    rw [div25 (by omega)]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 5243 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : m / 4 * 5243 < 2 ^ 32),
      Nat.shiftRight_eq_div_pow, h3, Nat.mod_eq_of_lt (by omega : m / 100 < 2 ^ 32)]

private theorem bv64_zext_trunc16_mod100 {m : Nat} :
    BitVec.zeroExtend 64 (BitVec.truncate 16
      (BitVec.truncate 32 (BitVec.ofNat 64 m) - BitVec.ofNat 32 (m / 100) * 100#32)) =
      BitVec.ofNat 64 (m % 100) := by
  have hsub : BitVec.truncate 32 (BitVec.ofNat 64 m) - BitVec.ofNat 32 (m / 100) * 100#32 =
      BitVec.ofNat 32 (m % 100) := by
    have htr : BitVec.truncate 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m := setWidth32_ofNat64 m
    rw [htr, ← BitVec.ofNat_mul]
    have hdm : BitVec.ofNat 32 m = BitVec.ofNat 32 (m % 100) + BitVec.ofNat 32 (m / 100 * 100) := by
      rw [← BitVec.ofNat_add]; congr 1; have := Nat.div_add_mod m 100; omega
    rw [hdm, BitVec.add_sub_cancel]
  rw [hsub]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : m % 100 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : m % 100 < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : m % 100 < 2 ^ 64)]

private theorem bv64_div1e4_x86 {m : Nat} (hm : m < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m)) * 3518437209#64) >>> 45 =
      BitVec.ofNat 64 (m / 10000) := by
  simpa using div1e4_umull_bv hm

private theorem bv64_div1e4_of32_x86 {m : Nat} (hm : m < 2 ^ 32) :
    (3518437209#64 * BitVec.zeroExtend 64 (BitVec.ofNat 32 m)) >>> 45 =
      BitVec.ofNat 64 (m / 10000) := by
  rw [BitVec.mul_comm]; simpa using div1e4_umull32_bv hm

private theorem bv64_zext_trunc16_of32 {k : Nat} (hk : k < 2 ^ 16) :
    BitVec.zeroExtend 64 (BitVec.truncate 16 (BitVec.ofNat 32 k)) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

private theorem bv32_mod1e4_x86 {m : Nat} (hm : m < 2 ^ 32) :
    BitVec.truncate 32 (BitVec.ofNat 64 (m / 10000)) * 4294957296#32 +
      BitVec.truncate 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 (m % 10000) := by
  rw [BitVec.add_comm]; simpa using mod1e4_madd_bv hm

private theorem bv64_div100_x86 {c : Nat} (hc : c < 10000) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 c) * 1374389535#64) >>> 37 =
      BitVec.ofNat 64 (c / 100) := by
  simpa using div100_umull_bv hc

private theorem bv64_mod100_x86 {c : Nat} (hc : c < 10000) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 c - BitVec.truncate 32 (BitVec.ofNat 64 (c / 100)) * 100#32) =
      BitVec.ofNat 64 (c % 100) := by
  simpa using mod100_msub_bv hc

private theorem bv64_div1e8_x86 {d : Nat} (hd : d < 10 ^ 17) :
    evalBinOp BinOp.mulhU W.w64 (BitVec.ofNat 64 d) 12379400392853802749#64 >>> 26 =
      BitVec.ofNat 64 (d / 100000000) := by
  have hd64 : d < 2 ^ 64 := Nat.lt_trans hd (by decide +kernel)
  have hc64 : 12379400392853802749 < 2 ^ 64 := by decide +kernel
  have hq64 : d * 12379400392853802749 / 2 ^ 64 < 2 ^ 64 := by
    refine Nat.div_lt_of_lt_mul ?_
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd (by decide +kernel)) (by decide +kernel)
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, W.bits, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hd64, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hq64,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      show 2 ^ 64 * 2 ^ 26 = 2 ^ 90 by decide +kernel, div1e8 hd,
      Nat.mod_eq_of_lt (by omega : d / 100000000 < 2 ^ 64)]

private theorem bv32_mod1e8_x86 {d : Nat} (hd : d < 10 ^ 17) :
    BitVec.truncate 32 (BitVec.ofNat 64 d) +
      BitVec.truncate 32 (BitVec.ofNat 64 (d / 100000000)) * 4194967296#32 =
      BitVec.ofNat 32 (d % 100000000) := by
  have hconst : (4194967296#32 : BitVec 32) =
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 7936#64) &&& 18446744069414649855#64 ||| 4194959360#64) := by
    decide
  rw [hconst]; exact mod1e8_madd_bv hd

private theorem bv32_msub1e4 {c : Nat} (hc : c < 100000000) :
    BitVec.ofNat 32 c - BitVec.truncate 32 (BitVec.ofNat 64 (c / 10000)) * 10000#32 =
      BitVec.ofNat 32 (c % 10000) := by
  simpa using msub_10000_ofNat32 hc

private theorem bv64_div1e4b_zero_x86 {k : Nat} (hk : k < 10000) :
    (BitVec.ofNat 64 k * 429497#64) >>> 32 = 0#64 := by
  have hconst : (429497#64 : BitVec 64) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 36281#64) &&& 18446744069414649855#64 ||| 393216#64)) := by
    decide
  rw [hconst]; exact div1e4b_zero_bv hk

private theorem bv32_msub_zero1e4 {k : Nat} :
    BitVec.truncate 32 (BitVec.ofNat 64 k) - BitVec.truncate 32 0#64 * 10000#32 = BitVec.ofNat 32 k := by
  simp [BitVec.truncate]

private theorem bv32_div100_5243 {m : Nat} (hm : m < 10000) :
    (BitVec.ofNat 32 m * 5243#32) >>> 19 = BitVec.ofNat 32 (m / 100) := by
  have h : m * 5243 / 2 ^ 19 = m / 100 :=
    magic_div (x := m) (M := 5243) (D := 2 ^ 19) (K := 100) (R := 12) (B := 10000)
      (by omega) (by omega) (by omega) (by omega) hm
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 5243 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : m * 5243 < 2 ^ 32), Nat.shiftRight_eq_div_pow, h,
      Nat.mod_eq_of_lt (by omega : m / 100 < 2 ^ 32)]

private theorem bv32_mod100_sub_x86 {m : Nat} :
    BitVec.ofNat 32 m - BitVec.ofNat 32 (m / 100) * 100#32 = BitVec.ofNat 32 (m % 100) := by
  rw [← BitVec.ofNat_mul]
  have hdm : BitVec.ofNat 32 m = BitVec.ofNat 32 (m % 100) + BitVec.ofNat 32 (m / 100 * 100) := by
    rw [← BitVec.ofNat_add]; congr 1; have := Nat.div_add_mod m 100; omega
  rw [hdm, BitVec.add_sub_cancel]

private theorem writeSlice_eq_splice {bs patch : List (BitVec 8)} {idx : Nat} :
    bs.take idx ++ patch ++ bs.drop (idx + patch.length) = AtomSep.Pure.writeSlice bs idx patch := rfl

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

public section

set_option maxRecDepth 8000 in
theorem write_mantissa_long_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longAtom pl)
    (hDigit : ctx ⊢ RODataAtomLoaded digitTableAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg
      (pl.atomAddr rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longAtom.id)
      ctx (writeMantissaLongFnSpec buf bs d off tls) := by
  let wmCert := rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longCert
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s => if s = 0 then pl.atomAddr wmCert.atom.id else pl.atomAddr digitTableAtomId
      calls := fun _ _ _ => False, callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => 0, tls := tls }
  let P : MidProg := MidProg.empty.add 0 wmCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_sysv6Cc (fun envCtx hSym _ _ => ?_)
    exact rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longLowerCert
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun _ hc => by simp [rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longCert] at hc
        calleeSound := fun _ hc => by simp [rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longCert] at hc
        calleeStacks := fun _ hc => by simp [rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longCert] at hc
        dataRefAddrs := fun dr hdr => by
          simp only [rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longCert,
            List.mem_cons, List.not_mem_nil, or_false] at hdr
          rcases hdr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase]⟩ }
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [writeMantissaLongSpec]; split
  · rename_i outVal resPtr a2 a3 a4 a5
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans hDigit (ro_digit_table_loaded pl))) ?_
    rw [X86.sepConj_comm, X86.sepConj_assoc]
    refine X86.pure_sepConj_elim_left fun ⟨hout, hres, hdLt, hoffLe, hwrap⟩ => ?_
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    let arch := progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o x => runCfg.onExit o)
    have hSym1 : arch.symAddr env.toV4 1 = pl.atomAddr digitTableAtomId := by
      simp [arch, progArch, midArch, x86V4Arch, x86V4ArchWith, env, ProofLib.X86.Program.X86EnvCtx.toV4]
    have hDtLen : digitTableBytes.length = 200 := by decide
    let Q := fun (rets : List Val) =>
      ⌜rets.length = 1⌝ ∗
        X86.ptsTo buf .full (AtomSep.Pure.writeSlice bs off (digitsToAscii (AsmCore.natToDigits10 d)))
    have hBlk7 : ∀ (m : Nat) (curBs : List (BitVec 8)) (hi32 : BitVec 64),
        m < 100 → curBs.length = bs.length →
        AtomSep.Pure.writeSlice curBs off (asc m) = AtomSep.Pure.writeSlice bs off (asc d) →
        off + decimalLength m ≤ bs.length →
        (X86.ptsTo buf .full curBs ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢
          wpBlockTerm arch .erased env.toV4 env.callCfg wmCert.toMidFn.fn ab Q Q
            (fun o x => runCfg.onExit o) 7
            [.int .w64 hi32, .int .w64 (buf + BitVec.ofNat 64 (off + decimalLength m)), .int .w64 (BitVec.ofNat 64 m)] := by
      intro m curBs hi32 hm hLen hEq hoffM
      prog_steps_block
      norm_l2
      dsimp only [W.bits]
      split
      · rename_i hle
        have hm10 : m < 10 := by
          have := (bv32_ule_iff (by omega) (by omega)).mp hle; omega
        have hdl : decimalLength m = 1 := dl_lt10 hm10
        prog_steps_block
        norm_l2
        refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := arch) (base := buf) (bs := curBs) (idx := off)
            ?_ (by simp only [MemW.bytes]; omega) ?_
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
            hdl, neg1_eq]
          rw [bv64_addr_sub buf (off + 1) 1 (by omega), Nat.add_sub_cancel]
        · prog_steps
          have hVal : Val.encodeLE MemW.w8
              (envGet [Val.int W.w64 (buf + BitVec.ofNat 64 (off + decimalLength m) + 18446744073709551615#64),
                Val.int W.w64 18446744073709551615#64,
                Val.int W.w8 (BitVec.truncate W.w8.bits (BitVec.ofNat 64 m) ||| 48#8),
                Val.int W.w8 48#8,
                Val.int W.w8 (BitVec.truncate W.w8.bits (BitVec.ofNat 64 m)),
                Val.int W.w64 (BitVec.ofNat 64 m),
                Val.int W.w64 (buf + BitVec.ofNat 64 (off + decimalLength m)),
                Val.int W.w64 hi32] (0 + 1 + 1)) = asc m := by
            simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, Val.encodeLE, Val.asInt, W.bits, ↓reduceDIte, bv8_or48 hm10, asc_lt10 hm10]
          dsimp only [Q]
          rw [hVal, show MemW.w8.bytes = (asc m).length by simp [MemW.bytes, asc_lt10 hm10]]
          change (X86.ptsTo buf .full (AtomSep.Pure.writeSlice curBs off (asc m)) ∗ _) ⊢ _
          rw [hEq]
          refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
          exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl
      · rename_i hgt
        have hmGe10 : 10 ≤ m := by
          have h := mt (bv32_ule_iff (by omega) (by omega)).mpr hgt; omega
        have hdl : decimalLength m = 2 := dl_2 hmGe10 hm
        prog_steps_block
        norm_l2
        rw [X86.sepConj_comm]
        refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := arch) (base := pl.atomAddr digitTableAtomId)
            (dq := .discarded) (bs := digitTableBytes) (idx := 2 * m)
            ?_ (by rw [hDtLen]; simp only [MemW.bytes]; omega) ?_
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
            W.bits, zext64_trunc32_ofNat64 (by omega : m < 2 ^ 32), bv64_dt_idx, hSym1]
        · prog_steps_block
          change (X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗ X86.ptsTo buf .full curBs) ⊢ _
          rw [X86.sepConj_comm]
          refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := arch) (base := buf) (bs := curBs) (idx := off)
              ?_ (by simp only [MemW.bytes]; omega) ?_
          · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
              hdl, neg2_eq]
            rw [bv64_addr_sub buf (off + 2) 2 (by omega), Nat.add_sub_cancel]
          · prog_steps
            dsimp only [Q]
            simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, MemW.bytes, encodeLE_decodeLE_digit_pair m hm]
            rw [← asc_2 hmGe10 hm, show (2 : Nat) = (asc m).length by simp [asc_2 hmGe10 hm, pr]]
            change (X86.ptsTo buf .full (AtomSep.Pure.writeSlice curBs off (asc m)) ∗ _) ⊢ _
            rw [hEq]
            refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
            exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl
    have hBlk6 : ∀ (m : Nat) (curBs : List (BitVec 8)),
        100 ≤ m → m < 10000 → curBs.length = bs.length →
        AtomSep.Pure.writeSlice curBs off (asc m) = AtomSep.Pure.writeSlice bs off (asc d) →
        off + decimalLength m ≤ bs.length →
        (X86.ptsTo buf .full curBs ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢
          wpBlockTerm arch .erased env.toV4 env.callCfg wmCert.toMidFn.fn ab Q Q
            (fun o x => runCfg.onExit o) 6
            [.int .w64 (buf + BitVec.ofNat 64 (off + decimalLength m)), .int .w64 (BitVec.ofNat 64 m)] := by
      intro m curBs hmGe hmLt hLen hEq hoffM
      have hdl : decimalLength m = decimalLength (m / 100) + 2 := dl_ge100 hmGe
      have hPos : off + decimalLength (m / 100) + 2 ≤ curBs.length := by omega
      prog_steps_block
      norm_l2
      dsimp only [W.bits]
      rw [X86.sepConj_comm]
      refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := arch) (base := pl.atomAddr digitTableAtomId)
          (dq := .discarded) (bs := digitTableBytes) (idx := 2 * (m % 100))
          ?_ (by rw [hDtLen]; simp only [MemW.bytes]; omega) ?_
      · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
          bv32_div100_shr2 hmLt, bv64_zext_trunc16_mod100, bv64_dt_idx, hSym1]
      · prog_steps_block
        change (X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗ X86.ptsTo buf .full curBs) ⊢ _
        rw [X86.sepConj_comm]
        refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := arch) (base := buf) (bs := curBs)
            (idx := off + decimalLength (m / 100)) ?_ (by simp only [MemW.bytes]; omega) ?_
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hdl, neg2_eq]
          rw [bv64_addr_sub buf (off + (decimalLength (m / 100) + 2)) 2 (by omega),
              show off + (decimalLength (m / 100) + 2) - 2 = off + decimalLength (m / 100) by omega]
        · prog_pure_n 3
          prog_term
          simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some, MemW.bytes, encodeLE_decodeLE_digit_pair (m % 100) (by omega),
            bv32_div100_shr2 hmLt, zext64_ofNat32 (by omega : m / 100 < 2 ^ 32), hdl, neg2_eq]
          rw [bv64_addr_sub buf (off + (decimalLength (m / 100) + 2)) 2 (by omega),
              show off + (decimalLength (m / 100) + 2) - 2 = off + decimalLength (m / 100) by omega]
          let nextBs := AtomSep.Pure.writeSlice curBs (off + decimalLength (m / 100)) (pr (m % 100))
          have hNextEq : AtomSep.Pure.writeSlice nextBs off (asc (m / 100)) =
              AtomSep.Pure.writeSlice bs off (asc d) := by
            have h1 := writeSlice_append curBs (asc (m / 100)) (pr (m % 100)) off
              (by rw [← dl_eq]; simp only [pr, List.length_cons, List.length_nil]; omega)
            rw [← dl_eq] at h1
            rw [show nextBs = AtomSep.Pure.writeSlice curBs (off + decimalLength (m / 100)) (pr (m % 100)) from rfl,
                h1, ← asc_ge100 hmGe, hEq]
          have hNextLen : nextBs.length = bs.length := by
            rw [AtomSep.Pure.writeSlice_length (by simp [pr]; omega), hLen]
          change (X86.ptsTo buf .full nextBs ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢ _
          exact hBlk7 (m / 100) nextBs _ (by omega) hNextLen hNextEq (by omega)
    have hBlk5 : ∀ (m : Nat) (curBs : List (BitVec 8)) (hi32 : BitVec 64),
        m < 10000 → curBs.length = bs.length →
        AtomSep.Pure.writeSlice curBs off (asc m) = AtomSep.Pure.writeSlice bs off (asc d) →
        off + decimalLength m ≤ bs.length →
        (X86.ptsTo buf .full curBs ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢
          wpBlockTerm arch .erased env.toV4 env.callCfg wmCert.toMidFn.fn ab Q Q
            (fun o x => runCfg.onExit o) 5
            [.int .w64 hi32, .int .w64 (buf + BitVec.ofNat 64 (off + decimalLength m)), .int .w64 (BitVec.ofNat 64 m)] := by
      intro m curBs hi32 hm hLen hEq hoffM
      prog_steps_block
      norm_l2
      dsimp only [W.bits]
      split
      · rename_i hle
        have hm100 : m < 100 := by
          have := (bv32_ule_iff (by omega) (by omega)).mp hle; omega
        exact hBlk7 m curBs hi32 hm100 hLen hEq hoffM
      · rename_i hgt
        have hmGe100 : 100 ≤ m := by
          have h := mt (bv32_ule_iff (by omega) (by omega)).mpr hgt; omega
        exact hBlk6 m curBs hmGe100 hm hLen hEq hoffM
    have hBlk4 : ∀ (m : Nat) (curBs : List (BitVec 8)),
        10000 ≤ m → m < 2 ^ 32 → curBs.length = bs.length →
        AtomSep.Pure.writeSlice curBs off (asc m) = AtomSep.Pure.writeSlice bs off (asc d) →
        off + decimalLength m ≤ bs.length →
        (X86.ptsTo buf .full curBs ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢
          wpBlockTerm arch .erased env.toV4 env.callCfg wmCert.toMidFn.fn ab Q Q
            (fun o x => runCfg.onExit o) 4
            [.int .w64 3518437209#64, .int .w64 (buf + BitVec.ofNat 64 (off + decimalLength m)),
              .int .w64 (BitVec.ofNat 64 m)] := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
      intro curBs hmGe hmLt hLen hEq hoffM
      have hdl : decimalLength m = decimalLength (m / 10000) + 4 := dl_ge1e4 hmGe
      have hcLt : m % 10000 < 10000 := Nat.mod_lt m (by decide)
      prog_steps_block
      norm_l2
      dsimp only [W.bits]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, evalBinOp_lshr64,
        show 45 % 2 ^ 8 % 64 = 45 by decide, show 37 % 2 ^ 8 % 64 = 37 by decide,
        bv64_div1e4_x86 hmLt, bv32_mod1e4_x86 hmLt, bv64_div100_x86 hcLt, bv64_mod100_x86 hcLt]
      rw [X86.sepConj_comm]
      refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := arch) (base := pl.atomAddr digitTableAtomId)
          (dq := .discarded) (bs := digitTableBytes) (idx := 2 * (m % 10000 % 100))
          ?_ (by rw [hDtLen]; simp only [MemW.bytes]; omega) ?_
      · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
          bv64_dt_idx, hSym1]
      · prog_steps_block
        change (X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗ X86.ptsTo buf .full curBs) ⊢ _
        rw [X86.sepConj_comm]
        refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := arch) (base := buf) (bs := curBs)
            (idx := off + decimalLength (m / 10000) + 2) ?_ (by simp only [MemW.bytes]; omega) ?_
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hdl, neg2_eq]
          rw [bv64_addr_sub buf (off + (decimalLength (m / 10000) + 4)) 2 (by omega),
              show off + (decimalLength (m / 10000) + 4) - 2 = off + decimalLength (m / 10000) + 2 by omega]
        · prog_steps_block
          simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some, MemW.bytes, encodeLE_decodeLE_digit_pair (m % 10000 % 100) (by omega)]
          let bs1 := AtomSep.Pure.writeSlice curBs (off + decimalLength (m / 10000) + 2) (pr (m % 10000 % 100))
          have hbs1Len : bs1.length = bs.length := by
            rw [AtomSep.Pure.writeSlice_length (by simp [pr]; omega), hLen]
          change (X86.ptsTo buf .full bs1 ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢ _
          rw [X86.sepConj_comm]
          refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := arch) (base := pl.atomAddr digitTableAtomId)
              (dq := .discarded) (bs := digitTableBytes) (idx := 2 * (m % 10000 / 100))
              ?_ (by rw [hDtLen]; simp only [MemW.bytes]; omega) ?_
          · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
              bv64_dt_idx, hSym1]
          · prog_steps_block
            change (X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗ X86.ptsTo buf .full bs1) ⊢ _
            rw [X86.sepConj_comm]
            refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := arch) (base := buf) (bs := bs1)
                (idx := off + decimalLength (m / 10000)) ?_ (by simp only [MemW.bytes]; omega) ?_
            · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hdl, neg4_eq]
              rw [bv64_addr_sub buf (off + (decimalLength (m / 10000) + 4)) 4 (by omega),
                  show off + (decimalLength (m / 10000) + 4) - 4 = off + decimalLength (m / 10000) by omega]
            · prog_steps_block
              simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, MemW.bytes, encodeLE_decodeLE_digit_pair (m % 10000 / 100) (by omega),
                hdl, neg4_eq]
              rw [bv64_addr_sub buf (off + (decimalLength (m / 10000) + 4)) 4 (by omega),
                  show off + (decimalLength (m / 10000) + 4) - 4 = off + decimalLength (m / 10000) by omega]
              let nextBs := AtomSep.Pure.writeSlice bs1 (off + decimalLength (m / 10000)) (pr (m % 10000 / 100))
              have hNextLen : nextBs.length = bs.length := by
                rw [AtomSep.Pure.writeSlice_length (by simp [pr]; omega), hbs1Len]
              have hNextEq : AtomSep.Pure.writeSlice nextBs off (asc (m / 10000)) =
                  AtomSep.Pure.writeSlice bs off (asc d) := by
                have hComm := writeSlice_comm curBs (pr (m % 10000 / 100)) (pr (m % 10000 % 100))
                  (off + decimalLength (m / 10000)) (off + decimalLength (m / 10000) + 2)
                  (Or.inl (by simp [pr])) (by simp [pr]; omega) (by simp [pr]; omega)
                have hTwo := writeSlice_two_pairs curBs (pr (m % 10000 / 100)) (pr (m % 10000 % 100))
                  (off + decimalLength (m / 10000)) rfl rfl (by omega)
                have hApp := writeSlice_append curBs (asc (m / 10000)) (pr (m % 10000 / 100) ++ pr (m % 10000 % 100)) off
                  (by rw [← dl_eq]; simp [pr]; omega)
                rw [← dl_eq] at hApp
                rw [show nextBs = AtomSep.Pure.writeSlice
                      (AtomSep.Pure.writeSlice curBs (off + decimalLength (m / 10000) + 2) (pr (m % 10000 % 100)))
                      (off + decimalLength (m / 10000)) (pr (m % 10000 / 100)) from rfl,
                    hComm, hTwo, hApp, ← asc_ge1e4 hmGe, hEq]
              change (X86.ptsTo buf .full nextBs ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢ _
              dsimp only [L2.cmpPredInvert, evalCmpPred]
              by_cases hgt : (BitVec.truncate 32 99999999#64).ult (BitVec.truncate 32 (BitVec.ofNat 64 m)) = true
              · simp only [hgt, ↓reduceIte]
                have hmDivGe : 10000 ≤ m / 10000 := by
                  simp only [BitVec.ult, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                    decide_eq_true_eq] at hgt
                  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt hmLt] at hgt
                  omega
                exact ih (m / 10000) (by omega) nextBs hmDivGe (by omega) hNextLen hNextEq (by omega)
              · simp only [hgt]
                have hmDivLt : m / 10000 < 10000 := by
                  simp only [BitVec.ult, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                    decide_eq_true_eq] at hgt
                  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt hmLt] at hgt
                  omega
                exact hBlk5 (m / 10000) nextBs _ hmDivLt hNextLen hNextEq (by omega)
    have hBlk2 : ∀ (m : Nat) (curBs : List (BitVec 8)) (hi32 : BitVec 64),
        m < 2 ^ 32 → curBs.length = bs.length →
        AtomSep.Pure.writeSlice curBs off (asc m) = AtomSep.Pure.writeSlice bs off (asc d) →
        off + decimalLength m ≤ bs.length →
        (X86.ptsTo buf .full curBs ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢
          wpBlockTerm arch .erased env.toV4 env.callCfg wmCert.toMidFn.fn ab Q Q
            (fun o x => runCfg.onExit o) 2
            [.int .w64 hi32, .int .w64 (buf + BitVec.ofNat 64 (off + decimalLength m)), .int .w64 (BitVec.ofNat 64 m)] := by
      intro m curBs hi32 hmLt hLen hEq hoffM
      prog_steps_block
      norm_l2
      dsimp only [W.bits]
      split
      · rename_i hlt
        have hm10k : m < 10000 := (bv32_ult_iff hmLt (by omega)).mp hlt
        exact hBlk5 m curBs hi32 hm10k hLen hEq hoffM
      · rename_i hge
        have hmGe10k : 10000 ≤ m := by
          have := mt (bv32_ult_iff hmLt (by omega)).mpr hge; omega
        prog_steps_block
        exact hBlk4 m curBs hmGe10k hmLt hLen hEq hoffM
    prog_steps_block
    subst hout hres
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, evalBinOp_lshr64,
      show 32 % 2 ^ 8 % 64 = 32 by decide]
    split
    · rename_i hlt32
      have hd32 : d < 2 ^ 32 := (bv64_shr32_zero_iff hdLt).mp hlt32
      exact hBlk2 d bs _ hd32 rfl rfl hoffLe
    · rename_i hge32
      have hdGe32 : 2 ^ 32 ≤ d := by
        have := mt (bv64_shr32_zero_iff hdLt).mpr hge32; omega
      have hdGe1e8 : 100000000 ≤ d := by omega
      have hdl : decimalLength d = decimalLength (d / 100000000) + 8 := dl_ge1e8 hdGe1e8
      have hc1e8 : d % 100000000 < 100000000 := Nat.mod_lt d (by decide)
      have hc0Lt : d % 100000000 / 10000 < 10000 := by omega
      have hc1Lt : d % 100000000 % 10000 < 10000 := Nat.mod_lt _ (by decide)
      let p0 := pr (d % 100000000 / 10000 / 100)
      let p1 := pr (d % 100000000 / 10000 % 100)
      let p2 := pr (d % 100000000 % 10000 / 100)
      let p3 := pr (d % 100000000 % 10000 % 100)
      let o := off + decimalLength (d / 100000000)
      prog_enter
      dsimp only [List.reverse, List.reverseAux]
      prog_pure_n 15
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, evalBinOp_lshr64,
        show 26 % 2 ^ 8 % 64 = 26 by decide, show 45 % 2 ^ 8 % 64 = 45 by decide,
        bv64_div1e8_x86 hdLt, bv32_mod1e8_x86 hdLt, bv64_div1e4_of32_x86 (by omega : d % 100000000 < 2 ^ 32)]
      prog_pure_n 45
      simp only [show 32 % 2 ^ 8 % 64 = 32 by decide,
        bv32_msub1e4 hc1e8, bv64_div1e4b_zero_x86 hc0Lt, bv32_msub_zero1e4,
        bv32_div100_5243 hc0Lt, bv32_div100_5243 hc1Lt, bv32_mod100_sub_x86,
        zext64_ofNat32 (by omega : d % 100000000 / 10000 / 100 < 2 ^ 32),
        bv64_zext_trunc16_of32 (by omega : d % 100000000 / 10000 % 100 < 2 ^ 16),
        zext64_ofNat32 (by omega : d % 100000000 % 10000 / 100 < 2 ^ 32),
        bv64_zext_trunc16_of32 (by omega : d % 100000000 % 10000 % 100 < 2 ^ 16)]
      -- Pair 3: p3 at o + 6 (resPtr - 2)
      rw [X86.sepConj_comm]
      refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := arch) (base := pl.atomAddr digitTableAtomId)
          (dq := .discarded) (bs := digitTableBytes) (idx := 2 * (d % 100000000 % 10000 % 100))
          ?_ (by rw [hDtLen]; simp only [MemW.bytes]; omega) ?_
      · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, bv64_dt_idx]
        change arch.symAddr env.toV4 1 + _ = _; rw [hSym1]
      · prog_pure_n 2
        change (X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗ X86.ptsTo buf .full bs) ⊢ _
        rw [X86.sepConj_comm]
        refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := arch) (base := buf) (bs := bs)
            (idx := o + 6) ?_ (by simp only [MemW.bytes]; omega) ?_
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hdl, neg2_eq]
          rw [bv64_addr_sub buf (off + (decimalLength (d / 100000000) + 8)) 2 (by omega),
              show off + (decimalLength (d / 100000000) + 8) - 2 = o + 6 by omega]
        · simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some, MemW.bytes, encodeLE_decodeLE_digit_pair (d % 100000000 % 10000 % 100) (by omega)]
          let bs1 := AtomSep.Pure.writeSlice bs (o + 6) p3
          have hbs1Len : bs1.length = bs.length := AtomSep.Pure.writeSlice_length (by simp [p3, pr]; omega)
          change (X86.ptsTo buf .full bs1 ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢ _
          -- Pair 2: p2 at o + 4 (resPtr - 4)
          prog_pure_n 3
          rw [X86.sepConj_comm]
          refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := arch) (base := pl.atomAddr digitTableAtomId)
              (dq := .discarded) (bs := digitTableBytes) (idx := 2 * (d % 100000000 % 10000 / 100))
              ?_ (by rw [hDtLen]; simp only [MemW.bytes]; omega) ?_
          · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, bv64_dt_idx]
            change arch.symAddr env.toV4 1 + _ = _; rw [hSym1]
          · prog_pure_n 2
            change (X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗ X86.ptsTo buf .full bs1) ⊢ _
            rw [X86.sepConj_comm]
            refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := arch) (base := buf) (bs := bs1)
                (idx := o + 4) ?_ (by simp only [MemW.bytes]; omega) ?_
            · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hdl, neg4_eq]
              rw [bv64_addr_sub buf (off + (decimalLength (d / 100000000) + 8)) 4 (by omega),
                  show off + (decimalLength (d / 100000000) + 8) - 4 = o + 4 by omega]
            · simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, MemW.bytes, encodeLE_decodeLE_digit_pair (d % 100000000 % 10000 / 100) (by omega)]
              let bs2 := AtomSep.Pure.writeSlice bs1 (o + 4) p2
              have hbs2Len : bs2.length = bs.length := by
                rw [AtomSep.Pure.writeSlice_length (by simp [p2, pr]; omega), hbs1Len]
              change (X86.ptsTo buf .full bs2 ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢ _
              -- Pair 1: p1 at o + 2 (resPtr - 6)
              prog_pure_n 3
              rw [X86.sepConj_comm]
              refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := arch) (base := pl.atomAddr digitTableAtomId)
                  (dq := .discarded) (bs := digitTableBytes) (idx := 2 * (d % 100000000 / 10000 % 100))
                  ?_ (by rw [hDtLen]; simp only [MemW.bytes]; omega) ?_
              · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, bv64_dt_idx]
                change arch.symAddr env.toV4 1 + _ = _; rw [hSym1]
              · prog_pure_n 2
                change (X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗ X86.ptsTo buf .full bs2) ⊢ _
                rw [X86.sepConj_comm]
                refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := arch) (base := buf) (bs := bs2)
                    (idx := o + 2) ?_ (by simp only [MemW.bytes]; omega) ?_
                · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hdl, neg6_eq]
                  rw [bv64_addr_sub buf (off + (decimalLength (d / 100000000) + 8)) 6 (by omega),
                      show off + (decimalLength (d / 100000000) + 8) - 6 = o + 2 by omega]
                · simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                    Option.getD_some, MemW.bytes, encodeLE_decodeLE_digit_pair (d % 100000000 / 10000 % 100) (by omega)]
                  let bs3 := AtomSep.Pure.writeSlice bs2 (o + 2) p1
                  have hbs3Len : bs3.length = bs.length := by
                    rw [AtomSep.Pure.writeSlice_length (by simp [p1, pr]; omega), hbs2Len]
                  change (X86.ptsTo buf .full bs3 ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢ _
                  -- Pair 0: p0 at o (resPtr - 8)
                  prog_pure_n 3
                  rw [X86.sepConj_comm]
                  refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := arch) (base := pl.atomAddr digitTableAtomId)
                      (dq := .discarded) (bs := digitTableBytes) (idx := 2 * (d % 100000000 / 10000 / 100))
                      ?_ (by rw [hDtLen]; simp only [MemW.bytes]; omega) ?_
                  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, bv64_dt_idx]
                    change arch.symAddr env.toV4 1 + _ = _; rw [hSym1]
                  · prog_pure_n 3
                    change (X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗ X86.ptsTo buf .full bs3) ⊢ _
                    rw [X86.sepConj_comm]
                    refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := arch) (base := buf) (bs := bs3)
                        (idx := o) ?_ (by simp only [MemW.bytes]; omega) ?_
                    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hdl, neg8_eq]
                      rw [bv64_addr_sub buf (off + (decimalLength (d / 100000000) + 8)) 8 (by omega),
                          show off + (decimalLength (d / 100000000) + 8) - 8 = o by omega]
                    · prog_pure_n 2
                      prog_term
                      simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.getD_some, MemW.bytes, encodeLE_decodeLE_digit_pair (d % 100000000 / 10000 / 100) (by omega),
                        hdl, neg8_eq]
                      rw [bv64_addr_sub buf (off + (decimalLength (d / 100000000) + 8)) 8 (by omega),
                          show off + (decimalLength (d / 100000000) + 8) - 8 = o by omega]
                      let bs4 := AtomSep.Pure.writeSlice bs3 o p0
                      have hbs4Len : bs4.length = bs.length := by
                        rw [AtomSep.Pure.writeSlice_length (by simp [p0, pr]; omega), hbs3Len]
                      have hbs4Eq : AtomSep.Pure.writeSlice bs4 off (asc (d / 100000000)) =
                          AtomSep.Pure.writeSlice bs off (asc d) := by
                        have hA3 : AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs (o + 6) p3) (o + 4) p2 =
                            AtomSep.Pure.writeSlice bs (o + 4) (p2 ++ p3) := by
                          simpa [p2, p3, pr, Nat.add_assoc] using writeSlice_append bs p2 p3 (o + 4) (by simp [p2, p3, pr]; omega)
                        have hA2 : AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs (o + 4) (p2 ++ p3)) (o + 2) p1 =
                            AtomSep.Pure.writeSlice bs (o + 2) (p1 ++ (p2 ++ p3)) := by
                          simpa [p1, p2, p3, pr, Nat.add_assoc] using
                            writeSlice_append bs p1 (p2 ++ p3) (o + 2) (by simp [p1, p2, p3, pr]; omega)
                        have hA1 : AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs (o + 2) (p1 ++ (p2 ++ p3))) o p0 =
                            AtomSep.Pure.writeSlice bs o (p0 ++ (p1 ++ (p2 ++ p3))) := by
                          simpa [p0, p1, p2, p3, pr, Nat.add_assoc] using
                            writeSlice_append bs p0 (p1 ++ (p2 ++ p3)) o (by simp [p0, p1, p2, p3, pr]; omega)
                        have hA0 := writeSlice_append bs (asc (d / 100000000)) (p0 ++ p1 ++ p2 ++ p3) off
                          (by rw [← dl_eq]; simp [p0, p1, p2, p3, pr]; omega)
                        rw [← dl_eq] at hA0
                        have hAssoc : p0 ++ (p1 ++ (p2 ++ p3)) = p0 ++ p1 ++ p2 ++ p3 := by simp [List.append_assoc]
                        rw [show bs4 = AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice
                              (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs (o + 6) p3) (o + 4) p2)
                              (o + 2) p1) o p0 from rfl,
                            hA3, hA2, hA1, hAssoc, hA0, ← asc_ge1e8 hdGe1e8]
                      change (X86.ptsTo buf .full bs4 ∗ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes) ⊢ _
                      exact hBlk2 (d / 100000000) bs4 _ (by omega) hbs4Len hbs4Eq (by omega)
  · exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_elim False.elim)

end

end CaseStudies.Ryu.X86
