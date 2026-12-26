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
import VerifiedLibraries.RustStdX86.Generated.RustStdX86StdinCerts
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers

/-!
# Verified UTF-8 Leaves (`VerifiedLibraries.RustStdX86.Proofs.StdinLeaves`)

Placement-generic ProofLib V5 proofs for x86-64 Rust standard library UTF-8 validation leaves:
- `core::str::converts::from_utf8` (`convertsFromUtf8_ascii_fnSpecAt`): ASCII fast path
  returning `Ok(&str)` via sret `(0, dataPtr, len)`.
- `core::str::<str>::from_utf8` (`strFromUtf8_fnSpecAt`): GOT tail-call wrapper forwarding
  to `core::str::converts::from_utf8`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Generated.RustStdX86StdinCerts
open scoped X86.SepNotation

private theorem lookup_ccSysv6Ret2 :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

private theorem entails_lhs_eq {P P' Q : X86.SepProp} (h : P = P') (hQ : P' ⊢ Q) : P ⊢ Q :=
  h ▸ hQ

private theorem sep_ite_bool_split {b : Bool} {P A B : X86.SepProp}
    (hT : b = true → P ⊢ A) (hF : b = false → P ⊢ B) :
    P ⊢ (if b = true then A else B) := by
  cases b
  · simpa using hF rfl
  · simpa using hT rfl

local macro "rw_lhs " "[" rules:Lean.Parser.Tactic.rwRule,* "]" : tactic =>
  `(tactic| (apply entails_lhs_eq; · rw [$rules,*]))

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp, evalCmpPred, L2.cmpPredInvert])

-- ═════════════════════════════════════════════════════════════════════════════
-- Pure Byte-Slice & SWAR Helpers
-- ═════════════════════════════════════════════════════════════════════════════

private theorem leBytes64_word64OfBytesLE {bs : List (BitVec 8)} {off : Nat}
    (h8 : off + 8 ≤ bs.length) :
    AsmCore.leBytes64 (X86.Obj.word64OfBytesLE bs off) = (bs.drop off).take 8 := by
  have hDrop : (bs.drop off).take 8 =
      [bs.getD off 0#8, bs.getD (off + 1) 0#8, bs.getD (off + 2) 0#8, bs.getD (off + 3) 0#8,
       bs.getD (off + 4) 0#8, bs.getD (off + 5) 0#8, bs.getD (off + 6) 0#8, bs.getD (off + 7) 0#8] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      have hi8 : i < 8 := by simpa using hi2
      simp only [List.getElem_take, List.getElem_drop]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i'
      · simp [List.getD, List.getElem?_eq_getElem (show off < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 1 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 2 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 3 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 4 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 5 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 6 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 7 < bs.length by omega)]
      · omega
  rw [hDrop]
  have hByte : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8),
      AsmCore.leBytes64 (((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0))) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
    intro b7 b6 b5 b4 b3 b2 b1 b0
    have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
    have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
    have hOrAdd : ∀ (a b n : Nat), b < 2 ^ n → (a <<< n ||| b) = a * 2 ^ n + b := by
      intro a b n hlt
      rw [← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]
    have hVal : (((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0))).toNat =
        (((((((b7.toNat * 256 + b6.toNat) * 256 + b5.toNat) * 256 + b4.toNat) * 256 +
          b3.toNat) * 256 + b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat) := by
      simp only [BitVec.toNat_append]
      rw [hOrAdd _ _ 8 h6, hOrAdd _ _ 8 h5, hOrAdd _ _ 8 h4,
          hOrAdd _ _ 8 h2, hOrAdd _ _ 8 h1, hOrAdd _ _ 8 h0,
          hOrAdd _ _ (8 + 8 + 8 + 8) (by omega)]
      omega
    simp only [AsmCore.leBytes64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hVal]
        omega
  exact hByte _ _ _ _ _ _ _ _

private theorem ptsTo_split_byte {ptr : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} {cur : Nat}
    (hcur : cur < bs.length) (hNoWrap : bs.length < 2 ^ 64) :
    X86.ptsTo ptr dq bs =
      (X86.ptsTo (ptr + BitVec.ofNat 64 cur) dq [bs[cur]'hcur] ∗
       (X86.ptsTo ptr dq (bs.take cur) ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 (cur + 1)) dq (bs.drop (cur + 1)))) := by
  have hEq : bs = bs.take cur ++ ([bs[cur]'hcur] ++ bs.drop (cur + 1)) := by
    rw [List.cons_append, List.nil_append, List.getElem_cons_drop, List.take_append_drop]
  conv => lhs; rw [hEq]
  have h1 := X86.ptsTo_append (addr := ptr) (q := dq)
    (bs1 := bs.take cur) (bs2 := [bs[cur]'hcur] ++ bs.drop (cur + 1)) (by simp; omega)
  have hLen1 : (bs.take cur).length = cur := by simp; omega
  rw [h1, hLen1]
  have h2 := X86.ptsTo_append (addr := ptr + BitVec.ofNat 64 cur) (q := dq)
    (bs1 := [bs[cur]'hcur]) (bs2 := bs.drop (cur + 1)) (by simp; omega)
  rw [h2]
  have hLen2 : ([bs[cur]'hcur] : List (BitVec 8)).length = 1 := rfl
  rw [hLen2, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [X86.sepConj_comm (X86.ptsTo ptr dq (bs.take cur)), X86.sepConj_assoc,
      X86.sepConj_comm (X86.ptsTo (ptr + BitVec.ofNat 64 (cur + 1)) dq (bs.drop (cur + 1)))]

private theorem ptsTo_split_word64 {ptr : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} {cur : Nat}
    (h8 : cur + 8 ≤ bs.length) (hNoWrap : bs.length < 2 ^ 64) :
    X86.ptsTo ptr dq bs =
      (X86.ptsTo (ptr + BitVec.ofNat 64 cur) dq (AsmCore.leBytes64 (X86.Obj.word64OfBytesLE bs cur)) ∗
       (X86.ptsTo ptr dq (bs.take cur) ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 (cur + 8)) dq (bs.drop (cur + 8)))) := by
  have hEq : bs = bs.take cur ++ ((bs.drop cur).take 8 ++ bs.drop (cur + 8)) := by
    rw [show bs.drop (cur + 8) = (bs.drop cur).drop 8 by rw [List.drop_drop, Nat.add_comm],
        List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hEq]
  have h1 := X86.ptsTo_append (addr := ptr) (q := dq)
    (bs1 := bs.take cur) (bs2 := (bs.drop cur).take 8 ++ bs.drop (cur + 8)) (by simp; omega)
  have hLen1 : (bs.take cur).length = cur := by simp; omega
  rw [h1, hLen1]
  have h2 := X86.ptsTo_append (addr := ptr + BitVec.ofNat 64 cur) (q := dq)
    (bs1 := (bs.drop cur).take 8) (bs2 := bs.drop (cur + 8)) (by simp; omega)
  have hLen2 : ((bs.drop cur).take 8).length = 8 := by simp; omega
  rw [h2, hLen2, ← leBytes64_word64OfBytesLE h8]
  simp only [show ptr + BitVec.ofNat 64 cur + BitVec.ofNat 64 8 = ptr + BitVec.ofNat 64 (cur + 8) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  rw [X86.sepConj_comm (X86.ptsTo ptr dq (bs.take cur)), X86.sepConj_assoc,
      X86.sepConj_comm (X86.ptsTo (ptr + BitVec.ofNat 64 (cur + 8)) dq (bs.drop (cur + 8)))]

private theorem mask80_getLsbD_false :
    ∀ k : Fin 64, k.val % 8 ≠ 7 → (0x8080808080808080#64).getLsbD k.val = false := by
  decide

private theorem word64OfBytesLE_ascii_mask {bs : List (BitVec 8)} {off : Nat}
    (hAscii : ∀ b ∈ bs, b.toNat < 0x80) :
    (X86.Obj.word64OfBytesLE bs off &&& 0x8080808080808080#64) = 0#64 := by
  have hGetD : ∀ k : Nat, (bs.getD k 0#8).getLsbD 7 = false := by
    intro k
    by_cases hk : k < bs.length
    · have hlt := hAscii (bs[k]'hk) (List.getElem_mem hk)
      simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
      have hdiv : (bs[k]'hk).toNat / 2 ^ 7 = 0 := by omega
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hMod : i % 8 = 7
  · have hBit : (X86.Obj.word64OfBytesLE bs off).getLsbD i = false := by
      simp only [X86.Obj.word64OfBytesLE, X86.Obj.word32OfBytesLE, BitVec.getLsbD_append]
      have : i = 7 ∨ i = 15 ∨ i = 23 ∨ i = 31 ∨ i = 39 ∨ i = 47 ∨ i = 55 ∨ i = 63 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa using hGetD _
    simp [hBit]
  · simp [mask80_getLsbD_false ⟨i, hi⟩ hMod]

private theorem ascii_byte_slt_zero_false {b : BitVec 8} (hb : b.toNat < 0x80) :
    BitVec.slt b 0#8 = false := by
  simp only [BitVec.slt, BitVec.toInt, decide_eq_false_iff_not]
  have : 2 * b.toNat < 2 ^ 8 := by omega
  simp [this]

private theorem ascii_byte_and_self_slt_zero_false {b : BitVec 8} (hb : b.toNat < 0x80) :
    BitVec.slt (b &&& b) 0#8 = false := by
  rw [BitVec.and_self]; exact ascii_byte_slt_zero_false hb

public section

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. `core::str::converts::from_utf8` (ASCII Fast Path)
-- ═════════════════════════════════════════════════════════════════════════════

/-- `FnSpec` for `core::str::converts::from_utf8(outSretPtr, dataPtr, len)` on ASCII byte slices
    (`∀ b ∈ bs, b.toNat < 0x80`). Writes `Result::Ok(&str)` (`[0, dataPtr, len]`) to `outSretPtr`
    and returns `outSretPtr` in `rax`. -/
@[expose] def convertsFromUtf8AsciiFnSpec (outPtr dataPtr : BitVec 64)
    (dq : AtomSep.Dfrac) (bs : List (BitVec 8))
    (old0 old1 old2 : BitVec 64) (stackNeed : Nat := 24)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := 10
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = outPtr ∧ a1 = dataPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧
            bs.length < 2 ^ 64 ∧ (∀ b ∈ bs, b.toNat < 0x80)⌝ ∗
          X86.ptsTo dataPtr dq bs ∗
          X86.ptsToU64 outPtr .full old0 ∗
          X86.ptsToU64 (outPtr + 8#64) .full old1 ∗
          X86.ptsToU64 (outPtr + 16#64) .full old2
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜∃ rdxVal : BitVec 64, rets = [.int .w64 outPtr, .int .w64 rdxVal]⌝ ∗
        X86.ptsTo dataPtr dq bs ∗
        X86.ptsToU64 outPtr .full 0#64 ∗
        X86.ptsToU64 (outPtr + 8#64) .full dataPtr ∗
        X86.ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 bs.length) }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `core::str::converts::from_utf8` on ASCII byte slices. -/
theorem convertsFromUtf8_ascii_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (outPtr dataPtr : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8))
    (old0 old1 old2 : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8AtomId) ctx
      (convertsFromUtf8AsciiFnSpec outPtr dataPtr dq bs old0 old1 old2 24 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8AtomId
        else pl.atomAddr lanon_d4451b03c4bd50e8970a792d1e55417f_208AtomId
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 24 else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall) lookup_ccSysv6Ret2
      (fun envCtx hSym _ _ => ?_)
    exact rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8LowerCert
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun _ hc => by
          simp [rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8Cert] at hc
        calleeSound := fun _ hc _ _ _ _ => by
          simp [rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8Cert] at hc
        calleeGotSlots := fun _ hc _ => by
          simp [rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8Cert] at hc
        calleeStacks := fun _ hc => by
          simp [rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8Cert] at hc
        dataRefAddrs := fun d hd => by
          simp only [rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8Cert,
            List.mem_singleton] at hd
          subst hd
          exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
        dataRefGotSlots := fun d hd hGot => by
          simp only [rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8Cert,
            List.mem_singleton] at hd
          subst hd; simp at hGot
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6Ret2 fun args => ?_
  dsimp only [convertsFromUtf8AsciiFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2, hLenLt, hAscii⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8Cert.toMidFn.fn.allocas = [] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsTo dataPtr dq bs ∗
      X86.ptsToU64 outPtr .full old0 ∗ X86.ptsToU64 (outPtr + 8#64) .full old1 ∗
      X86.ptsToU64 (outPtr + 16#64) .full old2) ∗ X86.emp) ⊢ _
    rw [X86.sepConj_emp]
    let arch := progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    let fn := rNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8Cert.toMidFn.fn
    let post : List Val → X86.SepProp := fun rets =>
      X86.bupd (X86.emp ∗ (⌜∃ rdxVal : BitVec 64, rets = [.int .w64 outPtr, .int .w64 rdxVal]⌝ ∗
        X86.ptsTo dataPtr dq bs ∗
        X86.ptsToU64 outPtr .full 0#64 ∗
        X86.ptsToU64 (outPtr + 8#64) .full dataPtr ∗
        X86.ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 bs.length)))
    let res : X86.SepProp :=
      X86.ptsTo dataPtr dq bs ∗
      X86.ptsToU64 outPtr .full old0 ∗
      X86.ptsToU64 (outPtr + 8#64) .full old1 ∗
      X86.ptsToU64 (outPtr + 16#64) .full old2
    -- Block 48: write `Ok(&str)` into `outPtr` and return `outPtr`.
    have hBlk48 :
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 48
          [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr] := by
      dsimp only [res, X86.ptsToU64]
      prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      rw [X86.emp_sepConj]
      refine X86.pure_sepConj_intro_left ⟨BitVec.ofNat 64 bs.length, rfl⟩ ?_
      unfold X86.ptsToU64; sep_perm
    -- Shared constants used across Blocks 3..14
    let end16 : BitVec 64 := if bs.length < 15 then 0#64 else BitVec.ofNat 64 (bs.length - 15)
    let alignOff : BitVec 64 := ((dataPtr + 7#64) &&& 0xfffffffffffffff8#64) - dataPtr
    let tblAddr : BitVec 64 := arch.symAddr env.toV4 1
    -- Block 12 tail byte loop: scans `[cur, bs.length)` one ASCII byte at a time -> Block 48.
    have hBlk12 : ∀ (rem cur : Nat) (r9Val : BitVec 64), cur + rem = bs.length → cur < bs.length →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 12
          [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 cur),
           .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr,
           .int .w64 end16, .int .w64 alignOff, .int .w64 r9Val,
           .int .w64 tblAddr, .int .w64 0x8080808080808080#64] := by
      intro rem
      induction rem with
      | zero => intro cur _ hEq hLt; omega
      | succ rem' ih =>
        intro cur r9Val hEq hLt
        dsimp only [res]
        rw_lhs [ptsTo_split_byte hLt hLenLt]
        prog_steps
        rw_lhs [← ptsTo_split_byte hLt hLenLt]
        have hSlt : BitVec.slt (bs[cur]'hLt) 0#8 = false :=
          ascii_byte_slt_zero_false (hAscii _ (List.getElem_mem hLt))
        simp only [hSlt, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        norm_l2
        have hNext64 : BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) := by
          rw [← BitVec.ofNat_add]
        by_cases hNextLt : cur + 1 < bs.length
        · have hCond : (BitVec.ofNat 64 bs.length != BitVec.ofNat 64 (cur + 1)) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro h
            have := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cur + 1 < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt hLenLt] at this
            omega
          simp only [hNext64, hCond, ↓reduceIte]
          exact ih (cur + 1) r9Val (by omega) hNextLt
        · have hCond : (BitVec.ofNat 64 bs.length != BitVec.ofNat 64 (cur + 1)) = false := by
            simp only [bne_eq_false_iff_eq]
            congr 1; omega
          simp only [hNext64, hCond, Bool.false_eq_true, ↓reduceIte]
          prog_steps 2
          exact hBlk48
    -- Block 10 -> Block 48 (or Block 12)
    have hBlk10 : ∀ (cur : Nat) (r9Val : BitVec 64), cur ≤ bs.length →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 10
          [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 cur),
           .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr,
           .int .w64 end16, .int .w64 alignOff, .int .w64 r9Val,
           .int .w64 tblAddr, .int .w64 0x8080808080808080#64] := by
      intro cur r9Val hLe
      prog_steps
      norm_l2
      by_cases hLt : cur < bs.length
      · have hCond : (BitVec.ule (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 cur)) = false := by
          simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show cur < 2 ^ 64 by omega), Nat.mod_eq_of_lt hLenLt]
          omega
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        prog_steps 2
        exact hBlk12 (bs.length - cur) cur r9Val (by omega) hLt
      · have hCond : (BitVec.ule (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 cur)) = true := by
          simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show cur < 2 ^ 64 by omega), Nat.mod_eq_of_lt hLenLt]
          omega
        simp only [hCond, ↓reduceIte]
        prog_steps
        norm_l2
        simp only [hCond, ↓reduceIte]
        exact hBlk48
    -- Block 8 (16-byte ASCII SWAR loop) -> Block 10 -> Block 48
    have hBlk8 : ∀ (rem cur : Nat) (r9Val : BitVec 64), cur + rem = bs.length → cur ≤ bs.length →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 8
          [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 cur),
           .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr,
           .int .w64 end16, .int .w64 alignOff, .int .w64 r9Val,
           .int .w64 tblAddr, .int .w64 0x8080808080808080#64] := by
      intro rem
      induction rem using Nat.strongRecOn with
      | _ rem ih =>
        intro cur r9Val hEq hLe
        prog_steps
        norm_l2
        by_cases h16 : cur + 16 ≤ bs.length
        · have hCond : (BitVec.ule end16 (BitVec.ofNat 64 cur)) = false := by
            have hGe15 : ¬ bs.length < 15 := by omega
            simp only [end16, hGe15, ↓reduceIte, BitVec.ule, decide_eq_false_iff_not,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cur < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show bs.length - 15 < 2 ^ 64 by omega)]
            omega
          simp only [hCond, Bool.false_eq_true, ↓reduceIte]
          dsimp only [res]
          -- Load word at `cur + 8`, then word at `cur`
          prog_steps 3
          norm_l2
          rw_lhs [ptsTo_split_word64 (cur := cur + 8) (by omega) hLenLt]
          rw_lhs [show dataPtr + BitVec.ofNat 64 (cur + 8) =
              dataPtr + BitVec.ofNat 64 cur + 8#64 by
              rw [BitVec.ofNat_add]; bv_omega]
          prog_steps 2
          rw_lhs [show dataPtr + BitVec.ofNat 64 cur + 8#64 =
              dataPtr + BitVec.ofNat 64 (cur + 8) by
              rw [BitVec.ofNat_add]; bv_omega]
          rw_lhs [← ptsTo_split_word64 (cur := cur + 8) (by omega) hLenLt]
          rw_lhs [ptsTo_split_word64 (cur := cur) (by omega) hLenLt]
          prog_steps
          rw_lhs [← ptsTo_split_word64 (cur := cur) (by omega) hLenLt]
          have hMaskZero : ((X86.Obj.word64OfBytesLE bs (cur + 8) |||
              X86.Obj.word64OfBytesLE bs cur) &&& 0x8080808080808080#64) = 0#64 := by
            have hDist : ∀ a b m : BitVec 64, ((a ||| b) &&& m) = ((a &&& m) ||| (b &&& m)) := by
              intro a b m; apply BitVec.eq_of_getLsbD_eq; intro i _
              simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
              cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl
            rw [hDist, word64OfBytesLE_ascii_mask hAscii,
                word64OfBytesLE_ascii_mask hAscii, BitVec.or_zero]
          simp only [hMaskZero, beq_self_eq_true, ↓reduceIte]
          prog_steps_block
          have hAdd16 : BitVec.ofNat 64 cur + 0x10#64 = BitVec.ofNat 64 (cur + 16) := by
            rw [← BitVec.ofNat_add]
          rw [hAdd16]
          exact ih (rem - 16) (by omega) (cur + 16) _ (by omega) (by omega)
        · have hCond : (BitVec.ule end16 (BitVec.ofNat 64 cur)) = true := by
            by_cases hLt15 : bs.length < 15
            · simp [end16, hLt15, BitVec.ule]
            · simp only [end16, hLt15, ↓reduceIte, BitVec.ule, decide_eq_true_eq,
                BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show cur < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show bs.length - 15 < 2 ^ 64 by omega)]
              omega
          simp only [hCond, ↓reduceIte]
          exact hBlk10 cur r9Val hLe
    -- Block 4 (prefix byte loop): scans ASCII bytes until aligned -> Block 8 or Block 48
    have hBlk4 : ∀ (rem cur : Nat) (r9Val : BitVec 64), cur + rem = bs.length → cur < bs.length →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 4
          [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 cur),
           .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr,
           .int .w64 end16, .int .w64 alignOff, .int .w64 r9Val,
           .int .w64 tblAddr, .int .w64 0x8080808080808080#64] := by
      intro rem
      induction rem with
      | zero => intro cur _ hEq hLt; omega
      | succ rem' ih =>
        intro cur r9Val hEq hLt
        dsimp only [res]
        rw_lhs [ptsTo_split_byte hLt hLenLt]
        prog_steps
        rw_lhs [← ptsTo_split_byte hLt hLenLt]
        have hSlt : BitVec.slt (bs[cur]'hLt) 0#8 = false :=
          ascii_byte_slt_zero_false (hAscii _ (List.getElem_mem hLt))
        simp only [hSlt, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        refine sep_ite_bool_split (fun _ => ?_) (fun _ => ?_)
        · -- Aligned: enter Block 8!
          exact hBlk8 (bs.length - cur) cur _ (by omega) (by omega)
        · -- Not aligned: Block 6 increments `cur`, Block 3 checks `cur < len`
          prog_steps
          norm_l2
          have hNext64 : BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) := by
            rw [← BitVec.ofNat_add]
          by_cases hNextLt : cur + 1 < bs.length
          · have hCond : (BitVec.ule (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (cur + 1))) = false := by
              simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show cur + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hLenLt]
              omega
            simp only [hNext64, hCond, Bool.false_eq_true, ↓reduceIte]
            exact ih (cur + 1) _ (by omega) hNextLt
          · have hCond : (BitVec.ule (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (cur + 1))) = true := by
              simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show cur + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hLenLt]
              omega
            simp only [hNext64, hCond, ↓reduceIte]
            exact hBlk48
    -- Entry Block 0
    prog_steps
    by_cases hZero : bs.length = 0
    · have hCond : (BitVec.ofNat 64 bs.length &&& BitVec.ofNat 64 bs.length == 0#64) = true := by
        simp [hZero]
      simp only [hCond, ↓reduceIte]
      exact hBlk48
    · have hCond : (BitVec.ofNat 64 bs.length &&& BitVec.ofNat 64 bs.length == 0#64) = false := by
        rw [BitVec.and_self]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt] at this
        omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      norm_l2
      have hEnd16Eq : (if BitVec.ule 15#64 (BitVec.ofNat 64 bs.length) = true then
          BitVec.ofNat 64 bs.length - 15#64 else 0#64) = end16 := by
        by_cases hLt15 : bs.length < 15
        · have hUle : BitVec.ule 15#64 (BitVec.ofNat 64 bs.length) = false := by
            simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hLenLt]
            omega
          simp [end16, hLt15, hUle]
        · have hUle : BitVec.ule 15#64 (BitVec.ofNat 64 bs.length) = true := by
            simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hLenLt]
            omega
          simp only [end16, hLt15, ↓reduceIte, hUle]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hLenLt, Nat.mod_eq_of_lt (show bs.length - 15 < 2 ^ 64 by omega)]
          omega
      change res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
        (fun o _ => runCfg.onExit o) 4
        [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 0),
         .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr,
         .int .w64 (if BitVec.ule 15#64 (BitVec.ofNat 64 bs.length) = true then
            BitVec.ofNat 64 bs.length - 15#64 else 0#64),
         .int .w64 alignOff, .int .w64 _,
         .int .w64 tblAddr, .int .w64 0x8080808080808080#64]
      rw [hEnd16Eq]
      exact hBlk4 bs.length 0 _ (by omega) (by omega)
  · exact X86.pure_elim False.elim

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. `core::str::<str>::from_utf8` (GOT Tail-Call Wrapper)
-- ═════════════════════════════════════════════════════════════════════════════

/-- Placement-generic proof of `core::str::<str>::from_utf8` (6-byte GOT tail jump forwarding
    any `FnSpec` from `core::str::converts::from_utf8`). -/
theorem strFromUtf8_fnSpecAt {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] (fnSpec : FnSpec)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMNtCs9L9tuJX2du2_4core3stre9from_utf8Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDef : pl.isUndefWeakTarget (.sym convertsFromUtf8Sym false) = false)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym convertsFromUtf8Sym false))
    (hTarget : FnSpecAt runCfg (pl.symAddr convertsFromUtf8Sym) ctx fnSpec) :
    FnSpecAt runCfg (pl.atomAddr rNvMNtCs9L9tuJX2du2_4core3stre9from_utf8AtomId) ctx fnSpec := by
  intro rb retAddr cap hsp hdf hcap
  let base := pl.atomAddr rNvMNtCs9L9tuJX2du2_4core3stre9from_utf8AtomId
  let F : X86.SepProp :=
    tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
    retSlot (rb.readReg64 .rsp) retAddr ∗ stackBytes (rb.readReg64 .rsp) cap ∗
    fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)
  have hdupCode : ctx ⊢ (CodeAtomLoaded rNvMNtCs9L9tuJX2du2_4core3stre9from_utf8Atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCode)
  refine X86.Reaches.mono_pre
    (P' := CodeAtomLoaded rNvMNtCs9L9tuJX2du2_4core3stre9from_utf8Atom pl ∗
      (ctx ∗ X86.regsOwn rb ∗ F))
    (by
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
      dsimp only [F]; sep_perm) ?_
  refine Helpers.reaches_of_codeAtomLoaded fun slice hreal => ?_
  let r : RelocSite :=
    { offset := 2, kind := .gotpcrel, target := .sym convertsFromUtf8Sym false, addend := (-4) }
  have hb : codeAtomRealizesBytes pl base 0
      rNvMNtCs9L9tuJX2du2_4core3stre9from_utf8Atom.bytes slice
      (sortRelocsByOffset rNvMNtCs9L9tuJX2du2_4core3stre9from_utf8Atom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal
    simp only [Bool.and_eq_true] at hreal
    exact hreal.2
  rcases Helpers.codeAtomRealizesBytes_got6 hb (by decide) (by decide) (by decide) (by decide)
    (by decide) (r := r) (by decide) rfl (Or.inr rfl) (by decide) with
    ⟨s1, s2, s3, s4, s5, s6, hsub, hchk⟩
  have hcode : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 0) [s1, s2, s3, s4, s5, s6] := by
    have hs := Helpers.codeAt_atom_subslice hreal (off := 0) (len := 6) (by decide)
    have hsub' : (slice.drop 0).take 6 = [s1, s2, s3, s4, s5, s6] := by simpa [r] using hsub
    rw [hsub'] at hs; exact hs
  have hstep := Helpers.step_got_jmp (cfg := runCfg) (pl := pl) (base := base) (off := 0)
    (r := r) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (rb := rb)
    (hNoExt _) rfl hDef rfl rfl hchk
  have htgt : pl.codeTargetBase r.target = pl.symAddr convertsFromUtf8Sym := by
    simp [r, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hDef]
  rw [htgt] at hstep
  have hdupGot : ctx ⊢ (ctx ∗ GotSlotFrozen pl (.sym convertsFromUtf8Sym false)) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right _ hGot)
  have hTargetInst := hTarget rb retAddr cap hsp hdf hcap
  have hBaseZero : base + BitVec.ofNat 64 0 = base := BitVec.add_zero base
  rw [hBaseZero] at hstep hcode
  refine X86.Reaches.mono_pre
    (P' := (X86.codeAt base [s1, s2, s3, s4, s5, s6] ∗
      GotSlotFrozen pl (.sym convertsFromUtf8Sym false) ∗ X86.regsOwn rb) ∗ (ctx ∗ F))
    (by
      refine X86.Entails.trans (X86.sepConj_mono hcode (X86.sepConj_mono_left _ hdupGot)) ?_
      sep_perm) ?_
  refine X86.Reaches.bind_at (nextPc := pl.symAddr convertsFromUtf8Sym)
    (Q := (GotSlotFrozen pl (.sym convertsFromUtf8Sym false) ∗ X86.regsOwn rb) ∗ (ctx ∗ F))
    (X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) (X86.Reaches.frame (ctx ∗ F) hstep)) ?_
  refine X86.Reaches.mono_pre (P' := ctx ∗ X86.regsOwn rb ∗ F) (by
    refine X86.Entails.trans (by sep_perm :
      ((GotSlotFrozen pl (.sym convertsFromUtf8Sym false) ∗ X86.regsOwn rb) ∗ (ctx ∗ F)) ⊢
      ((ctx ∗ X86.regsOwn rb ∗ F) ∗ GotSlotFrozen pl (.sym convertsFromUtf8Sym false))) ?_
    exact X86.sepConj_elim_left _ _) ?_
  exact X86.Reaches.mono_pre (by dsimp only [F]; sep_perm) hTargetInst

end

end VerifiedLibraries.RustStdX86
