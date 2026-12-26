/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Proofs.Containers.StdExceptAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdExceptEhAtoms

import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.V5
import ProofLib.Core.BV.Solve
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.RuntimeErrorCtorDecomp
import VerifiedLibraries.Libcxx.Generated.RuntimeErrorCtorEhDecomp

/-!
# LLVM `libc++` `std::runtime_error::runtime_error(const char*)` Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StdExceptCtor`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs (`FnSpecAt`, `AbiCallOk`, and
`@[fn_spec]` symbol theorems) for LLVM `22.1.8` `libc++` `std::runtime_error(const char*)`
(`_ZNSt13runtime_errorC2EPKc` / `_ZNSt13runtime_errorC1EPKc`), parametric in the heap/allocator
representation `(heapPre, heapPost, block)` and `newStack`:

1. **`-fno-exceptions`** (`stdexcept_std_runtime_error_runtime_errorAtom`, `104` B, `26` insns,
   `frameSize = 48`, `5` relocs: `_ZTVSt13runtime_error + 16`, `strlen`, `_Znwm`, `memcpy`),
   exporting `std_runtime_error_ctor_fnSpecAt`, `std_runtime_error_ctor_abi_ok`, and
   `@[fn_spec "_ZNSt13runtime_errorC2EPKc"]` / `@[fn_spec "_ZNSt13runtime_errorC1EPKc"]`.
2. **`-fexceptions` canonical byte-matched template** (`runtimeErrorCtorEhCanonAtom` from
   `VerifiedLibraries.Libcxx.Proofs.Runtime.StdExceptEhAtoms`, `124` B, `31` insns, `frameSize = 48`,
   with dead cold unwind landing pad at `+0x68..+0x78`), exporting
   `libcxx_runtime_error_ctor_eh_fnSpecAt`, `libcxx_runtime_error_ctor_eh_abi_ok`, and symbol-addressed
   C2/C1 wrappers for any `atom : CodeAtom` satisfying `isRuntimeErrorCtorEhAtom atom = true`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.RuntimeErrorCtorDecomp
open VerifiedLibraries.Libcxx.Generated.RuntimeErrorCtorEhDecomp

/-! ## 1. Public Specifications -/

public section

/-- Minimal exact-size `operator new(size_t)` (`_Znwm`) `AbiSpec` sufficient for
    `std::runtime_error(const char*)`: allocates `sz` uninitialized bytes aligned to `16`,
    transforming `heapPre` into `heapPost` and yielding `block raw sz`. -/
@[expose] def runtimeErrorNewSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (sz newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 sz⌝ ∗ heapPre
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + sz ≤ USER_VA_LIMIT ∧
      rb'.x0.toNat + sz ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 sz ∗
    block rb'.x0 sz ∗
    heapPost

/-- V2 `CallSpec` for `std::runtime_error::runtime_error(const char*)`
    (`_ZNSt13runtime_errorC2EPKc` / `C1`, `stackNeed := newStack + 48`).
    Parametric in `(heapPre, heapPost, block)` so callers can instantiate with any verified
    allocator contract. -/
@[expose] def runtimeErrorCtorCallSpec (pl : LinkPlacement)
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (newStack : Nat) (dq : Dfrac) (s pad : List (BitVec 8)) : CallSpec :=
  .fn2_void (stackNeed := newStack + 48)
    (pre := fun objPtr cstrPtr =>
      ⌜objPtr.toNat + 16 ≤ 2 ^ 64 ∧
        strlenAlignedTailOk cstrPtr s pad ∧
        s.length + 25 < 2 ^ 64⌝ ∗
      ptsToUninit objPtr 16 ∗
      ptsTo cstrPtr dq (s ++ [0#8] ++ pad) ∗
      heapPre)
    (post := fun objPtr cstrPtr =>
      (∃ₛ msgPtr : BitVec 64,
        RuntimeErrorAt pl objPtr msgPtr ∗
        LibcppRefstringAt block msgPtr 0#32 s) ∗
      ptsTo cstrPtr dq (s ++ [0#8] ++ pad) ∗
      heapPost)

/-- `AbiSpec` for `std::runtime_error::runtime_error(const char*)`
    (`_ZNSt13runtime_errorC2EPKc` / `C1`, `stackNeed := newStack + 48`). -/
@[expose] def runtimeErrorCtorSpec (pl : LinkPlacement)
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (newStack : Nat) (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec :=
  (runtimeErrorCtorCallSpec pl heapPre heapPost block newStack dq s pad).toAbiSpec

end

/-! ## 2. Private V5 Environment & Arithmetic Helpers -/

private def runtimeErrorCtorSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64
  | 0 => pl.symAddr "_ZTVSt13runtime_error" + 16#64
  | 1 => pl.symAddr "strlen"
  | 2 => pl.symAddr "_Znwm"
  | 3 => pl.symAddr "memcpy"
  | _ => entry

private def runtimeErrorCtorStackOf (newStack : Nat) : SymId → Nat
  | 1 => 0
  | 2 => newStack
  | 3 => 0
  | _ => newStack + 48

private def runtimeErrorCtorExt (pl : LinkPlacement) (entry : BitVec 64)
    (ccTable : CallConvTable Arm64Loc)
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (s pad : List (BitVec 8)) : Arm64EnvCtx :=
  let base := Arm64EnvCtx.empty (runtimeErrorCtorSymAddr pl entry) ccTable
  let v4Strlen : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 1
      (fun xs => match xs with
        | [ptr] => ⌜strlenAlignedTailOk ptr s pad⌝ ∗ ptsTo ptr dq (s ++ [0#8] ++ pad)
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [ptr], [len] => ⌜len = BitVec.ofNat 64 s.length⌝ ∗ ptsTo ptr dq (s ++ [0#8] ++ pad)
        | _, _ => ⌜False⌝)
  let v4New : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 1
      (fun xs => match xs with
        | [sz] => ⌜sz = BitVec.ofNat 64 (s.length + 25)⌝ ∗ heapPre
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [raw] =>
            ⌜raw ≠ 0#64 ∧ raw.toNat % 16 = 0 ∧
              raw.toNat + (s.length + 25) ≤ USER_VA_LIMIT ∧
              raw.toNat + (s.length + 25) ≤ 2 ^ 64⌝ ∗
            ptsToUninit raw (s.length + 25) ∗
            block raw (s.length + 25) ∗
            heapPost
        | _ => ⌜False⌝)
  let v4Memcpy : V4CallSpec SepProp :=
    mkV4GprSpec 2 3 1
      (fun xs => match xs with
        | [dst, src, n] =>
            ⌜n = BitVec.ofNat 64 (s.length + 1) ∧
              s.length + 1 < 2 ^ 64 ∧
              dst.toNat + (s.length + 1) ≤ 2 ^ 64 ∧
              src.toNat + (s.length + 1) ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst (s.length + 1) ∗
            ptsTo src dq (s ++ [0#8])
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [dst, src, _], [ret] =>
            ptsTo dst .full (s ++ [0#8]) ∗
            ptsTo src dq (s ++ [0#8]) ∗
            ⌜ret = dst⌝
        | _, _ => ⌜False⌝)
  ((base.withCall 1 1 v4Strlen).withCall 2 1 v4New).withCall 3 2 v4Memcpy

private theorem runtimeErrorCtorExt_sound {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entry : BitVec 64} {ccTable : CallConvTable Arm64Loc}
    (hLk1 : ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false))
    (hLk2 : ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false))
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {newStack : Nat} {dq : Dfrac} {s pad : List (BitVec 8)}
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (runtimeErrorNewSpec heapPre heapPost block (s.length + 25) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8]))) :
    Arm64ExtSound onExit ctx
      (runtimeErrorCtorExt pl entry ccTable heapPre heapPost block dq s pad)
      (runtimeErrorCtorStackOf newStack) .sysv := by
  unfold runtimeErrorCtorExt
  refine arm64ExtSound_withCall_abiCallOk_gpr (sym := 3)
    (arm64ExtSound_withCall_abiCallOk_gpr (sym := 2)
      (arm64ExtSound_withCall_abiCallOk_gpr (sym := 1)
        (arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
          (runtimeErrorCtorSymAddr pl entry) ccTable (runtimeErrorCtorStackOf newStack))
        hLk1 (Nat.le_refl 0)
        (fun rb => by
          dsimp only [aapcs64GprVals, strlenAlignedCallSpec, CallSpec.toAbiSpec, CallSpec.fn1,
            CallSpec.a64, CallSpec.listGetD, AbiVal.as64, CallSig.readArgs, CallSig.c, List.map]
          exact Entails.refl _)
        (fun rb rb' => by
          dsimp only [aapcs64GprVals, strlenAlignedCallSpec, CallSpec.toAbiSpec, CallSpec.fn1,
            CallSpec.a64, CallSpec.listGetD, AbiVal.as64, CallSig.readArgs, CallSig.readRets,
            CallSig.c, List.map]
          exact Entails.refl _)
        hstrlen)
      hLk1 (Nat.le_refl newStack)
      (fun rb => by
        dsimp only [aapcs64GprVals, runtimeErrorNewSpec]
        exact Entails.refl _)
      (fun rb rb' => by
        dsimp only [aapcs64GprVals, runtimeErrorNewSpec]
        exact Entails.refl _)
      hnew)
    hLk2 (Nat.le_refl 0)
    (fun rb => by
      dsimp only [aapcs64GprVals, memcpyUninitSpec]
      refine pure_sepConj_elim_left fun ⟨hn, hlt, hd, hs⟩ => ?_
      have hToNat : rb.x2.toNat = s.length + 1 := by
        rw [hn, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
      rw [hToNat]
      exact pure_sepConj_intro_left ⟨by simp, hd, hs⟩ (Entails.refl _))
    (fun rb rb' => by
      dsimp only [aapcs64GprVals, memcpyUninitSpec]
      exact Entails.refl _)
    hmemcpy

private theorem runtimeErrorCtorExt_symAddr (pl : LinkPlacement) (entry : BitVec 64)
    (ccTable : CallConvTable Arm64Loc)
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (s pad : List (BitVec 8)) (sym : SymId) :
    (runtimeErrorCtorExt pl entry ccTable heapPre heapPost block dq s pad).symAddr sym =
      runtimeErrorCtorSymAddr pl entry sym := rfl

private theorem ptsToUninit_split_refstring (raw : BitVec 64) {n : Nat} (hn : n + 25 < 2 ^ 64) :
    ptsToUninit raw (n + 25) =
      (ptsToUninit raw 8 ∗
       ptsToUninit (raw + 8#64) 8 ∗
       ptsToUninit (raw + 16#64) 4 ∗
       ptsToUninit (raw + 20#64) 4 ∗
       ptsToUninit (raw + 24#64) (n + 1)) := by
  have h1 : n + 25 = 8 + (n + 17) := by omega
  have h2 : n + 17 = 8 + (n + 9) := by omega
  have h3 : n + 9 = 4 + (n + 5) := by omega
  have h4 : n + 5 = 4 + (n + 1) := by omega
  rw [h1, ptsToUninit_split raw 8 (n + 17) (by omega)]
  rw [h2, ptsToUninit_split (raw + 8#64) 8 (n + 9) (by omega)]
  rw [show (raw + 8#64) + BitVec.ofNat 64 8 = raw + 16#64 by bv_omega]
  rw [h3, ptsToUninit_split (raw + 16#64) 4 (n + 5) (by omega)]
  rw [show (raw + 16#64) + BitVec.ofNat 64 4 = raw + 20#64 by bv_omega]
  rw [h4, ptsToUninit_split (raw + 20#64) 4 (n + 1) (by omega)]
  rw [show (raw + 20#64) + BitVec.ofNat 64 4 = raw + 24#64 by bv_omega]

private theorem bv64_add_24_sub_24 (raw : BitVec 64) :
    (raw + 24#64) - 24#64 = raw := by
  bv_omega

private theorem bv64_ofNat_add_25 (n : Nat) :
    BitVec.ofNat 64 n + 0x19#64 = BitVec.ofNat 64 (n + 25) := by
  rw [show (0x19#64 : BitVec 64) = BitVec.ofNat 64 25 from rfl, ← BitVec.ofNat_add]

private theorem bv64_ofNat_add_1 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

private theorem bv64_toNat_add24_le {raw : BitVec 64} {n : Nat}
    (h : raw.toNat + (n + 25) ≤ 2 ^ 64) :
    (raw + 24#64).toNat + (n + 1) ≤ 2 ^ 64 := by
  have h24 : (raw + 24#64).toNat = raw.toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem ptsTo_cstr_split (cstrPtr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (hTail : strlenAlignedTailOk cstrPtr s pad) :
    ptsTo cstrPtr dq (s ++ [0#8] ++ pad) =
      (ptsTo cstrPtr dq (s ++ [0#8]) ∗
       ptsTo (cstrPtr + BitVec.ofNat 64 (s.length + 1)) dq pad) := by
  have hLen : (s ++ [0#8]).length = s.length + 1 := by simp
  have hBnd : (s ++ [0#8]).length + pad.length ≤ 2 ^ 64 := by
    have := hTail.2.1; simp; omega
  rw [ptsTo_append hBnd, hLen]

private theorem runtimeErrorCtor_body_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64} {ccTable : CallConvTable Arm64Loc}
    {fn : V4Fn}
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {newStack : Nat} {dq : Dfrac} {s pad : List (BitVec 8)}
    (hFn : fn = runtimeErrorCtor_l2 ∨ fn = runtimeErrorCtorEh_l2) :
    ∀ args,
      (V4CallSpec.ofCallSpecExact 0 2 0
        (runtimeErrorCtorCallSpec pl heapPre heapPost block newStack dq s pad)).pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 4 { fn := fn, cc := 0 })
        (runtimeErrorCtorExt pl entry ccTable heapPre heapPost block dq s pad)
        { tlsBase := 0#64 } (fun o _ => onExit o) 4 0 args
        ((V4CallSpec.ofCallSpecExact 0 2 0
          (runtimeErrorCtorCallSpec pl heapPre heapPost block newStack dq s pad)).post args) := by
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, runtimeErrorCtorCallSpec, CallSpec.fn2_void]
  refine matchGprList_elim2 (Q := fun a =>
    wpProgCall arm64V4Arch .erased
      (MidProg.add MidProg.empty 4 { fn := fn, cc := 0 })
      (runtimeErrorCtorExt pl entry ccTable heapPre heapPost block dq s pad)
      { tlsBase := 0#64 } (fun o _ => onExit o) 4 0 a
      (fun rets => matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
        (∃ₛ msgPtr : BitVec 64,
          RuntimeErrorAt pl (CallSpec.a64 (xs.map AbiVal.gpr) 0) msgPtr ∗
          LibcppRefstringAt block msgPtr 0#32 s) ∗
        ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 1) dq (s ++ [0#8] ++ pad) ∗
        heapPost))
    fun objPtr cstrPtr => ?_
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  refine pure_sepConj_elim_left fun ⟨hObjBnd, hTail, hLen25⟩ => ?_
  rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_split objPtr 8 8 (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl]
  rcases hFn with rfl | rfl <;> (
    prog_inline
    intro ab _
    prog_steps
    -- Call `strlen(cstrPtr)`
    prog_ext_call! => len
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hLenEq => ?_
    subst hLenEq
    prog_steps
    -- Call `_Znwm(s.length + 25)`
    rw [bv64_ofNat_add_25]
    prog_ext_call! => raw
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hRawNz, hRawAlign, hRawVa, hRawBnd⟩ => ?_
    rw [ptsToUninit_split_refstring raw hLen25]
    rw [ptsTo_cstr_split cstrPtr dq s pad hTail]
    prog_steps
    -- Call `memcpy(raw + 24, cstrPtr, s.length + 1)`
    rw [bv64_ofNat_add_1]
    have hMemcpyBnd : BitVec.ofNat 64 (s.length + 1) = BitVec.ofNat 64 (s.length + 1) ∧
        s.length + 1 < 2 ^ 64 ∧
        (raw + 24#64).toNat + (s.length + 1) ≤ 2 ^ 64 ∧
        cstrPtr.toNat + (s.length + 1) ≤ 2 ^ 64 :=
      ⟨rfl, by omega, bv64_toNat_add24_le hRawBnd, by have := hTail.2.1; omega⟩
    prog_ext_call! => memcpyRet
    prog_steps
    dsimp only [matchGprList]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (raw + 24#64)))
    unfold RuntimeErrorAt LibcppRefstringAt ptsToU64 ptsToU32
    rw [bv64_add_24_sub_24]
    have hDrop :
        (ptsTo (raw + 24#64) .full (s ++ [0#8]) ∗ ptsTo cstrPtr dq (s ++ [0#8]) ∗
          ⌜memcpyRet = raw + 24#64⌝) ⊢
        (ptsTo (raw + 24#64) .full (s ++ [0#8]) ∗ ptsTo cstrPtr dq (s ++ [0#8])) := by
      refine sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_)
      rw [sepConj_emp]; exact Entails.refl _
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hDrop)) ?_
    change (ptsTo (objPtr + 8#64) .full (AsmCore.leBytes64 (raw + 24#64)) ∗
       (ptsTo (raw + 24#64) .full (s ++ [0#8]) ∗ ptsTo cstrPtr dq (s ++ [0#8])) ∗
       ptsTo (raw + 16#64) .full (AsmCore.leBytes32 0#32) ∗
       ptsTo (raw + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 s.length)) ∗
       ptsTo raw .full (AsmCore.leBytes64 (BitVec.ofNat 64 s.length)) ∗
       (ptsToUninit (raw + 20#64) 4 ∗ block raw (s.length + 25) ∗ heapPost) ∗
       ptsTo (cstrPtr + BitVec.ofNat 64 (s.length + 1)) dq pad ∗
       ptsTo objPtr .full (AsmCore.leBytes64 (pl.symAddr "_ZTVSt13runtime_error" + 16#64))) ⊢ _
    refine Entails.trans ?_ (by sep_perm :
      (⌜raw ≠ 0#64 ∧ raw.toNat % 16 = 0 ∧ 0#8 ∉ s ∧
        raw.toNat + (s.length + 25) ≤ USER_VA_LIMIT ∧
        raw.toNat + (s.length + 25) ≤ 2 ^ 64⌝ ∗
       ptsTo objPtr .full (AsmCore.leBytes64 (pl.symAddr "_ZTVSt13runtime_error" + 16#64)) ∗
       ptsTo (objPtr + 8#64) .full (AsmCore.leBytes64 (raw + 24#64)) ∗
       ptsTo raw .full (AsmCore.leBytes64 (BitVec.ofNat 64 s.length)) ∗
       ptsTo (raw + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 s.length)) ∗
       ptsTo (raw + 16#64) .full (AsmCore.leBytes32 0#32) ∗
       ptsToUninit (raw + 20#64) 4 ∗
       ptsTo (raw + 24#64) .full (s ++ [0#8]) ∗
       block raw (s.length + 25) ∗
       ptsTo cstrPtr dq (s ++ [0#8]) ∗
       ptsTo (cstrPtr + BitVec.ofNat 64 (s.length + 1)) dq pad ∗
       heapPost) ⊢ _)
    exact pure_sepConj_intro_left ⟨hRawNz, hRawAlign, hTail.1, hRawVa, hRawBnd⟩ (by sep_perm)
  )

/-! ## 3. `-fno-exceptions` `std::runtime_error(const char*)` Proofs (`LibcxxAtoms`) -/

private theorem runtimeErrorCtor_cc_eq :
    runtimeErrorCtor_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem runtimeErrorCtor_lk0 :
    runtimeErrorCtor_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem runtimeErrorCtor_lk1 :
    runtimeErrorCtor_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem runtimeErrorCtor_lk2 :
    runtimeErrorCtor_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem runtimeErrorCtor_frame_eq :
    runtimeErrorCtor_hints.frameSize = 48 := by decide

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for `-fno-exceptions`
    `std::runtime_error::runtime_error(const char*)`
    (`stdexcept_std_runtime_error_runtime_errorAtom`, `104` B, `26` insns). -/
theorem std_runtime_error_ctor_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {newStack : Nat} {dq : Dfrac} {s pad : List (BitVec 8)}
    (hCode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_errorAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stdexcept_std_runtime_error_runtime_errorAtom pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (runtimeErrorNewSpec heapPre heapPost block (s.length + 25) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr stdexcept_std_runtime_error_runtime_errorAtom.id)
      (runtimeErrorCtorCallSpec pl heapPre heapPost block newStack dq s pad) := by
  let entry := pl.atomAddr stdexcept_std_runtime_error_runtime_errorAtom.id
  let ext := runtimeErrorCtorExt pl entry runtimeErrorCtor_ccTable heapPre heapPost block dq s pad
  let stackOf := runtimeErrorCtorStackOf newStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    runtimeErrorCtorExt_sound runtimeErrorCtor_lk1 runtimeErrorCtor_lk2 hstrlen hnew hmemcpy
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (sym' : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf sym') .sysv = some sig' →
        envCtx.calls sym' cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr sym') (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 4) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 4) .sysv runtimeErrorCtor_l2 := by
    intro envCtx hSymAddr _ _ hEnvCalls
    have hLo := runtimeErrorCtor_lowerSoundWith onExit pl ctx envCtx newStack
      (fun d => stackOf d.sym) hCode hVen
      (fun d hd => by
        simp only [runtimeErrorCtor_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> simp [stackOf, runtimeErrorCtorStackOf])
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [runtimeErrorCtor_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 1 1 calleeCc sig spec hLk hSig hCall
          simpa [ext, runtimeErrorCtorExt_symAddr, runtimeErrorCtorSymAddr,
            LinkPlacement.resolveTarget] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 2 1 calleeCc sig spec hLk hSig hCall
          simpa [ext, runtimeErrorCtorExt_symAddr, runtimeErrorCtorSymAddr,
            LinkPlacement.resolveTarget] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 3 2 calleeCc sig spec hLk hSig hCall
          simpa [ext, runtimeErrorCtorExt_symAddr, runtimeErrorCtorSymAddr,
            LinkPlacement.resolveTarget] using hSpec)
      (fun desc hMem => by
        simp only [runtimeErrorCtor_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        rw [hSymAddr]
        rfl)
    have hSnEq : runtimeErrorCtor_hints.frameSize + newStack = stackOf 4 := by
      rw [runtimeErrorCtor_frame_eq]; simp [stackOf, runtimeErrorCtorStackOf]; omega
    simpa [runtimeErrorCtor_cc_eq, hSnEq, ext, runtimeErrorCtorExt_symAddr,
      runtimeErrorCtorSymAddr, entry] using hLo.forget
  exact fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := newStack + 48)
    (fn := runtimeErrorCtor_l2)
    (spec := runtimeErrorCtorCallSpec pl heapPre heapPost block newStack dq s pad)
    hExt runtimeErrorCtor_lk0 rfl (Nat.le_refl _) hLower
    (runtimeErrorCtor_body_wp (Or.inl rfl))

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for `-fno-exceptions`
    `std::runtime_error::runtime_error(const char*)`
    (`stdexcept_std_runtime_error_runtime_errorAtom`). -/
theorem std_runtime_error_ctor_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {newStack : Nat} {dq : Dfrac} {s pad : List (BitVec 8)}
    (hCode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_errorAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stdexcept_std_runtime_error_runtime_errorAtom pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (runtimeErrorNewSpec heapPre heapPost block (s.length + 25) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr stdexcept_std_runtime_error_runtime_errorAtom.id) ctx
      (runtimeErrorCtorSpec pl heapPre heapPost block newStack dq s pad) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (std_runtime_error_ctor_fnSpecAt hCode hVen hstrlen hnew hmemcpy)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error::runtime_error(const char*)`
    (C2 base constructor). -/
@[fn_spec "_ZNSt13runtime_errorC2EPKc"]
theorem std_runtime_error_ctor_c2_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {newStack : Nat} {dq : Dfrac} {s pad : List (BitVec 8)}
    (hsym : pl.symAddr "_ZNSt13runtime_errorC2EPKc" =
      pl.atomAddr stdexcept_std_runtime_error_runtime_errorAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_errorAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stdexcept_std_runtime_error_runtime_errorAtom pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (runtimeErrorNewSpec heapPre heapPost block (s.length + 25) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8]))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC2EPKc") ctx
      (runtimeErrorCtorSpec pl heapPre heapPost block newStack dq s pad) :=
  hsym ▸ std_runtime_error_ctor_abi_ok hCode hVen hstrlen hnew hmemcpy

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error::runtime_error(const char*)`
    (C1 complete constructor). -/
@[fn_spec "_ZNSt13runtime_errorC1EPKc"]
theorem std_runtime_error_ctor_c1_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {newStack : Nat} {dq : Dfrac} {s pad : List (BitVec 8)}
    (hsym : pl.symAddr "_ZNSt13runtime_errorC1EPKc" =
      pl.atomAddr stdexcept_std_runtime_error_runtime_errorAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_errorAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stdexcept_std_runtime_error_runtime_errorAtom pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (runtimeErrorNewSpec heapPre heapPost block (s.length + 25) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8]))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC1EPKc") ctx
      (runtimeErrorCtorSpec pl heapPre heapPost block newStack dq s pad) :=
  hsym ▸ std_runtime_error_ctor_abi_ok hCode hVen hstrlen hnew hmemcpy

end

/-! ## 4. `-fexceptions` Canonical Byte-Matched `std::runtime_error(const char*)` Proofs -/

private theorem runtimeErrorCtorEh_cc_eq :
    runtimeErrorCtorEh_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem runtimeErrorCtorEh_lk0 :
    runtimeErrorCtorEh_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem runtimeErrorCtorEh_lk1 :
    runtimeErrorCtorEh_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem runtimeErrorCtorEh_lk2 :
    runtimeErrorCtorEh_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem runtimeErrorCtorEh_frame_eq :
    runtimeErrorCtorEh_hints.frameSize = 48 := by decide

private theorem runtimeErrorCtorEh_pull_atomAddr (pl : LinkPlacement) (atomId : AtomId) :
    (pullPlacement0 pl (stdExceptEhIdMap1 canonRuntimeErrorCtorEhId atomId) id).atomAddr
      runtimeErrorCtorEhCanonAtom.id = pl.atomAddr atomId := by
  simp [pullPlacement0, stdExceptEhIdMap1, runtimeErrorCtorEhCanonAtom, canonRuntimeErrorCtorEhId]

private theorem runtimeErrorCtorEh_pull_symAddr (pl : LinkPlacement) (atomId : AtomId)
    (sym : String) :
    (pullPlacement0 pl (stdExceptEhIdMap1 canonRuntimeErrorCtorEhId atomId) id).symAddr sym =
      pl.symAddr sym := rfl

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for any `-fexceptions`
    `std::runtime_error::runtime_error(const char*)` `CodeAtom` matching
    `runtimeErrorCtorEhCanonAtom` (`isRuntimeErrorCtorEhAtom atom = true`). -/
theorem libcxx_runtime_error_ctor_eh_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {newStack : Nat} {dq : Dfrac} {s pad : List (BitVec 8)}
    (hMatch : isRuntimeErrorCtorEhAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (runtimeErrorNewSpec heapPre heapPost block (s.length + 25) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (runtimeErrorCtorCallSpec pl heapPre heapPost block newStack dq s pad) := by
  let pl' := pullPlacement0 pl (stdExceptEhIdMap1 canonRuntimeErrorCtorEhId atom.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded runtimeErrorCtorEhCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_runtimeErrorCtorEh_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded runtimeErrorCtorEhCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_runtimeErrorCtorEh_match hMatch)
  let entry := pl.atomAddr atom.id
  let ext := runtimeErrorCtorExt pl entry runtimeErrorCtorEh_ccTable heapPre heapPost block dq s pad
  let stackOf := runtimeErrorCtorStackOf newStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    runtimeErrorCtorExt_sound runtimeErrorCtorEh_lk1 runtimeErrorCtorEh_lk2 hstrlen hnew hmemcpy
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (sym' : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf sym') .sysv = some sig' →
        envCtx.calls sym' cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr sym') (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 4) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 4) .sysv runtimeErrorCtorEh_l2 := by
    intro envCtx hSymAddr _ _ hEnvCalls
    have hLo := runtimeErrorCtorEh_lowerSoundWith onExit pl' ctx envCtx newStack
      (fun d => stackOf d.sym) hCode' hVen'
      (fun d hd => by
        simp only [runtimeErrorCtorEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> simp [stackOf, runtimeErrorCtorStackOf])
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [runtimeErrorCtorEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 1 1 calleeCc sig spec hLk hSig hCall
          simpa [ext, runtimeErrorCtorExt_symAddr, runtimeErrorCtorSymAddr,
            LinkPlacement.resolveTarget, pl', runtimeErrorCtorEh_pull_symAddr] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 2 1 calleeCc sig spec hLk hSig hCall
          simpa [ext, runtimeErrorCtorExt_symAddr, runtimeErrorCtorSymAddr,
            LinkPlacement.resolveTarget, pl', runtimeErrorCtorEh_pull_symAddr] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 3 2 calleeCc sig spec hLk hSig hCall
          simpa [ext, runtimeErrorCtorExt_symAddr, runtimeErrorCtorSymAddr,
            LinkPlacement.resolveTarget, pl', runtimeErrorCtorEh_pull_symAddr] using hSpec)
      (fun desc hMem => by
        simp only [runtimeErrorCtorEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        rw [hSymAddr]
        rfl)
    have hEntryEq : pl'.atomAddr runtimeErrorCtorEhCanonAtom.id = ext.symAddr 4 :=
      runtimeErrorCtorEh_pull_atomAddr pl atom.id
    have hSnEq : runtimeErrorCtorEh_hints.frameSize + newStack = stackOf 4 := by
      rw [runtimeErrorCtorEh_frame_eq]; simp [stackOf, runtimeErrorCtorStackOf]; omega
    simpa [hEntryEq, runtimeErrorCtorEh_cc_eq, hSnEq] using hLo.forget
  exact fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := newStack + 48)
    (fn := runtimeErrorCtorEh_l2)
    (spec := runtimeErrorCtorCallSpec pl heapPre heapPost block newStack dq s pad)
    hExt runtimeErrorCtorEh_lk0 rfl (Nat.le_refl _) hLower
    (runtimeErrorCtor_body_wp (Or.inr rfl))

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for any `-fexceptions`
    `std::runtime_error::runtime_error(const char*)` `CodeAtom` matching
    `runtimeErrorCtorEhCanonAtom` (`isRuntimeErrorCtorEhAtom atom = true`). -/
theorem libcxx_runtime_error_ctor_eh_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {newStack : Nat} {dq : Dfrac} {s pad : List (BitVec 8)}
    (hMatch : isRuntimeErrorCtorEhAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (runtimeErrorNewSpec heapPre heapPost block (s.length + 25) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (runtimeErrorCtorSpec pl heapPre heapPost block newStack dq s pad) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_runtime_error_ctor_eh_fnSpecAt hMatch hCode hVen hstrlen hnew hmemcpy)

/-- Symbol-addressed C2 base constructor theorem for any `-fexceptions` `CodeAtom` matching
    `runtimeErrorCtorEhCanonAtom`. -/
theorem libcxx_runtime_error_ctor_eh_c2_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {newStack : Nat} {dq : Dfrac} {s pad : List (BitVec 8)}
    (hsym : pl.symAddr "_ZNSt13runtime_errorC2EPKc" = pl.atomAddr atom.id)
    (hMatch : isRuntimeErrorCtorEhAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (runtimeErrorNewSpec heapPre heapPost block (s.length + 25) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8]))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC2EPKc") ctx
      (runtimeErrorCtorSpec pl heapPre heapPost block newStack dq s pad) :=
  hsym ▸ libcxx_runtime_error_ctor_eh_abi_ok hMatch hCode hVen hstrlen hnew hmemcpy

/-- Symbol-addressed C1 complete constructor theorem for any `-fexceptions` `CodeAtom` matching
    `runtimeErrorCtorEhCanonAtom`. -/
theorem libcxx_runtime_error_ctor_eh_c1_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {newStack : Nat} {dq : Dfrac} {s pad : List (BitVec 8)}
    (hsym : pl.symAddr "_ZNSt13runtime_errorC1EPKc" = pl.atomAddr atom.id)
    (hMatch : isRuntimeErrorCtorEhAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (runtimeErrorNewSpec heapPre heapPost block (s.length + 25) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8]))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC1EPKc") ctx
      (runtimeErrorCtorSpec pl heapPre heapPost block newStack dq s pad) :=
  hsym ▸ libcxx_runtime_error_ctor_eh_abi_ok hMatch hCode hVen hstrlen hnew hmemcpy

end

end VerifiedLibraries.Libcxx
