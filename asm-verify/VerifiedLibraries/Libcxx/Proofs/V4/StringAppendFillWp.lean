/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Generated.StringAppendFillDecomp
public import VerifiedLibraries.Libcxx.Proofs.V4.StringAssignExtWp
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Core.Pure.Bytes
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Tier-0 (`MidProg`) WP Proof for `basic_string<char>::append(size_t, char)`

Proves the complete V5 `wpProgCall` body theorem for `stringAppendFill_l2` (from generated
`StringAppendFillDecomp`) across all five paths (`count = 0` no-op return, SSO in-place fill,
Long in-place fill, SSO-to-Long growth, and Long-to-Long growth with `_ZdlPvm`), reusing the
shared V5 string WP infrastructure from `StringAssignExtWp`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open Generated.StringAppendFillDecomp

/-! ## 1. Public `MidProg` & `memset` V5 Callee Adapter -/

public section

/-- Single-function V5 `MidProg` containing `stringAppendFill_l2` at `sym = 4`, `cc = 0`. -/
@[expose] def appendFillProg : MidProg :=
  MidProg.add MidProg.empty 4 { fn := stringAppendFill_l2, cc := 0 }

/-- V5 `V4CallSpec` for `memset(dst, c, n)` (`3` args, `1` ret). -/
@[expose] def memsetV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun
      | [dst, _, len] =>
          ⌜dst.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst len.toNat
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, c, len], [rv] =>
          ptsTo dst .full (List.replicate len.toNat (c.truncate 8)) ∗ ⌜rv = dst⌝
      | _, _ => ⌜False⌝)

/-- Lift an `AbiCallOk` proof for `memsetUninitSpec` to a V5 `FnSpecAt` for `memsetV4Spec`. -/
theorem fnSpecAt_memsetV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (hOk : AbiCallOk onExit entry ctx memsetUninitSpec) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) memsetV4Spec) :=
  fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 0)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

end -- public section

/-! ## 2. Pure BitVec & Memory Helpers -/

private theorem ssoBytes24_word0_len {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ((Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) >>> 1) &&& 0x7f#64 =
      BitVec.ofNat 64 bs.length := by
  have hb0_byte : (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).truncate 8 =
      BitVec.ofNat 8 (bs.length * 2) := ssoBytes24_word0_trunc8 hlen hslack
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases hi7 : i < 7
  · have hm : (0x7f#64 : BitVec 64).getLsbD i = true := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hex := congrArg (fun b => b.getLsbD (i + 1)) hb0_byte
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, show i + 1 < 8 by omega,
      decide_true, Bool.true_and] at hex
    rw [show 1 + i = i + 1 by omega, hex, hm, Bool.and_true]
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
        Nat.pow_succ, Nat.mul_div_mul_right _ _ (by omega : 0 < 2)]
  · have hm : (0x7f#64 : BitVec 64).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 128 ≤ 2 ^ i := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 7 ≤ i)
      have hdiv : 127 % 2 ^ 64 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    have hrhs : (BitVec.ofNat 64 bs.length).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 128 ≤ 2 ^ i := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 7 ≤ i)
      have hdiv : bs.length % 2 ^ 64 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    rw [hm, Bool.and_false, hrhs]

private theorem sso_w0_trunc32_and1 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).truncate 32 &&& 1#32 = 0#32 := by
  have h0 := ssoBytes24_word0_and1 hlen hslack
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  cases i with
  | zero =>
    have hb := congrArg (fun v => v.getLsbD 0) h0
    simp only [BitVec.getLsbD_and, show (1#64 : BitVec 64).getLsbD 0 = true from rfl,
      show (0#64 : BitVec 64).getLsbD 0 = false from rfl, Bool.and_true] at hb
    simpa [BitVec.getLsbD_eq_getElem] using hb
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 32 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

private theorem long_w0_trunc32_and1 (cap : Nat) :
    (BitVec.ofNat 64 cap ||| 1#64).truncate 32 &&& 1#32 = 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 32 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

private theorem sso_w0Low8_and1 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ((Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).truncate 32 &&& 0xff#32) &&& 1#32 = 0#32 := by
  rw [BitVec.and_assoc, show (0xff#32 : BitVec 32) &&& 1#32 = 1#32 from rfl]
  exact sso_w0_trunc32_and1 hlen hslack

private theorem long_w0Low8_and1 (cap : Nat) :
    ((BitVec.ofNat 64 cap ||| 1#64).truncate 32 &&& 0xff#32) &&& 1#32 = 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 32 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

private theorem trunc8_zext32_trunc32 (c : BitVec 64) :
    ((c.truncate 32).zeroExtend 64).truncate 8 = c.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  have hi32 : i < 32 := by omega
  have hi64 : i < 64 := by omega
  simp [hi, hi32, hi64]

private theorem uninit_split4 {ptr : BitVec 64} {oldLen count cap : Nat}
    (hlt : oldLen + count < cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit ptr cap =
      (ptsToUninit ptr oldLen ∗
       ptsToUninit (ptr + BitVec.ofNat 64 oldLen) count ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (oldLen + count)) 1 ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (oldLen + count + 1)) (cap - (oldLen + count + 1))) := by
  rw [uninit_split3 hlt h64]
  have h1 : ptsToUninit ptr (oldLen + count) =
      (ptsToUninit ptr oldLen ∗ ptsToUninit (ptr + BitVec.ofNat 64 oldLen) count) :=
    ptsToUninit_add (by omega)
  rw [h1]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

/-! ## 3. Shared Block Helpers over `stringAppendFill_l2` -/

/-- Shared Block 3 stepping helper for both SSO-grow and Long-grow paths: evaluates the capacity
    calculation via `prog_steps_block` + `eval_grow_cap_bv`, invokes `_Znwm(newCap)`, loads
    `[strPtr+16]`, and transfers to the `oldLen == 0` branch between Block 5 and Block 4. -/
private theorem appendFill_blk3_new_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat)
    (cBv strPtr w0Low8 countBv capMinus1 capEven w0 word2 : BitVec 64)
    (curCap oldLen count : Nat) (F : SepProp)
    (hcur : (if (w0Low8.truncate 32 &&& 1#32 == 0#32) = true then 22#64 else capMinus1) =
      BitVec.ofNat 64 curCap)
    (hcur_ge : 22 ≤ curCap) (hcur_lt : curCap < oldLen + count)
    (hguard : Pure.alignAllocSize (2 * (oldLen + count)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      ∀ c, c ≤ Pure.alignAllocSize (2 * (oldLen + count)) →
        Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)
    (hNew : arm64V4Arch.hasCall ext 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hCont : ∀ newPtr : BitVec 64,
      newPtr ≠ 0#64 → newPtr.toNat % 16 = 0 →
      newPtr.toNat + assignGrowCap curCap (oldLen + count) ≤ USER_VA_LIMIT →
      newPtr.toNat + assignGrowCap curCap (oldLen + count) ≤ 2 ^ 64 →
      (ptsToU64 (strPtr + 16#64) .full word2 ∗
        ptsToUninit newPtr (assignGrowCap curCap (oldLen + count)) ∗
        block newPtr (assignGrowCap curCap (oldLen + count)) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap curCap (oldLen + count)))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap curCap (oldLen + count))) ∗ F) ⊢
        if (BitVec.ofNat 64 oldLen == 0#64) = true then
          wpBlockTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
            stringAppendFill_l2 ab post tailPost onExit 5
            [.int .w64 strPtr, .int .w64 countBv, .int .w64 (BitVec.ofNat 64 oldLen),
             .int .w64 capEven, .int .w64 w0, .int .w64 newPtr,
             .int .w64 (BitVec.ofNat 64 (oldLen + count)),
             .int .w64 (BitVec.ofNat 64 (assignGrowCap curCap (oldLen + count))),
             .int .w64 word2, .int .w64 ((cBv.truncate 32).zeroExtend 64)]
        else
          wpBlockTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
            stringAppendFill_l2 ab post tailPost onExit 4
            [.int .w64 strPtr, .int .w64 countBv, .int .w64 (BitVec.ofNat 64 oldLen),
             .int .w64 capEven, .int .w64 w0, .int .w64 newPtr,
             .int .w64 (BitVec.ofNat 64 (oldLen + count)),
             .int .w64 (BitVec.ofNat 64 (assignGrowCap curCap (oldLen + count))),
             .int .w64 word2, .int .w64 ((cBv.truncate 32).zeroExtend 64)]) :
    (ptsToU64 (strPtr + 16#64) .full word2 ∗ heap physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
        stringAppendFill_l2 ab post tailPost onExit 3
        [.int .w64 cBv, .int .w64 strPtr, .int .w64 w0Low8, .int .w64 countBv,
         .int .w64 (BitVec.ofNat 64 oldLen), .int .w64 capMinus1, .int .w64 capEven,
         .int .w64 w0, .int .w64 (BitVec.ofNat 64 (oldLen + count))] := by
  let newLen := oldLen + count
  let newCap := assignGrowCap curCap newLen
  have hmax := hguard.1
  have hcapGe48 : 48 ≤ newCap := assignGrowCap_ge_48 hcur_ge
  have hcapLeBound : newCap ≤ Pure.alignAllocSize (2 * newLen) := assignGrowCap_le_bound hcur_lt
  have hcapReq : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ := Nat.le_trans hcapLeBound hmax
  have hcapLt64 : newCap < 2 ^ 64 := by unfold Mallocng.Pure.MAX_MALLOC_REQ at hcapReq; omega
  have ⟨hcapPhys, hcapSlots⟩ := hguard.2 newCap hcapLeBound
  have hCapEq := eval_grow_cap_bv (curCap := curCap) (newLen := oldLen + count) hcur_ge hcur_lt hmax
  dsimp only at hCapEq
  have hNewCapMax :
      max (BitVec.ofNat 64 (assignGrowCap curCap (oldLen + count))).toNat 1 =
        assignGrowCap curCap (oldLen + count) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt64]
    exact Nat.max_eq_left (by change 1 ≤ newCap; omega)
  prog_steps_block
  simp only [hcur, hCapEq]
  prog_ext_call! hNew => newPtr
  · simp only [hNewCapMax]; exact ⟨hcapReq, hcapPhys, hcapSlots⟩
  simp only [hNewCapMax, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hnpNe, hnpAl, hnpVa, hnp64⟩ => ?_
  prog_steps_block
  exact Entails.trans (by sep_perm) (hCont newPtr hnpNe hnpAl hnpVa hnp64)

/-- Shared Block 9 -> 11 -> 12 -> 13 tail helper for Long strings (used by Long in-place,
    SSO-grow, and Long-grow paths). -/
private theorem appendFill_blk9_long_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {strPtr dataPtr : BitVec 64} {cap oldLen count : Nat}
    {oldLenWord cBv : BitVec 64} {P : SepProp}
    (hdst64 : (dataPtr + BitVec.ofNat 64 oldLen).toNat + count ≤ 2 ^ 64)
    (hcnt64 : count < 2 ^ 64)
    (hMemset : arm64V4Arch.hasCall ext 3 2 memsetV4Spec)
    (hPost : (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (oldLen + count)) ∗
        ptsTo (dataPtr + BitVec.ofNat 64 oldLen) .full (List.replicate count (cBv.truncate 8)) ∗
        ptsTo (dataPtr + BitVec.ofNat 64 (oldLen + count)) .full [0#8] ∗ P) ⊢
        post [.int .w64 strPtr]) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full oldLenWord ∗
      (|==> ptsToUninit (dataPtr + BitVec.ofNat 64 oldLen) count) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (oldLen + count)) 1 ∗ P) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
        stringAppendFill_l2 ab post tailPost onExit 9
        [.int .w64 cBv, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 count),
         .int .w64 (BitVec.ofNat 64 oldLen), .int .w64 dataPtr,
         .int .w64 (BitVec.ofNat 64 (oldLen + count))] := by
  have hcntEq : (BitVec.ofNat 64 count).toNat = count := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt64]
  prog_steps_block
  refine wpProgOps_call_bupd_step
    (Entails.trans (by sep_perm : _ ⊢
      ((|==> ptsToUninit (dataPtr + BitVec.ofNat 64 oldLen) count) ∗
       (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full oldLenWord ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldLen + count)) 1 ∗ P)))
      (bupd_frame_r _ _)) ?_
  have hUninitEq : ptsToUninit (dataPtr + BitVec.ofNat 64 oldLen) count =
      ptsToUninit (dataPtr + BitVec.ofNat 64 oldLen) (BitVec.ofNat 64 count).toNat := by
    rw [hcntEq]
  rw [hUninitEq]
  prog_ext_call! hMemset => _rv
  rw [hcntEq, trunc8_zext32_trunc32]
  prog_steps_block
  rw [long_b0_and1_64 cap, show (1#64 != 0#64) = true from rfl]
  simp only [↓reduceIte]
  prog_steps_block
  prog_steps_block
  prog_steps_block
  refine Entails.trans ?_ hPost
  sep_frame

/-- Shared Block 7 -> 9 -> 11 -> 12 -> 13 header-write & fill tail helper for both SSO-grow
    and Long-grow paths. -/
private theorem appendFill_blk7_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {strPtr newPtr : BitVec 64} {newCap oldLen count : Nat}
    {w0Old w1Old w2Old cNorm : BitVec 64} {P : SepProp}
    (hdst64 : (newPtr + BitVec.ofNat 64 oldLen).toNat + count ≤ 2 ^ 64)
    (hcnt64 : count < 2 ^ 64)
    (hMemset : arm64V4Arch.hasCall ext 3 2 memsetV4Spec)
    (hPost : (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (oldLen + count)) ∗
        ptsToU64 (strPtr + 16#64) .full newPtr ∗
        ptsTo (newPtr + BitVec.ofNat 64 oldLen) .full (List.replicate count (cNorm.truncate 8)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 (oldLen + count)) .full [0#8] ∗ P) ⊢
        post [.int .w64 strPtr]) :
    (ptsToU64 strPtr .full w0Old ∗ ptsToU64 (strPtr + 8#64) .full w1Old ∗
      ptsToU64 (strPtr + 16#64) .full w2Old ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 oldLen) count ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (oldLen + count)) 1 ∗ P) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
        stringAppendFill_l2 ab post tailPost onExit 7
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 count), .int .w64 (BitVec.ofNat 64 oldLen),
         .int .w64 newPtr, .int .w64 (BitVec.ofNat 64 (oldLen + count)),
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 cNorm] := by
  prog_steps_block
  refine Entails.trans (Q :=
      ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldLen) ∗
      (|==> ptsToUninit (newPtr + BitVec.ofNat 64 oldLen) count) ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (oldLen + count)) 1 ∗
      (ptsToU64 (strPtr + 16#64) .full newPtr ∗ P))
    (by
      refine Entails.trans (Q := ptsToUninit (newPtr + BitVec.ofNat 64 oldLen) count ∗
          (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldLen) ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (oldLen + count)) 1 ∗
           (ptsToU64 (strPtr + 16#64) .full newPtr ∗ P)))
        (by unfold ptsToU64; sep_perm)
        (Entails.trans (sepConj_mono (bupd_intro _) (Entails.refl _)) (by sep_perm)))
    (appendFill_blk9_long_wp hdst64 hcnt64 hMemset ?_)
  rw [trunc8_zext32_trunc32]
  exact Entails.trans (by sep_perm) hPost

/-! ## 4. Main Path Proofs over `stringAppendFill_l2` -/

private theorem appendFill_sso_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (strPtr countBv cBv : BitVec 64)
    (hguard : countBv.toNat = 0 ∨ bs.length + countBv.toNat ≤ 22 ∨
      (Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
       ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) →
         Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
         Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail))
    (hNew : arm64V4Arch.hasCall ext 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemmove : arm64V4Arch.hasCall ext 1 2 (memcpyV4Spec .full bs))
    (hMemset : arm64V4Arch.hasCall ext 3 2 memsetV4Spec)
    (slack : List (BitVec 8)) :
    (LibcxxStringSsoMatAt strPtr bs slack ∗ heap physAvail slotsAvail) ⊢
      wpFnTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
        stringAppendFill_l2 ab
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [rv] => ⌜rv = strPtr⌝ ∗
              LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
              (∃ₛ phys' slots', heap phys' slots')
          | _ => ⌜False⌝))
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [rv] => ⌜rv = strPtr⌝ ∗
              LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
              (∃ₛ phys' slots', heap phys' slots')
          | _ => ⌜False⌝))
        onExit
        [.int .w64 strPtr, .int .w64 countBv, .int .w64 cBv] := by
  let count := countBv.toNat
  let post : List Val → SepProp := fun rets => |==> (emp ∗ matchGprList 1 rets fun
    | [rv] => ⌜rv = strPtr⌝ ∗
        LibcxxStringAt block strPtr (bs ++ List.replicate count (cBv.truncate 8)) ∗
        (∃ₛ phys' slots', heap phys' slots')
    | _ => ⌜False⌝)
  change _ ⊢ wpFnTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
    stringAppendFill_l2 ab post post onExit _
  unfold LibcxxStringSsoMatAt
  refine Entails.trans (Q := ⌜bs.length ≤ 22 ∧ slack.length = 22 - bs.length⌝ ∗
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        heap physAvail slotsAvail))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨holdLen, hslack⟩ => ?_)
  -- Block 0
  prog_steps_block
  by_cases hZero : countBv = 0#64
  · -- `count = 0` fast return
    simp only [hZero, beq_self_eq_true, ↓reduceIte]
    have hcnt0 : count = 0 := by simp [count, hZero]
    prog_steps_block
    dsimp only [post, matchGprList]
    rw [hcnt0, List.replicate_zero, List.append_nil]
    have hTailUninit : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ⊢
        |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
      simpa [hslack] using ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 (bs.length + 2)) slack
    refine Entails.trans (Q := ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          heap physAvail slotsAvail))
      (by sep_perm)
      (Entails.trans (sepConj_mono hTailUninit (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    rw [emp_sepConj]
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans (Q := (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
        heap physAvail slotsAvail)
      (by sep_perm)
      (sepConj_mono ?_ (heap_pack_exists physAvail slotsAvail))
    unfold LibcxxStringAt LibcxxStringSsoAt
    exact Entails.trans (pure_sepConj_intro_left holdLen (by sep_perm)) (sepOr_intro_left _ _)
  · -- `count > 0`
    simp only [beq_eq_false_iff_ne.mpr hZero, Bool.false_eq_true, ↓reduceIte]
    have hcntPos : 0 < count :=
      Nat.pos_of_ne_zero fun h0 =>
        hZero (BitVec.eq_of_toNat_eq (by simp [count] at h0 ⊢; exact h0))
    have hcntBv : countBv = BitVec.ofNat 64 count := by
      apply BitVec.eq_of_toNat_eq; simp [count]
    have h24 : (ssoBytes24 bs slack).length = 24 := ssoBytes24_length holdLen hslack
    have hSsoEq := ssoMat_eq_ptsTo24 strPtr holdLen hslack
    refine Entails.trans (Q := ptsTo strPtr .full (ssoBytes24 bs slack) ∗ heap physAvail slotsAvail)
      (by rw [← hSsoEq]; sep_perm) ?_
    have hStrVa : ptsTo strPtr .full (ssoBytes24 bs slack) ⊢ ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ := by
      have hne : ssoBytes24 bs slack ≠ [] := by intro h; simp [h] at h24
      have := ptsTo_va_bound (addr := strPtr) (dq := .full) (bs := ssoBytes24 bs slack) hne
      rwa [h24] at this
    refine Entails.trans (sepConj_mono (assert_pure_left hStrVa) (Entails.refl _)) ?_
    refine Entails.trans (Q := ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ ∗
        (ptsTo strPtr .full (ssoBytes24 bs slack) ∗ heap physAvail slotsAvail))
      (by sep_perm) (pure_sepConj_elim_left fun hStrVa => ?_)
    have hStr64 : strPtr.toNat + 24 ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hStrVa; omega
    let w0 := Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0
    let w1 := Arm64.word64OfBytesLE (ssoBytes24 bs slack) 8
    let w2 := Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16
    have hThree : ptsTo strPtr .full (ssoBytes24 bs slack) =
        (ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗
         ptsToU64 (strPtr + 16#64) .full w2) := ptsTo24_eq_three_u64 strPtr h24
    have hw0_t8 : w0.truncate 8 = BitVec.ofNat 8 (bs.length * 2) :=
      ssoBytes24_word0_trunc8 holdLen hslack
    rw [hThree]
    prog_steps_block
    rw [hw0_t8]
    have hcond1_lhs :
        ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 32 &&& 1#32 == 0#32) = true := by
      rw [sso_b0_and1 holdLen]; rfl
    have hcond1_rhs :
        (w0.truncate 32 &&& 1#32 == 0#32) = true := by
      dsimp only [w0]; rw [sso_w0_trunc32_and1 holdLen hslack]; rfl
    have hw0_len : (w0 >>> 1) &&& 127#64 = BitVec.ofNat 64 bs.length :=
      ssoBytes24_word0_len holdLen hslack
    have h22sub : (22#64 - BitVec.ofNat 64 bs.length) = BitVec.ofNat 64 (22 - bs.length) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    simp only [hcond1_lhs, hcond1_rhs, hw0_len, ↓reduceIte, h22sub]
    have hFitsEq : countBv.ule (BitVec.ofNat 64 (22 - bs.length)) =
        decide (bs.length + count ≤ 22) := by
      rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 22 - bs.length < 2 ^ 64)]
      exact decide_eq_decide.mpr (by omega)
    rw [hFitsEq]
    by_cases hnewLe22 : bs.length + count ≤ 22
    · -- SSO In-Place Fast Path (`bs.length + count ≤ 22`)
      simp only [decide_eq_true hnewLe22, ↓reduceIte]
      prog_steps_block
      have hlow8 : ((w0.truncate 32 &&& 255#32) &&& 1#32 != 0#32) = false := by
        dsimp only [w0]; rw [sso_w0Low8_and1 holdLen hslack]; rfl
      simp only [hlow8, Bool.false_eq_true, ↓reduceIte]
      -- Step Block 9 pure ops up to `memset` call
      prog_steps_block
      let tailBytes := [0#8] ++ slack
      have htailLen : tailBytes.length = 23 - bs.length := by simp [tailBytes, hslack]; omega
      have hspTail : tailBytes = tailBytes.take count ++ [tailBytes[count]'(by omega)] ++
          tailBytes.drop (count + 1) := by
        have hA := (List.take_append_drop count tailBytes).symm
        have hB := (List.take_append_drop 1 (tailBytes.drop count)).symm
        have hne : tailBytes.drop count ≠ [] := by
          intro he; have := congrArg List.length he; simp [htailLen] at this; omega
        have ht1 : (tailBytes.drop count).take 1 = [tailBytes[count]'(by omega)] := by
          match hd : tailBytes.drop count with
          | [] => exact (hne hd).elim
          | a :: t =>
            have ha : a = tailBytes[count]'(by omega) := by
              have := congrArg (fun l => l[0]?) hd
              simp [List.getElem?_drop, List.getElem?_eq_getElem (by omega : count < tailBytes.length)] at this
              exact this.symm
            simp [ha]
        rw [List.append_assoc]
        conv => lhs; rw [hA, hB, ht1, List.drop_drop]
      have hFillLen : (tailBytes.take count).length = count := by
        rw [List.length_take, htailLen]; omega
      have hRemLen : (tailBytes.drop (count + 1)).length = 22 - (bs.length + count) := by
        rw [List.length_drop, htailLen]; omega
      have hSsoSplit : ptsTo strPtr .full (ssoBytes24 bs slack) =
          (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
            ptsTo (strPtr + 1#64) .full bs ∗
            ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (tailBytes.take count) ∗
            ptsToU8 (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count)) .full (tailBytes[count]'(by omega)) ∗
            ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) .full (tailBytes.drop (count + 1))) := by
        rw [← ssoMat_eq_ptsTo24 strPtr holdLen hslack]
        have hT : (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
            ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
            ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full tailBytes := by
          unfold ptsToU8 tailBytes
          rw [ptsTo_append (by simp [hslack]; omega), List.length_singleton,
            bv64_add_1_comm strPtr bs.length, bv64_add_ofNat_assoc]
        have hT2 : ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full tailBytes =
            (ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (tailBytes.take count) ∗
              ptsToU8 (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count)) .full (tailBytes[count]'(by omega)) ∗
              ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) .full (tailBytes.drop (count + 1))) := by
          have hL2 : (tailBytes.take count ++ [tailBytes[count]'(by omega)]).length = count + 1 := by
            rw [List.length_append, hFillLen, List.length_singleton]
          conv => lhs; rw [hspTail]
          unfold ptsToU8
          rw [ptsTo_append (by simp [hRemLen]; omega),
              ptsTo_append (by simp [hFillLen]; omega),
              hL2, hFillLen,
              show strPtr + 1#64 + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 count =
                strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count) from bv64_add_ofNat_assoc _ _ _,
              show strPtr + 1#64 + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 (count + 1) =
                strPtr + BitVec.ofNat 64 (bs.length + count + 2) by
                  rw [bv64_add_ofNat_assoc, bv64_add_1_comm]; congr 2]
          exact Entails.antisymm (by sep_perm) (by sep_perm)
        calc (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
              ptsTo (strPtr + 1#64) .full bs ∗
              ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
              ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack)
            = ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
              ptsTo (strPtr + 1#64) .full bs ∗
              (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
               ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) :=
              Entails.antisymm (by sep_perm) (by sep_perm)
          _ = _ := by rw [hT, hT2]
      have hdst64 : (strPtr + 1#64 + BitVec.ofNat 64 bs.length).toNat + count ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have haddBv : BitVec.ofNat 64 bs.length + countBv = BitVec.ofNat 64 (bs.length + count) := by
        rw [hcntBv, ← BitVec.ofNat_add]
      have hFillUninit : ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (tailBytes.take count) ⊢
          |==> ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 bs.length) countBv.toNat := by
        simpa [count, hFillLen] using
          ptsTo_uninit_of_full (strPtr + 1#64 + BitVec.ofNat 64 bs.length) (tailBytes.take count)
      refine wpProgOps_call_bupd_step
        (by
          refine Entails.trans (by sep_perm : _ ⊢
            ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ∗
             heap physAvail slotsAvail)) ?_
          rw [← hThree, hSsoSplit]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (tailBytes.take count) ∗
             (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
              ptsTo (strPtr + 1#64) .full bs ∗
              ptsToU8 (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count)) .full (tailBytes[count]'(by omega)) ∗
              ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) .full (tailBytes.drop (count + 1)) ∗
              heap physAvail slotsAvail))) ?_
          exact Entails.trans (sepConj_mono_left _ hFillUninit) (bupd_frame_r _ _)) ?_
      prog_ext_call! hMemset => _rv
      rw [trunc8_zext32_trunc32]
      -- Step post-memset: load b0 -> Block 10 (store SSO header) -> Block 12 (store NUL) -> Block 13 (ret)
      prog_steps_block
      rw [sso_b0_and1_64 holdLen, show (0#64 != 0#64) = false from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [haddBv]
      prog_steps_block
      rw [sso_lsl1_byte hnewLe22]
      prog_steps_block
      prog_steps_block
      dsimp only [post, matchGprList]
      have hRemUninit : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) .full
          (tailBytes.drop (count + 1)) ⊢
          |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) (22 - (bs.length + count)) := by
        simpa [hRemLen] using ptsTo_uninit_of_full
          (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) (tailBytes.drop (count + 1))
      refine Entails.trans (Q := ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) .full
          (tailBytes.drop (count + 1)) ∗
          (ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + count) * 2)) ∗
            ptsTo (strPtr + 1#64) .full bs ∗
            ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (List.replicate count (cBv.truncate 8)) ∗
            ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + count + 1)) .full 0#8 ∗
            heap physAvail slotsAvail))
        (by dsimp only [ptsToU8, Val.encodeLE]; rw [← bv64_add_1_comm strPtr (bs.length + count)]; sep_frame)
        (Entails.trans (sepConj_mono hRemUninit (Entails.refl _))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      rw [emp_sepConj]
      refine pure_sepConj_intro_left rfl ?_
      have hBuf : (ptsTo (strPtr + 1#64) .full bs ∗
          ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (List.replicate count (cBv.truncate 8))) =
          ptsTo (strPtr + 1#64) .full (bs ++ List.replicate count (cBv.truncate 8)) := by
        rw [ptsTo_append (by simp; omega)]
      have hlenOut : (bs ++ List.replicate count (cBv.truncate 8)).length = bs.length + count := by simp
      refine Entails.trans (Q := (ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs ++ List.replicate count (cBv.truncate 8)).length * 2)) ∗
            ptsTo (strPtr + 1#64) .full (bs ++ List.replicate count (cBv.truncate 8)) ∗
            ptsToU8 (strPtr + BitVec.ofNat 64 ((bs ++ List.replicate count (cBv.truncate 8)).length + 1)) .full 0#8 ∗
            ptsToUninit (strPtr + BitVec.ofNat 64 ((bs ++ List.replicate count (cBv.truncate 8)).length + 2))
              (22 - (bs ++ List.replicate count (cBv.truncate 8)).length)) ∗
          heap physAvail slotsAvail)
        (by rw [hlenOut, ← hBuf]; sep_perm)
        (sepConj_mono ?_ (heap_pack_exists physAvail slotsAvail))
      unfold LibcxxStringAt LibcxxStringSsoAt
      exact Entails.trans (pure_sepConj_intro_left (by simp; omega) (by sep_perm)) (sepOr_intro_left _ _)
    · -- SSO Grow Path (`22 < bs.length + count`)
      simp only [decide_eq_false hnewLe22, Bool.false_eq_true, ↓reduceIte]
      have hgt22 : 22 < bs.length + count := by omega
      have hguard' : Pure.alignAllocSize (2 * (bs.length + count)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + count)) →
            Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail := by
        rcases hguard with h0 | hle | hg
        · omega
        · omega
        · exact hg
      -- Step Block 2 (overflow guard -> Block 3)
      prog_steps_block
      have hNewLenLt : bs.length + count + 9 < 2 ^ 64 := by
        have h1 := hguard'.1
        unfold Pure.alignAllocSize Pure.alignUp8 Mallocng.Pure.MAX_MALLOC_REQ at h1
        split at h1 <;> omega
      have hNoOvf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 bs.length + countBv) 9#64 = false := by
        unfold evalOvfPred
        simp only [W.bits, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        omega
      rw [hNoOvf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have haddBv : BitVec.ofNat 64 bs.length + countBv = BitVec.ofNat 64 (bs.length + count) := by
        rw [hcntBv, ← BitVec.ofNat_add]
      rw [haddBv]
      have hcurSso : (if ((BitVec.zeroExtend 64 (w0.truncate 32 &&& 255#32)).truncate 32 &&& 1#32 == 0#32) = true
            then 22#64 else (w0 &&& 0xfffffffffffffffe#64) - 1#64) = BitVec.ofNat 64 22 := by
        have h1 : (BitVec.zeroExtend 64 (w0.truncate 32 &&& 255#32)).truncate 32 = w0.truncate 32 &&& 255#32 := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
        rw [h1]
        dsimp only [w0]
        rw [sso_w0Low8_and1 holdLen hslack]; rfl
      refine Entails.trans (Q :=
          ptsToU64 (strPtr + 16#64) .full w2 ∗
          heap physAvail slotsAvail ∗
          (ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1))
        (by sep_perm)
        (appendFill_blk3_new_wp heap block physAvail slotsAvail cBv strPtr _ countBv _ _ _
          w2 22 bs.length count _
          hcurSso (Nat.le_refl 22) hgt22 hguard' hNew ?_)
      intro newPtr hnpNe _hnpAl hnpVa hnp64
      let newLen := bs.length + count
      let newCap := assignGrowCap 22 newLen
      let physMid := physAvail - Mallocng.Pure.mallocPhysCost newCap
      let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap
      have hnpVa' : newPtr.toNat + newCap ≤ USER_VA_LIMIT := hnpVa
      have hnp64' : newPtr.toNat + newCap ≤ 2 ^ 64 := hnp64
      have hcapEven : newCap % 2 = 0 := assignGrowCap_even 22 newLen
      have hcapGe48 : 48 ≤ newCap := assignGrowCap_ge_48 (Nat.le_refl 22)
      have hcapGtLen : newLen < newCap := assignGrowCap_gt_newLen 22 newLen
      have hdst64 : (newPtr + BitVec.ofNat 64 bs.length).toNat + count ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      -- Shared Block 5 -> Block 7 -> Block 9 -> 11 -> 12 -> 13 continuation for SSO grow
      have hBlk5 :
          (ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
            block newPtr newCap ∗ heap physMid slotsMid ∗
            ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
            stringAppendFill_l2 ab post post onExit 5
            [.int .w64 strPtr, .int .w64 countBv, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 (w0 &&& 0xfffffffffffffffe#64), .int .w64 w0,
             .int .w64 newPtr, .int .w64 (BitVec.ofNat 64 newLen),
             .int .w64 (BitVec.ofNat 64 newCap), .int .w64 w2,
             .int .w64 ((cBv.truncate 32).zeroExtend 64)] := by
        prog_steps_block
        have hw0_and1 : w0 &&& 1#64 = 0#64 := ssoBytes24_word0_and1 holdLen hslack
        rw [hw0_and1, show (0#64 == 0#64) = true from rfl]
        simp only [↓reduceIte]
        rw [hcntBv]
        refine Entails.trans (Q :=
            ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2 ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
              block newPtr newCap ∗ heap physMid slotsMid))
          (by sep_perm)
          (appendFill_blk7_wp hdst64 (by omega) hMemset ?_)
        dsimp only [post, matchGprList]
        rw [trunc8_zext32_trunc32]
        refine Entails.trans ?_ (bupd_intro _)
        rw [emp_sepConj]
        refine pure_sepConj_intro_left rfl ?_
        have hBuf1 : (ptsTo newPtr .full bs ∗
            ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full (List.replicate count (cBv.truncate 8))) =
            ptsTo newPtr .full (bs ++ List.replicate count (cBv.truncate 8)) := by
          rw [ptsTo_append (by simp; omega)]
        have hBuf2 : (ptsTo newPtr .full (bs ++ List.replicate count (cBv.truncate 8)) ∗
            ptsTo (newPtr + BitVec.ofNat 64 newLen) .full [0#8]) =
            ptsTo newPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) := by
          conv => rhs; rw [ptsTo_append (by simp; omega), List.length_append, List.length_replicate]
        refine Entails.trans (Q := LibcxxStringLongAt block strPtr
              (bs ++ List.replicate count (cBv.truncate 8)) newCap newPtr ∗ heap physMid slotsMid)
          ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _) (heap_pack_exists _ _))
        refine Entails.trans (Q :=
            (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
             ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs ++ List.replicate count (cBv.truncate 8)).length) ∗
             ptsToU64 (strPtr + 16#64) .full newPtr ∗
             ptsTo newPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) ∗
             ptsToUninit (newPtr + BitVec.ofNat 64 ((bs ++ List.replicate count (cBv.truncate 8)).length + 1))
               (newCap - ((bs ++ List.replicate count (cBv.truncate 8)).length + 1)) ∗
             block newPtr newCap) ∗ heap physMid slotsMid)
          (by
            have hlenOut : (bs ++ List.replicate count (cBv.truncate 8)).length = newLen := by simp [newLen]
            rw [hlenOut, ← hBuf2, ← hBuf1]; sep_perm)
          (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven (by omega)
            (by simp; omega) hnpNe hnpVa') (Entails.refl _))
      rw [uninit_split4 hcapGtLen (by omega)]
      by_cases hEmpty : bs = []
      · have hEq0 : (BitVec.ofNat 64 bs.length == 0#64) = true := by simp [hEmpty]
        rw [hEq0]; simp only [↓reduceIte]
        refine Entails.trans ?_ hBlk5
        have hNilPts : ptsToUninit newPtr bs.length = ptsTo newPtr .full bs := by
          rw [hEmpty, List.length_nil, ptsToUninit_zero, ptsTo_nil]
        rw [hNilPts]; sep_perm
      · have hLenPos : 0 < bs.length := by
          cases bs with | nil => exact (hEmpty rfl).elim | cons _ _ => simp
        have hEq0 : (BitVec.ofNat 64 bs.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          omega
        rw [hEq0]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 4: `memmove(newPtr, strPtr + 1, bs.length)` -> Block 5
        prog_steps_block
        have hw0_and1 : w0 &&& 1#64 = 0#64 := ssoBytes24_word0_and1 holdLen hslack
        simp only [hw0_and1, show (0#64 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        have hlenEq : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
          rw [BitVec.toNat_ofNat]; omega
        have hsrc64 : (strPtr + 1#64).toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        refine Entails.trans (by sep_perm : _ ⊢
          ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ∗
           ptsToUninit newPtr bs.length ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
           block newPtr newCap ∗ heap physMid slotsMid)) ?_
        rw [← hThree, ← hSsoEq]
        have hUninitEq : ptsToUninit newPtr bs.length =
            ptsToUninit newPtr (BitVec.ofNat 64 bs.length).toNat := by rw [hlenEq]
        rw [hUninitEq]
        prog_ext_call! hMemmove => rv
        prog_steps 1
        refine Entails.trans (Q := ⌜rv = newPtr⌝ ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
              block newPtr newCap ∗ heap physMid slotsMid ∗
              ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2))
          (by rw [← hThree, ← hSsoEq]; sep_perm)
          (pure_sepConj_elim_left fun _ => hBlk5)

private theorem appendFill_long_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (strPtr countBv cBv : BitVec 64)
    (hguard : countBv.toNat = 0 ∨ bs.length + countBv.toNat ≤ 22 ∨
      (Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
       ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) →
         Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
         Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail))
    (hNew : arm64V4Arch.hasCall ext 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemmove : arm64V4Arch.hasCall ext 1 2 (memcpyV4Spec .full bs))
    (hDel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      arm64V4Arch.hasCall ext 2 3 (freeBlockV4Spec heap block ptr cap physAfter slotsAfter))
    (hMemset : arm64V4Arch.hasCall ext 3 2 memsetV4Spec)
    (cap : Nat) (dataPtr : BitVec 64) :
    (LibcxxStringLongAt block strPtr bs cap dataPtr ∗ heap physAvail slotsAvail) ⊢
      wpFnTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
        stringAppendFill_l2 ab
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [rv] => ⌜rv = strPtr⌝ ∗
              LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
              (∃ₛ phys' slots', heap phys' slots')
          | _ => ⌜False⌝))
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [rv] => ⌜rv = strPtr⌝ ∗
              LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
              (∃ₛ phys' slots', heap phys' slots')
          | _ => ⌜False⌝))
        onExit
        [.int .w64 strPtr, .int .w64 countBv, .int .w64 cBv] := by
  let count := countBv.toNat
  let post : List Val → SepProp := fun rets => |==> (emp ∗ matchGprList 1 rets fun
    | [rv] => ⌜rv = strPtr⌝ ∗
        LibcxxStringAt block strPtr (bs ++ List.replicate count (cBv.truncate 8)) ∗
        (∃ₛ phys' slots', heap phys' slots')
    | _ => ⌜False⌝)
  change _ ⊢ wpFnTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
    stringAppendFill_l2 ab post post onExit _
  -- Block 0: check `countBv == 0#64`
  prog_steps_block
  by_cases hZero : countBv = 0#64
  · -- `count = 0` fast return
    simp only [hZero, beq_self_eq_true, ↓reduceIte]
    have hcnt0 : count = 0 := by simp [count, hZero]
    prog_steps_block
    dsimp only [post, matchGprList]
    rw [hcnt0, List.replicate_zero, List.append_nil]
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    refine pure_sepConj_intro_left rfl ?_
    exact sepConj_mono (libcxxStringAt_of_long _ _ _ _ _) (heap_pack_exists _ _)
  · -- `count > 0`
    simp only [beq_eq_false_iff_ne.mpr hZero, Bool.false_eq_true, ↓reduceIte]
    have hcntPos : 0 < count :=
      Nat.pos_of_ne_zero fun h0 =>
        hZero (BitVec.eq_of_toNat_eq (by simp [count] at h0 ⊢; exact h0))
    have hcntBv : countBv = BitVec.ofNat 64 count := by
      apply BitVec.eq_of_toNat_eq; simp [count]
    dsimp only [LibcxxStringLongAt]
    refine Entails.trans (Q :=
        ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
        (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (strPtr + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (bs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
         block dataPtr cap ∗ heap physAvail slotsAvail))
      (by sep_perm) (pure_sepConj_elim_left fun ⟨hcapEven, hcapGe24, holdLenLt, hdataNe, hdataVa⟩ => ?_)
    have hdata64 : dataPtr.toNat + cap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hdataVa; omega
    have hcap64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hdataVa; omega
    prog_steps_block
    have hcond1_lhs :
        (((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 32 &&& 1#32 == 0#32) = false := by
      rw [long_b0_and1 cap]; rfl
    have hcond1_rhs :
        ((BitVec.ofNat 64 cap ||| 1#64).truncate 32 &&& 1#32 == 0#32) = false := by
      rw [long_w0_trunc32_and1 cap]; rfl
    have hcapMask : (BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 cap :=
      bv64_mask_even_long hcapEven hcap64
    have hcapSub1 : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 (cap - 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have havailBv : BitVec.ofNat 64 (cap - 1) - BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 (cap - 1 - bs.length) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    simp only [hcond1_lhs, hcond1_rhs, hcapMask, hcapSub1, Bool.false_eq_true, ↓reduceIte, havailBv]
    have hFitsEq : countBv.ule (BitVec.ofNat 64 (cap - 1 - bs.length)) =
        decide (bs.length + count < cap) := by
      rw [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : cap - 1 - bs.length < 2 ^ 64)]
      exact decide_eq_decide.mpr (by omega)
    rw [hFitsEq]
    by_cases hnewLtCap : bs.length + count < cap
    · -- Long In-Place Fast Path (`bs.length + count < cap`)
      simp only [decide_eq_true hnewLtCap, ↓reduceIte]
      have haddBv : BitVec.ofNat 64 bs.length + countBv = BitVec.ofNat 64 (bs.length + count) := by
        rw [hcntBv, ← BitVec.ofNat_add]
      -- Step Block 8 (loads `[strPtr+16]` = `dataPtr` -> Block 9)
      prog_steps_block
      have hlow8 : (((BitVec.ofNat 64 cap ||| 1#64).truncate 32 &&& 255#32) &&& 1#32 != 0#32) = true := by
        rw [long_w0Low8_and1 cap]; rfl
      simp only [hlow8, ↓reduceIte]
      rw [haddBv, hcntBv]
      have hDataSplit : ptsTo dataPtr .full (bs ++ [0#8]) =
          (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) :=
        ptsTo_append (by simp; omega)
      have hUninitSplit : ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) =
          (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (count - 1) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count)) 1 ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
             (cap - (bs.length + count + 1))) := by
        have h1 : cap - (bs.length + 1) = (count - 1) + (cap - (bs.length + count)) := by omega
        have h2 : cap - (bs.length + count) = 1 + (cap - (bs.length + count + 1)) := by omega
        conv => lhs; rw [h1]
        rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc,
          show bs.length + 1 + (count - 1) = bs.length + count by omega]
        conv => lhs; arg 2; rw [h2]
        rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
      have hFillMerge : (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (count - 1)) ⊢
          |==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) count :=
        ptsTo_merge_uninit
          (by rw [List.length_singleton, bv64_add_ofNat_assoc])
          (by simp; omega) (by omega)
      have hdst64 : (dataPtr + BitVec.ofNat 64 bs.length).toNat + count ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hDataSplit, hUninitSplit]
      refine Entails.trans (Q :=
          ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          (|==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) count) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count)) 1 ∗
          (ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsTo dataPtr .full bs ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
              (cap - (bs.length + count + 1)) ∗
            block dataPtr cap ∗ heap physAvail slotsAvail))
        (by
          refine Entails.trans (Q := (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
                ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (count - 1)) ∗
              (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
                ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count)) 1 ∗
                (ptsToU64 (strPtr + 16#64) .full dataPtr ∗
                  ptsTo dataPtr .full bs ∗
                  ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
                    (cap - (bs.length + count + 1)) ∗
                  block dataPtr cap ∗ heap physAvail slotsAvail)))
            (by sep_perm)
            (Entails.trans (sepConj_mono hFillMerge (Entails.refl _)) (by sep_perm)))
        (appendFill_blk9_long_wp hdst64 (by omega) hMemset ?_)
      dsimp only [post, matchGprList]
      refine Entails.trans ?_ (bupd_intro _)
      rw [emp_sepConj]
      refine pure_sepConj_intro_left rfl ?_
      have hBuf1 : (ptsTo dataPtr .full bs ∗
          ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full (List.replicate count (cBv.truncate 8))) =
          ptsTo dataPtr .full (bs ++ List.replicate count (cBv.truncate 8)) := by
        rw [ptsTo_append (by simp; omega)]
      have hBuf2 : (ptsTo dataPtr .full (bs ++ List.replicate count (cBv.truncate 8)) ∗
          ptsTo (dataPtr + BitVec.ofNat 64 (bs.length + count)) .full [0#8]) =
          ptsTo dataPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) := by
        conv => rhs; rw [ptsTo_append (by simp; omega), List.length_append, List.length_replicate]
      have hlenOut : (bs ++ List.replicate count (cBv.truncate 8)).length = bs.length + count := by simp
      refine Entails.trans (Q := LibcxxStringLongAt block strPtr
            (bs ++ List.replicate count (cBv.truncate 8)) cap dataPtr ∗ heap physAvail slotsAvail)
        ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _) (heap_pack_exists _ _))
      refine Entails.trans (Q :=
          (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs ++ List.replicate count (cBv.truncate 8)).length) ∗
           ptsToU64 (strPtr + 16#64) .full dataPtr ∗
           ptsTo dataPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 ((bs ++ List.replicate count (cBv.truncate 8)).length + 1))
             (cap - ((bs ++ List.replicate count (cBv.truncate 8)).length + 1)) ∗
           block dataPtr cap) ∗ heap physAvail slotsAvail)
        (by rw [hlenOut, ← hBuf2, ← hBuf1]; sep_perm)
        (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven hcapGe24
          (by simp; omega) hdataNe hdataVa) (Entails.refl _))
    · -- Long Grow Path (`cap ≤ bs.length + count`)
      simp only [decide_eq_false hnewLtCap, Bool.false_eq_true, ↓reduceIte]
      have hcapLeNew : cap ≤ bs.length + count := by omega
      have hguard' : Pure.alignAllocSize (2 * (bs.length + count)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + count)) →
            Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail := by
        rcases hguard with h0 | hle | hg
        · omega
        · omega
        · exact hg
      -- Step Block 2 (overflow guard -> Block 3)
      prog_steps_block
      have hNewLenLt : bs.length + count + 9 < 2 ^ 64 := by
        have h1 := hguard'.1
        unfold Pure.alignAllocSize Pure.alignUp8 Mallocng.Pure.MAX_MALLOC_REQ at h1
        split at h1 <;> omega
      have hNoOvf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 bs.length + countBv) 9#64 = false := by
        unfold evalOvfPred
        simp only [W.bits, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        omega
      rw [hNoOvf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have haddBv : BitVec.ofNat 64 bs.length + countBv = BitVec.ofNat 64 (bs.length + count) := by
        rw [hcntBv, ← BitVec.ofNat_add]
      rw [haddBv]
      have hcurLong : (if ((BitVec.zeroExtend 64 ((BitVec.ofNat 64 cap ||| 1#64).truncate 32 &&& 255#32)).truncate 32
            &&& 1#32 == 0#32) = true then 22#64 else BitVec.ofNat 64 (cap - 1)) = BitVec.ofNat 64 (cap - 1) := by
        have h1 : (BitVec.zeroExtend 64 ((BitVec.ofNat 64 cap ||| 1#64).truncate 32 &&& 255#32)).truncate 32 =
            (BitVec.ofNat 64 cap ||| 1#64).truncate 32 &&& 255#32 := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
        rw [h1, long_w0Low8_and1 cap]; rfl
      refine Entails.trans (Q :=
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          heap physAvail slotsAvail ∗
          (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsTo dataPtr .full (bs ++ [0#8]) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
           block dataPtr cap))
        (by sep_perm)
        (appendFill_blk3_new_wp heap block physAvail slotsAvail cBv strPtr _ countBv _ _ _
          dataPtr (cap - 1) bs.length count _
          hcurLong (by omega) (by omega) hguard' hNew ?_)
      intro newPtr hnpNe _hnpAl hnpVa hnp64
      let newLen := bs.length + count
      let newCap := assignGrowCap (cap - 1) newLen
      let physMid := physAvail - Mallocng.Pure.mallocPhysCost newCap
      let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap
      have hnpVa' : newPtr.toNat + newCap ≤ USER_VA_LIMIT := hnpVa
      have hnp64' : newPtr.toNat + newCap ≤ 2 ^ 64 := hnp64
      have hcapEven' : newCap % 2 = 0 := assignGrowCap_even (cap - 1) newLen
      have hcapGe48 : 48 ≤ newCap := assignGrowCap_ge_48 (by omega)
      have hcapGtLen : newLen < newCap := assignGrowCap_gt_newLen (cap - 1) newLen
      have hdst64 : (newPtr + BitVec.ofNat 64 bs.length).toNat + count ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      -- Shared Block 5 -> Block 6 (`_ZdlPvm`) -> Block 7 -> Block 9 -> 11 -> 12 -> 13 continuation
      have hBlk5 :
          (ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
            block newPtr newCap ∗ heap physMid slotsMid ∗
            ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsTo dataPtr .full (bs ++ [0#8]) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
            block dataPtr cap) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
            stringAppendFill_l2 ab post post onExit 5
            [.int .w64 strPtr, .int .w64 countBv, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 (BitVec.ofNat 64 cap), .int .w64 (BitVec.ofNat 64 cap ||| 1#64),
             .int .w64 newPtr, .int .w64 (BitVec.ofNat 64 newLen),
             .int .w64 (BitVec.ofNat 64 newCap), .int .w64 dataPtr,
             .int .w64 ((cBv.truncate 32).zeroExtend 64)] := by
        prog_steps_block
        rw [long_w0_and1 cap, show (1#64 == 0#64) = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 6: `_ZdlPvm(dataPtr, cap)` -> Block 7
        prog_steps_block
        have hOldBufUninit : (ptsTo dataPtr .full (bs ++ [0#8]) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
            |==> ptsToUninit dataPtr cap :=
          ptsTo_merge_uninit (outCap := cap) (by simp) (by simp; omega) (by omega)
        refine wpProgOps_call_bupd_step
          (Entails.trans (by sep_perm : _ ⊢
            ((ptsTo dataPtr .full (bs ++ [0#8]) ∗
              ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ∗
             (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
              block newPtr newCap ∗
              ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
              ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (strPtr + 16#64) .full dataPtr ∗
              block dataPtr cap ∗ heap physMid slotsMid)))
            (Entails.trans (sepConj_mono_left _ hOldBufUninit) (bupd_frame_r _ _))) ?_
        prog_ext_call! (hDel dataPtr cap physMid slotsMid) => _
        prog_steps 1
        rw [hcntBv]
        refine Entails.trans (Q :=
            ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
              block newPtr newCap ∗
              heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid))
          (by sep_perm)
          (appendFill_blk7_wp hdst64 (by omega) hMemset ?_)
        dsimp only [post, matchGprList]
        rw [trunc8_zext32_trunc32]
        refine Entails.trans ?_ (bupd_intro _)
        rw [emp_sepConj]
        refine pure_sepConj_intro_left rfl ?_
        have hBuf1 : (ptsTo newPtr .full bs ∗
            ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full (List.replicate count (cBv.truncate 8))) =
            ptsTo newPtr .full (bs ++ List.replicate count (cBv.truncate 8)) := by
          rw [ptsTo_append (by simp; omega)]
        have hBuf2 : (ptsTo newPtr .full (bs ++ List.replicate count (cBv.truncate 8)) ∗
            ptsTo (newPtr + BitVec.ofNat 64 newLen) .full [0#8]) =
            ptsTo newPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) := by
          conv => rhs; rw [ptsTo_append (by simp; omega), List.length_append, List.length_replicate]
        refine Entails.trans (Q := LibcxxStringLongAt block strPtr
              (bs ++ List.replicate count (cBv.truncate 8)) newCap newPtr ∗
            heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
          ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _) (heap_pack_exists _ _))
        refine Entails.trans (Q :=
            (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
             ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs ++ List.replicate count (cBv.truncate 8)).length) ∗
             ptsToU64 (strPtr + 16#64) .full newPtr ∗
             ptsTo newPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) ∗
             ptsToUninit (newPtr + BitVec.ofNat 64 ((bs ++ List.replicate count (cBv.truncate 8)).length + 1))
               (newCap - ((bs ++ List.replicate count (cBv.truncate 8)).length + 1)) ∗
             block newPtr newCap) ∗
            heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
          (by
            have hlenOut : (bs ++ List.replicate count (cBv.truncate 8)).length = newLen := by simp [newLen]
            rw [hlenOut, ← hBuf2, ← hBuf1]; sep_perm)
          (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven' (by omega)
            (by simp; omega) hnpNe hnpVa') (Entails.refl _))
      rw [uninit_split4 hcapGtLen (by omega)]
      by_cases hEmpty : bs = []
      · have hEq0 : (BitVec.ofNat 64 bs.length == 0#64) = true := by simp [hEmpty]
        rw [hEq0]; simp only [↓reduceIte]
        refine Entails.trans ?_ hBlk5
        have hNilPts : ptsToUninit newPtr bs.length = ptsTo newPtr .full bs := by
          rw [hEmpty, List.length_nil, ptsToUninit_zero, ptsTo_nil]
        rw [hNilPts]; sep_perm
      · have hLenPos : 0 < bs.length := by
          cases bs with | nil => exact (hEmpty rfl).elim | cons _ _ => simp
        have hEq0 : (BitVec.ofNat 64 bs.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          omega
        rw [hEq0]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 4: `memmove(newPtr, dataPtr, bs.length)` -> Block 5
        prog_steps_block
        simp only [long_w0_and1 cap, show (1#64 != 0#64) = true from rfl, ↓reduceIte]
        have hDataSplit : ptsTo dataPtr .full (bs ++ [0#8]) =
            (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) :=
          ptsTo_append (by simp; omega)
        rw [hDataSplit]
        have hlenEq : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
          rw [BitVec.toNat_ofNat]; omega
        have hUninitEq : ptsToUninit newPtr bs.length =
            ptsToUninit newPtr (BitVec.ofNat 64 bs.length).toNat := by rw [hlenEq]
        rw [hUninitEq]
        prog_ext_call! hMemmove => rv
        prog_steps 1
        refine Entails.trans (Q := ⌜rv = newPtr⌝ ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
              block newPtr newCap ∗ heap physMid slotsMid ∗
              ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
              ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (strPtr + 16#64) .full dataPtr ∗
              ptsTo dataPtr .full (bs ++ [0#8]) ∗
              ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
              block dataPtr cap))
          (by rw [hDataSplit]; sep_perm)
          (pure_sepConj_elim_left fun _ => hBlk5)

/-! ## 5. Main `wpProgCall` Body Proof (`stringAppendFill_wpProgCall`) -/

public section

/-- Complete ProofLib V5 `wpProgCall` body proof for `stringAppendFill_l2`
    (`basic_string<char>::append(size_t, char)`), covering `count = 0`, SSO/Long in-place fills,
    and SSO/Long heap-growth + `_ZdlPvm` paths. -/
theorem stringAppendFill_wpProgCall
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (strPtr countBv cBv : BitVec 64)
    (hguard : countBv.toNat = 0 ∨ bs.length + countBv.toNat ≤ 22 ∨
      (Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
       ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) →
         Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
         Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail))
    (hNew : arm64V4Arch.hasCall ext 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemmove : arm64V4Arch.hasCall ext 1 2 (memcpyV4Spec .full bs))
    (hDel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      arm64V4Arch.hasCall ext 2 3 (freeBlockV4Spec heap block ptr cap physAfter slotsAfter))
    (hMemset : arm64V4Arch.hasCall ext 3 2 memsetV4Spec) :
    (LibcxxStringMatAt block strPtr bs ∗ heap physAvail slotsAvail) ⊢
      wpProgCall arm64V4Arch .erased appendFillProg ext cfg onExit 4 0
        [.int .w64 strPtr, .int .w64 countBv, .int .w64 cBv]
        (fun rets => matchGprList 1 rets fun
          | [rv] => ⌜rv = strPtr⌝ ∗
              LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
              (∃ₛ phys' slots', heap phys' slots')
          | _ => ⌜False⌝) := by
  refine wpProgCall_enter (A := arm64V4Arch) (P := appendFillProg) (sym := 4)
    (mf := { fn := stringAppendFill_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  change ((LibcxxStringMatAt block strPtr bs ∗ heap physAvail slotsAvail) ∗ emp) ⊢
    wpFnTerm (progArch arm64V4Arch .erased appendFillProg ext cfg onExit) .erased ext cfg
      stringAppendFill_l2 ab (fun rets => |==> (emp ∗ _)) (fun rets => |==> (emp ∗ _)) onExit _
  rw [sepConj_emp]
  unfold LibcxxStringMatAt
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun slack =>
      appendFill_sso_wp heap block bs physAvail slotsAvail strPtr countBv cBv
        hguard hNew hMemmove hMemset slack
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun dataPtr =>
      appendFill_long_wp heap block bs physAvail slotsAvail strPtr countBv cBv
        hguard hNew hMemmove hDel hMemset cap dataPtr

end -- public section

end VerifiedLibraries.Libcxx
