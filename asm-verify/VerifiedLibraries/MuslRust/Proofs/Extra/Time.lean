/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls.Kernel.Time
public import VerifiedLibraries.MuslRust.Proofs.Extra.Template
public import VerifiedLibraries.MuslRust.Proofs.Extra.TimeAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Generated.ExtraClockGettimeDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraGettimeofdayDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraTimeDecomp

/-!
# Stock Rust 1.98.1 `libc.a` Time Functions (`VerifiedLibraries.MuslRust.Proofs.Extra.Time`)

ProofLib V5 Tier 0 (`MidProg`) proofs for stock Rust 1.98.1 musl `clock_gettime` /
`__clock_gettime`, `gettimeofday`, and `time`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Extra

open Arm64 AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.ExtraGettimeofdayDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraTimeDecomp

/-! ## 1. Pure Arithmetic & Timespec Helpers -/

/-- Signed-magic-multiply division by `1000` for normalized nanoseconds (`0 ≤ n < 10^9`). -/
public theorem gettimeofday_nsec_div1000 (nsec : BitVec 64) (hLt : nsec.toNat < 1000000000) :
    (((nsec.truncate 32).signExtend 64 * 0x10624dd3#64).sshiftRight 38).truncate 32 -
      (nsec.truncate 32).sshiftRight 31 = BitVec.ofNat 32 (nsec.toNat / 1000) := by
  have hTN : (nsec.truncate 32).toNat = nsec.toNat := by simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hTI : (nsec.truncate 32).toInt = (nsec.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, hTN]; split <;> omega
  have hSI : ((nsec.truncate 32).signExtend 64).toInt = (nsec.toNat : Int) := by rw [BitVec.toInt_signExtend_of_le (by omega), hTI]
  have hSN : ((nsec.truncate 32).signExtend 64).toNat = nsec.toNat := by rw [BitVec.toInt_eq_toNat_cond] at hSI; split at hSI <;> omega
  have hSext : (nsec.truncate 32).signExtend 64 = BitVec.ofNat 64 nsec.toNat := BitVec.eq_of_toNat_eq (by rw [hSN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hShr31 : (nsec.truncate 32).sshiftRight 31 = 0#32 := BitVec.eq_of_toInt_eq (by
    rw [BitVec.toInt_sshiftRight, hTI, BitVec.toInt_zero, show ((nsec.toNat : Int) >>> (31 : Nat)) = (nsec.toNat : Int) / ((2 ^ 31 : Nat) : Int) by simp [Int.shiftRight_eq_div_pow]]; omega)
  rw [hSext, hShr31, BitVec.sub_zero]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]
  have hMulI : (BitVec.ofNat 64 nsec.toNat * 0x10624dd3#64).toInt = ((nsec.toNat * 274877907 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_mul, BitVec.toNat_ofNat, show (0x10624dd3#64).toNat = 274877907 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have hShiftI : ((BitVec.ofNat 64 nsec.toNat * 0x10624dd3#64).sshiftRight 38).toInt = ((nsec.toNat / 1000 : Nat) : Int) := by
    rw [BitVec.toInt_sshiftRight, hMulI, show (((nsec.toNat * 274877907 : Nat) : Int) >>> (38 : Nat)) = (((nsec.toNat * 274877907 : Nat) : Int) / ((2 ^ 38 : Nat) : Int)) by simp [Int.shiftRight_eq_div_pow]]; omega
  have hShiftN : ((BitVec.ofNat 64 nsec.toNat * 0x10624dd3#64).sshiftRight 38).toNat = nsec.toNat / 1000 := by rw [BitVec.toInt_eq_toNat_cond] at hShiftI; split at hShiftI <;> omega
  rw [hShiftN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem gettimeofday_nsec_to_usec_64 (ts : Timespec) :
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 ts.nsec.val)) *
        BitVec.signExtend 64 274877907#32).sshiftRight 38) -
      (BitVec.truncate 32 (BitVec.ofNat 64 ts.nsec.val)).sshiftRight 31) <<< 32).sshiftRight 32) = BitVec.ofNat 64 (ts.nsec.val / 1000) := by
  have hNsecLt : ts.nsec.val < 1000000000 := by have h := ts.nsec.isLt; unfold NSEC_PER_SEC at h; exact h
  have hToNat : (BitVec.ofNat 64 ts.nsec.val).toNat = ts.nsec.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [show BitVec.signExtend 64 274877907#32 = 0x10624dd3#64 by decide, gettimeofday_nsec_div1000 _ (by rw [hToNat]; exact hNsecLt), hToNat]
  have hqLt : ts.nsec.val / 1000 < 1000000 := by omega
  apply BitVec.eq_of_toInt_eq
  have h1 : (((BitVec.ofNat 32 (ts.nsec.val / 1000)).zeroExtend 64) <<< (32 : Nat)).toNat = (ts.nsec.val / 1000) * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have h2 : (((BitVec.ofNat 32 (ts.nsec.val / 1000)).zeroExtend 64) <<< (32 : Nat)).toInt = (((ts.nsec.val / 1000) * 2 ^ 32 : Nat) : Int) := by rw [BitVec.toInt_eq_toNat_cond, h1]; split <;> omega
  have h3 : (BitVec.ofNat 64 (ts.nsec.val / 1000)).toInt = ((ts.nsec.val / 1000 : Nat) : Int) := by rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  rw [BitVec.toInt_sshiftRight, h2, h3, show ((((ts.nsec.val / 1000) * 2 ^ 32 : Nat) : Int) >>> (32 : Nat)) = ((((ts.nsec.val / 1000) * 2 ^ 32 : Nat) : Int) / ((2 ^ 32 : Nat) : Int)) by simp [Int.shiftRight_eq_div_pow]]; omega

private theorem trunc32_sxtw_eq (x : BitVec 64) :
    (((x.truncate 32).zeroExtend 64 <<< (32 : Nat)).sshiftRight 32).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft]
  simp [hi, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, show 32 + i - 32 = i by omega, show ¬ (64 ≤ i) by omega]; omega

private theorem ptsTo_encodeTimespec_split (addr : BitVec 64) (dq : Dfrac) (ts : Timespec) :
    ptsTo addr dq (encodeTimespec ts) = (ptsToU64 addr dq ts.sec ∗ ptsToU64 (addr + 8#64) dq (BitVec.ofNat 64 ts.nsec.val)) := by
  unfold encodeTimespec ptsToU64; rw [ptsTo_append (by simp), leBytes64_len]
private theorem ptsTo_timeval_join (addr : BitVec 64) (dq : Dfrac) (sec usec : BitVec 64) :
    (ptsToU64 addr dq sec ∗ ptsToU64 (addr + 8#64) dq usec) = ptsTo addr dq (leBytes64 sec ++ leBytes64 usec) := by
  unfold ptsToU64; rw [ptsTo_append (by simp), leBytes64_len]

private theorem abiCallOk_init_of_uninit {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {stack n : Nat} {P : MachineRegs → Prop} {bufAddr : MachineRegs → BitVec 64}
    {oldBytes : List (BitVec 8)} {preR : MachineRegs → SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (hUninit : AbiCallOk onExit entry ctx { stackNeed := stack, pre := fun rb => ⌜P rb⌝ ∗ preR rb ∗ ptsToUninit (bufAddr rb) n, post := post }) :
    AbiCallOk onExit entry ctx { stackNeed := stack, pre := fun rb => ⌜P rb ∧ oldBytes.length = n⌝ ∗ preR rb ∗ ptsTo (bufAddr rb) .full oldBytes, post := post } := by
  rw [AbiCallOk.def_iff] at hUninit ⊢; intro rb cap hsp hcap; dsimp only at hUninit ⊢
  refine Reaches.mono_pre (P' := ⌜P rb ∧ oldBytes.length = n⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preR rb ∗ ptsTo (bufAddr rb) .full oldBytes))
    (by sep_perm) (Reaches.pure_left fun ⟨hP, hLen⟩ => ?_)
  refine Reaches.mono_pre (P' := ptsTo (bufAddr rb) .full oldBytes ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preR rb)) (by sep_perm)
    (Reaches.uninit_of_bupd_head (spatial_ptsTo_bupd_uninit_0 Entails.rfl hLen rfl) rfl rfl ?_)
  exact Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hP Entails.rfl) (by sep_perm)) (hUninit rb cap hsp hcap)

/-! ## 2. Public Contracts (`AbiSpec`) -/

public section

/-- Direct-syscall contract for `clock_gettime` / `__clock_gettime` (`*vdsoAddr = 0#64`, uninit `timespec`). -/
@[expose] def clockGettimeUninitSpec (vdsoAddr : BitVec 64) (dqVdso : Dfrac) : AbiSpec :=
  { stackNeed := 64, pre := fun rb => ⌜(rb.x0.truncate 32).toNat ≤ 7⌝ ∗ ptsToU64 vdsoAddr dqVdso 0#64 ∗ ptsToUninit rb.x1 16
    post := fun rb rb' => ptsToU64 vdsoAddr dqVdso 0#64 ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts) }
/-- Direct-syscall contract for `clock_gettime` / `__clock_gettime` (`*vdsoAddr = 0#64`, init `timespec`). -/
@[expose] def clockGettimeSpec (vdsoAddr : BitVec 64) (dqVdso : Dfrac) (oldBytes : List (BitVec 8)) : AbiSpec :=
  { stackNeed := 64, pre := fun rb => ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ oldBytes.length = 16⌝ ∗ ptsToU64 vdsoAddr dqVdso 0#64 ∗ ptsTo rb.x1 .full oldBytes
    post := fun rb rb' => ptsToU64 vdsoAddr dqVdso 0#64 ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts) }
/-- Indirect vDSO / `cgt_init` callee contract (uninit `timespec`): returns `0` or `-ENOSYS` (`-38`). -/
@[expose] def vdsoClockGettimeUninitCalleeSpec (vdsoAddr vdsoFn : BitVec 64) (dqVdso : Dfrac) (vdsoPre vdsoPost : SepProp) (vdsoStack : Nat) : AbiSpec :=
  { stackNeed := vdsoStack, pre := fun rb => ⌜(rb.x0.truncate 32).toNat ≤ 7⌝ ∗ ptsToU64 vdsoAddr dqVdso vdsoFn ∗ vdsoPre ∗ ptsToUninit rb.x1 16
    post := fun rb rb' => vdsoPost ∗ ((⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)) ∨ₛ (⌜rb'.x0.truncate 32 = (-38#32)⌝ ∗ ptsToUninit rb.x1 16)) }
/-- Indirect vDSO / `cgt_init` callee contract (init `timespec`): returns `0` or `-ENOSYS` (`-38`). -/
@[expose] def vdsoClockGettimeCalleeSpec (vdsoAddr vdsoFn : BitVec 64) (dqVdso : Dfrac) (vdsoPre vdsoPost : SepProp) (oldBytes : List (BitVec 8)) (vdsoStack : Nat) : AbiSpec :=
  { stackNeed := vdsoStack, pre := fun rb => ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ oldBytes.length = 16⌝ ∗ ptsToU64 vdsoAddr dqVdso vdsoFn ∗ vdsoPre ∗ ptsTo rb.x1 .full oldBytes
    post := fun rb rb' => vdsoPost ∗ ((⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)) ∨ₛ (⌜rb'.x0.truncate 32 = (-38#32)⌝ ∗ ptsTo rb.x1 .full oldBytes)) }
/-- General contract for `clock_gettime` when `*vdsoAddr = vdsoFn ≠ 0#64` (uninit `timespec`). -/
@[expose] def clockGettimeWithVdsoUninitSpec (vdsoAddr vdsoFn : BitVec 64) (dqVdso : Dfrac) (vdsoPre vdsoPost : SepProp) (vdsoStack : Nat) : AbiSpec :=
  { stackNeed := 32 + max 32 vdsoStack, pre := fun rb => ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ vdsoFn ≠ 0#64⌝ ∗ ptsToU64 vdsoAddr dqVdso vdsoFn ∗ vdsoPre ∗ ptsToUninit rb.x1 16
    post := fun rb rb' => vdsoPost ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts) }
/-- General contract for `clock_gettime` when `*vdsoAddr = vdsoFn ≠ 0#64` (init `timespec`). -/
@[expose] def clockGettimeWithVdsoSpec (vdsoAddr vdsoFn : BitVec 64) (dqVdso : Dfrac) (vdsoPre vdsoPost : SepProp) (oldBytes : List (BitVec 8)) (vdsoStack : Nat) : AbiSpec :=
  { stackNeed := 32 + max 32 vdsoStack, pre := fun rb => ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ oldBytes.length = 16 ∧ vdsoFn ≠ 0#64⌝ ∗ ptsToU64 vdsoAddr dqVdso vdsoFn ∗ vdsoPre ∗ ptsTo rb.x1 .full oldBytes
    post := fun rb rb' => vdsoPost ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts) }
/-- Parameterized `clock_gettime(0, tp)` callee contract consumed by `gettimeofday` and `time`. -/
@[expose] def clockGettimeRealtimeUninitCalleeSpec (cgtPre cgtPost : SepProp) (cgtStack : Nat) : AbiSpec :=
  { stackNeed := cgtStack, pre := fun rb => ⌜(rb.x0.truncate 32).toNat ≤ 7⌝ ∗ cgtPre ∗ ptsToUninit rb.x1 16
    post := fun rb rb' => cgtPost ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts) }
/-- Contract for `gettimeofday(NULL, tz)`. -/
@[expose] def gettimeofdayNullSpec : AbiSpec :=
  { stackNeed := 48, pre := fun rb => ⌜rb.x0 = 0#64⌝, post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ }
/-- Contract for `gettimeofday(tv, tz)` (`tv ≠ 0#64`, uninit 16-byte `timeval`). -/
@[expose] def gettimeofdayUninitSpec (cgtPre cgtPost : SepProp) (cgtStack : Nat) : AbiSpec :=
  { stackNeed := 48 + cgtStack, pre := fun rb => ⌜rb.x0 ≠ 0#64⌝ ∗ cgtPre ∗ ptsToUninit rb.x0 16
    post := fun rb rb' => cgtPost ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x0 .full (leBytes64 ts.sec ++ leBytes64 (BitVec.ofNat 64 (ts.nsec.val / 1000))) }
/-- Contract for `gettimeofday(tv, tz)` (`tv ≠ 0#64`, init 16-byte `timeval`). -/
@[expose] def gettimeofdaySpec (cgtPre cgtPost : SepProp) (oldBytes : List (BitVec 8)) (cgtStack : Nat) : AbiSpec :=
  { stackNeed := 48 + cgtStack, pre := fun rb => ⌜rb.x0 ≠ 0#64 ∧ oldBytes.length = 16⌝ ∗ cgtPre ∗ ptsTo rb.x0 .full oldBytes
    post := fun rb rb' => cgtPost ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x0 .full (leBytes64 ts.sec ++ leBytes64 (BitVec.ofNat 64 (ts.nsec.val / 1000))) }
/-- Contract for `time(NULL)`. -/
@[expose] def timeNullSpec (cgtPre cgtPost : SepProp) (cgtStack : Nat) : AbiSpec :=
  { stackNeed := 48 + cgtStack, pre := fun rb => ⌜rb.x0 = 0#64⌝ ∗ cgtPre, post := fun _ rb' => cgtPost ∗ ∃ₛ ts : Timespec, ⌜rb'.x0 = ts.sec⌝ }
/-- Contract for `time(t)` (`t ≠ 0#64`, uninit 8-byte `time_t`). -/
@[expose] def timeUninitSpec (cgtPre cgtPost : SepProp) (cgtStack : Nat) : AbiSpec :=
  { stackNeed := 48 + cgtStack, pre := fun rb => ⌜rb.x0 ≠ 0#64⌝ ∗ cgtPre ∗ ptsToUninit rb.x0 8
    post := fun rb rb' => cgtPost ∗ ∃ₛ ts : Timespec, ⌜rb'.x0 = ts.sec⌝ ∗ ptsTo rb.x0 .full (leBytes64 ts.sec) }
/-- Contract for `time(t)` (`t ≠ 0#64`, init 8-byte `time_t`). -/
@[expose] def timeSpec (cgtPre cgtPost : SepProp) (oldBytes : List (BitVec 8)) (cgtStack : Nat) : AbiSpec :=
  { stackNeed := 48 + cgtStack, pre := fun rb => ⌜rb.x0 ≠ 0#64 ∧ oldBytes.length = 8⌝ ∗ cgtPre ∗ ptsTo rb.x0 .full oldBytes
    post := fun rb rb' => cgtPost ∗ ∃ₛ ts : Timespec, ⌜rb'.x0 = ts.sec⌝ ∗ ptsTo rb.x0 .full (leBytes64 ts.sec) }

end

/-! ## 3. `clock_gettime` (`__clock_gettime`) Proof -/

private def syscallRetOkV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => match args with | [r] => ⌜r.as64 < syscallErrThreshold⌝ | _ => ⌜False⌝
  post := fun args rets => match args with | [r] => (match rets with | [.int .w64 ret] => ⌜ret = r.as64⌝ | _ => ⌜False⌝) | _ => ⌜False⌝

private def sysClockGettimeV4Spec (bufPreOf : BitVec 64 → SepProp) : V4CallSpec SepProp where
  cc := 1
  pre := fun args => match args with | [nr, clk, tp] => ⌜nr.as64 = SYS_CLOCK_GETTIME ∧ (clk.as64.truncate 32).toNat ≤ 7⌝ ∗ bufPreOf tp.as64 | _ => ⌜False⌝
  post := fun args rets => match args with | [_, _, tp] => (match rets with | [.int .w64 ret] => ⌜ret = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo tp.as64 .full (encodeTimespec ts) | _ => ⌜False⌝) | _ => ⌜False⌝

private def cgtEnvCtx (pl : LinkPlacement) (bufPreOf : BitVec 64 → SepProp)
    (callsInd : BitVec 64 → CallConvId → V4CallSpec SepProp → Prop) : Arm64EnvCtx where
  symAddr := fun s => if s == 10 then pl.atomAddr vdsoFuncCanonAtomId else 0#64
  calls := fun s c sp => (s = 1 ∧ c = 3 ∧ sp = syscallRetOkV4Spec) ∨ (s = 2 ∧ c = 1 ∧ sp = sysClockGettimeV4Spec bufPreOf)
  callsInd := callsInd
  callConvs := muslCcTable

private theorem cgt_blk3_wp {onExit : ProcessOutcome → Prop} (envCtx : Arm64EnvCtx) (tp : BitVec 64)
    (frameRes : SepProp) (bufPreOf : BitVec 64 → SepProp)
    (hSvc : envCtx.calls 2 1 (sysClockGettimeV4Spec bufPreOf)) (hRet : envCtx.calls 1 3 syscallRetOkV4Spec)
    (clk tpPtr : BitVec 64) (hClk : (clk.truncate 32).toNat ≤ 7) (ab : AllocaId → BitVec 64) :
    (frameRes ∗ bufPreOf tpPtr) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } extraClockGettime_l2 ab
        (fun rets => |==> (emp ∗ (frameRes ∗ ⌜rets = [.int .w64 0#64]⌝ ∗ ∃ₛ ts : Timespec, ptsTo tpPtr .full (encodeTimespec ts))))
        (fun rets => |==> (emp ∗ (frameRes ∗ ⌜rets = [.int .w64 0#64]⌝ ∗ ∃ₛ ts : Timespec, ptsTo tpPtr .full (encodeTimespec ts))))
        (fun o _ => onExit o) 3 [.int .w64 tpPtr, .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 clk))] := by
  prog_enter; prog_steps_block
  have hClk' : ((((clk.truncate 32).zeroExtend 64 <<< (32 : Nat)).sshiftRight 32).truncate 32).toNat ≤ 7 := by rw [trunc32_sxtw_eq]; exact hClk
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx _ _ _ (F := frameRes) (spec := sysClockGettimeV4Spec bufPreOf) hSvc ?_ ?_
  · change (frameRes ∗ bufPreOf tpPtr) ⊢ ((⌜113#64 = SYS_CLOCK_GETTIME ∧ ((((clk.truncate 32).zeroExtend 64 <<< (32 : Nat)).sshiftRight 32).truncate 32).toNat ≤ 7⌝ ∗ bufPreOf tpPtr) ∗ frameRes)
    exact Entails.trans (by sep_perm) (sepConj_mono_left frameRes (pure_sepConj_intro_left ⟨rfl, hClk'⟩ Entails.rfl))
  · intro rets; dsimp only [sysClockGettimeV4Spec, envGetList, List.map]; split
    · rename_i v; change ((⌜v = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo tpPtr .full (encodeTimespec ts)) ∗ frameRes) ⊢ _
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hV0 => ?_; subst hV0
      rw [sepExists_sepConj_left]; refine sepExists_elim fun ts => ?_; prog_steps_block; prog_steps_block
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx _ _ _ (F := frameRes ∗ ptsTo tpPtr .full (encodeTimespec ts)) (spec := syscallRetOkV4Spec) hRet ?_ ?_
      · change (ptsTo tpPtr .full (encodeTimespec ts) ∗ frameRes) ⊢ (⌜((0#64 <<< 32).sshiftRight 32) < syscallErrThreshold⌝ ∗ (frameRes ∗ ptsTo tpPtr .full (encodeTimespec ts)))
        exact pure_sepConj_intro_left (by decide) (by sep_perm)
      · intro rets2; dsimp only [syscallRetOkV4Spec, envGetList, List.map]; split
        · rename_i v2; change (⌜v2 = ((0#64 <<< 32).sshiftRight 32)⌝ ∗ (frameRes ∗ ptsTo tpPtr .full (encodeTimespec ts))) ⊢ _
          refine pure_sepConj_elim_left fun hR2 => ?_; have hV2 : v2 = 0#64 := by rw [hR2]; decide
          subst hV2; prog_steps_block; refine Entails.trans ?_ (bupd_intro _)
          exact Entails.trans (by sep_perm) (sepConj_mono_right emp (sepConj_mono_right frameRes (pure_sepConj_intro_left rfl (sepExists_intro _ ts))))
        · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim

section MainProofs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPersCtx : SepPersistent ctx]

private theorem cgt_canon_ok (maxCalleeStack indStack : Nat) (hMaxGeRet : 32 ≤ maxCalleeStack) (hMaxGeInd : indStack ≤ maxCalleeStack)
    (hStackBnd : 32 + maxCalleeStack ≤ 2 ^ 64 - 16) (bufPreOf : BitVec 64 → SepProp)
    (callsInd : BitVec 64 → CallConvId → V4CallSpec SepProp → Prop) (v4Spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (v4Spec.pre args)] [∀ args rets, SepNoTpidr (v4Spec.post args rets)]
    (abiSpec : AbiSpec) (hStack : 32 + maxCalleeStack ≤ abiSpec.stackNeed) (hCode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hVen80 : pl.veneerAt clockGettimeCanonAtom.id 0x80 = none) (hVen8c : pl.veneerAt clockGettimeCanonAtom.id 0x8c = none)
    (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hIndCalls : ∀ sig fnPtr spec, callConvToCallSig? cc2_1 indStack .sysv = some sig → callsInd fnPtr 5 spec → ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hSvcStep : ∀ (pc0 : BitVec 64) (rb : MachineRegs), pc0.toNat % 4 = 0 → rb.x8 = SYS_CLOCK_GETTIME → (rb.x0.truncate 32).toNat ≤ 7 →
      Reaches onExit pc0 (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ (regsOwn rb ∗ bufPreOf rb.x1))
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ ∃ₛ ts : Timespec, regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x1 .full (encodeTimespec ts)))
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc2_1 rb))
    (hPost : ∀ rb rb' : MachineRegs, v4Spec.post (readCallConvArgs cc2_1 rb) (readCallConvRets cc2_1 rb') ⊢ abiSpec.post rb rb')
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ emp) ⊢ wpFnTerm arm64V4Arch .erased (cgtEnvCtx pl bufPreOf callsInd) { tlsBase := tp } extraClockGettime_l2 ab
        (fun rets => |==> (emp ∗ v4Spec.post args rets)) (fun rets => |==> (emp ∗ v4Spec.post args rets)) (fun o _ => onExit o) args) :
    AbiCallOk onExit (pl.atomAddr clockGettimeCanonAtom.id) ctx abiSpec := by
  have hVen : ctx ⊢ AtomVeneersLoaded clockGettimeCanonAtom pl := by
    refine Entails.trans (Entails.trans (Entails.of_eq (sepConj_emp ctx).symm) (sepConj_elim_right _ _)) (atomVeneersLoaded_of_relocs fun r hMem hKind => ?_)
    simp only [clockGettimeCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · cases hKind <;> simp_all
    · cases hKind <;> simp_all
    · exact hVen80
    · exact hVen8c
  have hL1 := muslAtomBridge_abiLowerSoundTermTpidrWith onExit clockGettimeCanonAtom pl ctx muslCcTable cc2_1 extraClockGettime_hints extraClockGettime_l1 (cgtEnvCtx pl bufPreOf callsInd)
    maxCalleeStack (fun _ => 32) rfl (fun _ h => h) hCode hVen extraClockGettime_cert1
    (by intro d hd; simp only [extraClockGettime_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact hMaxGeRet)
    (by intro desc calleeCc sig spec hMem hCc hSig hCall; simp only [extraClockGettime_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
        have hCcEq : calleeCc = cc1_1 := by have hLk : muslCcTable.lookup 3 = some cc1_1 := rfl; rw [hLk] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq; rcases hCall with ⟨_, _, rfl⟩ | ⟨hEq, _, _⟩
        · exact ⟨by simp [LinkPlacement.isUndefWeakTarget], by
            simpa [LinkPlacement.resolveTarget] using abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 32)
              (fun _ => by dsimp only [syscallRetOkV4Spec, syscallRetOkSpec, readCallConvArgs, cc1_1, Arm64Loc.readMachineRegs, Val.as64]; exact Entails.rfl)
              (fun _ _ => by dsimp only [syscallRetOkV4Spec, syscallRetOkSpec, readCallConvArgs, readCallConvRets, cc1_1, Arm64Loc.readMachineRegs, Val.as64]; exact Entails.rfl) hSyscallRet⟩
        · cases hEq)
    (hStackBound := hStackBnd) (indCalleeStack := fun _ => indStack)
    (hIndStackLe := by intro d hd; simp only [extraClockGettime_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact hMaxGeInd)
    (hDataRefs := by intro desc hMem; simp only [extraClockGettime_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem; simp [LinkPlacement.resolveTarget, cgtEnvCtx, vdsoFuncCanonAtomId])
    (hIndCalls := by intro desc calleeCc sig fnPtr spec hMem hCc hSig hInd; simp only [extraClockGettime_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
                     have hCcEq : calleeCc = cc2_1 := by have hLk : muslCcTable.lookup 5 = some cc2_1 := rfl; rw [hLk] at hCc; exact Option.some.inj hCc.symm
                     subst hCcEq; exact hIndCalls sig fnPtr spec hSig hInd)
    (hSvcCalls := by
      intro desc spec hMem _ hCall pc0 rb tp0 hAl; simp only [extraClockGettime_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
      rcases hCall with ⟨hEq, _, _⟩ | ⟨_, _, rfl⟩; · cases hEq
      dsimp only [sysClockGettimeV4Spec, Val.as64, List.map, Arm64Loc.readMachineRegs]
      refine Reaches.mono_pre (P' := ⌜rb.x8 = SYS_CLOCK_GETTIME ∧ (rb.x0.truncate 32).toNat ≤ 7⌝ ∗ (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0 ∗ bufPreOf rb.x1)) (by sep_perm) (Reaches.pure_left fun ⟨hNr, hClk⟩ => ?_)
      refine Reaches.conseq (by sep_perm) (fun pc' => ?_) (Reaches.frame (R := ctx ∗ tpidrOwn .discarded tp0) (hSvcStep pc0 rb hAl hNr hClk))
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_); rw [sepExists_sepConj_left]; refine sepExists_elim fun ts => ?_
      refine Entails.trans (by sep_perm) (sepConj_mono_right (tpidrOwn .discarded tp0) (Entails.trans ?_ (sepExists_intro _ 0#64)))
      exact Entails.trans (by sep_perm) (sepConj_mono_right (regsOwn { rb with x0 := 0#64 }) (pure_sepConj_intro_left rfl (Entails.trans (sepConj_elim_left _ ctx) (sepExists_intro _ ts)))))
    (hSvcExiting := by intro desc _ hMem hEx; simp only [extraClockGettime_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem; simp at hEx)
  have hLower := Arm64AbiLowerSoundTermTpidrWith.of_refines (hAlloc := by decide) (hCtx := Entails.rfl)
    (hRef := L2.checkRaise_sound_term arm64V4Arch .erased ctx hPersCtx extraClockGettime_l1 extraClockGettime_l2 L2.L2Hints.default (by intro _ _ h; cases h) (by intro _ _ h; cases h) extraClockGettime_cert2) (hLower := hL1)
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith hLower (spec := v4Spec) (fun tp args ab _ => hWp tp args ab)
  rw [AbiCallOk.def_iff] at hOk ⊢; intro rb cap hsp hcap
  exact Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb'))))) (hOk rb cap hsp (Nat.le_trans hStack hcap))

private theorem clock_gettime_direct_canon_ok (dqVdso : Dfrac) (hCode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hVen80 : pl.veneerAt clockGettimeCanonAtom.id 0x80 = none) (hVen8c : pl.veneerAt clockGettimeCanonAtom.id 0x8c = none)
    (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr clockGettimeCanonAtom.id) ctx (clockGettimeUninitSpec (pl.atomAddr vdsoFuncCanonAtomId) dqVdso) := by
  let vdsoAddr := pl.atomAddr vdsoFuncCanonAtomId
  let v4Spec : V4CallSpec SepProp :=
    { cc := 5,
      pre := fun args => match args with | [.int .w64 clk, .int .w64 tpPtr] => ⌜(clk.truncate 32).toNat ≤ 7⌝ ∗ ptsToU64 vdsoAddr dqVdso 0#64 ∗ ptsToUninit tpPtr 16 | _ => ⌜False⌝,
      post := fun args rets => match args with | [_, .int .w64 tpPtr] => ptsToU64 vdsoAddr dqVdso 0#64 ∗ ⌜rets = [.int .w64 0#64]⌝ ∗ ∃ₛ ts : Timespec, ptsTo tpPtr .full (encodeTimespec ts) | _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := fun args => by dsimp only [v4Spec]; split <;> first | (unfold ptsToU64; exact inferInstance) | exact inferInstance
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun args rets => by dsimp only [v4Spec]; split <;> first | (unfold ptsToU64; exact inferInstance) | exact inferInstance
  refine cgt_canon_ok 32 32 (Nat.le_refl 32) (Nat.le_refl 32) (by omega) (fun p => ptsToUninit p 16) (fun _ _ _ => False) v4Spec
    (clockGettimeUninitSpec vdsoAddr dqVdso) (Nat.le_refl 64) hCode hVen80 hVen8c hSyscallRet (fun _ _ _ _ h => False.elim h) (fun _ _ hA hN hC => Reaches.step_sys_clock_gettime_uninit hA hN hC)
    (fun _ => by dsimp only [v4Spec, clockGettimeUninitSpec, readCallConvArgs, cc2_1, Arm64Loc.readMachineRegs]; exact Entails.rfl)
    (fun _ rb' => by dsimp only [v4Spec, clockGettimeUninitSpec, readCallConvArgs, readCallConvRets, cc2_1, Arm64Loc.readMachineRegs]; refine sepConj_mono_right _ (pure_sepConj_elim_left fun hEq => pure_sepConj_intro_left (by injection hEq with h1; injection h1) Entails.rfl)) ?_
  intro tp args ab; dsimp only [v4Spec]; split
  · rename_i clk tpPtr; rw [sepConj_emp]; refine pure_sepConj_elim_left fun hClk => ?_; prog_enter; prog_steps_block
    exact cgt_blk3_wp _ tp (ptsToU64 vdsoAddr dqVdso 0#64) (fun p => ptsToUninit p 16) (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩) clk tpPtr hClk ab
  · exact pure_sepConj_elim_left False.elim

private theorem clock_gettime_vdso_canon_ok (vdsoFn : BitVec 64) (dqVdso : Dfrac) (vdsoPre vdsoPost : SepProp)
    [SepNoTpidr vdsoPre] [SepNoTpidr vdsoPost] (Pextra : Prop) (bufPreOf : BitVec 64 → SepProp) [∀ p, SepNoTpidr (bufPreOf p)]
    (vdsoStack : Nat) (hStackBnd : 32 + max 32 vdsoStack ≤ 2 ^ 64 - 16) (hCode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hVen80 : pl.veneerAt clockGettimeCanonAtom.id 0x80 = none) (hVen8c : pl.veneerAt clockGettimeCanonAtom.id 0x8c = none)
    (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hVdso : AbiCallOk onExit vdsoFn ctx
      { stackNeed := vdsoStack,
        pre := fun rb => ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ Pextra⌝ ∗ ptsToU64 (pl.atomAddr vdsoFuncCanonAtomId) dqVdso vdsoFn ∗ vdsoPre ∗ bufPreOf rb.x1,
        post := fun rb rb' => vdsoPost ∗ ((⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)) ∨ₛ (⌜rb'.x0.truncate 32 = (-38#32)⌝ ∗ bufPreOf rb.x1)) })
    (hSvcStep : Pextra → ∀ (pc0 : BitVec 64) (rb : MachineRegs), pc0.toNat % 4 = 0 → rb.x8 = SYS_CLOCK_GETTIME → (rb.x0.truncate 32).toNat ≤ 7 →
      Reaches onExit pc0 (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ (regsOwn rb ∗ bufPreOf rb.x1))
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ ∃ₛ ts : Timespec, regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x1 .full (encodeTimespec ts)))
    (abiSpec : AbiSpec) (hStack : 32 + max 32 vdsoStack ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ Pextra ∧ vdsoFn ≠ 0#64⌝ ∗ ptsToU64 (pl.atomAddr vdsoFuncCanonAtomId) dqVdso vdsoFn ∗ vdsoPre ∗ bufPreOf rb.x1)
    (hAbiPost : ∀ rb rb' : MachineRegs, (vdsoPost ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)) ⊢ abiSpec.post rb rb') :
    AbiCallOk onExit (pl.atomAddr clockGettimeCanonAtom.id) ctx abiSpec := by
  let vdsoAddr := pl.atomAddr vdsoFuncCanonAtomId; let bufP := fun p => ⌜Pextra⌝ ∗ bufPreOf p
  let vdsoV4 : V4CallSpec SepProp :=
    { cc := 5,
      pre := fun args => match args with | [.int .w64 clk, .int .w64 tpPtr] => ⌜(clk.truncate 32).toNat ≤ 7 ∧ Pextra⌝ ∗ ptsToU64 vdsoAddr dqVdso vdsoFn ∗ vdsoPre ∗ bufPreOf tpPtr | _ => ⌜False⌝,
      post := fun args rets => match args with | [_, .int .w64 tpPtr] => (match rets with | [.int .w64 r] => vdsoPost ∗ ((⌜r = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo tpPtr .full (encodeTimespec ts)) ∨ₛ (⌜r.truncate 32 = (-38#32)⌝ ∗ bufPreOf tpPtr)) | _ => ⌜False⌝) | _ => ⌜False⌝ }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 5,
      pre := fun args => match args with | [.int .w64 clk, .int .w64 tpPtr] => ⌜(clk.truncate 32).toNat ≤ 7 ∧ Pextra ∧ vdsoFn ≠ 0#64⌝ ∗ ptsToU64 vdsoAddr dqVdso vdsoFn ∗ vdsoPre ∗ bufPreOf tpPtr | _ => ⌜False⌝,
      post := fun args rets => match args with | [_, .int .w64 tpPtr] => vdsoPost ∗ ⌜rets = [.int .w64 0#64]⌝ ∗ ∃ₛ ts : Timespec, ptsTo tpPtr .full (encodeTimespec ts) | _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := fun args => by dsimp only [v4Spec]; split <;> first | (unfold ptsToU64; exact inferInstance) | exact inferInstance
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun args rets => by dsimp only [v4Spec]; split <;> exact inferInstance
  refine cgt_canon_ok (max 32 vdsoStack) vdsoStack (Nat.le_max_left 32 vdsoStack) (Nat.le_max_right 32 vdsoStack) hStackBnd
    bufP (fun fp c sp => fp = vdsoFn ∧ c = 5 ∧ sp = vdsoV4) v4Spec abiSpec hStack hCode hVen80 hVen8c hSyscallRet
    (by intro sig fnPtr sp hSig hInd; rcases hInd with ⟨rfl, _, rfl⟩
        exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl vdsoStack)
          (fun _ => by dsimp only [vdsoV4, readCallConvArgs, cc2_1, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          (fun _ _ => by dsimp only [vdsoV4, readCallConvArgs, readCallConvRets, cc2_1, Arm64Loc.readMachineRegs]; exact Entails.rfl) hVdso)
    (fun pc0 rb hAl hNr hClk => by
      dsimp only [bufP]
      exact Reaches.mono_pre (P' := ⌜Pextra⌝ ∗ (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ (regsOwn rb ∗ bufPreOf rb.x1)))
        (by sep_perm) (Reaches.pure_left fun hEx => hSvcStep hEx pc0 rb hAl hNr hClk))
    (fun rb => by dsimp only [v4Spec, readCallConvArgs, cc2_1, Arm64Loc.readMachineRegs]; exact hAbiPre rb)
    (fun rb rb' => by
      dsimp only [v4Spec, readCallConvArgs, readCallConvRets, cc2_1, Arm64Loc.readMachineRegs]
      refine Entails.trans ?_ (hAbiPost rb rb'); refine sepConj_mono_right _ (pure_sepConj_elim_left fun hEq => ?_)
      exact pure_sepConj_intro_left (by injection hEq with h1; injection h1) Entails.rfl) ?_
  intro tp args ab; dsimp only [v4Spec]; split
  · rename_i clk tpPtr; rw [sepConj_emp]; refine pure_sepConj_elim_left fun ⟨hClk, hEx, hNe⟩ => ?_
    prog_enter; prog_steps_block; prog_branch; prog_steps_block
    refine ProofLib.V4.Tactics.wpOps_callInd_erased_rule arm64V4Arch _ _ _ _ (F := emp) (spec := vdsoV4) ⟨rfl, rfl, rfl⟩ ?_ ?_
    · change _ ⊢ (vdsoV4.pre [.int .w64 clk, .int .w64 tpPtr] ∗ emp)
      exact Entails.trans (pure_sepConj_intro_left ⟨hClk, hEx⟩ Entails.rfl) (Entails.of_eq (sepConj_emp _).symm)
    · intro rets; change (vdsoV4.post [.int .w64 clk, .int .w64 tpPtr] rets ∗ emp) ⊢ _
      dsimp only [vdsoV4]; refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_; split
      · rename_i r; rw [sepOr_sepConj_right]; refine sepOr_elim ?_ ?_
        · rw [sepConj_comm, sepConj_assoc]; refine pure_sepConj_elim_left fun hR0 => ?_; subst hR0
          rw [sepExists_sepConj_left]; refine sepExists_elim fun ts => ?_; prog_steps_block; prog_steps_block; refine Entails.trans ?_ (bupd_intro _)
          exact Entails.trans (by sep_perm) (sepConj_mono_right emp (sepConj_mono_right vdsoPost (pure_sepConj_intro_left rfl (sepExists_intro _ ts))))
        · rw [sepConj_comm, sepConj_assoc]; refine pure_sepConj_elim_left fun hR38 => ?_; rw [sepConj_comm]; prog_steps_block
          have hNe0 : (BitVec.truncate 32 r == 0#32) = false := by rw [hR38]; decide
          prog_branch; prog_steps_block
          have hNe22 : (BitVec.truncate 32 r + 22#32 == 0#32) = false := by rw [hR38]; decide
          prog_branch
          exact Entails.trans (sepConj_mono_right vdsoPost (pure_sepConj_intro_left hEx Entails.rfl))
            (cgt_blk3_wp _ tp vdsoPost bufP (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩) clk tpPtr hClk ab)
      · exact pure_elim False.elim
  · exact pure_sepConj_elim_left False.elim

public section

variable {atom : CodeAtom} {idMap : AtomId → AtomId} {dqVdso : Dfrac} {oldBytes : List (BitVec 8)}
  {vdsoFn : BitVec 64} {vdsoPre vdsoPost : SepProp} {vdsoStack : Nat}

theorem clock_gettime_uninit_codeAtom_ok (hMatch : matchesCodeAtomTemplate idMap clockGettimeCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen80 : pl.veneerAt atom.id 0x80 = none) (hVen8c : pl.veneerAt atom.id 0x8c = none)
    (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (clockGettimeUninitSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) dqVdso) := by
  have hOk := clock_gettime_direct_canon_ok (onExit := onExit) (pl := remapAtomPlacement idMap pl) (ctx := ctx) dqVdso
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) (by rw [remapAtomPlacement_veneerAt hMatch]; exact hVen80) (by rw [remapAtomPlacement_veneerAt hMatch]; exact hVen8c) hSyscallRet
  rw [remapAtomPlacement_atomAddr hMatch] at hOk; exact hOk
theorem clock_gettime_uninit_codeAtom_sym_ok {sym : String} (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hMatch : matchesCodeAtomTemplate idMap clockGettimeCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen80 : pl.veneerAt atom.id 0x80 = none) (hVen8c : pl.veneerAt atom.id 0x8c = none) (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx (clockGettimeUninitSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) dqVdso) := by rw [hsym]; exact clock_gettime_uninit_codeAtom_ok hMatch hCode hVen80 hVen8c hSyscallRet
theorem clock_gettime_codeAtom_ok (hMatch : matchesCodeAtomTemplate idMap clockGettimeCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen80 : pl.veneerAt atom.id 0x80 = none) (hVen8c : pl.veneerAt atom.id 0x8c = none) (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (clockGettimeSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) dqVdso oldBytes) := abiCallOk_init_of_uninit (clock_gettime_uninit_codeAtom_ok hMatch hCode hVen80 hVen8c hSyscallRet)
theorem clock_gettime_codeAtom_sym_ok {sym : String} (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hMatch : matchesCodeAtomTemplate idMap clockGettimeCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen80 : pl.veneerAt atom.id 0x80 = none) (hVen8c : pl.veneerAt atom.id 0x8c = none) (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx (clockGettimeSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) dqVdso oldBytes) := by rw [hsym]; exact clock_gettime_codeAtom_ok hMatch hCode hVen80 hVen8c hSyscallRet

theorem clock_gettime_vdso_uninit_codeAtom_ok [SepNoTpidr vdsoPre] [SepNoTpidr vdsoPost]
    (hStackBnd : 32 + max 32 vdsoStack ≤ 2 ^ 64 - 16 := by omega) (hMatch : matchesCodeAtomTemplate idMap clockGettimeCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen80 : pl.veneerAt atom.id 0x80 = none) (hVen8c : pl.veneerAt atom.id 0x8c = none) (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hVdso : AbiCallOk onExit vdsoFn ctx (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (clockGettimeWithVdsoUninitSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack) := by
  have hVdso' : AbiCallOk onExit vdsoFn ctx { stackNeed := vdsoStack, pre := fun rb => ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ True⌝ ∗ ptsToU64 (pl.atomAddr (idMap vdsoFuncCanonAtomId)) dqVdso vdsoFn ∗ vdsoPre ∗ ptsToUninit rb.x1 16, post := (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack).post } := by
    rw [AbiCallOk.def_iff] at hVdso ⊢; intro rb cap hsp hcap; exact Reaches.mono_pre (by simp only [and_true]; exact Entails.rfl) (hVdso rb cap hsp hcap)
  have hOk := clock_gettime_vdso_canon_ok (onExit := onExit) (pl := remapAtomPlacement idMap pl) (ctx := ctx) vdsoFn dqVdso vdsoPre vdsoPost True (fun p => ptsToUninit p 16) vdsoStack hStackBnd
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) (by rw [remapAtomPlacement_veneerAt hMatch]; exact hVen80) (by rw [remapAtomPlacement_veneerAt hMatch]; exact hVen8c)
    hSyscallRet hVdso' (fun _ _ _ hA hN hC => Reaches.step_sys_clock_gettime_uninit hA hN hC)
    (clockGettimeWithVdsoUninitSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack) (Nat.le_refl _)
    (fun _ => pure_sepConj_elim_left fun ⟨hC, hNe⟩ => pure_sepConj_intro_left ⟨hC, trivial, hNe⟩ Entails.rfl) (fun _ _ => Entails.rfl)
  rw [remapAtomPlacement_atomAddr hMatch] at hOk; exact hOk
theorem clock_gettime_vdso_uninit_codeAtom_sym_ok {sym : String} [SepNoTpidr vdsoPre] [SepNoTpidr vdsoPost] (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hStackBnd : 32 + max 32 vdsoStack ≤ 2 ^ 64 - 16 := by omega) (hMatch : matchesCodeAtomTemplate idMap clockGettimeCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen80 : pl.veneerAt atom.id 0x80 = none) (hVen8c : pl.veneerAt atom.id 0x8c = none) (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hVdso : AbiCallOk onExit vdsoFn ctx (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)) :
    AbiCallOk onExit (pl.symAddr sym) ctx (clockGettimeWithVdsoUninitSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack) := by
  rw [hsym]; exact clock_gettime_vdso_uninit_codeAtom_ok hStackBnd hMatch hCode hVen80 hVen8c hSyscallRet hVdso
theorem clock_gettime_vdso_codeAtom_ok [SepNoTpidr vdsoPre] [SepNoTpidr vdsoPost]
    (hStackBnd : 32 + max 32 vdsoStack ≤ 2 ^ 64 - 16 := by omega) (hMatch : matchesCodeAtomTemplate idMap clockGettimeCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen80 : pl.veneerAt atom.id 0x80 = none) (hVen8c : pl.veneerAt atom.id 0x8c = none) (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hVdso : AbiCallOk onExit vdsoFn ctx (vdsoClockGettimeCalleeSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (clockGettimeWithVdsoSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack) := by
  have hOk := clock_gettime_vdso_canon_ok (onExit := onExit) (pl := remapAtomPlacement idMap pl) (ctx := ctx) vdsoFn dqVdso vdsoPre vdsoPost (oldBytes.length = 16) (fun p => ptsTo p .full oldBytes) vdsoStack hStackBnd
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) (by rw [remapAtomPlacement_veneerAt hMatch]; exact hVen80) (by rw [remapAtomPlacement_veneerAt hMatch]; exact hVen8c) hSyscallRet hVdso
    (fun hLen _ _ hAl hNr hClk => Reaches.step_sys_clock_gettime hAl hNr hClk hLen)
    (clockGettimeWithVdsoSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
  rw [remapAtomPlacement_atomAddr hMatch] at hOk; exact hOk
theorem clock_gettime_vdso_codeAtom_sym_ok {sym : String} [SepNoTpidr vdsoPre] [SepNoTpidr vdsoPost] (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hStackBnd : 32 + max 32 vdsoStack ≤ 2 ^ 64 - 16 := by omega) (hMatch : matchesCodeAtomTemplate idMap clockGettimeCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen80 : pl.veneerAt atom.id 0x80 = none) (hVen8c : pl.veneerAt atom.id 0x8c = none) (hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hVdso : AbiCallOk onExit vdsoFn ctx (vdsoClockGettimeCalleeSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack)) :
    AbiCallOk onExit (pl.symAddr sym) ctx (clockGettimeWithVdsoSpec (pl.atomAddr (idMap vdsoFuncCanonAtomId)) vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack) := by
  rw [hsym]; exact clock_gettime_vdso_codeAtom_ok hStackBnd hMatch hCode hVen80 hVen8c hSyscallRet hVdso

end

/-! ## 4. `gettimeofday` Proof (V5 Tier 0 `MidProg`) -/

private def cgtCalleeV4Spec (cgtPre cgtPost : SepProp) : V4CallSpec SepProp where
  cc := 1
  pre := fun args => match args with | [.int .w64 clk, .int .w64 tpPtr] => ⌜(clk.truncate 32).toNat ≤ 7⌝ ∗ cgtPre ∗ ptsToUninit tpPtr 16 | _ => ⌜False⌝
  post := fun args rets => match args with | [_, .int .w64 tpPtr] => (match rets with | [.int .w64 ret] => cgtPost ∗ ⌜ret = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo tpPtr .full (encodeTimespec ts) | _ => ⌜False⌝) | _ => ⌜False⌝

private theorem cgt_callee_extSound (cgtPre cgtPost : SepProp) (cgtStack : Nat) (selfAddr : BitVec 64) (cgtSym : String)
    (ccTbl : CallConvTable Arm64Loc) (hLk1 : ccTbl.lookup 1 = some (aapcs64CallConv 2 1 0 0 false))
    (hCgt : AbiCallOk onExit (pl.symAddr cgtSym) ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) :
    Arm64ExtSound onExit ctx
      (({ symAddr := fun s => if s == 100 then selfAddr else pl.symAddr cgtSym
          calls := fun _ _ _ => False, callsInd := fun _ _ _ => False, callConvs := ccTbl } : Arm64EnvCtx).withCall 0 1 (cgtCalleeV4Spec cgtPre cgtPost))
      (fun s => if s == 100 then 48 + cgtStack else cgtStack) .sysv := by
  intro s cId cc sig sp hCall hLk hSig; rcases hCall with ⟨rfl, rfl, rfl⟩ | hF
  · change ccTbl.lookup 1 = some cc at hLk; rw [hLk1] at hLk; have hCc := Option.some.inj hLk.symm; subst hCc
    exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl cgtStack)
      (fun _ => by dsimp only [cgtCalleeV4Spec, clockGettimeRealtimeUninitCalleeSpec, readCallConvArgs, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
      (fun _ _ => by dsimp only [cgtCalleeV4Spec, clockGettimeRealtimeUninitCalleeSpec, readCallConvArgs, readCallConvRets, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl) hCgt
  · exact False.elim hF

private theorem matches_gtodAtomOf (id : AtomId) : matchesCodeAtomTemplate (fun _ => id) gettimeofdayCanonAtom (gettimeofdayAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, gettimeofdayAtomOf, gettimeofdayCanonAtom, remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem gtod_prog_linked (ext : Arm64EnvCtx) (cgtStack : Nat)
    (hExtSound : Arm64ExtSound onExit ctx ext (fun s => if s == 100 then 48 + cgtStack else cgtStack) .sysv)
    (hSymGtod : ext.symAddr 100 = pl.atomAddr gettimeofdayCanonAtom.id)
    (hSymCgt : ext.symAddr 0 = pl.symAddr "clock_gettime") (hConvs : ext.callConvs = extraGettimeofday_ccTable)
    (hCode : ctx ⊢ CodeAtomLoaded gettimeofdayCanonAtom pl) (hVen : pl.veneerAt gettimeofdayCanonAtom.id 0x1c = none) :
    Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 100 { fn := extraGettimeofday_l2, cc := 0, abPred := fun _ => True })
      ext (fun s => if s == 100 then 48 + cgtStack else cgtStack) .sysv := by
  have hVenL : ctx ⊢ AtomVeneersLoaded gettimeofdayCanonAtom pl := by
    refine Entails.trans (Entails.trans (Entails.of_eq (sepConj_emp ctx).symm) (sepConj_elim_right _ _)) (atomVeneersLoaded_of_relocs fun r hMem _ => ?_)
    simp only [gettimeofdayCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem; exact hVen
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (cc := extraGettimeofday_cc) (by rw [hConvs]; rfl) ?_
  intro envCtx _ _ _ hEnv
  have hSound := extraGettimeofday_lowerSoundWith onExit pl ctx envCtx cgtStack (fun _ => cgtStack) hCode hVenL
    (by intro d hd; simp only [extraGettimeofday_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact Nat.le_refl _)
    (by intro desc calleeCc sig spec hMem hCc hSig hCall
        simp only [extraGettimeofday_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
        have hFn := hEnv 0 1 calleeCc sig spec (by rw [hConvs]; exact hCc) hSig hCall; rw [hSymCgt] at hFn
        exact ⟨by simp [LinkPlacement.isUndefWeakTarget], by simpa [LinkPlacement.resolveTarget] using hFn⟩)
  rw [hSymGtod]; exact arm64NoTpidr_to_with hSound.forget

private theorem gettimeofday_null_canon_ok (hCode : ctx ⊢ CodeAtomLoaded gettimeofdayCanonAtom pl) (hVen : pl.veneerAt gettimeofdayCanonAtom.id 0x1c = none) :
    AbiCallOk onExit (pl.atomAddr gettimeofdayCanonAtom.id) ctx gettimeofdayNullSpec := by
  let ext : Arm64EnvCtx := { symAddr := fun s => if s == 100 then pl.atomAddr gettimeofdayCanonAtom.id else pl.symAddr "clock_gettime"
                             calls := fun _ _ _ => False, callsInd := fun _ _ _ => False, callConvs := extraGettimeofday_ccTable }
  have hLinked := gtod_prog_linked (onExit := onExit) (pl := pl) (ctx := ctx) ext 0 (fun _ _ _ _ _ h => False.elim h) rfl rfl rfl hCode hVen
  refine abiCallOk_of_wpProgCall_gpr (nArgs := 2) (nRets := 1) (sym := 100) (ccId := 0) (tp := 0#64) hLinked rfl (Nat.le_refl 48)
    (fun xs => match xs with | [tv, _] => ⌜tv = 0#64⌝ | _ => ⌜False⌝) (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen; rcases xs with _ | ⟨tv, _ | ⟨tz, _ | _⟩⟩ <;> try (simp at hLen)
  refine Entails.trans (sepConj_elim_right ctx _) (pure_elim fun hNull => ?_); subst hNull
  prog_inline; intro ab _; prog_steps_block; prog_steps; prog_reclaim; exact pure_intro rfl

private theorem gettimeofday_uninit_canon_ok (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded gettimeofdayCanonAtom pl) (hVen : pl.veneerAt gettimeofdayCanonAtom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr gettimeofdayCanonAtom.id) ctx (gettimeofdayUninitSpec cgtPre cgtPost cgtStack) := by
  have hExt := cgt_callee_extSound cgtPre cgtPost cgtStack (pl.atomAddr gettimeofdayCanonAtom.id) "clock_gettime" extraGettimeofday_ccTable rfl hCgt
  have hLinked := gtod_prog_linked (onExit := onExit) (pl := pl) (ctx := ctx) _ cgtStack hExt rfl rfl rfl hCode hVen
  refine abiCallOk_of_wpProgCall_gpr (nArgs := 2) (nRets := 1) (sym := 100) (ccId := 0) (tp := 0#64) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with | [tv, _] => ⌜tv ≠ 0#64⌝ ∗ cgtPre ∗ ptsToUninit tv 16 | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [tv, _], [r0] => cgtPost ∗ ⌜r0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo tv .full (leBytes64 ts.sec ++ leBytes64 (BitVec.ofNat 64 (ts.nsec.val / 1000))) | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen; rcases xs with _ | ⟨tv, _ | ⟨tz, _ | _⟩⟩ <;> try (simp at hLen)
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun hNe => ?_)
  prog_inline; intro ab _; prog_alloca_split (ab 0) into [8, 16]; prog_steps_block
  prog_branch_false by exact beq_false_of_ne hNe
  prog_steps; prog_ext_call! => r0
  refine Entails.trans (Q := ⌜r0 = 0#64⌝ ∗ ((∃ₛ ts : Timespec, ptsTo (ab 0 + 8#64) .full (encodeTimespec ts)) ∗
    cgtPost ∗ ptsToUninit tv 16 ∗ ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8)) (by sep_perm) (pure_sepConj_elim_left fun hR0 => ?_)
  subst hR0; rw [sepExists_sepConj_left]; refine sepExists_elim fun ts => ?_
  rw [ptsTo_encodeTimespec_split, show ptsToUninit tv 16 = (ptsToUninit tv 8 ∗ ptsToUninit (tv + 8#64) 8) from ptsToUninit_split tv 8 8 (by decide)]
  prog_steps; dsimp only [Val.encodeLE, Val.as64]; rw [gettimeofday_nsec_to_usec_64 ts]
  have hJoin := ptsTo_timeval_join tv .full ts.sec (BitVec.ofNat 64 (ts.nsec.val / 1000))
  prog_reclaim; refine Entails.trans (by sep_perm) (sepConj_mono_right cgtPost (pure_sepConj_intro_left rfl
    (Entails.trans (Entails.of_eq hJoin) (sepExists_intro (fun ts' : Timespec => ptsTo tv .full (leBytes64 ts'.sec ++ leBytes64 (BitVec.ofNat 64 (ts'.nsec.val / 1000)))) ts))))

public section

variable {atom : CodeAtom} {idMap : AtomId → AtomId} {id : AtomId} {cgtPre cgtPost : SepProp} {cgtStack : Nat} {oldBytes : List (BitVec 8)}

theorem gettimeofday_null_codeAtom_ok (hMatch : matchesCodeAtomTemplate idMap gettimeofdayCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x1c = none) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx gettimeofdayNullSpec := by
  have hOk := gettimeofday_null_canon_ok (onExit := onExit) (pl := remapAtomPlacement idMap pl) (ctx := ctx) (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) (by rw [remapAtomPlacement_veneerAt hMatch]; exact hVen)
  rw [remapAtomPlacement_atomAddr hMatch] at hOk; exact hOk
theorem gettimeofday_null_atom_ok (hCode : ctx ⊢ CodeAtomLoaded (gettimeofdayAtomOf id) pl) (hVen : pl.veneerAt id 0x1c = none) : AbiCallOk onExit (pl.atomAddr id) ctx gettimeofdayNullSpec :=
  gettimeofday_null_codeAtom_ok (idMap := fun _ => id) (matches_gtodAtomOf id) hCode hVen
theorem gettimeofday_null_codeAtom_sym_ok (hsym : pl.symAddr "gettimeofday" = pl.atomAddr atom.id) (hMatch : matchesCodeAtomTemplate idMap gettimeofdayCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x1c = none) :
    AbiCallOk onExit (pl.symAddr "gettimeofday") ctx gettimeofdayNullSpec := by rw [hsym]; exact gettimeofday_null_codeAtom_ok hMatch hCode hVen
theorem gettimeofday_null_sym_ok (hsym : pl.symAddr "gettimeofday" = pl.atomAddr id) (hCode : ctx ⊢ CodeAtomLoaded (gettimeofdayAtomOf id) pl) (hVen : pl.veneerAt id 0x1c = none) :
    AbiCallOk onExit (pl.symAddr "gettimeofday") ctx gettimeofdayNullSpec := by rw [hsym]; exact gettimeofday_null_atom_ok hCode hVen

theorem gettimeofday_uninit_codeAtom_ok (hMatch : matchesCodeAtomTemplate idMap gettimeofdayCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.atomAddr atom.id) ctx (gettimeofdayUninitSpec cgtPre cgtPost cgtStack) := by
  have hOk := gettimeofday_uninit_canon_ok (onExit := onExit) (pl := remapAtomPlacement idMap pl) (ctx := ctx) cgtPre cgtPost cgtStack (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) (by rw [remapAtomPlacement_veneerAt hMatch]; exact hVen) hCgt
  rw [remapAtomPlacement_atomAddr hMatch] at hOk; exact hOk
theorem gettimeofday_uninit_atom_ok (hCode : ctx ⊢ CodeAtomLoaded (gettimeofdayAtomOf id) pl) (hVen : pl.veneerAt id 0x1c = none) (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (gettimeofdayUninitSpec cgtPre cgtPost cgtStack) := gettimeofday_uninit_codeAtom_ok (idMap := fun _ => id) (matches_gtodAtomOf id) hCode hVen hCgt
theorem gettimeofday_uninit_codeAtom_sym_ok (hsym : pl.symAddr "gettimeofday" = pl.atomAddr atom.id) (hMatch : matchesCodeAtomTemplate idMap gettimeofdayCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.symAddr "gettimeofday") ctx (gettimeofdayUninitSpec cgtPre cgtPost cgtStack) := by rw [hsym]; exact gettimeofday_uninit_codeAtom_ok hMatch hCode hVen hCgt
theorem gettimeofday_uninit_sym_ok (hsym : pl.symAddr "gettimeofday" = pl.atomAddr id) (hCode : ctx ⊢ CodeAtomLoaded (gettimeofdayAtomOf id) pl) (hVen : pl.veneerAt id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.symAddr "gettimeofday") ctx (gettimeofdayUninitSpec cgtPre cgtPost cgtStack) := by rw [hsym]; exact gettimeofday_uninit_atom_ok hCode hVen hCgt

theorem gettimeofday_codeAtom_ok (hMatch : matchesCodeAtomTemplate idMap gettimeofdayCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.atomAddr atom.id) ctx (gettimeofdaySpec cgtPre cgtPost oldBytes cgtStack) := abiCallOk_init_of_uninit (gettimeofday_uninit_codeAtom_ok hMatch hCode hVen hCgt)
theorem gettimeofday_atom_ok (hCode : ctx ⊢ CodeAtomLoaded (gettimeofdayAtomOf id) pl) (hVen : pl.veneerAt id 0x1c = none) (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (gettimeofdaySpec cgtPre cgtPost oldBytes cgtStack) := abiCallOk_init_of_uninit (gettimeofday_uninit_atom_ok hCode hVen hCgt)
theorem gettimeofday_codeAtom_sym_ok (hsym : pl.symAddr "gettimeofday" = pl.atomAddr atom.id) (hMatch : matchesCodeAtomTemplate idMap gettimeofdayCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.symAddr "gettimeofday") ctx (gettimeofdaySpec cgtPre cgtPost oldBytes cgtStack) := by rw [hsym]; exact gettimeofday_codeAtom_ok hMatch hCode hVen hCgt
theorem gettimeofday_sym_ok (hsym : pl.symAddr "gettimeofday" = pl.atomAddr id) (hCode : ctx ⊢ CodeAtomLoaded (gettimeofdayAtomOf id) pl) (hVen : pl.veneerAt id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.symAddr "gettimeofday") ctx (gettimeofdaySpec cgtPre cgtPost oldBytes cgtStack) := by rw [hsym]; exact gettimeofday_atom_ok hCode hVen hCgt

end

/-! ## 5. `time` Proof (V5 Tier 0 `MidProg`) -/

private theorem matches_timeAtomOf (id : AtomId) : matchesCodeAtomTemplate (fun _ => id) timeCanonAtom (timeAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, timeAtomOf, timeCanonAtom, remapReloc, remapTargetRef, remapRelocTargetsInjective]

private theorem time_prog_linked (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded timeCanonAtom pl) (hVen : pl.veneerAt timeCanonAtom.id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) :
    Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 100 { fn := extraTime_l2, cc := 0, abPred := fun _ => True })
      (({ symAddr := fun s => if s == 100 then pl.atomAddr timeCanonAtom.id else pl.symAddr "__clock_gettime"
          calls := fun _ _ _ => False, callsInd := fun _ _ _ => False, callConvs := extraTime_ccTable } : Arm64EnvCtx).withCall 0 1 (cgtCalleeV4Spec cgtPre cgtPost))
      (fun s => if s == 100 then 48 + cgtStack else cgtStack) .sysv := by
  have hVenL : ctx ⊢ AtomVeneersLoaded timeCanonAtom pl := by
    refine Entails.trans (Entails.trans (Entails.of_eq (sepConj_emp ctx).symm) (sepConj_elim_right _ _)) (atomVeneersLoaded_of_relocs fun r hMem _ => ?_)
    simp only [timeCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem; exact hVen
  have hExt := cgt_callee_extSound cgtPre cgtPost cgtStack (pl.atomAddr timeCanonAtom.id) "__clock_gettime" extraTime_ccTable rfl hCgt
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := extraTime_cc) rfl ?_
  intro envCtx _ _ _ hEnv
  have hSound := extraTime_lowerSoundWith onExit pl ctx envCtx cgtStack (fun _ => cgtStack) hCode hVenL
    (by intro d hd; simp only [extraTime_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact Nat.le_refl _)
    (by intro desc calleeCc sig spec hMem hCc hSig hCall
        simp only [extraTime_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
        have hFn := hEnv 0 1 calleeCc sig spec hCc hSig hCall
        have hSym : (({ symAddr := fun s => if s == 100 then pl.atomAddr timeCanonAtom.id else pl.symAddr "__clock_gettime"
                        calls := fun _ _ _ => False, callsInd := fun _ _ _ => False, callConvs := extraTime_ccTable } : Arm64EnvCtx).withCall 0 1 (cgtCalleeV4Spec cgtPre cgtPost)).symAddr 0 =
            pl.symAddr "__clock_gettime" := rfl
        rw [hSym] at hFn; exact ⟨by simp [LinkPlacement.isUndefWeakTarget], by simpa [LinkPlacement.resolveTarget] using hFn⟩)
  exact arm64NoTpidr_to_with hSound.forget

private theorem time_null_canon_ok (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded timeCanonAtom pl) (hVen : pl.veneerAt timeCanonAtom.id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr timeCanonAtom.id) ctx (timeNullSpec cgtPre cgtPost cgtStack) := by
  have hLinked := time_prog_linked cgtPre cgtPost cgtStack hCode hVen hCgt
  refine abiCallOk_of_wpProgCall_gpr (nArgs := 1) (nRets := 1) (sym := 100) (ccId := 0) (tp := 0#64) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with | [t] => ⌜t = 0#64⌝ ∗ cgtPre | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => cgtPost ∗ ∃ₛ ts : Timespec, ⌜r0 = ts.sec⌝ | _ => ⌜False⌝) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen; rcases xs with _ | ⟨t, _ | _⟩ <;> try (simp at hLen)
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun hNull => ?_); subst hNull
  prog_inline; intro ab _; prog_alloca_split (ab 0) into [8, 16]; prog_steps; prog_ext_call! => r0
  refine Entails.trans (Q := ⌜r0 = 0#64⌝ ∗ ((∃ₛ ts : Timespec, ptsTo (ab 0 + 8#64) .full (encodeTimespec ts)) ∗
    cgtPost ∗ ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8)) (by sep_perm) (pure_sepConj_elim_left fun hR0 => ?_)
  subst hR0; rw [sepExists_sepConj_left]; refine sepExists_elim fun ts => ?_; rw [ptsTo_encodeTimespec_split]
  prog_steps_block; prog_steps; prog_reclaim
  exact Entails.trans (by sep_perm) (sepConj_mono_right cgtPost (Entails.trans (pure_intro rfl) (sepExists_intro (fun ts' : Timespec => ⌜ts.sec = ts'.sec⌝) ts)))

private theorem time_uninit_canon_ok (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded timeCanonAtom pl) (hVen : pl.veneerAt timeCanonAtom.id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr timeCanonAtom.id) ctx (timeUninitSpec cgtPre cgtPost cgtStack) := by
  have hLinked := time_prog_linked cgtPre cgtPost cgtStack hCode hVen hCgt
  refine abiCallOk_of_wpProgCall_gpr (nArgs := 1) (nRets := 1) (sym := 100) (ccId := 0) (tp := 0#64) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with | [t] => ⌜t ≠ 0#64⌝ ∗ cgtPre ∗ ptsToUninit t 8 | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [t], [r0] => cgtPost ∗ ∃ₛ ts : Timespec, ⌜r0 = ts.sec⌝ ∗ ptsTo t .full (leBytes64 ts.sec) | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen; rcases xs with _ | ⟨t, _ | _⟩ <;> try (simp at hLen)
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun hNe => ?_)
  prog_inline; intro ab _; prog_alloca_split (ab 0) into [8, 16]; prog_steps; prog_ext_call! => r0
  refine Entails.trans (Q := ⌜r0 = 0#64⌝ ∗ ((∃ₛ ts : Timespec, ptsTo (ab 0 + 8#64) .full (encodeTimespec ts)) ∗
    cgtPost ∗ ptsToUninit t 8 ∗ ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8)) (by sep_perm) (pure_sepConj_elim_left fun hR0 => ?_)
  subst hR0; rw [sepExists_sepConj_left]; refine sepExists_elim fun ts => ?_; rw [ptsTo_encodeTimespec_split]
  prog_steps_block; prog_branch_false by exact beq_false_of_ne hNe
  prog_steps; prog_reclaim; dsimp only [Val.encodeLE]
  exact Entails.trans (by sep_perm) (sepConj_mono_right cgtPost (Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
    (sepExists_intro (fun ts' : Timespec => ⌜ts.sec = ts'.sec⌝ ∗ ptsTo t .full (leBytes64 ts'.sec)) ts)))

public section

variable {atom : CodeAtom} {idMap : AtomId → AtomId} {id : AtomId} {cgtPre cgtPost : SepProp} {cgtStack : Nat} {oldBytes : List (BitVec 8)}

theorem time_null_codeAtom_ok (hMatch : matchesCodeAtomTemplate idMap timeCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.atomAddr atom.id) ctx (timeNullSpec cgtPre cgtPost cgtStack) := by
  have hOk := time_null_canon_ok (onExit := onExit) (pl := remapAtomPlacement idMap pl) (ctx := ctx) cgtPre cgtPost cgtStack (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) (by rw [remapAtomPlacement_veneerAt hMatch]; exact hVen) hCgt
  rw [remapAtomPlacement_atomAddr hMatch] at hOk; exact hOk
theorem time_null_atom_ok (hCode : ctx ⊢ CodeAtomLoaded (timeAtomOf id) pl) (hVen : pl.veneerAt id 0x18 = none) (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (timeNullSpec cgtPre cgtPost cgtStack) := time_null_codeAtom_ok (idMap := fun _ => id) (matches_timeAtomOf id) hCode hVen hCgt
theorem time_null_codeAtom_sym_ok (hsym : pl.symAddr "time" = pl.atomAddr atom.id) (hMatch : matchesCodeAtomTemplate idMap timeCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.symAddr "time") ctx (timeNullSpec cgtPre cgtPost cgtStack) := by rw [hsym]; exact time_null_codeAtom_ok hMatch hCode hVen hCgt
theorem time_null_sym_ok (hsym : pl.symAddr "time" = pl.atomAddr id) (hCode : ctx ⊢ CodeAtomLoaded (timeAtomOf id) pl) (hVen : pl.veneerAt id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.symAddr "time") ctx (timeNullSpec cgtPre cgtPost cgtStack) := by rw [hsym]; exact time_null_atom_ok hCode hVen hCgt

theorem time_uninit_codeAtom_ok (hMatch : matchesCodeAtomTemplate idMap timeCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.atomAddr atom.id) ctx (timeUninitSpec cgtPre cgtPost cgtStack) := by
  have hOk := time_uninit_canon_ok (onExit := onExit) (pl := remapAtomPlacement idMap pl) (ctx := ctx) cgtPre cgtPost cgtStack (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) (by rw [remapAtomPlacement_veneerAt hMatch]; exact hVen) hCgt
  rw [remapAtomPlacement_atomAddr hMatch] at hOk; exact hOk
theorem time_uninit_atom_ok (hCode : ctx ⊢ CodeAtomLoaded (timeAtomOf id) pl) (hVen : pl.veneerAt id 0x18 = none) (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (timeUninitSpec cgtPre cgtPost cgtStack) := time_uninit_codeAtom_ok (idMap := fun _ => id) (matches_timeAtomOf id) hCode hVen hCgt
theorem time_uninit_codeAtom_sym_ok (hsym : pl.symAddr "time" = pl.atomAddr atom.id) (hMatch : matchesCodeAtomTemplate idMap timeCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.symAddr "time") ctx (timeUninitSpec cgtPre cgtPost cgtStack) := by rw [hsym]; exact time_uninit_codeAtom_ok hMatch hCode hVen hCgt
theorem time_uninit_sym_ok (hsym : pl.symAddr "time" = pl.atomAddr id) (hCode : ctx ⊢ CodeAtomLoaded (timeAtomOf id) pl) (hVen : pl.veneerAt id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.symAddr "time") ctx (timeUninitSpec cgtPre cgtPost cgtStack) := by rw [hsym]; exact time_uninit_atom_ok hCode hVen hCgt

theorem time_codeAtom_ok (hMatch : matchesCodeAtomTemplate idMap timeCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.atomAddr atom.id) ctx (timeSpec cgtPre cgtPost oldBytes cgtStack) := abiCallOk_init_of_uninit (time_uninit_codeAtom_ok hMatch hCode hVen hCgt)
theorem time_atom_ok (hCode : ctx ⊢ CodeAtomLoaded (timeAtomOf id) pl) (hVen : pl.veneerAt id 0x18 = none) (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (timeSpec cgtPre cgtPost oldBytes cgtStack) := abiCallOk_init_of_uninit (time_uninit_atom_ok hCode hVen hCgt)
theorem time_codeAtom_sym_ok (hsym : pl.symAddr "time" = pl.atomAddr atom.id) (hMatch : matchesCodeAtomTemplate idMap timeCanonAtom atom = true := by decide) (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVen : pl.veneerAt atom.id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.symAddr "time") ctx (timeSpec cgtPre cgtPost oldBytes cgtStack) := by rw [hsym]; exact time_codeAtom_ok hMatch hCode hVen hCgt
theorem time_sym_ok (hsym : pl.symAddr "time" = pl.atomAddr id) (hCode : ctx ⊢ CodeAtomLoaded (timeAtomOf id) pl) (hVen : pl.veneerAt id 0x18 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx (clockGettimeRealtimeUninitCalleeSpec cgtPre cgtPost cgtStack)) : AbiCallOk onExit (pl.symAddr "time") ctx (timeSpec cgtPre cgtPost oldBytes cgtStack) := by rw [hsym]; exact time_atom_ok hCode hVen hCgt

end

end MainProofs

end VerifiedLibraries.MuslRust.Extra
