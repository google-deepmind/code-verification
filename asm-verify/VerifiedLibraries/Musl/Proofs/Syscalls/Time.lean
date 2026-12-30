/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Syscalls.Atoms
public import VerifiedLibraries.Musl.Proofs.Syscalls.Defs
public import VerifiedLibraries.Musl.Proofs.Syscalls.ClockGettime

import ProofLib.Arm64.V5
import ProofLib.Arm64.Logic.SyscallsFs
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.SyscallsGettimeofdayV4
import VerifiedLibraries.Musl.Generated.SyscallsTimeV4

/-!
# Verification of `gettimeofday` & `time` (`VerifiedLibraries.Musl.Proofs.Syscalls.Time`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) proofs for stock Zig 0.17.1 / musl 1.2.5
`gettimeofday` (`92` B / `23` insns) and `time` (`60` B / `15` insns), plus public re-exports of
`ClockGettime` (`clock_gettime`, `cgt_init`, `__vdsosym`, and turnkey `VdsoFuncInv` bundles).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Syscalls

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.SyscallsGettimeofdayV4
open VerifiedLibraries.Musl.Generated.SyscallsTimeV4

/-! ## 1. Pure Arithmetic, Memory Layout, & Init-of-Uninit Helpers -/

private theorem abiCallOk_init_of_uninit {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {stack n : Nat} {P : MachineRegs → Prop} {bufAddr : MachineRegs → BitVec 64}
    {oldBytes : List (BitVec 8)} {preR : MachineRegs → SepProp}
    {post : MachineRegs → MachineRegs → SepProp}
    (hUninit : AbiCallOk onExit entry ctx
      { stackNeed := stack
        pre := fun rb => ⌜P rb⌝ ∗ preR rb ∗ ptsToUninit (bufAddr rb) n
        post := post }) :
    AbiCallOk onExit entry ctx
      { stackNeed := stack
        pre := fun rb => ⌜P rb ∧ oldBytes.length = n⌝ ∗ preR rb ∗ ptsTo (bufAddr rb) .full oldBytes
        post := post } := by
  rw [AbiCallOk.def_iff] at hUninit ⊢
  intro rb cap hsp hcap
  dsimp only at hUninit ⊢
  refine Reaches.mono_pre
    (P' := ⌜P rb ∧ oldBytes.length = n⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preR rb ∗ ptsTo (bufAddr rb) .full oldBytes))
    (by sep_perm) (Reaches.pure_left fun ⟨hP, hLen⟩ => ?_)
  refine Reaches.mono_pre
    (P' := ptsTo (bufAddr rb) .full oldBytes ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preR rb))
    (by sep_perm)
    (Reaches.uninit_of_bupd_head (spatial_ptsTo_bupd_uninit_0 Entails.rfl hLen rfl) rfl rfl ?_)
  exact Reaches.mono_pre
    (Entails.trans (pure_sepConj_intro_left hP Entails.rfl) (by sep_perm))
    (hUninit rb cap hsp hcap)

private theorem leBytes64_ofNat_small_eq_leBytes32 (n : Nat) (hn : n < 2 ^ 32) :
    leBytes64 (BitVec.ofNat 64 n) = leBytes32 (BitVec.ofNat 32 n) ++ leBytes32 0#32 := by
  have h64 : n < 2 ^ 64 := by omega
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt h64, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt h64, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : n < 2 ^ 40)]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt h64, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : n < 2 ^ 48)]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt h64, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : n < 2 ^ 56)]

private theorem ptsTo_encodeTimespec_split (addr : BitVec 64) (dq : Dfrac) (ts : Timespec) :
    ptsTo addr dq (encodeTimespec ts) =
      (ptsToU64 addr dq ts.sec ∗ ptsToU64 (addr + 8#64) dq (BitVec.ofNat 64 ts.nsec.val)) := by
  unfold encodeTimespec ptsToU64
  rw [ptsTo_append (by simp), leBytes64_len]

private theorem ptsTo_encodeTimespec_split32 (addr : BitVec 64) (dq : Dfrac) (ts : Timespec) :
    ptsTo addr dq (encodeTimespec ts) =
      (ptsToU64 addr dq ts.sec ∗
        ptsToU32 (addr + 8#64) dq (BitVec.ofNat 32 ts.nsec.val) ∗
        ptsToU32 (addr + 12#64) dq 0#32) := by
  have hlt : ts.nsec.val < 2 ^ 32 := by
    have h := ts.nsec.isLt; unfold NSEC_PER_SEC at h; omega
  rw [ptsTo_encodeTimespec_split]
  unfold ptsToU64 ptsToU32
  rw [leBytes64_ofNat_small_eq_leBytes32 ts.nsec.val hlt,
      ptsTo_append (by simp), leBytes32_len, BitVec.add_assoc,
      show (8#64 + 4#64 : BitVec 64) = 12#64 by decide]

private theorem ptsTo_timeval_join (addr : BitVec 64) (dq : Dfrac) (sec usec : BitVec 64) :
    (ptsToU64 addr dq sec ∗ ptsToU64 (addr + 8#64) dq usec) =
      ptsTo addr dq (leBytes64 sec ++ leBytes64 usec) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp), leBytes64_len]

/-- Signed magic-multiplier division by `1000` for normalized nanoseconds (`0 ≤ n < 10^9`),
    matching Zig's `smull` + `asr #38` + `add ..., lsr #63` + `sxtw` sequence. -/
private theorem nat_mul_magic_div (n : Nat) (hn : n < 1000000000) :
    n * 274877907 / 2 ^ 38 = n / 1000 := by
  have h1 : 1000 * (n / 1000) + n % 1000 = n := Nat.div_add_mod n 1000
  have h2 : n % 1000 < 1000 := Nat.mod_lt n (by omega)
  have h3 : n / 1000 < 1000000 := by omega
  have h4 : (n / 1000) * 56 + (n % 1000) * 274877907 < 2 ^ 38 := by omega
  have h5 : n * 274877907 = 2 ^ 38 * (n / 1000) + ((n / 1000) * 56 + (n % 1000) * 274877907) := by
    omega
  rw [h5, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h4, Nat.add_zero]

private theorem bv64_shr63_eq_zero {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x >>> (63 : Nat) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx, BitVec.toNat_zero]

private theorem bv64_sxtw_ofNat_small (n : Nat) (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n <<< (32 : Nat)).sshiftRight 32) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq
  have h1 : (BitVec.ofNat 64 n <<< (32 : Nat)).toNat = n * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 64 n <<< (32 : Nat)).toInt = ((n * 2 ^ 32 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, h1]; split <;> omega
  have h3 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  rw [BitVec.toInt_sshiftRight, h2, h3,
      show (((n * 2 ^ 32 : Nat) : Int) >>> (32 : Nat)) =
        (((n * 2 ^ 32 : Nat) : Int) / ((2 ^ 32 : Nat) : Int)) by
        simp [Int.shiftRight_eq_div_pow]]
  omega

private theorem gettimeofday_nsec_magic_div1000 (ts : Timespec) :
    let n64 : BitVec 64 := (BitVec.ofNat 32 ts.nsec.val).signExtend 64
    let prod : BitVec 64 := n64 * (274877907#32).signExtend 64
    let q : BitVec 64 := prod.sshiftRight 38 + (prod >>> (63 : Nat))
    ((q <<< (32 : Nat)).sshiftRight 32) = BitVec.ofNat 64 (ts.nsec.val / 1000) := by
  dsimp only
  have hlt : ts.nsec.val < 1000000000 := by
    have h := ts.nsec.isLt; unfold NSEC_PER_SEC at h; exact h
  have hN32 : (BitVec.ofNat 32 ts.nsec.val).toNat = ts.nsec.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN32I : (BitVec.ofNat 32 ts.nsec.val).toInt = (ts.nsec.val : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hN32]; split <;> omega
  have hN64I : ((BitVec.ofNat 32 ts.nsec.val).signExtend 64).toInt = (ts.nsec.val : Int) := by
    rw [BitVec.toInt_signExtend_of_le (by omega), hN32I]
  have hN64N : ((BitVec.ofNat 32 ts.nsec.val).signExtend 64).toNat = ts.nsec.val := by
    rw [BitVec.toInt_eq_toNat_cond] at hN64I; split at hN64I <;> omega
  have hMagic : (274877907#32).signExtend 64 = 0x10624dd3#64 := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by omega)]
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_ofNat]
  rw [hMagic]
  have hProdN : ((BitVec.ofNat 32 ts.nsec.val).signExtend 64 * 0x10624dd3#64).toNat =
      ts.nsec.val * 274877907 := by
    rw [BitVec.toNat_mul, hN64N, show (0x10624dd3#64).toNat = 274877907 by decide,
        Nat.mod_eq_of_lt (by omega)]
  have hProdI : ((BitVec.ofNat 32 ts.nsec.val).signExtend 64 * 0x10624dd3#64).toInt =
      ((ts.nsec.val * 274877907 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hProdN]; split <;> omega
  have hShr63 : ((BitVec.ofNat 32 ts.nsec.val).signExtend 64 * 0x10624dd3#64) >>> (63 : Nat) =
      0#64 := bv64_shr63_eq_zero (by rw [hProdN]; omega)
  have hSshrI : (((BitVec.ofNat 32 ts.nsec.val).signExtend 64 * 0x10624dd3#64).sshiftRight 38).toInt =
      ((ts.nsec.val / 1000 : Nat) : Int) := by
    rw [BitVec.toInt_sshiftRight, hProdI,
        show (((ts.nsec.val * 274877907 : Nat) : Int) >>> (38 : Nat)) =
          ((ts.nsec.val * 274877907 / 2 ^ 38 : Nat) : Int) by
          simp [Int.shiftRight_eq_div_pow, Int.natCast_ediv],
        nat_mul_magic_div ts.nsec.val hlt]
  have hSshrN : (((BitVec.ofNat 32 ts.nsec.val).signExtend 64 * 0x10624dd3#64).sshiftRight 38).toNat =
      ts.nsec.val / 1000 := by
    rw [BitVec.toInt_eq_toNat_cond] at hSshrI; split at hSshrI <;> omega
  have hSshr : ((BitVec.ofNat 32 ts.nsec.val).signExtend 64 * 0x10624dd3#64).sshiftRight 38 =
      BitVec.ofNat 64 (ts.nsec.val / 1000) :=
    BitVec.eq_of_toNat_eq (by rw [hSshrN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  rw [hSshr, hShr63, BitVec.add_zero]
  exact bv64_sxtw_ofNat_small (ts.nsec.val / 1000) (by omega)

/-! ## 2. `gettimeofday` Proofs (`gettimeofdayCanonAtom`) -/

private def cgtRealtimePreFn (cgtPre : SepProp) : List (BitVec 64) → SepProp
  | [clk, tpPtr] => ⌜(clk.truncate 32).toNat ≤ 7⌝ ∗ cgtPre ∗ ptsToUninit tpPtr 16
  | _ => ⌜False⌝

private def cgtRealtimePostFn (cgtPost : SepProp) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, tpPtr], [r0] =>
      cgtPost ∗ ⌜r0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo tpPtr .full (encodeTimespec ts)
  | _, _ => ⌜False⌝

section Gettimeofday

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]

private theorem gtod_prog_linked (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded gettimeofdayCanonAtom pl)
    (hVen20 : pl.veneerAt gettimeofdayCanonAtom.id 0x20 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    let symAddr : SymId → BitVec 64
      | 0 => pl.symAddr "clock_gettime"
      | _ => pl.atomAddr gettimeofdayCanonAtom.id
    let stackOf : SymId → Nat
      | 0 => cgtStack
      | _ => 48 + cgtStack
    let cgtV4 := mkV4GprSpec 1 2 1 (cgtRealtimePreFn cgtPre) (cgtRealtimePostFn cgtPost)
    let ext : Arm64EnvCtx :=
      (Arm64EnvCtx.empty symAddr syscallsGettimeofday_ccTable).withCall 0 1 cgtV4
    let P : MidProg := MidProg.add MidProg.empty 1 { fn := syscallsGettimeofday_l2, cc := 0 }
    Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
  intro symAddr stackOf cgtV4 ext P
  have hVen : ctx ⊢ AtomVeneersLoaded gettimeofdayCanonAtom pl := by
    refine Entails.trans (Entails.trans (Entails.of_eq (sepConj_emp ctx).symm) (sepConj_elim_right _ _))
      (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    simp only [gettimeofdayCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact hVen20
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr syscallsGettimeofday_ccTable stackOf)
      rfl (Nat.le_refl cgtStack)
      (fun _ => by dsimp only [aapcs64GprVals, clockGettimeRealtimeCalleeSpec, cgtRealtimePreFn]; exact Entails.refl _)
      (fun _ _ => by dsimp only [aapcs64GprVals, clockGettimeRealtimeCalleeSpec, cgtRealtimePostFn]; exact Entails.refl _)
      hCgt
  refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
  refine (syscallsGettimeofday_lowerSoundWith onExit pl ctx envCtx cgtStack
    (fun _ => cgtStack) hCode hVen ?_ ?_).forget
  · intro d hd
    simp only [syscallsGettimeofday_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; exact Nat.le_refl _
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [syscallsGettimeofday_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    subst hMem
    have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
    change ctx ⊢ FnSpecAt onExit (pl.symAddr "clock_gettime") (V4CallSpec.toCallSpec sig spec) at hFn
    exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩

public section

/-- Direct `stackNeed = 0` proof of `gettimeofday(NULL, tz)` for `gettimeofdayCanonAtom`. -/
theorem gettimeofday_null_atom_ok
    (hcode : ctx ⊢ CodeAtomLoaded gettimeofdayCanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr gettimeofdayCanonAtom.id) ctx gettimeofdayNullSpec := by
  sym_open_inv as ⟨hnull⟩
  sym_branch hcbz
  · sym_steps
    sym_pack_post
  · exfalso; simp [hnull] at hcbz

theorem gettimeofday_null_sym_ok
    (hsym : pl.symAddr "gettimeofday" = pl.atomAddr gettimeofdayCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded gettimeofdayCanonAtom pl) :
    AbiCallOk onExit (pl.symAddr "gettimeofday") ctx gettimeofdayNullSpec :=
  AbiCallOk.of_sym_eq hsym (gettimeofday_null_atom_ok pl ctx hcode)

theorem gettimeofday_null_codeAtom_ok {atom : CodeAtom}
    (hMatch : matchesGettimeofday atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx gettimeofdayNullSpec :=
  gettimeofday_null_atom_ok (remapAtomPlacement (fun _ => atom.id) pl) ctx
    (Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))

theorem gettimeofday_null_codeAtom_sym_ok {atom : CodeAtom}
    (hsym : pl.symAddr "gettimeofday" = pl.atomAddr atom.id)
    (hMatch : matchesGettimeofday atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr "gettimeofday") ctx gettimeofdayNullSpec :=
  AbiCallOk.of_sym_eq hsym (gettimeofday_null_codeAtom_ok pl ctx hMatch hcode)

/-- ProofLib V5 Tier 0 (`MidProg`) proof of `gettimeofday(tv, tz)` (uninit `timeval`). -/
theorem gettimeofday_uninit_atom_ok (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded gettimeofdayCanonAtom pl)
    (hVen20 : pl.veneerAt gettimeofdayCanonAtom.id 0x20 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr gettimeofdayCanonAtom.id) ctx
      (gettimeofdayUninitSpec cgtPre cgtPost cgtStack) := by
  have hLinked := gtod_prog_linked pl ctx cgtPre cgtPost cgtStack hCode hVen20 hCgt
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1)
    (abiSpec := gettimeofdayUninitSpec cgtPre cgtPost cgtStack) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [tv, _] => ⌜tv ≠ 0#64⌝ ∗ cgtPre ∗ ptsToUninit tv 16
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [tv, _], [r0] =>
          cgtPost ∗ ⌜r0 = 0#64⌝ ∗
          ∃ₛ ts : Timespec,
            ptsTo tv .full (leBytes64 ts.sec ++ leBytes64 (BitVec.ofNat 64 (ts.nsec.val / 1000)))
      | _, _ => ⌜False⌝)
    (fun _ => by dsimp only [aapcs64GprVals, gettimeofdayUninitSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, gettimeofdayUninitSpec]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨tv, _ | ⟨tz, _ | _⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun hNe => ?_)
  prog_inline; intro ab _
  rw [show midAllocaRes _ syscallsGettimeofday_l2.allocas ab =
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) from rfl]
  prog_steps_block
  prog_branch_false by exact beq_false_of_ne hNe
  prog_steps
  refine wpProgOps_call_ext_gpr1
    (preFn := cgtRealtimePreFn cgtPre) (postFn := cgtRealtimePostFn cgtPost)
    (xs := [0#64, ab 0]) (F := ptsToUninit tv 16 ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp)
    (by decide) (Arm64EnvCtx.withCall_self _ _ _ _)
    (by simp [envGetList, envGet]) rfl ?_ ?_
  · refine Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left (by decide) Entails.rfl))
  · intro r0
    dsimp only [cgtRealtimePostFn]
    refine Entails.trans
      (Q := ⌜r0 = 0#64⌝ ∗ ((∃ₛ ts : Timespec, ptsTo (ab 0) .full (encodeTimespec ts)) ∗
        cgtPost ∗ ptsToUninit tv 16 ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp))
      (by sep_perm) (pure_sepConj_elim_left fun hR0 => ?_)
    subst hR0
    rw [sepExists_sepConj_left]; refine sepExists_elim fun ts => ?_
    rw [ptsTo_encodeTimespec_split32,
        show ptsToUninit tv 16 = (ptsToUninit tv 8 ∗ ptsToUninit (tv + 8#64) 8) from
          ptsToUninit_split tv 8 8 (by decide)]
    prog_steps
    dsimp only [Val.encodeLE, Val.as64]
    rw [gettimeofday_nsec_magic_div1000 ts]
    have hJoin := ptsTo_timeval_join tv .full ts.sec (BitVec.ofNat 64 (ts.nsec.val / 1000))
    have hUninitAb :
        (ptsToU64 (ab 0) .full ts.sec ∗
          ptsToU32 (ab 0 + 8#64) .full (BitVec.ofNat 32 ts.nsec.val) ∗
          ptsToU32 (ab 0 + 12#64) .full 0#32) ⊢ |==> ptsToUninit (ab 0) 16 := by
      rw [← ptsTo_encodeTimespec_split32]
      exact spatial_ptsTo_bupd_uninit_0 Entails.rfl (by simp [encodeTimespec]) rfl
    refine Entails.trans
      (Q := (ptsToU64 (ab 0) .full ts.sec ∗
              ptsToU32 (ab 0 + 8#64) .full (BitVec.ofNat 32 ts.nsec.val) ∗
              ptsToU32 (ab 0 + 12#64) .full 0#32) ∗
            (ptsToU64 tv .full ts.sec ∗ ptsToU64 (tv + 8#64) .full (BitVec.ofNat 64 (ts.nsec.val / 1000)) ∗
              cgtPost ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp))
      (by unfold ptsToU64; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hUninitAb) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    dsimp only [matchGprList]
    refine Entails.trans (by sep_perm)
      (sepConj_mono_right (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp)
        (sepConj_mono_right cgtPost
          (pure_sepConj_intro_left rfl
            (Entails.trans (Entails.of_eq hJoin)
              (sepExists_intro
                (fun ts' : Timespec =>
                  ptsTo tv .full (leBytes64 ts'.sec ++ leBytes64 (BitVec.ofNat 64 (ts'.nsec.val / 1000))))
                ts)))))

theorem gettimeofday_uninit_sym_ok (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hsym : pl.symAddr "gettimeofday" = pl.atomAddr gettimeofdayCanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded gettimeofdayCanonAtom pl)
    (hVen20 : pl.veneerAt gettimeofdayCanonAtom.id 0x20 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.symAddr "gettimeofday") ctx
      (gettimeofdayUninitSpec cgtPre cgtPost cgtStack) :=
  AbiCallOk.of_sym_eq hsym
    (gettimeofday_uninit_atom_ok pl ctx cgtPre cgtPost cgtStack hCode hVen20 hCgt)

theorem gettimeofday_uninit_codeAtom_ok {atom : CodeAtom} (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hMatch : matchesGettimeofday atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen20 : pl.veneerAt atom.id 0x20 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (gettimeofdayUninitSpec cgtPre cgtPost cgtStack) :=
  gettimeofday_uninit_atom_ok (remapAtomPlacement (fun _ => atom.id) pl) ctx cgtPre cgtPost cgtStack
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) hVen20 hCgt

theorem gettimeofday_uninit_codeAtom_sym_ok {atom : CodeAtom} (cgtPre cgtPost : SepProp)
    (cgtStack : Nat)
    (hsym : pl.symAddr "gettimeofday" = pl.atomAddr atom.id)
    (hMatch : matchesGettimeofday atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen20 : pl.veneerAt atom.id 0x20 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.symAddr "gettimeofday") ctx
      (gettimeofdayUninitSpec cgtPre cgtPost cgtStack) :=
  AbiCallOk.of_sym_eq hsym
    (gettimeofday_uninit_codeAtom_ok pl ctx cgtPre cgtPost cgtStack hMatch hCode hVen20 hCgt)

theorem gettimeofday_atom_ok (cgtPre cgtPost : SepProp) (oldBytes : List (BitVec 8))
    (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded gettimeofdayCanonAtom pl)
    (hVen20 : pl.veneerAt gettimeofdayCanonAtom.id 0x20 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr gettimeofdayCanonAtom.id) ctx
      (gettimeofdaySpec cgtPre cgtPost oldBytes cgtStack) :=
  abiCallOk_init_of_uninit
    (gettimeofday_uninit_atom_ok pl ctx cgtPre cgtPost cgtStack hCode hVen20 hCgt)

theorem gettimeofday_sym_ok (cgtPre cgtPost : SepProp) (oldBytes : List (BitVec 8))
    (cgtStack : Nat)
    (hsym : pl.symAddr "gettimeofday" = pl.atomAddr gettimeofdayCanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded gettimeofdayCanonAtom pl)
    (hVen20 : pl.veneerAt gettimeofdayCanonAtom.id 0x20 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.symAddr "gettimeofday") ctx
      (gettimeofdaySpec cgtPre cgtPost oldBytes cgtStack) :=
  AbiCallOk.of_sym_eq hsym
    (gettimeofday_atom_ok pl ctx cgtPre cgtPost oldBytes cgtStack hCode hVen20 hCgt)

theorem gettimeofday_codeAtom_ok {atom : CodeAtom} (cgtPre cgtPost : SepProp)
    (oldBytes : List (BitVec 8)) (cgtStack : Nat)
    (hMatch : matchesGettimeofday atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen20 : pl.veneerAt atom.id 0x20 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (gettimeofdaySpec cgtPre cgtPost oldBytes cgtStack) :=
  abiCallOk_init_of_uninit
    (gettimeofday_uninit_codeAtom_ok pl ctx cgtPre cgtPost cgtStack hMatch hCode hVen20 hCgt)

theorem gettimeofday_codeAtom_sym_ok {atom : CodeAtom} (cgtPre cgtPost : SepProp)
    (oldBytes : List (BitVec 8)) (cgtStack : Nat)
    (hsym : pl.symAddr "gettimeofday" = pl.atomAddr atom.id)
    (hMatch : matchesGettimeofday atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen20 : pl.veneerAt atom.id 0x20 = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.symAddr "gettimeofday") ctx
      (gettimeofdaySpec cgtPre cgtPost oldBytes cgtStack) :=
  AbiCallOk.of_sym_eq hsym
    (gettimeofday_codeAtom_ok pl ctx cgtPre cgtPost oldBytes cgtStack hMatch hCode hVen20 hCgt)

end

end Gettimeofday

/-! ## 3. `time` Proofs (`timeCanonAtom`, ProofLib V5 Tier 0 `MidProg`) -/

section TimeFn

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]

private theorem time_prog_linked (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded timeCanonAtom pl)
    (hVen1c : pl.veneerAt timeCanonAtom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    let symAddr : SymId → BitVec 64
      | 0 => pl.symAddr "__clock_gettime"
      | _ => pl.atomAddr timeCanonAtom.id
    let stackOf : SymId → Nat
      | 0 => cgtStack
      | _ => 48 + cgtStack
    let cgtV4 := mkV4GprSpec 1 2 1 (cgtRealtimePreFn cgtPre) (cgtRealtimePostFn cgtPost)
    let ext : Arm64EnvCtx :=
      (Arm64EnvCtx.empty symAddr syscallsTime_ccTable).withCall 0 1 cgtV4
    let P : MidProg := MidProg.add MidProg.empty 1 { fn := syscallsTime_l2, cc := 0 }
    Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
  intro symAddr stackOf cgtV4 ext P
  have hVen : ctx ⊢ AtomVeneersLoaded timeCanonAtom pl := by
    refine Entails.trans (Entails.trans (Entails.of_eq (sepConj_emp ctx).symm) (sepConj_elim_right _ _))
      (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    simp only [timeCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact hVen1c
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr syscallsTime_ccTable stackOf)
      rfl (Nat.le_refl cgtStack)
      (fun _ => by dsimp only [aapcs64GprVals, clockGettimeRealtimeCalleeSpec, cgtRealtimePreFn]; exact Entails.refl _)
      (fun _ _ => by dsimp only [aapcs64GprVals, clockGettimeRealtimeCalleeSpec, cgtRealtimePostFn]; exact Entails.refl _)
      hCgt
  refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
  refine (syscallsTime_lowerSoundWith onExit pl ctx envCtx cgtStack
    (fun _ => cgtStack) hCode hVen ?_ ?_).forget
  · intro d hd
    simp only [syscallsTime_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; exact Nat.le_refl _
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [syscallsTime_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    subst hMem
    have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
    change ctx ⊢ FnSpecAt onExit (pl.symAddr "__clock_gettime") (V4CallSpec.toCallSpec sig spec) at hFn
    exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩

public section

/-- ProofLib V5 Tier 0 (`MidProg`) proof of `time(NULL)` for `timeCanonAtom`. -/
theorem time_null_atom_ok (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded timeCanonAtom pl)
    (hVen1c : pl.veneerAt timeCanonAtom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr timeCanonAtom.id) ctx
      (timeNullSpec cgtPre cgtPost cgtStack) := by
  have hLinked := time_prog_linked pl ctx cgtPre cgtPost cgtStack hCode hVen1c hCgt
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 1)
    (abiSpec := timeNullSpec cgtPre cgtPost cgtStack) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with | [t] => ⌜t = 0#64⌝ ∗ cgtPre | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => cgtPost ∗ ∃ₛ ts : Timespec, ⌜r0 = ts.sec⌝ | _ => ⌜False⌝)
    (fun _ => by dsimp only [aapcs64GprVals, timeNullSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, timeNullSpec]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨t, _ | _⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun hNull => ?_)
  subst hNull
  prog_inline; intro ab _
  rw [show midAllocaRes _ syscallsTime_l2.allocas ab =
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) from rfl]
  prog_steps
  refine wpProgOps_call_ext_gpr1
    (preFn := cgtRealtimePreFn cgtPre) (postFn := cgtRealtimePostFn cgtPost)
    (xs := [0#64, ab 0]) (F := ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp)
    (by decide) (Arm64EnvCtx.withCall_self _ _ _ _)
    (by simp [envGetList, envGet]) rfl ?_ ?_
  · refine Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left (by decide) Entails.rfl))
  · intro r0
    dsimp only [cgtRealtimePostFn]
    refine Entails.trans
      (Q := ⌜r0 = 0#64⌝ ∗ ((∃ₛ ts : Timespec, ptsTo (ab 0) .full (encodeTimespec ts)) ∗
        cgtPost ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp))
      (by sep_perm) (pure_sepConj_elim_left fun hR0 => ?_)
    subst hR0
    rw [sepExists_sepConj_left]; refine sepExists_elim fun ts => ?_
    rw [ptsTo_encodeTimespec_split]
    prog_steps_block; prog_steps; prog_reclaim
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right cgtPost
        (Entails.trans (pure_intro rfl) (sepExists_intro (fun ts' : Timespec => ⌜ts.sec = ts'.sec⌝) ts)))

/-- ProofLib V5 Tier 0 (`MidProg`) proof of `time(tloc)` (`tloc ≠ 0`, uninit 8B `time_t`). -/
theorem time_out_uninit_atom_ok (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded timeCanonAtom pl)
    (hVen1c : pl.veneerAt timeCanonAtom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr timeCanonAtom.id) ctx
      (timeOutUninitSpec cgtPre cgtPost cgtStack) := by
  have hLinked := time_prog_linked pl ctx cgtPre cgtPost cgtStack hCode hVen1c hCgt
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 1)
    (abiSpec := timeOutUninitSpec cgtPre cgtPost cgtStack) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with | [t] => ⌜t ≠ 0#64⌝ ∗ cgtPre ∗ ptsToUninit t 8 | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [t], [r0] => cgtPost ∗ ∃ₛ ts : Timespec, ⌜r0 = ts.sec⌝ ∗ ptsTo t .full (leBytes64 ts.sec)
      | _, _ => ⌜False⌝)
    (fun _ => by dsimp only [aapcs64GprVals, timeOutUninitSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, timeOutUninitSpec]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨t, _ | _⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun hNe => ?_)
  prog_inline; intro ab _
  rw [show midAllocaRes _ syscallsTime_l2.allocas ab =
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) from rfl]
  prog_steps
  refine wpProgOps_call_ext_gpr1
    (preFn := cgtRealtimePreFn cgtPre) (postFn := cgtRealtimePostFn cgtPost)
    (xs := [0#64, ab 0]) (F := ptsToUninit t 8 ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp)
    (by decide) (Arm64EnvCtx.withCall_self _ _ _ _)
    (by simp [envGetList, envGet]) rfl ?_ ?_
  · refine Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left (by decide) Entails.rfl))
  · intro r0
    dsimp only [cgtRealtimePostFn]
    refine Entails.trans
      (Q := ⌜r0 = 0#64⌝ ∗ ((∃ₛ ts : Timespec, ptsTo (ab 0) .full (encodeTimespec ts)) ∗
        cgtPost ∗ ptsToUninit t 8 ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp))
      (by sep_perm) (pure_sepConj_elim_left fun hR0 => ?_)
    subst hR0
    rw [sepExists_sepConj_left]; refine sepExists_elim fun ts => ?_
    rw [ptsTo_encodeTimespec_split]
    prog_steps_block
    prog_branch_false by exact beq_false_of_ne hNe
    prog_steps; prog_reclaim; dsimp only [Val.encodeLE]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right cgtPost
        (Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
          (sepExists_intro (fun ts' : Timespec => ⌜ts.sec = ts'.sec⌝ ∗ ptsTo t .full (leBytes64 ts'.sec)) ts)))

theorem time_null_sym_ok (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hsym : pl.symAddr "time" = pl.atomAddr timeCanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded timeCanonAtom pl)
    (hVen1c : pl.veneerAt timeCanonAtom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.symAddr "time") ctx (timeNullSpec cgtPre cgtPost cgtStack) :=
  AbiCallOk.of_sym_eq hsym (time_null_atom_ok pl ctx cgtPre cgtPost cgtStack hCode hVen1c hCgt)

theorem time_null_codeAtom_ok {atom : CodeAtom} (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hMatch : matchesTime atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen1c : pl.veneerAt atom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (timeNullSpec cgtPre cgtPost cgtStack) :=
  time_null_atom_ok (remapAtomPlacement (fun _ => atom.id) pl) ctx cgtPre cgtPost cgtStack
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) hVen1c hCgt

theorem time_null_codeAtom_sym_ok {atom : CodeAtom} (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hsym : pl.symAddr "time" = pl.atomAddr atom.id)
    (hMatch : matchesTime atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen1c : pl.veneerAt atom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.symAddr "time") ctx (timeNullSpec cgtPre cgtPost cgtStack) :=
  AbiCallOk.of_sym_eq hsym
    (time_null_codeAtom_ok pl ctx cgtPre cgtPost cgtStack hMatch hCode hVen1c hCgt)

theorem time_out_uninit_sym_ok (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hsym : pl.symAddr "time" = pl.atomAddr timeCanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded timeCanonAtom pl)
    (hVen1c : pl.veneerAt timeCanonAtom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.symAddr "time") ctx (timeOutUninitSpec cgtPre cgtPost cgtStack) :=
  AbiCallOk.of_sym_eq hsym
    (time_out_uninit_atom_ok pl ctx cgtPre cgtPost cgtStack hCode hVen1c hCgt)

theorem time_out_uninit_codeAtom_ok {atom : CodeAtom} (cgtPre cgtPost : SepProp) (cgtStack : Nat)
    (hMatch : matchesTime atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen1c : pl.veneerAt atom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (timeOutUninitSpec cgtPre cgtPost cgtStack) :=
  time_out_uninit_atom_ok (remapAtomPlacement (fun _ => atom.id) pl) ctx cgtPre cgtPost cgtStack
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) hVen1c hCgt

theorem time_out_uninit_codeAtom_sym_ok {atom : CodeAtom} (cgtPre cgtPost : SepProp)
    (cgtStack : Nat)
    (hsym : pl.symAddr "time" = pl.atomAddr atom.id)
    (hMatch : matchesTime atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen1c : pl.veneerAt atom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.symAddr "time") ctx (timeOutUninitSpec cgtPre cgtPost cgtStack) :=
  AbiCallOk.of_sym_eq hsym
    (time_out_uninit_codeAtom_ok pl ctx cgtPre cgtPost cgtStack hMatch hCode hVen1c hCgt)

theorem time_out_atom_ok (cgtPre cgtPost : SepProp) (oldBytes : List (BitVec 8)) (cgtStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded timeCanonAtom pl)
    (hVen1c : pl.veneerAt timeCanonAtom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr timeCanonAtom.id) ctx
      (timeOutSpec cgtPre cgtPost oldBytes cgtStack) :=
  abiCallOk_init_of_uninit
    (time_out_uninit_atom_ok pl ctx cgtPre cgtPost cgtStack hCode hVen1c hCgt)

theorem time_out_sym_ok (cgtPre cgtPost : SepProp) (oldBytes : List (BitVec 8)) (cgtStack : Nat)
    (hsym : pl.symAddr "time" = pl.atomAddr timeCanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded timeCanonAtom pl)
    (hVen1c : pl.veneerAt timeCanonAtom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.symAddr "time") ctx (timeOutSpec cgtPre cgtPost oldBytes cgtStack) :=
  AbiCallOk.of_sym_eq hsym
    (time_out_atom_ok pl ctx cgtPre cgtPost oldBytes cgtStack hCode hVen1c hCgt)

theorem time_out_codeAtom_ok {atom : CodeAtom} (cgtPre cgtPost : SepProp)
    (oldBytes : List (BitVec 8)) (cgtStack : Nat)
    (hMatch : matchesTime atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen1c : pl.veneerAt atom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (timeOutSpec cgtPre cgtPost oldBytes cgtStack) :=
  abiCallOk_init_of_uninit
    (time_out_uninit_codeAtom_ok pl ctx cgtPre cgtPost cgtStack hMatch hCode hVen1c hCgt)

theorem time_out_codeAtom_sym_ok {atom : CodeAtom} (cgtPre cgtPost : SepProp)
    (oldBytes : List (BitVec 8)) (cgtStack : Nat)
    (hsym : pl.symAddr "time" = pl.atomAddr atom.id)
    (hMatch : matchesTime atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen1c : pl.veneerAt atom.id 0x1c = none)
    (hCgt : AbiCallOk onExit (pl.symAddr "__clock_gettime") ctx
      (clockGettimeRealtimeCalleeSpec cgtPre cgtPost cgtStack)) :
    AbiCallOk onExit (pl.symAddr "time") ctx (timeOutSpec cgtPre cgtPost oldBytes cgtStack) :=
  AbiCallOk.of_sym_eq hsym
    (time_out_codeAtom_ok pl ctx cgtPre cgtPost oldBytes cgtStack hMatch hCode hVen1c hCgt)

end

end TimeFn

end VerifiedLibraries.Musl.Syscalls
