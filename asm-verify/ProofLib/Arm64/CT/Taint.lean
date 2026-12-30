/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct

/-!
# Abstract Security Taint Lattice & Low-Equivalence Relation (`ProofLib.Arm64.CT.Taint`)

- **Layer / Role**: Untrusted AArch64 constant-time lifting metatheory (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Purpose**: Defines the compact bitmask abstract taint state `AbsState` (public masks for
  `X0..X30`, `SP`, `NZCV`, `V0..V31`, static `PSTATE.DIT` knowledge, and return-address tracking
  `lrOrig` + optional stack-spill offset `spOff`/`fpOff`/`lrSlot`) together with:
  1. Fast bitwise lattice operations (`AbsState.le`, `AbsState.join`, `AbsState.isRegPub`,
     `AbsState.setReg`, `AbsState.isVregPub`, `AbsState.setVreg`, `AbsState.isAddrPub`) designed
     for millisecond kernel reduction under `decide`.
  2. Relational low-equivalence `LowEqv` between two `Arm64.State` values parameterized by
     `(lr₁, lr₂)` (supporting both secret-independence with `lr₁ = lr₂ = cenv.lr` and
     return-address parametricity with `lr₁ = freshLr`, `lr₂ = cenv.lr`).
  3. Monotonicity (`LowEqv.weaken`) and register/flag/vector update frame lemmas used by the
     one-time single-instruction soundness theorem in `ProofLib.Arm64.CT.StepSound`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.CT

open _root_.Arm64 _root_.Arm64.Process Specs.Dsl

/-! ## 1. Bitmask Abstract Taint State (`AbsState`) -/

/-- Compact bitmask abstract state for static AArch64 constant-time taint analysis.
    A bit set to `true` means the corresponding register is guaranteed **public** (equal across
    secret-varying runs); `false` conservatively marks it **secret** (unconstrained). -/
structure AbsState where
  /-- Bit `i` (`0 ≤ i < 31`) is `true` iff general-purpose register `X_i` is public.
      (`XZR` is always public.) -/
  gprPub   : BitVec 31
  /-- `true` iff stack pointer `SP` is public. -/
  spPub    : Bool
  /-- `true` iff condition flags `PSTATE.NZCV` are public. -/
  nzcvPub  : Bool
  /-- Bit `i` (`0 ≤ i < 32`) is `true` iff SIMD register `V_i` is public. -/
  vregPub  : BitVec 32
  /-- Static `PSTATE.DIT` knowledge: `some b` asserts `s.dit = b` on both runs; `none` means
      unknown (though `s₁.dit = s₂.dit` always holds because `CallEnv.dit` is public). -/
  ditKnown : Option Bool
  /-- `true` iff `X30` (`LR`) currently holds the untouched entry return address `(lr₁, lr₂)`. -/
  lrOrig   : Bool := true
  deriving DecidableEq, Repr, BEq, Inhabited

namespace AbsState

/-- Conservative bottom-of-information state (all registers secret, `SP` public optional). -/
@[expose] def allSec (ditKnown : Option Bool := none) : AbsState where
  gprPub   := 0#31
  spPub    := false
  nzcvPub  := false
  vregPub  := 0#32
  ditKnown := ditKnown
  lrOrig   := false

/-- Build an entry `AbsState` from a list of public GPR indices (0..30), public VReg indices,
    and static entry `DIT` knowledge. `SP` is public and `lrOrig = true` by default; `X30` (`LR`)
    is NOT set in `gprPub` by default so the same analysis certificate also establishes
    return-address parametricity (`lr₁ ≠ lr₂`). -/
@[expose] def mkEntry (pubGprs : List Nat) (pubVregs : List Nat := [])
    (ditKnown : Option Bool := some true) (spPub : Bool := true)
    (nzcvPub : Bool := false) (lrOrig : Bool := true) : AbsState :=
  let gprMask := pubGprs.foldl (fun acc i => if i < 31 then acc ||| (1#31 <<< i) else acc) 0#31
  let vregMask := pubVregs.foldl (fun acc i => if i < 32 then acc ||| (1#32 <<< i) else acc) 0#32
  { gprPub := gprMask, spPub := spPub, nzcvPub := nzcvPub, vregPub := vregMask,
    ditKnown := ditKnown, lrOrig := lrOrig }

/-- Entry `AbsState` derived from a `LeakageModel`'s `DitPolicy`. -/
@[expose] def ditOfModel : LeakageModel → Option Bool
  | .armFeatDit .callerEnabled         => some true
  | .armFeatDit .selfEnabled           => none
  | .armFeatDitPlusFmov .callerEnabled => some true
  | .armFeatDitPlusFmov .selfEnabled   => none
  | .classicCt                         => none

/-- Bit mask for a single GPR index `idx < 31`. -/
@[inline, expose] def gprBit (idx : BitVec 5) : BitVec 31 :=
  1#31 <<< idx.toNat

/-- Bit mask for a single VReg index `idx < 32`. -/
@[inline, expose] def vregBit (idx : BitVec 5) : BitVec 32 :=
  1#32 <<< idx.toNat

/-- Query whether register `r` is statically public in `abs`. `XZR` is always public. -/
@[inline, expose] def isRegPub (abs : AbsState) : Reg → Bool
  | .xzr     => true
  | .sp      => abs.spPub
  | .gpr idx => if idx.toNat < 31 then abs.gprPub.getLsbD idx.toNat else true

/-- Query whether `VReg` `v` is statically public in `abs`. -/
@[inline, expose] def isVregPub (abs : AbsState) (v : VReg) : Bool :=
  abs.vregPub.getLsbD v.toNat

/-- Update the publicness of register `r` to `isPub`. Writing `.lr` clears `lrOrig` (since the
    register no longer holds the untouched entry return address). Writing `.xzr` is a no-op. -/
@[inline, expose] def setReg (abs : AbsState) (r : Reg) (isPub : Bool) : AbsState :=
  match r with
  | .xzr => abs
  | .sp  => { abs with spPub := isPub }
  | .gpr idx =>
    if idx.toNat < 31 then
      let mask := gprBit idx
      let gprPub' := if isPub then abs.gprPub ||| mask else abs.gprPub &&& ~~~mask
      let lrOrig' := if idx == 30#5 then false else abs.lrOrig
      { abs with gprPub := gprPub', lrOrig := lrOrig' }
    else abs

/-- Update the publicness of `VReg` `v` to `isPub`. -/
@[inline, expose] def setVreg (abs : AbsState) (v : VReg) (isPub : Bool) : AbsState :=
  let mask := vregBit v
  let vregPub' := if isPub then abs.vregPub ||| mask else abs.vregPub &&& ~~~mask
  { abs with vregPub := vregPub' }

/-- Update the publicness of `PSTATE.NZCV`. -/
@[inline, expose] def setNzcv (abs : AbsState) (isPub : Bool) : AbsState :=
  { abs with nzcvPub := isPub }

/-- Update static `PSTATE.DIT` knowledge. -/
@[inline, expose] def setDit (abs : AbsState) (d : Option Bool) : AbsState :=
  { abs with ditKnown := d }

/-- True iff all registers read by addressing mode `addr` are statically public in `abs`. -/
@[inline, expose] def isAddrPub (abs : AbsState) : AddrMode → Bool
  | .Offset base _         => abs.isRegPub base
  | .UnscaledOffset base _ => abs.isRegPub base
  | .PreIndex base _       => abs.isRegPub base
  | .PostIndex base _      => abs.isRegPub base
  | .RegOffset base idx _ _ => abs.isRegPub base && abs.isRegPub idx

/-- Update `abs` with any base-register writeback performed by `addr` (given `abs.isAddrPub addr`,
    the written-back base address is public). -/
@[inline, expose] def applyAddrWb (abs : AbsState) : AddrMode → AbsState
  | .PreIndex base _  => abs.setReg base true
  | .PostIndex base _ => abs.setReg base true
  | _                 => abs

/-- Lattice ordering `a ⊑ b`: `a` is at least as precise as `b` (every register/flag/DIT/lrOrig
    asserted public/known by `b` is also asserted public/known by `a`). -/
@[inline, expose] def le (a b : AbsState) : Bool :=
  ((b.gprPub &&& a.gprPub) == b.gprPub) &&
  (!b.spPub || a.spPub) &&
  (!b.nzcvPub || a.nzcvPub) &&
  ((b.vregPub &&& a.vregPub) == b.vregPub) &&
  (match b.ditKnown with | none => true | some d => a.ditKnown == some d) &&
  (!b.lrOrig || a.lrOrig)

/-- Lattice join `a ⊔ b`: keeps only publicness/knowledge guaranteed by BOTH `a` and `b`. -/
@[inline, expose] def join (a b : AbsState) : AbsState where
  gprPub   := a.gprPub &&& b.gprPub
  spPub    := a.spPub && b.spPub
  nzcvPub  := a.nzcvPub && b.nzcvPub
  vregPub  := a.vregPub &&& b.vregPub
  ditKnown := if a.ditKnown == b.ditKnown then a.ditKnown else none
  lrOrig   := a.lrOrig && b.lrOrig

end AbsState

/-! ## 2. Bitvector Mask Helpers for `AbsState` -/

private theorem getLsbD_one_shl_eq {w : Nat} (i j : Nat) (hi : i < w) (hj : j < w) :
    ((1#w <<< i).getLsbD j) = decide (j = i) := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [hj, decide_true, Bool.true_and]
  by_cases hlt : j < i
  · have hne : j ≠ i := by omega
    simp [hlt, hne]
  · have h1 : (1#w).getLsbD (j - i) = decide (j - i = 0) := by
      cases hsub : j - i with
      | zero =>
        simp only [decide_true]
        have hw : 0 < w := by omega
        simp [BitVec.getLsbD, hw]
      | succ k =>
        simp only [Nat.succ_ne_zero, decide_false]
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt1 : 1 % 2 ^ w ≤ 1 := Nat.mod_le _ _
        have hp : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hdiv : (1 % 2 ^ w) / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
    rw [h1]
    by_cases heq : j = i
    · subst heq; simp [hlt]
    · have hne : j - i ≠ 0 := by omega
      simp [hlt, heq, hne]

theorem gprPub_le_getLsbD {a b : BitVec 31} (hle : (b &&& a) == b)
    {i : Nat} (hb : b.getLsbD i = true) :
    a.getLsbD i = true := by
  have heq : (b &&& a) = b := beq_iff_eq.mp hle
  have h := congrArg (fun x => x.getLsbD i) heq
  simp only [BitVec.getLsbD_and, hb, Bool.true_and] at h
  exact h

theorem vregPub_le_getLsbD {a b : BitVec 32} (hle : (b &&& a) == b)
    {i : Nat} (hb : b.getLsbD i = true) :
    a.getLsbD i = true := by
  have heq : (b &&& a) = b := beq_iff_eq.mp hle
  have h := congrArg (fun x => x.getLsbD i) heq
  simp only [BitVec.getLsbD_and, hb, Bool.true_and] at h
  exact h

theorem gprMask_or_getLsbD (m : BitVec 31) (idx j : BitVec 5)
    (hidx : idx.toNat < 31) (hj : j.toNat < 31) :
    (m ||| AbsState.gprBit idx).getLsbD j.toNat = (m.getLsbD j.toNat || decide (j = idx)) := by
  rw [AbsState.gprBit, BitVec.getLsbD_or, getLsbD_one_shl_eq idx.toNat j.toNat hidx hj]
  have hiff : (j.toNat = idx.toNat) ↔ (j = idx) := ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩
  simp [hiff]

theorem gprMask_and_not_getLsbD (m : BitVec 31) (idx j : BitVec 5)
    (hidx : idx.toNat < 31) (hj : j.toNat < 31) :
    (m &&& ~~~AbsState.gprBit idx).getLsbD j.toNat = (m.getLsbD j.toNat && !decide (j = idx)) := by
  rw [AbsState.gprBit, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_one_shl_eq idx.toNat j.toNat hidx hj]
  have hiff : (j.toNat = idx.toNat) ↔ (j = idx) := ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩
  simp [hj, hiff]

theorem vregMask_or_getLsbD (m : BitVec 32) (idx j : BitVec 5) :
    (m ||| AbsState.vregBit idx).getLsbD j.toNat = (m.getLsbD j.toNat || decide (j = idx)) := by
  rw [AbsState.vregBit, BitVec.getLsbD_or, getLsbD_one_shl_eq idx.toNat j.toNat idx.isLt j.isLt]
  have hiff : (j.toNat = idx.toNat) ↔ (j = idx) := ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩
  simp [hiff]

theorem vregMask_and_not_getLsbD (m : BitVec 32) (idx j : BitVec 5) :
    (m &&& ~~~AbsState.vregBit idx).getLsbD j.toNat = (m.getLsbD j.toNat && !decide (j = idx)) := by
  rw [AbsState.vregBit, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_one_shl_eq idx.toNat j.toNat idx.isLt j.isLt]
  have hiff : (j.toNat = idx.toNat) ↔ (j = idx) := ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩
  simp [j.isLt, hiff]

/-! ## 3. Relational Low-Equivalence (`LowEqv`) -/

/-- Relational low-equivalence between two AArch64 Linux machine states `s₁, s₂` under abstract
    taint state `abs` and entry return addresses `(lr₁, lr₂)`.
    - For secret-independence proofs, instantiate `lr₁ = lr₂ = cenv.lr`.
    - For return-address parametricity proofs (eliminating `cenv.lr ∈ codeRange` corner cases),
      instantiate `lr₁ = freshLr` and `lr₂ = cenv.lr`. -/
structure LowEqv (lr₁ lr₂ : BitVec 64) (abs : AbsState) (s₁ s₂ : State) : Prop where
  run₁      : s₁.status = .Running
  run₂      : s₂.status = .Running
  pc_eq     : s₁.pc = s₂.pc
  dit_eq    : s₁.dit = s₂.dit
  dit_known : ∀ b, abs.ditKnown = some b → s₁.dit = b
  tpidr_eq      : s₁.tpidrEl0 = s₂.tpidrEl0
  excl_eq       : s₁.exclFails = s₂.exclFails
  fpcr_eq   : s₁.fpcr = s₂.fpcr
  fpsr_eq   : s₁.fpsr = s₂.fpsr
  cpu_eq    : s₁.cpu = s₂.cpu
  va₁       : UserVaMapped s₁.mem
  va₂       : UserVaMapped s₂.mem
  sp_eq     : abs.spPub = true → s₁.sp = s₂.sp
  nzcv_eq   : abs.nzcvPub = true → s₁.pstate = s₂.pstate
  lr_orig   : abs.lrOrig = true → s₁.readReg64 .lr = lr₁ ∧ s₂.readReg64 .lr = lr₂
  gpr_eq    : ∀ idx : BitVec 5, idx.toNat < 31 → abs.gprPub.getLsbD idx.toNat = true →
                s₁.readReg64 (.gpr idx) = s₂.readReg64 (.gpr idx)
  vreg_eq   : ∀ idx : BitVec 5, abs.vregPub.getLsbD idx.toNat = true →
                s₁.readVReg128 idx = s₂.readVReg128 idx

namespace LowEqv

/-- Derived equality of hardware `DC ZVA` zero-block granules from `h.cpu_eq`. -/
theorem zvaGranule_eq {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) : s₁.zvaGranule = s₂.zvaGranule :=
  congrArg CpuProfile.zvaGranule h.cpu_eq

/-- Derived equality of hardware minimum cache-line granules from `h.cpu_eq`. -/
theorem cacheLine_eq {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) : s₁.cacheLine = s₂.cacheLine :=
  congrArg CpuProfile.cacheLine h.cpu_eq

/-- Monotonicity of `LowEqv` along the lattice ordering `AbsState.le a b`. -/
theorem weaken {lr₁ lr₂ : BitVec 64} {a b : AbsState} {s₁ s₂ : State}
    (hle : a.le b = true) (h : LowEqv lr₁ lr₂ a s₁ s₂) :
    LowEqv lr₁ lr₂ b s₁ s₂ := by
  simp only [AbsState.le, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hle
  rcases hle with ⟨⟨⟨⟨⟨hgpr, hsp⟩, hnzcv⟩, hvreg⟩, hdit⟩, hlr⟩
  refine
    { run₁ := h.run₁
      run₂ := h.run₂
      pc_eq := h.pc_eq
      dit_eq := h.dit_eq
      dit_known := fun d hd => by
        rw [hd] at hdit
        exact h.dit_known d (beq_iff_eq.mp hdit)
      tpidr_eq := h.tpidr_eq
      excl_eq := h.excl_eq
      fpcr_eq := h.fpcr_eq
      fpsr_eq := h.fpsr_eq
      cpu_eq := h.cpu_eq
      va₁ := h.va₁
      va₂ := h.va₂
      sp_eq := fun hb => h.sp_eq (hsp.resolve_left (by simp [hb]))
      nzcv_eq := fun hb => h.nzcv_eq (hnzcv.resolve_left (by simp [hb]))
      lr_orig := fun hb => h.lr_orig (hlr.resolve_left (by simp [hb]))
      gpr_eq := fun idx hi hb => h.gpr_eq idx hi (gprPub_le_getLsbD hgpr hb)
      vreg_eq := fun idx hb => h.vreg_eq idx (vregPub_le_getLsbD hvreg hb) }

/-- Extract equality of any public `Reg` at 64-bit width. -/
theorem readReg64_eq {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {r : Reg} (hr : abs.isRegPub r = true) :
    s₁.readReg64 r = s₂.readReg64 r := by
  cases r with
  | xzr => rfl
  | sp => exact h.sp_eq hr
  | gpr idx =>
    simp only [AbsState.isRegPub] at hr
    split at hr
    · exact h.gpr_eq idx ‹_› hr
    · have h31 : idx = 31#5 := by
        apply BitVec.eq_of_toNat_eq
        have hlt := idx.isLt
        have h31n : (31#5 : BitVec 5).toNat = 31 := rfl
        omega
      subst h31; simp [CpuState.readReg64]

/-- Extract equality of any public `Reg` at 32-bit width. -/
theorem readReg32_eq {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {r : Reg} (hr : abs.isRegPub r = true) :
    s₁.readReg32 r = s₂.readReg32 r := by
  simp only [CpuState.readReg32]
  exact congrArg (BitVec.truncate 32) (h.readReg64_eq hr)

/-- Extract equality of any public `Reg` at width `w`. -/
theorem readReg_eq {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (w : RegWidth) {r : Reg} (hr : abs.isRegPub r = true) :
    s₁.readReg w r = s₂.readReg w r := by
  cases w with
  | W32 => simp only [CpuState.readReg]; exact congrArg (BitVec.zeroExtend 64) (h.readReg32_eq hr)
  | W64 => exact h.readReg64_eq hr

/-- Extract equality of any public `VReg` at 128-bit width. -/
theorem readVReg128_eq {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {v : VReg} (hv : abs.isVregPub v = true) :
    s₁.readVReg128 v = s₂.readVReg128 v :=
  h.vreg_eq v hv

private theorem untag_eq_self_of_lt_2_56 {s : State} {x : BitVec 64}
    (hx : x.toNat < 2 ^ 56) : s.untagDataAddr x = x := by
  unfold CpuState.untagDataAddr
  split
  · apply BitVec.eq_of_toNat_eq
    have hm : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  · rfl

private theorem mapped_of_canRead {m : Memory} {a : BitVec 64} {n : Nat}
    (hn : 0 < n) (h : m.canRead a n = true) : (m.perm a).mapped = true := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Mem.canRead, Mem.allPerm, Bool.and_eq_true] at h
    cases hp : m.perm a with
    | none => simp [hp] at h
    | some p => simp

private theorem mapped_of_canWrite {m : Memory} {a : BitVec 64} {n : Nat}
    (hn : 0 < n) (h : m.canWrite a n = true) : (m.perm a).mapped = true := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at h
    cases hp : m.perm a with
    | none => simp [hp] at h
    | some p => simp

/-- Under `UserVaMapped`, any successful non-empty read on equal raw address `a` yields equal
    untagged addresses regardless of `tbi0`. -/
theorem untagDataAddr_eq_of_canRead {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h1 : s₁.mem.canRead (s₁.untagDataAddr a) n = true)
    (h2 : s₂.mem.canRead (s₂.untagDataAddr a) n = true) :
    s₁.untagDataAddr a = s₂.untagDataAddr a := by
  cases ht1 : s₁.tbi0 <;> cases ht2 : s₂.tbi0
  · simp [CpuState.untagDataAddr, ht1, ht2]
  · have hlt : a.toNat < USER_VA_LIMIT := by
      have hm := mapped_of_canRead hn h1
      simp only [CpuState.untagDataAddr, ht1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
      exact h.va₁ a hm
    have hlt56 : a.toNat < 2 ^ 56 := by unfold USER_VA_LIMIT at hlt; omega
    rw [untag_eq_self_of_lt_2_56 hlt56, untag_eq_self_of_lt_2_56 hlt56]
  · have hlt : a.toNat < USER_VA_LIMIT := by
      have hm := mapped_of_canRead hn h2
      simp only [CpuState.untagDataAddr, ht2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
      exact h.va₂ a hm
    have hlt56 : a.toNat < 2 ^ 56 := by unfold USER_VA_LIMIT at hlt; omega
    rw [untag_eq_self_of_lt_2_56 hlt56, untag_eq_self_of_lt_2_56 hlt56]
  · simp [CpuState.untagDataAddr, ht1, ht2]

/-- Under `UserVaMapped`, any successful non-empty write on equal raw address `a` yields equal
    untagged addresses regardless of `tbi0`. -/
theorem untagDataAddr_eq_of_canWrite {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h1 : s₁.mem.canWrite (s₁.untagDataAddr a) n = true)
    (h2 : s₂.mem.canWrite (s₂.untagDataAddr a) n = true) :
    s₁.untagDataAddr a = s₂.untagDataAddr a := by
  cases ht1 : s₁.tbi0 <;> cases ht2 : s₂.tbi0
  · simp [CpuState.untagDataAddr, ht1, ht2]
  · have hlt : a.toNat < USER_VA_LIMIT := by
      have hm := mapped_of_canWrite hn h1
      simp only [CpuState.untagDataAddr, ht1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
      exact h.va₁ a hm
    have hlt56 : a.toNat < 2 ^ 56 := by unfold USER_VA_LIMIT at hlt; omega
    rw [untag_eq_self_of_lt_2_56 hlt56, untag_eq_self_of_lt_2_56 hlt56]
  · have hlt : a.toNat < USER_VA_LIMIT := by
      have hm := mapped_of_canWrite hn h2
      simp only [CpuState.untagDataAddr, ht2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
      exact h.va₂ a hm
    have hlt56 : a.toNat < 2 ^ 56 := by unfold USER_VA_LIMIT at hlt; omega
    rw [untag_eq_self_of_lt_2_56 hlt56, untag_eq_self_of_lt_2_56 hlt56]
  · simp [CpuState.untagDataAddr, ht1, ht2]

/-- Under `UserVaMapped`, `DC ZVA` on equal raw address `a` yields equal cache-line addresses
    regardless of `tbi0`. -/
theorem untagDataAddr_eq_of_dcZva {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {a : BitVec 64}
    (h1 : s₁.mem.canWrite (s₁.untagDataAddr a &&& s₁.zvaGranule.alignMask) s₁.zvaGranule.bytes = true)
    (h2 : s₂.mem.canWrite (s₂.untagDataAddr a &&& s₂.zvaGranule.alignMask) s₂.zvaGranule.bytes = true) :
    s₁.untagDataAddr a &&& s₁.zvaGranule.alignMask =
      s₂.untagDataAddr a &&& s₂.zvaGranule.alignMask := by
  have huntag_of_mask : ∀ (s : State) (g : AsmCore.CacheLineSize) (x : BitVec 64),
      (x &&& g.alignMask).toNat < USER_VA_LIMIT → s.untagDataAddr x = x := by
    intro s g x hlt
    have hlt2 : (x &&& g.alignMask).toNat < 2 ^ 48 := by unfold USER_VA_LIMIT at hlt; exact hlt
    unfold CpuState.untagDataAddr
    split
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi64
      rw [BitVec.getLsbD_and]
      by_cases hi56 : i < 56
      · have hmask : (0x00ffffffffffffff#64 : BitVec 64).getLsbD i = true := by
          have : ∀ j : Fin 64, j.val < 56 → (0x00ffffffffffffff#64 : BitVec 64).getLsbD j.val = true := by decide
          exact this ⟨i, hi64⟩ hi56
        simp [hmask]
      · have hmask : g.alignMask.getLsbD i = true := by
          have : ∀ j : Fin 64, ¬ j.val < 56 → g.alignMask.getLsbD j.val = true := by
            cases g <;> decide
          exact this ⟨i, hi64⟩ hi56
        have hzero : (x &&& g.alignMask).getLsbD i = false := by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [BitVec.getLsbD_and, hmask, Bool.and_true] at hzero
        simp [hzero]
    · rfl
  have hpos : 0 < s₁.zvaGranule.bytes := by cases s₁.zvaGranule <;> decide
  rw [← h.zvaGranule_eq] at h2 ⊢
  cases ht1 : s₁.tbi0 <;> cases ht2 : s₂.tbi0
  · simp [CpuState.untagDataAddr, ht1, ht2]
  · have hm := mapped_of_canWrite hpos h1
    simp only [CpuState.untagDataAddr, ht1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
    rw [huntag_of_mask s₁ s₁.zvaGranule a (h.va₁ _ hm), huntag_of_mask s₂ s₁.zvaGranule a (h.va₁ _ hm)]
  · have hm := mapped_of_canWrite hpos h2
    simp only [CpuState.untagDataAddr, ht2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
    rw [huntag_of_mask s₁ s₁.zvaGranule a (h.va₂ _ hm), huntag_of_mask s₂ s₁.zvaGranule a (h.va₂ _ hm)]
  · simp [CpuState.untagDataAddr, ht1, ht2]

theorem write8_perm_eq (m : Memory) (addr a : BitVec 64) (v : BitVec 8) :
    (m.write8 addr v).perm a = m.perm a := by
  simp only [Mem.perm, Mem.write8]
  by_cases heq : a = addr
  · subst heq; simp only [↓reduceIte]
    cases h : m.cells a with
    | none => rfl
    | some c => rcases c with ⟨opt, b⟩; cases opt with | none => rfl | some pv => rfl
  · simp [heq]

theorem writeBytes_perm_eq (m : Memory) (addr a : BitVec 64) (bs : List (BitVec 8)) :
    (m.writeBytes addr bs).perm a = m.perm a := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b rest ih => exact (ih _ _).trans (write8_perm_eq m addr a b)

theorem userVaMapped_of_perm_eq {m m' : Memory} (hva : UserVaMapped m)
    (hp : ∀ a, m'.perm a = m.perm a) : UserVaMapped m' :=
  fun a hm => hva a (by rwa [← hp a])

theorem userVaMapped_writeSized {m : Memory} (hva : UserVaMapped m)
    (sz : MemWidth) (addr val : BitVec 64) : UserVaMapped (m.writeSized sz addr val) := by
  refine userVaMapped_of_perm_eq hva fun a => ?_
  cases sz <;> simp [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64, write8_perm_eq]

theorem userVaMapped_writeSimdSized {m : Memory} (hva : UserVaMapped m)
    (sz : SimdMemSize) (addr : BitVec 64) (val : BitVec 128) :
    UserVaMapped (m.writeSimdSized sz addr val) := by
  refine userVaMapped_of_perm_eq hva fun a => ?_
  cases sz <;> simp [Mem.writeSimdSized, Mem.write16, Mem.write32, Mem.write64, Mem.write128,
    write8_perm_eq]

theorem userVaMapped_writeBytes {m : Memory} (hva : UserVaMapped m)
    (addr : BitVec 64) (bs : List (BitVec 8)) : UserVaMapped (m.writeBytes addr bs) :=
  userVaMapped_of_perm_eq hva fun a => writeBytes_perm_eq m addr a bs

/-- Extract equality of `evalAddrMode s addr` when `abs.isAddrPub addr = true`. -/
theorem evalAddrMode_eq {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {addr : AddrMode} (ha : abs.isAddrPub addr = true) :
    evalAddrMode s₁ addr = evalAddrMode s₂ addr := by
  cases addr with
  | Offset base off =>
    simp only [evalAddrMode, AbsState.isAddrPub] at ha ⊢
    rw [h.readReg64_eq ha]
  | UnscaledOffset base off =>
    simp only [evalAddrMode, AbsState.isAddrPub] at ha ⊢
    rw [h.readReg64_eq ha]
  | PreIndex base off =>
    simp only [evalAddrMode, AbsState.isAddrPub] at ha ⊢
    rw [h.readReg64_eq ha]
  | PostIndex base off =>
    simp only [evalAddrMode, AbsState.isAddrPub] at ha ⊢
    rw [h.readReg64_eq ha]
  | RegOffset base idx ext amt =>
    simp only [AbsState.isAddrPub, Bool.and_eq_true] at ha
    simp only [evalAddrMode]
    rw [h.readReg64_eq ha.1, h.readReg64_eq ha.2]

/-- Extract equality of `addrModeDataVals s addr` when `abs.isAddrPub addr = true`. -/
theorem addrModeDataVals_eq {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {addr : AddrMode} (ha : abs.isAddrPub addr = true) :
    addrModeDataVals s₁ addr = addrModeDataVals s₂ addr := by
  cases addr with
  | Offset base _ | UnscaledOffset base _ | PreIndex base _ | PostIndex base _ =>
    simp only [addrModeDataVals, AbsState.isAddrPub] at ha ⊢
    rw [h.readReg64_eq ha]
  | RegOffset base idx _ _ =>
    simp only [AbsState.isAddrPub, Bool.and_eq_true] at ha
    simp only [addrModeDataVals]
    rw [h.readReg64_eq ha.1, h.readReg64_eq ha.2]

/-! ### Frame / Update Preservation Lemmas -/

private theorem readReg64_writeReg64_eq (s : State) (r : Reg) (v : BitVec 64)
    (idx : BitVec 5) (hidx : idx.toNat < 31) :
    (s.writeReg64 r v).readReg64 (.gpr idx) =
      match r with
      | .gpr ridx => if idx = ridx then v else s.readReg64 (.gpr idx)
      | _ => s.readReg64 (.gpr idx) := by
  have hne31 : (idx == 31#5) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq; subst heq; simp at hidx
  cases r with
  | xzr => simp [CpuState.writeReg64]
  | sp => simp [CpuState.writeReg64, CpuState.readReg64, hne31]
  | gpr ridx =>
    by_cases hr31 : ridx == 31#5
    · have hrEq : ridx = 31#5 := beq_iff_eq.mp hr31
      subst hrEq
      have hne : idx ≠ 31#5 := by intro heq; subst heq; simp at hidx
      simp [CpuState.writeReg64, CpuState.readReg64, hne, hne31]
    · simp [CpuState.writeReg64, CpuState.readReg64, hr31, hne31, RegFile.read, RegFile.write]

private theorem sp_writeReg64_eq (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).sp = match r with | .sp => v | _ => s.sp := by
  cases r with
  | xzr => rfl
  | sp => rfl
  | gpr ridx =>
    by_cases h : ridx == 31#5 <;> simp [CpuState.writeReg64, h]

/-- Preserve `LowEqv` across `writeReg64 r v₁` / `writeReg64 r v₂` (updating `abs.setReg r isPub`). -/
theorem writeReg64_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (r : Reg) (isPub : Bool) (v₁ v₂ : BitVec 64)
    (hv : isPub = true → v₁ = v₂) :
    LowEqv lr₁ lr₂ (abs.setReg r isPub) (s₁.writeReg64 r v₁) (s₂.writeReg64 r v₂) := by
  cases r with
  | xzr => simpa [AbsState.setReg, CpuState.writeReg64] using h
  | sp =>
    refine
      { run₁ := h.run₁, run₂ := h.run₂, pc_eq := h.pc_eq, dit_eq := h.dit_eq,
        dit_known := h.dit_known, tpidr_eq := h.tpidr_eq, excl_eq := h.excl_eq,
        fpcr_eq := h.fpcr_eq, fpsr_eq := h.fpsr_eq, cpu_eq := h.cpu_eq,
        va₁ := h.va₁, va₂ := h.va₂,
        sp_eq := fun hp => hv hp,
        nzcv_eq := h.nzcv_eq,
        lr_orig := fun hlr => by
          simpa [CpuState.writeReg64, CpuState.readReg64] using h.lr_orig hlr,
        gpr_eq := fun idx hi hb => by
          rw [readReg64_writeReg64_eq s₁ .sp v₁ idx hi, readReg64_writeReg64_eq s₂ .sp v₂ idx hi]
          exact h.gpr_eq idx hi hb,
        vreg_eq := h.vreg_eq }
  | gpr ridx =>
    by_cases hr : ridx.toNat < 31
    · have hr31 : (ridx == 31#5) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; subst heq; simp at hr
      refine
        { run₁ := by simp [CpuState.writeReg64, hr31, h.run₁],
          run₂ := by simp [CpuState.writeReg64, hr31, h.run₂],
          pc_eq := by simp [CpuState.writeReg64, hr31, h.pc_eq],
          dit_eq := by simp [CpuState.writeReg64, hr31, h.dit_eq],
          dit_known := fun b hb => by
            simp only [AbsState.setReg, hr, ↓reduceIte] at hb
            simpa [CpuState.writeReg64, hr31] using h.dit_known b hb,
          tpidr_eq := by simp [CpuState.writeReg64, hr31, h.tpidr_eq],
          excl_eq := by simp [CpuState.writeReg64, hr31, h.excl_eq],
          fpcr_eq := by simp [CpuState.writeReg64, hr31, h.fpcr_eq],
          fpsr_eq := by simp [CpuState.writeReg64, hr31, h.fpsr_eq],
          cpu_eq := by simp [CpuState.writeReg64, hr31, h.cpu_eq],
          va₁ := by simp [CpuState.writeReg64, hr31, h.va₁],
          va₂ := by simp [CpuState.writeReg64, hr31, h.va₂],
          sp_eq := fun hp => by
            simp only [AbsState.setReg, hr, ↓reduceIte] at hp
            rw [sp_writeReg64_eq, sp_writeReg64_eq]; exact h.sp_eq hp,
          nzcv_eq := fun hp => by
            simp only [AbsState.setReg, hr, ↓reduceIte] at hp
            simpa [CpuState.writeReg64, hr31] using h.nzcv_eq hp,
          lr_orig := fun hlr => by
            simp only [AbsState.setReg, hr, ↓reduceIte] at hlr
            by_cases h30 : ridx == 30#5
            · simp [h30] at hlr
            · simp only [h30, Bool.false_eq_true, ↓reduceIte] at hlr
              have hne : (30#5 : BitVec 5) ≠ ridx := fun heq => h30 (beq_iff_eq.mpr heq.symm)
              rw [readReg64_writeReg64_eq s₁ (.gpr ridx) v₁ 30#5 (by decide),
                  readReg64_writeReg64_eq s₂ (.gpr ridx) v₂ 30#5 (by decide)]
              simpa [hne] using h.lr_orig hlr,
          gpr_eq := fun idx hi hb => by
            simp only [AbsState.setReg, hr, ↓reduceIte] at hb
            rw [readReg64_writeReg64_eq s₁ (.gpr ridx) v₁ idx hi,
                readReg64_writeReg64_eq s₂ (.gpr ridx) v₂ idx hi]
            cases isPub with
            | true =>
              simp only [↓reduceIte] at hb
              rw [gprMask_or_getLsbD _ ridx idx hr hi, Bool.or_eq_true, decide_eq_true_eq] at hb
              by_cases heq : idx = ridx
              · simp [heq, hv rfl]
              · simp only [heq, ↓reduceIte]
                exact h.gpr_eq idx hi (hb.resolve_right heq)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hb
              rw [gprMask_and_not_getLsbD _ ridx idx hr hi, Bool.and_eq_true,
                Bool.not_eq_true', decide_eq_false_iff_not] at hb
              simp only [hb.2, ↓reduceIte]
              exact h.gpr_eq idx hi hb.1,
          vreg_eq := fun idx hb => by
            simp only [AbsState.setReg, hr, ↓reduceIte] at hb
            simpa [CpuState.writeReg64, hr31, CpuState.readVReg128] using h.vreg_eq idx hb }
    · have hr31 : ridx = 31#5 := by
        apply BitVec.eq_of_toNat_eq
        have hlt := ridx.isLt
        have h31n : (31#5 : BitVec 5).toNat = 31 := rfl
        omega
      subst hr31
      simpa [AbsState.setReg, CpuState.writeReg64] using h

/-- Preserve `LowEqv` across `writeReg w r v₁` / `writeReg w r v₂`. -/
theorem writeReg_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (w : RegWidth) (r : Reg) (isPub : Bool) (v₁ v₂ : BitVec 64)
    (hv : isPub = true → v₁ = v₂) :
    LowEqv lr₁ lr₂ (abs.setReg r isPub) (s₁.writeReg w r v₁) (s₂.writeReg w r v₂) := by
  cases w with
  | W32 =>
    simpa [CpuState.writeReg, CpuState.writeReg32] using
      h.writeReg64_both r isPub ((v₁.truncate 32).zeroExtend 64) ((v₂.truncate 32).zeroExtend 64)
        (fun hp => by rw [hv hp])
  | W64 =>
    exact h.writeReg64_both r isPub v₁ v₂ hv

/-- Preserve `LowEqv` across `writeVReg128 v val₁` / `writeVReg128 v val₂`. -/
theorem writeVReg128_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (v : VReg) (isPub : Bool) (val₁ val₂ : BitVec 128)
    (hv : isPub = true → val₁ = val₂) :
    LowEqv lr₁ lr₂ (abs.setVreg v isPub) (s₁.writeVReg128 v val₁) (s₂.writeVReg128 v val₂) := by
  refine
    { run₁ := h.run₁, run₂ := h.run₂, pc_eq := h.pc_eq, dit_eq := h.dit_eq,
      dit_known := h.dit_known, tpidr_eq := h.tpidr_eq, excl_eq := h.excl_eq,
      fpcr_eq := h.fpcr_eq, fpsr_eq := h.fpsr_eq, cpu_eq := h.cpu_eq,
      va₁ := h.va₁, va₂ := h.va₂, sp_eq := h.sp_eq, nzcv_eq := h.nzcv_eq,
      lr_orig := h.lr_orig, gpr_eq := h.gpr_eq,
      vreg_eq := fun idx hb => by
        simp only [AbsState.setVreg, CpuState.writeVReg128, CpuState.readVReg128,
          VRegFile.read, VRegFile.write] at hb ⊢
        cases isPub with
        | true =>
          simp only [↓reduceIte] at hb
          rw [vregMask_or_getLsbD _ v idx, Bool.or_eq_true, decide_eq_true_eq] at hb
          by_cases heq : idx = v
          · simp [heq, hv rfl]
          · simp only [heq, ↓reduceIte]
            exact h.vreg_eq idx (hb.resolve_right heq)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          rw [vregMask_and_not_getLsbD _ v idx, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hb
          simp only [hb.2, ↓reduceIte]
          exact h.vreg_eq idx hb.1 }

/-- Preserve `LowEqv` across `setPState ps₁` / `setPState ps₂`. -/
theorem setPState_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (isPub : Bool) (ps₁ ps₂ : PState)
    (hps : isPub = true → ps₁ = ps₂) :
    LowEqv lr₁ lr₂ (abs.setNzcv isPub) (s₁.setPState ps₁) (s₂.setPState ps₂) :=
  { run₁ := h.run₁, run₂ := h.run₂, pc_eq := h.pc_eq, dit_eq := h.dit_eq,
    dit_known := h.dit_known, tpidr_eq := h.tpidr_eq, excl_eq := h.excl_eq,
    fpcr_eq := h.fpcr_eq, fpsr_eq := h.fpsr_eq, cpu_eq := h.cpu_eq,
    va₁ := h.va₁, va₂ := h.va₂, sp_eq := h.sp_eq,
    nzcv_eq := fun hp => hps hp,
    lr_orig := h.lr_orig, gpr_eq := h.gpr_eq, vreg_eq := h.vreg_eq }

/-- Preserve `LowEqv` across `setDit d` on both states. -/
theorem setDit_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (d : Bool) :
    LowEqv lr₁ lr₂ (abs.setDit (some d)) (s₁.setDit d) (s₂.setDit d) :=
  { run₁ := h.run₁, run₂ := h.run₂, pc_eq := h.pc_eq, dit_eq := rfl,
    dit_known := fun b hb => by simp only [AbsState.setDit, Option.some.injEq] at hb; exact hb,
    tpidr_eq := h.tpidr_eq, excl_eq := h.excl_eq,
    fpcr_eq := h.fpcr_eq, fpsr_eq := h.fpsr_eq, cpu_eq := h.cpu_eq,
    va₁ := h.va₁, va₂ := h.va₂,
    sp_eq := h.sp_eq, nzcv_eq := h.nzcv_eq, lr_orig := h.lr_orig,
    gpr_eq := h.gpr_eq, vreg_eq := h.vreg_eq }

/-- Preserve `LowEqv` across `setPC` to the same target address. -/
theorem setPC_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (pc' : BitVec 64) :
    LowEqv lr₁ lr₂ abs (s₁.setPC pc') (s₂.setPC pc') :=
  { run₁ := h.run₁, run₂ := h.run₂, pc_eq := rfl, dit_eq := h.dit_eq,
    dit_known := h.dit_known, tpidr_eq := h.tpidr_eq, excl_eq := h.excl_eq,
    fpcr_eq := h.fpcr_eq, fpsr_eq := h.fpsr_eq, cpu_eq := h.cpu_eq,
    va₁ := h.va₁, va₂ := h.va₂, sp_eq := h.sp_eq, nzcv_eq := h.nzcv_eq,
    lr_orig := h.lr_orig, gpr_eq := h.gpr_eq, vreg_eq := h.vreg_eq }

/-- Preserve `LowEqv` across `advancePC`. -/
theorem advancePC_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) :
    LowEqv lr₁ lr₂ abs s₁.advancePC s₂.advancePC := by
  have h' := h.setPC_both (s₂.pc + 4#64)
  simpa [CpuState.advancePC, CpuState.setPC, h.pc_eq] using h'

/-- Preserve `LowEqv` across `setMem m₁` / `setMem m₂` when both memories preserve `UserVaMapped`. -/
theorem setMem_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {m₁ m₂ : Memory}
    (hva₁ : UserVaMapped m₁) (hva₂ : UserVaMapped m₂) :
    LowEqv lr₁ lr₂ abs (s₁.setMem m₁) (s₂.setMem m₂) :=
  { run₁ := h.run₁, run₂ := h.run₂, pc_eq := h.pc_eq, dit_eq := h.dit_eq,
    dit_known := h.dit_known, tpidr_eq := h.tpidr_eq, excl_eq := h.excl_eq,
    fpcr_eq := h.fpcr_eq, fpsr_eq := h.fpsr_eq, cpu_eq := h.cpu_eq,
    va₁ := hva₁, va₂ := hva₂, sp_eq := h.sp_eq, nzcv_eq := h.nzcv_eq,
    lr_orig := h.lr_orig, gpr_eq := h.gpr_eq, vreg_eq := h.vreg_eq }

/-- Preserve `LowEqv` across `storeMem m₁` / `storeMem m₂` when both memories preserve `UserVaMapped`. -/
theorem storeMem_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {m₁ m₂ : Memory}
    (hva₁ : UserVaMapped m₁) (hva₂ : UserVaMapped m₂) :
    LowEqv lr₁ lr₂ abs (s₁.storeMem m₁) (s₂.storeMem m₂) :=
  { run₁ := h.run₁, run₂ := h.run₂, pc_eq := h.pc_eq, dit_eq := h.dit_eq,
    dit_known := h.dit_known, tpidr_eq := h.tpidr_eq, excl_eq := h.excl_eq,
    fpcr_eq := h.fpcr_eq, fpsr_eq := h.fpsr_eq, cpu_eq := h.cpu_eq,
    va₁ := hva₁, va₂ := hva₂, sp_eq := h.sp_eq, nzcv_eq := h.nzcv_eq,
    lr_orig := h.lr_orig, gpr_eq := h.gpr_eq, vreg_eq := h.vreg_eq }

/-- Preserve `LowEqv` across `clearExclMon` on both states. -/
theorem clearExclMon_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) :
    LowEqv lr₁ lr₂ abs s₁.clearExclMon s₂.clearExclMon :=
  { run₁ := h.run₁, run₂ := h.run₂, pc_eq := h.pc_eq, dit_eq := h.dit_eq,
    dit_known := h.dit_known, tpidr_eq := h.tpidr_eq, excl_eq := h.excl_eq,
    fpcr_eq := h.fpcr_eq, fpsr_eq := h.fpsr_eq, cpu_eq := h.cpu_eq,
    va₁ := h.va₁, va₂ := h.va₂, sp_eq := h.sp_eq, nzcv_eq := h.nzcv_eq,
    lr_orig := h.lr_orig, gpr_eq := h.gpr_eq, vreg_eq := h.vreg_eq }

/-- Preserve `LowEqv` across `orFpsr f₁` / `orFpsr f₂` when the accumulated flags agree. -/
theorem orFpsr_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (f₁ f₂ : BitVec 32) (hf : f₁ = f₂) :
    LowEqv lr₁ lr₂ abs (s₁.orFpsr f₁) (s₂.orFpsr f₂) :=
  { run₁ := h.run₁, run₂ := h.run₂, pc_eq := h.pc_eq, dit_eq := h.dit_eq,
    dit_known := h.dit_known, tpidr_eq := h.tpidr_eq, excl_eq := h.excl_eq,
    fpcr_eq := h.fpcr_eq, fpsr_eq := by simp only [CpuState.orFpsr, h.fpsr_eq, hf],
    cpu_eq := h.cpu_eq,
    va₁ := h.va₁, va₂ := h.va₂, sp_eq := h.sp_eq, nzcv_eq := h.nzcv_eq,
    lr_orig := h.lr_orig, gpr_eq := h.gpr_eq, vreg_eq := h.vreg_eq }

/-- Preserve `LowEqv` across `applyAddrWb` writeback when `abs.isAddrPub addr = true`. -/
theorem applyAddrWb_both {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {addr : AddrMode} (ha : abs.isAddrPub addr = true) :
    let wb₁ := (evalAddrMode s₁ addr).2
    let wb₂ := (evalAddrMode s₂ addr).2
    LowEqv lr₁ lr₂ (abs.applyAddrWb addr)
      (match wb₁ with | some (base, newBase) => s₁.writeReg64 base newBase | none => s₁)
      (match wb₂ with | some (base, newBase) => s₂.writeReg64 base newBase | none => s₂) := by
  have hwb := h.evalAddrMode_eq ha
  cases addr with
  | Offset _ _ => exact h
  | UnscaledOffset _ _ => exact h
  | RegOffset _ _ _ _ => exact h
  | PreIndex base off =>
    simp only [evalAddrMode, AbsState.applyAddrWb]
    exact h.writeReg64_both base true (s₁.readReg64 base + off) (s₂.readReg64 base + off)
      (fun _ => by rw [h.readReg64_eq ha])
  | PostIndex base off =>
    simp only [evalAddrMode, AbsState.applyAddrWb]
    exact h.writeReg64_both base true (s₁.readReg64 base + off) (s₂.readReg64 base + off)
      (fun _ => by rw [h.readReg64_eq ha])

end LowEqv

end ProofLib.Arm64.CT

end
