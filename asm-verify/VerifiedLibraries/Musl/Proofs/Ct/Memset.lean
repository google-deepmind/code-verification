/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.MemsetSmall
import VerifiedLibraries.Musl.Proofs.Ct.Step

/-!
# Position-Independent Full Constant-Time Proof for Musl `memset` (`0 ≤ n ≤ 2 ^ 24`)

Strict-`FEAT_DIT` constant-time proof over `ctCodeCtx base memsetWords` (65 words = 260 B)
for arbitrary 4-byte-aligned `base : BitVec 64`, arbitrary fill byte `rb.x1`, arbitrary alignment
of `dstPtr`, and `0 ≤ n ≤ 2 ^ 24`:
- `n ≤ 96`: delegates to `memsetSmall_fullCtx_reachesEff_ct` (`MemsetSmall.lean`);
- `n > 96` with `isZero && decide (n ≥ 160)`: `DC ZVA` path (`memsetZero_ge160_to_ret_reachesEff_ct`
  stopping pre-`ret` at `base + 0xd8#64`, plus `ret x30` at word 54);
- `n > 96` otherwise (`isZero = false ∨ n < 160`): 64-byte `STP Q0, Q0` loop path;
- Exported corollaries: `memset_reachesEff_ct`, `memsetZero_reachesEff_ct`,
  `memset_any_reachesEff_ct`, `memsetZero_ct_ok`, and `memset_ct_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open Arm64 Arm64.Process AtomSep AtomSep.Effects AtomSep.ABI.V2

private theorem base_add_4_0 (base : BitVec 64) : base + BitVec.ofNat 64 (4 * 0) = base := by
  simp

private theorem bv_eq_and_not63 {a : BitVec 64} (h : a &&& 63#64 = 0#64) :
    a = a &&& ~~~63#64 := by
  bv_solve

private theorem bv_add_sub_cancel (a b : BitVec 64) : (a + b) - a = b := by
  bv_solve

private theorem bv_neg_add_sub64 (a c : BitVec 64) : a + (-c) = a - c := by
  rw [BitVec.sub_eq_add_neg]

private theorem bv_add_two_const (a b c : BitVec 64) : (a + b) + c = a + (b + c) :=
  BitVec.add_assoc a b c

private theorem bv_sub_add_const (a b c : BitVec 64) : (a - b) + c = a - (b - c) := by
  bv_solve

private theorem bv_add_sub_assoc (a b c : BitVec 64) : (a + b) - c = a + (b - c) := by
  bv_solve

private theorem bv_end_sub (dstPtr : BitVec 64) (n k : Nat) (hk : k ≤ n) (hn : n < 2 ^ 64) :
    (dstPtr + BitVec.ofNat 64 n) - BitVec.ofNat 64 k = dstPtr + BitVec.ofNat 64 (n - k) := by
  have hsub : BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le
      (by simp [BitVec.le_def, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega)]
    simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n - k < 2 ^ 64)]
  rw [← hsub, bv_add_sub_assoc]

private theorem bv_and_align16_props (a : BitVec 64) :
    (a &&& 0xfffffffffffffff0#64).toNat = a.toNat - a.toNat % 16 ∧
    (a &&& 0xfffffffffffffff0#64) + BitVec.ofNat 64 (a.toNat % 16) = a := by
  have hsub : (a &&& 0xfffffffffffffff0#64) = a - (a &&& 15#64) := by bv_solve
  have hsum : (a &&& 0xfffffffffffffff0#64) + (a &&& 15#64) = a := by bv_solve
  have hle : (a &&& 15#64) ≤ a := by bv_solve
  have hrem : (a &&& 15#64).toNat = a.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hm : a.toNat % 16 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hrem_bv : (a &&& 15#64) = BitVec.ofNat 64 (a.toNat % 16) := by
    apply BitVec.eq_of_toNat_eq; rw [hrem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  have hto : (a &&& 0xfffffffffffffff0#64).toNat = a.toNat - a.toNat % 16 := by
    rw [hsub, BitVec.toNat_sub_of_le hle, hrem]
  exact ⟨hto, by rwa [← hrem_bv]⟩

private theorem bv_and_align64_props (a : BitVec 64) :
    ((a &&& 0xfffffffffffffff0#64) &&& 0xffffffffffffffc0#64).toNat = a.toNat - a.toNat % 64 ∧
    ((a &&& 0xfffffffffffffff0#64) &&& 0xffffffffffffffc0#64) + BitVec.ofNat 64 (a.toNat % 64) = a := by
  have hsub : ((a &&& 0xfffffffffffffff0#64) &&& 0xffffffffffffffc0#64) = a - (a &&& 63#64) := by bv_solve
  have hsum : ((a &&& 0xfffffffffffffff0#64) &&& 0xffffffffffffffc0#64) + (a &&& 63#64) = a := by bv_solve
  have hle : (a &&& 63#64) ≤ a := by bv_solve
  have hrem : (a &&& 63#64).toNat = a.toNat % 64 := by
    rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hm : a.toNat % 64 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hrem_bv : (a &&& 63#64) = BitVec.ofNat 64 (a.toNat % 64) := by
    apply BitVec.eq_of_toNat_eq; rw [hrem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  have hto : ((a &&& 0xfffffffffffffff0#64) &&& 0xffffffffffffffc0#64).toNat = a.toNat - a.toNat % 64 := by
    rw [hsub, BitVec.toNat_sub_of_le hle, hrem]
  exact ⟨hto, by rwa [← hrem_bv]⟩

private theorem subPState_zero32_z (x : BitVec 32) :
    (subPState x 0#32).z = decide (x = 0#32) := by
  simp only [subPState, AddWithCarry]; bv_solve

private theorem frame_any {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc base dstPtr : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    {rb rb' : MachineRegs} {ct0 ct1 : List Effect}
    (h : ReachesEffAt onExit pc
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      nextPc
      (ctCodeCtx base ws ∗ ctTraceOwn ct1 ∗ regsOwn rb')) :
    ReachesEffAt onExit pc
      (ctCodeCtx base ws ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      nextPc
      (ctCodeCtx base ws ∗ ctTraceOwn ct1 ∗ regsOwn rb' ∗ ptsToAny dstPtr n) :=
  (h.frame (ptsToAny dstPtr n)).conseq (by sep_perm) (by sep_perm)

private theorem post_pack {base dstPtr : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    {P : MachineRegs → Prop} {rb' : MachineRegs} {ct : List Effect}
    (hp : P rb') :
    (ctCodeCtx base ws ∗ ctTraceOwn ct ∗ regsOwn rb' ∗ ptsToAny dstPtr n) ⊢
      (ctCodeCtx base ws ∗ ctTraceOwn ct ∗ (∃ₛ r, ⌜P r⌝ ∗ regsOwn r) ∗ ptsToAny dstPtr n) :=
  sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
      (sepExists_intro (Φ := fun r => ⌜P r⌝ ∗ regsOwn r) rb'))))

private theorem frame_zva {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc base : BitVec 64} {ws : List (BitVec 32)} {g : AsmCore.CacheLineSize}
    {R1 R2 : SepProp}
    (h : ReachesEffAt onExit pc (ctCodeCtx base ws ∗ R1) nextPc (ctCodeCtx base ws ∗ R2)) :
    ReachesEffAt onExit pc
      (ctCodeCtx base ws ∗ zvaGranuleOwn g ∗ R1)
      nextPc
      (ctCodeCtx base ws ∗ zvaGranuleOwn g ∗ R2) :=
  (h.frame (zvaGranuleOwn g)).conseq (by sep_perm) (by sep_perm)

private theorem post_pack_zva {base dstPtr : BitVec 64} {ws : List (BitVec 32)}
    {g : AsmCore.CacheLineSize} {n : Nat}
    {P : MachineRegs → Prop} {rb' : MachineRegs} {ct : List Effect}
    (hp : P rb') :
    (ctCodeCtx base ws ∗ zvaGranuleOwn g ∗ ctTraceOwn ct ∗ regsOwn rb' ∗ ptsToAny dstPtr n) ⊢
      (ctCodeCtx base ws ∗ zvaGranuleOwn g ∗ ctTraceOwn ct ∗ (∃ₛ r, ⌜P r⌝ ∗ regsOwn r) ∗ ptsToAny dstPtr n) :=
  sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
      (sepExists_intro (Φ := fun r => ⌜P r⌝ ∗ regsOwn r) rb')))))

private theorem bind_exists_reg_zva {onExit : ProcessOutcome → List Effect → Prop}
    {pc mid endPc base : BitVec 64} {ws : List (BitVec 32)} {g : AsmCore.CacheLineSize}
    {P Q H : SepProp} {tr : List Effect} {Pred : MachineRegs → Prop}
    (h1 : ReachesEffAt onExit pc P mid
      (ctCodeCtx base ws ∗ zvaGranuleOwn g ∗ ctTraceOwn tr ∗ (∃ₛ rb', ⌜Pred rb'⌝ ∗ regsOwn rb') ∗ H))
    (h2 : ∀ rb', Pred rb' →
      ReachesEffAt onExit mid
        (ctCodeCtx base ws ∗ zvaGranuleOwn g ∗ ctTraceOwn tr ∗ regsOwn rb' ∗ H) endPc Q) :
    ReachesEffAt onExit pc P endPc Q := by
  refine h1.bind ?_
  refine ReachesEffAt.conseq (P := ∃ₛ rb', ⌜Pred rb'⌝ ∗
      (ctCodeCtx base ws ∗ zvaGranuleOwn g ∗ ctTraceOwn tr ∗ regsOwn rb' ∗ H)) ?_ ?_ Entails.rfl
  · rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
    refine sepExists_elim fun rb' => ?_
    exact Entails.trans (by sep_perm)
      (sepExists_intro (Φ := fun r => ⌜Pred r⌝ ∗
        (ctCodeCtx base ws ∗ zvaGranuleOwn g ∗ ctTraceOwn tr ∗ regsOwn r ∗ H)) rb')
  · exact ReachesEffAt.exists_left fun rb' => ReachesEffAt.pure_left fun hp => h2 rb' hp

/-- Exact secret-independent CT trace of musl `memset(dstPtr, 0, n)` for `n ≥ 160` on hardware
    with 128-byte `DC ZVA` granule (`DCZID_EL0 = 5`, branching at idx 41 to the `STP Q0, Q0` loop
    at `0xdc` and returning at `0x100`). -/
@[expose] public def memsetZeroGe160B128Delta (base dstPtr : BitVec 64) (n : Nat) : List Effect :=
  let endPtr := dstPtr + BitVec.ofNat 64 n
  let a16 := dstPtr &&& 0xfffffffffffffff0#64
  let rem0 := (endPtr - a16).toNat - 80
  let iters := (rem0 + 63) / 64
  [Effect.pc base,
   Effect.pc (base + 4#64),
   Effect.pc (base + 8#64),
   Effect.pc (base + 12#64), Effect.branch true,
   Effect.pc (base + 0x80#64),
   Effect.pc (base + 0x84#64),
   Effect.pc (base + 0x88#64), Effect.memWrite dstPtr 16,
   Effect.pc (base + 0x8c#64),
   Effect.pc (base + 0x90#64),
   Effect.pc (base + 0x94#64), Effect.branch false,
   Effect.pc (base + 0x98#64), Effect.nonDit [5#64],
   Effect.pc (base + 0x9c#64),
   Effect.pc (base + 0xa0#64),
   Effect.pc (base + 0xa4#64), Effect.branch true,
   Effect.pc (base + 0xdc#64),
   Effect.pc (base + 0xe0#64),
   Effect.pc (base + 0xe4#64)] ++
  memsetStpLoopDelta base (a16 - 0x10#64) iters ++
  [Effect.pc (base + 0xf8#64), Effect.memWrite (endPtr - 0x40#64) 16, Effect.memWrite (endPtr - 0x30#64) 16,
   Effect.pc (base + 0xfc#64), Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16,
   Effect.pc (base + 0x100#64)]

/-- Exact secret-independent CT trace of musl `memset(dstPtr, c, n)` parameterized by the hardware
    `DC ZVA` block granule `g : AsmCore.CacheLineSize` (`.b64` uses the `DC ZVA` loop when
    `isZero ∧ n ≥ 160`; `.b128` reads `DCZID_EL0 = 5` and falls back to the `STP Q0, Q0` loop). -/
@[expose] public def memsetCtDeltaAt :
    AsmCore.CacheLineSize → BitVec 64 → BitVec 64 → Bool → Nat → List Effect
  | .b64, base, dstPtr, isZero, n => memsetCtDelta base dstPtr isZero n
  | .b128, base, dstPtr, isZero, n =>
    if n > 96 ∧ (isZero && decide (n ≥ 160)) = true then
      memsetZeroGe160B128Delta base dstPtr n
    else
      memsetCtDelta base dstPtr isZero n

/-- Exact secret-independent CT trace of musl `memset(dstPtr, 0, n)` parameterized by `g`. -/
public abbrev memsetZeroCtDeltaAt (g : AsmCore.CacheLineSize) (base dstPtr : BitVec 64)
    (n : Nat) : List Effect :=
  memsetCtDeltaAt g base dstPtr true n

private theorem memset_zva_loop_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) :
    ∀ (iters rem off : Nat) (curAddr : BitVec 64) (rb : MachineRegs) (ct0 : List Effect),
      0 < iters → 0 < rem → rem ≤ 2 ^ 25 → iters = (rem + 63) / 64 →
      curAddr.toNat % 64 = 0 →
      curAddr + 0x40#64 = dstPtr + BitVec.ofNat 64 off →
      off + 64 + (if rem > 64 then ((rem - 1) / 64) * 64 else 0) ≤ n →
      rb.x2 = BitVec.ofNat 64 rem →
      rb.x3 = curAddr →
      ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 48))
        (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 52))
        (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗
          ctTraceOwn (ct0 ++ memsetZvaLoopDelta base curAddr iters) ∗
          (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.x0 = rb.x0 ∧ rb'.x4 = rb.x4 ∧
            rb'.simd = rb.simd⌝ ∗ regsOwn rb') ∗
          ptsToAny dstPtr n) := by
  intro iters
  induction iters with
  | zero => intro _ _ _ _ _ hpos; omega
  | succ k ih =>
    intro rem off curAddr rb ct0 _ hremPos hremBnd hiters hcurAl hcurOff hoffBnd hx2 hx3
    have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
    have hn64 : n ≤ 2 ^ 64 := by omega
    let nextAddr := curAddr + 0x40#64
    have hnextAl : nextAddr.toNat % 64 = 0 := by
      have h1 : nextAddr.toNat = (curAddr.toNat + 64) % 2 ^ 64 := by
        dsimp only [nextAddr]; rw [BitVec.toNat_add]; rfl
      have hpow : 64 ∣ 2 ^ 64 := ⟨2 ^ 58, by decide⟩
      rw [h1, Nat.mod_mod_of_dvd _ hpow]; omega
    -- idx 48: add x3, x3, #0x40
    let rb49 : MachineRegs := { rb with x3 := nextAddr }
    have hs48 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 48))
        (ctCodeCtx base memsetWords ∗ ctTraceOwn ct0 ∗ regsOwn rb)
        (base + BitVec.ofNat 64 (4 * 49))
        (ctCodeCtx base memsetWords ∗
          ctTraceOwn (ct0 ++ [Effect.pc (base + 0xc0#64)]) ∗ regsOwn rb49) := by
      refine step_pure_ct_w (ws := memsetWords) (idx := 48)
        (inst := .addSubImm .W64 .ADD .x3 .x3 0x40#12 false)
        hbase hlen (by decide) (by decide)
        (by ct_eval; simp [hx3, nextAddr, rb49, BitVec.add_assoc]) (by decide) (by decide)
    -- idx 49: dc zva, x3
    have hnextMask : nextAddr = rb49.readReg64 .x3 &&& ~~~63#64 := by
      change nextAddr = nextAddr &&& ~~~63#64
      have h1 : (nextAddr &&& 63#64).toNat = nextAddr.toNat % 64 := by
        rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
      have h0 : nextAddr &&& 63#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [h1, hnextAl]; rfl
      exact bv_eq_and_not63 h0
    have hs49 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 49))
        (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗
          ctTraceOwn (ct0 ++ [Effect.pc (base + 0xc0#64)]) ∗
          regsOwn rb49 ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 50))
        (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗
          ctTraceOwn ((ct0 ++ [Effect.pc (base + 0xc0#64)]) ++
            [Effect.pc (base + 0xc4#64), Effect.memWrite nextAddr 64, Effect.nonDit [nextAddr]]) ∗
          regsOwn rb49 ∗ ptsToAny dstPtr n) := by
      exact step_dcZva_anySlice_ct_w (ws := memsetWords) (idx := 49)
        (bufBase := dstPtr) (off := off) (totalLen := n) (rt := .x3) (g := .b64) (ea := nextAddr)
        hbase hlen (by decide) (by decide) hnextMask hcurOff (by change off + 64 ≤ n; omega) hn64
    -- idx 50: subs x2, x2, #0x40
    let ct49 := (ct0 ++ [Effect.pc (base + 0xc0#64)]) ++
      [Effect.pc (base + 0xc4#64), Effect.memWrite nextAddr 64, Effect.nonDit [nextAddr]]
    let ps50 := subPState (BitVec.ofNat 64 rem) 0x40#64
    let rb51 : MachineRegs := { rb49 with x2 := BitVec.ofNat 64 rem - 0x40#64, pstate := ps50 }
    have hs50 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 50))
        (ctCodeCtx base memsetWords ∗ ctTraceOwn ct49 ∗ regsOwn rb49)
        (base + BitVec.ofNat 64 (4 * 51))
        (ctCodeCtx base memsetWords ∗
          ctTraceOwn (ct49 ++ [Effect.pc (base + 0xc8#64)]) ∗ regsOwn rb51) := by
      refine step_pure_ct_w (ws := memsetWords) (idx := 50)
        (inst := .addSubImm .W64 .SUBS .x2 .x2 0x40#12 false)
        hbase hlen (by decide) (by decide)
        (by ct_eval; simp [rb49, hx2, ps50, rb51, BitVec.add_assoc]) (by decide) (by decide)
    -- idx 51: b.hi (idx 48, taken iff rem > 64, i.e., k ≠ 0)
    have hhi_iff : ConditionHolds .HI ps50 = decide (k ≠ 0) := by
      dsimp only [ps50]
      have h64 : (0x40#64 : BitVec 64).toNat = 64 := rfl
      rw [condHolds_hi_sub64, h64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
      cases k with
      | zero => simp [show ¬(64 < rem) by omega]
      | succ m => simp [show 64 < rem by omega]
    cases k with
    | zero =>
      have hs51 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 51))
          (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct49 ++ [Effect.pc (base + 0xc8#64)]) ∗ regsOwn rb51)
          (base + BitVec.ofNat 64 (4 * 52))
          (ctCodeCtx base memsetWords ∗
            ctTraceOwn ((ct49 ++ [Effect.pc (base + 0xc8#64)]) ++
              [Effect.pc (base + 0xcc#64), Effect.branch false]) ∗ regsOwn rb51) := by
        refine step_condBr_ct_w (ws := memsetWords) (idx := 51) (taken := false)
          (inst := .bCond .HI 0xfffffffffffffff4#64) hbase hlen (by decide) (by decide)
          (by simp [evalPureInstr?, rb51, hhi_iff, BitVec.add_assoc])
          (by simp [condBrTaken?, rb51, hhi_iff])
      have htrEq :
          ((ct49 ++ [Effect.pc (base + 0xc8#64)]) ++ [Effect.pc (base + 0xcc#64), Effect.branch false]) =
          ct0 ++ memsetZvaLoopDelta base curAddr 1 := by
        dsimp only [ct49, memsetZvaLoopDelta, nextAddr]; simp [List.append_assoc]
      have hstep := (frame_zva (frame_any hs48)).bind (hs49.bind (frame_zva (frame_any (hs50.bind hs51))))
      rw [htrEq] at hstep
      have hm : GprMaskEq 0xfff80000#32 rb rb51 :=
        gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact hstep.conseq Entails.rfl (post_pack_zva ⟨hm, rfl, rfl, rfl⟩)
    | succ m =>
      have hgt64 : rem > 64 := by omega
      have hs51 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 51))
          (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct49 ++ [Effect.pc (base + 0xc8#64)]) ∗ regsOwn rb51)
          (base + BitVec.ofNat 64 (4 * 48))
          (ctCodeCtx base memsetWords ∗
            ctTraceOwn ((ct49 ++ [Effect.pc (base + 0xc8#64)]) ++
              [Effect.pc (base + 0xcc#64), Effect.branch true]) ∗ regsOwn rb51) := by
        refine step_condBr_ct_w (ws := memsetWords) (idx := 51) (taken := true)
          (inst := .bCond .HI 0xfffffffffffffff4#64) hbase hlen (by decide) (by decide)
          (by simp [evalPureInstr?, rb51, hhi_iff, BitVec.add_assoc])
          (by simp [condBrTaken?, rb51, hhi_iff])
      have hremSub : BitVec.ofNat 64 rem - 0x40#64 = BitVec.ofNat 64 (rem - 64) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le
          (by simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]; omega)]
        simp [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rem - 64 < 2 ^ 64)]
      have hnextOff : nextAddr + 0x40#64 = dstPtr + BitVec.ofNat 64 (off + 64) := by
        dsimp only [nextAddr]; rw [hcurOff, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hnextBnd :
          (off + 64) + 64 + (if rem - 64 > 64 then ((rem - 64 - 1) / 64) * 64 else 0) ≤ n := by
        split <;> (simp only [hgt64, ↓reduceIte] at hoffBnd; omega)
      have hrec := ih (rem - 64) (off + 64) nextAddr rb51
        ((ct49 ++ [Effect.pc (base + 0xc8#64)]) ++ [Effect.pc (base + 0xcc#64), Effect.branch true])
        (Nat.succ_pos m) (by omega) (by omega) (by omega) hnextAl hnextOff hnextBnd
        (by simpa [rb51] using hremSub) rfl
      have htrEq :
          (((ct49 ++ [Effect.pc (base + 0xc8#64)]) ++ [Effect.pc (base + 0xcc#64), Effect.branch true]) ++
            memsetZvaLoopDelta base nextAddr (m + 1)) =
          ct0 ++ memsetZvaLoopDelta base curAddr (m + 2) := by
        dsimp only [ct49, memsetZvaLoopDelta, nextAddr]; simp [List.append_assoc]
      rw [htrEq] at hrec
      have hstep := ((frame_zva (frame_any hs48)).bind (hs49.bind (frame_zva (frame_any (hs50.bind hs51))))).bind hrec
      refine hstep.conseq Entails.rfl ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
      refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hx0', hx4', hsm'⟩ => ?_
      have hm0 : GprMaskEq 0xfff80000#32 rb rb51 :=
        gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact Entails.trans
        (pure_sepConj_intro_left ⟨gprMaskEq_trans hm0 hm', hx0', hx4', hsm'⟩ Entails.rfl)
        (sepExists_intro (Φ := fun rb' => ⌜_⌝ ∗ regsOwn rb') rb')

private theorem memset_stp_loop_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) :
    ∀ (iters rem off : Nat) (curAddr : BitVec 64) (rb : MachineRegs) (ct0 : List Effect),
      0 < iters → 0 < rem → rem ≤ 2 ^ 25 → iters = (rem + 63) / 64 →
      curAddr + 0x20#64 = dstPtr + BitVec.ofNat 64 off →
      off + 64 + (if rem > 64 then ((rem - 1) / 64) * 64 else 0) ≤ n →
      rb.x2 = BitVec.ofNat 64 rem →
      rb.x3 = curAddr →
      ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 58))
        (ctCodeCtx base memsetWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 62))
        (ctCodeCtx base memsetWords ∗
          ctTraceOwn (ct0 ++ memsetStpLoopDelta base curAddr iters) ∗
          (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ rb'.x0 = rb.x0 ∧ rb'.x4 = rb.x4 ∧
            rb'.simd = rb.simd⌝ ∗ regsOwn rb') ∗
          ptsToAny dstPtr n) := by
  intro iters
  induction iters with
  | zero => intro _ _ _ _ _ hpos; omega
  | succ k ih =>
    intro rem off curAddr rb ct0 _ hremPos hremBnd hiters hcurOff hoffBnd hx2 hx3
    have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
    have hn64 : n ≤ 2 ^ 64 := by omega
    have hadd30 : (curAddr + 0x20#64) + 0x10#64 = curAddr + 0x30#64 := by bv_omega
    have hadd40 : curAddr + 0x40#64 = dstPtr + BitVec.ofNat 64 (off + 32) := by
      have : curAddr + 0x40#64 = (curAddr + 0x20#64) + BitVec.ofNat 64 32 := by bv_omega
      rw [this, hcurOff, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hadd50 : (curAddr + 0x40#64) + 0x10#64 = curAddr + 0x50#64 := by bv_omega
    let q0Bytes := encodeSimdSizedPure .Q128 (rb.readVReg128 0#5) ++
      encodeSimdSizedPure .Q128 (rb.readVReg128 0#5)
    have hq0Len : q0Bytes.length = 32 := by simp [q0Bytes, encodeSimdSizedPure]
    -- idx 58: stp q0, q0, [x3, #0x20]
    have hs58 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 58))
        (ctCodeCtx base memsetWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 59))
        (ctCodeCtx base memsetWords ∗
          ctTraceOwn (ct0 ++ [Effect.pc (base + 0xe8#64),
            Effect.memWrite (curAddr + 0x20#64) 16, Effect.memWrite (curAddr + 0x30#64) 16]) ∗
          regsOwn rb ∗ ptsToAny dstPtr n) := by
      refine step_memWrite_anySlice_ct_w (ws := memsetWords) (idx := 58)
        (bufBase := dstPtr) (off := off) (totalLen := n)
        (inst := .stpSimd .Q128 0#5 0#5 (.Offset .x3 0x20#64))
        (ea := curAddr + 0x20#64) (newBs := q0Bytes) (rb' := rb)
        (effs := [Effect.memWrite (curAddr + 0x20#64) 16, Effect.memWrite (curAddr + 0x30#64) 16])
        hbase hlen (by decide) (by decide) rfl
        (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]
            simp [MachineRegs.readReg64, MachineRegs.readGpr, hx3, q0Bytes])
        hcurOff (by omega) hn64
        (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
              hx3, hadd30])
    -- idx 59: stp q0, q0, [x3, #0x40]!
    let rb60 : MachineRegs := { rb with x3 := curAddr + 0x40#64 }
    let ct58 := ct0 ++ [Effect.pc (base + 0xe8#64),
      Effect.memWrite (curAddr + 0x20#64) 16, Effect.memWrite (curAddr + 0x30#64) 16]
    have hs59 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 59))
        (ctCodeCtx base memsetWords ∗ ctTraceOwn ct58 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
        (base + BitVec.ofNat 64 (4 * 60))
        (ctCodeCtx base memsetWords ∗
          ctTraceOwn (ct58 ++ [Effect.pc (base + 0xec#64),
            Effect.memWrite (curAddr + 0x40#64) 16, Effect.memWrite (curAddr + 0x50#64) 16]) ∗
          regsOwn rb60 ∗ ptsToAny dstPtr n) := by
      refine step_memWrite_anySlice_ct_w (ws := memsetWords) (idx := 59)
        (bufBase := dstPtr) (off := off + 32) (totalLen := n)
        (inst := .stpSimd .Q128 0#5 0#5 (.PreIndex .x3 0x40#64))
        (ea := curAddr + 0x40#64) (newBs := q0Bytes) (rb' := rb60)
        (effs := [Effect.memWrite (curAddr + 0x40#64) 16, Effect.memWrite (curAddr + 0x50#64) 16])
        hbase hlen (by decide) (by decide) rfl
        (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]
            simp [MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
              MachineRegs.writeGpr, hx3, q0Bytes, rb60])
        hadd40 (by omega) hn64
        (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
              hx3, hadd50])
    -- idx 60: subs x2, x2, #0x40
    let ct59 := ct58 ++ [Effect.pc (base + 0xec#64),
      Effect.memWrite (curAddr + 0x40#64) 16, Effect.memWrite (curAddr + 0x50#64) 16]
    let ps60 := subPState (BitVec.ofNat 64 rem) 0x40#64
    let rb61 : MachineRegs := { rb60 with x2 := BitVec.ofNat 64 rem - 0x40#64, pstate := ps60 }
    have hs60 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 60))
        (ctCodeCtx base memsetWords ∗ ctTraceOwn ct59 ∗ regsOwn rb60)
        (base + BitVec.ofNat 64 (4 * 61))
        (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct59 ++ [Effect.pc (base + 0xf0#64)]) ∗ regsOwn rb61) := by
      refine step_pure_ct_w (ws := memsetWords) (idx := 60)
        (inst := .addSubImm .W64 .SUBS .x2 .x2 0x40#12 false)
        hbase hlen (by decide) (by decide)
        (by ct_eval; simp [rb60, hx2, ps60, rb61, BitVec.add_assoc]) (by decide) (by decide)
    -- idx 61: b.hi (idx 58)
    have hhi_iff : ConditionHolds .HI ps60 = decide (k ≠ 0) := by
      dsimp only [ps60]
      have h64 : (0x40#64 : BitVec 64).toNat = 64 := rfl
      rw [condHolds_hi_sub64, h64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
      cases k with
      | zero => simp [show ¬(64 < rem) by omega]
      | succ m => simp [show 64 < rem by omega]
    cases k with
    | zero =>
      have hs61 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 61))
          (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct59 ++ [Effect.pc (base + 0xf0#64)]) ∗ regsOwn rb61)
          (base + BitVec.ofNat 64 (4 * 62))
          (ctCodeCtx base memsetWords ∗
            ctTraceOwn ((ct59 ++ [Effect.pc (base + 0xf0#64)]) ++
              [Effect.pc (base + 0xf4#64), Effect.branch false]) ∗ regsOwn rb61) := by
        refine step_condBr_ct_w (ws := memsetWords) (idx := 61) (taken := false)
          (inst := .bCond .HI 0xfffffffffffffff4#64) hbase hlen (by decide) (by decide)
          (by simp [evalPureInstr?, rb61, hhi_iff, BitVec.add_assoc])
          (by simp [condBrTaken?, rb61, hhi_iff])
      have htrEq :
          ((ct59 ++ [Effect.pc (base + 0xf0#64)]) ++ [Effect.pc (base + 0xf4#64), Effect.branch false]) =
          ct0 ++ memsetStpLoopDelta base curAddr 1 := by
        dsimp only [ct59, ct58, memsetStpLoopDelta]; simp [List.append_assoc]
      have hstep := hs58.bind (hs59.bind (frame_any (hs60.bind hs61)))
      rw [htrEq] at hstep
      have hm : GprMaskEq 0xfff80000#32 rb rb61 :=
        gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact hstep.conseq Entails.rfl (post_pack ⟨hm, rfl, rfl, rfl⟩)
    | succ m =>
      have hgt64 : rem > 64 := by omega
      have hs61 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 61))
          (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct59 ++ [Effect.pc (base + 0xf0#64)]) ∗ regsOwn rb61)
          (base + BitVec.ofNat 64 (4 * 58))
          (ctCodeCtx base memsetWords ∗
            ctTraceOwn ((ct59 ++ [Effect.pc (base + 0xf0#64)]) ++
              [Effect.pc (base + 0xf4#64), Effect.branch true]) ∗ regsOwn rb61) := by
        refine step_condBr_ct_w (ws := memsetWords) (idx := 61) (taken := true)
          (inst := .bCond .HI 0xfffffffffffffff4#64) hbase hlen (by decide) (by decide)
          (by simp [evalPureInstr?, rb61, hhi_iff, BitVec.add_assoc])
          (by simp [condBrTaken?, rb61, hhi_iff])
      have hremSub : BitVec.ofNat 64 rem - 0x40#64 = BitVec.ofNat 64 (rem - 64) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le
          (by simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]; omega)]
        simp [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rem - 64 < 2 ^ 64)]
      have hnextOff : (curAddr + 0x40#64) + 0x20#64 = dstPtr + BitVec.ofNat 64 (off + 64) := by
        have : (curAddr + 0x40#64) + 0x20#64 = (curAddr + 0x20#64) + BitVec.ofNat 64 64 := by bv_omega
        rw [this, hcurOff, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hnextBnd :
          (off + 64) + 64 + (if rem - 64 > 64 then ((rem - 64 - 1) / 64) * 64 else 0) ≤ n := by
        split <;> (simp only [hgt64, ↓reduceIte] at hoffBnd; omega)
      have hrec := ih (rem - 64) (off + 64) (curAddr + 0x40#64) rb61
        ((ct59 ++ [Effect.pc (base + 0xf0#64)]) ++ [Effect.pc (base + 0xf4#64), Effect.branch true])
        (Nat.succ_pos m) (by omega) (by omega) (by omega) hnextOff hnextBnd
        (by simpa [rb61] using hremSub) rfl
      have htrEq :
          (((ct59 ++ [Effect.pc (base + 0xf0#64)]) ++ [Effect.pc (base + 0xf4#64), Effect.branch true]) ++
            memsetStpLoopDelta base (curAddr + 0x40#64) (m + 1)) =
          ct0 ++ memsetStpLoopDelta base curAddr (m + 2) := by
        dsimp only [ct59, ct58, memsetStpLoopDelta]; simp [List.append_assoc]
      rw [htrEq] at hrec
      have hstep := (hs58.bind (hs59.bind (frame_any (hs60.bind hs61)))).bind hrec
      refine hstep.conseq Entails.rfl ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
      refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hx0', hx4', hsm'⟩ => ?_
      have hm0 : GprMaskEq 0xfff80000#32 rb rb61 :=
        gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact Entails.trans
        (pure_sepConj_intro_left ⟨gprMaskEq_trans hm0 hm', hx0', hx4', hsm'⟩ Entails.rfl)
        (sepExists_intro (Φ := fun rb' => ⌜_⌝ ∗ regsOwn rb') rb')

/-- Shared pre-`ret` tail epilogue for `memset` (`n > 96`): two `stp q0, q0, [x4, #-0x40 / -0x20]`
    stopping at `base + 4 * (idx0 + 2)` (`idx0 = 52` for `DC ZVA`, `idx0 = 62` for `STP`). -/
private theorem memset_tail64_preRet_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n idx0 : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) (hge64 : 64 ≤ n)
    (hx4 : rb.x4 = dstPtr + BitVec.ofNat 64 n)
    (hidx0 : idx0 = 52 ∨ idx0 = 62) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx0))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      (base + BitVec.ofNat 64 (4 * (idx0 + 2)))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct0 ++
          [Effect.pc (base + BitVec.ofNat 64 (4 * idx0)),
           Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x40#64) 16,
           Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x30#64) 16,
           Effect.pc (base + BitVec.ofNat 64 (4 * (idx0 + 1))),
           Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x20#64) 16,
           Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x10#64) 16]) ∗
        regsOwn rb ∗ ptsToAny dstPtr n) := by
  have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
  have hn64 : n ≤ 2 ^ 64 := by omega
  let endPtr := dstPtr + BitVec.ofNat 64 n
  have he64 := bv_end_sub dstPtr n 64 hge64 (by omega)
  have he32 := bv_end_sub dstPtr n 32 (by omega) (by omega)
  have hneg40 : endPtr + 0xffffffffffffffc0#64 = endPtr - 0x40#64 := bv_neg_add_sub64 endPtr 0x40#64
  have hneg30 : (endPtr - 0x40#64) + 0x10#64 = endPtr - 0x30#64 := bv_sub_add_const endPtr 0x40#64 0x10#64
  have hneg20 : endPtr + 0xffffffffffffffe0#64 = endPtr - 0x20#64 := bv_neg_add_sub64 endPtr 0x20#64
  have hneg10 : (endPtr - 0x20#64) + 0x10#64 = endPtr - 0x10#64 := bv_sub_add_const endPtr 0x20#64 0x10#64
  let q0Bytes := encodeSimdSizedPure .Q128 (rb.readVReg128 0#5) ++
    encodeSimdSizedPure .Q128 (rb.readVReg128 0#5)
  have hq0Len : q0Bytes.length = 32 := by simp [q0Bytes, encodeSimdSizedPure]
  have hlt0 : idx0 < memsetWords.length := by rcases hidx0 with rfl | rfl <;> decide
  have hlt1 : idx0 + 1 < memsetWords.length := by rcases hidx0 with rfl | rfl <;> decide
  have hdec0 : Arm64.decode (memsetWords[idx0]'hlt0) =
      some (.stpSimd .Q128 0#5 0#5 (.Offset .x4 0xffffffffffffffc0#64)) := by
    cases hidx0 with
    | inl h => subst h; exact (by decide : Arm64.decode (memsetWords[52]'(by decide)) =
        some (.stpSimd .Q128 0#5 0#5 (.Offset .x4 0xffffffffffffffc0#64)))
    | inr h => subst h; exact (by decide : Arm64.decode (memsetWords[62]'(by decide)) =
        some (.stpSimd .Q128 0#5 0#5 (.Offset .x4 0xffffffffffffffc0#64)))
  have hdec1 : Arm64.decode (memsetWords[idx0 + 1]'hlt1) =
      some (.stpSimd .Q128 0#5 0#5 (.Offset .x4 0xffffffffffffffe0#64)) := by
    cases hidx0 with
    | inl h => subst h; exact (by decide : Arm64.decode (memsetWords[53]'(by decide)) =
        some (.stpSimd .Q128 0#5 0#5 (.Offset .x4 0xffffffffffffffe0#64)))
    | inr h => subst h; exact (by decide : Arm64.decode (memsetWords[63]'(by decide)) =
        some (.stpSimd .Q128 0#5 0#5 (.Offset .x4 0xffffffffffffffe0#64)))
  have hs0 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx0))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      (base + BitVec.ofNat 64 (4 * (idx0 + 1)))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * idx0)),
          Effect.memWrite (endPtr - 0x40#64) 16, Effect.memWrite (endPtr - 0x30#64) 16]) ∗
        regsOwn rb ∗ ptsToAny dstPtr n) := by
    refine step_memWrite_anySlice_ct_w (ws := memsetWords) (idx := idx0)
      (bufBase := dstPtr) (off := n - 64) (totalLen := n)
      (inst := .stpSimd .Q128 0#5 0#5 (.Offset .x4 0xffffffffffffffc0#64))
      (ea := endPtr - 0x40#64) (newBs := q0Bytes) (rb' := rb)
      (effs := [Effect.memWrite (endPtr - 0x40#64) 16, Effect.memWrite (endPtr - 0x30#64) 16])
      hbase hlen hlt0 hdec0 rfl
      (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]
          simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4, endPtr, hneg40, q0Bytes])
      he64 (by omega) hn64
      (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
            hx4, endPtr, hneg40, hneg30])
  let ct1 := ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * idx0)),
    Effect.memWrite (endPtr - 0x40#64) 16, Effect.memWrite (endPtr - 0x30#64) 16]
  have hs1 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * (idx0 + 1)))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct1 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      (base + BitVec.ofNat 64 (4 * (idx0 + 2)))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct1 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * (idx0 + 1))),
          Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16]) ∗
        regsOwn rb ∗ ptsToAny dstPtr n) := by
    refine step_memWrite_anySlice_ct_w (ws := memsetWords) (idx := idx0 + 1)
      (bufBase := dstPtr) (off := n - 32) (totalLen := n)
      (inst := .stpSimd .Q128 0#5 0#5 (.Offset .x4 0xffffffffffffffe0#64))
      (ea := endPtr - 0x20#64) (newBs := q0Bytes) (rb' := rb)
      (effs := [Effect.memWrite (endPtr - 0x20#64) 16, Effect.memWrite (endPtr - 0x10#64) 16])
      hbase hlen hlt1 hdec1 rfl
      (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ]
          simp [MachineRegs.readReg64, MachineRegs.readGpr, hx4, endPtr, hneg20, q0Bytes])
      he32 (by omega) hn64
      (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
            hx4, endPtr, hneg20, hneg10])
  have hstep := hs0.bind hs1
  simpa [ct1, endPtr, List.append_assoc] using hstep

private theorem memset_tail64_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n idx0 : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) (hge64 : 64 ≤ n)
    (hx4 : rb.x4 = dstPtr + BitVec.ofNat 64 n)
    (hidx0 : idx0 = 52 ∨ idx0 = 62) :
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * idx0))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct0 ++
          [Effect.pc (base + BitVec.ofNat 64 (4 * idx0)),
           Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x40#64) 16,
           Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x30#64) 16,
           Effect.pc (base + BitVec.ofNat 64 (4 * (idx0 + 1))),
           Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x20#64) 16,
           Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x10#64) 16,
           Effect.pc (base + BitVec.ofNat 64 (4 * (idx0 + 2)))]) ∗
        regsOwn rb ∗ ptsToAny dstPtr n) := by
  have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
  have hlt2 : idx0 + 2 < memsetWords.length := by rcases hidx0 with rfl | rfl <;> decide
  have hdec2 : Arm64.decode (memsetWords[idx0 + 2]'hlt2) = some (.ret .x30) := by
    cases hidx0 with
    | inl h => subst h; exact (by decide : Arm64.decode (memsetWords[54]'(by decide)) = some (.ret .x30))
    | inr h => subst h; exact (by decide : Arm64.decode (memsetWords[64]'(by decide)) = some (.ret .x30))
  have hpre := memset_tail64_preRet_ct (onExit := onExit) (base := base) (dstPtr := dstPtr)
    (n := n) (idx0 := idx0) (rb := rb) (ct0 := ct0) hbase hn hge64 hx4 hidx0
  have hret := step_ret_x30_ct_w (onExit := onExit) (ws := memsetWords) (idx := idx0 + 2)
    (rb := rb) (ct0 := ct0 ++
      [Effect.pc (base + BitVec.ofNat 64 (4 * idx0)),
       Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x40#64) 16,
       Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x30#64) 16,
       Effect.pc (base + BitVec.ofNat 64 (4 * (idx0 + 1))),
       Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x20#64) 16,
       Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x10#64) 16])
    hbase hlen hlt2 hdec2 rfl
  have hstep := hpre.bind (frame_any hret)
  simpa [List.append_assoc] using hstep

/-- Shared entry prologue for `memset` (`idx 0..2`) over `memsetWords`, stepping to `idx 3`. -/
private theorem memset_entry_pro_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0)
    (hx0 : rb.x0 = dstPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    let endPtr := dstPtr + BitVec.ofNat 64 n
    let v0Val : BitVec 128 := mapSimdLanes true 8 0#128
      (fun _ => (rb.x1.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128))
    let ps2 := subPState (BitVec.ofNat 64 n) 0x60#64
    let rb3 : MachineRegs := { rb.writeVReg128 0#5 v0Val with x4 := endPtr, pstate := ps2 }
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      (base + BitVec.ofNat 64 (4 * 3))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct0 ++ pcRange base 0 3) ∗ regsOwn rb3) := by
  intro endPtr v0Val ps2 rb3
  have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
  have h0eq : base + BitVec.ofNat 64 (4 * 0) = base := base_add_4_0 base
  have hs0 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 0))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      (base + BitVec.ofNat 64 (4 * 1))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 0))]) ∗
        regsOwn (rb.writeVReg128 0#5 v0Val)) := by
    refine step_pure_ct_w (ws := memsetWords) (idx := 0)
      (inst := .simdInsDup true false 1#5 1#4 1#5 0#5)
      hbase hlen (by decide) (by decide) ?_ (by decide) (by decide)
    simp only [evalPureInstr?, evalSimdInsDupPure?, MachineRegs.readReg64, MachineRegs.readGpr, v0Val]
    rw [pc_add_4_succ]; rfl
  have hs12 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 1))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 0))]) ∗
        regsOwn (rb.writeVReg128 0#5 v0Val))
      (base + BitVec.ofNat 64 (4 * 3))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn ((ct0 ++ [Effect.pc (base + BitVec.ofNat 64 (4 * 0))]) ++ pcRange base 1 2) ∗
        regsOwn rb3) := by
    refine step_pureSeq_ct (ws := memsetWords) (idx := 1) (n := 2)
      (instrs := [.addSubShift .W64 .ADD .x4 .x0 .x2 .LSL 0, .addSubImm .W64 .SUBS .xzr .x2 0x060#12 false])
      hbase hlen (by decide) (by decide) ?_
    ct_eval; simp [MachineRegs.writeVReg128, hx0, hx2, endPtr, ps2, rb3]
  have hb := hs0.bind hs12
  rw [h0eq] at hb
  simpa [pcRange, List.append_assoc, base_add_4_0] using hb

/-- Shared `n > 96` prologue (`idx 32..36` → `idx 37`) for arbitrary fill byte `rb3.x1`. -/
private theorem memset_gt96_pro_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {v0Val : BitVec 128} {rb3 : MachineRegs} {ct3 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) (hgt96 : n > 96)
    (hx0 : rb3.x0 = dstPtr) (hx2 : rb3.x2 = BitVec.ofNat 64 n)
    (hv0 : rb3.readVReg128 0#5 = v0Val) :
    let b32 : BitVec 32 := rb3.x1.truncate 32 &&& 0xff#32
    let a16 := dstPtr &&& 0xfffffffffffffff0#64
    let ps36 : PState := if n ≥ 160 then subPState b32 0#32 else PState.ofBits4 0#4
    let rb37 : MachineRegs := { rb3 with x1 := b32.zeroExtend 64, x3 := a16, pstate := ps36 }
    let ct36 := ((ct3 ++ pcRange base 32 2) ++ [Effect.pc (base + 0x88#64), Effect.memWrite dstPtr 16]) ++
      pcRange base 35 2
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 32))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct3 ∗ regsOwn rb3 ∗ ptsToAny dstPtr n)
      (base + BitVec.ofNat 64 (4 * 37))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct36 ∗ regsOwn rb37 ∗ ptsToAny dstPtr n) := by
  intro b32 a16 ps36 rb37 ct36
  have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
  have hn64 : n ≤ 2 ^ 64 := by omega
  let rb34 : MachineRegs := { rb3 with x1 := b32.zeroExtend 64, x3 := a16 }
  have hs32_33 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 32))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct3 ∗ regsOwn rb3)
      (base + BitVec.ofNat 64 (4 * 34))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct3 ++ pcRange base 32 2) ∗ regsOwn rb34) := by
    refine step_pureSeq_ct (ws := memsetWords) (idx := 32) (n := 2)
      (instrs := [.logicalImm .W32 .AND .x1 .x1 0x000000ff000000ff#64,
        .logicalImm .W64 .AND .x3 .x0 0xfffffffffffffff0#64])
      hbase hlen (by decide) (by decide) ?_
    ct_eval
    simp [hx0, a16, rb34]
    dsimp only [b32]
    bv_solve
  let ct33 := ct3 ++ pcRange base 32 2
  have hv0_34 : rb34.readVReg128 0#5 = v0Val := hv0
  have hs34 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 34))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct33 ∗ regsOwn rb34 ∗ ptsToAny dstPtr n)
      (base + BitVec.ofNat 64 (4 * 35))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct33 ++ [Effect.pc (base + 0x88#64), Effect.memWrite dstPtr 16]) ∗
        regsOwn rb34 ∗ ptsToAny dstPtr n) := by
    refine step_memWrite_anySlice_ct_w (ws := memsetWords) (idx := 34)
      (bufBase := dstPtr) (off := 0) (totalLen := n)
      (inst := .strSimd .Q128 0#5 (.Offset .x0 0#64))
      (ea := dstPtr) (newBs := encodeSimdSizedPure .Q128 v0Val) (rb' := rb34)
      (effs := [Effect.memWrite dstPtr 16])
      hbase hlen (by decide) (by decide) rfl
      (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hv0_34]
          simp [MachineRegs.readReg64, MachineRegs.readGpr, rb34, hx0])
      (by simp) (by simp [encodeSimdSizedPure]; omega) hn64
      (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, rb34, hx0])
  let ct34 := ct33 ++ [Effect.pc (base + 0x88#64), Effect.memWrite dstPtr 16]
  have hs35_36 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 35))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct34 ∗ regsOwn rb34)
      (base + BitVec.ofNat 64 (4 * 37))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct34 ++ pcRange base 35 2) ∗ regsOwn rb37) := by
    have hmod : n % 18446744073709551616 = n := Nat.mod_eq_of_lt (by omega)
    refine step_pureSeq_ct (ws := memsetWords) (idx := 35) (n := 2)
      (instrs := [.addSubImm .W64 .SUBS .xzr .x2 0x0a0#12 false,
        .condCompareImm .W32 true .x1 0#5 0#4 .CS])
      hbase hlen (by decide) (by decide) ?_
    ct_eval
    simp only [rb34, hx2, evalCondComparePure, evalAddSubNoCarry, applyOptPState, MachineRegs.setPState,
      MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr,
      bv_trunc32_zext64]
    by_cases h160 : n ≥ 160 <;> simp [hmod, h160, ps36, rb37, hx2]
  exact (frame_any hs32_33).bind (hs34.bind (frame_any hs35_36))

/-- Pre-`ret` `DC ZVA` path (`n ≥ 160`, low byte of `x1` is `0`) from idx `32` to `base + 0xd8#64`. -/
private theorem memsetZero_ge160_from32_to_ret_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {v0Val : BitVec 128} {rb3 : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) (hge160 : n ≥ 160)
    (hx0 : rb3.x0 = dstPtr) (hx1 : (rb3.x1.truncate 32 &&& 0xff#32) = 0#32)
    (hx2 : rb3.x2 = BitVec.ofNat 64 n) (hx4 : rb3.x4 = dstPtr + BitVec.ofNat 64 n)
    (hv0 : rb3.readVReg128 0#5 = v0Val) :
    let ct3 := (ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch true]
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 32))
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn ct3 ∗ regsOwn rb3 ∗ ptsToAny dstPtr n)
      (base + 0xd8#64)
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗
        ctTraceOwn (ct0 ++ memsetZeroGe160PreRetDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb3 rb' ∧ VregMaskEq calleeSavedVregMask rb3 rb' ∧
          rb'.x0 = dstPtr ∧ rb'.x30 = rb3.x30⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
  intro ct3
  have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
  have hn64 : n ≤ 2 ^ 64 := by omega
  have hgt96 : n > 96 := by omega
  let endPtr := dstPtr + BitVec.ofNat 64 n
  let b32 : BitVec 32 := rb3.x1.truncate 32 &&& 0xff#32
  let a16 := dstPtr &&& 0xfffffffffffffff0#64
  let ps36 : PState := if n ≥ 160 then subPState b32 0#32 else PState.ofBits4 0#4
  let rb37 : MachineRegs := { rb3 with x1 := b32.zeroExtend 64, x3 := a16, pstate := ps36 }
  let ct36 := ((ct3 ++ pcRange base 32 2) ++ [Effect.pc (base + 0x88#64), Effect.memWrite dstPtr 16]) ++
    pcRange base 35 2
  have hpro := memset_gt96_pro_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
    (v0Val := v0Val) (rb3 := rb3) (ct3 := ct3) hbase hn hgt96 hx0 hx2 hv0
  have ha16 := bv_and_align16_props dstPtr
  have hps36_z : ps36.z = true := by
    simp [ps36, hge160, b32, hx1]
  have hs37 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 37))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct36 ∗ regsOwn rb37)
      (base + BitVec.ofNat 64 (4 * 38))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct36 ++ [Effect.pc (base + 0x94#64), Effect.branch false]) ∗ regsOwn rb37) := by
    refine step_condBr_ct_w (ws := memsetWords) (idx := 37) (taken := false)
      (inst := .bCond .NE 0x48#64) hbase hlen (by decide) (by decide)
      (by simp [evalPureInstr?, ConditionHolds, rb37, hps36_z, BitVec.add_assoc])
      (by simp [condBrTaken?, ConditionHolds, rb37, hps36_z])
  -- idx 38: mrs x5, DCZID_EL0 (= dczidVal .b64 = 4#64)
  let rb39 : MachineRegs := { rb37 with x5 := 4#64 }
  let ct37 := ct36 ++ [Effect.pc (base + 0x94#64), Effect.branch false]
  have hs38 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 38))
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn ct37 ∗ regsOwn rb37)
      (base + BitVec.ofNat 64 (4 * 39))
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗
        ctTraceOwn (ct37 ++ [Effect.pc (base + 0x98#64), Effect.nonDit [4#64]]) ∗ regsOwn rb39) := by
    have h := step_mrs_dczid_ct_w (onExit := onExit) (base := base) (ws := memsetWords)
      (idx := 38) (rt := .x5) (rb := rb37) (g := .b64) (ct0 := ct37) hbase hlen (by decide) (by decide)
    simpa [rb39, dczidVal, AsmCore.CacheLineSize.log2Words, MachineRegs.writeReg64, MachineRegs.writeGpr] using h
  -- idx 39..40: and x5, x5, #0x1f (= 4); cmp x5, #4; idx 41: b.ne (not taken)
  let rb41 : MachineRegs := { rb39 with pstate := subPState 4#64 4#64 }
  let ct38 := ct37 ++ [Effect.pc (base + 0x98#64), Effect.nonDit [4#64]]
  have hs39_40 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 39))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct38 ∗ regsOwn rb39)
      (base + BitVec.ofNat 64 (4 * 41))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct38 ++ pcRange base 39 2) ∗ regsOwn rb41) := by
    refine step_pureSeq_ct (ws := memsetWords) (idx := 39) (n := 2)
      (instrs := [.logicalImm .W64 .AND .x5 .x5 0x1f#64, .addSubImm .W64 .SUBS .xzr .x5 4#12 false])
      hbase hlen (by decide) (by decide) ?_
    ct_eval; dsimp only [rb39, rb41]; rfl
  have hs41 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 41))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct38 ++ pcRange base 39 2) ∗ regsOwn rb41)
      (base + BitVec.ofNat 64 (4 * 42))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn ((ct38 ++ pcRange base 39 2) ++ [Effect.pc (base + 0xa4#64), Effect.branch false]) ∗
        regsOwn rb41) := by
    refine step_condBr_ct_w (ws := memsetWords) (idx := 41) (taken := false)
      (inst := .bCond .NE 0x38#64) hbase hlen (by decide) (by decide)
      (by ct_eval; rw [pc_add_4_succ]; rfl) (by dsimp only [condBrTaken?, rb41]; rfl)
  -- idx 42: str q0, [x3, #0x10]; idx 43: stp q0, q0, [x3, #0x20]
  let ct41 := (ct38 ++ pcRange base 39 2) ++ [Effect.pc (base + 0xa4#64), Effect.branch false]
  let off16 := 16 - dstPtr.toNat % 16
  have ha16_10 : a16 + 0x10#64 = dstPtr + BitVec.ofNat 64 off16 := by
    have h1 : dstPtr = a16 + BitVec.ofNat 64 (dstPtr.toNat % 16) := ha16.2.symm
    conv => rhs; rw [h1]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    change a16 + BitVec.ofNat 64 16 = a16 + BitVec.ofNat 64 (dstPtr.toNat % 16 + off16)
    congr 2; omega
  have ha16_20 : a16 + 0x20#64 = dstPtr + BitVec.ofNat 64 (off16 + 16) := by
    have : a16 + 0x20#64 = (a16 + 0x10#64) + BitVec.ofNat 64 16 := (bv_add_two_const a16 0x10#64 0x10#64).symm
    rw [this, ha16_10, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha16_30 : (a16 + 0x20#64) + 0x10#64 = a16 + 0x30#64 := bv_add_two_const a16 0x20#64 0x10#64
  have hv0_41 : rb41.readVReg128 0#5 = v0Val := hv0
  have hs42 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 42))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct41 ∗ regsOwn rb41 ∗ ptsToAny dstPtr n)
      (base + BitVec.ofNat 64 (4 * 43))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct41 ++ [Effect.pc (base + 0xa8#64), Effect.memWrite (a16 + 0x10#64) 16]) ∗
        regsOwn rb41 ∗ ptsToAny dstPtr n) := by
    refine step_memWrite_anySlice_ct_w (ws := memsetWords) (idx := 42)
      (bufBase := dstPtr) (off := off16) (totalLen := n)
      (inst := .strSimd .Q128 0#5 (.Offset .x3 0x10#64))
      (ea := a16 + 0x10#64) (newBs := encodeSimdSizedPure .Q128 v0Val) (rb' := rb41)
      (effs := [Effect.memWrite (a16 + 0x10#64) 16])
      hbase hlen (by decide) (by decide) rfl
      (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hv0_41]
          simp [MachineRegs.readReg64, MachineRegs.readGpr, rb41, rb39, rb37])
      ha16_10 (by simp [encodeSimdSizedPure]; omega) hn64
      (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
            rb41, rb39, rb37])
  let ct42 := ct41 ++ [Effect.pc (base + 0xa8#64), Effect.memWrite (a16 + 0x10#64) 16]
  have hs43 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 43))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct42 ∗ regsOwn rb41 ∗ ptsToAny dstPtr n)
      (base + BitVec.ofNat 64 (4 * 44))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct42 ++ [Effect.pc (base + 0xac#64),
          Effect.memWrite (a16 + 0x20#64) 16, Effect.memWrite (a16 + 0x30#64) 16]) ∗
        regsOwn rb41 ∗ ptsToAny dstPtr n) := by
    refine step_memWrite_anySlice_ct_w (ws := memsetWords) (idx := 43)
      (bufBase := dstPtr) (off := off16 + 16) (totalLen := n)
      (inst := .stpSimd .Q128 0#5 0#5 (.Offset .x3 0x20#64))
      (ea := a16 + 0x20#64) (newBs := encodeSimdSizedPure .Q128 v0Val ++ encodeSimdSizedPure .Q128 v0Val)
      (rb' := rb41)
      (effs := [Effect.memWrite (a16 + 0x20#64) 16, Effect.memWrite (a16 + 0x30#64) 16])
      hbase hlen (by decide) (by decide) rfl
      (by dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]; rw [pc_add_4_succ, hv0_41]
          simp [MachineRegs.readReg64, MachineRegs.readGpr, rb41, rb39, rb37])
      ha16_20 (by simp [encodeSimdSizedPure]; omega) hn64
      (by simp [evalMemWriteEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
            rb41, rb39, rb37, ha16_30])
  -- idx 44..47: and x3, x3, #~63 (= a64); sub x2, x4, x3; sub x2, x2, #0x80; nop
  let a64 := a16 &&& 0xffffffffffffffc0#64
  have ha64 := bv_and_align64_props dstPtr
  have hdiff64 : (endPtr - a64).toNat = n + dstPtr.toNat % 64 := by
    have h1 : endPtr - a64 = BitVec.ofNat 64 (n + dstPtr.toNat % 64) := by
      have hd : dstPtr = a64 + BitVec.ofNat 64 (dstPtr.toNat % 64) := ha64.2.symm
      dsimp only [endPtr]
      conv => lhs; rw [hd]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
      exact bv_add_sub_cancel a64 _
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let rem0 := (endPtr - a64).toNat - 128
  have hrem0_bv : (endPtr - a64) - 0x80#64 = BitVec.ofNat 64 rem0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hdiff64]; omega), hdiff64]
    simp [rem0, hdiff64, Nat.mod_eq_of_lt (by omega : n + dstPtr.toNat % 64 - 128 < 2 ^ 64)]
  let rb48 : MachineRegs := { rb41 with x3 := a64, x2 := BitVec.ofNat 64 rem0 }
  let ct43 := ct42 ++ [Effect.pc (base + 0xac#64),
    Effect.memWrite (a16 + 0x20#64) 16, Effect.memWrite (a16 + 0x30#64) 16]
  have hs44_47 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 44))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct43 ∗ regsOwn rb41)
      (base + BitVec.ofNat 64 (4 * 48))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct43 ++ pcRange base 44 4) ∗ regsOwn rb48) := by
    refine step_pureSeq_ct (ws := memsetWords) (idx := 44) (n := 4)
      (instrs := [.logicalImm .W64 .AND .x3 .x3 0xffffffffffffffc0#64,
        .addSubShift .W64 .SUB .x2 .x4 .x3 .LSL 0,
        .addSubImm .W64 .SUB .x2 .x2 0x080#12 false, .nop])
      hbase hlen (by decide) (by decide) ?_
    ct_eval; simp [rb41, rb39, rb37, hx4, endPtr, a64, hrem0_bv, rb48]
  -- DC ZVA loop (idx 48 -> 52)
  let off64 := 64 - dstPtr.toNat % 64
  have ha64_off : a64 + 0x40#64 = dstPtr + BitVec.ofNat 64 off64 := by
    have hd : dstPtr = a64 + BitVec.ofNat 64 (dstPtr.toNat % 64) := ha64.2.symm
    conv => rhs; rw [hd]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    change a64 + BitVec.ofNat 64 64 = a64 + BitVec.ofNat 64 (dstPtr.toNat % 64 + off64)
    congr 2; omega
  have ha64_al : a64.toNat % 64 = 0 := by rw [ha64.1]; omega
  have hloop := memset_zva_loop_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
    hbase hn ((rem0 + 63) / 64) rem0 off64 a64 rb48 (ct43 ++ pcRange base 44 4)
    (by dsimp only [rem0]; omega) (by dsimp only [rem0]; omega) (by dsimp only [rem0]; omega)
    rfl ha64_al ha64_off (by dsimp only [rem0, off64]; split <;> omega) rfl rfl
  have hpre := (frame_zva (g := .b64) hpro).bind
    (((frame_zva (g := .b64) (frame_any hs37)).bind
      (((hs38.frame (ptsToAny dstPtr n)).conseq (by sep_perm) (by sep_perm)).bind
        (frame_zva (g := .b64) (frame_any (hs39_40.bind hs41))))).bind
      ((frame_zva (g := .b64) hs42).bind
        ((frame_zva (g := .b64) hs43).bind ((frame_zva (g := .b64) (frame_any hs44_47)).bind hloop))))
  refine bind_exists_reg_zva hpre fun rb52 ⟨hm52, hx0_52, hx4_52, hsm52⟩ => ?_
  let ct52 := (ct43 ++ pcRange base 44 4) ++ memsetZvaLoopDelta base a64 ((rem0 + 63) / 64)
  have hx4_52' : rb52.x4 = dstPtr + BitVec.ofNat 64 n := hx4_52.trans hx4
  have htail := frame_zva (g := .b64) (memset_tail64_preRet_ct (onExit := onExit) (base := base)
    (dstPtr := dstPtr) (n := n) (idx0 := 52) (rb := rb52) (ct0 := ct52) hbase hn (by omega) hx4_52' (Or.inl rfl))
  have hx0_52' : rb52.x0 = dstPtr := hx0_52.trans hx0
  have hx30_eq : rb52.x30 = rb3.x30 := hm52.1 30#5 (by decide) (by decide)
  have hrb48_callee : GprMaskEq 0xfff80000#32 rb3 rb48 :=
    gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmOut : GprMaskEq 0xfff80000#32 rb3 rb52 := gprMaskEq_trans hrb48_callee hm52
  have hvOut : VregMaskEq calleeSavedVregMask rb3 rb52 := vregMaskEq_of_simd_eq hsm52
  have htrEq :
      (ct52 ++
        [Effect.pc (base + BitVec.ofNat 64 (4 * 52)),
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x40#64) 16,
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x30#64) 16,
         Effect.pc (base + BitVec.ofNat 64 (4 * (52 + 1))),
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x20#64) 16,
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x10#64) 16]) =
      ct0 ++ memsetZeroGe160PreRetDelta base dstPtr n := by
    dsimp only [ct52, ct43, ct42, ct41, ct38, ct37, ct36, ct3, pcRange,
      memsetZeroGe160PreRetDelta, a64, a16, rem0, endPtr]
    simp only [List.append_assoc, List.cons_append, List.nil_append, base_add_4_0]
  rw [htrEq] at htail
  exact htail.conseq Entails.rfl (post_pack_zva ⟨hmOut, hvOut, hx0_52', hx30_eq⟩)

/-- Fallback `STP Q0, Q0` path for `n ≥ 160`, `isZero = true`, and 128-byte `DC ZVA` granule
    (`DCZID_EL0 = 5`, branching at idx 41 to idx 55 `0xdc`) from idx `32` to `rb3.x30`. -/
private theorem memsetZero_ge160_b128_from32_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {v0Val : BitVec 128} {rb3 : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) (hge160 : n ≥ 160)
    (hx0 : rb3.x0 = dstPtr) (hx1 : (rb3.x1.truncate 32 &&& 0xff#32) = 0#32)
    (hx2 : rb3.x2 = BitVec.ofNat 64 n) (hx4 : rb3.x4 = dstPtr + BitVec.ofNat 64 n)
    (hv0 : rb3.readVReg128 0#5 = v0Val) :
    let ct3 := (ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch true]
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 32))
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b128 ∗ ctTraceOwn ct3 ∗ regsOwn rb3 ∗ ptsToAny dstPtr n)
      rb3.x30
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b128 ∗
        ctTraceOwn (ct0 ++ memsetZeroGe160B128Delta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb3 rb' ∧ VregMaskEq calleeSavedVregMask rb3 rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
  intro ct3
  have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
  have hgt96 : n > 96 := by omega
  let endPtr := dstPtr + BitVec.ofNat 64 n
  let b32 : BitVec 32 := rb3.x1.truncate 32 &&& 0xff#32
  let a16 := dstPtr &&& 0xfffffffffffffff0#64
  let ps36 : PState := if n ≥ 160 then subPState b32 0#32 else PState.ofBits4 0#4
  let rb37 : MachineRegs := { rb3 with x1 := b32.zeroExtend 64, x3 := a16, pstate := ps36 }
  let ct36 := ((ct3 ++ pcRange base 32 2) ++ [Effect.pc (base + 0x88#64), Effect.memWrite dstPtr 16]) ++
    pcRange base 35 2
  have hpro := memset_gt96_pro_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
    (v0Val := v0Val) (rb3 := rb3) (ct3 := ct3) hbase hn hgt96 hx0 hx2 hv0
  have ha16 := bv_and_align16_props dstPtr
  have hps36_z : ps36.z = true := by
    simp [ps36, hge160, b32, hx1]
  have hs37 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 37))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct36 ∗ regsOwn rb37)
      (base + BitVec.ofNat 64 (4 * 38))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct36 ++ [Effect.pc (base + 0x94#64), Effect.branch false]) ∗ regsOwn rb37) := by
    refine step_condBr_ct_w (ws := memsetWords) (idx := 37) (taken := false)
      (inst := .bCond .NE 0x48#64) hbase hlen (by decide) (by decide)
      (by simp [evalPureInstr?, ConditionHolds, rb37, hps36_z, BitVec.add_assoc])
      (by simp [condBrTaken?, ConditionHolds, rb37, hps36_z])
  -- idx 38: mrs x5, DCZID_EL0 (= dczidVal .b128 = 5#64)
  let rb39 : MachineRegs := { rb37 with x5 := 5#64 }
  let ct37 := ct36 ++ [Effect.pc (base + 0x94#64), Effect.branch false]
  have hs38 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 38))
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b128 ∗ ctTraceOwn ct37 ∗ regsOwn rb37)
      (base + BitVec.ofNat 64 (4 * 39))
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b128 ∗
        ctTraceOwn (ct37 ++ [Effect.pc (base + 0x98#64), Effect.nonDit [5#64]]) ∗ regsOwn rb39) := by
    have h := step_mrs_dczid_ct_w (onExit := onExit) (base := base) (ws := memsetWords)
      (idx := 38) (rt := .x5) (rb := rb37) (g := .b128) (ct0 := ct37) hbase hlen (by decide) (by decide)
    simpa [rb39, dczidVal, AsmCore.CacheLineSize.log2Words, MachineRegs.writeReg64, MachineRegs.writeGpr] using h
  -- idx 39..40: and x5, x5, #0x1f (= 5); cmp x5, #4; idx 41: b.ne +0x38 (taken -> idx 55)
  let rb41 : MachineRegs := { rb39 with pstate := subPState 5#64 4#64 }
  let ct38 := ct37 ++ [Effect.pc (base + 0x98#64), Effect.nonDit [5#64]]
  have hs39_40 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 39))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct38 ∗ regsOwn rb39)
      (base + BitVec.ofNat 64 (4 * 41))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct38 ++ pcRange base 39 2) ∗ regsOwn rb41) := by
    refine step_pureSeq_ct (ws := memsetWords) (idx := 39) (n := 2)
      (instrs := [.logicalImm .W64 .AND .x5 .x5 0x1f#64, .addSubImm .W64 .SUBS .xzr .x5 4#12 false])
      hbase hlen (by decide) (by decide) ?_
    ct_eval; dsimp only [rb39, rb41]; rfl
  have hs41 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 41))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct38 ++ pcRange base 39 2) ∗ regsOwn rb41)
      (base + BitVec.ofNat 64 (4 * 55))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn ((ct38 ++ pcRange base 39 2) ++ [Effect.pc (base + 0xa4#64), Effect.branch true]) ∗
        regsOwn rb41) := by
    refine step_condBr_ct_w (ws := memsetWords) (idx := 41) (taken := true)
      (inst := .bCond .NE 0x38#64) hbase hlen (by decide) (by decide)
      (by ct_eval; simp [rb41, BitVec.add_assoc])
      (by dsimp only [condBrTaken?, rb41]; rfl)
  -- idx 55..57: sub x2, x4, x3; sub x3, x3, #0x10; sub x2, x2, #0x50
  have hdiff16 : (endPtr - a16).toNat = n + dstPtr.toNat % 16 := by
    have h1 : endPtr - a16 = BitVec.ofNat 64 (n + dstPtr.toNat % 16) := by
      have hd : dstPtr = a16 + BitVec.ofNat 64 (dstPtr.toNat % 16) := ha16.2.symm
      dsimp only [endPtr]
      conv => lhs; rw [hd]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
      exact bv_add_sub_cancel a16 _
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let rem0 := (endPtr - a16).toNat - 80
  have hrem0_bv : (endPtr - a16) - 0x50#64 = BitVec.ofNat 64 rem0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hdiff16]; omega), hdiff16]
    simp [rem0, hdiff16, Nat.mod_eq_of_lt (by omega : n + dstPtr.toNat % 16 - 80 < 2 ^ 64)]
  let rb58 : MachineRegs := { rb41 with x3 := a16 - 0x10#64, x2 := BitVec.ofNat 64 rem0 }
  let ct41 := (ct38 ++ pcRange base 39 2) ++ [Effect.pc (base + 0xa4#64), Effect.branch true]
  have hs55_57 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 55))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct41 ∗ regsOwn rb41)
      (base + BitVec.ofNat 64 (4 * 58))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct41 ++ pcRange base 55 3) ∗ regsOwn rb58) := by
    refine step_pureSeq_ct (ws := memsetWords) (idx := 55) (n := 3)
      (instrs := [.addSubShift .W64 .SUB .x2 .x4 .x3 .LSL 0,
        .addSubImm .W64 .SUB .x3 .x3 0x010#12 false, .addSubImm .W64 .SUB .x2 .x2 0x050#12 false])
      hbase hlen (by decide) (by decide) ?_
    ct_eval; simp [rb41, rb39, rb37, hx4, endPtr, hrem0_bv, rb58]
  let off16 := 16 - dstPtr.toNat % 16
  have ha16_off : (a16 - 0x10#64) + 0x20#64 = dstPtr + BitVec.ofNat 64 off16 := by
    have h1 : (a16 - 0x10#64) + 0x20#64 = a16 + BitVec.ofNat 64 16 := by
      rw [bv_sub_add_const]; exact (BitVec.sub_eq_add_neg _ _).trans rfl
    have hd : dstPtr = a16 + BitVec.ofNat 64 (dstPtr.toNat % 16) := ha16.2.symm
    rw [h1]; conv => rhs; rw [hd]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have hloop := frame_zva (g := .b128) (memset_stp_loop_ct (onExit := onExit) (base := base)
    (dstPtr := dstPtr) (n := n) hbase hn ((rem0 + 63) / 64) rem0 off16 (a16 - 0x10#64) rb58
    (ct41 ++ pcRange base 55 3) (by dsimp only [rem0]; omega) (by dsimp only [rem0]; omega)
    (by dsimp only [rem0]; omega) rfl ha16_off (by dsimp only [rem0, off16]; split <;> omega) rfl rfl)
  have hpre := (frame_zva (g := .b128) hpro).bind
    (((frame_zva (g := .b128) (frame_any hs37)).bind
      (((hs38.frame (ptsToAny dstPtr n)).conseq (by sep_perm) (by sep_perm)).bind
        (frame_zva (g := .b128) (frame_any (hs39_40.bind (hs41.bind hs55_57)))))).bind hloop)
  refine bind_exists_reg_zva hpre fun rb62 ⟨hm62, hx0_62, hx4_62, hsm62⟩ => ?_
  let ct62 := (ct41 ++ pcRange base 55 3) ++ memsetStpLoopDelta base (a16 - 0x10#64) ((rem0 + 63) / 64)
  have hx4_62' : rb62.x4 = dstPtr + BitVec.ofNat 64 n := hx4_62.trans hx4
  have htail := frame_zva (g := .b128) (memset_tail64_ct (onExit := onExit) (base := base)
    (dstPtr := dstPtr) (n := n) (idx0 := 62) (rb := rb62) (ct0 := ct62) hbase hn (by omega)
    hx4_62' (Or.inr rfl))
  have hx0_62' : rb62.x0 = dstPtr := hx0_62.trans hx0
  have hx30_eq : rb62.x30 = rb3.x30 := hm62.1 30#5 (by decide) (by decide)
  have hrb58_callee : GprMaskEq 0xfff80000#32 rb3 rb58 :=
    gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmOut : GprMaskEq 0xfff80000#32 rb3 rb62 := gprMaskEq_trans hrb58_callee hm62
  have hvOut : VregMaskEq calleeSavedVregMask rb3 rb62 := vregMaskEq_of_simd_eq hsm62
  have htrEq :
      (ct62 ++
        [Effect.pc (base + BitVec.ofNat 64 (4 * 62)),
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x40#64) 16,
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x30#64) 16,
         Effect.pc (base + BitVec.ofNat 64 (4 * (62 + 1))),
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x20#64) 16,
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x10#64) 16,
         Effect.pc (base + BitVec.ofNat 64 (4 * (62 + 2)))]) =
      ct0 ++ memsetZeroGe160B128Delta base dstPtr n := by
    dsimp only [ct62, ct41, ct38, ct37, ct36, ct3, pcRange,
      memsetZeroGe160B128Delta, a16, rem0, endPtr]
    simp only [List.append_assoc, List.cons_append, List.nil_append, base_add_4_0]
  rw [hx30_eq, htrEq] at htail
  exact htail.conseq Entails.rfl (post_pack_zva ⟨hmOut, hvOut, hx0_62'⟩)

/-- `STP Q0, Q0` loop path (`n > 96` and `¬(isZero && decide (n ≥ 160))`) from idx `32` to `rb3.x30`. -/
private theorem memset_gt96_stp_from32_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {v0Val : BitVec 128} {rb3 : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24) (hgt96 : n > 96)
    (hnotZva : (decide ((rb3.x1.truncate 32 &&& 0xff#32) = 0#32) && decide (n ≥ 160)) = false)
    (hx0 : rb3.x0 = dstPtr) (hx2 : rb3.x2 = BitVec.ofNat 64 n)
    (hx4 : rb3.x4 = dstPtr + BitVec.ofNat 64 n) (hv0 : rb3.readVReg128 0#5 = v0Val) :
    let ct3 := (ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch true]
    ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 32))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct3 ∗ regsOwn rb3 ∗ ptsToAny dstPtr n)
      rb3.x30
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct0 ++ memsetCtDelta base dstPtr (decide ((rb3.x1.truncate 32 &&& 0xff#32) = 0#32)) n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb3 rb' ∧ VregMaskEq calleeSavedVregMask rb3 rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
  intro ct3
  have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
  let endPtr := dstPtr + BitVec.ofNat 64 n
  let b32 : BitVec 32 := rb3.x1.truncate 32 &&& 0xff#32
  let a16 := dstPtr &&& 0xfffffffffffffff0#64
  let ps36 : PState := if n ≥ 160 then subPState b32 0#32 else PState.ofBits4 0#4
  let rb37 : MachineRegs := { rb3 with x1 := b32.zeroExtend 64, x3 := a16, pstate := ps36 }
  let ct36 := ((ct3 ++ pcRange base 32 2) ++ [Effect.pc (base + 0x88#64), Effect.memWrite dstPtr 16]) ++
    pcRange base 35 2
  have hpro := memset_gt96_pro_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
    (v0Val := v0Val) (rb3 := rb3) (ct3 := ct3) hbase hn hgt96 hx0 hx2 hv0
  have ha16 := bv_and_align16_props dstPtr
  have hps36_z : ps36.z = false := by
    by_cases h160 : n ≥ 160
    · simp only [h160, decide_true, Bool.and_true] at hnotZva
      simp only [ps36, h160, ↓reduceIte, subPState_zero32_z, b32]
      exact hnotZva
    · simp [ps36, h160, PState.ofBits4]
  have hs37 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 37))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct36 ∗ regsOwn rb37)
      (base + BitVec.ofNat 64 (4 * 55))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn (ct36 ++ [Effect.pc (base + 0x94#64), Effect.branch true]) ∗ regsOwn rb37) := by
    refine step_condBr_ct_w (ws := memsetWords) (idx := 37) (taken := true)
      (inst := .bCond .NE 0x48#64) hbase hlen (by decide) (by decide)
      (by simp [evalPureInstr?, ConditionHolds, rb37, hps36_z, BitVec.add_assoc])
      (by simp [condBrTaken?, ConditionHolds, rb37, hps36_z])
  -- idx 55..57: sub x2, x4, x3; sub x3, x3, #0x10; sub x2, x2, #0x50
  have hdiff16 : (endPtr - a16).toNat = n + dstPtr.toNat % 16 := by
    have h1 : endPtr - a16 = BitVec.ofNat 64 (n + dstPtr.toNat % 16) := by
      have hd : dstPtr = a16 + BitVec.ofNat 64 (dstPtr.toNat % 16) := ha16.2.symm
      dsimp only [endPtr]
      conv => lhs; rw [hd]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
      exact bv_add_sub_cancel a16 _
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let rem0 := (endPtr - a16).toNat - 80
  have hrem0_bv : (endPtr - a16) - 0x50#64 = BitVec.ofNat 64 rem0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hdiff16]; omega), hdiff16]
    simp [rem0, hdiff16, Nat.mod_eq_of_lt (by omega : n + dstPtr.toNat % 16 - 80 < 2 ^ 64)]
  let rb58 : MachineRegs := { rb37 with x3 := a16 - 0x10#64, x2 := BitVec.ofNat 64 rem0 }
  let ct37 := ct36 ++ [Effect.pc (base + 0x94#64), Effect.branch true]
  have hs55_57 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 55))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn ct37 ∗ regsOwn rb37)
      (base + BitVec.ofNat 64 (4 * 58))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct37 ++ pcRange base 55 3) ∗ regsOwn rb58) := by
    refine step_pureSeq_ct (ws := memsetWords) (idx := 55) (n := 3)
      (instrs := [.addSubShift .W64 .SUB .x2 .x4 .x3 .LSL 0,
        .addSubImm .W64 .SUB .x3 .x3 0x010#12 false, .addSubImm .W64 .SUB .x2 .x2 0x050#12 false])
      hbase hlen (by decide) (by decide) ?_
    ct_eval; simp [rb37, hx4, endPtr, hrem0_bv, rb58]
  let off16 := 16 - dstPtr.toNat % 16
  have ha16_off : (a16 - 0x10#64) + 0x20#64 = dstPtr + BitVec.ofNat 64 off16 := by
    have h1 : (a16 - 0x10#64) + 0x20#64 = a16 + BitVec.ofNat 64 16 := by
      rw [bv_sub_add_const]; exact (BitVec.sub_eq_add_neg _ _).trans rfl
    have hd : dstPtr = a16 + BitVec.ofNat 64 (dstPtr.toNat % 16) := ha16.2.symm
    rw [h1]; conv => rhs; rw [hd]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have hloop := memset_stp_loop_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
    hbase hn ((rem0 + 63) / 64) rem0 off16 (a16 - 0x10#64) rb58 (ct37 ++ pcRange base 55 3)
    (by dsimp only [rem0]; omega) (by dsimp only [rem0]; omega) (by dsimp only [rem0]; omega)
    rfl ha16_off (by dsimp only [rem0, off16]; split <;> omega) rfl rfl
  have hpre := hpro.bind ((frame_any (hs37.bind hs55_57)).bind hloop)
  refine bind_exists_reg hpre fun rb62 ⟨hm62, hx0_62, hx4_62, hsm62⟩ => ?_
  let ct62 := (ct37 ++ pcRange base 55 3) ++ memsetStpLoopDelta base (a16 - 0x10#64) ((rem0 + 63) / 64)
  have hx4_62' : rb62.x4 = dstPtr + BitVec.ofNat 64 n := hx4_62.trans hx4
  have htail := memset_tail64_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
    (idx0 := 62) (rb := rb62) (ct0 := ct62) hbase hn (by omega) hx4_62' (Or.inr rfl)
  have hx0_62' : rb62.x0 = dstPtr := hx0_62.trans hx0
  have hx30_eq : rb62.x30 = rb3.x30 := hm62.1 30#5 (by decide) (by decide)
  have hrb58_callee : GprMaskEq 0xfff80000#32 rb3 rb58 :=
    gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmOut : GprMaskEq 0xfff80000#32 rb3 rb62 := gprMaskEq_trans hrb58_callee hm62
  have hvOut : VregMaskEq calleeSavedVregMask rb3 rb62 := vregMaskEq_of_simd_eq hsm62
  have htrEq :
      (ct62 ++
        [Effect.pc (base + BitVec.ofNat 64 (4 * 62)),
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x40#64) 16,
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x30#64) 16,
         Effect.pc (base + BitVec.ofNat 64 (4 * (62 + 1))),
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x20#64) 16,
         Effect.memWrite ((dstPtr + BitVec.ofNat 64 n) - 0x10#64) 16,
         Effect.pc (base + BitVec.ofNat 64 (4 * (62 + 2)))]) =
      ct0 ++ memsetCtDelta base dstPtr (decide ((rb3.x1.truncate 32 &&& 0xff#32) = 0#32)) n := by
    dsimp only [ct62, ct37, ct36, ct3, pcRange, memsetCtDelta, a16, rem0, endPtr]
    simp only [hgt96, hnotZva, Bool.false_eq_true, ↓reduceIte,
      List.append_assoc, List.cons_append, List.nil_append, base_add_4_0]
  rw [hx30_eq, htrEq] at htail
  exact htail.conseq Entails.rfl (post_pack ⟨hmOut, hvOut, hx0_62'⟩)

/-- Strict-`FEAT_DIT` pre-`ret` CT contract for musl `memset(dstPtr, c, n)` on the 64-byte `DC ZVA`
    path (`160 ≤ n ≤ 2 ^ 24`, low byte of `rb.x1` is `0`, `zvaGranuleOwn .b64`), stopping
    immediately before `base + 0xd8#64` (`ret x30` at word `54`). -/
public theorem memsetZero_ge160_to_ret_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hge160 : 160 ≤ n) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx1 : (rb.x1.truncate 32 &&& 0xff#32) = 0#32)
    (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      (base + 0xd8#64)
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗
        ctTraceOwn (ct0 ++ memsetZeroGe160PreRetDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr ∧ rb'.x30 = rb.x30⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
  have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
  have hgt96 : n > 96 := by omega
  let endPtr := dstPtr + BitVec.ofNat 64 n
  let v0Val : BitVec 128 := mapSimdLanes true 8 0#128
    (fun _ => (rb.x1.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128))
  let ps2 := subPState (BitVec.ofNat 64 n) 0x60#64
  let rb3 : MachineRegs := { rb.writeVReg128 0#5 v0Val with x4 := endPtr, pstate := ps2 }
  have hs0_2 := memset_entry_pro_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
    (rb := rb) (ct0 := ct0) hbase hx0 hx2
  have hrb3_callee : GprMaskEq 0xfff80000#32 rb rb3 :=
    gprMaskEq_trans (gprMaskEq_writeVReg128 0xfff80000#32 rb 0#5 v0Val)
      (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hrb3_vreg : VregMaskEq calleeSavedVregMask rb rb3 :=
    vregMaskEq_trans (vregMaskEq_writeVReg128 (mask := calleeSavedVregMask) (rd := 0#5) (by decide) v0Val)
      (vregMaskEq_of_simd_eq rfl)
  have hrb3_v0 : rb3.readVReg128 0#5 = v0Val := by
    simp [rb3, MachineRegs.readVReg128, MachineRegs.writeVReg128]
  have hps2_hi : ConditionHolds .HI ps2 = decide (n > 96) := by
    dsimp only [ps2]
    have h96 : (0x60#64 : BitVec 64).toNat = 96 := rfl
    rw [condHolds_hi_sub64, h96, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have hs3 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 3))
      (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct0 ++ pcRange base 0 3) ∗ regsOwn rb3)
      (base + BitVec.ofNat 64 (4 * 32))
      (ctCodeCtx base memsetWords ∗
        ctTraceOwn ((ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch true]) ∗
        regsOwn rb3) := by
    refine step_condBr_ct_w (ws := memsetWords) (idx := 3) (taken := true)
      (inst := .bCond .HI 0x74#64) hbase hlen (by decide) (by decide)
      (by simp [evalPureInstr?, rb3, hps2_hi, hgt96, BitVec.add_assoc])
      (by simp [condBrTaken?, rb3, hps2_hi, hgt96])
  have hrest := memsetZero_ge160_from32_to_ret_ct (onExit := onExit) (base := base)
    (dstPtr := dstPtr) (n := n) (v0Val := v0Val) (rb3 := rb3) (ct0 := ct0)
    hbase hn hge160 hx0 hx1 hx2 rfl hrb3_v0
  have hfull := (frame_zva (g := .b64) (frame_any (hs0_2.bind hs3))).bind hrest
  refine hfull.conseq Entails.rfl ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
  refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hv', hx0', hx30'⟩ => ?_
  exact Entails.trans
    (pure_sepConj_intro_left
      ⟨gprMaskEq_trans hrb3_callee hm', vregMaskEq_trans hrb3_vreg hv', hx0', hx30'⟩ Entails.rfl)
    (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb')

/-- Strict-`FEAT_DIT` CT contract for musl `memset(dstPtr, c, n)` across arbitrary 4-byte-aligned
    `base`, arbitrary fill byte `rb.x1`, arbitrary `dstPtr` alignment, arbitrary `DC ZVA` granule
    `g : AsmCore.CacheLineSize` (`.b64` or `.b128`), and `0 ≤ n ≤ 2 ^ 24` (`0 B` stack). -/
public theorem memset_reachesEff_ct_at {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {g : AsmCore.CacheLineSize}
    {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn g ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn g ∗
        ctTraceOwn (ct0 ++ memsetCtDeltaAt g base dstPtr (decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32)) n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
  by_cases hgt96 : n > 96
  · have hlen : 4 * memsetWords.length ≤ 2 ^ 64 := by decide
    cases hzva : (decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32) && decide (n ≥ 160)) with
    | true =>
      have hzva_orig := hzva
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzva
      obtain ⟨hx1z, hge160⟩ := hzva
      cases g with
      | b64 =>
        have hpre := memsetZero_ge160_to_ret_reachesEff_ct (onExit := onExit) (base := base)
          (dstPtr := dstPtr) (n := n) (rb := rb) (ct0 := ct0) hbase hge160 hn hx0 hx1z hx2
        refine bind_exists_reg_zva hpre fun rb' ⟨hm', hv', hx0', hx30'⟩ => ?_
        have hret := step_ret_x30_ct_w (onExit := onExit) (ws := memsetWords) (idx := 54)
          (rb := rb') (ct0 := ct0 ++ memsetZeroGe160PreRetDelta base dstPtr n)
          hbase hlen (by decide) (by decide) hx30'
        have htrEq :
            (ct0 ++ memsetZeroGe160PreRetDelta base dstPtr n) ++
              [Effect.pc (base + BitVec.ofNat 64 (4 * 54))] =
            ct0 ++ memsetCtDeltaAt .b64 base dstPtr (decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32)) n := by
          have h1 : decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32) = true := by simp [hx1z]
          rw [h1]
          change (ct0 ++ memsetZeroGe160PreRetDelta base dstPtr n) ++ [Effect.pc (base + 0xd8#64)] =
            ct0 ++ memsetZeroCtDelta base dstPtr n
          rw [memsetZeroCtDelta_ge160_eq base dstPtr hge160, List.append_assoc]
        rw [htrEq] at hret
        exact (frame_zva (g := .b64) (frame_any hret)).conseq Entails.rfl (post_pack_zva ⟨hm', hv', hx0'⟩)
      | b128 =>
        let endPtr := dstPtr + BitVec.ofNat 64 n
        let v0Val : BitVec 128 := mapSimdLanes true 8 0#128
          (fun _ => (rb.x1.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128))
        let ps2 := subPState (BitVec.ofNat 64 n) 0x60#64
        let rb3 : MachineRegs := { rb.writeVReg128 0#5 v0Val with x4 := endPtr, pstate := ps2 }
        have hs0_2 := memset_entry_pro_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
          (rb := rb) (ct0 := ct0) hbase hx0 hx2
        have hrb3_callee : GprMaskEq 0xfff80000#32 rb rb3 :=
          gprMaskEq_trans (gprMaskEq_writeVReg128 0xfff80000#32 rb 0#5 v0Val)
            (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        have hrb3_vreg : VregMaskEq calleeSavedVregMask rb rb3 :=
          vregMaskEq_trans (vregMaskEq_writeVReg128 (mask := calleeSavedVregMask) (rd := 0#5) (by decide) v0Val)
            (vregMaskEq_of_simd_eq rfl)
        have hrb3_v0 : rb3.readVReg128 0#5 = v0Val := by
          simp [rb3, MachineRegs.readVReg128, MachineRegs.writeVReg128]
        have hps2_hi : ConditionHolds .HI ps2 = decide (n > 96) := by
          dsimp only [ps2]
          have h96 : (0x60#64 : BitVec 64).toNat = 96 := rfl
          rw [condHolds_hi_sub64, h96, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
        have hs3 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 3))
            (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct0 ++ pcRange base 0 3) ∗ regsOwn rb3)
            (base + BitVec.ofNat 64 (4 * 32))
            (ctCodeCtx base memsetWords ∗
              ctTraceOwn ((ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch true]) ∗
              regsOwn rb3) := by
          refine step_condBr_ct_w (ws := memsetWords) (idx := 3) (taken := true)
            (inst := .bCond .HI 0x74#64) hbase hlen (by decide) (by decide)
            (by simp [evalPureInstr?, rb3, hps2_hi, hgt96, BitVec.add_assoc])
            (by simp [condBrTaken?, rb3, hps2_hi, hgt96])
        have hrest := memsetZero_ge160_b128_from32_ct (onExit := onExit) (base := base)
          (dstPtr := dstPtr) (n := n) (v0Val := v0Val) (rb3 := rb3) (ct0 := ct0)
          hbase hn hge160 hx0 hx1z hx2 rfl hrb3_v0
        have hfull := (frame_zva (g := .b128) (frame_any (hs0_2.bind hs3))).bind hrest
        have hdeltaEq :
            memsetZeroGe160B128Delta base dstPtr n =
              memsetCtDeltaAt .b128 base dstPtr (decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32)) n := by
          simp [memsetCtDeltaAt, hgt96, hzva_orig]
        rw [hdeltaEq] at hfull
        refine hfull.conseq Entails.rfl ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
        refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hv', hx0'⟩ => ?_
        exact Entails.trans
          (pure_sepConj_intro_left
            ⟨gprMaskEq_trans hrb3_callee hm', vregMaskEq_trans hrb3_vreg hv', hx0'⟩ Entails.rfl)
          (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb')
    | false =>
      let endPtr := dstPtr + BitVec.ofNat 64 n
      let v0Val : BitVec 128 := mapSimdLanes true 8 0#128
        (fun _ => (rb.x1.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128))
      let ps2 := subPState (BitVec.ofNat 64 n) 0x60#64
      let rb3 : MachineRegs := { rb.writeVReg128 0#5 v0Val with x4 := endPtr, pstate := ps2 }
      have hs0_2 := memset_entry_pro_ct (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
        (rb := rb) (ct0 := ct0) hbase hx0 hx2
      have hrb3_callee : GprMaskEq 0xfff80000#32 rb rb3 :=
        gprMaskEq_trans (gprMaskEq_writeVReg128 0xfff80000#32 rb 0#5 v0Val)
          (gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      have hrb3_vreg : VregMaskEq calleeSavedVregMask rb rb3 :=
        vregMaskEq_trans (vregMaskEq_writeVReg128 (mask := calleeSavedVregMask) (rd := 0#5) (by decide) v0Val)
          (vregMaskEq_of_simd_eq rfl)
      have hrb3_v0 : rb3.readVReg128 0#5 = v0Val := by
        simp [rb3, MachineRegs.readVReg128, MachineRegs.writeVReg128]
      have hps2_hi : ConditionHolds .HI ps2 = decide (n > 96) := by
        dsimp only [ps2]
        have h96 : (0x60#64 : BitVec 64).toNat = 96 := rfl
        rw [condHolds_hi_sub64, h96, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      have hs3 : ReachesEffAt onExit (base + BitVec.ofNat 64 (4 * 3))
          (ctCodeCtx base memsetWords ∗ ctTraceOwn (ct0 ++ pcRange base 0 3) ∗ regsOwn rb3)
          (base + BitVec.ofNat 64 (4 * 32))
          (ctCodeCtx base memsetWords ∗
            ctTraceOwn ((ct0 ++ pcRange base 0 3) ++ [Effect.pc (base + 12#64), Effect.branch true]) ∗
            regsOwn rb3) := by
        refine step_condBr_ct_w (ws := memsetWords) (idx := 3) (taken := true)
          (inst := .bCond .HI 0x74#64) hbase hlen (by decide) (by decide)
          (by simp [evalPureInstr?, rb3, hps2_hi, hgt96, BitVec.add_assoc])
          (by simp [condBrTaken?, rb3, hps2_hi, hgt96])
      have hrest := memset_gt96_stp_from32_ct (onExit := onExit) (base := base) (dstPtr := dstPtr)
        (n := n) (v0Val := v0Val) (rb3 := rb3) (ct0 := ct0) hbase hn hgt96 hzva hx0 hx2 rfl hrb3_v0
      have hfull := frame_zva (g := g) ((frame_any (hs0_2.bind hs3)).bind hrest)
      have hdeltaEq :
          memsetCtDelta base dstPtr (decide ((rb3.x1.truncate 32 &&& 0xff#32) = 0#32)) n =
            memsetCtDeltaAt g base dstPtr (decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32)) n := by
        have hx1_eq : rb3.x1 = rb.x1 := rfl
        rw [hx1_eq]
        cases g <;> simp [memsetCtDeltaAt, hzva]
      rw [hdeltaEq] at hfull
      refine hfull.conseq Entails.rfl ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
      refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hv', hx0'⟩ => ?_
      exact Entails.trans
        (pure_sepConj_intro_left
          ⟨gprMaskEq_trans hrb3_callee hm', vregMaskEq_trans hrb3_vreg hv', hx0'⟩ Entails.rfl)
        (sepExists_intro (Φ := fun r => ⌜_⌝ ∗ regsOwn r) rb')
  · have hle96 : n ≤ 96 := by omega
    have hsm := frame_zva (g := g) (memsetSmall_fullCtx_reachesEff_ct (onExit := onExit) (base := base)
      (dstPtr := dstPtr) (n := n) (rb := rb) (ct0 := ct0) hbase hle96 hx0 hx2)
    have hdeltaEq :
        memsetZeroCtDelta base dstPtr n =
          memsetCtDeltaAt g base dstPtr (decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32)) n := by
      cases g
      · exact (memsetCtDelta_le96_eq_zero base dstPtr _ hle96).symm
      · simp only [memsetCtDeltaAt, hgt96, false_and, ↓reduceIte]
        exact (memsetCtDelta_le96_eq_zero base dstPtr _ hle96).symm
    rw [hdeltaEq] at hsm
    exact hsm

/-- Strict-`FEAT_DIT` CT contract for musl `memset(dstPtr, c, n)` on 64-byte `DC ZVA` hardware
    (`zvaGranuleOwn .b64`) across arbitrary 4-byte-aligned `base`, arbitrary fill byte `rb.x1`,
    arbitrary `dstPtr` alignment, and `0 ≤ n ≤ 2 ^ 24` (`0 B` stack). -/
public theorem memset_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗
        ctTraceOwn (ct0 ++ memsetCtDelta base dstPtr (decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32)) n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) :=
  memset_reachesEff_ct_at (g := .b64) hbase hn hx0 hx2

/-- Strict-`FEAT_DIT` CT contract for musl `memset(dstPtr, 0, n)` across arbitrary 4-byte-aligned
    `base`, arbitrary `dstPtr` alignment, arbitrary `DC ZVA` granule `g`, and `0 ≤ n ≤ 2 ^ 24`. -/
public theorem memsetZero_reachesEff_ct_at {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {g : AsmCore.CacheLineSize}
    {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1.truncate 32 = 0#32)
    (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn g ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn g ∗ ctTraceOwn (ct0 ++ memsetZeroCtDeltaAt g base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) := by
  have h := memset_reachesEff_ct_at (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
    (rb := rb) (g := g) (ct0 := ct0) hbase hn hx0 hx2
  have hz : decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32) = true := by rw [hx1]; rfl
  rw [hz] at h
  exact h

/-- Strict-`FEAT_DIT` CT contract for musl `memset(dstPtr, 0, n)` on 64-byte `DC ZVA` hardware
    (`zvaGranuleOwn .b64`) across arbitrary 4-byte-aligned `base`, arbitrary `dstPtr` alignment,
    and `0 ≤ n ≤ 2 ^ 24` (`0 B` stack). -/
public theorem memsetZero_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1.truncate 32 = 0#32)
    (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) :=
  memsetZero_reachesEff_ct_at (g := .b64) hbase hn hx0 hx1 hx2

/-- Alias for `memsetZero_reachesEff_ct` accepting `ptsToAny dstPtr n` and `rb.x1.truncate 32 = 0#32`. -/
public theorem memset_any_reachesEff_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1.truncate 32 = 0#32)
    (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜GprMaskEq 0xfff80000#32 rb rb' ∧ VregMaskEq calleeSavedVregMask rb rb' ∧
          rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗ ptsToAny dstPtr n) :=
  memsetZero_reachesEff_ct hbase hn hx0 hx1 hx2

/-- AAPCS64 `.sysv` `CalleeSavedPreservedFor` corollary for musl `memset(dstPtr, c, n)` for
    arbitrary `DC ZVA` granule `g : AsmCore.CacheLineSize`. -/
public theorem memset_ct_ok_at {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {g : AsmCore.CacheLineSize}
    {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn g ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn g ∗
        ctTraceOwn (ct0 ++ memsetCtDeltaAt g base dstPtr (decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32)) n) ∗
        (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb' ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n) := by
  have h := memset_reachesEff_ct_at (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
    (rb := rb) (g := g) (ct0 := ct0) hbase hn hx0 hx2
  refine h.conseq Entails.rfl ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
  refine sepExists_elim fun rb' => pure_sepConj_elim_left fun ⟨hm', hv', hx0'⟩ => ?_
  exact Entails.trans
    (pure_sepConj_intro_left ⟨calleeSavedPreservedFor_sysv_of_masks hm' hv', hx0'⟩ Entails.rfl)
    (sepExists_intro (Φ := fun r => ⌜CalleeSavedPreservedFor .sysv rb r ∧ r.x0 = dstPtr⌝ ∗ regsOwn r) rb')

/-- AAPCS64 `.sysv` `CalleeSavedPreservedFor` corollary for musl `memset(dstPtr, c, n)` on
    64-byte `DC ZVA` hardware (`zvaGranuleOwn .b64`). -/
public theorem memset_ct_ok {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗
        ctTraceOwn (ct0 ++ memsetCtDelta base dstPtr (decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32)) n) ∗
        (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb' ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n) :=
  memset_ct_ok_at (g := .b64) hbase hn hx0 hx2

/-- AAPCS64 `.sysv` `CalleeSavedPreservedFor` corollary for musl `memset(dstPtr, 0, n)` for
    arbitrary `DC ZVA` granule `g : AsmCore.CacheLineSize`. -/
public theorem memsetZero_ct_ok_at {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {g : AsmCore.CacheLineSize}
    {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1.truncate 32 = 0#32)
    (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn g ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn g ∗ ctTraceOwn (ct0 ++ memsetZeroCtDeltaAt g base dstPtr n) ∗
        (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb' ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n) := by
  have h := memset_ct_ok_at (onExit := onExit) (base := base) (dstPtr := dstPtr) (n := n)
    (rb := rb) (g := g) (ct0 := ct0) hbase hn hx0 hx2
  have hz : decide ((rb.x1.truncate 32 &&& 0xff#32) = 0#32) = true := by rw [hx1]; rfl
  rw [hz] at h
  exact h

/-- AAPCS64 `.sysv` `CalleeSavedPreservedFor` corollary for musl `memset(dstPtr, 0, n)` on
    64-byte `DC ZVA` hardware (`zvaGranuleOwn .b64`). -/
public theorem memsetZero_ct_ok {onExit : ProcessOutcome → List Effect → Prop}
    {base dstPtr : BitVec 64} {n : Nat} {rb : MachineRegs} {ct0 : List Effect}
    (hbase : base.toNat % 4 = 0) (hn : n ≤ 2 ^ 24)
    (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1.truncate 32 = 0#32)
    (hx2 : rb.x2 = BitVec.ofNat 64 n) :
    ReachesEffAt onExit base
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn ct0 ∗ regsOwn rb ∗ ptsToAny dstPtr n)
      rb.x30
      (ctCodeCtx base memsetWords ∗ zvaGranuleOwn .b64 ∗ ctTraceOwn (ct0 ++ memsetZeroCtDelta base dstPtr n) ∗
        (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb' ∧ rb'.x0 = dstPtr⌝ ∗ regsOwn rb') ∗
        ptsToAny dstPtr n) :=
  memsetZero_ct_ok_at (g := .b64) hbase hn hx0 hx1 hx2

end VerifiedLibraries.Musl.Ct
