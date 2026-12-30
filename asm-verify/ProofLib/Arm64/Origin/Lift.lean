/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA
public import Specs.Dsl.Core
public import Specs.Dsl.Linux
public import Specs.Dsl.Ct
public import ProofLib.Arm64.Origin.Domain
public import ProofLib.Arm64.Origin.StepDefs
public import ProofLib.Arm64.Origin.CfgCheck
import ProofLib.Arm64.Origin.StepSound

/-!
# Certified Read-Only Base-Origin Lifting (`ProofLib.Arm64.Origin.Lift`)

- **Role:** Untrusted multi-step lifting and separation-logic auto-framing metatheory
  (`0` TCB, imports `StepSound` privately so proof internals stay outside downstream `.olean` cones).
- **Main results:**
  1. `OriginCodeRegion` & `ExecUntilRet.origin_preserves` / `ExecUntilRet.origin_preserves_auto` /
     `ExecUntilRet.origin_preserves_bytes`: any verified execution inside a certified code region
     modifies memory strictly inside `inWritePolicy policy s0 base` and preserves all permissions
     (`MemPermsAgree`).
  2. `stepReaches_origin_of_blocked_ret`: lifts standard `StepReaches` to `ExecUntilRet` when
     the return address is non-executable / unfetchable.
  3. `CoversRw` & `DomSub` separation-logic combinators plus `sepProp_update_writable_auto_frame`,
     `sepProp_readonly_auto_frame`, and `sepProp_stack_readonly_auto_frame`: automatically
     reconstructs read-only inputs (`pointsToBytes`, `pointsToBytesRO`, `memRegionRO`, `.rodata`)
     and arbitrary caller frames `R` across certified execution.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Origin

open _root_.Arm64
open scoped Specs.Dsl

/-! ## 1. Code Region Stability (`OriginCodeRegion`) -/

/-- A 4-byte-aligned executable word array `ws` mapped `Perm.rx` and I-cache `.synced` at `base`
    in memory `m` and instruction cache `ic`. -/
structure OriginCodeRegion {VmExt : Type} (base : BitVec 64) (ws : Array (BitVec 32))
    (m : Mem VmExt) (ic : BitVec 64 → ICacheState) : Prop where
  aligned : base.toNat % 4 = 0
  small : ws.size < 2 ^ 60
  loaded : ∀ (i : Nat) (hi : i < ws.size),
    let a := base + BitVec.ofNat 64 (4 * i)
    (∀ k : Nat, k < 4 → m.perm (a + BitVec.ofNat 64 k) = some Perm.rx ∧
      ic (a + BitVec.ofNat 64 k) = .synced) ∧
    m.read32 a = ws[i]

theorem aligned_slot_mod4 {base : BitVec 64} (halign : base.toNat % 4 = 0) (i : Nat) :
    (base + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 := by
  have h : (base + BitVec.ofNat 64 (4 * i)).toNat = (base.toNat + (4 * i) % 2 ^ 64) % 2 ^ 64 := by
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [h]
  omega

private theorem allPerm_exec_4 {VmExt : Type} {m : Mem VmExt} {a : BitVec 64}
    (h : ∀ k : Nat, k < 4 → m.perm (a + BitVec.ofNat 64 k) = some Perm.rx) :
    m.canExec a 4 = true := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [BitVec.add_zero] at h0
  have ha1 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have ha2 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  simp only [Mem.canExec, Mem.allPerm]
  change ((m.perm a).x && ((m.perm (a + 1#64)).x && ((m.perm (a + 1#64 + 1#64)).x && ((m.perm (a + 1#64 + 1#64 + 1#64)).x && true)))) = true
  rw [h0, h1, ha1, h2, ha2, h3]
  rfl

private theorem allIcacheSynced_4 {OsExt VmExt : Type} {s : CpuState OsExt VmExt} {a : BitVec 64}
    (h : ∀ k : Nat, k < 4 → s.icache (a + BitVec.ofNat 64 k) = .synced) :
    s.allIcacheSynced a 4 = true := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [BitVec.add_zero] at h0
  have ha1 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have ha2 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  simp only [CpuState.allIcacheSynced]
  rw [h0, h1, ha1, h2, ha2, h3]
  rfl

theorem OriginCodeRegion.fetchState_eq {OsExt VmExt : Type}
    {base : BitVec 64} {ws : Array (BitVec 32)} {s : CpuState OsExt VmExt}
    (hreg : OriginCodeRegion base ws s.mem s.icache)
    (prog : CpuProgram OsExt VmExt)
    {i : Nat} (hi : i < ws.size) (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    prog.fetchState s = decode ws[i] := by
  obtain ⟨hbytes, hword⟩ := hreg.loaded i hi
  have hmod : (base + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 := aligned_slot_mod4 hreg.aligned i
  have hsync : s.allIcacheSynced (base + BitVec.ofNat 64 (4 * i)) 4 = true :=
    allIcacheSynced_4 (fun k hk => (hbytes k hk).2)
  have hexec : s.mem.canExec (base + BitVec.ofNat 64 (4 * i)) 4 = true :=
    allPerm_exec_4 (fun k hk => (hbytes k hk).1)
  unfold CpuProgram.fetchState CpuProgram.fetchMem
  rw [hpc, hsync, hexec, hword]
  simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]

theorem OriginCodeRegion.preserve_of_agree {VmExt : Type}
    {base : BitVec 64} {ws : Array (BitVec 32)} {W : BitVec 64 → Prop}
    {m0 m1 : Mem VmExt} {ic0 ic1 : BitVec 64 → ICacheState}
    (hreg : OriginCodeRegion base ws m0 ic0)
    (hcells : MemCellsAgreeOutside W m0 m1)
    (hrxDisj : ∀ a, W a → m0.perm a ≠ some Perm.rx)
    (hic : ∀ a, ic0 a = .synced → ic1 a = .synced) :
    OriginCodeRegion base ws m1 ic1 where
  aligned := hreg.aligned
  small := hreg.small
  loaded i hi := by
    obtain ⟨hbytes, hword⟩ := hreg.loaded i hi
    refine ⟨fun k hk => ?_, ?_⟩
    · have hnotW : ¬ W ((base + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 k) :=
        fun hW => hrxDisj _ hW (hbytes k hk).1
      exact ⟨(memCellsAgreeOutside_perm hcells hnotW).trans (hbytes k hk).1,
        hic _ (hbytes k hk).2⟩
    · have hr : ∀ k : Nat, k < 4 →
          m1.read8 ((base + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 k) =
          m0.read8 ((base + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 k) := fun k hk =>
        memCellsAgreeOutside_read8 hcells (fun hW => hrxDisj _ hW (hbytes k hk).1)
      have hr0 : m1.read8 ((base + BitVec.ofNat 64 (4 * i)) + 0#64) = m0.read8 ((base + BitVec.ofNat 64 (4 * i)) + 0#64) := hr 0 (by omega)
      have hr1 : m1.read8 ((base + BitVec.ofNat 64 (4 * i)) + 1#64) = m0.read8 ((base + BitVec.ofNat 64 (4 * i)) + 1#64) := hr 1 (by omega)
      have hr2 : m1.read8 ((base + BitVec.ofNat 64 (4 * i)) + 2#64) = m0.read8 ((base + BitVec.ofNat 64 (4 * i)) + 2#64) := hr 2 (by omega)
      have hr3 : m1.read8 ((base + BitVec.ofNat 64 (4 * i)) + 3#64) = m0.read8 ((base + BitVec.ofNat 64 (4 * i)) + 3#64) := hr 3 (by omega)
      unfold Mem.read32
      rw [hr0, hr1, hr2, hr3]
      exact hword

private theorem bv_append4_eq_or (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0) =
      b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
      (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hj32 : j < 32 := hj
  have hcases : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) := by omega
  rcases hcases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h, hj32, show j < 16 by omega, show j < 24 by omega]
  · simp [hj32, show ¬ (j < 8) by omega, show j - 8 < 8 by omega,
      show j < 16 by omega, show j < 24 by omega, BitVec.getLsbD_of_ge b0 j (by omega)]
    intro _; omega
  · simp [hj32, show ¬ (j < 8) by omega, show ¬ (j < 16) by omega,
      show ¬ (j - 8 < 8) by omega, show j - 16 < 8 by omega, show j < 24 by omega,
      show j - 8 - 8 = j - 16 by omega,
      BitVec.getLsbD_of_ge b0 j (by omega), BitVec.getLsbD_of_ge b1 (j - 8) (by omega)]
    intro _; omega
  · simp [hj32, show ¬ (j < 8) by omega, show ¬ (j < 16) by omega, show ¬ (j < 24) by omega,
      show ¬ (j - 8 < 8) by omega, show ¬ (j - 16 < 8) by omega, show j - 24 < 8 by omega,
      show j - 8 - 8 = j - 16 by omega, show j - 16 - 8 = j - 24 by omega,
      BitVec.getLsbD_of_ge b0 j (by omega), BitVec.getLsbD_of_ge b1 (j - 8) (by omega),
      BitVec.getLsbD_of_ge b2 (j - 16) (by omega)]
    intro _; omega

private theorem bytesToWordList_length : ∀ (bs : List (BitVec 8)),
    (bytesToWordList bs).length = bs.length / 4
  | [] => by simp [bytesToWordList]
  | [_] => by simp [bytesToWordList]
  | [_, _] => by simp [bytesToWordList]
  | [_, _, _] => by simp [bytesToWordList]
  | _ :: _ :: _ :: _ :: rest => by
    simp [bytesToWordList, bytesToWordList_length rest]
    omega

private theorem bytesToWordList_getElem : ∀ (bs : List (BitVec 8)) (i : Nat)
    (hi : i < (bytesToWordList bs).length),
    let h0 : 4 * i < bs.length := by rw [bytesToWordList_length] at hi; omega
    let h1 : 4 * i + 1 < bs.length := by rw [bytesToWordList_length] at hi; omega
    let h2 : 4 * i + 2 < bs.length := by rw [bytesToWordList_length] at hi; omega
    let h3 : 4 * i + 3 < bs.length := by rw [bytesToWordList_length] at hi; omega
    (bytesToWordList bs)[i]'hi =
      (bs[4 * i]'h0).zeroExtend 32 |||
      ((bs[4 * i + 1]'h1).zeroExtend 32 <<< 8) |||
      ((bs[4 * i + 2]'h2).zeroExtend 32 <<< 16) |||
      ((bs[4 * i + 3]'h3).zeroExtend 32 <<< 24)
  | b0 :: b1 :: b2 :: b3 :: rest, 0, _ => by
    simp [bytesToWordList]
  | b0 :: b1 :: b2 :: b3 :: rest, i + 1, hi => by
    have hi' : i < (bytesToWordList rest).length := by
      simp [bytesToWordList] at hi; exact hi
    have ih := bytesToWordList_getElem rest i hi'
    simp only [bytesToWordList]
    have hcons : ∀ (k : Nat) (hk : k < rest.length),
        (b0 :: b1 :: b2 :: b3 :: rest)[k + 4]'(by simp; omega) = rest[k]'hk := fun _ _ => rfl
    have he0 : (b0 :: b1 :: b2 :: b3 :: rest)[4 * (i + 1)]'(by simp [bytesToWordList] at hi; rw [bytesToWordList_length] at hi; simp; omega) = rest[4 * i]'(by rw [bytesToWordList_length] at hi'; omega) := hcons (4 * i) _
    have he1 : (b0 :: b1 :: b2 :: b3 :: rest)[4 * (i + 1) + 1]'(by simp [bytesToWordList] at hi; rw [bytesToWordList_length] at hi; simp; omega) = rest[4 * i + 1]'(by rw [bytesToWordList_length] at hi'; omega) := hcons (4 * i + 1) _
    have he2 : (b0 :: b1 :: b2 :: b3 :: rest)[4 * (i + 1) + 2]'(by simp [bytesToWordList] at hi; rw [bytesToWordList_length] at hi; simp; omega) = rest[4 * i + 2]'(by rw [bytesToWordList_length] at hi'; omega) := hcons (4 * i + 2) _
    have he3 : (b0 :: b1 :: b2 :: b3 :: rest)[4 * (i + 1) + 3]'(by simp [bytesToWordList] at hi; rw [bytesToWordList_length] at hi; simp; omega) = rest[4 * i + 3]'(by rw [bytesToWordList_length] at hi'; omega) := hcons (4 * i + 3) _
    rw [List.getElem_cons_succ, he0, he1, he2, he3]
    exact ih

theorem OriginCodeRegion.of_codeBytesLoaded {codeLoaded : Memory → Prop}
    {base : BitVec 64} {bs : List (BitVec 8)} {s : State}
    (halign : base.toNat % 4 = 0)
    (hsmall : bs.length / 4 < 2 ^ 60)
    (himp : ∀ m, codeLoaded m → Specs.Dsl.CodeBytesLoaded base bs m)
    (hcl : codeLoaded s.mem)
    (hic : Specs.Dsl.CodeIcacheSynced codeLoaded s.icache) :
    OriginCodeRegion base (bytesToWordList bs).toArray s.mem s.icache where
  aligned := halign
  small := by simpa [bytesToWordList_length] using hsmall
  loaded i hi := by
    have hiL : i < (bytesToWordList bs).length := by simpa using hi
    have hlen : 4 * i + 3 < bs.length := by rw [bytesToWordList_length] at hiL; omega
    have hclB := himp s.mem hcl
    have hbyte : ∀ k : Nat, (hk : k < 4) →
        s.mem.perm ((base + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 k) = some Perm.rx ∧
        s.icache ((base + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 k) = .synced ∧
        s.mem.read8 ((base + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 k) = bs[4 * i + k]'(by omega) := by
      intro k hk
      have ha : (base + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (4 * i + k) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha]
      obtain ⟨hperm, _, hread⟩ := hclB (4 * i + k) (by omega)
      have hsync : s.icache (base + BitVec.ofNat 64 (4 * i + k)) = .synced :=
        hic _ (fun m hm => by
          have hp := (himp m hm (4 * i + k) (by omega)).1
          rw [hp]; rfl)
      exact ⟨hperm, hsync, hread⟩
    refine ⟨fun k hk => ⟨(hbyte k hk).1, (hbyte k hk).2.1⟩, ?_⟩
    have h0 : s.mem.read8 ((base + BitVec.ofNat 64 (4 * i)) + 0#64) = bs[4 * i]'(by omega) := (hbyte 0 (by omega)).2.2
    have h1 : s.mem.read8 ((base + BitVec.ofNat 64 (4 * i)) + 1#64) = bs[4 * i + 1]'(by omega) := (hbyte 1 (by omega)).2.2
    have h2 : s.mem.read8 ((base + BitVec.ofNat 64 (4 * i)) + 2#64) = bs[4 * i + 2]'(by omega) := (hbyte 2 (by omega)).2.2
    have h3 : s.mem.read8 ((base + BitVec.ofNat 64 (4 * i)) + 3#64) = bs[4 * i + 3]'(by omega) := (hbyte 3 (by omega)).2.2
    have hget := bytesToWordList_getElem bs i hiL
    unfold Mem.read32
    rw [h0, h1, h2, h3, bv_append4_eq_or]
    exact hget.symm

/-! ## 2. I-Cache Preservation Across Certified Instructions -/

private theorem icache_advancePC {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (a : BitVec 64) :
    s.advancePC.icache a = s.icache a := rfl

private theorem icache_setPC {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (pc a : BitVec 64) :
    (s.setPC pc).icache a = s.icache a := rfl

private theorem icache_setStatus {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (st : ExecStatus) (a : BitVec 64) :
    (s.setStatus st).icache a = s.icache a := rfl

private theorem icache_setPState {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) (a : BitVec 64) :
    (s.setPState ps).icache a = s.icache a := rfl

private theorem icache_storeMem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) (a : BitVec 64) :
    (s.storeMem m).icache a = s.icache a := rfl

private theorem icache_setExclMon {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (mon : Option ExclMonitor) (a : BitVec 64) :
    (s.setExclMon mon).icache a = s.icache a := rfl

private theorem icache_clearExclMon {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (a : BitVec 64) :
    s.clearExclMon.icache a = s.icache a := rfl

private theorem icache_orFpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (f : BitVec 32) (a : BitVec 64) :
    (s.orFpsr f).icache a = s.icache a := rfl

private theorem icache_setDit {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (b : Bool) (a : BitVec 64) :
    (s.setDit b).icache a = s.icache a := rfl

private theorem icache_writeReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (v a : BitVec 64) :
    (s.writeReg64 r v).icache a = s.icache a := by cases r <;> rfl

private theorem icache_writeReg {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (w : RegWidth) (r : Reg) (v a : BitVec 64) :
    (s.writeReg w r v).icache a = s.icache a := by cases w <;> cases r <;> rfl

private theorem icache_writeVReg128 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : VReg) (v : BitVec 128) (a : BitVec 64) :
    (s.writeVReg128 r v).icache a = s.icache a := rfl

private theorem icache_writeVReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : VReg) (v : BitVec 64) (a : BitVec 64) :
    (s.writeVReg64 r v).icache a = s.icache a := rfl

private theorem icache_writeVReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : VReg) (v : BitVec 32) (a : BitVec 64) :
    (s.writeVReg32 r v).icache a = s.icache a := rfl

private theorem icache_writeVReg16 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : VReg) (v : BitVec 16) (a : BitVec 64) :
    (s.writeVReg16 r v).icache a = s.icache a := rfl

private theorem icache_applyWb {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (wb : Option (Reg × BitVec 64)) (a : BitVec 64) :
    (match wb with | some (b, v) => s.writeReg64 b v | none => s).icache a = s.icache a := by
  cases wb with
  | none => rfl
  | some p => exact icache_writeReg64 s p.1 p.2 a

private theorem icache_ite_apply {OsExt VmExt : Type} (c : Bool) (t e : CpuState OsExt VmExt) (a : BitVec 64) :
    (if c then t else e).icache a = if c then t.icache a else e.icache a := by
  cases c <;> rfl

private theorem icache_dsb {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (a : BitVec 64)
    (h : s.icache a = .synced) : s.dsbIcache.icache a = .synced := by
  simp [CpuState.dsbIcache, h, ICacheState.onDsb]

private theorem icache_isb {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (a : BitVec 64)
    (h : s.icache a = .synced) : s.isbIcache.icache a = .synced := by
  simp [CpuState.isbIcache, h, ICacheState.onIsb]

private theorem icache_applySimdResult {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (rd : VReg)
    (res : Except String (BitVec 128)) (a : BitVec 64) :
    (applySimdResult s rd res).icache a = s.icache a := by
  cases res <;> rfl

private theorem icache_applySimdSatResult {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (rd : VReg)
    (res : Except String (BitVec 128)) (sat : Option (BitVec 32)) (a : BitVec 64) :
    (applySimdSatResult s rd res sat).icache a = s.icache a := by
  cases res <;> cases sat <;> rfl

private theorem icache_writeReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 32) (a : BitVec 64) :
    (s.writeReg32 r v).icache a = s.icache a := by cases r <;> rfl

private theorem icache_setFpcr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (v : BitVec 32) (a : BitVec 64) :
    (s.setFpcr v).icache a = s.icache a := rfl

private theorem icache_setFpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (v : BitVec 32) (a : BitVec 64) :
    (s.setFpsr v).icache a = s.icache a := rfl

private theorem icache_dsb_eq {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (a : BitVec 64) :
    s.dsbIcache.icache a = (s.icache a).onDsb := rfl

private theorem icache_isb_eq {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (a : BitVec 64) :
    s.isbIcache.icache a = (s.icache a).onIsb := rfl

private theorem icache_ite_prop_apply {OsExt VmExt : Type} (p : Prop) [Decidable p]
    (t e : CpuState OsExt VmExt) (a : BitVec 64) :
    (if p then t else e).icache a = if p then t.icache a else e.icache a := by
  split <;> rfl

private theorem execInstPure_icache_synced_of_check {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {inst : Instr} {eff : InstrEffect}
    (hchk : checkInstr policy abs inst = some eff)
    {s : CpuState OsExt VmExt} {a : BitVec 64} (h : s.icache a = .synced) :
    (execInstPure inst s).icache a = .synced := by
  cases inst
  all_goals
    first
    | (simp [checkInstr] at hchk; done)
    | (dsimp only [execInstPure];
       simp only [icache_applySimdResult, icache_applySimdSatResult,
         icache_advancePC, icache_setPC, icache_setStatus, icache_setPState, icache_storeMem,
         icache_setExclMon, icache_clearExclMon,
         icache_orFpsr, icache_setDit, icache_setFpcr, icache_setFpsr,
         icache_writeReg64, icache_writeReg32, icache_writeReg,
         icache_writeVReg128, icache_writeVReg64, icache_writeVReg32, icache_writeVReg16,
         icache_dsb_eq, icache_isb_eq, icache_ite_prop_apply,
         h, ICacheState.onDsb, ICacheState.onIsb, ite_self]; done)
    | (dsimp only [execInstPure];
       rw [icache_advancePC]; split <;> simp only [icache_setPState, icache_writeReg, h]; done)
    | (dsimp only [execInstPure];
       simp only [icache_ite_apply, icache_advancePC]
       split
       · split <;> simp only [icache_setPState, h]
       · simp only [icache_setPState, h])
    | (dsimp only [execInstPure];
       simp only [icache_ite_apply, icache_advancePC, icache_setStatus,
         icache_writeReg, icache_writeVReg128, h]
       cases (evalAddrMode s _).2 <;> simp only [icache_writeReg64, icache_storeMem, h, ite_self]; done)
    | (dsimp only [execInstPure];
       simp only [icache_ite_apply, icache_advancePC,
         icache_writeVReg128, h]
       cases (evalAddrMode s (.Offset _ _)).2 <;> simp only [icache_writeReg64, icache_storeMem, h, ite_self]; done)
    | (dsimp only [execInstPure];
       simp only [icache_applySimdSatResult, icache_advancePC, icache_writeVReg128,
         icache_ite_apply, h, ite_self]
       split
       · split <;> simp only [icache_applySimdSatResult, icache_advancePC, icache_writeVReg128, h]
       · rfl)

private theorem checkInstr_not_sve_lift {policy : WritePolicy} {abs : AbsState}
    {inst : Instr} {eff : InstrEffect} (h : checkInstr policy abs inst = some eff) :
    ∀ op, inst ≠ .sve op := by
  rintro op rfl
  simp [checkInstr] at h

private theorem isValidMovprfxTarget_false_of_not_sve (mp : PendingMovprfx) {inst : Instr}
    (h : ∀ op, inst ≠ .sve op) :
    Sve.isValidMovprfxTarget mp inst = false := by
  cases inst with
  | sve op => exact absurd rfl (h op)
  | _ => rfl

private theorem execInst_icache_synced_of_check {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {inst : Instr} {eff : InstrEffect}
    (hchk : checkInstr policy abs inst = some eff)
    {s s' : CpuState OsExt VmExt} {a : BitVec 64}
    (h : s.icache a = .synced)
    (hexec : (execInst inst s).Rel s') :
    s'.icache a = .synced := by
  unfold execInst at hexec
  cases hmp : s.sve.pendingMovprfx with
  | some mp =>
    rw [hmp] at hexec; dsimp only at hexec
    rw [isValidMovprfxTarget_false_of_not_sve mp (checkInstr_not_sve_lift hchk)] at hexec
    dsimp only [Bool.false_eq_true, ↓reduceIte, ExecResult.Rel] at hexec
    subst hexec
    exact h
  | none =>
    rw [hmp] at hexec; dsimp only at hexec
    have hdet : execInstCore inst s = .det (execInstPure inst s) := by
      unfold execInstCore
      split
      · exact absurd rfl (checkInstr_not_sve_lift hchk _)
      · rfl
    rw [hdet] at hexec
    dsimp only [ExecResult.Rel] at hexec
    subst hexec
    exact execInstPure_icache_synced_of_check hchk h

/-! ## 3. Multi-Step Certified Lifting (`ExecUntilRet`, `StepReaches`) -/

theorem step_iff_execInst {OsExt VmExt : Type} [VmMeta VmExt]
    {prog : CpuProgram OsExt VmExt} {s s' : CpuState OsExt VmExt} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchState s = some inst)
    (hne : inst ≠ .system false 0#16) :
    Step prog s s' ↔ (execInst inst s).Rel s' := by
  constructor
  · intro hstep
    cases hstep with
    | exec _ hf _ hexec =>
      rw [hfetch] at hf; cases hf; exact hexec
    | exec_svc _ hf _ _ =>
      rw [hfetch] at hf; cases hf; exact absurd rfl hne
    | exec_svc_movprfx _ hf _ =>
      rw [hfetch] at hf; cases hf; exact absurd rfl hne
    | halt_unmapped _ hf =>
      rw [hfetch] at hf; cases hf
  · intro hexec
    exact Step.exec hrun hfetch hne hexec

theorem step_iff_execInstPure {OsExt VmExt : Type} [VmMeta VmExt]
    {prog : CpuProgram OsExt VmExt} {s s' : CpuState OsExt VmExt} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchState s = some inst)
    (hne : inst ≠ .system false 0#16)
    (hmov : s.sve.pendingMovprfx = none)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    Step prog s s' ↔ s' = execInstPure inst s := by
  rw [step_iff_execInst hrun hfetch hne]
  unfold execInst
  rw [hmov, hdet]
  rfl

private theorem execInst_ret_total {OsExt VmExt : Type} [VmMeta VmExt]
    (rn : Reg) (s : CpuState OsExt VmExt) :
    ∃ s', (execInst (.ret rn) s).Rel s' := by
  unfold execInst
  cases s.sve.pendingMovprfx with
  | none => exact ⟨_, rfl⟩
  | some _ => exact ⟨_, rfl⟩

private theorem checkInstr_ne_svc {policy : WritePolicy} {abs : AbsState}
    {inst : Instr} {eff : InstrEffect} (h : checkInstr policy abs inst = some eff) :
    inst ≠ .system false 0#16 := by
  intro heq; subst heq; simp [checkInstr] at h

/-- Execution of a single subroutine under `prog` stopping immediately upon returning via `RET`
    (or terminating early with `done`). Unlike raw `StepReaches`, `ExecUntilRet` never steps past
    the subroutine's own `RET` into caller code even when `s0.lr` happens to alias the function's
    code region. -/
inductive ExecUntilRet {OsExt VmExt : Type} [VmMeta VmExt]
    (prog : CpuProgram OsExt VmExt) (done : CpuState OsExt VmExt → Prop) :
    CpuState OsExt VmExt → Prop where
  | here {s : CpuState OsExt VmExt} (hdone : done s) :
      ExecUntilRet prog done s
  | step {s : CpuState OsExt VmExt}
      (hrun : s.status = .Running)
      (hnotRet : ∀ rn : Reg, prog.fetchState s ≠ some (.ret rn))
      (hprog : ∃ s', Step prog s s')
      (hnext : ∀ s', Step prog s s' → ExecUntilRet prog done s') :
      ExecUntilRet prog done s
  | stepRet {s : CpuState OsExt VmExt} {rn : Reg}
      (hrun : s.status = .Running)
      (hfetch : prog.fetchState s = some (.ret rn))
      (hdone : ∀ s', Step prog s s' → done s') :
      ExecUntilRet prog done s

theorem ExecUntilRet.to_stepReaches {OsExt VmExt : Type} [VmMeta VmExt]
    {prog : CpuProgram OsExt VmExt} {done : CpuState OsExt VmExt → Prop}
    {s : CpuState OsExt VmExt} (h : ExecUntilRet prog done s) :
    StepReaches prog done s := by
  induction h with
  | here hdone => exact StepReaches.here hdone
  | step hrun _ hprog _ ih => exact StepReaches.step hrun hprog ih
  | stepRet hrun hfetch hdone =>
    rename_i sCur rn
    obtain ⟨s', hs'⟩ := execInst_ret_total rn sCur
    exact StepReaches.step hrun
      ⟨s', Step.exec hrun hfetch (by intro h; cases h) hs'⟩
      (fun s' hs' => StepReaches.here (hdone s' hs'))

/-- Helper: every step inside a certified `checkOriginInv` region stays within the invariant table,
    only mutates memory inside `inWritePolicy policy s0 base`, and preserves all permissions. -/
private theorem execUntilRet_origin_aux {OsExt VmExt : Type} [VmMeta VmExt]
    {prog : CpuProgram OsExt VmExt} {policy : WritePolicy}
    {base : BitVec 64} {ws : Array (BitVec 32)} {inv : Array (Option AbsState)}
    {entryIdx : Nat} {entryAbs : AbsState}
    {s0 : CpuState OsExt VmExt} {done : CpuState OsExt VmExt → Prop}
    (hinvOk : checkOriginInv policy ws entryIdx entryAbs inv = true)
    (huntag : PolicyUntagged policy s0 base)
    (hrxDisj : ∀ a, inWritePolicy policy s0 base a → s0.mem.perm a ≠ some Perm.rx) :
    ∀ {s : CpuState OsExt VmExt}, ExecUntilRet prog done s →
    ∀ {i : Nat} {abs : AbsState},
      i < ws.size →
      inv[i]? = some (some abs) →
      s.pc = base + BitVec.ofNat 64 (4 * i) →
      OriginStateRel s0 base abs s →
      OriginCodeRegion base ws s.mem s.icache →
      MemCellsAgreeOutside (inWritePolicy policy s0 base) s0.mem s.mem →
      MemPermsAgree s0.mem s.mem →
      StepReaches prog (fun sf =>
        done sf ∧
        MemCellsAgreeOutside (inWritePolicy policy s0 base) s0.mem sf.mem ∧
        MemPermsAgree s0.mem sf.mem) s := by
  intro s hexec
  induction hexec with
  | here hdone =>
    intro _ _ _ _ _ _ _ hcells hperm
    exact StepReaches.here ⟨hdone, hcells, hperm⟩
  | step hrun hnotRet hprog hnext ih =>
    rename_i sCur
    intro i abs hi hinv hpc hrel hreg hcells hperm
    have hslot := checkOriginInv_slot hinvOk hi hinv
    unfold checkSlot at hslot
    have hwsGet : ws[i]? = some ws[i] := Array.getElem?_eq_getElem hi
    rw [hwsGet] at hslot; dsimp only at hslot
    cases hdec : decode ws[i] with
    | none => simp [hdec] at hslot
    | some inst =>
      rw [hdec] at hslot; dsimp only at hslot
      cases hchk : checkInstr policy abs inst with
      | none => simp [hchk] at hslot
      | some eff =>
        rw [hchk] at hslot; dsimp only at hslot
        have hfetch : prog.fetchState sCur = some inst := (hreg.fetchState_eq prog hi hpc).trans hdec
        have hneSvc := checkInstr_ne_svc hchk
        refine StepReaches.step hrun hprog (fun s' hs' => ?_)
        have hexec : (execInst inst sCur).Rel s' := (step_iff_execInst hrun hfetch hneSvc).mp hs'
        obtain ⟨hcells1, hperm1, hpost⟩ := checkInstr_sound_execInst hchk hrel huntag hexec
        have hcells' : MemCellsAgreeOutside (inWritePolicy policy s0 base) s0.mem s'.mem :=
          memCellsAgreeOutside_trans hcells hcells1
        have hperm' : MemPermsAgree s0.mem s'.mem :=
          memPermsAgree_trans hperm hperm1
        have hrxCur : ∀ a, inWritePolicy policy s0 base a → sCur.mem.perm a ≠ some Perm.rx := by
          intro a hW; rw [(hperm a).1]; exact hrxDisj a hW
        have hreg' : OriginCodeRegion base ws s'.mem s'.icache :=
          hreg.preserve_of_agree hcells1 hrxCur (fun a ha => execInst_icache_synced_of_check hchk ha hexec)
        by_cases hrun' : s'.status = .Running
        · have hp := hpost hrun'
          cases eff with
          | fallthrough abs' =>
            dsimp only [StepPostRel] at hp
            dsimp only at hslot
            simp only [checkEdge] at hslot
            cases hni : inv[i + 1]? with
            | none => simp [hni] at hslot
            | some oabs =>
              cases oabs with
              | none => simp [hni] at hslot
              | some absN =>
                simp only [hni] at hslot
                have hlt : i + 1 < ws.size := by
                  have hsz := (checkOriginInv_entry hinvOk).1
                  have : i + 1 < inv.size := Classical.byContradiction fun hge => by
                    rw [Array.getElem?_eq_none (by omega)] at hni; cases hni
                  omega
                have hpc' : s'.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := by
                  rw [hp.1, hpc, fallthrough_pc_eq]
                exact ih s' hs' hlt hni hpc' (OriginStateRel.weaken hslot hp.2) hreg' hcells' hperm'
          | jump off abs' =>
            dsimp only [StepPostRel] at hp
            dsimp only at hslot
            cases htgt : targetIdx? ws.size i off with
            | none => simp [htgt] at hslot
            | some j =>
              rw [htgt] at hslot; dsimp only at hslot
              obtain ⟨hjLt, hjPc⟩ := targetIdx?_sound htgt base
              simp only [checkEdge] at hslot
              cases hnj : inv[j]? with
              | none => simp [hnj] at hslot
              | some oabs =>
                cases oabs with
                | none => simp [hnj] at hslot
                | some absN =>
                  simp only [hnj] at hslot
                  have hpc' : s'.pc = base + BitVec.ofNat 64 (4 * j) := by
                    rw [hp.1, hpc, hjPc]
                  exact ih s' hs' hjLt hnj hpc' (OriginStateRel.weaken hslot hp.2) hreg' hcells' hperm'
          | condBranch off absT absF =>
            dsimp only [StepPostRel] at hp
            dsimp only at hslot
            cases htgt : targetIdx? ws.size i off with
            | none => simp [htgt] at hslot
            | some j =>
              rw [htgt] at hslot; dsimp only at hslot
              simp only [Bool.and_eq_true] at hslot
              obtain ⟨hEdgeF, hEdgeT⟩ := hslot
              rcases hp with ⟨hpcT, hrelT⟩ | ⟨hpcF, hrelF⟩
              · obtain ⟨hjLt, hjPc⟩ := targetIdx?_sound htgt base
                simp only [checkEdge] at hEdgeT
                cases hnj : inv[j]? with
                | none => simp [hnj] at hEdgeT
                | some oabs =>
                  cases oabs with
                  | none => simp [hnj] at hEdgeT
                  | some absN =>
                    simp only [hnj] at hEdgeT
                    have hpc' : s'.pc = base + BitVec.ofNat 64 (4 * j) := by
                      rw [hpcT, hpc, hjPc]
                    exact ih s' hs' hjLt hnj hpc' (OriginStateRel.weaken hEdgeT hrelT) hreg' hcells' hperm'
              · simp only [checkEdge] at hEdgeF
                cases hni : inv[i + 1]? with
                | none => simp [hni] at hEdgeF
                | some oabs =>
                  cases oabs with
                  | none => simp [hni] at hEdgeF
                  | some absN =>
                    simp only [hni] at hEdgeF
                    have hlt : i + 1 < ws.size := by
                      have hsz := (checkOriginInv_entry hinvOk).1
                      have : i + 1 < inv.size := Classical.byContradiction fun hge => by
                        rw [Array.getElem?_eq_none (by omega)] at hni; cases hni
                      omega
                    have hpc' : s'.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := by
                      rw [hpcF, hpc, fallthrough_pc_eq]
                    exact ih s' hs' hlt hni hpc' (OriginStateRel.weaken hEdgeF hrelF) hreg' hcells' hperm'
          | ret =>
            -- Only `.ret rn` produces `InstrEffect.ret`, contradicting `hnotRet`
            have : ∃ rn, inst = .ret rn := by
              cases inst <;> (
                dsimp only [checkInstr] at hchk
                repeat (first | exact ⟨_, rfl⟩ | cases hchk | split at hchk))
            rcases this with ⟨rn, rfl⟩
            exact absurd hfetch (hnotRet rn)
        · -- Non-running state cannot take another step, so `hnext` must be `here`
          cases hnext _ hs' with
          | here hdone' => exact StepReaches.here ⟨hdone', hcells', hperm'⟩
          | step hrun2 _ _ _ => exact absurd hrun2 hrun'
          | stepRet hrun2 _ _ => exact absurd hrun2 hrun'
  | stepRet hrun hfetch hdone =>
    rename_i sCur rn
    intro i abs hi hinv hpc hrel hreg hcells hperm
    have hslot := checkOriginInv_slot hinvOk hi hinv
    unfold checkSlot at hslot
    have hwsGet : ws[i]? = some ws[i] := Array.getElem?_eq_getElem hi
    rw [hwsGet] at hslot; dsimp only at hslot
    have hdec : decode ws[i] = some (.ret rn) := (hreg.fetchState_eq prog hi hpc).symm.trans hfetch
    rw [hdec] at hslot; dsimp only at hslot
    cases hchk : checkInstr policy abs (.ret rn) with
    | none => simp [hchk] at hslot
    | some eff =>
      have hneSvc : Instr.ret rn ≠ .system false 0#16 := by intro h; cases h
      obtain ⟨sRet, hsRet⟩ := execInst_ret_total rn sCur
      refine StepReaches.step hrun ⟨sRet, Step.exec hrun hfetch hneSvc hsRet⟩ (fun s' hs' => ?_)
      have hexec : (execInst (.ret rn) sCur).Rel s' := (step_iff_execInst hrun hfetch hneSvc).mp hs'
      obtain ⟨hcells1, hperm1, _⟩ := checkInstr_sound_execInst hchk hrel huntag hexec
      have hcells' : MemCellsAgreeOutside (inWritePolicy policy s0 base) s0.mem s'.mem :=
        memCellsAgreeOutside_trans hcells hcells1
      have hperm' : MemPermsAgree s0.mem s'.mem :=
        memPermsAgree_trans hperm hperm1
      exact StepReaches.here ⟨hdone _ hs', hcells', hperm'⟩

/-- Master multi-step ISA-level certified read-only base-origin lifting theorem (explicit invariant). -/
theorem ExecUntilRet.origin_preserves {OsExt VmExt : Type} [VmMeta VmExt]
    {prog : CpuProgram OsExt VmExt} {policy : WritePolicy}
    {base : BitVec 64} {ws : Array (BitVec 32)} {inv : Array (Option AbsState)}
    {entryIdx : Nat} {entryAbs : AbsState}
    {s0 : CpuState OsExt VmExt} {done : CpuState OsExt VmExt → Prop}
    (hinvOk : checkOriginInv policy ws entryIdx entryAbs inv = true)
    (hreg : OriginCodeRegion base ws s0.mem s0.icache)
    (hpc : s0.pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hrel0 : OriginStateRel s0 base entryAbs s0)
    (huntag : PolicyUntagged policy s0 base)
    (hrxDisj : ∀ a, inWritePolicy policy s0 base a → s0.mem.perm a ≠ some Perm.rx)
    (hexec : ExecUntilRet prog done s0) :
    StepReaches prog (fun sf =>
      done sf ∧
      MemCellsAgreeOutside (inWritePolicy policy s0 base) s0.mem sf.mem ∧
      MemPermsAgree s0.mem sf.mem) s0 := by
  obtain ⟨_, _, hentryLt, abs0, hinv0, hle0⟩ := checkOriginInv_entry hinvOk
  exact execUntilRet_origin_aux hinvOk huntag hrxDisj hexec hentryLt hinv0 hpc
    (OriginStateRel.weaken hle0 hrel0) hreg
    (memCellsAgreeOutside_refl _ _) (memPermsAgree_refl _)

/-- Master multi-step ISA-level certified read-only base-origin lifting theorem (auto-inferred CFG). -/
theorem ExecUntilRet.origin_preserves_auto {OsExt VmExt : Type} [VmMeta VmExt]
    {prog : CpuProgram OsExt VmExt} {policy : WritePolicy}
    {base : BitVec 64} {ws : Array (BitVec 32)}
    {entryIdx : Nat} {entryAbs : AbsState}
    {s0 : CpuState OsExt VmExt} {done : CpuState OsExt VmExt → Prop}
    (hchk : checkOriginAuto policy ws entryIdx entryAbs = true)
    (hreg : OriginCodeRegion base ws s0.mem s0.icache)
    (hpc : s0.pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hrel0 : OriginStateRel s0 base entryAbs s0)
    (huntag : PolicyUntagged policy s0 base)
    (hrxDisj : ∀ a, inWritePolicy policy s0 base a → s0.mem.perm a ≠ some Perm.rx)
    (hexec : ExecUntilRet prog done s0) :
    StepReaches prog (fun sf =>
      done sf ∧
      MemCellsAgreeOutside (inWritePolicy policy s0 base) s0.mem sf.mem ∧
      MemPermsAgree s0.mem sf.mem) s0 :=
  hexec.origin_preserves hchk hreg hpc hrel0 huntag hrxDisj

/-- Master multi-step ISA-level lifting theorem directly over raw ELF code bytes `bs`. -/
theorem ExecUntilRet.origin_preserves_bytes {prog : Program} {codeLoaded : Memory → Prop}
    {policy : WritePolicy} {base : BitVec 64} {bs : List (BitVec 8)}
    {entryIdx : Nat} {entryAbs : AbsState}
    {s0 : State} {done : State → Prop}
    (hchk : checkOriginBytes policy bs entryIdx entryAbs = true)
    (halign : base.toNat % 4 = 0)
    (hsmall : bs.length / 4 < 2 ^ 60)
    (himp : ∀ m, codeLoaded m → Specs.Dsl.CodeBytesLoaded base bs m)
    (hcl : codeLoaded s0.mem)
    (hic : Specs.Dsl.CodeIcacheSynced codeLoaded s0.icache)
    (hpc : s0.pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hrel0 : OriginStateRel s0 base entryAbs s0)
    (huntag : PolicyUntagged policy s0 base)
    (hrxDisj : ∀ a, inWritePolicy policy s0 base a → s0.mem.perm a ≠ some Perm.rx)
    (hexec : ExecUntilRet prog done s0) :
    StepReaches prog (fun sf =>
      done sf ∧
      MemCellsAgreeOutside (inWritePolicy policy s0 base) s0.mem sf.mem ∧
      MemPermsAgree s0.mem sf.mem) s0 := by
  simp only [checkOriginBytes, Bool.and_eq_true] at hchk
  exact hexec.origin_preserves_auto hchk.2
    (OriginCodeRegion.of_codeBytesLoaded halign hsmall himp hcl hic)
    hpc hrel0 huntag hrxDisj

/-- Lift standard `StepReaches` to `ExecUntilRet` whenever the return address cannot fetch an
    instruction (e.g., `lr = 1#64` or an unmapped/non-executable return sentinel) and `done`
    excludes `.Halted` states. -/
theorem execUntilRet_of_stepReaches_blocked_ret {OsExt VmExt : Type} [VmMeta VmExt]
    {prog : CpuProgram OsExt VmExt} {done : CpuState OsExt VmExt → Prop}
    (hnoHalt : ∀ st, st.status = .Halted → ¬ done st)
    (hretBlocked : ∀ st rn, st.status = .Running → prog.fetchState st = some (.ret rn) →
      prog.fetchState (execInstPure (.ret rn) st) = none) :
    ∀ {s : CpuState OsExt VmExt}, StepReaches prog done s → ExecUntilRet prog done s := by
  intro s hreach
  induction hreach with
  | here hdone => exact ExecUntilRet.here hdone
  | step hrun hprog hnext ih =>
    rename_i sCur
    cases hfetch : prog.fetchState sCur with
    | none =>
      exact ExecUntilRet.step hrun (fun rn h => by rw [hfetch] at h; cases h) hprog ih
    | some inst =>
      by_cases hret : ∃ rn : Reg, inst = .ret rn
      · rcases hret with ⟨rn, rfl⟩
        refine ExecUntilRet.stepRet hrun hfetch (fun s' hs' => ?_)
        have hneSvc : Instr.ret rn ≠ .system false 0#16 := by intro h; cases h
        have hexec : (execInst (.ret rn) sCur).Rel s' :=
          (step_iff_execInst hrun hfetch hneSvc).mp hs'
        unfold execInst at hexec
        cases hmp : sCur.sve.pendingMovprfx with
        | none =>
          rw [hmp] at hexec
          dsimp only [execInstCore, ExecResult.Rel] at hexec
          subst hexec
          cases hnext _ hs' with
          | here hdone' => exact hdone'
          | step hrun' _ hnext' =>
            have hnone := hretBlocked sCur rn hrun hfetch
            have hhaltStep : Step prog (execInstPure (.ret rn) sCur)
                ((execInstPure (.ret rn) sCur).setStatus .Halted) :=
              Step.halt_unmapped hrun' hnone
            cases hnext' _ hhaltStep with
            | here hdoneH => exact absurd hdoneH (hnoHalt _ rfl)
            | step hrunH _ _ => cases hrunH
        | some mp =>
          rw [hmp] at hexec
          dsimp only [Sve.isValidMovprfxTarget, Bool.false_eq_true, ↓reduceIte, ExecResult.Rel] at hexec
          subst hexec
          cases hnext _ hs' with
          | here hdone' => exact hdone'
          | step hrun' _ _ => cases hrun'
      · exact ExecUntilRet.step hrun (fun rn h => hret ⟨rn, by rw [hfetch] at h; cases h; rfl⟩) hprog ih

/-! ## 4. Separation-Logic Ownership & Auto-Framing (`CoversRw`, `DomSub`) -/

/-- Assertion `P` exclusively owns every byte in write region `W` as read-write (`.rw`):
    every heap `h` satisfying `P` assigns `some (.rw _)` to every `a` with `W a`.
    Consequently, ANY heap `h_rest` disjoint from `h` (including read-only `.ro` assertions,
    `.rodata`, and arbitrary caller frames `R`) has `h_rest.phys a = none` on all of `W`. -/
@[expose] def CoversRw (P : Specs.Dsl.SepProp) (W : BitVec 64 → Prop) : Prop :=
  ∀ h : Specs.Dsl.Heap, P.holds h → ∀ a : BitVec 64, W a → ∃ b : BitVec 8, h.phys a = some (.rw b)

/-- Assertion `Q` is purely physical and supported strictly inside `W`:
    every heap `h` satisfying `Q` has `h.phys a = none` outside `W` and no ghost state.
    Consequently, any heap satisfying `Q` is automatically disjoint from any frame disjoint
    from `W`. -/
@[expose] def DomSub (Q : Specs.Dsl.SepProp) (W : BitVec 64 → Prop) : Prop :=
  ∀ h : Specs.Dsl.Heap, Q.holds h →
    (∀ a : BitVec 64, ¬ W a → h.phys a = none) ∧
    (∀ γ, h.auth γ = none) ∧
    (∀ γ k, h.frag γ k = none)

theorem coversRw_false (P : Specs.Dsl.SepProp) : CoversRw P (fun _ => False) :=
  fun _ _ _ h => False.elim h

theorem coversRw_mono {P : Specs.Dsl.SepProp} {W₁ W₂ : BitVec 64 → Prop}
    (h : CoversRw P W₂) (hsub : ∀ a, W₁ a → W₂ a) : CoversRw P W₁ :=
  fun hp hP a ha => h hp hP a (hsub a ha)

theorem coversRw_sepConj_union {P₁ P₂ : Specs.Dsl.SepProp} {W₁ W₂ : BitVec 64 → Prop}
    (h1 : CoversRw P₁ W₁) (h2 : CoversRw P₂ W₂) :
    CoversRw (P₁ ∗ P₂) (fun a => W₁ a ∨ W₂ a) := by
  intro h ⟨h₁, h₂, hdisj, hunion, hP1, hP2⟩ a ha
  subst hunion
  rcases ha with ha1 | ha2
  · obtain ⟨b, hb⟩ := h1 h₁ hP1 a ha1
    exact ⟨b, by simp [Specs.Dsl.Heap.union, hb]⟩
  · obtain ⟨b, hb⟩ := h2 h₂ hP2 a ha2
    have hnone : h₁.phys a = none := by
      rcases hdisj.1 a with h | h | ⟨_, _, hro⟩
      · exact h
      · rw [hb] at h; cases h
      · rw [hb] at hro; cases hro
    exact ⟨b, by simp [Specs.Dsl.Heap.union, hnone, hb]⟩

theorem coversRw_sepConj_left {P₁ P₂ : Specs.Dsl.SepProp} {W : BitVec 64 → Prop}
    (h1 : CoversRw P₁ W) : CoversRw (P₁ ∗ P₂) W :=
  coversRw_mono (coversRw_sepConj_union h1 (coversRw_false P₂)) (fun _ h => Or.inl h)

theorem coversRw_sepConj_right {P₁ P₂ : Specs.Dsl.SepProp} {W : BitVec 64 → Prop}
    (h2 : CoversRw P₂ W) : CoversRw (P₁ ∗ P₂) W :=
  coversRw_mono (coversRw_sepConj_union (coversRw_false P₁) h2) (fun _ h => Or.inr h)

theorem coversRw_sepExists {α : Sort _} {P : α → Specs.Dsl.SepProp} {W : BitVec 64 → Prop}
    (h : ∀ x, CoversRw (P x) W) : CoversRw (Specs.Dsl.sepExists P) W :=
  fun hp ⟨x, hx⟩ a ha => h x hp hx a ha

theorem coversRw_pointsTo8 (a : BitVec 64) (v : BitVec 8) :
    CoversRw (a ↦₈ v) (fun x => x = a) := by
  intro h hh x hx
  subst hh; subst hx
  exact ⟨v, by simp [Specs.Dsl.Heap.singleton]⟩

theorem coversRw_pointsToBytes (base : BitVec 64) :
    ∀ (bs : List (BitVec 8)),
      CoversRw (base ↦ₛ bs) (fun a => ∃ k : Nat, k < bs.length ∧ a = base + BitVec.ofNat 64 k)
  | [] => fun _ _ _ ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
  | b :: bs => by
    intro h hh a ⟨k, hk, ha⟩
    rcases hh with ⟨h1, h2, hdisj, hunion, hh1, hh2⟩
    subst hunion
    cases k with
    | zero =>
      subst ha
      have h0 : base + BitVec.ofNat 64 0 = base := by bv_omega
      rw [h0]
      obtain ⟨v, hv⟩ := coversRw_pointsTo8 base b h1 hh1 base rfl
      exact ⟨v, by simp [Specs.Dsl.Heap.union, hv]⟩
    | succ k' =>
      have hk' : k' < bs.length := by simpa using hk
      have ha' : a = (base + 1#64) + BitVec.ofNat 64 k' := by
        rw [ha, BitVec.add_assoc]; congr 1; bv_omega
      obtain ⟨v, hv⟩ := coversRw_pointsToBytes (base + 1#64) bs h2 hh2 a ⟨k', hk', ha'⟩
      have hnone : h1.phys a = none := by
        rcases hdisj.1 a with h | h | ⟨_, _, hro⟩
        · exact h
        · rw [hv] at h; cases h
        · rw [hv] at hro; cases hro
      exact ⟨v, by simp [Specs.Dsl.Heap.union, hnone, hv]⟩

theorem coversRw_pointsTo64 (base : BitVec 64) (v : BitVec 64) :
    CoversRw (base ↦₆₄ v) (fun a => ∃ k : Nat, k < 8 ∧ a = base + BitVec.ofNat 64 k) := by
  unfold Specs.Dsl.pointsTo64
  intro h hh a ⟨k, hk, ha⟩
  rcases hh with ⟨h0, r0, hd0, rfl, hp0, hr0⟩
  rcases hr0 with ⟨h1, r1, hd1, rfl, hp1, hr1⟩
  rcases hr1 with ⟨h2, r2, hd2, rfl, hp2, hr2⟩
  rcases hr2 with ⟨h3, r3, hd3, rfl, hp3, hr3⟩
  rcases hr3 with ⟨h4, r4, hd4, rfl, hp4, hr4⟩
  rcases hr4 with ⟨h5, r5, hd5, rfl, hp5, hr5⟩
  rcases hr5 with ⟨h6, h7, hd6, rfl, hp6, hp7⟩
  have hsingle : ∀ (i : Nat) (b : BitVec 8) (hi : Specs.Dsl.Heap),
      (Specs.Dsl.pointsTo8 (base + BitVec.ofNat 64 i) b).holds hi →
      hi.phys (base + BitVec.ofNat 64 i) = some (.rw b) := by
    intro i b hi hhi; subst hhi; simp [Specs.Dsl.Heap.singleton]
  have hunion_rw : ∀ {x y : Specs.Dsl.Heap} {addr : BitVec 64} {b : BitVec 8},
      x.Disjoint y → (x.phys addr = some (.rw b) ∨ y.phys addr = some (.rw b)) →
      (x.union y).phys addr = some (.rw b) := by
    intro x y addr b hd hor
    rcases hor with hx | hy
    · simp [Specs.Dsl.Heap.union, hx]
    · rcases hd.1 addr with h | h | ⟨_, _, hro⟩
      · simp [Specs.Dsl.Heap.union, h, hy]
      · rw [hy] at h; cases h
      · rw [hy] at hro; cases hro
  subst ha
  have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hkCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hunion_rw hd0 (Or.inl (hsingle 0 _ _ hp0))⟩
  · exact ⟨_, hunion_rw hd0 (Or.inr (hunion_rw hd1 (Or.inl (hsingle 1 _ _ hp1))))⟩
  · exact ⟨_, hunion_rw hd0 (Or.inr (hunion_rw hd1 (Or.inr (hunion_rw hd2 (Or.inl (hsingle 2 _ _ hp2))))))⟩
  · exact ⟨_, hunion_rw hd0 (Or.inr (hunion_rw hd1 (Or.inr (hunion_rw hd2 (Or.inr (hunion_rw hd3 (Or.inl (hsingle 3 _ _ hp3))))))))⟩
  · exact ⟨_, hunion_rw hd0 (Or.inr (hunion_rw hd1 (Or.inr (hunion_rw hd2 (Or.inr (hunion_rw hd3 (Or.inr (hunion_rw hd4 (Or.inl (hsingle 4 _ _ hp4))))))))))⟩
  · exact ⟨_, hunion_rw hd0 (Or.inr (hunion_rw hd1 (Or.inr (hunion_rw hd2 (Or.inr (hunion_rw hd3 (Or.inr (hunion_rw hd4 (Or.inr (hunion_rw hd5 (Or.inl (hsingle 5 _ _ hp5))))))))))))⟩
  · exact ⟨_, hunion_rw hd0 (Or.inr (hunion_rw hd1 (Or.inr (hunion_rw hd2 (Or.inr (hunion_rw hd3 (Or.inr (hunion_rw hd4 (Or.inr (hunion_rw hd5 (Or.inr (hunion_rw hd6 (Or.inl (hsingle 6 _ _ hp6))))))))))))))⟩
  · exact ⟨_, hunion_rw hd0 (Or.inr (hunion_rw hd1 (Or.inr (hunion_rw hd2 (Or.inr (hunion_rw hd3 (Or.inr (hunion_rw hd4 (Or.inr (hunion_rw hd5 (Or.inr (hunion_rw hd6 (Or.inr (hsingle 7 _ _ hp7))))))))))))))⟩

theorem coversRw_memRegion (base : BitVec 64) (len : Nat) :
    CoversRw (Specs.Dsl.memRegion base len) (Specs.Dsl.InRegion base len) := by
  intro h ⟨m, hm⟩ a ha
  subst hm
  exact ⟨m.read8 a, by simp [Specs.Dsl.regionHeap, ha]⟩

theorem coversRw_memRegion_offset (base : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    CoversRw (Specs.Dsl.memRegion base len)
      (fun a => ∃ k : Nat, k < len ∧ a = base + BitVec.ofNat 64 k) := by
  refine coversRw_mono (coversRw_memRegion base len) (fun a ⟨k, hk, ha⟩ => ?_)
  subst ha
  show ((base + BitVec.ofNat 64 k) - base).toNat < len
  have hsub : (base + BitVec.ofNat 64 k) - base = BitVec.ofNat 64 k := by bv_omega
  rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hk

theorem coversRw_stackFrame {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt)
    (len : Nat) (hlen : len ≤ 2 ^ 64) :
    CoversRw (Specs.Dsl.stackFrame s0 len)
      ((WriteRegion.fixed .sp (-(len : Int)) 0).mem s0 (0#64)) := by
  refine coversRw_mono (coversRw_memRegion (s0.sp - BitVec.ofNat 64 len) len) (fun a ha => ?_)
  rcases ha with ⟨d, hlo, hhi, rfl⟩
  show ((s0.sp + BitVec.ofInt 64 d) - (s0.sp - BitVec.ofNat 64 len)).toNat < len
  have hkNat : (d + (len : Int)).toNat < len := by omega
  have hEq : (s0.sp + BitVec.ofInt 64 d) - (s0.sp - BitVec.ofNat 64 len) =
      BitVec.ofNat 64 (d + (len : Int)).toNat := by
    have h1 : (s0.sp + BitVec.ofInt 64 d) - (s0.sp - BitVec.ofNat 64 len) =
        BitVec.ofInt 64 d + BitVec.ofNat 64 len := by bv_omega
    rw [h1]
    have h2 : BitVec.ofNat 64 len = BitVec.ofInt 64 (len : Int) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
    rw [h2, ← BitVec.ofInt_add]
    have hnn : 0 ≤ d + (len : Int) := by omega
    have h3 : (d + (len : Int)) = ((d + (len : Int)).toNat : Int) := by omega
    rw [h3]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hkNat

theorem coversRw_stackFrame_anyBase {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt)
    (codeBase : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    CoversRw (Specs.Dsl.stackFrame s0 len)
      ((WriteRegion.fixed .sp (-(len : Int)) 0).mem s0 codeBase) :=
  fun hp hP a ⟨d, hlo, hhi, ha⟩ => coversRw_stackFrame s0 len hlen hp hP a ⟨d, hlo, hhi, ha⟩

theorem coversRw_pointsToBytes_regFixed {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt)
    (codeBase : BitVec 64) (regIdx : BitVec 5) (bs : List (BitVec 8)) :
    CoversRw (s0.readReg64 (.gpr regIdx) ↦ₛ bs)
      ((WriteRegion.fixed (.reg regIdx) 0 (bs.length : Int)).mem s0 codeBase) := by
  refine coversRw_mono (coversRw_pointsToBytes (s0.readReg64 (.gpr regIdx)) bs) (fun a ha => ?_)
  rcases ha with ⟨d, hlo, hhi, rfl⟩
  refine ⟨d.toNat, by omega, ?_⟩
  have hEq : BitVec.ofInt 64 d = BitVec.ofNat 64 d.toNat := by
    have hnn : d = (d.toNat : Int) := by omega
    rw [hnn]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simpa [originBase] using congrArg (s0.readReg64 (.gpr regIdx) + ·) hEq

theorem coversRw_pointsToBytes_regLen {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt)
    (codeBase : BitVec 64) (regIdx lenReg : BitVec 5) (bs : List (BitVec 8))
    (hlen : bs.length = (s0.readReg64 (.gpr lenReg)).toNat) :
    CoversRw (s0.readReg64 (.gpr regIdx) ↦ₛ bs)
      ((WriteRegion.dyn (.reg regIdx) lenReg 1).mem s0 codeBase) := by
  refine coversRw_mono (coversRw_pointsToBytes (s0.readReg64 (.gpr regIdx)) bs) (fun a ha => ?_)
  rcases ha with ⟨k, hk, rfl⟩
  exact ⟨k, by omega, by simp [originBase]⟩

theorem coversRw_writePolicy_nil {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt)
    (codeBase : BitVec 64) (P : Specs.Dsl.SepProp) :
    CoversRw P (inWritePolicy [] s0 codeBase) :=
  fun _ _ _ ⟨_, hr, _⟩ => nomatch hr

theorem coversRw_writePolicy_cons {OsExt VmExt : Type} {s0 : CpuState OsExt VmExt}
    {codeBase : BitVec 64} {r : WriteRegion} {rs : WritePolicy}
    {P₁ P₂ : Specs.Dsl.SepProp}
    (h1 : CoversRw P₁ (r.mem s0 codeBase))
    (h2 : CoversRw P₂ (inWritePolicy rs s0 codeBase)) :
    CoversRw (P₁ ∗ P₂) (inWritePolicy (r :: rs) s0 codeBase) := by
  refine coversRw_mono (coversRw_sepConj_union h1 h2) (fun a ⟨r', hr', hmem⟩ => ?_)
  rcases List.mem_cons.mp hr' with rfl | htail
  · exact Or.inl hmem
  · exact Or.inr ⟨r', htail, hmem⟩

theorem domSub_emp (W : BitVec 64 → Prop) : DomSub Specs.Dsl.emp W := by
  intro h hh; subst hh; exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem domSub_pure (φ : Prop) (W : BitVec 64 → Prop) : DomSub (⌜φ⌝) W := by
  intro h ⟨hh, _⟩; subst hh; exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem domSub_mono {Q : Specs.Dsl.SepProp} {W₁ W₂ : BitVec 64 → Prop}
    (h : DomSub Q W₁) (hsub : ∀ a, W₁ a → W₂ a) : DomSub Q W₂ :=
  fun hp hQ => ⟨fun a hna => (h hp hQ).1 a (fun h1 => hna (hsub a h1)), (h hp hQ).2⟩

theorem domSub_sepConj {Q₁ Q₂ : Specs.Dsl.SepProp} {W : BitVec 64 → Prop}
    (h1 : DomSub Q₁ W) (h2 : DomSub Q₂ W) : DomSub (Q₁ ∗ Q₂) W := by
  intro h hh
  rcases hh with ⟨h₁, h₂, _, hunion, hQ1, hQ2⟩
  subst hunion
  obtain ⟨hp1, ha1, hf1⟩ := h1 h₁ hQ1
  obtain ⟨hp2, ha2, hf2⟩ := h2 h₂ hQ2
  refine ⟨fun a hna => ?_, fun γ => ?_, fun γ k => ?_⟩
  · simp [Specs.Dsl.Heap.union, hp1 a hna, hp2 a hna]
  · simp [Specs.Dsl.Heap.union, ha1 γ, ha2 γ]
  · simp [Specs.Dsl.Heap.union, hf1 γ k, hf2 γ k]

theorem domSub_sepExists {α : Sort _} {Q : α → Specs.Dsl.SepProp} {W : BitVec 64 → Prop}
    (h : ∀ x, DomSub (Q x) W) : DomSub (Specs.Dsl.sepExists Q) W :=
  fun hp ⟨x, hx⟩ => h x hp hx

theorem domSub_pointsTo8 {a : BitVec 64} {v : BitVec 8} {W : BitVec 64 → Prop} (ha : W a) :
    DomSub (a ↦₈ v) W := by
  intro h hh; subst hh
  refine ⟨fun x hnx => ?_, fun _ => rfl, fun _ _ => rfl⟩
  have hne : x ≠ a := fun h => hnx (h ▸ ha)
  simp [Specs.Dsl.Heap.singleton, hne]

theorem domSub_pointsToBytes (base : BitVec 64) {W : BitVec 64 → Prop} :
    ∀ (bs : List (BitVec 8)),
      (∀ k : Nat, k < bs.length → W (base + BitVec.ofNat 64 k)) →
      DomSub (base ↦ₛ bs) W
  | [], _ => domSub_emp W
  | b :: bs, hW =>
    domSub_sepConj
      (domSub_pointsTo8 (by simpa [BitVec.add_zero] using hW 0 (by simp)))
      (domSub_pointsToBytes (base + 1#64) bs (fun k hk => by
        have h := hW (k + 1) (by simpa using Nat.succ_lt_succ hk)
        have ha : (base + 1#64) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (k + 1) := by
          rw [BitVec.add_assoc]; congr 1; bv_omega
        rw [ha]; exact h))

theorem domSub_memRegion {base : BitVec 64} {len : Nat} {W : BitVec 64 → Prop}
    (hsub : ∀ a, Specs.Dsl.InRegion base len a → W a) :
    DomSub (Specs.Dsl.memRegion base len) W := by
  intro h ⟨m, hm⟩; subst hm
  refine ⟨fun a hna => ?_, fun _ => rfl, fun _ _ => rfl⟩
  have hnot : ¬ Specs.Dsl.InRegion base len a := fun hin => hna (hsub a hin)
  simp [Specs.Dsl.regionHeap, hnot]

theorem domSub_stackFrame {OsExt VmExt : Type} {s0 : CpuState OsExt VmExt}
    {codeBase : BitVec 64} {len : Nat} (hlen : len ≤ 2 ^ 63) :
    DomSub (Specs.Dsl.stackFrame s0 len)
      ((WriteRegion.fixed .sp (-(len : Int)) 0).mem s0 codeBase) := by
  refine domSub_memRegion (fun a hin => ?_)
  let k := (a - (s0.sp - BitVec.ofNat 64 len)).toNat
  have hk : k < len := hin
  refine ⟨(k : Int) - (len : Int), by omega, by omega, ?_⟩
  have haEq : a = (s0.sp - BitVec.ofNat 64 len) + BitVec.ofNat 64 k := by
    have : BitVec.ofNat 64 k = a - (s0.sp - BitVec.ofNat 64 len) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [this]; bv_omega
  rw [haEq]
  have hIntEq : BitVec.ofInt 64 ((k : Int) - (len : Int)) =
      BitVec.ofNat 64 k - BitVec.ofNat 64 len := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hkl : k < 2 ^ 64 := by omega
    have hll : len < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hkl, Nat.mod_eq_of_lt hll]
    have hmod : (((k : Int) - (len : Int)) % (2 ^ 64 : Int)) = (2 ^ 64 - len + k : Nat) := by omega
    omega
  simp only [originBase, hIntEq]
  bv_omega

theorem domSub_pointsToBytes_regFixed {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt)
    (codeBase : BitVec 64) (regIdx : BitVec 5) (bs : List (BitVec 8)) :
    DomSub (s0.readReg64 (.gpr regIdx) ↦ₛ bs)
      ((WriteRegion.fixed (.reg regIdx) 0 (bs.length : Int)).mem s0 codeBase) := by
  refine domSub_pointsToBytes (s0.readReg64 (.gpr regIdx)) bs (fun k hk => ?_)
  refine ⟨(k : Int), by omega, by omega, ?_⟩
  have hEq : BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  simp [originBase, hEq]

theorem domSub_pointsToBytes_regLen {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt)
    (codeBase : BitVec 64) (regIdx lenReg : BitVec 5) (bs : List (BitVec 8))
    (hlen : bs.length = (s0.readReg64 (.gpr lenReg)).toNat) :
    DomSub (s0.readReg64 (.gpr regIdx) ↦ₛ bs)
      ((WriteRegion.dyn (.reg regIdx) lenReg 1).mem s0 codeBase) := by
  refine domSub_pointsToBytes (s0.readReg64 (.gpr regIdx)) bs (fun k hk => ?_)
  exact ⟨k, by omega, by simp [originBase]⟩

/-! ## 5. Automatic `PolicyUntagged`, Code Disjointness, & Frame Reconstruction -/

/-- Under `UserVaMapped s0.mem`, any writable policy covered by `CoversRw P_w` is automatically
    canonical (< `2^48` < `2^55`), discharging `PolicyUntagged` with zero user proof. -/
theorem policyUntagged_of_coversRw_userVa {policy : WritePolicy} {s0 : State}
    {codeBase : BitVec 64} {P_w : Specs.Dsl.SepProp} {h_w : Specs.Dsl.Heap}
    (huva : Specs.Dsl.UserVaMapped s0.mem)
    (hcov : CoversRw P_w (inWritePolicy policy s0 codeBase))
    (hPw : P_w.holds h_w)
    (hmat : h_w.Matches s0.mem) :
    PolicyUntagged policy s0 codeBase := by
  refine policyUntagged_of_lt_2pow55 (fun a hW => ?_)
  obtain ⟨b, hb⟩ := hcov h_w hPw a hW
  have hperm := (hmat.1 a (.rw b) hb).2.1
  have hmap : (s0.mem.perm a).mapped = true := by rw [hperm]; rfl
  have hlt : a.toNat < USER_VA_LIMIT := huva a hmap
  have hlim : USER_VA_LIMIT < 2 ^ 55 := by decide
  omega

/-- Any writable region covered by `CoversRw P_w` has `Perm.rw ≠ Perm.rx` everywhere,
    automatically discharging code-region disjointness. -/
theorem rx_disjoint_of_coversRw {VmExt : Type} [VmMeta VmExt]
    {m : Mem VmExt} {W : BitVec 64 → Prop} {P_w : Specs.Dsl.SepProp} {h_w : Specs.Dsl.Heap}
    (hcov : CoversRw P_w W) (hPw : P_w.holds h_w) (hmat : h_w.Matches m) :
    ∀ a, W a → m.perm a ≠ some Perm.rx := by
  intro a hW
  obtain ⟨b, hb⟩ := hcov h_w hPw a hW
  have hperm := (hmat.1 a (.rw b) hb).2.1
  rw [hperm]
  decide

private theorem heap_matches_union_elim {VmExt : Type} [VmMeta VmExt]
    {h₁ h₂ : Specs.Dsl.Heap} {m : Mem VmExt}
    (hdisj : h₁.Disjoint h₂) (hmat : (h₁.union h₂).Matches m) :
    h₁.Matches m ∧ h₂.Matches m := by
  obtain ⟨hphys, hbound, hfragB, hcons⟩ := hmat
  have h1 : h₁.Matches m := by
    refine ⟨fun a c hc => hphys a c (by simp [Specs.Dsl.Heap.union, hc]), ?_, ?_, ?_⟩
    · rcases hbound with ⟨B, hB⟩
      refine ⟨B, fun γ hγ => ⟨?_, fun k => ?_⟩⟩
      · have := (hB γ hγ).1; simp only [Specs.Dsl.Heap.union] at this
        cases h : h₁.auth γ with | none => rfl | some _ => rw [h] at this; cases this
      · have := (hB γ hγ).2 k; simp only [Specs.Dsl.Heap.union] at this
        cases h : h₁.frag γ k with | none => rfl | some _ => rw [h] at this; cases this
    · intro γ; rcases hfragB γ with ⟨B, hB⟩
      refine ⟨B, fun k hk => ?_⟩
      have := hB k hk; simp only [Specs.Dsl.Heap.union] at this
      cases h : h₁.frag γ k with | none => rfl | some _ => rw [h] at this; cases this
    · intro γ am k v ha hf
      exact hcons γ am k v (by simp [Specs.Dsl.Heap.union, ha]) (by simp [Specs.Dsl.Heap.union, hf])
  have h2 : h₂.Matches m := by
    refine ⟨fun a c hc => ?_, ?_, ?_, ?_⟩
    · rcases hdisj.1 a with hnone | hnone2 | ⟨b, hro1, hro2⟩
      · exact hphys a c (by simp [Specs.Dsl.Heap.union, hnone, hc])
      · rw [hc] at hnone2; cases hnone2
      · rw [hro2] at hc; cases hc
        exact hphys a (.ro b) (by simp [Specs.Dsl.Heap.union, hro1])
    · rcases hbound with ⟨B, hB⟩
      refine ⟨B, fun γ hγ => ⟨?_, fun k => ?_⟩⟩
      · have := (hB γ hγ).1; simp only [Specs.Dsl.Heap.union] at this
        cases h : h₁.auth γ with
        | none => simpa [h] using this
        | some _ => rw [h] at this; cases this
      · have := (hB γ hγ).2 k; simp only [Specs.Dsl.Heap.union] at this
        cases h : h₁.frag γ k with
        | none => simpa [h] using this
        | some _ => rw [h] at this; cases this
    · intro γ; rcases hfragB γ with ⟨B, hB⟩
      refine ⟨B, fun k hk => ?_⟩
      have := hB k hk; simp only [Specs.Dsl.Heap.union] at this
      cases h : h₁.frag γ k with
      | none => simpa [h] using this
      | some _ => rw [h] at this; cases this
    · intro γ am k v ha hf
      have ha1 : h₁.auth γ = none := by
        rcases hdisj.2.1 γ with h | h
        · exact h
        · rw [ha] at h; cases h
      have hf1 : h₁.frag γ k = none := by
        rcases hdisj.2.2.1 γ k with h | h
        · exact h
        · rw [hf] at h; cases h
      exact hcons γ am k v (by simp [Specs.Dsl.Heap.union, ha1, ha]) (by simp [Specs.Dsl.Heap.union, hf1, hf])
  exact ⟨h1, h2⟩

private theorem heap_matches_union_intro {VmExt : Type} [VmMeta VmExt]
    {h₁ h₂ : Specs.Dsl.Heap} {m : Mem VmExt}
    (hdisj : h₁.Disjoint h₂) (hm1 : h₁.Matches m) (hm2 : h₂.Matches m) :
    (h₁.union h₂).Matches m := by
  refine ⟨fun a c hc => ?_, ?_, ?_, ?_⟩
  · simp only [Specs.Dsl.Heap.union] at hc
    cases h1 : h₁.phys a with
    | some c1 => rw [h1] at hc; cases hc; exact hm1.1 a c h1
    | none => rw [h1] at hc; exact hm2.1 a c hc
  · rcases hm1.2.1 with ⟨B1, hB1⟩
    rcases hm2.2.1 with ⟨B2, hB2⟩
    refine ⟨max B1 B2, fun γ hγ => ⟨?_, fun k => ?_⟩⟩
    · simp [Specs.Dsl.Heap.union, (hB1 γ (Nat.le_trans (Nat.le_max_left _ _) hγ)).1,
        (hB2 γ (Nat.le_trans (Nat.le_max_right _ _) hγ)).1]
    · simp [Specs.Dsl.Heap.union, (hB1 γ (Nat.le_trans (Nat.le_max_left _ _) hγ)).2 k,
        (hB2 γ (Nat.le_trans (Nat.le_max_right _ _) hγ)).2 k]
  · intro γ
    rcases hm1.2.2.1 γ with ⟨B1, hB1⟩
    rcases hm2.2.2.1 γ with ⟨B2, hB2⟩
    refine ⟨max B1 B2, fun k hk => ?_⟩
    simp [Specs.Dsl.Heap.union, hB1 k (Nat.le_trans (Nat.le_max_left _ _) hk),
      hB2 k (Nat.le_trans (Nat.le_max_right _ _) hk)]
  · intro γ am k v ha hf
    simp only [Specs.Dsl.Heap.union] at ha hf
    cases ha1 : h₁.auth γ with
    | some am1 =>
      rw [ha1] at ha; cases ha
      cases hf1 : h₁.frag γ k with
      | some v1 => rw [hf1] at hf; cases hf; exact hm1.2.2.2 γ am k v ha1 hf1
      | none => rw [hf1] at hf; exact hdisj.2.2.2 γ am k v (Or.inl ⟨ha1, hf⟩)
    | none =>
      rw [ha1] at ha
      cases hf1 : h₁.frag γ k with
      | some v1 => rw [hf1] at hf; cases hf; exact hdisj.2.2.2 γ am k v (Or.inr ⟨ha, hf1⟩)
      | none => rw [hf1] at hf; exact hm2.2.2.2 γ am k v ha hf

private theorem heap_disjoint_symm {h₁ h₂ : Specs.Dsl.Heap} (h : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ => (h.2.1 γ).symm, fun γ k => (h.2.2.1 γ k).symm, fun γ m k v hor => h.2.2.2 γ m k v hor.symm⟩
  rcases h.1 a with h1 | h2 | ⟨b, hr1, hr2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, hr2, hr1⟩)

private theorem heap_disjoint_union_left {h₁ h₂ h₃ : Specs.Dsl.Heap}
    (h12 : h₁.Disjoint h₂) (h12_3 : (h₁.union h₂).Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ∧ h₂.Disjoint h₃ := by
  have h23 : h₂.Disjoint h₃ := by
    refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hor => ?_⟩
    · rcases h12_3.1 a with h12n | h3n | ⟨b, h12r, h3r⟩
      · simp only [Specs.Dsl.Heap.union] at h12n
        cases h1 : h₁.phys a with
        | none => rw [h1] at h12n; exact Or.inl h12n
        | some _ => rw [h1] at h12n; cases h12n
      · exact Or.inr (Or.inl h3n)
      · simp only [Specs.Dsl.Heap.union] at h12r
        cases h1 : h₁.phys a with
        | none => rw [h1] at h12r; exact Or.inr (Or.inr ⟨b, h12r, h3r⟩)
        | some c1 =>
          rw [h1] at h12r; cases h12r
          rcases h12.1 a with h1' | h2' | ⟨b', h1'r, h2'r⟩
          · rw [h1] at h1'; cases h1'
          · exact Or.inl h2'
          · rw [h1] at h1'r; cases h1'r; exact Or.inr (Or.inr ⟨b, h2'r, h3r⟩)
    · rcases h12_3.2.1 γ with h12n | h3n
      · simp only [Specs.Dsl.Heap.union] at h12n
        cases h1 : h₁.auth γ with
        | none => rw [h1] at h12n; exact Or.inl h12n
        | some _ => rw [h1] at h12n; cases h12n
      · exact Or.inr h3n
    · rcases h12_3.2.2.1 γ k with h12n | h3n
      · simp only [Specs.Dsl.Heap.union] at h12n
        cases h1 : h₁.frag γ k with
        | none => rw [h1] at h12n; exact Or.inl h12n
        | some _ => rw [h1] at h12n; cases h12n
      · exact Or.inr h3n
    · rcases hor with ⟨ha2, hf3⟩ | ⟨ha3, hf2⟩
      · have ha1 : h₁.auth γ = none := by
          rcases h12.2.1 γ with h | h
          · exact h
          · rw [ha2] at h; cases h
        exact h12_3.2.2.2 γ m k v (Or.inl ⟨by simp [Specs.Dsl.Heap.union, ha1, ha2], hf3⟩)
      · have hf1 : h₁.frag γ k = none := by
          rcases h12.2.2.1 γ k with h | h
          · exact h
          · rw [hf2] at h; cases h
        exact h12_3.2.2.2 γ m k v (Or.inr ⟨ha3, by simp [Specs.Dsl.Heap.union, hf1, hf2]⟩)
  have h1_23 : h₁.Disjoint (h₂.union h₃) := by
    refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hor => ?_⟩
    · cases h1 : h₁.phys a with
      | none => exact Or.inl rfl
      | some c1 =>
        have h2c : h₂.phys a = none ∨ (∃ b, c1 = .ro b ∧ h₂.phys a = some (.ro b)) := by
          rcases h12.1 a with h | h | ⟨b, hr1, hr2⟩
          · rw [h1] at h; cases h
          · exact Or.inl h
          · rw [h1] at hr1; cases hr1; exact Or.inr ⟨b, rfl, hr2⟩
        have h3c : h₃.phys a = none ∨ (∃ b, c1 = .ro b ∧ h₃.phys a = some (.ro b)) := by
          rcases h12_3.1 a with h | h | ⟨b, hr1, hr3⟩
          · simp [Specs.Dsl.Heap.union, h1] at h
          · exact Or.inl h
          · simp [Specs.Dsl.Heap.union, h1] at hr1; subst hr1; exact Or.inr ⟨b, rfl, hr3⟩
        rcases h2c with h2n | ⟨b, rfl, h2r⟩
        · rcases h3c with h3n | ⟨b, rfl, h3r⟩
          · exact Or.inr (Or.inl (by simp [Specs.Dsl.Heap.union, h2n, h3n]))
          · exact Or.inr (Or.inr ⟨b, rfl, by simp [Specs.Dsl.Heap.union, h2n, h3r]⟩)
        · exact Or.inr (Or.inr ⟨b, rfl, by simp [Specs.Dsl.Heap.union, h2r]⟩)
    · cases h1 : h₁.auth γ with
      | none => exact Or.inl rfl
      | some m1 =>
        have h2n : h₂.auth γ = none := by
          rcases h12.2.1 γ with h | h
          · rw [h1] at h; cases h
          · exact h
        have h3n : h₃.auth γ = none := by
          rcases h12_3.2.1 γ with h | h
          · simp [Specs.Dsl.Heap.union, h1] at h
          · exact h
        exact Or.inr (by simp [Specs.Dsl.Heap.union, h2n, h3n])
    · cases h1 : h₁.frag γ k with
      | none => exact Or.inl rfl
      | some v1 =>
        have h2n : h₂.frag γ k = none := by
          rcases h12.2.2.1 γ k with h | h
          · rw [h1] at h; cases h
          · exact h
        have h3n : h₃.frag γ k = none := by
          rcases h12_3.2.2.1 γ k with h | h
          · simp [Specs.Dsl.Heap.union, h1] at h
          · exact h
        exact Or.inr (by simp [Specs.Dsl.Heap.union, h2n, h3n])
    · rcases hor with ⟨ha1, hf23⟩ | ⟨ha23, hf1⟩
      · simp only [Specs.Dsl.Heap.union] at hf23
        cases hf2 : h₂.frag γ k with
        | some v2 => rw [hf2] at hf23; cases hf23; exact h12.2.2.2 γ m k v (Or.inl ⟨ha1, hf2⟩)
        | none => rw [hf2] at hf23; exact h12_3.2.2.2 γ m k v (Or.inl ⟨by simp [Specs.Dsl.Heap.union, ha1], hf23⟩)
      · simp only [Specs.Dsl.Heap.union] at ha23
        cases ha2 : h₂.auth γ with
        | some m2 => rw [ha2] at ha23; cases ha23; exact h12.2.2.2 γ m k v (Or.inr ⟨ha2, hf1⟩)
        | none => rw [ha2] at ha23; exact h12_3.2.2.2 γ m k v (Or.inr ⟨ha23, by simp [Specs.Dsl.Heap.union, hf1]⟩)
  exact ⟨h1_23, h23⟩

private theorem heap_union_assoc (h₁ h₂ h₃ : Specs.Dsl.Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  rcases h₁ with ⟨p1, a1, f1⟩
  rcases h₂ with ⟨p2, a2, f2⟩
  rcases h₃ with ⟨p3, a3, f3⟩
  simp only [Specs.Dsl.Heap.union]
  congr 1
  · funext a; cases p1 a <;> rfl
  · funext γ; cases a1 γ <;> rfl
  · funext γ k; cases f1 γ k <;> rfl

/-- Any heap `h_rest` disjoint from a `CoversRw P_w W` heap has `h_rest.phys a = none` on all of `W`
    and stays matching after any memory update satisfying `MemCellsAgreeOutside W m0 m1`. -/
theorem heap_matches_of_disjoint_coversRw {VmExt : Type} [VmMeta VmExt]
    {W : BitVec 64 → Prop} {P_w : Specs.Dsl.SepProp} {h_w h_rest : Specs.Dsl.Heap}
    {m0 m1 : Mem VmExt}
    (hcov : CoversRw P_w W) (hPw : P_w.holds h_w)
    (hdisj : h_w.Disjoint h_rest) (hmat0 : h_rest.Matches m0)
    (hcells : MemCellsAgreeOutside W m0 m1) :
    (∀ a, W a → h_rest.phys a = none) ∧ h_rest.Matches m1 := by
  have hnone : ∀ a, W a → h_rest.phys a = none := by
    intro a hW
    obtain ⟨b, hb⟩ := hcov h_w hPw a hW
    rcases hdisj.1 a with h1 | h2 | ⟨_, hro1, _⟩
    · rw [hb] at h1; cases h1
    · exact h2
    · rw [hb] at hro1; cases hro1
  refine ⟨hnone, fun a c hc => ?_, hmat0.2⟩
  have hnotW : ¬ W a := fun hW => by rw [hnone a hW] at hc; cases hc
  have hr := memCellsAgreeOutside_read8 hcells hnotW
  have hp := memCellsAgreeOutside_perm hcells hnotW
  have hv := memCellsAgreeOutside_vmMeta hcells hnotW
  have hm := hmat0.1 a c hc
  have hmr : m1.metaReadable a = m0.metaReadable a := by
    simp only [Mem.metaReadable]
    have hcEq := hcells a hnotW
    rw [hcEq]
  cases c with
  | rw b =>
    rcases hm with ⟨h1, h2, h3⟩
    exact ⟨hr.trans h1, hp.trans h2, hmr.trans h3⟩
  | ro b =>
    rcases hm with ⟨h1, h2, h3⟩
    exact ⟨hr.trans h1, hp ▸ h2, hmr.trans h3⟩
  | protNone =>
    rcases hm with ⟨h1, h2⟩
    exact ⟨hp.trans h1, hmr.trans h2⟩
  | lazy =>
    exact hp.trans hm

/-- **Automatic Writable-Update + Read-Only/Frame Reconstruction Theorem**:
    Given `m0 ⊨ (P_w ∗ P_ro) ∗ R`, where `P_w` covers all writable bytes `W` (`CoversRw P_w W`)
    and `Q_w` is supported inside `W` (`DomSub Q_w W`), any post-memory `m1` agreeing with `m0`
    outside `W` and satisfying `m1 ⊨ Q_w` AUTOMATICALLY satisfies `m1 ⊨ (Q_w ∗ P_ro) ∗ R`! -/
theorem sepProp_update_writable_auto_frame {VmExt : Type} [VmMeta VmExt]
    {W : BitVec 64 → Prop} {P_w Q_w P_ro R : Specs.Dsl.SepProp}
    {m0 m1 : Mem VmExt}
    (hcov : CoversRw P_w W)
    (hdom : DomSub Q_w W)
    (hpre : m0 ⊨ (P_w ∗ P_ro) ∗ R)
    (hcells : MemCellsAgreeOutside W m0 m1)
    (hpostW : m1 ⊨ Q_w) :
    m1 ⊨ (Q_w ∗ P_ro) ∗ R := by
  rcases hpre with ⟨h0, ⟨h_wr, h_R, hd_wr_R, rfl, ⟨h_w, h_ro, hd_w_ro, rfl, hPw, hPro⟩, hR⟩, hmat0⟩
  obtain ⟨hd_w_roR, hd_ro_R⟩ := heap_disjoint_union_left hd_w_ro hd_wr_R
  rw [heap_union_assoc] at hmat0
  obtain ⟨_, hmat_roR0⟩ := heap_matches_union_elim hd_w_roR hmat0
  obtain ⟨hnone_roR, hmat_roR1⟩ :=
    heap_matches_of_disjoint_coversRw hcov hPw hd_w_roR hmat_roR0 hcells
  rcases hpostW with ⟨h_qw, hQw, hmat_qw1⟩
  obtain ⟨hdom_phys, hdom_auth, hdom_frag⟩ := hdom h_qw hQw
  have hd_qw_roR : h_qw.Disjoint (h_ro.union h_R) := by
    refine ⟨fun a => ?_, fun γ => Or.inl (hdom_auth γ), fun γ k => Or.inl (hdom_frag γ k), fun γ m k v hor => ?_⟩
    · by_cases hW : W a
      · exact Or.inr (Or.inl (hnone_roR a hW))
      · exact Or.inl (hdom_phys a hW)
    · rcases hor with ⟨ha, _⟩ | ⟨_, hf⟩
      · rw [hdom_auth γ] at ha; cases ha
      · rw [hdom_frag γ k] at hf; cases hf
  have hmat_final : (h_qw.union (h_ro.union h_R)).Matches m1 :=
    heap_matches_union_intro hd_qw_roR hmat_qw1 hmat_roR1
  have hd_qw_ro : h_qw.Disjoint h_ro := by
    refine ⟨fun a => ?_, fun γ => Or.inl (hdom_auth γ), fun γ k => Or.inl (hdom_frag γ k), fun γ m k v hor => ?_⟩
    · by_cases hW : W a
      · have hn := hnone_roR a hW
        simp only [Specs.Dsl.Heap.union] at hn
        cases h : h_ro.phys a with
        | none => exact Or.inr (Or.inl rfl)
        | some _ => rw [h] at hn; cases hn
      · exact Or.inl (hdom_phys a hW)
    · rcases hor with ⟨ha, _⟩ | ⟨_, hf⟩
      · rw [hdom_auth γ] at ha; cases ha
      · rw [hdom_frag γ k] at hf; cases hf
  have hd_qwro_R : (h_qw.union h_ro).Disjoint h_R := by
    refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hor => ?_⟩
    · cases h1 : h_qw.phys a with
      | none =>
        rcases hd_ro_R.1 a with hr | hR' | ⟨b, hrr, hRr⟩
        · exact Or.inl (by simp [Specs.Dsl.Heap.union, h1, hr])
        · exact Or.inr (Or.inl hR')
        · exact Or.inr (Or.inr ⟨b, by simp [Specs.Dsl.Heap.union, h1, hrr], hRr⟩)
      | some _ =>
        have hW : W a := Classical.byContradiction fun hna => by rw [hdom_phys a hna] at h1; cases h1
        have hn := hnone_roR a hW
        simp only [Specs.Dsl.Heap.union] at hn
        cases hr : h_ro.phys a with
        | none => rw [hr] at hn; exact Or.inr (Or.inl hn)
        | some _ => rw [hr] at hn; cases hn
    · simp only [Specs.Dsl.Heap.union, hdom_auth]; exact hd_ro_R.2.1 γ
    · simp only [Specs.Dsl.Heap.union, hdom_frag]; exact hd_ro_R.2.2.1 γ k
    · simp only [Specs.Dsl.Heap.union, hdom_auth, hdom_frag] at hor
      exact hd_ro_R.2.2.2 γ m k v hor
  refine ⟨(h_qw.union h_ro).union h_R, ?_, by rw [heap_union_assoc]; exact hmat_final⟩
  exact ⟨h_qw.union h_ro, h_R, hd_qwro_R, rfl, ⟨h_qw, h_ro, hd_qw_ro, rfl, hQw, hPro⟩, hR⟩

/-- **Automatic Pure Read-Only Auto-Framing Theorem** (`policy = []`):
    if `MemCellsAgreeOutside (fun _ => False) m0 m1` (every byte of memory is unchanged),
    any assertion `P ∗ R` satisfied in `m0` holds verbatim in `m1`. -/
theorem sepProp_readonly_auto_frame {VmExt : Type} [VmMeta VmExt]
    {P R : Specs.Dsl.SepProp} {m0 m1 : Mem VmExt}
    (hpre : m0 ⊨ P ∗ R)
    (hcells : MemCellsAgreeOutside (fun _ => False) m0 m1) :
    m1 ⊨ P ∗ R := by
  have hmEq : m1 = m0 := by
    apply Mem.ext; funext a; exact hcells a False.elim
  rw [hmEq]; exact hpre

/-- Any `memRegion base len` satisfied in `m0` is automatically preserved in `m1` under
    `MemPermsAgree m0 m1` whenever `VmMeta.onWrite` preserves `readable` (true for both
    `Unit` and `LinuxVmMeta`). -/
theorem memRegion_preserve_of_permsAgree {VmExt : Type} [VmMeta VmExt]
    (hwrRead : ∀ v : VmExt, VmMeta.readable v = true → VmMeta.readable (VmMeta.onWrite v) = true)
    {base : BitVec 64} {len : Nat} {m0 m1 : Mem VmExt}
    (hpre : m0 ⊨ Specs.Dsl.memRegion base len)
    (hperm : MemPermsAgree m0 m1) :
    m1 ⊨ Specs.Dsl.memRegion base len := by
  rcases hpre with ⟨h, ⟨mW, rfl⟩, hmat⟩
  have hiter : ∀ (k : Nat) (v : VmExt), VmMeta.readable v = true →
      VmMeta.readable (iterOnWrite k v) = true := by
    intro k; induction k with
    | zero => intro v hv; exact hv
    | succ k ih => intro v hv; exact hwrRead _ (ih v hv)
  let mW1 : Mem Unit := ⟨fun a => some (some (Perm.rw, ()), m1.read8 a)⟩
  have hrEq : ∀ a, mW1.read8 a = m1.read8 a := fun a => rfl
  refine ⟨Specs.Dsl.regionHeap base len mW1, ⟨mW1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro a c hc
    simp only [Specs.Dsl.regionHeap] at hc
    by_cases hin : Specs.Dsl.InRegion base len a
    · simp only [hin, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      have hm0 := hmat.1 a (.rw (mW.read8 a)) (by simp [Specs.Dsl.regionHeap, hin])
      refine ⟨(hrEq a).symm, (hperm a).1.trans hm0.2.1, ?_⟩
      have hmr0 := hm0.2.2
      simp only [Mem.metaReadable] at hmr0 ⊢
      cases hc0 : m0.cells a with
      | none =>
        have hp0 := hm0.2.1
        simp [Mem.perm, hc0] at hp0
      | some p0 =>
        rcases p0 with ⟨opt0, b0⟩
        cases opt0 with
        | none =>
          have hp0 := hm0.2.1
          simp [Mem.perm, hc0] at hp0
        | some pv0 =>
          rw [hc0] at hmr0
          have hv0 : m0.vmMeta a = some pv0.2 := by simp [Mem.vmMeta, hc0]
          obtain ⟨k, hk⟩ := (hperm a).2 pv0.2 hv0
          have hperm1 : m1.perm a = some Perm.rw := (hperm a).1.trans hm0.2.1
          cases hc1 : m1.cells a with
          | none => simp [Mem.perm, hc1] at hperm1
          | some p1 =>
            rcases p1 with ⟨opt1, b1⟩
            cases opt1 with
            | none => simp [Mem.perm, hc1] at hperm1
            | some pv1 =>
              rcases pv1 with ⟨perm1, v1⟩
              have hvEq : v1 = iterOnWrite k pv0.2 := by
                have hv1 : m1.vmMeta a = some v1 := by simp [Mem.vmMeta, hc1]
                rw [hv1] at hk
                exact Option.some.inj hk
              dsimp only; rw [hvEq]
              exact hiter k pv0.2 hmr0
    · simp [hin] at hc
  · exact ⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  · exact fun _ => ⟨0, fun _ _ => rfl⟩
  · exact fun _ _ _ _ ha => nomatch ha

theorem linuxVmMeta_onWrite_readable (v : LinuxVmMeta) (_ : VmMeta.readable v = true) :
    VmMeta.readable (VmMeta.onWrite v) = true := rfl

theorem unitVmMeta_onWrite_readable (v : Unit) (_ : VmMeta.readable v = true) :
    VmMeta.readable (VmMeta.onWrite v) = true := rfl

/-- **Automatic Stack-Only Read-Only Function Auto-Framing Theorem**:
    for any function whose write policy is purely its downward stack frame
    `[.stack (-len) 0]`, given `m0 ⊨ (stackFrame s0 len ∗ P_ro) ∗ R`, `MemCellsAgreeOutside`,
    and `MemPermsAgree`, the ENTIRE post-memory assertion `(stackFrame s0 len ∗ P_ro) ∗ R`
    is discharged automatically — the proof only needs to establish the register return value! -/
theorem sepProp_stack_readonly_auto_frame {OsExt VmExt : Type} [VmMeta VmExt]
    (hwrRead : ∀ v : VmExt, VmMeta.readable v = true → VmMeta.readable (VmMeta.onWrite v) = true)
    {s0 : CpuState OsExt VmExt} {codeBase : BitVec 64} {len : Nat}
    (hlen : len ≤ 2 ^ 63)
    {P_ro R : Specs.Dsl.SepProp} {m0 m1 : Mem VmExt}
    (hpre : m0 ⊨ (Specs.Dsl.stackFrame s0 len ∗ P_ro) ∗ R)
    (hcells : MemCellsAgreeOutside (inWritePolicy [.fixed .sp (-(len : Int)) 0] s0 codeBase) m0 m1)
    (hperm : MemPermsAgree m0 m1) :
    m1 ⊨ (Specs.Dsl.stackFrame s0 len ∗ P_ro) ∗ R := by
  have hW_eq : inWritePolicy [.fixed .sp (-(len : Int)) 0] s0 codeBase =
      (WriteRegion.fixed .sp (-(len : Int)) 0).mem s0 codeBase := by
    funext a; simp [inWritePolicy]
  rw [hW_eq] at hcells
  have hpreStack : m0 ⊨ Specs.Dsl.stackFrame s0 len := by
    rcases hpre with ⟨h, ⟨h1, hR, hd1, rfl, ⟨hs, hro, hd2, rfl, hS, _⟩, _⟩, hmat⟩
    obtain ⟨hm1, _⟩ := heap_matches_union_elim hd1 hmat
    obtain ⟨hmS, _⟩ := heap_matches_union_elim hd2 hm1
    exact ⟨hs, hS, hmS⟩
  have hpostStack : m1 ⊨ Specs.Dsl.stackFrame s0 len :=
    memRegion_preserve_of_permsAgree hwrRead hpreStack hperm
  exact sepProp_update_writable_auto_frame
    (coversRw_stackFrame_anyBase s0 codeBase len (by omega))
    (domSub_stackFrame (s0 := s0) (codeBase := codeBase) hlen)
    hpre hcells hpostStack

end ProofLib.Arm64.Origin
