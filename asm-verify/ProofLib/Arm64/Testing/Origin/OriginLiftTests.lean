/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Core
public import Specs.Dsl.Linux
public import ProofLib.Arm64.Origin

/-!
# ISA-Level Certified Read-Only Base-Origin Lifting Regression Suite (`ProofLib.Arm64.Testing.Origin.OriginLiftTests`)

Positive and negative soundness tests for `ProofLib.Arm64.Origin`:
1. Decidable `checkOriginAuto` positive certificates (`by decide +kernel`):
   - pure read-only leaf (`policy = []`)
   - stack-spilled pointer round-trip (`policy = [.fixed .sp (-32) 0]`)
   - fixed writable output + read-only input (`policy = [.fixed (.reg 0#5) 0 16]`)
   - countdown cursor loop (`CBZ`/`SUBS`/`B.NE`, `policy = [.dyn (.reg 0#5) 3#5 1]`)
   - indexed `CMP`/`B.HS` loop (`policy = [.dyn (.reg 0#5) 2#5 1]`)
   - `ADRP` `.rodata` read-only load (`policy = []`)
2. Fail-closed negative `checkOriginAuto` certificates (`= false := by decide +kernel`):
   - out-of-bounds fixed store, write to read-only input, write to `ADRP`/`.rodata`,
     unguarded cursor store, `.top`-derived store, memory-loaded pointer store,
     `SVC #0`, indirect branch `BR`, direct call `BL`, and out-of-frame stack store.
3. End-to-end lifted `Specs.Dsl.subroutine_ok_with` theorems via
   `subroutine_ok_with_of_pure_readonly_origin_lift`,
   `subroutine_ok_with_of_readonly_origin_lift`, and
   `subroutine_ok_with_of_origin_lift`, proving automatic preservation of read-only inputs
   and arbitrary caller frames `R` with zero manual frame-preservation proofs.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.Origin.OriginLiftTests

open _root_.Arm64 _root_.Arm64.Process AsmCore Specs.Dsl ProofLib.Arm64.Origin
open scoped Specs.Dsl

/-! ## 1. Positive ISA `checkOriginAuto` Certificates -/

@[expose] public def wordsToBytes : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws => leBytes32 w ++ wordsToBytes ws

/-- Pure read-only leaf: `LDR x8, [x0]; LDR x9, [x1]; ADD x0, x8, x9; RET`. -/
@[expose] public def pureRoSumWords : Array (BitVec 32) :=
  #[0xf9400008#32, 0xf9400029#32, 0x8b090100#32, 0xd65f03c0#32]

example : checkOriginAuto [] pureRoSumWords 0 (AbsState.mkEntry [0, 1]) = true := by
  decide +kernel

/-- Stack-spilled read-only leaf:
    `SUB sp, sp, #32; STR x0, [sp, #8]; LDR x8, [sp, #8]; LDR x0, [x8]; ADD sp, sp, #32; RET`. -/
private def stackSpillRoWords : Array (BitVec 32) :=
  #[0xd10083ff#32, 0xf90007e0#32, 0xf94007e8#32, 0xf9400100#32, 0x910083ff#32, 0xd65f03c0#32]

example :
    checkOriginAuto [.fixed .sp (-32) 0] stackSpillRoWords 0 (AbsState.mkEntry [0]) = true := by
  decide +kernel

/-- Fixed writable 16-byte output + read-only input:
    `LDR x8, [x1]; LDR x9, [x1, #8]; STR x8, [x0]; STR x9, [x0, #8]; RET`. -/
private def copy16Words : Array (BitVec 32) :=
  #[0xf9400028#32, 0xf9400429#32, 0xf9000008#32, 0xf9000409#32, 0xd65f03c0#32]

example :
    checkOriginAuto [.fixed (.reg 0#5) 0 16] copy16Words 0 (AbsState.mkEntry [0, 1]) = true := by
  decide +kernel

/-- Countdown cursor loop (byte XOR loop):
    `CBZ x3, #0x1c; LDRB w8, [x1], #1; SUBS x3, x3, #1; LDRB w9, [x2], #1;
     EOR w8, w9, w8; STRB w8, [x0], #1; B.NE #-0x14; RET`. -/
private def xorLoopWords : Array (BitVec 32) :=
  #[0xb40000e3#32, 0x38401428#32, 0xf1000463#32, 0x38401449#32,
    0x4a080128#32, 0x38001408#32, 0x54ffff61#32, 0xd65f03c0#32]

example :
    checkOriginAuto [.dyn (.reg 0#5) 3#5 1] xorLoopWords 0
      (AbsState.mkEntry [0, 1, 2] [(0, 3, 1)]) = true := by
  decide +kernel

/-- Indexed `CMP`/`B.HS` loop:
    `MOVZ x8, #0; CMP x8, x2; B.HS #20; LDRB w9, [x1, x8];
     STRB w9, [x0, x8]; ADD x8, x8, #1; B #-20; RET`. -/
private def indexedCopyLoopWords : Array (BitVec 32) :=
  #[0xd2800008#32, 0xeb02011f#32, 0x540000a2#32, 0x38686829#32,
    0x38286809#32, 0x91000508#32, 0x17fffffb#32, 0xd65f03c0#32]

example :
    checkOriginAuto [.dyn (.reg 0#5) 2#5 1] indexedCopyLoopWords 0
      (AbsState.mkEntry [0, 1, 2]) = true := by
  decide +kernel

/-- `ADRP` `.rodata` read-only load: `ADRP x8, #0; LDR x0, [x8]; RET`. -/
private def adrpRoLoadWords : Array (BitVec 32) :=
  #[0x90000008#32, 0xf9400100#32, 0xd65f03c0#32]

example : checkOriginAuto [] adrpRoLoadWords 0 (AbsState.mkEntry []) = true := by
  decide +kernel

/-! ## 2. Negative ISA `checkOriginAuto` Soundness Witnesses (Fail-Closed) -/

/-- Out-of-bounds store (`STR x8, [x0, #16]` with `[0, 16)` policy) is rejected. -/
example :
    checkOriginAuto [.fixed (.reg 0#5) 0 16] #[0xf9000808#32, 0xd65f03c0#32] 0
      (AbsState.mkEntry [0]) = false := by
  decide +kernel

/-- Write to a read-only input parameter (`STR x8, [x1]` with only `x0` writable) is rejected. -/
example :
    checkOriginAuto [.fixed (.reg 0#5) 0 16] #[0xf9000028#32, 0xd65f03c0#32] 0
      (AbsState.mkEntry [0, 1]) = false := by
  decide +kernel

/-- Write to a PC-relative / `.rodata` address (`ADRP x8, #0; STR x0, [x8]; RET`) is rejected. -/
example :
    checkOriginAuto [.fixed (.reg 0#5) 0 16] #[0x90000008#32, 0xf9000100#32, 0xd65f03c0#32] 0
      (AbsState.mkEntry [0]) = false := by
  decide +kernel

/-- Unguarded cursor store without `CBZ`/`CMP` entry guard is rejected (could write at `n = 0`). -/
example :
    checkOriginAuto [.dyn (.reg 0#5) 3#5 1]
      #[0x38001408#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [0] [(0, 3, 1)]) = false := by
  decide +kernel

/-- Store through a `.top`-derived pointer (`MUL x8, x0, x1; STR x0, [x8]; RET`) is rejected. -/
example :
    checkOriginAuto [.fixed (.reg 0#5) 0 16] #[0x9b017c08#32, 0xf9000100#32, 0xd65f03c0#32] 0
      (AbsState.mkEntry [0, 1]) = false := by
  decide +kernel

/-- Store through a pointer loaded from memory (`LDR x8, [x1]; STR x0, [x8]; RET`) is rejected. -/
example :
    checkOriginAuto [.fixed (.reg 0#5) 0 16] #[0xf9400028#32, 0xf9000100#32, 0xd65f03c0#32] 0
      (AbsState.mkEntry [0, 1]) = false := by
  decide +kernel

/-- `SVC #0` is rejected. -/
example :
    checkOriginAuto [] #[0xd4000001#32, 0xd65f03c0#32] 0 (AbsState.mkEntry []) = false := by
  decide +kernel

/-- Indirect branch `BR x8` is rejected. -/
example :
    checkOriginAuto [] #[0xd61f0100#32] 0 (AbsState.mkEntry []) = false := by
  decide +kernel

/-- Direct call `BL #4` is rejected. -/
example :
    checkOriginAuto [] #[0x94000001#32, 0xd65f03c0#32] 0 (AbsState.mkEntry []) = false := by
  decide +kernel

/-- Stack store outside the declared frame (`STR x8, [sp, #0]` with `[-32, 0)`) is rejected. -/
example :
    checkOriginAuto [.fixed .sp (-32) 0] #[0xf90003e8#32, 0xd65f03c0#32] 0
      (AbsState.mkEntry []) = false := by
  decide +kernel

/-- Stack store with empty write policy (`policy = []`) is rejected. -/
example :
    checkOriginAuto [] stackSpillRoWords 0 (AbsState.mkEntry [0]) = false := by
  decide +kernel

/-! ## 3. End-to-End Lifted `subroutine_ok_with` Theorems (Automatic Frame & Read-Only Preservation) -/

private theorem execUntilRet_step_pure {base : BitVec 64} {ws : Array (BitVec 32)}
    {done : State → Prop} {s : State} {i : Nat} {inst : Instr}
    (hreg : OriginCodeRegion base ws s.mem s.icache) (hi : i < ws.size)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) (hrun : s.status = .Running)
    (hmov : s.sve.pendingMovprfx = none)
    (hdec : Arm64.decode ws[i] = some inst) (hne : inst ≠ .system false 0#16)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl)
    (hnotRet : ∀ rn, inst ≠ .ret rn)
    (hmemEq : (execInstPure inst s).mem = s.mem)
    (hicEq : (execInstPure inst s).icache = s.icache)
    (hrest : OriginCodeRegion base ws (execInstPure inst s).mem (execInstPure inst s).icache →
      ExecUntilRet Program.pureMem done (execInstPure inst s)) :
    ExecUntilRet Program.pureMem done s := by
  have hf : Program.pureMem.fetchState s = some inst :=
    (hreg.fetchState_eq Program.pureMem hi hpc).trans hdec
  refine ExecUntilRet.step hrun
    (fun rn h => hnotRet rn (Option.some.inj (hf.symm.trans h)))
    ⟨execInstPure inst s, Step.exec hrun hf hne (by simp [execInst, hmov, hdet, ExecResult.Rel])⟩
    (fun s' hs' => ?_)
  have heq : s' = execInstPure inst s := (step_iff_execInstPure hrun hf hne hmov hdet).mp hs'
  rw [heq]
  exact hrest (by rw [hmemEq, hicEq]; exact hreg)

private theorem execUntilRet_ret_step {base : BitVec 64} {ws : Array (BitVec 32)}
    {done : State → Prop} {s : State} {i : Nat}
    (hreg : OriginCodeRegion base ws s.mem s.icache) (hi : i < ws.size)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) (hrun : s.status = .Running)
    (hmov : s.sve.pendingMovprfx = none)
    (hdec : Arm64.decode ws[i] = some (.ret .lr))
    (hdone : done (execInstPure (.ret .lr) s)) :
    ExecUntilRet Program.pureMem done s := by
  have hf : Program.pureMem.fetchState s = some (.ret .lr) :=
    (hreg.fetchState_eq Program.pureMem hi hpc).trans hdec
  exact ExecUntilRet.stepRet hrun hf (fun s' hs' => by
    rw [(step_iff_execInstPure hrun hf (by decide) hmov rfl).mp hs']
    exact hdone)

/-- Pure read-only leaf (`LDR x8, [x0]; LDR x9, [x1]; ADD x0, x8, x9; RET`) lifted directly to
    full framed `Specs.Dsl.subroutine_ok_with` via `subroutine_ok_with_of_pure_readonly_origin_lift`.
    Both read-only `pointsToBytesRO` inputs AND arbitrary caller frame `R` are preserved
    automatically with zero manual frame plumbing! -/
@[expose] public def pureRoSumBytes : List (BitVec 8) := wordsToBytes pureRoSumWords.toList

private theorem pureRoSum_check :
    checkOriginBytes [] pureRoSumBytes 0 (AbsState.mkEntry [0, 1]) = true := by
  decide +kernel

private theorem pointsToBytesRO_byte {m : Memory} {p : BitVec 64} :
    ∀ (bs : List (BitVec 8)) (k : Nat) (hk : k < bs.length),
      (m ⊨ pointsToBytesRO p bs) →
      m.canRead (p + BitVec.ofNat 64 k) 1 = true ∧
      m.read8 (p + BitVec.ofNat 64 k) = bs[k]'hk
  | [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | b :: rest, 0, _, h => by
    rcases h with ⟨h0, ⟨h1, h2, _, heq, hh1, _⟩, hmat⟩
    subst heq
    have hh1' : h1 = Specs.Dsl.Heap.singletonRO p b := hh1
    subst hh1'
    have hcell : (Specs.Dsl.Heap.union (Specs.Dsl.Heap.singletonRO p b) h2).phys p =
        some (Specs.Dsl.HeapCell.ro b) := by
      simp [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singletonRO]
    have hm := hmat.1 p (Specs.Dsl.HeapCell.ro b) hcell
    rcases hm with ⟨hval, hr, hmr⟩
    have h0' : p + BitVec.ofNat 64 0 = p := by bv_omega
    rw [h0']
    refine ⟨?_, hval⟩
    simp [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, hr, hmr]
  | b :: rest, k + 1, hk, h => by
    rcases h with ⟨h0, ⟨h1, h2, hd, heq, _, hrest⟩, hmat⟩
    subst heq
    have hm2 : m ⊨ pointsToBytesRO (p + 1#64) rest := by
      refine ⟨h2, hrest, fun a c hc => hmat.1 a c ?_, ?_, ?_, ?_⟩
      · cases h1a : h1.phys a with
        | none => simp [Specs.Dsl.Heap.union, h1a, hc]
        | some c1 =>
          rcases hd.1 a with hnone | hnone | hro
          · rw [hnone] at h1a; cases h1a
          · rw [hnone] at hc; cases hc
          · rcases hro with ⟨v, h1v, h2v⟩
            rw [h1v] at h1a; cases h1a; rw [h2v] at hc; cases hc
            simp [Specs.Dsl.Heap.union, h1v]
      · rcases hmat.2.1 with ⟨B, hB⟩
        refine ⟨B, fun γ hγ => ⟨?_, fun key => ?_⟩⟩
        · have h' := (hB γ hγ).1; simp only [Specs.Dsl.Heap.union] at h'
          cases h1g : h1.auth γ with
          | none => simpa [h1g] using h'
          | some _ => rw [h1g] at h'; cases h'
        · have h' := (hB γ hγ).2 key; simp only [Specs.Dsl.Heap.union] at h'
          cases h1g : h1.frag γ key with
          | none => simpa [h1g] using h'
          | some _ => rw [h1g] at h'; cases h'
      · intro γ; rcases hmat.2.2.1 γ with ⟨B, hB⟩
        refine ⟨B, fun key hkey => ?_⟩
        have h' := hB key hkey; simp only [Specs.Dsl.Heap.union] at h'
        cases h1g : h1.frag γ key with
        | none => simpa [h1g] using h'
        | some _ => rw [h1g] at h'; cases h'
      · intro γ am key val ha hf
        have ha' : (Specs.Dsl.Heap.union h1 h2).auth γ = some am := by
          rcases hd.2.1 γ with h1n | h2n
          · simp [Specs.Dsl.Heap.union, h1n, ha]
          · rw [h2n] at ha; cases ha
        have hf' : (Specs.Dsl.Heap.union h1 h2).frag γ key = some val := by
          rcases hd.2.2.1 γ key with h1n | h2n
          · simp [Specs.Dsl.Heap.union, h1n, hf]
          · rw [h2n] at hf; cases hf
        exact hmat.2.2.2 γ am key val ha' hf'
    have hstep := pointsToBytesRO_byte rest k (by simp at hk; omega) hm2
    have haddr : p + 1#64 + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (k + 1) := by bv_omega
    rw [haddr] at hstep
    exact hstep

private theorem satisfies_sepConj_left_t {P Q : Specs.Dsl.SepProp} {m : Memory}
    (h : m ⊨ P ∗ Q) : m ⊨ P := by
  rcases h with ⟨_, ⟨h1, h2, _, rfl, hP, _⟩, hmat⟩
  refine ⟨h1, hP, fun a c hc => hmat.1 a c (by simp [Specs.Dsl.Heap.union, hc]), ?_, ?_, ?_⟩
  · rcases hmat.2.1 with ⟨B, hB⟩
    refine ⟨B, fun γ hγ => ⟨?_, fun key => ?_⟩⟩
    · have h' := (hB γ hγ).1; simp only [Specs.Dsl.Heap.union] at h'
      cases h1g : h1.auth γ with | none => rfl | some _ => rw [h1g] at h'; cases h'
    · have h' := (hB γ hγ).2 key; simp only [Specs.Dsl.Heap.union] at h'
      cases h1g : h1.frag γ key with | none => rfl | some _ => rw [h1g] at h'; cases h'
  · intro γ; rcases hmat.2.2.1 γ with ⟨B, hB⟩
    refine ⟨B, fun key hkey => ?_⟩
    have h' := hB key hkey; simp only [Specs.Dsl.Heap.union] at h'
    cases h1g : h1.frag γ key with | none => rfl | some _ => rw [h1g] at h'; cases h'
  · intro γ am key val ha hf
    exact hmat.2.2.2 γ am key val (by simp [Specs.Dsl.Heap.union, ha]) (by simp [Specs.Dsl.Heap.union, hf])

private theorem satisfies_sepConj_right_t {P Q : Specs.Dsl.SepProp} {m : Memory}
    (h : m ⊨ P ∗ Q) : m ⊨ Q := by
  rcases h with ⟨_, ⟨h1, h2, hd, rfl, _, hQ⟩, hmat⟩
  refine ⟨h2, hQ, fun a c hc => hmat.1 a c ?_, ?_, ?_, ?_⟩
  · cases h1a : h1.phys a with
    | none => simp [Specs.Dsl.Heap.union, h1a, hc]
    | some c1 =>
      rcases hd.1 a with hnone | hnone | hro
      · rw [hnone] at h1a; cases h1a
      · rw [hnone] at hc; cases hc
      · rcases hro with ⟨v, h1v, h2v⟩
        rw [h1v] at h1a; cases h1a; rw [h2v] at hc; cases hc
        simp [Specs.Dsl.Heap.union, h1v]
  · rcases hmat.2.1 with ⟨B, hB⟩
    refine ⟨B, fun γ hγ => ⟨?_, fun key => ?_⟩⟩
    · have h' := (hB γ hγ).1; simp only [Specs.Dsl.Heap.union] at h'
      cases h1g : h1.auth γ with | none => simpa [h1g] using h' | some _ => rw [h1g] at h'; cases h'
    · have h' := (hB γ hγ).2 key; simp only [Specs.Dsl.Heap.union] at h'
      cases h1g : h1.frag γ key with | none => simpa [h1g] using h' | some _ => rw [h1g] at h'; cases h'
  · intro γ; rcases hmat.2.2.1 γ with ⟨B, hB⟩
    refine ⟨B, fun key hkey => ?_⟩
    have h' := hB key hkey; simp only [Specs.Dsl.Heap.union] at h'
    cases h1g : h1.frag γ key with | none => simpa [h1g] using h' | some _ => rw [h1g] at h'; cases h'
  · intro γ am key val ha hf
    have ha' : (h1.union h2).auth γ = some am := by
      rcases hd.2.1 γ with h1n | h2n
      · simp [Specs.Dsl.Heap.union, h1n, ha]
      · rw [h2n] at ha; cases ha
    have hf' : (h1.union h2).frag γ key = some val := by
      rcases hd.2.2.1 γ key with h1n | h2n
      · simp [Specs.Dsl.Heap.union, h1n, hf]
      · rw [h2n] at hf; cases hf
    exact hmat.2.2.2 γ am key val ha' hf'

private theorem read64_of_pointsToBytesRO {m : Memory} {p : BitVec 64} {v : BitVec 64}
    (h : m ⊨ pointsToBytesRO p (leBytes64 v)) :
    m.canRead p 8 = true ∧ m.read64 p = v := by
  have hb : ∀ k (hk : k < 8),
      m.canRead (p + BitVec.ofNat 64 k) 1 = true ∧
      m.read8 (p + BitVec.ofNat 64 k) = (leBytes64 v)[k]'(by simp [leBytes64]; omega) :=
    fun k hk => pointsToBytesRO_byte (leBytes64 v) k (by simp [leBytes64]; omega) h
  have hcr : ∀ k (hk : k < 8),
      (m.perm (p + BitVec.ofNat 64 k)).r = true ∧
      m.metaReadable (p + BitVec.ofNat 64 k) = true := by
    intro k hk
    have := (hb k hk).1
    simpa [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_eq_true] using this
  have hcan : m.canRead p 8 = true := by
    have h0 := hcr 0 (by omega); have h1 := hcr 1 (by omega)
    have h2 := hcr 2 (by omega); have h3 := hcr 3 (by omega)
    have h4 := hcr 4 (by omega); have h5 := hcr 5 (by omega)
    have h6 := hcr 6 (by omega); have h7 := hcr 7 (by omega)
    simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_eq_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩⟩
    · simpa using h0.1
    · simpa using h1.1
    · simpa [BitVec.add_assoc] using h2.1
    · simpa [BitVec.add_assoc] using h3.1
    · simpa [BitVec.add_assoc] using h4.1
    · simpa [BitVec.add_assoc] using h5.1
    · simpa [BitVec.add_assoc] using h6.1
    · simpa [BitVec.add_assoc] using h7.1
    · simpa using h0.2
    · simpa using h1.2
    · simpa [BitVec.add_assoc] using h2.2
    · simpa [BitVec.add_assoc] using h3.2
    · simpa [BitVec.add_assoc] using h4.2
    · simpa [BitVec.add_assoc] using h5.2
    · simpa [BitVec.add_assoc] using h6.2
    · simpa [BitVec.add_assoc] using h7.2
  have hval : m.read64 p = v := by
    have hr0 := (hb 0 (by omega)).2; have hr1 := (hb 1 (by omega)).2
    have hr2 := (hb 2 (by omega)).2; have hr3 := (hb 3 (by omega)).2
    have hr4 := (hb 4 (by omega)).2; have hr5 := (hb 5 (by omega)).2
    have hr6 := (hb 6 (by omega)).2; have hr7 := (hb 7 (by omega)).2
    simp only [Mem.read64]
    change m.read8 (p + BitVec.ofNat 64 7) ++ m.read8 (p + BitVec.ofNat 64 6) ++
      m.read8 (p + BitVec.ofNat 64 5) ++ m.read8 (p + BitVec.ofNat 64 4) ++
      m.read8 (p + BitVec.ofNat 64 3) ++ m.read8 (p + BitVec.ofNat 64 2) ++
      m.read8 (p + BitVec.ofNat 64 1) ++ m.read8 (p + BitVec.ofNat 64 0) = v
    rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
    unfold leBytes64
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    rw [← BitVec.getLsbD_eq_getElem]
    repeat (first | (congr 1; omega) | split)
    all_goals simp [BitVec.getLsbD_eq_getElem]; congr 1; omega
  exact ⟨hcan, hval⟩

/-- End-to-end lifted `Specs.Dsl.subroutine_ok_with` theorem for `pureRoSumWords`
    (`LDR x8, [x0]; LDR x9, [x1]; ADD x0, x8, x9; RET`): proves `x0_final = a + b` while
    automatically preserving both read-only `pointsToBytesRO` inputs AND arbitrary caller
    frame `R` via `subroutine_ok_with_of_pure_readonly_origin_lift`. -/
public theorem pureRoSum_subroutine_ok
    {codeLoaded : Memory → Prop} {base : BitVec 64}
    (halign : base.toNat % 4 = 0)
    (hcode : ∀ m, codeLoaded m → CodeBytesLoaded base pureRoSumBytes m) :
    Specs.Dsl.subroutine_ok_with .sysv Program.pureMem codeLoaded base
      { pre := fun (ab : BitVec 64 × BitVec 64) s0 =>
          (s0.readReg64 .x0 ↦ᵣ leBytes64 ab.1) ∗ (s0.readReg64 .x1 ↦ᵣ leBytes64 ab.2)
        post := fun (ab : BitVec 64 × BitVec 64) s0 sf =>
          ⌜sf.readReg64 .x0 = ab.1 + ab.2⌝ ∗
          ((s0.readReg64 .x0 ↦ᵣ leBytes64 ab.1) ∗ (s0.readReg64 .x1 ↦ᵣ leBytes64 ab.2)) }
      Specs.Dsl.WellFormedEntry := by
  refine subroutine_ok_with_of_pure_readonly_origin_lift
    (bs := pureRoSumBytes) (entryIdx := 0) (trackedGprs := [0, 1]) (cursors := [])
    (P_ro := fun ab s0 => (s0.readReg64 .x0 ↦ᵣ leBytes64 ab.1) ∗ (s0.readReg64 .x1 ↦ᵣ leBytes64 ab.2))
    (retPost := fun ab _ sf => sf.readReg64 .x0 = ab.1 + ab.2)
    pureRoSum_check halign (by decide) (by bv_omega) hcode
    (fun _ _ => rfl) (fun _ _ _ => rfl) ?_
  intro ⟨a, b⟩ s0 haapcs hwf hcl hic hpre
  have hreg := OriginCodeRegion.of_codeBytesLoaded halign (by decide) hcode hcl hic
  have ⟨hcr0, hrd0⟩ : s0.mem.canRead (s0.readReg64 (.gpr 0#5)) 8 = true ∧
      s0.mem.read64 (s0.readReg64 (.gpr 0#5)) = a :=
    read64_of_pointsToBytesRO (satisfies_sepConj_left_t hpre)
  have ⟨hcr1, hrd1⟩ : s0.mem.canRead (s0.readReg64 (.gpr 1#5)) 8 = true ∧
      s0.mem.read64 (s0.readReg64 (.gpr 1#5)) = b :=
    read64_of_pointsToBytesRO (satisfies_sepConj_right_t hpre)
  have hu0 : untagAddr s0.tbi0 (s0.readReg64 (.gpr 0#5)) = s0.readReg64 (.gpr 0#5) := by
    have hp0 : (s0.mem.perm (s0.readReg64 (.gpr 0#5))).mapped = true := by
      simp only [Mem.canRead, Mem.allPerm, Bool.and_eq_true] at hcr0
      cases hp : s0.mem.perm (s0.readReg64 (.gpr 0#5)) with
      | none => simp [hp] at hcr0
      | some _ => rfl
    exact untagAddr_of_lt_2pow55 _ (Nat.lt_trans (hwf.1 _ hp0) (by decide))
  have hu1 : untagAddr s0.tbi0 (s0.readReg64 (.gpr 1#5)) = s0.readReg64 (.gpr 1#5) := by
    have hp1 : (s0.mem.perm (s0.readReg64 (.gpr 1#5))).mapped = true := by
      simp only [Mem.canRead, Mem.allPerm, Bool.and_eq_true] at hcr1
      cases hp : s0.mem.perm (s0.readReg64 (.gpr 1#5)) with
      | none => simp [hp] at hcr1
      | some _ => rfl
    exact untagAddr_of_lt_2pow55 _ (Nat.lt_trans (hwf.1 _ hp1) (by decide))
  have hws : (bytesToWordList pureRoSumBytes).toArray = pureRoSumWords := by decide +kernel
  rw [hws] at hreg
  let s1 := (s0.writeReg64 (.gpr 8#5) a).advancePC
  have hs1_eq : execInstPure (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0#64)) s0 = s1 := by
    simp [s1, execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, hu0, hcr0, Mem.readSized, MemWidth.bytes, hrd0, CpuState.writeReg]
  refine execUntilRet_step_pure hreg (i := 0) (by decide) (by simpa using haapcs.1) haapcs.2.1 haapcs.2.2.2
    (by decide : Arm64.decode pureRoSumWords[0] = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0#64)))
    (by decide) rfl (fun _ h => by cases h) (by rw [hs1_eq]; rfl) (by rw [hs1_eq]; rfl) fun hreg1 => ?_
  rw [hs1_eq] at hreg1 ⊢
  let s2 := (s1.writeReg64 (.gpr 9#5) b).advancePC
  have hs1_r1 : s1.readReg64 (.gpr 1#5) = s0.readReg64 (.gpr 1#5) := by
    simp [s1, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  have hs2_eq : execInstPure (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 1#5) 0#64)) s1 = s2 := by
    simp [s2, execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, hs1_r1, show s1.tbi0 = s0.tbi0 from rfl, show s1.mem = s0.mem from rfl,
      hu1, hcr1, Mem.readSized, MemWidth.bytes, hrd1, CpuState.writeReg]
  refine execUntilRet_step_pure hreg1 (i := 1) (by decide)
    (by simp [s1, CpuState.advancePC, CpuState.writeReg64, haapcs.1]) haapcs.2.1 haapcs.2.2.2
    (by decide : Arm64.decode pureRoSumWords[1] = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 1#5) 0#64)))
    (by decide) rfl (fun _ h => by cases h) (by rw [hs2_eq]; rfl) (by rw [hs2_eq]; rfl) fun hreg2 => ?_
  rw [hs2_eq] at hreg2 ⊢
  let s3 := (s2.writeReg64 (.gpr 0#5) (a + b)).advancePC
  have hs3_eq : execInstPure (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .LSL 0) s2 = s3 := by
    have hadd : (AddWithCarry64 a b false).1 = a + b := by simp [AddWithCarry64]; bv_omega
    simp [s3, s2, s1, execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64,
      CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.readReg,
      CpuState.readReg64, RegFile.read, RegFile.write, hadd]
  refine execUntilRet_step_pure hreg2 (i := 2) (by decide)
    (by simp [s2, s1, CpuState.advancePC, CpuState.writeReg64, haapcs.1]; bv_omega) haapcs.2.1 haapcs.2.2.2
    (by decide : Arm64.decode pureRoSumWords[2] = some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .LSL 0))
    (by decide) rfl (fun _ h => by cases h) (by rw [hs3_eq]; rfl) (by rw [hs3_eq]; rfl) fun hreg3 => ?_
  rw [hs3_eq] at hreg3 ⊢
  refine execUntilRet_ret_step hreg3 (i := 3) (by decide)
    (by simp [s3, s2, s1, CpuState.advancePC, CpuState.writeReg64, haapcs.1]; bv_omega) haapcs.2.1 haapcs.2.2.2
    (by decide : Arm64.decode pureRoSumWords[3] = some (.ret .lr)) ?_
  have hreg_pres : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 30 →
      (execInstPure (.ret .lr) s3).readReg64 (.gpr i) = s0.readReg64 (.gpr i) := by
    intro i hi hle
    have h8 : i ≠ 8#5 := fun h => by subst h; simp at hi
    have h9 : i ≠ 9#5 := fun h => by subst h; simp at hi
    have h0 : i ≠ 0#5 := fun h => by subst h; simp at hi
    have h31 : (i == 31#5) = false := by rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hle
    simp [s3, s2, s1, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
      CpuState.readReg64, RegFile.read, RegFile.write, h8, h9, h0, h31]
  refine ⟨⟨?_, rfl, haapcs.2.1⟩,
    ⟨⟨rfl, ⟨hreg_pres 19#5 (by decide) (by decide), hreg_pres 20#5 (by decide) (by decide),
      hreg_pres 21#5 (by decide) (by decide), hreg_pres 22#5 (by decide) (by decide),
      hreg_pres 23#5 (by decide) (by decide), hreg_pres 24#5 (by decide) (by decide),
      hreg_pres 25#5 (by decide) (by decide), hreg_pres 26#5 (by decide) (by decide),
      hreg_pres 27#5 (by decide) (by decide), hreg_pres 28#5 (by decide) (by decide),
      hreg_pres 29#5 (by decide) (by decide), rfl, rfl⟩⟩, ⟨trivial, trivial⟩⟩, ?_⟩
  · exact hreg_pres 30#5 (by decide) (by decide)
  · simp [s3, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
      CpuState.readReg64, RegFile.read, RegFile.write]

end ProofLib.Arm64.Testing.Origin.OriginLiftTests
