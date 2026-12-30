/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
import ProofLib.Arm64.CT.Bridges
import ProofLib.Arm64.CT.Lift
import ProofLib.Arm64.Effects.SubroutineCt
import ProofLib.Arm64.Effects.SubroutineCtDeclass
import ProofLib.Arm64.Process.FastElf

/-!
# Real Compiled AArch64 Cryptographic CT Lifting Tests (`ProofLib.Arm64.Testing.CT.CryptoAcidLiftTests`)

Standalone evaluation of `ProofLib.Arm64.CT.elfLib_computesCt_of_subroutine_ok_ct_lift` on the
SHA-256-pinned Clang `-O2` compiled AArch64 ELF64 binary `Fixtures/crypto_acid_arm64.elf`:
1. `chacha20_quarter_round` (`0x201120`, 17 insns, `.armFeatDit .callerEnabled`)
2. `chacha20_qr_self_dit` (`0x201204`, 18 insns, `.armFeatDit .selfEnabled`)
3. `chacha20_xor_stream` (`0x201164`, 8 insns, `.armFeatDit .callerEnabled`)

Each function proves ONLY a pure `.erased` `subroutine_ok_with` functional theorem plus a single
`checkCtBytes ... = true := by decide` certificate — zero `ReachesEff`, zero `ctTraceOwn`, and
zero manual trace construction.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.CT.CryptoAcidLiftTests

open _root_.Arm64 _root_.Arm64.Process ProofLib.Arm64.CT Specs.Dsl
open scoped Specs.Dsl

local infixr:60 " ⋆ " => Specs.Dsl.sepConj
private instance : Std.Associative Specs.Dsl.sepConj := ⟨AtomSep.Effects.sepProp_sepConj_assoc⟩
private instance : Std.Commutative Specs.Dsl.sepConj := ⟨AtomSep.Effects.sepProp_sepConj_comm⟩
private theorem sat_eq {m : Memory} {P Q : Specs.Dsl.SepProp} (h : P = Q) (hs : m ⊨ P) : m ⊨ Q := h ▸ hs
private theorem sat_swap {m : Memory} {P Q R : Specs.Dsl.SepProp} (hs : m ⊨ P ⋆ Q ⋆ R) : m ⊨ Q ⋆ P ⋆ R := sat_eq (by ac_rfl) hs
private theorem sat_rot3 {m : Memory} {P Q S R : Specs.Dsl.SepProp} (hs : m ⊨ P ⋆ Q ⋆ S ⋆ R) : m ⊨ S ⋆ P ⋆ Q ⋆ R := sat_eq (by ac_rfl) hs

/-! ## 1. SHA-256-Pinned ELF64 Binary & Kernel-Verified Symbol/Segment Checks -/

/-- Deterministically compiled Clang `-O2` AArch64 static `ET_EXEC` ELF64 binary for `crypto_acid.c`. -/
@[expose] public def cryptoAcidArm64Bytes : List (BitVec 8) :=
  file_bytes% "../Effects/Fixtures/crypto_acid_arm64.elf"
    sha256 "378df23015787092cd4a6f90a01a09af358e7ffc174f617a84c2edc571856db0"
/-- `Specs.Dsl.ElfLib` wrapper over `crypto_acid_arm64.elf`. -/
@[expose] public def cryptoAcidArm64Lib : Specs.Dsl.ElfLib := ⟨cryptoAcidArm64Bytes⟩

private def arm64TextBytes : List (BitVec 8) := (cryptoAcidArm64Bytes.drop 0x120).take 0x1c4
private def arm64RoSeg : AtomSep.Process.FastSegDesc := { start := 0x200000#64, perm := Perm.ro, regionSize := 0x1000, fileStart := 0, fileLen := 0x700, padLen := 0x900, nonAnonLen := 0x1000 }
private def arm64RxSeg : AtomSep.Process.FastSegDesc := { start := 0x201000#64, perm := Perm.rx, regionSize := 0x1000, fileStart := 0, fileLen := 0x700, padLen := 0x900, nonAnonLen := 0x1000 }
private def cryptoAcidArm64Desc : AtomSep.Process.FastElfDesc := { entry := 0x201120#64, phdrVaddr := 0x200040#64, phent := 56, phnum := 4, segments := [arm64RoSeg, arm64RxSeg], brkStart := 0x202000#64 }
private def asciiBytes (s : String) : List (BitVec 8) := s.toList.map fun c => BitVec.ofNat 8 c.toNat

section FastChecks
set_option maxRecDepth 200000
private theorem cryptoAcidArm64_fastCheck_ok : AtomSep.Process.fastCheckElfDesc cryptoAcidArm64Bytes cryptoAcidArm64Desc = true := Eq.refl true
private theorem cryptoAcidArm64_hasRx : AtomSep.DslBridge.fastHasRxSegment cryptoAcidArm64Bytes 0x201000 0x1000 = true := Eq.refl true
private theorem cryptoAcidArm64_sym_qr : AtomSep.DslBridge.fastCheckUniqueSym cryptoAcidArm64Bytes (asciiBytes "chacha20_quarter_round") 0x201120#64 = true := Eq.refl true
private theorem cryptoAcidArm64_sym_selfDit : AtomSep.DslBridge.fastCheckUniqueSym cryptoAcidArm64Bytes (asciiBytes "chacha20_qr_self_dit") 0x201204#64 = true := Eq.refl true
private theorem cryptoAcidArm64_sym_xor : AtomSep.DslBridge.fastCheckUniqueSym cryptoAcidArm64Bytes (asciiBytes "chacha20_xor_stream") 0x201164#64 = true := Eq.refl true
private theorem arm64TextBytes_len : arm64TextBytes.length = 0x1c4 := Eq.refl 0x1c4
private theorem arm64RxSeg_text_slice : ((arm64RxSeg.toBytes cryptoAcidArm64Bytes).drop 0x120).take 0x1c4 = arm64TextBytes := Eq.refl arm64TextBytes
private theorem arm64RoSeg_len : (arm64RoSeg.toBytes cryptoAcidArm64Bytes).length = 0x1000 := by decide +kernel
private theorem arm64RxSeg_len : (arm64RxSeg.toBytes cryptoAcidArm64Bytes).length = 0x1000 := by decide +kernel
end FastChecks

private theorem cryptoAcidArm64_parse_exists : ∃ syms, ElfImage.parse cryptoAcidArm64Bytes = .ok { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } :=
  ElfImage.exists_parse_of_fastCheckDesc cryptoAcidArm64_fastCheck_ok
private theorem list_slice_getElem {α : Type} {xs ys : List α} {off len i : Nat} (h : (xs.drop off).take len = ys) (hi : i < ys.length) (hxb : off + i < xs.length) : xs[off + i]'hxb = ys[i]'hi := by
  have h1 := congrArg (fun l : List α => l[i]?) h; have hlen : ys.length = min len (xs.length - off) := by rw [← h]; simp
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hi, Option.some.injEq, List.getElem_take, List.getElem_drop] at h1; exact h1
private theorem elfCodeLoaded_to_slice {syms} {m : Memory} {off len : Nat} {slice : List (BitVec 8)}
    (hm : ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } m)
    (hbound : off + len ≤ 0x1c4) (hslice : (arm64TextBytes.drop off).take len = slice) : CodeBytesLoaded (0x201120#64 + BitVec.ofNat 64 off) slice m := by
  have hsl : slice.length = len := by rw [← hslice]; simp [arm64TextBytes_len]; omega
  intro i hi; have hi' : i < len := hsl ▸ hi
  have hc := hm (arm64RxSeg.toRegion cryptoAcidArm64Bytes) (by simp [AtomSep.Process.FastElfDesc.toElfImage, cryptoAcidArm64Desc]) (Or.inl rfl) (0x120 + (off + i)) (by change 0x120 + (off + i) < (arm64RxSeg.toBytes cryptoAcidArm64Bytes).length; rw [arm64RxSeg_len]; omega)
  rw [show (arm64RxSeg.toRegion cryptoAcidArm64Bytes).start = 0x201000#64 from rfl] at hc
  rw [show (0x201120#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i = 0x201000#64 + BitVec.ofNat 64 (0x120 + (off + i)) by bv_omega]
  exact ⟨hc.1, hc.2.1, hc.2.2.trans ((list_slice_getElem arm64RxSeg_text_slice (by rw [arm64TextBytes_len]; omega) (by rw [arm64RxSeg_len]; omega)).trans (list_slice_getElem hslice hi (by rw [arm64TextBytes_len]; omega)))⟩

/-! ## 2. Pure Cryptographic Specifications & `FnEncoding`s -/

@[expose] public def rotl32 (x : BitVec 32) (n : Nat) : BitVec 32 := (x <<< n) ||| (x >>> (32 - n))
@[expose] public def chacha20QuarterRound (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := a + b; let d := rotl32 (d ^^^ a) 16; let c := c + d; let b := rotl32 (b ^^^ c) 12
  let a := a + b; let d := rotl32 (d ^^^ a) 8; let c := c + d; let b := rotl32 (b ^^^ c) 7
  (a, b, c, d)
@[expose] public def pack4u32 (a b c d : BitVec 32) : List (BitVec 8) := leBytes32 a ++ leBytes32 b ++ leBytes32 c ++ leBytes32 d
@[expose] public def xorBytes (a b : List (BitVec 8)) : List (BitVec 8) := List.zipWith (· ^^^ ·) a b

@[expose] public def chacha20QrEnc :
    FnEncoding (BitVec 64) Unit (fun _ => BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) (fun _ => BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) where
  validLayout := fun _ stPtr _ => stPtr.toNat + 16 ≤ USER_VA_LIMIT ∧ (∀ i, i < 16 → ¬ (0x200000 ≤ (stPtr + BitVec.ofNat 64 i).toNat ∧ (stPtr + BitVec.ofNat 64 i).toNat < 0x202000))
  pre := fun stPtr _ s s0 => Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = stPtr) ⋆ (stPtr ↦ₛ pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2)
  post := fun stPtr _ _ out _ _ => stPtr ↦ₛ pack4u32 out.1 out.2.1 out.2.2.1 out.2.2.2

@[expose] public def rangesDisjoint (a1 : BitVec 64) (n1 : Nat) (a2 : BitVec 64) (n2 : Nat) : Prop := ∀ x : BitVec 64, (x - a1).toNat < n1 → ¬ (x - a2).toNat < n2
public abbrev StreamLen : Type := { n : Nat // n < 2 ^ 32 }
public structure XorStreamSec (p : StreamLen) where
  out0 : { bs : List (BitVec 8) // bs.length = p.val }
  inBs : { bs : List (BitVec 8) // bs.length = p.val }
  ksBs : { bs : List (BitVec 8) // bs.length = p.val }
public structure XorStreamLayout where
  outPtr : BitVec 64
  inPtr  : BitVec 64
  ksPtr  : BitVec 64

@[expose] public def chacha20XorEnc : FnEncoding XorStreamLayout StreamLen XorStreamSec (fun _ => List (BitVec 8)) where
  validLayout _ loc p :=
    loc.outPtr.toNat + p.val ≤ USER_VA_LIMIT ∧ loc.inPtr.toNat + p.val ≤ USER_VA_LIMIT ∧ loc.ksPtr.toNat + p.val ≤ USER_VA_LIMIT ∧
    (∀ i, i < p.val → ¬ ((0x200000#64).toNat ≤ (loc.outPtr + BitVec.ofNat 64 i).toNat ∧ (loc.outPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.val → ¬ ((0x200000#64).toNat ≤ (loc.inPtr + BitVec.ofNat 64 i).toNat ∧ (loc.inPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    (∀ i, i < p.val → ¬ ((0x200000#64).toNat ≤ (loc.ksPtr + BitVec.ofNat 64 i).toNat ∧ (loc.ksPtr + BitVec.ofNat 64 i).toNat < 0x202000)) ∧
    rangesDisjoint loc.outPtr p.val loc.inPtr p.val ∧ rangesDisjoint loc.outPtr p.val loc.ksPtr p.val ∧ rangesDisjoint loc.inPtr p.val loc.ksPtr p.val
  pre loc p s s0 :=
    ⌜s0.readReg64 .x0 = loc.outPtr ∧ s0.readReg64 .x1 = loc.inPtr ∧ s0.readReg64 .x2 = loc.ksPtr ∧ s0.readReg64 .x3 = BitVec.ofNat 64 p.val⌝ ⋆
    (loc.outPtr ↦ₛ s.out0.val) ⋆ (loc.inPtr ↦ₛ s.inBs.val) ⋆ (loc.ksPtr ↦ₛ s.ksBs.val)
  post loc _ s out _ _ := (loc.outPtr ↦ₛ out) ⋆ (loc.inPtr ↦ₛ s.inBs.val) ⋆ (loc.ksPtr ↦ₛ s.ksBs.val)

/-! ## 3. Shared `StepReaches`, Memory, & `TotalOnSecrets` Helpers -/

private theorem stepReaches_bind {P Q : State → Prop} {s : State} (h1 : StepReaches Program.pureMem P s) (h2 : ∀ s', P s' → StepReaches Program.pureMem Q s') : StepReaches Program.pureMem Q s := by
  induction h1 with | here hp => exact h2 _ hp | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs'
private theorem stepReaches_mono {P Q : State → Prop} {s : State} (h : StepReaches Program.pureMem P s) (himp : ∀ sf, P sf → Q sf) : StepReaches Program.pureMem Q s := stepReaches_bind h fun _ hp => .here (himp _ hp)
private theorem stepReaches_exec {base : BitVec 64} {ws : Array (BitVec 32)} {Q : State → Prop} {s : State} {i : Nat} {inst : Instr}
    (hreg : CodeRegionOk base ws s) (hi : i < ws.size) (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) (hrun : s.status = .Running)
    (hdec : Arm64.decode ws[i] = some inst) (hne : inst ≠ .system false 0#16)
    (hrest : StepReaches Program.pureMem Q (execInstPure inst s))
    (hmov : s.sve.pendingMovprfx = none := by assumption)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) : StepReaches Program.pureMem Q s := by
  have hf : Program.pureMem.fetchState s = some inst := (hreg.fetchState_eq Program.pureMem hi hpc).trans hdec
  exact .step hrun ⟨execInstPure inst s, Step.exec hrun hf hne (by simp [execInst, hmov, hdet, ExecResult.Rel])⟩
    fun s' hs' => by rw [(step_iff_execInstPure hrun hf hne hmov hdet).mp hs']; exact hrest
private theorem stepReaches_eq {base : BitVec 64} {ws : Array (BitVec 32)} {Q : State → Prop} {s s' : State} {i : Nat} {inst : Instr}
    (hreg : CodeRegionOk base ws s) (hi : i < ws.size) (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) (hrun : s.status = .Running)
    (hdec : Arm64.decode ws[i] = some inst) (hne : inst ≠ .system false 0#16) (heval : execInstPure inst s = s')
    (hrest : CodeRegionOk base ws s' → StepReaches Program.pureMem Q s')
    (hmov : s.sve.pendingMovprfx = none := by assumption)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) : StepReaches Program.pureMem Q s :=
  stepReaches_exec hreg hi hpc hrun hdec hne (by rw [heval]; exact hrest (by rw [← heval]; exact hreg.execInstPure _)) hmov hdet
private abbrev Ccp (s0 s : State) : Prop := s.sp = s0.sp ∧ s.readReg64 .lr = s0.readReg64 .lr ∧ CalleeSavedPreserved s0 s ∧ AbiPolicyPreserved .sysvPreserveTpidr s0 s
private theorem ccp_refl (s0 : State) : Ccp s0 s0 := ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨trivial, rfl⟩⟩
private theorem ccp_step_scratch {s0 s s' : State} (hcc : Ccp s0 s) (hsp : s'.sp = s.sp)
    (hregs : ∀ i : BitVec 5, 19 ≤ i.toNat → s'.regs.read i = s.regs.read i) (hv : s'.vregs = s.vregs) (htp : s'.tpidrEl0 = s.tpidrEl0)
    (hfpcr : s'.fpcr = s.fpcr) : Ccp s0 s' := by
  have hr : ∀ i : BitVec 5, 19 ≤ i.toNat → s'.readReg64 (.gpr i) = s.readReg64 (.gpr i) := fun i hi => by simp [CpuState.readReg64, hregs i hi]
  rcases hcc with ⟨h1, h2, ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv, cfpcr⟩, ⟨_, ctp⟩⟩
  exact ⟨hsp.trans h1, (hr 30#5 (by decide)).trans h2, ⟨(hr 19#5 (by decide)).trans c19, (hr 20#5 (by decide)).trans c20, (hr 21#5 (by decide)).trans c21, (hr 22#5 (by decide)).trans c22,
    (hr 23#5 (by decide)).trans c23, (hr 24#5 (by decide)).trans c24, (hr 25#5 (by decide)).trans c25, (hr 26#5 (by decide)).trans c26, (hr 27#5 (by decide)).trans c27, (hr 28#5 (by decide)).trans c28,
    (hr 29#5 (by decide)).trans cfp, (show calleeSavedVRegs s' = calleeSavedVRegs s by simp [calleeSavedVRegs, hv]).trans cv, hfpcr.trans cfpcr⟩, ⟨trivial, htp.trans ctp⟩⟩
private theorem writeReg64_regs_lt19 (s : State) (idx i : BitVec 5) (v : BitVec 64) (hidx : idx.toNat < 19) (hi : 19 ≤ i.toNat) : (s.writeReg64 (.gpr idx) v).regs.read i = s.regs.read i := by
  have h31 : (idx == 31#5) = false := by rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hidx
  simp [CpuState.writeReg64, RegFile.read, RegFile.write, h31, (show i ≠ idx from fun h => by subst h; omega)]
private theorem ret_post {s0 s : State} {P : Memory → Prop} (hcc : Ccp s0 s) (hrun : s.status = .Running) (hmem : P s.mem) :
    let sf := execInstPure (.ret .lr) s; Returned s0 sf ∧ CallingConventionPreservedWith .sysvPreserveTpidr s0 sf ∧ P sf.mem := ⟨⟨hcc.2.1, hcc.1, hrun⟩, ⟨⟨hcc.1, hcc.2.2.1⟩, hcc.2.2.2⟩, hmem⟩
private theorem ret_post_adv {s0 s : State} {P : Memory → Prop} (hcc : Ccp s0 s) (hrun : s.status = .Running) (hmem : P s.mem) :
    let sf := execInstPure (.ret .lr) s.advancePC; Returned s0 sf ∧ CallingConventionPreservedWith .sysvPreserveTpidr s0 sf ∧ P sf.mem := ⟨⟨hcc.2.1, hcc.1, hrun⟩, ⟨⟨hcc.1, hcc.2.2.1⟩, hcc.2.2.2⟩, hmem⟩
private theorem dsl_sep_emp_right (P : Specs.Dsl.SepProp) : (P ⋆ Specs.Dsl.emp) = P := by
  apply Specs.Dsl.SepProp.ext; funext h; apply propext
  have hu : ∀ x : Specs.Dsl.Heap, x.union Specs.Dsl.Heap.empty = x := fun x => by cases x with | mk p a f => dsimp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.empty]; congr 1; (funext y; cases p y <;> rfl); (funext g; cases a g <;> rfl); (funext g k; cases f g k <;> rfl)
  exact ⟨fun ⟨h1, _, _, hEq, hp, rfl⟩ => by rw [hu] at hEq; exact hEq ▸ hp, fun hp => ⟨h, Specs.Dsl.Heap.empty, ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl, fun _ _ _ _ h' => by rcases h' with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'⟩, (hu h).symm, hp, rfl⟩⟩
private theorem dsl_sat_pure_elim {m : Memory} {φ : Prop} {P : Specs.Dsl.SepProp} (hsat : m ⊨ ⌜φ⌝ ⋆ P) : φ ∧ (m ⊨ P) := by
  rcases hsat with ⟨_, ⟨_, h2, _, rfl, ⟨rfl, hφ⟩, hp⟩, hm⟩; exact ⟨hφ, h2, hp, by rwa [show Specs.Dsl.Heap.empty.union h2 = h2 by cases h2; rfl] at hm⟩
private theorem dsl_sat_pure_intro {m : Memory} {φ : Prop} {P : Specs.Dsl.SepProp} (hφ : φ) (hsat : m ⊨ P) : m ⊨ ⌜φ⌝ ⋆ P := by
  rcases hsat with ⟨h, hp, hm⟩; exact ⟨h, ⟨Specs.Dsl.Heap.empty, h, ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ h' => by rcases h' with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'⟩, (by cases h; rfl), ⟨rfl, hφ⟩, hp⟩, hm⟩
private theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) : (a ↦ₛ (xs ++ ys)) = ((a ↦ₛ xs) ⋆ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys)) := by
  induction xs generalizing a with
  | nil => simp only [List.nil_append, List.length_nil, pointsToBytes, BitVec.add_zero]; rw [AtomSep.Effects.sepProp_sepConj_comm, dsl_sep_emp_right]
  | cons x rest ih => simp only [List.cons_append, List.length_cons, pointsToBytes, ih, AtomSep.Effects.sepProp_sepConj_assoc]; congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1]
private theorem untag_of_mapped {s : State} {a : BitVec 64} (hva : UserVaMapped s.mem) (hm : (s.mem.perm a).mapped = true) : s.untagDataAddr a = a := by
  have hlt : a.toNat < 2 ^ 48 := hva a hm
  have hmask : a &&& 0x00ffffffffffffff#64 = a := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, (by decide : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1), Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt (by omega)
  simp only [CpuState.untagDataAddr]; split <;> first | exact hmask | rfl
private theorem untag_of_canRead {s : State} {a : BitVec 64} {n : Nat} (hva : UserVaMapped s.mem) (hcr : s.mem.canRead a (n + 1) = true) : s.untagDataAddr a = a :=
  untag_of_mapped hva (by simp only [Mem.canRead, Mem.allPerm, Bool.and_eq_true] at hcr; cases hp : s.mem.perm a <;> simp [hp] at hcr ⊢)
private theorem untag_of_canWrite {s : State} {a : BitVec 64} {n : Nat} (hva : UserVaMapped s.mem) (hcw : s.mem.canWrite a (n + 1) = true) : s.untagDataAddr a = a :=
  untag_of_mapped hva (by simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw; cases hp : s.mem.perm a <;> simp [hp] at hcw ⊢)
private theorem mem_write8_perm (m : Memory) (a : BitVec 64) (v : BitVec 8) (x : BitVec 64) : (m.write8 a v).perm x = m.perm x := by
  dsimp only [Mem.perm, Mem.write8]; by_cases h : x = a
  · subst h; simp only [↓reduceIte]; cases m.cells x with | none => rfl | some c => rcases c with ⟨pv, _⟩; cases pv <;> rfl
  · simp [h]
private theorem mem_writeBytes_userVa {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (hva : UserVaMapped m) : UserVaMapped (m.writeBytes a bs) := by
  induction bs generalizing m a with | nil => exact hva | cons _ _ ih => exact ih fun x hx => hva x (by rwa [mem_write8_perm] at hx)
private theorem mem_writeBytes_elfCodeLoaded {img : ElfImage} {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (hcw : m.canWrite a bs.length = true) (hcode : ElfCodeLoaded img m) : ElfCodeLoaded img (m.writeBytes a bs) := by
  have hkf := AtomSep.Effects.mem_writeBytes_keepsFrozen m a bs hcw; intro reg hreg hrxro i hi; have hc := hcode reg hreg hrxro i hi
  obtain ⟨hr, hp, hvm⟩ := hkf (reg.start + BitVec.ofNat 64 i) (by simp only [Mem.Frozen, hc.1]; rcases hrxro with h | h <;> simp [h, Perm.rx, Perm.ro, Perm.frozen])
  refine ⟨hp.trans hc.1, ?_, hr.trans hc.2.2⟩
  have hlf : (m.writeBytes a bs).isLazyFree (reg.start + BitVec.ofNat 64 i) = m.isLazyFree (reg.start + BitVec.ofNat 64 i) := by
    simp only [AsmCore.Mem.isLazyFree, Mem.vmMeta] at hvm ⊢; cases h1 : (m.writeBytes a bs).cells _ <;> cases h2 : m.cells _ <;> simp [h1, h2] at hvm ⊢
    · rename_i c1; rcases c1 with ⟨pv1, _⟩; cases pv1 <;> simp at hvm ⊢
    · rename_i c2; rcases c2 with ⟨pv2, _⟩; cases pv2 <;> simp at hvm ⊢
    · rename_i c1 c2; rcases c1 with ⟨pv1, _⟩; rcases c2 with ⟨pv2, _⟩; cases pv1 <;> cases pv2 <;> simp at hvm ⊢; rw [hvm]
  exact hlf.trans hc.2.1
private theorem patchBuf {img : ElfImage} {m : Memory} {a : BitVec 64} {old new : List (BitVec 8)} {R : Specs.Dsl.SepProp}
    (hsat : m ⊨ (a ↦ₛ old) ⋆ R) (hlen : old.length = new.length) (hva : UserVaMapped m) (hcode : ElfCodeLoaded img m) :
    UserVaMapped (m.writeBytes a new) ∧ ElfCodeLoaded img (m.writeBytes a new) ∧ (m.writeBytes a new ⊨ (a ↦ₛ new) ⋆ R) :=
  ⟨mem_writeBytes_userVa hva, mem_writeBytes_elfCodeLoaded (hlen ▸ (AtomSep.Effects.pointsToBytes_canRead_canWrite_readBytes hsat).2.1) hcode, AtomSep.Effects.mem_writeBytes_pointsToBytes_frame hsat hlen⟩
private theorem mem_write32_eq_writeBytes (m : Memory) (a : BitVec 64) (v : BitVec 32) : m.write32 a v = m.writeBytes a (leBytes32 v) := by
  simp only [Mem.write32, Mem.writeBytes, leBytes32, BitVec.add_zero]; rw [show a + 1#64 + 1#64 = a + 2#64 by bv_omega, show a + 2#64 + 1#64 = a + 3#64 by bv_omega]
private theorem pointsToBytes_leBytes32_props {m : Memory} {a : BitVec 64} {v : BitVec 32} {R : Specs.Dsl.SepProp} (hsat : m ⊨ (a ↦ₛ leBytes32 v) ⋆ R) : m.canRead a 4 = true ∧ m.canWrite a 4 = true ∧ m.read32 a = v := by
  obtain ⟨hcr, hcw, hrb, _⟩ := AtomSep.Effects.pointsToBytes_canRead_canWrite_readBytes hsat
  simp only [leBytes32, List.length_cons, List.length_nil, Mem.readBytes, List.cons.injEq, and_true] at hcr hcw hrb
  rw [show a + 1#64 + 1#64 = a + 2#64 by bv_omega, show a + 2#64 + 1#64 = a + 3#64 by bv_omega] at hrb
  refine ⟨hcr, hcw, ?_⟩; simp only [Mem.read32, BitVec.add_zero, hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2]
  ext i hi; simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']; rw [← BitVec.getLsbD_eq_getElem]; repeat (first | (congr 1; omega) | split)
  all_goals simp [BitVec.getLsbD_eq_getElem]; congr 1; omega
private theorem extr32_shr_eq_rotl32 (x : BitVec 32) (k : Nat) (hk : k < 32) : ((x ++ x) >>> (k % 32)).truncate 32 = rotl32 x (32 - k) := by
  unfold rotl32; rw [Nat.mod_eq_of_lt hk, show 32 - (32 - k) = k by omega]
  ext i hi; simp only [BitVec.truncate, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  rw [show ((x ++ x) >>> k).getLsbD i = (x ++ x)[k + i]'(by omega) by rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_eq_getElem], BitVec.getElem_append]
  by_cases h : k + i < 32
  · rw [BitVec.getLsbD_eq_getElem h]; simp [h, show i < 32 - k by omega]
  · have hdiv : x.toNat / 2 ^ (k + i) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [show x.getLsbD (k + i) = false by simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]]; simp [h, show ¬ (i < 32 - k) by omega, show k + i - 32 = i - (32 - k) by omega]
private def mkElfRwMem (rwRanges : List (BitVec 64 × Nat)) : Memory :=
  ⟨fun a =>
    if 0x200000 ≤ a.toNat ∧ a.toNat < 0x201000 then some (some (Perm.ro, {}), (arm64RoSeg.toBytes cryptoAcidArm64Bytes).getD (a.toNat - 0x200000) 0#8)
    else if 0x201000 ≤ a.toNat ∧ a.toNat < 0x202000 then some (some (Perm.rx, {}), (arm64RxSeg.toBytes cryptoAcidArm64Bytes).getD (a.toNat - 0x201000) 0#8)
    else if rwRanges.any (fun r => decide ((a - r.1).toNat < r.2)) then some (some (Perm.rw, {}), 0#8) else none⟩
private theorem mkElfRwMem_elfCodeLoaded {syms} (rwRanges : List (BitVec 64 × Nat)) : ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } (mkElfRwMem rwRanges) := by
  intro r hr _ i hi; simp only [AtomSep.Process.FastElfDesc.toElfImage, cryptoAcidArm64Desc, List.map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> (dsimp only [AtomSep.Process.FastSegDesc.toRegion] at hi ⊢; first | have hi' : i < 0x1000 := arm64RoSeg_len ▸ hi | have hi' : i < 0x1000 := arm64RxSeg_len ▸ hi)
  · have ha : ((0x200000#64 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x200000 + i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
    have hc : (mkElfRwMem rwRanges).cells (0x200000#64 + BitVec.ofNat 64 i) = some (some (Perm.ro, {}), (arm64RoSeg.toBytes cryptoAcidArm64Bytes)[i]'hi) := by
      simp only [mkElfRwMem, ha, show 0x200000 ≤ 0x200000 + i ∧ 0x200000 + i < 0x201000 by omega, and_self, ↓reduceIte, show 0x200000 + i - 0x200000 = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact ⟨by simp [Mem.perm, arm64RoSeg, hc], by simp [Mem.isLazyFree, arm64RoSeg, hc], by simp [Mem.read8, arm64RoSeg, hc]⟩
  · have ha : ((0x201000#64 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x201000 + i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
    have hc : (mkElfRwMem rwRanges).cells (0x201000#64 + BitVec.ofNat 64 i) = some (some (Perm.rx, {}), (arm64RxSeg.toBytes cryptoAcidArm64Bytes)[i]'hi) := by
      simp only [mkElfRwMem, ha, show ¬ (0x200000 ≤ 0x201000 + i ∧ 0x201000 + i < 0x201000) by omega, show 0x201000 ≤ 0x201000 + i ∧ 0x201000 + i < 0x202000 by omega, and_self, ↓reduceIte, show 0x201000 + i - 0x201000 = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact ⟨by simp [Mem.perm, arm64RxSeg, hc], by simp [Mem.isLazyFree, arm64RxSeg, hc], by simp [Mem.read8, arm64RxSeg, hc]⟩
private theorem mkElfRwMem_userVa (rwRanges : List (BitVec 64 × Nat)) (hva : ∀ r ∈ rwRanges, r.1.toNat + r.2 ≤ USER_VA_LIMIT) : UserVaMapped (mkElfRwMem rwRanges) := by
  intro a hmap
  by_cases hc1 : 0x200000 ≤ a.toNat ∧ a.toNat < 0x201000
  · exact Nat.lt_of_lt_of_le hc1.2 (by decide)
  · by_cases hc2 : 0x201000 ≤ a.toNat ∧ a.toNat < 0x202000
    · exact Nat.lt_of_lt_of_le hc2.2 (by decide)
    · by_cases hany : rwRanges.any (fun r => decide ((a - r.1).toNat < r.2)) = true
      · obtain ⟨r, hrmem, hlt⟩ := List.any_eq_true.mp hany; simp only [decide_eq_true_eq] at hlt
        have := hva r hrmem; have := a.isLt; have := r.1.isLt; have : USER_VA_LIMIT = 2 ^ 48 := rfl; have : (a - r.1).toNat = (2 ^ 64 - r.1.toNat + a.toNat) % 2 ^ 64 := by simp [BitVec.toNat_sub]
        omega
      · exfalso; have hc : (mkElfRwMem rwRanges).cells a = none := by simp only [mkElfRwMem, hc1, hc2, hany, Bool.false_eq_true, ↓reduceIte]
        simp [Mem.perm, hc] at hmap
private def zeroHeap (a : BitVec 64) (n : Nat) : Specs.Dsl.Heap := ⟨fun x => if (x - a).toNat < n then some (.rw 0#8) else none, fun _ => none, fun _ _ => none⟩
private theorem zeroHeap_holds (a : BitVec 64) (n : Nat) (hbound : a.toNat + n ≤ 2 ^ 64) : (a ↦ₛ List.replicate n 0#8).holds (zeroHeap a n) := by
  induction n generalizing a with
  | zero => change zeroHeap a 0 = Specs.Dsl.Heap.empty; simp [zeroHeap, Specs.Dsl.Heap.empty]
  | succ k ih =>
    have hnext : (a + 1#64).toNat + k ≤ 2 ^ 64 := by
      have := a.isLt; by_cases hm : a.toNat + 1 < 2 ^ 64
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · have hk0 : k = 0 := by omega
        subst hk0; omega
    refine ⟨Specs.Dsl.Heap.singleton a 0#8, zeroHeap (a + 1#64) k, ⟨fun x => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩, ?_, rfl, ih (a + 1#64) hnext⟩
    · by_cases hx : x = a
      · subst hx; right; left; simp only [zeroHeap, ite_eq_right_iff]; intro hlt; have : (x - (x + 1#64)).toNat = 2 ^ 64 - 1 := by bv_omega
        omega
      · left; simp [Specs.Dsl.Heap.singleton, hx]
    · dsimp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singleton, zeroHeap]; congr 1; funext x
      by_cases hx : x = a
      · subst hx; simp
      · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte]
        rw [show (x - a).toNat = (x - (a + 1#64)).toNat + 1 by have hne : (x - a).toNat ≠ 0 := fun h0 => hx (by have : x - a = 0#64 := BitVec.eq_of_toNat_eq h0; bv_omega); rw [show x - (a + 1#64) = (x - a) - 1#64 by bv_omega]; bv_omega]; simp
private theorem zeroHeap_matches (rs : List (BitVec 64 × Nat)) (a : BitVec 64) (n : Nat) (hmem : (a, n) ∈ rs)
    (hnoElf : ∀ i, i < n → ¬ (0x200000 ≤ (a + BitVec.ofNat 64 i).toNat ∧ (a + BitVec.ofNat 64 i).toNat < 0x202000)) : (zeroHeap a n).Matches (mkElfRwMem rs) := by
  refine ⟨fun x c hc => ?_, ⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ => ⟨0, fun _ _ => rfl⟩, fun _ _ _ _ h => by cases h⟩
  simp only [zeroHeap] at hc; split at hc
  · rename_i hlt; injection hc with hc; subst hc
    have hno := hnoElf (x - a).toNat hlt; rw [show a + BitVec.ofNat 64 (x - a).toNat = x by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at hno
    have hany : rs.any (fun r => decide ((x - r.1).toNat < r.2)) = true := List.any_eq_true.mpr ⟨(a, n), hmem, decide_eq_true hlt⟩
    have hcell : (mkElfRwMem rs).cells x = some (some (Perm.rw, {}), 0#8) := by simp only [mkElfRwMem, show ¬ (0x200000 ≤ x.toNat ∧ x.toNat < 0x201000) by omega, show ¬ (0x201000 ≤ x.toNat ∧ x.toNat < 0x202000) by omega, hany, ↓reduceIte]
    exact ⟨by simp [Mem.read8, hcell], by simp [Mem.perm, hcell], by simp [Mem.metaReadable, VmMeta.readable, hcell]⟩
  · cases hc
private theorem dsl_heap_matches_union {h1 h2 : Specs.Dsl.Heap} {m : Memory} (hau : ∀ γ, h1.auth γ = none) (hfr : ∀ γ k, h1.frag γ k = none) (hm1 : h1.Matches m) (hm2 : h2.Matches m) : (h1.union h2).Matches m := by
  refine ⟨fun a c hc => ?_, ?_⟩
  · dsimp only [Specs.Dsl.Heap.union] at hc; cases h : h1.phys a with | some c1 => rw [h] at hc; injection hc with hc; subst hc; exact hm1.1 a c1 h | none => rw [h] at hc; exact hm2.1 a c hc
  · have ha : (h1.union h2).auth = h2.auth := by funext γ; simp [Specs.Dsl.Heap.union, hau γ]
    have hf : (h1.union h2).frag = h2.frag := by funext γ k; simp [Specs.Dsl.Heap.union, hfr γ k]
    exact ⟨by rw [ha, hf]; exact hm2.2.1, by rw [hf]; exact hm2.2.2.1, fun γ m0 k v h1' h2' => hm2.2.2.2 γ m0 k v (ha ▸ h1') (hf ▸ h2')⟩
private def ditCpu : CpuProfile := { CpuProfile.baseline with dit := true }
private def mkState (pc sp : BitVec 64) (regs : RegFile) (dit : Bool) (excl : List Bool) (fpsr : BitVec 32) (m : Memory) : State := { pc := pc, sp := sp, regs := regs, tpidrEl0 := 0#64, dit := dit, exclFails := excl, fpsr := fpsr, cpu := ditCpu, mem := m, os := ({} : LinuxOsState) }
private theorem mkState_ctEntryOk {syms} (model : LeakageModel) (entry_pc sp lr : BitVec 64) (dit : Bool) (excl : List Bool) (fpsr : BitVec 32)
    (hdit : model.entryDit dit) (hsp : (sp &&& 15#64) = 0#64) (m : Memory) (hva : UserVaMapped m)
    (hcode : ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } m) (regs : RegFile) (hlr : regs.read 30#5 = lr) :
    CtEntryOk model (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms }) entry_pc WellFormedEntry { sp := sp, lr := lr, tpidrEl0 := 0#64, dit := dit, exclFails := excl, fpcr := 0#32, fpsr := fpsr, cpu := ditCpu } (mkState entry_pc sp regs dit excl fpsr m) :=
  ⟨⟨rfl, rfl, by simp [mkState, CpuState.spAligned, hsp], rfl⟩, by simp [mkState, CallEnv.ofState, CpuState.readReg64, hlr],
   by
     have hval : ditCpu.Valid := by decide
     cases model with
     | classicCt => exact ⟨trivial, hval⟩
     | armFeatDit dp => cases dp <;> exact ⟨hdit, hval, rfl⟩
     | armFeatDitPlusFmov dp => cases dp <;> exact ⟨hdit, hval, rfl⟩,
   ⟨hva, ⟨by change 0#64 &&& ~~~0#64 = 0#64; rfl, by change 0#64 &&& ~~~SIGABRT_MASK = 0#64; decide⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, hcode, fun _ _ => rfl⟩

/-! ## 4. Functions 1 & 2: `chacha20_quarter_round` (`0x201120`) & `chacha20_qr_self_dit` (`0x201204`) -/

private def chacha20QrBytes : List (BitVec 8) :=
  leBytes32 0x29402408#32 ++ leBytes32 0x2941280b#32 ++ leBytes32 0x0b080128#32 ++ leBytes32 0x4a08014a#32 ++ leBytes32 0x138a414a#32 ++ leBytes32 0x0b0b014b#32 ++
  leBytes32 0x4a090169#32 ++ leBytes32 0x13895129#32 ++ leBytes32 0x0b080128#32 ++ leBytes32 0x4a0a010a#32 ++ leBytes32 0x138a614a#32 ++ leBytes32 0x0b0b014b#32 ++
  leBytes32 0x4a090169#32 ++ leBytes32 0x2901280b#32 ++ leBytes32 0x13896529#32 ++ leBytes32 0x29002408#32 ++ leBytes32 0xd65f03c0#32
private def chacha20QrSelfDitBytes : List (BitVec 8) := leBytes32 0xd503415f#32 ++ chacha20QrBytes
private theorem arm64Text_qr_at_00 : (arm64TextBytes.drop 0x00).take 0x44 = chacha20QrBytes := by decide +kernel
private theorem arm64Text_qr_selfDit_at_e4 : (arm64TextBytes.drop 0xe4).take 0x48 = chacha20QrSelfDitBytes := by decide +kernel
private theorem chacha20Qr_ct_ok : checkCtBytes (.armFeatDit .callerEnabled) chacha20QrBytes 0 (AbsState.mkEntry [0]) = true := by decide
private theorem chacha20QrSelfDit_ct_ok : checkCtBytes (.armFeatDit .selfEnabled) chacha20QrSelfDitBytes 0 (AbsState.mkEntry [0] [] (AbsState.ditOfModel (.armFeatDit .selfEnabled))) = true := by decide
private theorem pack4u32_split4 (p : BitVec 64) (a b c d : BitVec 32) : (p ↦ₛ pack4u32 a b c d) = ((p ↦ₛ leBytes32 a) ⋆ ((p + 4#64) ↦ₛ leBytes32 b) ⋆ ((p + 8#64) ↦ₛ leBytes32 c) ⋆ ((p + 12#64) ↦ₛ leBytes32 d)) := by
  unfold pack4u32; rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]; simp only [List.length_append, leBytes32, List.length_cons, List.length_nil, AtomSep.Effects.sepProp_sepConj_assoc]
private theorem pack4u32_writePair {m : Memory} {p : BitVec 64} {a b a' b' : BitVec 32} {R : Specs.Dsl.SepProp} (hsat : m ⊨ (p ↦ₛ leBytes32 a) ⋆ ((p + 4#64) ↦ₛ leBytes32 b) ⋆ R) :
    (m.write32 p a').write32 (p + 4#64) b' ⊨ (p ↦ₛ leBytes32 a') ⋆ ((p + 4#64) ↦ₛ leBytes32 b') ⋆ R := by
  have h1 := AtomSep.Effects.mem_writeBytes_pointsToBytes_frame (new := leBytes32 a') hsat (by simp [leBytes32]); rw [← mem_write32_eq_writeBytes] at h1
  have h2 := AtomSep.Effects.mem_writeBytes_pointsToBytes_frame (new := leBytes32 b') (sat_swap h1) (by simp [leBytes32]); rw [← mem_write32_eq_writeBytes] at h2; exact sat_swap h2
private def w32Step (s : State) (r : Reg) (v : BitVec 32) : State := (s.writeReg64 r (v.zeroExtend 64)).advancePC
private theorem w32Step_pc (s : State) (r : Reg) (v : BitVec 32) : (w32Step s r v).pc = s.pc + 4#64 := rfl
private theorem w32Step_r32 (s : State) (r1 r2 : Reg) (v : BitVec 32) (h1 : match r1 with | .gpr i => i ≠ 31#5 | _ => False) (h2 : match r2 with | .gpr _ => True | _ => False) :
    (w32Step s r1 v).readReg32 r2 = if r2 = r1 then v else s.readReg32 r2 := by
  cases r1 with
  | gpr i => cases r2 with
    | gpr j =>
      simp only [w32Step, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write, beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases hji : j = i <;> first | (subst hji; simp [h1]) | simp [hji]
    | _ => exact False.elim h2
  | _ => exact False.elim h1
private theorem w32Step_x0 (s : State) (r : Reg) (v : BitVec 32) (hr : match r with | .gpr i => i ≠ 0#5 | _ => False) : (w32Step s r v).readReg64 .x0 = s.readReg64 .x0 := by
  cases r with | gpr i => simp only [w32Step, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]; by_cases h31 : (i == 31#5) = true <;> simp [h31, Ne.symm hr] | _ => exact False.elim hr
private theorem execLdp_w32 {s : State} {rt1 rt2 : Reg} {p off : BitVec 64} {v1 v2 : BitVec 32} (hx0 : s.readReg64 .x0 = p)
    (hcr1 : s.mem.canRead (p + off) 4 = true) (hcr2 : s.mem.canRead (p + off + 4#64) 4 = true) (hu1 : s.untagDataAddr (p + off) = p + off) (hu2 : s.untagDataAddr (p + off + 4#64) = p + off + 4#64) (hr1 : s.mem.read32 (p + off) = v1) (hr2 : s.mem.read32 (p + off + 4#64) = v2) :
    execInstPure (.ldp .W32 false rt1 rt2 (.Offset .x0 off)) s = ((s.writeReg64 rt1 (v1.zeroExtend 64)).writeReg64 rt2 (v2.zeroExtend 64)).advancePC := by
  simp [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hx0, hu1, hu2, hcr1, hcr2, Mem.readSized, MemWidth.bytes, hr1, hr2, CpuState.writeReg]
private theorem execStp_w32 {s : State} {rt1 rt2 : Reg} {p off : BitVec 64} {v1 v2 : BitVec 32} (hx0 : s.readReg64 .x0 = p)
    (hcw1 : s.mem.canWrite (p + off) 4 = true) (hcw2 : s.mem.canWrite (p + off + 4#64) 4 = true) (hu1 : s.untagDataAddr (p + off) = p + off) (hu2 : s.untagDataAddr (p + off + 4#64) = p + off + 4#64) (hr1 : s.readReg32 rt1 = v1) (hr2 : s.readReg32 rt2 = v2) :
    execInstPure (.stp .W32 rt1 rt2 (.Offset .x0 off)) s = (s.storeMem ((s.mem.write32 (p + off) v1).write32 (p + off + 4#64) v2)).advancePC := by
  simp [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hx0, hu1, hu2, hcw1, hcw2, Mem.writeSized, MemWidth.bytes, CpuState.readReg32] at hr1 hr2 ⊢; rw [hr1, hr2]
private theorem execAdd32 {s : State} {rd rn rm : Reg} {x y : BitVec 32} (hn : s.readReg32 rn = x) (hm : s.readReg32 rm = y) : execInstPure (.addSubShift .W32 .ADD rd rn rm .LSL 0) s = w32Step s rd (x + y) := by
  have hawc : (AddWithCarry32 x y false).1 = x + y := by simp [AddWithCarry32]; bv_omega
  simp [w32Step, execInstPure, execAddSubShift, evalAddSub, shiftVal, shift32, CpuState.readReg, CpuState.writeReg, hn, hm, hawc]
private theorem execEor32 {s : State} {rd rn rm : Reg} {x y : BitVec 32} (hn : s.readReg32 rn = x) (hm : s.readReg32 rm = y) : execInstPure (.logicalShift .W32 .EOR rd rn rm .LSL 0) s = w32Step s rd (x ^^^ y) := by
  have hx : ((x.zeroExtend 64) ^^^ (y.zeroExtend 64)).truncate 32 = x ^^^ y := by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  simp [w32Step, execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.writeReg, hn, hm, hx]
private theorem execExtr32 {s : State} {rd : Reg} {x : BitVec 32} {k : Nat} (hk : k < 32) (hr : s.readReg32 rd = x) : execInstPure (.extr .W32 rd rd rd k) s = w32Step s rd (rotl32 x (32 - k)) := by
  simp [w32Step, execInstPure, CpuState.writeReg, hr, extr32_shr_eq_rotl32 x k hk]
private theorem chacha20Qr_alu_stepReaches {base : BitVec 64} {ws : Array (BitVec 32)} {idx0 : Nat} {s2 : State} {a b c d : BitVec 32} (hreg : CodeRegionOk base ws s2) (hsz : idx0 + 17 ≤ ws.size)
    (hdec : ∀ k (hk : k < 17) inst, Arm64.decode ((bytesToWordList chacha20QrBytes).getD k 0#32) = some inst → Arm64.decode (ws[idx0 + k]'(by omega)) = some inst)
    (hpc : s2.pc = base + BitVec.ofNat 64 (4 * (idx0 + 2))) (hrun : s2.status = .Running) (hmov : s2.sve.pendingMovprfx = none) (r8 : s2.readReg32 .x8 = a) (r9 : s2.readReg32 .x9 = b) (r10 : s2.readReg32 .x10 = d) (r11 : s2.readReg32 .x11 = c) :
    let a1 := a + b; let d1 := rotl32 (d ^^^ a1) 16; let c1 := c + d1; let b1 := rotl32 (b ^^^ c1) 12; let a2 := a1 + b1; let d2 := rotl32 (d1 ^^^ a2) 8; let c2 := c1 + d2
    StepReaches Program.pureMem (fun s13 => CodeRegionOk base ws s13 ∧ s13.pc = base + BitVec.ofNat 64 (4 * (idx0 + 13)) ∧ s13.status = .Running ∧
      s13.sve.pendingMovprfx = none ∧
      s13.mem = s2.mem ∧ s13.sp = s2.sp ∧ s13.vregs = s2.vregs ∧ s13.tpidrEl0 = s2.tpidrEl0 ∧ s13.fpcr = s2.fpcr ∧ s13.tbi0 = s2.tbi0 ∧
      s13.readReg64 .x0 = s2.readReg64 .x0 ∧ (∀ i : BitVec 5, 19 ≤ i.toNat → s13.regs.read i = s2.regs.read i) ∧
      s13.readReg32 .x8 = a2 ∧ s13.readReg32 .x9 = b1 ^^^ c2 ∧ s13.readReg32 .x10 = d2 ∧ s13.readReg32 .x11 = c2) s2 := by
  have pcAdd : ∀ n, (base + BitVec.ofNat 64 (4 * n)) + 4#64 = base + BitVec.ofNat 64 (4 * (n + 1)) := fun n => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (base + BitVec.ofNat 64 ·) (by omega)
  let a1 := a + b; let d1 := rotl32 (d ^^^ a1) 16; let c1 := c + d1; let b1 := rotl32 (b ^^^ c1) 12; let a2 := a1 + b1; let d2 := rotl32 (d1 ^^^ a2) 8; let c2 := c1 + d2
  refine stepReaches_eq (s' := w32Step _ .x8 a1) hreg (by omega) hpc hrun (hdec 2 (by omega) (.addSubShift .W32 .ADD .x8 .x9 .x8 .LSL 0) (by decide)) (by decide) (by rw [execAdd32 r9 r8, BitVec.add_comm b a]) fun hr3 => ?_
  refine stepReaches_eq (s' := w32Step _ .x10 (d ^^^ a1)) hr3 (by omega) (by rw [w32Step_pc, hpc, pcAdd]) hrun (hdec 3 (by omega) (.logicalShift .W32 .EOR .x10 .x10 .x8 .LSL 0) (by decide)) (by decide) (execEor32 (by simp [w32Step_r32, r10]) (by simp [w32Step_r32])) fun hr4 => ?_
  refine stepReaches_eq (s' := w32Step _ .x10 d1) hr4 (by omega) (by simp only [w32Step_pc, hpc, pcAdd]) hrun (hdec 4 (by omega) (.extr .W32 .x10 .x10 .x10 16) (by decide)) (by decide) (execExtr32 (by decide) (by simp [w32Step_r32])) fun hr5 => ?_
  refine stepReaches_eq (s' := w32Step _ .x11 c1) hr5 (by omega) (by simp only [w32Step_pc, hpc, pcAdd]) hrun (hdec 5 (by omega) (.addSubShift .W32 .ADD .x11 .x10 .x11 .LSL 0) (by decide)) (by decide) (by rw [execAdd32 (x := d1) (y := c) (by simp [w32Step_r32]) (by simp [w32Step_r32, r11]), BitVec.add_comm d1 c]) fun hr6 => ?_
  refine stepReaches_eq (s' := w32Step _ .x9 (b ^^^ c1)) hr6 (by omega) (by simp only [w32Step_pc, hpc, pcAdd]) hrun (hdec 6 (by omega) (.logicalShift .W32 .EOR .x9 .x11 .x9 .LSL 0) (by decide)) (by decide) (by rw [execEor32 (x := c1) (y := b) (by simp [w32Step_r32]) (by simp [w32Step_r32, r9]), BitVec.xor_comm c1 b]) fun hr7 => ?_
  refine stepReaches_eq (s' := w32Step _ .x9 b1) hr7 (by omega) (by simp only [w32Step_pc, hpc, pcAdd]) hrun (hdec 7 (by omega) (.extr .W32 .x9 .x9 .x9 20) (by decide)) (by decide) (execExtr32 (by decide) (by simp [w32Step_r32])) fun hr8 => ?_
  refine stepReaches_eq (s' := w32Step _ .x8 a2) hr8 (by omega) (by simp only [w32Step_pc, hpc, pcAdd]) hrun (hdec 8 (by omega) (.addSubShift .W32 .ADD .x8 .x9 .x8 .LSL 0) (by decide)) (by decide) (by rw [execAdd32 (x := b1) (y := a1) (by simp [w32Step_r32]) (by simp [w32Step_r32]), BitVec.add_comm b1 a1]) fun hr9 => ?_
  refine stepReaches_eq (s' := w32Step _ .x10 (d1 ^^^ a2)) hr9 (by omega) (by simp only [w32Step_pc, hpc, pcAdd]) hrun (hdec 9 (by omega) (.logicalShift .W32 .EOR .x10 .x8 .x10 .LSL 0) (by decide)) (by decide) (by rw [execEor32 (x := a2) (y := d1) (by simp [w32Step_r32]) (by simp [w32Step_r32]), BitVec.xor_comm a2 d1]) fun hr10 => ?_
  refine stepReaches_eq (s' := w32Step _ .x10 d2) hr10 (by omega) (by simp only [w32Step_pc, hpc, pcAdd]) hrun (hdec 10 (by omega) (.extr .W32 .x10 .x10 .x10 24) (by decide)) (by decide) (execExtr32 (by decide) (by simp [w32Step_r32])) fun hr11 => ?_
  refine stepReaches_eq (s' := w32Step _ .x11 c2) hr11 (by omega) (by simp only [w32Step_pc, hpc, pcAdd]) hrun (hdec 11 (by omega) (.addSubShift .W32 .ADD .x11 .x10 .x11 .LSL 0) (by decide)) (by decide) (by rw [execAdd32 (x := d2) (y := c1) (by simp [w32Step_r32]) (by simp [w32Step_r32]), BitVec.add_comm d2 c1]) fun hr12 => ?_
  refine stepReaches_eq (s' := w32Step _ .x9 (b1 ^^^ c2)) hr12 (by omega) (by simp only [w32Step_pc, hpc, pcAdd]) hrun (hdec 12 (by omega) (.logicalShift .W32 .EOR .x9 .x11 .x9 .LSL 0) (by decide)) (by decide) (by rw [execEor32 (x := c2) (y := b1) (by simp [w32Step_r32]) (by simp [w32Step_r32]), BitVec.xor_comm c2 b1]) fun hr13 => ?_
  exact .here ⟨hr13, by simp only [w32Step_pc, hpc, pcAdd], hrun, hmov, rfl, rfl, rfl, rfl, rfl, rfl, by repeat rw [w32Step_x0 _ _ _ (by decide)],
    fun i hi => by simp only [w32Step, CpuState.advancePC, Reg.x8, Reg.x9, Reg.x10, Reg.x11]; repeat rw [writeReg64_regs_lt19 _ _ _ _ (by decide) hi],
    by simp [w32Step_r32]; rfl, by simp [w32Step_r32]; rfl, by simp [w32Step_r32]; rfl, by simp [w32Step_r32]; rfl⟩

/-- Shared pure `.erased` proof for the 17-insn ChaCha20 QR body (`chacha20_quarter_round` and `chacha20_qr_self_dit`). -/
private theorem chacha20Qr_body_stepReaches {base : BitVec 64} {ws : Array (BitVec 32)} {idx0 : Nat} {s0 s : State} {stPtr : BitVec 64} {a b c d : BitVec 32} {R : Specs.Dsl.SepProp}
    (hreg : CodeRegionOk base ws s) (hsz : idx0 + 17 ≤ ws.size) (hw : ws.extract idx0 (idx0 + 17) = (bytesToWordList chacha20QrBytes).toArray)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx0)) (hrun : s.status = .Running) (hmov : s.sve.pendingMovprfx = none) (hva : UserVaMapped s.mem) (hx0 : s.readReg64 .x0 = stPtr) (hsat : s.mem ⊨ (stPtr ↦ₛ pack4u32 a b c d) ⋆ R) (hcc : Ccp s0 s) :
    StepReaches Program.pureMem (fun sf => Returned s0 sf ∧ CallingConventionPreservedWith .sysvPreserveTpidr s0 sf ∧
      (sf.mem ⊨ (stPtr ↦ₛ pack4u32 (chacha20QuarterRound a b c d).1 (chacha20QuarterRound a b c d).2.1 (chacha20QuarterRound a b c d).2.2.1 (chacha20QuarterRound a b c d).2.2.2) ⋆ R)) s := by
  have hdec : ∀ k (hk : k < 17) inst, Arm64.decode ((bytesToWordList chacha20QrBytes).getD k 0#32) = some inst → Arm64.decode (ws[idx0 + k]'(by omega)) = some inst := by
    intro k hk _ h; have h1 := congrArg (fun arr : Array (BitVec 32) => arr[k]?) hw; have hk' : k < (bytesToWordList chacha20QrBytes).length := by simpa [chacha20QrBytes, bytesToWordList, leBytes32] using hk
    rw [Array.getElem?_extract, ite_eq_left (by omega), Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by simpa using hk')] at h1; rw [Option.some.inj h1]; simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] using h
  rw [pack4u32_split4] at hsat
  have hsatAB : s.mem ⊨ (stPtr ↦ₛ leBytes32 a) ⋆ ((stPtr + 4#64) ↦ₛ leBytes32 b) ⋆ (((stPtr + 8#64) ↦ₛ leBytes32 c) ⋆ ((stPtr + 12#64) ↦ₛ leBytes32 d) ⋆ R) := sat_eq (by ac_rfl) hsat
  have hsatCD : s.mem ⊨ ((stPtr + 8#64) ↦ₛ leBytes32 c) ⋆ ((stPtr + 12#64) ↦ₛ leBytes32 d) ⋆ ((stPtr ↦ₛ leBytes32 a) ⋆ ((stPtr + 4#64) ↦ₛ leBytes32 b) ⋆ R) := sat_eq (by ac_rfl) hsatAB
  obtain ⟨hcrA, _, hrA⟩ := pointsToBytes_leBytes32_props hsatAB; obtain ⟨hcrB, _, hrB⟩ := pointsToBytes_leBytes32_props (sat_swap hsatAB)
  obtain ⟨hcrC, hcwC, hrC⟩ := pointsToBytes_leBytes32_props hsatCD; obtain ⟨hcrD, hcwD, hrD⟩ := pointsToBytes_leBytes32_props (sat_swap hsatCD)
  have huA := untag_of_canRead hva hcrA; have huB := untag_of_canRead hva hcrB; have huC := untag_of_canRead hva hcrC; have huD := untag_of_canRead hva hcrD
  have ha0 : stPtr + 0#64 = stPtr := BitVec.add_zero stPtr; have ha84 : stPtr + 8#64 + 4#64 = stPtr + 12#64 := by bv_omega
  have pcAdd : ∀ n, (base + BitVec.ofNat 64 (4 * n)) + 4#64 = base + BitVec.ofNat 64 (4 * (n + 1)) := fun n => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (base + BitVec.ofNat 64 ·) (by omega)
  let a1 := a + b; let d1 := rotl32 (d ^^^ a1) 16; let c1 := c + d1; let b1 := rotl32 (b ^^^ c1) 12; let a2 := a1 + b1; let d2 := rotl32 (d1 ^^^ a2) 8; let c2 := c1 + d2; let b2 := rotl32 (b1 ^^^ c2) 7
  let s1 := ((s.writeReg64 .x8 (a.zeroExtend 64)).writeReg64 .x9 (b.zeroExtend 64)).advancePC
  refine stepReaches_eq (s' := s1) hreg (by omega) hpc hrun (hdec 0 (by omega) (.ldp .W32 false .x8 .x9 (.Offset .x0 0#64)) (by decide)) (by decide) (execLdp_w32 hx0 (by rw [ha0]; exact hcrA) (by rw [ha0]; exact hcrB) (by rw [ha0]; exact huA) (by rw [ha0]; exact huB) (by rw [ha0]; exact hrA) (by rw [ha0]; exact hrB)) fun hreg1 => ?_
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * (idx0 + 1)) := by change s.pc + 4#64 = _; rw [hpc, pcAdd]
  let s2 := ((s1.writeReg64 .x11 (c.zeroExtend 64)).writeReg64 .x10 (d.zeroExtend 64)).advancePC
  refine stepReaches_eq (s' := s2) hreg1 (by omega) hs1_pc hrun (hdec 1 (by omega) (.ldp .W32 false .x11 .x10 (.Offset .x0 8#64)) (by decide)) (by decide) (execLdp_w32 (by simpa [s1, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write, Reg.x0, Reg.x8, Reg.x9] using hx0) hcrC (by rw [ha84]; exact hcrD) huC (by rw [ha84]; exact huD) hrC (by rw [ha84]; exact hrD)) fun hreg2 => ?_
  have hx0_2 : s2.readReg64 .x0 = stPtr := by simpa [s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] using hx0
  refine stepReaches_bind (chacha20Qr_alu_stepReaches (a := a) (b := b) (c := c) (d := d) hreg2 hsz hdec (by change s1.pc + 4#64 = _; rw [hs1_pc, pcAdd]) hrun hmov
    (by simp [s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write]) (by simp [s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write])
    (by simp [s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write]) (by simp [s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write]))
    fun s13 ⟨hreg13, hs13_pc, hs13_run, hs13_mov, hs13_mem, hs13_sp, hs13_v, hs13_tp, hs13_fpcr, hs13_tbi, hs13_x0', hs13_cr, hs13_r8, hs13_r9, hs13_r10, hs13_r11⟩ => ?_
  have hs13_mem' : s13.mem = s.mem := hs13_mem; have hs13_x0 : s13.readReg64 .x0 = stPtr := hs13_x0'.trans hx0_2; have hs13_ut : ∀ p, s13.untagDataAddr p = s.untagDataAddr p := fun p => by simp [CpuState.untagDataAddr, hs13_tbi]; rfl
  let m14 := (s.mem.write32 (stPtr + 8#64) c2).write32 (stPtr + 12#64) d2; let s14 := (s13.storeMem m14).advancePC
  refine stepReaches_eq (s' := s14) hreg13 (by omega) hs13_pc hs13_run (hdec 13 (by omega) (.stp .W32 .x11 .x10 (.Offset .x0 8#64)) (by decide)) (by decide) (by simpa [m14, s14, ha84, hs13_mem'] using execStp_w32 hs13_x0 (by rw [hs13_mem']; exact hcwC) (by rw [hs13_mem', ha84]; exact hcwD) ((hs13_ut _).trans huC) (by rw [ha84]; exact (hs13_ut _).trans huD) hs13_r11 hs13_r10) (fun hreg14 => ?_) hs13_mov
  have hs14_pc : s14.pc = base + BitVec.ofNat 64 (4 * (idx0 + 14)) := by change s13.pc + 4#64 = _; rw [hs13_pc, pcAdd]
  let s15 := w32Step s14 .x9 b2
  refine stepReaches_eq (s' := s15) hreg14 (by omega) hs14_pc hs13_run (hdec 14 (by omega) (.extr .W32 .x9 .x9 .x9 25) (by decide)) (by decide) (execExtr32 (by decide) (show s14.readReg32 .x9 = b1 ^^^ c2 from hs13_r9)) (fun hreg15 => ?_) hs13_mov
  have hsat14AB : m14 ⊨ (stPtr ↦ₛ leBytes32 a) ⋆ ((stPtr + 4#64) ↦ₛ leBytes32 b) ⋆ (((stPtr + 8#64) ↦ₛ leBytes32 c2) ⋆ ((stPtr + 12#64) ↦ₛ leBytes32 d2) ⋆ R) := by
    have h1 := pack4u32_writePair (p := stPtr + 8#64) (a' := c2) (b' := d2) (by rw [ha84]; exact hsatCD); rw [ha84] at h1; exact sat_eq (by ac_rfl) h1
  have hs15_pc : s15.pc = base + BitVec.ofNat 64 (4 * (idx0 + 15)) := by rw [w32Step_pc, hs14_pc, pcAdd]
  let mf := (m14.write32 stPtr a2).write32 (stPtr + 4#64) b2; let s16 := (s15.storeMem mf).advancePC
  refine stepReaches_eq (s' := s16) hreg15 (by omega) hs15_pc hs13_run (hdec 15 (by omega) (.stp .W32 .x8 .x9 (.Offset .x0 0#64)) (by decide)) (by decide) (by
    have hs15_mem : s15.mem = m14 := rfl
    have htr8 : s15.readReg32 .x8 = a2 := by simp [s15, w32Step_r32]; exact hs13_r8
    have htr9 : s15.readReg32 .x9 = b2 := by simp [s15, w32Step_r32]
    have h := execStp_w32 ((w32Step_x0 s14 .x9 b2 (by decide)).trans hs13_x0) (by rw [ha0, hs15_mem]; exact (pointsToBytes_leBytes32_props hsat14AB).2.1) (by rw [ha0, hs15_mem]; exact (pointsToBytes_leBytes32_props (sat_swap hsat14AB)).2.1) (by rw [ha0]; exact (hs13_ut _).trans huA) (by rw [ha0]; exact (hs13_ut _).trans huB) htr8 htr9
    rw [ha0, hs15_mem] at h; exact h) (fun hreg16 => ?_) hs13_mov
  refine stepReaches_exec hreg16 (by omega) (by change s15.pc + 4#64 = _; rw [hs15_pc, pcAdd]) hs13_run (hdec 16 (by omega) (.ret .lr) (by decide)) (by decide) (StepReaches.here ?_) hs13_mov
  have hcc16 : Ccp s0 s16 := ccp_step_scratch hcc hs13_sp (fun i hi => ((writeReg64_regs_lt19 s14 9#5 i _ (by decide) hi).trans (hs13_cr i hi)).trans (by simp only [s2, s1, CpuState.advancePC, Reg.x8, Reg.x9, Reg.x10, Reg.x11]; repeat rw [writeReg64_regs_lt19 _ _ _ _ (by decide) hi])) hs13_v hs13_tp hs13_fpcr
  have hsatf : s16.mem ⊨ (stPtr ↦ₛ pack4u32 a2 b2 c2 d2) ⋆ R := by rw [pack4u32_split4]; exact sat_eq (by ac_rfl) (pack4u32_writePair (a' := a2) (b' := b2) hsat14AB)
  have hqr : chacha20QuarterRound a b c d = (a2, b2, c2, d2) := rfl; simp only [hqr]; exact ret_post hcc16 hs13_run hsatf
private theorem chacha20QrEnc_total {syms} (ditPol : DitPolicy) (entry : BitVec 64) :
    chacha20QrEnc.TotalOnSecrets (.armFeatDit ditPol) .noSyscalls (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms }) entry := by
  have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  refine ⟨⟨()⟩, fun _ => ⟨(0#32, 0#32, 0#32, 0#32)⟩, ⟨(), trivial⟩, fun _ => ⟨0x300000#64, 0x400000#64, by decide, by decide, fun i hi => by rw [BitVec.toNat_add, (by decide : (0x400000#64 : BitVec 64).toNat = 0x400000), BitVec.toNat_ofNat]; omega⟩, ?_, ?_⟩
  · intro sp stPtr _ hsp hvl; refine ⟨0#64, 0#32, ditCpu, (), fun lr dit exclFails fpsr hdit s => ?_⟩
    generalize hbs : pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2 = bs; have hlen : (List.replicate 16 0#8).length = bs.length := by rw [← hbs]; simp [pack4u32, leBytes32]
    have hsat0 : mkElfRwMem [(stPtr, 16)] ⊨ (stPtr ↦ₛ List.replicate 16 0#8) ⋆ Specs.Dsl.emp := by rw [dsl_sep_emp_right]; exact ⟨zeroHeap stPtr 16, zeroHeap_holds stPtr 16 (Nat.le_trans hvl.1 hlim), zeroHeap_matches [(stPtr, 16)] stPtr 16 List.mem_cons_self hvl.2⟩
    have ⟨hva', hcode', hsat'⟩ := patchBuf hsat0 hlen (mkElfRwMem_userVa [(stPtr, 16)] (by simp [hvl.1])) (mkElfRwMem_elfCodeLoaded (syms := syms) _)
    let regs := (RegFile.empty.write 30#5 lr).write 0#5 stPtr
    exact ⟨mkState entry sp regs dit exclFails fpsr ((mkElfRwMem [(stPtr, 16)]).writeBytes stPtr bs), Specs.Dsl.emp, mkState_ctEntryOk (.armFeatDit ditPol) entry sp lr dit exclFails fpsr hdit hsp _ hva' hcode' regs rfl, rfl, by dsimp only [chacha20QrEnc]; rw [hbs, AtomSep.Effects.sepProp_sepConj_assoc]; exact dsl_sat_pure_intro rfl hsat'⟩
  · intro cenv _ stPtr _ s₁ R₁ s0₁ _ hct₁ _ hsat₁ s₂
    dsimp only [chacha20QrEnc] at hsat₁ ⊢; rw [AtomSep.Effects.sepProp_sepConj_assoc] at hsat₁; obtain ⟨hx0, hbuf₁⟩ := dsl_sat_pure_elim hsat₁
    generalize hbs₁ : pack4u32 s₁.1 s₁.2.1 s₁.2.2.1 s₁.2.2.2 = bs₁ at hbuf₁; generalize hbs₂ : pack4u32 s₂.1 s₂.2.1 s₂.2.2.1 s₂.2.2.2 = bs₂
    have ⟨hva', hcode', hsat'⟩ := patchBuf (new := bs₂) hbuf₁ (by rw [← hbs₁, ← hbs₂]; simp [pack4u32, leBytes32]) hct₁.2.2.2.1.1 hct₁.2.2.2.2.1
    exact ⟨{ s0₁ with mem := s0₁.mem.writeBytes stPtr bs₂ }, R₁, ⟨hct₁.1, hct₁.2.1, hct₁.2.2.1, ⟨hva', hct₁.2.2.2.1.2⟩, hcode', hct₁.2.2.2.2.2⟩, rfl, by rw [AtomSep.Effects.sepProp_sepConj_assoc]; exact dsl_sat_pure_intro hx0 hsat'⟩

private theorem qr_lifted (ditPol : DitPolicy) (name : String) (off len : Nat) (entry : BitVec 64) (bs : List (BitVec 8))
    (hName : String.ofList ((asciiBytes name).map (fun b => Char.ofNat b.toNat)) = name) (hsym : AtomSep.DslBridge.fastCheckUniqueSym cryptoAcidArm64Bytes (asciiBytes name) entry = true)
    (hbound : off + len ≤ 0x1c4) (hslice : (arm64TextBytes.drop off).take len = bs) (hEntry : entry = 0x201120#64 + BitVec.ofNat 64 off)
    (hMask : (entry &&& 3#64) = 0#64) (hInRx : 0x201000 ≤ entry.toNat ∧ entry.toNat + 4 ≤ 0x201000 + 0x1000) (hAl : entry.toNat % 4 = 0)
    (hct : checkCtBytes (.armFeatDit ditPol) bs 0 (AbsState.mkEntry [0] [] (AbsState.ditOfModel (.armFeatDit ditPol))) = true) (hMod4 : bs.length % 4 = 0)
    (hbody : ∀ (stPtr : BitVec 64) (s : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) (R : Specs.Dsl.SepProp) (s0 : State),
      CodeRegionOk entry (bytesToWordList bs).toArray s0 → s0.pc = entry → s0.status = .Running → s0.sve.pendingMovprfx = none → UserVaMapped s0.mem → s0.readReg64 .x0 = stPtr → (s0.mem ⊨ (stPtr ↦ₛ pack4u32 s.1 s.2.1 s.2.2.1 s.2.2.2) ⋆ R) →
      StepReaches Program.pureMem (fun sf => Returned s0 sf ∧ CallingConventionPreservedWith .sysvPreserveTpidr s0 sf ∧ (sf.mem ⊨ (stPtr ↦ₛ pack4u32 (chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2).1 (chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2).2.1 (chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2).2.2.1 (chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2).2.2.2) ⋆ R)) s0) :
    cryptoAcidArm64Lib.computesCt (.armFeatDit ditPol) .noSyscalls name (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2) chacha20QrEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidArm64_parse_exists
  have hcode : ∀ m, ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } m → CodeBytesLoaded entry bs m := fun m hm => hEntry ▸ elfCodeLoaded_to_slice hm hbound hslice
  exact hName ▸ elfLib_computesCt_of_subroutine_ok_ct_lift (lib := cryptoAcidArm64Lib) (target := asciiBytes name) (base := entry) (entry_pc := entry) (segStart := 0x201000) (segLen := 0x1000) (bs := bs) (entryIdx := 0) (pubGprs := [0]) (pubVregs := []) (prog_e := Program.pureMem) (abi := .sysvPreserveTpidr)
    hparse hsym cryptoAcidArm64_hasRx hMask hInRx.1 hInRx.2 (chacha20QrEnc_total ditPol entry) hct hAl (BitVec.add_zero entry).symm hcode envNonSvcDet_noSyscalls (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [chacha20QrEnc] at h1 h2; rw [AtomSep.Effects.sepProp_sepConj_assoc] at h1 h2; exact ⟨fun i hi _ => by simp only [List.mem_singleton] at hi; subst hi; exact (dsl_sat_pure_elim h1).1.trans (dsl_sat_pure_elim h2).1.symm, fun _ h => nomatch h⟩)
    (fun ⟨stPtr, ⟨_, s⟩⟩ R s0 haapcs hwf hcl hic hpre => by dsimp only [FnEncoding.toSpec, chacha20QrEnc] at hpre ⊢; rw [AtomSep.Effects.sepProp_sepConj_assoc] at hpre; obtain ⟨hx0, hbuf⟩ := dsl_sat_pure_elim hpre; exact stepReaches_mono (hbody stPtr s R s0 (CodeRegionOk.of_codeBytesLoaded hAl hMod4 hcode hcl hic) haapcs.1 haapcs.2.1 haapcs.2.2.2 hwf.1 hx0 hbuf) fun _ h => Or.inl h)

/-- Standalone lifted `ElfLib.computesCt` certificate for Clang `-O2` `chacha20_quarter_round`. -/
public theorem chacha20_quarter_round_lifted_computesCt :
    cryptoAcidArm64Lib.computesCt (.armFeatDit .callerEnabled) .noSyscalls "chacha20_quarter_round" (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2) chacha20QrEnc :=
  qr_lifted .callerEnabled "chacha20_quarter_round" 0x00 0x44 0x201120#64 chacha20QrBytes (by decide) cryptoAcidArm64_sym_qr (by decide) arm64Text_qr_at_00 rfl (by decide) (by decide) (by decide) chacha20Qr_ct_ok (by decide)
    fun _ _ _ _ hreg hpc hrun hmov hva hx0 hbuf => chacha20Qr_body_stepReaches hreg (idx0 := 0) (by decide) rfl (by simpa using hpc) hrun hmov hva hx0 hbuf (ccp_refl _)

/-- Standalone lifted `ElfLib.computesCt` certificate for Clang `-O2` `chacha20_qr_self_dit`. -/
public theorem chacha20_qr_self_dit_lifted_computesCt :
    cryptoAcidArm64Lib.computesCt (.armFeatDit .selfEnabled) .noSyscalls "chacha20_qr_self_dit" (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2) chacha20QrEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidArm64_parse_exists
  let img : ElfImage := { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms }
  let entryInvDit : State → Prop := fun s => WellFormedEntry s ∧ s.cpu.dit = true
  have hcode : ∀ m, ElfCodeLoaded img m → CodeBytesLoaded 0x201204#64 chacha20QrSelfDitBytes m := fun m hm =>
    (rfl : (0x201204#64 : BitVec 64) = 0x201120#64 + BitVec.ofNat 64 0xe4) ▸ elfCodeLoaded_to_slice hm (by decide) arm64Text_qr_selfDit_at_e4
  have htotWf := chacha20QrEnc_total (syms := syms) .selfEnabled 0x201204#64
  have htotDit : chacha20QrEnc.TotalOnSecrets (.armFeatDit .selfEnabled) .noSyscalls (ElfCodeLoaded img) 0x201204#64 entryInvDit := by
    refine ⟨htotWf.1, htotWf.2.1, htotWf.2.2.1, htotWf.2.2.2.1, ?_, ?_⟩
    · intro sp loc p hsp hvl
      obtain ⟨tp, fp, cpu, ep, h⟩ := htotWf.2.2.2.2.1 sp loc p hsp hvl
      exact ⟨tp, fp, cpu, ep, fun lr dit excl fpsr hdit s => by
        obtain ⟨s0, R, hct, hpub, hpre⟩ := h lr dit excl fpsr hdit s
        exact ⟨s0, R, ⟨hct.1, hct.2.1, hct.2.2.1, ⟨hct.2.2.2.1, hct.2.2.1.2.2⟩, hct.2.2.2.2⟩, hpub, hpre⟩⟩
    · intro cenv ep loc p s₁ R₁ s0₁ hvl hct₁ hpub₁ hpre₁ s₂
      obtain ⟨s0₂, R₂, hct₂, hpub₂, hpre₂⟩ := htotWf.2.2.2.2.2 cenv ep loc p s₁ R₁ s0₁ hvl
        ⟨hct₁.1, hct₁.2.1, hct₁.2.2.1, hct₁.2.2.2.1.1, hct₁.2.2.2.2⟩ hpub₁ hpre₁ s₂
      exact ⟨s0₂, R₂, ⟨hct₂.1, hct₂.2.1, hct₂.2.2.1, ⟨hct₂.2.2.2.1, hct₂.2.2.1.2.2⟩, hct₂.2.2.2.2⟩, hpub₂, hpre₂⟩
  have hctDit : ComputesCT (.armFeatDit .selfEnabled) .noSyscalls (ElfCodeLoaded img) 0x201204#64 (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2) chacha20QrEnc .sysvPreserveTpidr entryInvDit :=
    computesCt_of_subroutine_ok_with (prog_e := Program.pureMem) (base := 0x201204#64) (bs := chacha20QrSelfDitBytes) (entryIdx := 0)
      (entryAbs := AbsState.mkEntry [0] [] (AbsState.ditOfModel (.armFeatDit .selfEnabled)))
      htotDit chacha20QrSelfDit_ct_ok (by decide) (BitVec.add_zero _).symm hcode envNonSvcDet_noSyscalls
      (fun s0 h => ⟨wellFormedEntry_writeReg64_lr s0 1#64 h.1, h.2⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun cenv _ loc p s₁ s₂ R₁ R₂ s0₁ s0₂ _ hct₁ hct₂ _ _ h1 h2 =>
        lowEqv_mkEntry_of_ctEntryOk
          ⟨hct₁.1, hct₁.2.1, hct₁.2.2.1, hct₁.2.2.2.1.1, hct₁.2.2.2.2⟩
          ⟨hct₂.1, hct₂.2.1, hct₂.2.2.1, hct₂.2.2.2.1.1, hct₂.2.2.2.2⟩
          (fun i hi _ => by
            simp only [List.mem_singleton] at hi; subst hi
            dsimp only [chacha20QrEnc] at h1 h2; rw [AtomSep.Effects.sepProp_sepConj_assoc] at h1 h2
            exact (dsl_sat_pure_elim h1).1.trans (dsl_sat_pure_elim h2).1.symm)
          (fun _ h => nomatch h))
      (fun ⟨stPtr, ⟨_, s⟩⟩ R s0 haapcs hwfDit hcl hic hpre => by
        dsimp only [FnEncoding.toSpec, chacha20QrEnc] at hpre ⊢
        rw [AtomSep.Effects.sepProp_sepConj_assoc] at hpre
        obtain ⟨hx0, hbuf⟩ := dsl_sat_pure_elim hpre
        have hreg := CodeRegionOk.of_codeBytesLoaded (by decide) (by decide) hcode hcl hic
        have hditCpu : s0.cpu.dit = true := hwfDit.2
        have hstep : execInstPure (.msrDitImm 1#4) s0 = (s0.setDit true).advancePC := by
          simp [execInstPure, hditCpu]
        refine stepReaches_mono (stepReaches_exec hreg (i := 0) (by decide) (by simpa using haapcs.1) haapcs.2.1 (by decide : Arm64.decode _ = some (.msrDitImm 1#4)) (by decide) ?_ haapcs.2.2.2) (fun _ h => Or.inl h)
        have hcc1 : Ccp s0 (execInstPure (.msrDitImm 1#4) s0) := by
          rw [hstep]; exact ccp_refl s0
        exact chacha20Qr_body_stepReaches (hreg.execInstPure _) (idx0 := 1) (by decide) (by decide)
          (by rw [hstep]; simp [CpuState.setDit, CpuState.advancePC, haapcs.1])
          (by rw [hstep]; exact haapcs.2.1) (by rw [hstep]; exact haapcs.2.2.2) (by rw [hstep]; exact hwfDit.1.1)
          (by rw [hstep]; exact hx0) (by rw [hstep]; exact hbuf) hcc1)
  have hctWf : ComputesCT (.armFeatDit .selfEnabled) .noSyscalls (ElfCodeLoaded img) 0x201204#64 (fun _ s => chacha20QuarterRound s.1 s.2.1 s.2.2.1 s.2.2.2) chacha20QrEnc .sysvPreserveTpidr WellFormedEntry :=
    ⟨htotWf, fun oracle horacle cenv envPub loc p hvl => by
      obtain ⟨tr, exEnv, exSt, hbody⟩ := hctDit.2 oracle horacle cenv envPub loc p hvl
      exact ⟨tr, exEnv, exSt, fun s R s0 hct hpub hpre => hbody s R s0 ⟨hct.1, hct.2.1, hct.2.2.1, ⟨hct.2.2.2.1, hct.2.2.1.2.2⟩, hct.2.2.2.2⟩ hpub hpre⟩⟩
  exact (by decide : String.ofList ((asciiBytes "chacha20_qr_self_dit").map (fun b => Char.ofNat b.toNat)) = "chacha20_qr_self_dit") ▸
    AtomSep.Effects.elfLib_computesCt_of_fastCheck (lib := cryptoAcidArm64Lib) (target := asciiBytes "chacha20_qr_self_dit") (entry := 0x201204#64) (segStart := 0x201000) (segLen := 0x1000)
      hparse cryptoAcidArm64_sym_selfDit cryptoAcidArm64_hasRx (by decide) (by decide) (by decide) hctWf

/-! ## 5. Function 3: `chacha20_xor_stream` (`0x201164`, Arbitrary Public Length) -/

private def chacha20XorBytes : List (BitVec 8) :=
  leBytes32 0xb40000e3#32 ++ leBytes32 0x38401428#32 ++ leBytes32 0xf1000463#32 ++ leBytes32 0x38401449#32 ++ leBytes32 0x4a080128#32 ++ leBytes32 0x38001408#32 ++ leBytes32 0x54ffff61#32 ++ leBytes32 0xd65f03c0#32
private theorem arm64Text_xor_at_44 : (arm64TextBytes.drop 0x44).take 0x20 = chacha20XorBytes := by decide +kernel
private theorem chacha20Xor_ct_ok : checkCtBytes (.armFeatDit .callerEnabled) chacha20XorBytes 0 (AbsState.mkEntry [0, 1, 2, 3]) = true := by decide
private theorem pointsToBytes_head_props {m : Memory} {a : BitVec 64} {b : BitVec 8} {rest : List (BitVec 8)} {R : Specs.Dsl.SepProp} (hsat : m ⊨ (a ↦ₛ (b :: rest)) ⋆ R) : m.canRead a 1 = true ∧ m.canWrite a 1 = true ∧ m.read8 a = b := by
  have h1 : m ⊨ (a ↦ₛ [b]) ⋆ ((a + 1#64) ↦ₛ rest) ⋆ R := by simpa [pointsToBytes, dsl_sep_emp_right, AtomSep.Effects.sepProp_sepConj_assoc] using hsat
  obtain ⟨hcr, hcw, hrb, _⟩ := AtomSep.Effects.pointsToBytes_canRead_canWrite_readBytes h1; simp only [List.length_singleton, Mem.readBytes, List.cons.injEq, and_true] at hcr hcw hrb; exact ⟨hcr, hcw, hrb⟩
private theorem pointsToBytes_head_write8 {m : Memory} {a : BitVec 64} {b b' : BitVec 8} {rest : List (BitVec 8)} {R : Specs.Dsl.SepProp} (hsat : m ⊨ (a ↦ₛ (b :: rest)) ⋆ R) : m.write8 a b' ⊨ (a ↦ₛ (b' :: rest)) ⋆ R := by
  have h1 : m ⊨ (a ↦ₛ [b]) ⋆ ((a + 1#64) ↦ₛ rest) ⋆ R := by simpa [pointsToBytes, dsl_sep_emp_right, AtomSep.Effects.sepProp_sepConj_assoc] using hsat
  simpa [Mem.writeBytes, pointsToBytes, dsl_sep_emp_right, AtomSep.Effects.sepProp_sepConj_assoc] using AtomSep.Effects.mem_writeBytes_pointsToBytes_frame (new := [b']) h1 rfl
private theorem execLdr_b8_post {s : State} {rt rb : BitVec 5} {p : BitVec 64} {b : BitVec 8} (hrb : s.readReg64 (.gpr rb) = p) (hcr : s.mem.canRead p 1 = true) (hu : s.untagDataAddr p = p) (hr : s.mem.read8 p = b) :
    execInstPure (.ldr .W32 .B8 false (.gpr rt) (.PostIndex (.gpr rb) 1#64)) s = ((s.writeReg64 (.gpr rb) (p + 1#64)).writeReg64 (.gpr rt) (b.zeroExtend 64)).advancePC := by
  have htr : (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by apply BitVec.eq_of_toNat_eq; simp
  have hze : (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by apply BitVec.eq_of_toNat_eq; simp
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hrb, hu, hcr, Mem.readSized, MemWidth.bytes, hr, CpuState.writeReg, htr, hze]
private theorem execStr_b8_post {s : State} {rt rb : BitVec 5} {p : BitVec 64} {b : BitVec 8} (hrb : s.readReg64 (.gpr rb) = p) (hcw : s.mem.canWrite p 1 = true) (hu : s.untagDataAddr p = p) (hr : (s.readReg64 (.gpr rt)).truncate 8 = b) :
    execInstPure (.str .B8 (.gpr rt) (.PostIndex (.gpr rb) 1#64)) s = ((s.storeMem (s.mem.write8 p b)).writeReg64 (.gpr rb) (p + 1#64)).advancePC := by
  simp [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hrb, hu, hcw, Mem.writeSized, MemWidth.bytes, hr]
private theorem execSubs64_imm1 {s : State} {r : Reg} {n : Nat} (hr : s.readReg64 r = BitVec.ofNat 64 (n + 1)) :
    execInstPure (.addSubImm .W64 .SUBS r r 1#12 false) s = ((s.writeReg64 r (BitVec.ofNat 64 n)).setPState (AddWithCarry64 (BitVec.ofNat 64 (n + 1)) (~~~1#64) true).2).advancePC := by
  have h1 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := by decide
  have hsub : (AddWithCarry64 (BitVec.ofNat 64 (n + 1)) (~~~1#64) true).1 = BitVec.ofNat 64 n := by simp [AddWithCarry64]; bv_omega
  dsimp only [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg]; rw [hr, h1]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsub]
private theorem subs64_imm1_z (n : Nat) : (AddWithCarry64 (BitVec.ofNat 64 (n + 1)) (~~~1#64) true).2.z = (BitVec.ofNat 64 n == 0#64) := by
  simp [AddWithCarry64, show BitVec.setWidth 64 (1#65 + (18446744073709551614#65 + BitVec.setWidth 65 (BitVec.ofNat 64 (n + 1)))) = BitVec.ofNat 64 n by bv_omega]
private theorem xorLoop_body_stepReaches {s0 : State} (outBs inBs ksBs : List (BitVec 8)) (hne : 0 < outBs.length) (hfit : outBs.length < 2 ^ 64)
    (hIn : inBs.length = outBs.length) (hKs : ksBs.length = outBs.length) (outPtr inPtr ksPtr : BitVec 64) (R : Specs.Dsl.SepProp) (s : State)
    (hreg : CodeRegionOk 0x201164#64 (bytesToWordList chacha20XorBytes).toArray s) (hpc : s.pc = 0x201164#64 + BitVec.ofNat 64 (4 * 1)) (hrun : s.status = .Running) (hmov : s.sve.pendingMovprfx = none) (hva : UserVaMapped s.mem)
    (hx0 : s.readReg64 .x0 = outPtr) (hx1 : s.readReg64 .x1 = inPtr) (hx2 : s.readReg64 .x2 = ksPtr) (hx3 : s.readReg64 .x3 = BitVec.ofNat 64 outBs.length)
    (hsat : s.mem ⊨ (outPtr ↦ₛ outBs) ⋆ (inPtr ↦ₛ inBs) ⋆ (ksPtr ↦ₛ ksBs) ⋆ R) (hcc : Ccp s0 s) :
    StepReaches Program.pureMem (fun sf => Returned s0 sf ∧ CallingConventionPreservedWith .sysvPreserveTpidr s0 sf ∧ (sf.mem ⊨ (outPtr ↦ₛ xorBytes inBs ksBs) ⋆ (inPtr ↦ₛ inBs) ⋆ (ksPtr ↦ₛ ksBs) ⋆ R)) s := by
  induction outBs generalizing inBs ksBs outPtr inPtr ksPtr R s with
  | nil => simp at hne
  | cons ob oRest ih =>
    cases inBs with | nil => simp at hIn | cons ab aRest =>
    cases ksBs with | nil => simp at hKs | cons kb kRest =>
    have hIn' : aRest.length = oRest.length := by simpa using hIn
    have hKs' : kRest.length = oRest.length := by simpa using hKs
    obtain ⟨hcrIn, _, hrIn⟩ := pointsToBytes_head_props (sat_swap hsat); obtain ⟨hcrKs, _, hrKs⟩ := pointsToBytes_head_props (sat_rot3 hsat); obtain ⟨_, hcwOut, _⟩ := pointsToBytes_head_props hsat
    let s1 := ((s.writeReg64 (.gpr 1#5) (inPtr + 1#64)).writeReg64 (.gpr 8#5) (ab.zeroExtend 64)).advancePC
    refine stepReaches_eq (s' := s1) hreg (i := 1) (by decide) hpc hrun (by decide : Arm64.decode _ = some (.ldr .W32 .B8 false (.gpr 8#5) (.PostIndex (.gpr 1#5) 1#64))) (by decide) (execLdr_b8_post hx1 hcrIn (untag_of_canRead hva hcrIn) hrIn) fun hreg1 => ?_
    let s2 := ((s1.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 oRest.length)).setPState (AddWithCarry64 (BitVec.ofNat 64 (oRest.length + 1)) (~~~1#64) true).2).advancePC
    refine stepReaches_eq (s' := s2) hreg1 (i := 2) (by decide) (by simp [s1, CpuState.advancePC, CpuState.writeReg64, hpc]) hrun (by decide : Arm64.decode _ = some (.addSubImm .W64 .SUBS (.gpr 3#5) (.gpr 3#5) 1#12 false)) (by decide) (execSubs64_imm1 (by simpa [s1, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write, List.length_cons, Reg.x3] using hx3)) fun hreg2 => ?_
    let s3 := ((s2.writeReg64 (.gpr 2#5) (ksPtr + 1#64)).writeReg64 (.gpr 9#5) (kb.zeroExtend 64)).advancePC
    refine stepReaches_eq (s' := s3) hreg2 (i := 3) (by decide) (by simp [s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, hpc]) hrun (by decide : Arm64.decode _ = some (.ldr .W32 .B8 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 1#64))) (by decide) (execLdr_b8_post (by simpa [s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.readReg64, RegFile.read, RegFile.write, Reg.x2] using hx2) hcrKs (untag_of_canRead hva hcrKs) hrKs) fun hreg3 => ?_
    let s4 := w32Step s3 (.gpr 8#5) (kb.zeroExtend 32 ^^^ ab.zeroExtend 32)
    refine stepReaches_eq (s' := s4) hreg3 (i := 4) (by decide) (by simp [s3, s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, hpc]) hrun (by decide : Arm64.decode _ = some (.logicalShift .W32 .EOR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0)) (by decide) (by
      have htr8 : ∀ b : BitVec 8, (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := fun b => by apply BitVec.eq_of_toNat_eq; simp
      exact execEor32 (by simp [s3, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write, htr8]) (by simp [s3, s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write, htr8])) fun hreg4 => ?_
    let s5 := ((s4.storeMem (s.mem.write8 outPtr (ab ^^^ kb))).writeReg64 (.gpr 0#5) (outPtr + 1#64)).advancePC
    refine stepReaches_eq (s' := s5) hreg4 (i := 5) (by decide) (by simp [s4, s3, s2, s1, w32Step, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, hpc]) hrun (by decide : Arm64.decode _ = some (.str .B8 (.gpr 8#5) (.PostIndex (.gpr 0#5) 1#64))) (by decide)
      (execStr_b8_post (by simpa [s4, s3, s2, s1, w32Step, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.readReg64, RegFile.read, RegFile.write, Reg.x0] using hx0) hcwOut (untag_of_canWrite hva hcwOut)
        (by simpa [s4, w32Step, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] using (by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend, Bool.xor_comm] : ((kb.zeroExtend 32 ^^^ ab.zeroExtend 32).zeroExtend 64).truncate 8 = ab ^^^ kb))) fun hreg5 => ?_
    have hsat5 : s5.mem ⊨ (outPtr ↦ₛ ((ab ^^^ kb) :: oRest)) ⋆ (inPtr ↦ₛ (ab :: aRest)) ⋆ (ksPtr ↦ₛ (kb :: kRest)) ⋆ R := pointsToBytes_head_write8 hsat
    have hz_val : s5.pstate.z = (BitVec.ofNat 64 oRest.length == 0#64) := subs64_imm1_z oRest.length
    have hcc5 : Ccp s0 s5 := ccp_step_scratch hcc rfl (fun i hi => by simp only [s5, s4, s3, s2, s1, w32Step, CpuState.advancePC, CpuState.setPState, CpuState.storeMem]; repeat rw [writeReg64_regs_lt19 _ _ _ _ (by decide) hi]) rfl rfl rfl
    have hs5_pc : s5.pc = 0x201164#64 + BitVec.ofNat 64 (4 * 6) := by simp only [s5, s4, s3, s2, s1, w32Step, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.storeMem, hpc]; decide
    cases oRest with
    | nil =>
      cases aRest with | cons _ _ => simp at hIn' | nil =>
      cases kRest with | cons _ _ => simp at hKs' | nil =>
      refine stepReaches_eq (s' := s5.advancePC) hreg5 (i := 6) (by decide) hs5_pc hrun (by decide : Arm64.decode _ = some (.bCond .NE 0xffffffffffffffec#64)) (by decide) (by simp [execInstPure, ConditionHolds, hz_val]) fun hreg6 => ?_
      exact stepReaches_exec hreg6 (i := 7) (by decide) (by change s5.pc + 4#64 = _; rw [hs5_pc]; decide) hrun (by decide : Arm64.decode _ = some (.ret .lr)) (by decide) (StepReaches.here (ret_post_adv hcc5 hrun (by simpa [xorBytes] using hsat5)))
    | cons ob' oRest' =>
      have hne0 : (BitVec.ofNat 64 (ob' :: oRest').length == 0#64) = false := by rw [beq_eq_false_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat, List.length_cons] at h1 hfit; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      refine stepReaches_eq (s' := s5.setPC (0x201164#64 + BitVec.ofNat 64 (4 * 1))) hreg5 (i := 6) (by decide) hs5_pc hrun (by decide : Arm64.decode _ = some (.bCond .NE 0xffffffffffffffec#64)) (by decide) (by dsimp only [execInstPure]; simp only [ConditionHolds, hz_val, hne0, Bool.not_false, ↓reduceIte, hs5_pc]; rfl) fun hreg6 => ?_
      let R' := pointsTo8 outPtr (ab ^^^ kb) ⋆ pointsTo8 inPtr ab ⋆ pointsTo8 ksPtr kb ⋆ R; have hcons : ∀ p b bs, (p ↦ₛ (b :: bs)) = pointsTo8 p b ⋆ ((p + 1#64) ↦ₛ bs) := fun _ _ _ => rfl
      refine stepReaches_mono (ih aRest kRest (by simp) (by simp only [List.length_cons] at hfit ⊢; omega) hIn' hKs' (outPtr + 1#64) (inPtr + 1#64) (ksPtr + 1#64) R' _ hreg6 rfl hrun hmov
        (fun x h => hva x (by rw [show (s5.setPC _).mem = s.mem.write8 outPtr (ab ^^^ kb) from rfl] at h; rwa [mem_write8_perm] at h))
        (by simp [s5, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]) (by simp [s5, s4, s3, s2, s1, w32Step, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.storeMem, CpuState.readReg64, RegFile.read, RegFile.write])
        (by simp [s5, s4, s3, s2, s1, w32Step, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.storeMem, CpuState.readReg64, RegFile.read, RegFile.write]) (by simp [s5, s4, s3, s2, s1, w32Step, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.storeMem, CpuState.readReg64, RegFile.read, RegFile.write])
        (by simp only [CpuState.setPC, R']; rw [hcons outPtr, hcons inPtr, hcons ksPtr] at hsat5; exact sat_eq (by ac_rfl) hsat5) hcc5)
        fun sf ⟨hret, hccp, hsatf⟩ => ⟨hret, hccp, by simp only [R', xorBytes, List.zipWith_cons_cons] at hsatf ⊢; rw [hcons outPtr, hcons inPtr, hcons ksPtr]; exact sat_eq (by ac_rfl) hsatf⟩
private theorem chacha20XorEnc_total {syms} :
    chacha20XorEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .noSyscalls (ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms }) 0x201164#64 := by
  have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  have hpatch3 : ∀ (m : Memory) (loc : XorStreamLayout) (p : StreamLen) (s₁ s₂ : XorStreamSec p) (R : Specs.Dsl.SepProp),
      (m ⊨ (loc.outPtr ↦ₛ s₁.out0.val) ⋆ (loc.inPtr ↦ₛ s₁.inBs.val) ⋆ (loc.ksPtr ↦ₛ s₁.ksBs.val) ⋆ R) → UserVaMapped m → ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } m →
      let m' := ((m.writeBytes loc.outPtr s₂.out0.val).writeBytes loc.inPtr s₂.inBs.val).writeBytes loc.ksPtr s₂.ksBs.val
      UserVaMapped m' ∧ ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } m' ∧ (m' ⊨ ((loc.outPtr ↦ₛ s₂.out0.val) ⋆ (loc.inPtr ↦ₛ s₂.inBs.val) ⋆ (loc.ksPtr ↦ₛ s₂.ksBs.val)) ⋆ R) := by
    intro m loc p s₁ s₂ R hsat hva hcode
    have h1 := patchBuf hsat (s₁.out0.property.trans s₂.out0.property.symm) hva hcode
    have h2 := patchBuf (sat_swap h1.2.2) (s₁.inBs.property.trans s₂.inBs.property.symm) h1.1 h1.2.1
    have h3 := patchBuf (sat_rot3 h2.2.2) (s₁.ksBs.property.trans s₂.ksBs.property.symm) h2.1 h2.2.1
    exact ⟨h3.1, h3.2.1, sat_eq (by ac_rfl) h3.2.2⟩
  let zSec : ∀ p : StreamLen, XorStreamSec p := fun p => ⟨⟨List.replicate p.val 0#8, List.length_replicate⟩, ⟨List.replicate p.val 0#8, List.length_replicate⟩, ⟨List.replicate p.val 0#8, List.length_replicate⟩⟩
  refine ⟨⟨⟨0, by decide⟩⟩, fun p => ⟨zSec p⟩, ⟨(), trivial⟩, fun p => ?_, ?_, ?_⟩
  · have hp := p.property; have hlimV : USER_VA_LIMIT = 2 ^ 48 := rfl
    have ⟨h1, h2, h3⟩ : (0x100000000#64 : BitVec 64).toNat = 0x100000000 ∧ (0x200000000#64 : BitVec 64).toNat = 0x200000000 ∧ (0x300000000#64 : BitVec 64).toNat = 0x300000000 := by decide
    refine ⟨0x500000000#64, ⟨0x100000000#64, 0x200000000#64, 0x300000000#64⟩, by decide, by rw [h1, hlimV]; omega, by rw [h2, hlimV]; omega, by rw [h3, hlimV]; omega,
      fun i hi => by simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega, fun i hi => by simp only [BitVec.toNat_add, h2, BitVec.toNat_ofNat]; omega, fun i hi => by simp only [BitVec.toNat_add, h3, BitVec.toNat_ofNat]; omega,
      fun x hx1 hx2 => by bv_omega, fun x hx1 hx2 => by bv_omega, fun x hx1 hx2 => by bv_omega⟩
  · intro sp loc p hsp hvl; refine ⟨0#64, 0#32, ditCpu, (), fun lr dit exclFails fpsr hdit s => ?_⟩
    let rs := [(loc.outPtr, p.val), (loc.inPtr, p.val), (loc.ksPtr, p.val)]; let m0 := mkElfRwMem rs; let hO := zeroHeap loc.outPtr p.val; let hI := zeroHeap loc.inPtr p.val; let hK := zeroHeap loc.ksPtr p.val
    have hdIK : hI.Disjoint hK := ⟨fun x => by
      by_cases h1 : (x - loc.inPtr).toNat < p.val
      · right; left; simp only [hK, zeroHeap, hvl.2.2.2.2.2.2.2.2 x h1, ↓reduceIte]
      · left; simp only [hI, zeroHeap, h1, ↓reduceIte], fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩
    have hdO_IK : hO.Disjoint (hI.union hK) := ⟨fun x => by
      by_cases h1 : (x - loc.outPtr).toNat < p.val
      · right; left; simp only [Specs.Dsl.Heap.union, hI, hK, zeroHeap, hvl.2.2.2.2.2.2.1 x h1, hvl.2.2.2.2.2.2.2.1 x h1, ↓reduceIte]
      · left; simp only [hO, zeroHeap, h1, ↓reduceIte], fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩
    have hsat0 : m0 ⊨ (loc.outPtr ↦ₛ (zSec p).out0.val) ⋆ (loc.inPtr ↦ₛ (zSec p).inBs.val) ⋆ (loc.ksPtr ↦ₛ (zSec p).ksBs.val) ⋆ Specs.Dsl.emp := by
      rw [dsl_sep_emp_right]
      exact ⟨hO.union (hI.union hK), ⟨hO, hI.union hK, hdO_IK, rfl, zeroHeap_holds _ _ (Nat.le_trans hvl.1 hlim), ⟨hI, hK, hdIK, rfl, zeroHeap_holds _ _ (Nat.le_trans hvl.2.1 hlim), zeroHeap_holds _ _ (Nat.le_trans hvl.2.2.1 hlim)⟩⟩,
        dsl_heap_matches_union (fun _ => rfl) (fun _ _ => rfl) (zeroHeap_matches rs loc.outPtr p.val (by simp [rs]) (fun i hi => by simpa using hvl.2.2.2.1 i hi)) (dsl_heap_matches_union (fun _ => rfl) (fun _ _ => rfl) (zeroHeap_matches rs loc.inPtr p.val (by simp [rs]) (fun i hi => by simpa using hvl.2.2.2.2.1 i hi)) (zeroHeap_matches rs loc.ksPtr p.val (by simp [rs]) (fun i hi => by simpa using hvl.2.2.2.2.2.1 i hi)))⟩
    have hva0 : UserVaMapped m0 := mkElfRwMem_userVa rs fun r hr => by simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> first | exact hvl.1 | exact hvl.2.1 | exact hvl.2.2.1
    have ⟨hva', hcode', hsat'⟩ := hpatch3 m0 loc p (zSec p) s Specs.Dsl.emp hsat0 hva0 (mkElfRwMem_elfCodeLoaded (syms := syms) rs)
    let regs := ((((RegFile.empty.write 30#5 lr).write 0#5 loc.outPtr).write 1#5 loc.inPtr).write 2#5 loc.ksPtr).write 3#5 (BitVec.ofNat 64 p.val)
    exact ⟨mkState 0x201164#64 sp regs dit exclFails fpsr (((m0.writeBytes loc.outPtr s.out0.val).writeBytes loc.inPtr s.inBs.val).writeBytes loc.ksPtr s.ksBs.val), Specs.Dsl.emp, mkState_ctEntryOk (.armFeatDit .callerEnabled) 0x201164#64 sp lr dit exclFails fpsr hdit hsp _ hva' hcode' regs rfl, rfl, by dsimp only [chacha20XorEnc]; rw [AtomSep.Effects.sepProp_sepConj_assoc]; exact dsl_sat_pure_intro ⟨rfl, rfl, rfl, rfl⟩ hsat'⟩
  · intro cenv _ loc p s₁ R₁ s0₁ _ hct₁ _ hsat₁ s₂
    dsimp only [chacha20XorEnc] at hsat₁ ⊢; rw [AtomSep.Effects.sepProp_sepConj_assoc] at hsat₁; obtain ⟨hregs, hbufs₁⟩ := dsl_sat_pure_elim hsat₁; rw [AtomSep.Effects.sepProp_sepConj_assoc, AtomSep.Effects.sepProp_sepConj_assoc] at hbufs₁
    have ⟨hva', hcode', hsat'⟩ := hpatch3 s0₁.mem loc p s₁ s₂ R₁ hbufs₁ hct₁.2.2.2.1.1 hct₁.2.2.2.2.1
    exact ⟨{ s0₁ with mem := ((s0₁.mem.writeBytes loc.outPtr s₂.out0.val).writeBytes loc.inPtr s₂.inBs.val).writeBytes loc.ksPtr s₂.ksBs.val }, R₁, ⟨hct₁.1, hct₁.2.1, hct₁.2.2.1, ⟨hva', hct₁.2.2.2.1.2⟩, hcode', hct₁.2.2.2.2.2⟩, rfl, by rw [AtomSep.Effects.sepProp_sepConj_assoc]; exact dsl_sat_pure_intro hregs hsat'⟩

/-- Standalone lifted `ElfLib.computesCt` certificate for Clang `-O2` `chacha20_xor_stream`. -/
public theorem chacha20_xor_stream_lifted_computesCt :
    cryptoAcidArm64Lib.computesCt (.armFeatDit .callerEnabled) .noSyscalls "chacha20_xor_stream" (fun _ s => xorBytes s.inBs.val s.ksBs.val) chacha20XorEnc := by
  obtain ⟨syms, hparse⟩ := cryptoAcidArm64_parse_exists
  have hcode : ∀ m, ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } m → CodeBytesLoaded 0x201164#64 chacha20XorBytes m := fun m hm => elfCodeLoaded_to_slice hm (off := 0x44) (len := 0x20) (by decide) arm64Text_xor_at_44
  exact (by decide : String.ofList ((asciiBytes "chacha20_xor_stream").map (fun b => Char.ofNat b.toNat)) = "chacha20_xor_stream") ▸
    elfLib_computesCt_of_subroutine_ok_ct_lift (lib := cryptoAcidArm64Lib) (target := asciiBytes "chacha20_xor_stream") (base := 0x201164#64) (entry_pc := 0x201164#64) (segStart := 0x201000) (segLen := 0x1000) (bs := chacha20XorBytes) (entryIdx := 0) (pubGprs := [0, 1, 2, 3]) (pubVregs := []) (prog_e := Program.pureMem) (abi := .sysvPreserveTpidr)
      hparse cryptoAcidArm64_sym_xor cryptoAcidArm64_hasRx (by decide) (by decide) (by decide) chacha20XorEnc_total chacha20Xor_ct_ok (by decide) rfl hcode envNonSvcDet_noSyscalls (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => by
        dsimp only [chacha20XorEnc] at h1 h2; rw [AtomSep.Effects.sepProp_sepConj_assoc] at h1 h2; have r1 := (dsl_sat_pure_elim h1).1; have r2 := (dsl_sat_pure_elim h2).1
        refine ⟨fun i hi _ => ?_, fun _ h => nomatch h⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> first | exact r1.1.trans r2.1.symm | exact r1.2.1.trans r2.2.1.symm | exact r1.2.2.1.trans r2.2.2.1.symm | exact r1.2.2.2.trans r2.2.2.2.symm)
      (fun ⟨loc, ⟨p, s⟩⟩ R s0 haapcs hwf hcl hic hpre => by
        dsimp only [FnEncoding.toSpec, chacha20XorEnc] at hpre ⊢; rw [AtomSep.Effects.sepProp_sepConj_assoc] at hpre; obtain ⟨⟨hx0, hx1, hx2, hx3⟩, hbufs⟩ := dsl_sat_pure_elim hpre; rw [AtomSep.Effects.sepProp_sepConj_assoc, AtomSep.Effects.sepProp_sepConj_assoc] at hbufs
        have hreg := CodeRegionOk.of_codeBytesLoaded (by decide) (by decide) hcode hcl hic
        have hmov0 : s0.sve.pendingMovprfx = none := haapcs.2.2.2
        cases hlen : s.out0.val with
        | nil =>
          have hp0 : p.val = 0 := by rw [← s.out0.property, hlen]; rfl
          have hin0 : s.inBs.val = [] := List.eq_nil_of_length_eq_zero (s.inBs.property.trans hp0); have hks0 : s.ksBs.val = [] := List.eq_nil_of_length_eq_zero (s.ksBs.property.trans hp0)
          refine stepReaches_eq (s' := s0.setPC (0x201164#64 + BitVec.ofNat 64 (4 * 7))) hreg (i := 0) (by decide) (by simpa using haapcs.1) haapcs.2.1 (by decide : Arm64.decode _ = some (.cbz .W64 false (.gpr 3#5) 0x1c#64)) (by decide) (by simp [execInstPure, CpuState.readReg, hx3, hp0, haapcs.1]) fun hreg1 => ?_
          exact stepReaches_exec hreg1 (i := 7) (by decide) rfl haapcs.2.1 (by decide : Arm64.decode _ = some (.ret .lr)) (by decide) (StepReaches.here (Or.inl ⟨⟨rfl, rfl, haapcs.2.1⟩, ⟨⟨rfl, (ccp_refl s0).2.2.1⟩, (ccp_refl s0).2.2.2⟩, by rw [AtomSep.Effects.sepProp_sepConj_assoc, AtomSep.Effects.sepProp_sepConj_assoc]; simpa [hlen, hin0, hks0, xorBytes, execInstPure, CpuState.setPC] using hbufs⟩))
        | cons ob oRest =>
          have hne0 : (BitVec.ofNat 64 p.val == 0#64) = false := by rw [beq_eq_false_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq; have hp := p.property; have hlen' : p.val = (ob :: oRest).length := s.out0.property.symm.trans (congrArg List.length hlen); simp only [BitVec.toNat_ofNat] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; simp [hlen'] at h1
          refine stepReaches_eq (s' := s0.advancePC) hreg (i := 0) (by decide) (by simpa using haapcs.1) haapcs.2.1 (by decide : Arm64.decode _ = some (.cbz .W64 false (.gpr 3#5) 0x1c#64)) (by decide) (by simp [execInstPure, CpuState.readReg, hx3, hne0]) fun hreg1 => ?_
          rw [hlen] at hbufs
          exact stepReaches_mono (xorLoop_body_stepReaches (ob :: oRest) s.inBs.val s.ksBs.val (by simp) (by have := p.property; have : (ob :: oRest).length = p.val := hlen ▸ s.out0.property; omega) (by rw [s.inBs.property, ← s.out0.property, hlen]) (by rw [s.ksBs.property, ← s.out0.property, hlen]) loc.outPtr loc.inPtr loc.ksPtr R s0.advancePC hreg1 (by simp [CpuState.advancePC, haapcs.1]) haapcs.2.1 hmov0 hwf.1 hx0 hx1 hx2 (by rw [← s.out0.property, hlen] at hx3; exact hx3) hbufs (ccp_refl s0))
            fun sf ⟨hret, hccp, hsatf⟩ => Or.inl ⟨hret, hccp, by rwa [AtomSep.Effects.sepProp_sepConj_assoc, AtomSep.Effects.sepProp_sepConj_assoc]⟩)

end ProofLib.Arm64.Testing.CT.CryptoAcidLiftTests
