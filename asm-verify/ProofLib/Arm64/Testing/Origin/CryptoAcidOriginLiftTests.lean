/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
public import ProofLib.Arm64.Origin
public import ProofLib.Arm64.Testing.CT.CryptoAcidLiftTests
import ProofLib.Arm64.CT.Bridges
import ProofLib.Arm64.Effects.SubroutineCtDeclass
import ProofLib.Arm64.Process.FastElf

/-!
# Composed Read-Only Base-Origin + Constant-Time Lifting Evaluation (`ProofLib.Arm64.Testing.Origin.CryptoAcidOriginLiftTests`)

Real-binary evaluation of `ProofLib.Arm64.Origin` composed directly with `ProofLib.Arm64.CT` on
the SHA-256-pinned Clang `-O2` compiled AArch64 ELF64 binary `Fixtures/crypto_acid_arm64.elf`:
1. Kernel-checked (`by decide +kernel`) ISA base-origin write-confinement certificates (plus
   fail-closed negative soundness witnesses) on all three real compiled cryptographic subroutines:
   - `chacha20_quarter_round` (`0x201120`, 17 insns, `[.fixed (.reg 0#5) 0 16]`)
   - `chacha20_qr_self_dit` (`0x201204`, 18 insns, `[.fixed (.reg 0#5) 0 16]`)
   - `chacha20_xor_stream` (`0x201164`, 8 insns, `[.dyn (.reg 0#5) 3#5 1]`)
2. End-to-end composed **Origin + CT** proof (`chacha20_xor_stream_origin_ct_lifted_computesCt`)
   for `chacha20_xor_stream` over arbitrary public stream lengths:
   - `subroutine_ok_with_of_origin_lift` discharges BOTH read-only input buffers
     (`(inPtr ↦ₛ inBs) ∗ (ksPtr ↦ₛ ksBs)`) AND the arbitrary caller frame `R` automatically;
     the unframed loop proof `xorLoop_unframed` ONLY updates the single writable buffer
     `outPtr ↦ₛ outBs` (zero `sat_swap`, zero `sat_rot3`, zero 4-way `ac_rfl`, zero `R'` packing).
   - `elfLib_computesCt_of_subroutine_ok_ct_lift` then upgrades the origin-lifted functional
     theorem directly into full `Specs.Dsl.ElfLib.computesCt` under `.armFeatDit .callerEnabled`
     with zero manual trace construction.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.Origin.CryptoAcidOriginLiftTests

open _root_.Arm64 _root_.Arm64.Process ProofLib.Arm64.Origin ProofLib.Arm64.CT Specs.Dsl
open ProofLib.Arm64.Testing.CT.CryptoAcidLiftTests
open scoped Specs.Dsl

/-! ## 1. ELF64 Binary Slices & Kernel-Checked Origin Certificates -/

private def arm64TextBytes : List (BitVec 8) := (cryptoAcidArm64Bytes.drop 0x120).take 0x1c4
private def arm64RoSeg : AtomSep.Process.FastSegDesc :=
  { start := 0x200000#64, perm := Perm.ro, regionSize := 0x1000, fileStart := 0, fileLen := 0x700, padLen := 0x900, nonAnonLen := 0x1000 }
private def arm64RxSeg : AtomSep.Process.FastSegDesc :=
  { start := 0x201000#64, perm := Perm.rx, regionSize := 0x1000, fileStart := 0, fileLen := 0x700, padLen := 0x900, nonAnonLen := 0x1000 }
private def cryptoAcidArm64Desc : AtomSep.Process.FastElfDesc :=
  { entry := 0x201120#64, phdrVaddr := 0x200040#64, phent := 56, phnum := 4, segments := [arm64RoSeg, arm64RxSeg], brkStart := 0x202000#64 }
private def asciiBytes (s : String) : List (BitVec 8) := s.toList.map fun c => BitVec.ofNat 8 c.toNat

@[expose] public def chacha20QrBytes : List (BitVec 8) :=
  leBytes32 0x29402408#32 ++ leBytes32 0x2941280b#32 ++ leBytes32 0x0b080128#32 ++ leBytes32 0x4a08014a#32 ++
  leBytes32 0x138a414a#32 ++ leBytes32 0x0b0b014b#32 ++ leBytes32 0x4a090169#32 ++ leBytes32 0x13895129#32 ++
  leBytes32 0x0b080128#32 ++ leBytes32 0x4a0a010a#32 ++ leBytes32 0x138a614a#32 ++ leBytes32 0x0b0b014b#32 ++
  leBytes32 0x4a090169#32 ++ leBytes32 0x2901280b#32 ++ leBytes32 0x13896529#32 ++ leBytes32 0x29002408#32 ++
  leBytes32 0xd65f03c0#32

@[expose] public def chacha20QrSelfDitBytes : List (BitVec 8) :=
  leBytes32 0xd503415f#32 ++ chacha20QrBytes

@[expose] public def chacha20XorBytes : List (BitVec 8) :=
  leBytes32 0xb40000e3#32 ++ leBytes32 0x38401428#32 ++ leBytes32 0xf1000463#32 ++ leBytes32 0x38401449#32 ++
  leBytes32 0x4a080128#32 ++ leBytes32 0x38001408#32 ++ leBytes32 0x54ffff61#32 ++ leBytes32 0xd65f03c0#32

private def chacha20XorWords : Array (BitVec 32) :=
  #[0xb40000e3#32, 0x38401428#32, 0xf1000463#32, 0x38401449#32,
    0x4a080128#32, 0x38001408#32, 0x54ffff61#32, 0xd65f03c0#32]

private theorem chacha20XorWords_eq :
    (ProofLib.Arm64.Origin.bytesToWordList chacha20XorBytes).toArray = chacha20XorWords := by
  decide +kernel

section Certificates
set_option maxRecDepth 200000
private theorem cryptoAcid_fastCheck_ok : AtomSep.Process.fastCheckElfDesc cryptoAcidArm64Bytes cryptoAcidArm64Desc = true := Eq.refl true
private theorem cryptoAcid_hasRx : AtomSep.DslBridge.fastHasRxSegment cryptoAcidArm64Bytes 0x201000 0x1000 = true := Eq.refl true
private theorem cryptoAcid_sym_xor : AtomSep.DslBridge.fastCheckUniqueSym cryptoAcidArm64Bytes (asciiBytes "chacha20_xor_stream") 0x201164#64 = true := Eq.refl true
private theorem arm64Text_len : arm64TextBytes.length = 0x1c4 := Eq.refl 0x1c4
private theorem arm64RxSeg_slice : ((arm64RxSeg.toBytes cryptoAcidArm64Bytes).drop 0x120).take 0x1c4 = arm64TextBytes := Eq.refl arm64TextBytes
private theorem arm64RxSeg_len : (arm64RxSeg.toBytes cryptoAcidArm64Bytes).length = 0x1000 := by decide +kernel
private theorem arm64Text_qr_ok : (arm64TextBytes.drop 0x00).take 0x44 = chacha20QrBytes := by decide +kernel
private theorem arm64Text_selfDit_ok : (arm64TextBytes.drop 0xe4).take 0x48 = chacha20QrSelfDitBytes := by decide +kernel
private theorem arm64Text_xor_ok : (arm64TextBytes.drop 0x44).take 0x20 = chacha20XorBytes := by decide +kernel
end Certificates

/-- Clang `-O2` `chacha20_quarter_round` (17 insns) writes strictly within `[x0, x0 + 16)`. -/
public theorem chacha20_quarter_round_origin_ok :
    checkOriginBytes [.fixed (.reg 0#5) 0 16] chacha20QrBytes 0 (ProofLib.Arm64.Origin.AbsState.mkEntry [0]) = true := by
  decide +kernel

/-- Negative soundness witness: shrinking `chacha20_quarter_round`'s writable buffer to `[0, 12)`
    is rejected because `STP w10, w11, [x0, #8]` writes bytes `[8, 16)`. -/
public theorem chacha20_quarter_round_oob12_rejected :
    checkOriginBytes [.fixed (.reg 0#5) 0 12] chacha20QrBytes 0 (ProofLib.Arm64.Origin.AbsState.mkEntry [0]) = false := by
  decide +kernel

/-- Clang `-O2` `chacha20_qr_self_dit` (18 insns, including `MSR DIT, #1`) writes strictly within
    `[x0, x0 + 16)`. -/
public theorem chacha20_qr_self_dit_origin_ok :
    checkOriginBytes [.fixed (.reg 0#5) 0 16] chacha20QrSelfDitBytes 0 (ProofLib.Arm64.Origin.AbsState.mkEntry [0]) = true := by
  decide +kernel

/-- Clang `-O2` `chacha20_xor_stream` (8 insns, countdown loop with pre-decrement `SUBS x3, x3, #1`
    before `STRB w8, [x0], #1`) writes strictly within `[x0, x0 + x3)` and leaves `x1` (`in`),
    `x2` (`ks`), and all caller memory read-only! -/
public theorem chacha20_xor_stream_origin_ok :
    checkOriginBytes [.dyn (.reg 0#5) 3#5 1] chacha20XorBytes 0
      (ProofLib.Arm64.Origin.AbsState.mkEntry [0, 1, 2] [(0, 3, 1)]) = true := by
  decide +kernel

/-- Negative witness: `chacha20_xor_stream` is rejected under a read-only policy `[]`. -/
public theorem chacha20_xor_stream_ro_rejected :
    checkOriginBytes [] chacha20XorBytes 0 (ProofLib.Arm64.Origin.AbsState.mkEntry [0, 1, 2] [(0, 3, 1)]) = false := by
  decide +kernel

/-- Negative witness: marking `x1` (`in`) writable instead of `x0` (`out`) is rejected. -/
public theorem chacha20_xor_stream_wrong_base_rejected :
    checkOriginBytes [.dyn (.reg 1#5) 3#5 1] chacha20XorBytes 0
      (ProofLib.Arm64.Origin.AbsState.mkEntry [0, 1, 2] [(1, 3, 1)]) = false := by
  decide +kernel

private theorem chacha20Xor_ct_ok :
    checkCtBytes (.armFeatDit .callerEnabled) chacha20XorBytes 0 (ProofLib.Arm64.CT.AbsState.mkEntry [0, 1, 2, 3]) = true := by
  decide +kernel

/-! ## 2. Minimal Unframed Helpers (NO `R`, NO `sat_swap`, NO `sat_rot3`, NO 4-Way `ac_rfl`) -/

private theorem list_slice_getElem {α : Type} {xs ys : List α} {off len i : Nat}
    (h : (xs.drop off).take len = ys) (hi : i < ys.length) (hxb : off + i < xs.length) :
    xs[off + i]'hxb = ys[i]'hi := by
  have h1 := congrArg (fun l : List α => l[i]?) h
  have hlen : ys.length = min len (xs.length - off) := by rw [← h]; simp
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hi, Option.some.injEq,
    List.getElem_take, List.getElem_drop] at h1
  exact h1

private theorem elfCodeLoaded_to_xor {syms} {m : Memory}
    (hm : ElfCodeLoaded { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } m) :
    CodeBytesLoaded 0x201164#64 chacha20XorBytes m := by
  have hsl : chacha20XorBytes.length = 0x20 := by decide
  intro i hi; have hi' : i < 0x20 := hsl ▸ hi
  have hc := hm (arm64RxSeg.toRegion cryptoAcidArm64Bytes)
    (by simp [AtomSep.Process.FastElfDesc.toElfImage, cryptoAcidArm64Desc]) (Or.inl rfl)
    (0x120 + (0x44 + i)) (by change 0x120 + (0x44 + i) < (arm64RxSeg.toBytes cryptoAcidArm64Bytes).length; rw [arm64RxSeg_len]; omega)
  rw [show (arm64RxSeg.toRegion cryptoAcidArm64Bytes).start = 0x201000#64 from rfl] at hc
  rw [show 0x201164#64 + BitVec.ofNat 64 i = 0x201000#64 + BitVec.ofNat 64 (0x120 + (0x44 + i)) by bv_omega]
  exact ⟨hc.1, hc.2.1, hc.2.2.trans
    ((list_slice_getElem arm64RxSeg_slice (by rw [arm64Text_len]; omega) (by rw [arm64RxSeg_len]; omega)).trans
     (list_slice_getElem arm64Text_xor_ok hi (by rw [arm64Text_len]; omega)))⟩

private theorem dsl_sep_emp_right (P : Specs.Dsl.SepProp) : (P ∗ Specs.Dsl.emp) = P := by
  apply Specs.Dsl.SepProp.ext; funext h; apply propext
  have hu : ∀ x : Specs.Dsl.Heap, x.union Specs.Dsl.Heap.empty = x := fun x => by
    cases x with | mk p a f => dsimp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.empty]; congr 1
                               · funext y; cases p y <;> rfl
                               · funext g; cases a g <;> rfl
                               · funext g k; cases f g k <;> rfl
  exact ⟨fun ⟨h1, _, _, hEq, hp, rfl⟩ => by rw [hu] at hEq; exact hEq ▸ hp,
    fun hp => ⟨h, Specs.Dsl.Heap.empty,
      ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
       fun _ _ _ _ h' => by rcases h' with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'⟩, (hu h).symm, hp, rfl⟩⟩

private theorem dsl_sat_pure_elim {m : Memory} {φ : Prop} {P : Specs.Dsl.SepProp}
    (hsat : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ (m ⊨ P) := by
  rcases hsat with ⟨_, ⟨_, h2, _, rfl, ⟨rfl, hφ⟩, hp⟩, hm⟩
  exact ⟨hφ, h2, hp, by rwa [show Specs.Dsl.Heap.empty.union h2 = h2 by cases h2; rfl] at hm⟩

private theorem sat_sep_left {m : Memory} {P Q : Specs.Dsl.SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  rcases h with ⟨_, ⟨h1, h2, _, rfl, hP, _⟩, hmat⟩
  refine ⟨h1, hP, fun a c hc => hmat.1 a c (by simp [Specs.Dsl.Heap.union, hc]), ?_, ?_, ?_⟩
  · rcases hmat.2.1 with ⟨B, hB⟩; refine ⟨B, fun γ hγ => ⟨?_, fun k => ?_⟩⟩
    · have := (hB γ hγ).1; simp only [Specs.Dsl.Heap.union] at this; cases h1g : h1.auth γ with | none => rfl | some _ => rw [h1g] at this; cases this
    · have := (hB γ hγ).2 k; simp only [Specs.Dsl.Heap.union] at this; cases h1g : h1.frag γ k with | none => rfl | some _ => rw [h1g] at this; cases this
  · intro γ; rcases hmat.2.2.1 γ with ⟨B, hB⟩; refine ⟨B, fun k hk => ?_⟩
    have := hB k hk; simp only [Specs.Dsl.Heap.union] at this; cases h1g : h1.frag γ k with | none => rfl | some _ => rw [h1g] at this; cases this
  · intro γ am k v ha hf; exact hmat.2.2.2 γ am k v (by simp [Specs.Dsl.Heap.union, ha]) (by simp [Specs.Dsl.Heap.union, hf])

private theorem sat_sep_right {m : Memory} {P Q : Specs.Dsl.SepProp} (h : m ⊨ P ∗ Q) : m ⊨ Q :=
  sat_sep_left (by rwa [AtomSep.Effects.sepProp_sepConj_comm] at h)

private theorem execUntilRet_step_eq {base : BitVec 64} {ws : Array (BitVec 32)}
    {done : State → Prop} {s s' : State} {i : Nat} {inst : Instr}
    (hreg : OriginCodeRegion base ws s.mem s.icache) (hi : i < ws.size)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) (hrun : s.status = .Running)
    (hdec : Arm64.decode ws[i] = some inst) (hne : inst ≠ .system false 0#16)
    (hnotRet : ∀ rn, inst ≠ .ret rn) (heval : execInstPure inst s = s')
    (hrest : ExecUntilRet Program.pureMem done s')
    (hmov : s.sve.pendingMovprfx = none := by assumption)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    ExecUntilRet Program.pureMem done s := by
  have hf : Program.pureMem.fetchState s = some inst :=
    (hreg.fetchState_eq Program.pureMem hi hpc).trans hdec
  refine ExecUntilRet.step hrun (fun rn h => hnotRet rn (Option.some.inj (hf.symm.trans h)))
    ⟨s', by rw [← heval]; exact Step.exec hrun hf hne (by simp [execInst, hmov, hdet, ExecResult.Rel])⟩ (fun s1 hs1 => ?_)
  rw [(ProofLib.Arm64.Origin.step_iff_execInstPure hrun hf hne hmov hdet).mp hs1, heval]; exact hrest

private theorem execUntilRet_ret_eq {base : BitVec 64} {ws : Array (BitVec 32)}
    {done : State → Prop} {s : State} {i : Nat}
    (hreg : OriginCodeRegion base ws s.mem s.icache) (hi : i < ws.size)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) (hrun : s.status = .Running)
    (hdec : Arm64.decode ws[i] = some (.ret .lr))
    (hdone : done (execInstPure (.ret .lr) s))
    (hmov : s.sve.pendingMovprfx = none := by assumption) :
    ExecUntilRet Program.pureMem done s := by
  have hf : Program.pureMem.fetchState s = some (.ret .lr) :=
    (hreg.fetchState_eq Program.pureMem hi hpc).trans hdec
  exact ExecUntilRet.stepRet hrun hf (fun s1 hs1 => by
    rw [(ProofLib.Arm64.Origin.step_iff_execInstPure hrun hf (by decide) hmov rfl).mp hs1]; exact hdone)

private abbrev Ccp (s0 s : State) : Prop :=
  s.sp = s0.sp ∧ s.readReg64 .lr = s0.readReg64 .lr ∧
  CalleeSavedPreserved s0 s ∧ AbiPolicyPreserved .sysvPreserveTpidr s0 s

private theorem ccp_refl (s0 : State) : Ccp s0 s0 :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨trivial, rfl⟩⟩

private theorem ccp_step_scratch {s0 s s' : State} (hcc : Ccp s0 s) (hsp : s'.sp = s.sp)
    (hregs : ∀ i : BitVec 5, 19 ≤ i.toNat → s'.regs.read i = s.regs.read i)
    (hv : s'.vregs = s.vregs) (htp : s'.tpidrEl0 = s.tpidrEl0)
    (hfpcr : s'.fpcr = s.fpcr) : Ccp s0 s' := by
  have hr : ∀ i : BitVec 5, 19 ≤ i.toNat → s'.readReg64 (.gpr i) = s.readReg64 (.gpr i) :=
    fun i hi => by simp [CpuState.readReg64, hregs i hi]
  rcases hcc with ⟨h1, h2, ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv, cfpcr⟩, ⟨_, ctp⟩⟩
  exact ⟨hsp.trans h1, (hr 30#5 (by decide)).trans h2,
    ⟨(hr 19#5 (by decide)).trans c19, (hr 20#5 (by decide)).trans c20, (hr 21#5 (by decide)).trans c21,
     (hr 22#5 (by decide)).trans c22, (hr 23#5 (by decide)).trans c23, (hr 24#5 (by decide)).trans c24,
     (hr 25#5 (by decide)).trans c25, (hr 26#5 (by decide)).trans c26, (hr 27#5 (by decide)).trans c27,
     (hr 28#5 (by decide)).trans c28, (hr 29#5 (by decide)).trans cfp,
     (show calleeSavedVRegs s' = calleeSavedVRegs s by simp [calleeSavedVRegs, hv]).trans cv,
     hfpcr.trans cfpcr⟩,
    ⟨trivial, htp.trans ctp⟩⟩

private theorem writeReg64_regs_lt19 (s : State) (idx i : BitVec 5) (v : BitVec 64)
    (hidx : idx.toNat < 19) (hi : 19 ≤ i.toNat) :
    (s.writeReg64 (.gpr idx) v).regs.read i = s.regs.read i := by
  have h31 : (idx == 31#5) = false := by rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hidx
  simp [CpuState.writeReg64, RegFile.read, RegFile.write, h31, (show i ≠ idx from fun h => by subst h; omega)]

private theorem untag_of_canRead {s : State} {a : BitVec 64} (hva : UserVaMapped s.mem)
    (hcr : s.mem.canRead a 1 = true) : untagAddr s.tbi0 a = a := by
  have hm : (s.mem.perm a).mapped = true := by
    simp only [Mem.canRead, Mem.allPerm, Bool.and_eq_true] at hcr
    cases hp : s.mem.perm a <;> simp [hp] at hcr ⊢
  exact untagAddr_of_lt_2pow55 _ (Nat.lt_trans (hva a hm) (by decide))

private theorem untag_of_canWrite {s : State} {a : BitVec 64} (hva : UserVaMapped s.mem)
    (hcw : s.mem.canWrite a 1 = true) : untagAddr s.tbi0 a = a := by
  have hm : (s.mem.perm a).mapped = true := by
    simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw
    cases hp : s.mem.perm a <;> simp [hp] at hcw ⊢
  exact untagAddr_of_lt_2pow55 _ (Nat.lt_trans (hva a hm) (by decide))

private theorem pointsToBytes_head_rw {m : Memory} {a : BitVec 64} {b : BitVec 8}
    {rest : List (BitVec 8)} {R_out : Specs.Dsl.SepProp}
    (hsat : m ⊨ (a ↦ₛ (b :: rest)) ∗ R_out) :
    m.canWrite a 1 = true ∧
    (∀ b', m.write8 a b' ⊨ (a ↦ₛ (b' :: rest)) ∗ R_out) ∧
    (m.perm a ≠ some Perm.rx) := by
  have h1 : m ⊨ (a ↦ₛ [b]) ∗ ((a + 1#64) ↦ₛ rest) ∗ R_out := by
    simpa [pointsToBytes, dsl_sep_emp_right, AtomSep.Effects.sepProp_sepConj_assoc] using hsat
  obtain ⟨_, hcw, _, _⟩ := AtomSep.Effects.pointsToBytes_canRead_canWrite_readBytes h1
  simp only [List.length_singleton] at hcw
  have hnrx : m.perm a ≠ some Perm.rx := by
    intro hrx
    simp only [Mem.canWrite, Mem.allPerm, hrx, Bool.and_eq_true] at hcw
    exact Bool.false_ne_true hcw.1.1
  refine ⟨hcw, fun b' => ?_, hnrx⟩
  simpa [Mem.writeBytes, pointsToBytes, dsl_sep_emp_right, AtomSep.Effects.sepProp_sepConj_assoc] using
    AtomSep.Effects.mem_writeBytes_pointsToBytes_frame (new := [b']) h1 rfl

private theorem pointsToBytes_all_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (hsat : m ⊨ (a ↦ₛ bs)) :
    ∀ k (hk : k < bs.length), m.canRead (a + BitVec.ofNat 64 k) 1 = true ∧ m.read8 (a + BitVec.ofNat 64 k) = bs[k]'hk := by
  induction bs generalizing a with
  | nil => intro k hk; cases hk
  | cons b rest ih =>
    intro k hk
    have h1 : m ⊨ (a ↦ₛ [b]) ∗ ((a + 1#64) ↦ₛ rest) := by
      simpa [pointsToBytes, dsl_sep_emp_right, AtomSep.Effects.sepProp_sepConj_assoc] using hsat
    cases k with
    | zero =>
      obtain ⟨hcr, _, hrb, _⟩ := AtomSep.Effects.pointsToBytes_canRead_canWrite_readBytes h1
      simp only [List.length_singleton, Mem.readBytes, List.cons.injEq, and_true] at hcr hrb
      simpa [BitVec.add_zero] using And.intro hcr hrb
    | succ k' =>
      have hsub := ih (sat_sep_right h1) k' (by simp at hk; omega)
      have ha : a + 1#64 + BitVec.ofNat 64 k' = a + BitVec.ofNat 64 (k' + 1) := by bv_omega
      rw [ha] at hsub
      exact hsub

private theorem disjoint_addrs_of_sep {m : Memory} {a1 a2 : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hsat : m ⊨ (a1 ↦ₛ bs1) ∗ (a2 ↦ₛ bs2)) :
    ∀ i (_ : i < bs1.length) j (_ : j < bs2.length),
      a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j := by
  rcases hsat with ⟨_, ⟨h1, h2, hd, rfl, hh1, hh2⟩, _⟩
  intro i hi j hj heq
  obtain ⟨v1, hv1⟩ := coversRw_pointsToBytes a1 bs1 h1 hh1 (a1 + BitVec.ofNat 64 i) ⟨i, hi, rfl⟩
  obtain ⟨v2, hv2⟩ := coversRw_pointsToBytes a2 bs2 h2 hh2 (a2 + BitVec.ofNat 64 j) ⟨j, hj, rfl⟩
  rw [← heq] at hv2
  rcases hd.1 (a1 + BitVec.ofNat 64 i) with h | h | ⟨_, h, _⟩
  · rw [hv1] at h; cases h
  · rw [hv2] at h; cases h
  · rw [hv1] at h; cases h

private theorem execLdr_b8_post {s : State} {rt rb : BitVec 5} {p : BitVec 64} {b : BitVec 8}
    (hrb : s.readReg64 (.gpr rb) = p) (hcr : s.mem.canRead p 1 = true)
    (hu : untagAddr s.tbi0 p = p) (hr : s.mem.read8 p = b) :
    execInstPure (.ldr .W32 .B8 false (.gpr rt) (.PostIndex (.gpr rb) 1#64)) s =
      ((s.writeReg64 (.gpr rb) (p + 1#64)).writeReg64 (.gpr rt) (b.zeroExtend 64)).advancePC := by
  have htr : (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by apply BitVec.eq_of_toNat_eq; simp
  have hze : (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by apply BitVec.eq_of_toNat_eq; simp
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, hrb, hu, hcr, Mem.readSized, MemWidth.bytes, hr, CpuState.writeReg, htr, hze]

private theorem execStr_b8_post {s : State} {rt rb : BitVec 5} {p : BitVec 64} {b : BitVec 8}
    (hrb : s.readReg64 (.gpr rb) = p) (hcw : s.mem.canWrite p 1 = true)
    (hu : untagAddr s.tbi0 p = p) (hr : (s.readReg64 (.gpr rt)).truncate 8 = b) :
    execInstPure (.str .B8 (.gpr rt) (.PostIndex (.gpr rb) 1#64)) s =
      ((s.storeMem (s.mem.write8 p b)).writeReg64 (.gpr rb) (p + 1#64)).advancePC := by
  simp [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, hrb, hu, hcw, Mem.writeSized, MemWidth.bytes, hr]

private theorem execSubs64_imm1 {s : State} {r : Reg} {n : Nat}
    (hr : s.readReg64 r = BitVec.ofNat 64 (n + 1)) :
    execInstPure (.addSubImm .W64 .SUBS r r 1#12 false) s =
      ((s.writeReg64 r (BitVec.ofNat 64 n)).setPState
        (AddWithCarry64 (BitVec.ofNat 64 (n + 1)) (~~~1#64) true).2).advancePC := by
  have h1 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := by decide
  have hsub : (AddWithCarry64 (BitVec.ofNat 64 (n + 1)) (~~~1#64) true).1 = BitVec.ofNat 64 n := by
    simp [AddWithCarry64]; bv_omega
  dsimp only [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg]
  rw [hr, h1]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsub]

private theorem subs64_imm1_z (n : Nat) :
    (AddWithCarry64 (BitVec.ofNat 64 (n + 1)) (~~~1#64) true).2.z = (BitVec.ofNat 64 n == 0#64) := by
  simp [AddWithCarry64, show BitVec.setWidth 64
    (1#65 + (18446744073709551614#65 + BitVec.setWidth 65 (BitVec.ofNat 64 (n + 1)))) =
    BitVec.ofNat 64 n by bv_omega]

private theorem execEor32 {s : State} {rd rn rm : BitVec 5} {a b : BitVec 32}
    (hrn : s.readReg32 (.gpr rn) = a) (hrm : s.readReg32 (.gpr rm) = b) :
    execInstPure (.logicalShift .W32 .EOR (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) ((a ^^^ b).zeroExtend 64)).advancePC := by
  have hxor : (a.zeroExtend 64 ^^^ b.zeroExtend 64).truncate 32 = a ^^^ b := by
    ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg,
    CpuState.writeReg, hrn, hrm, hxor]

/-! ## 3. Unframed `chacha20_xor_stream` Loop Proof (Only Tracks `outPtr ↦ₛ outBs`!) -/

private theorem execUntilRet_mono {P Q : State → Prop} {s : State}
    (h : ExecUntilRet Program.pureMem P s) (himp : ∀ sf, P sf → Q sf) :
    ExecUntilRet Program.pureMem Q s := by
  induction h with
  | here hp => exact .here (himp _ hp)
  | step hrun hnr hprog _ ih => exact .step hrun hnr hprog ih
  | stepRet hrun hf hdone => exact .stepRet hrun hf (fun s' hs' => himp _ (hdone s' hs'))

/-- Notice what is COMPLETELY ABSENT from this loop invariant:
    - NO caller frame `R`!
    - NO `(inPtr ↦ₛ inBs)` or `(ksPtr ↦ₛ ksBs)` separation-logic assertions!
    - NO `sat_swap`, `sat_rot3`, or 4-way `ac_rfl`!
    `subroutine_ok_with_of_origin_lift` automatically reconstructs `(inPtr ↦ₛ inBs) ∗ (ksPtr ↦ₛ ksBs) ∗ R`
    at return from `chacha20_xor_stream_origin_ok`! -/
private theorem xorLoop_unframed {s0 : State} (outBs inBs ksBs : List (BitVec 8))
    (hne : 0 < outBs.length) (hfit : outBs.length < 2 ^ 64)
    (hIn : inBs.length = outBs.length) (hKs : ksBs.length = outBs.length)
    (outPtr inPtr ksPtr : BitVec 64) (R_out : Specs.Dsl.SepProp) (s : State)
    (hreg : OriginCodeRegion 0x201164#64 chacha20XorWords s.mem s.icache)
    (hpc : s.pc = 0x201164#64 + BitVec.ofNat 64 (4 * 1)) (hrun : s.status = .Running)
    (hmov : s.sve.pendingMovprfx = none) (hva : UserVaMapped s.mem)
    (hx0 : s.readReg64 .x0 = outPtr) (hx1 : s.readReg64 .x1 = inPtr)
    (hx2 : s.readReg64 .x2 = ksPtr) (hx3 : s.readReg64 .x3 = BitVec.ofNat 64 outBs.length)
    (hout : s.mem ⊨ (outPtr ↦ₛ outBs) ∗ R_out)
    (hrIn : ∀ k (hk : k < inBs.length), s.mem.canRead (inPtr + BitVec.ofNat 64 k) 1 = true ∧ s.mem.read8 (inPtr + BitVec.ofNat 64 k) = inBs[k]'hk)
    (hrKs : ∀ k (hk : k < ksBs.length), s.mem.canRead (ksPtr + BitVec.ofNat 64 k) 1 = true ∧ s.mem.read8 (ksPtr + BitVec.ofNat 64 k) = ksBs[k]'hk)
    (hdisjIn : ∀ i (_ : i < outBs.length) j (_ : j < inBs.length), outPtr + BitVec.ofNat 64 i ≠ inPtr + BitVec.ofNat 64 j)
    (hdisjKs : ∀ i (_ : i < outBs.length) j (_ : j < ksBs.length), outPtr + BitVec.ofNat 64 i ≠ ksPtr + BitVec.ofNat 64 j)
    (hcc : Ccp s0 s) :
    ExecUntilRet Program.pureMem (fun sf =>
      Returned s0 sf ∧ CallingConventionPreservedWith .sysvPreserveTpidr s0 sf ∧
      (sf.mem ⊨ (outPtr ↦ₛ xorBytes inBs ksBs) ∗ R_out)) s := by
  induction outBs generalizing inBs ksBs outPtr inPtr ksPtr R_out s with
  | nil => simp at hne
  | cons ob oRest ih =>
    cases inBs with | nil => simp at hIn | cons ab aRest =>
    cases ksBs with | nil => simp at hKs | cons kb kRest =>
    have hIn' : aRest.length = oRest.length := by simpa using hIn
    have hKs' : kRest.length = oRest.length := by simpa using hKs
    obtain ⟨hcwOut, hwrOut, hnrxOut⟩ := pointsToBytes_head_rw hout
    obtain ⟨hcrIn0, hrdIn0⟩ := hrIn 0 (by simp)
    obtain ⟨hcrKs0, hrdKs0⟩ := hrKs 0 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero] at hcrIn0 hrdIn0 hcrKs0 hrdKs0
    let s1 := ((s.writeReg64 (.gpr 1#5) (inPtr + 1#64)).writeReg64 (.gpr 8#5) (ab.zeroExtend 64)).advancePC
    refine execUntilRet_step_eq (s' := s1) hreg (i := 1) (by decide) hpc hrun
      (by decide : Arm64.decode chacha20XorWords[1] = some (.ldr .W32 .B8 false (.gpr 8#5) (.PostIndex (.gpr 1#5) 1#64)))
      (by decide) (fun _ h => by cases h) (execLdr_b8_post hx1 hcrIn0 (untag_of_canRead hva hcrIn0) hrdIn0) ?_
    let s2 := ((s1.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 oRest.length)).setPState
      (AddWithCarry64 (BitVec.ofNat 64 (oRest.length + 1)) (~~~1#64) true).2).advancePC
    refine execUntilRet_step_eq (s' := s2) hreg (i := 2) (by decide)
      (by simp [s1, CpuState.advancePC, CpuState.writeReg64, hpc]) hrun
      (by decide : Arm64.decode chacha20XorWords[2] = some (.addSubImm .W64 .SUBS (.gpr 3#5) (.gpr 3#5) 1#12 false))
      (by decide) (fun _ h => by cases h)
      (execSubs64_imm1 (by simpa [s1, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write, List.length_cons, Reg.x3] using hx3))
      ?_
    let s3 := ((s2.writeReg64 (.gpr 2#5) (ksPtr + 1#64)).writeReg64 (.gpr 9#5) (kb.zeroExtend 64)).advancePC
    refine execUntilRet_step_eq (s' := s3) hreg (i := 3) (by decide)
      (by simp [s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, hpc]) hrun
      (by decide : Arm64.decode chacha20XorWords[3] = some (.ldr .W32 .B8 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 1#64)))
      (by decide) (fun _ h => by cases h)
      (execLdr_b8_post (by simpa [s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.readReg64, RegFile.read, RegFile.write, Reg.x2] using hx2)
        hcrKs0 (untag_of_canRead hva hcrKs0) hrdKs0)
      ?_
    let s4 := (s3.writeReg64 (.gpr 8#5) ((kb.zeroExtend 32 ^^^ ab.zeroExtend 32).zeroExtend 64)).advancePC
    refine execUntilRet_step_eq (s' := s4) hreg (i := 4) (by decide)
      (by simp [s3, s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, hpc]) hrun
      (by decide : Arm64.decode chacha20XorWords[4] = some (.logicalShift .W32 .EOR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0))
      (by decide) (fun _ h => by cases h) (by
        have htr8 : ∀ b : BitVec 8, (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := fun _ => by apply BitVec.eq_of_toNat_eq; simp
        exact execEor32
          (by simp [s3, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write, htr8])
          (by simp [s3, s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write, htr8]))
      ?_
    let s5 := ((s4.storeMem (s.mem.write8 outPtr (ab ^^^ kb))).writeReg64 (.gpr 0#5) (outPtr + 1#64)).advancePC
    have hreg5 : OriginCodeRegion 0x201164#64 chacha20XorWords s5.mem s5.icache :=
      hreg.preserve_of_agree
        (mem_write8_cells_outside (W := fun x => x = outPtr) s.mem (ab ^^^ kb) rfl)
        (fun _ ha => ha ▸ hnrxOut)
        (fun _ h => h)
    refine execUntilRet_step_eq (s' := s5) hreg (i := 5) (by decide)
      (by simp [s4, s3, s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, hpc]) hrun
      (by decide : Arm64.decode chacha20XorWords[5] = some (.str .B8 (.gpr 8#5) (.PostIndex (.gpr 0#5) 1#64)))
      (by decide) (fun _ h => by cases h)
      (execStr_b8_post (by simpa [s4, s3, s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.readReg64, RegFile.read, RegFile.write, Reg.x0] using hx0)
        hcwOut (untag_of_canWrite hva hcwOut)
        (by simpa [s4, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] using
          (by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend, Bool.xor_comm] : ((kb.zeroExtend 32 ^^^ ab.zeroExtend 32).zeroExtend 64).truncate 8 = ab ^^^ kb)))
      ?_
    have hout5 : s5.mem ⊨ (outPtr ↦ₛ ((ab ^^^ kb) :: oRest)) ∗ R_out := hwrOut (ab ^^^ kb)
    have hz_val : s5.pstate.z = (BitVec.ofNat 64 oRest.length == 0#64) := subs64_imm1_z oRest.length
    have hcc5 : Ccp s0 s5 := ccp_step_scratch hcc rfl (fun i hi => by
      simp only [s5, s4, s3, s2, s1, CpuState.advancePC, CpuState.setPState, CpuState.storeMem]
      repeat rw [writeReg64_regs_lt19 _ _ _ _ (by decide) hi]) rfl rfl rfl
    have hs5_pc : s5.pc = 0x201164#64 + BitVec.ofNat 64 (4 * 6) := by
      simp only [s5, s4, s3, s2, s1, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.storeMem, hpc]; decide
    cases oRest with
    | nil =>
      cases aRest with | cons _ _ => simp at hIn' | nil =>
      cases kRest with | cons _ _ => simp at hKs' | nil =>
      refine execUntilRet_step_eq (s' := s5.advancePC) hreg5 (i := 6) (by decide) hs5_pc hrun
        (by decide : Arm64.decode chacha20XorWords[6] = some (.bCond .NE 0xffffffffffffffec#64)) (by decide)
        (fun _ h => by cases h) (by simp [execInstPure, ConditionHolds, hz_val]) ?_
      have hpc7 : s5.advancePC.pc = 0x201164#64 + BitVec.ofNat 64 (4 * 7) := by
        simp only [CpuState.advancePC, hs5_pc]; decide
      have hret_adv : ∀ st : State,
          OriginCodeRegion 0x201164#64 chacha20XorWords st.mem st.icache →
          st.advancePC.pc = 0x201164#64 + BitVec.ofNat 64 (4 * 7) →
          st.status = .Running → st.sve.pendingMovprfx = none → Ccp s0 st →
          (st.mem ⊨ outPtr ↦ₛ xorBytes [ab] [kb] ∗ R_out) →
          ExecUntilRet Program.pureMem (fun sf =>
            Returned s0 sf ∧ CallingConventionPreservedWith .sysvPreserveTpidr s0 sf ∧
            (sf.mem ⊨ outPtr ↦ₛ xorBytes [ab] [kb] ∗ R_out)) st.advancePC :=
        fun st hr hpc' hrun' hmov' hc hm =>
          execUntilRet_ret_eq (s := st.advancePC) hr (i := 7) (by decide) hpc' hrun'
            (by decide : Arm64.decode chacha20XorWords[7] = some (.ret .lr))
            ⟨⟨hc.2.1, hc.1, hrun'⟩, ⟨⟨hc.1, hc.2.2.1⟩, hc.2.2.2⟩, hm⟩ hmov'
      exact hret_adv s5 hreg5 hpc7 hrun hmov hcc5 (by simpa [xorBytes] using hout5)
    | cons ob' oRest' =>
      have hne0 : (BitVec.ofNat 64 (ob' :: oRest').length == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, List.length_cons] at h1 hfit; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      refine execUntilRet_step_eq (s' := s5.setPC (0x201164#64 + BitVec.ofNat 64 (4 * 1))) hreg5 (i := 6)
        (by decide) hs5_pc hrun (by decide : Arm64.decode chacha20XorWords[6] = some (.bCond .NE 0xffffffffffffffec#64))
        (by decide) (fun _ h => by cases h)
        (by dsimp only [execInstPure]; simp only [ConditionHolds, hz_val, hne0, Bool.not_false, ↓reduceIte, hs5_pc]; rfl) ?_
      let R_out' := pointsTo8 outPtr (ab ^^^ kb) ∗ R_out
      have houtTail : s5.mem ⊨ ((outPtr + 1#64) ↦ₛ (ob' :: oRest')) ∗ R_out' := by
        have h1 : (((outPtr ↦ₛ ((ab ^^^ kb) :: ob' :: oRest')) ∗ R_out) : Specs.Dsl.SepProp) =
            ((outPtr + 1#64) ↦ₛ (ob' :: oRest')) ∗ R_out' := by
          dsimp only [pointsToBytes, R_out']
          rw [AtomSep.Effects.sepProp_sepConj_assoc,
              AtomSep.Effects.sepProp_sepConj_comm (pointsTo8 outPtr (ab ^^^ kb)),
              AtomSep.Effects.sepProp_sepConj_assoc]
          congr 1; exact AtomSep.Effects.sepProp_sepConj_comm _ _
        rwa [← h1]
      have hmem5_eq : ∀ a, a ≠ outPtr → s5.mem.cells a = s.mem.cells a := fun a hne =>
        mem_write8_cells_outside (W := fun x => x = outPtr) s.mem (ab ^^^ kb) rfl a hne
      refine execUntilRet_mono (ih aRest kRest (by simp) (by simp only [List.length_cons] at hfit ⊢; omega) hIn' hKs'
        (outPtr + 1#64) (inPtr + 1#64) (ksPtr + 1#64) R_out' (s5.setPC (0x201164#64 + BitVec.ofNat 64 (4 * 1)))
        hreg5 rfl hrun hmov
        (fun x hx => hva x (by
          change ((s.mem.write8 outPtr (ab ^^^ kb)).perm x).mapped = true at hx
          rwa [(mem_write8_permsAgree s.mem outPtr (ab ^^^ kb) x).1] at hx))
        (by simp [s5, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write])
        (by simp [s5, s4, s3, s2, s1, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.storeMem, CpuState.readReg64, RegFile.read, RegFile.write])
        (by simp [s5, s4, s3, s2, s1, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.storeMem, CpuState.readReg64, RegFile.read, RegFile.write])
        (by simp [s5, s4, s3, s2, s1, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.setPState, CpuState.storeMem, CpuState.readReg64, RegFile.read, RegFile.write])
        houtTail
        (fun k hk => by
          have ha : inPtr + 1#64 + BitVec.ofNat 64 k = inPtr + BitVec.ofNat 64 (k + 1) := by bv_omega
          have hne' : inPtr + BitVec.ofNat 64 (k + 1) ≠ outPtr :=
            Ne.symm (by simpa [BitVec.add_zero] using hdisjIn 0 (by simp) (k + 1) (by simp; omega))
          have hprev := hrIn (k + 1) (by simp; omega)
          rw [ha]; constructor
          · change s5.mem.canRead _ 1 = true
            simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_eq_true] at hprev ⊢
            refine ⟨⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
            · have hp := hmem5_eq _ hne'; simp only [Mem.perm, hp]; exact hprev.1.1.1
            · have hp := hmem5_eq _ hne'; simp only [Mem.metaReadable, hp]; exact hprev.1.2.1
          · change s5.mem.read8 _ = _; simp only [Mem.read8, hmem5_eq _ hne']; exact hprev.2)
        (fun k hk => by
          have ha : ksPtr + 1#64 + BitVec.ofNat 64 k = ksPtr + BitVec.ofNat 64 (k + 1) := by bv_omega
          have hne' : ksPtr + BitVec.ofNat 64 (k + 1) ≠ outPtr :=
            Ne.symm (by simpa [BitVec.add_zero] using hdisjKs 0 (by simp) (k + 1) (by simp; omega))
          have hprev := hrKs (k + 1) (by simp; omega)
          rw [ha]; constructor
          · change s5.mem.canRead _ 1 = true
            simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_eq_true] at hprev ⊢
            refine ⟨⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
            · have hp := hmem5_eq _ hne'; simp only [Mem.perm, hp]; exact hprev.1.1.1
            · have hp := hmem5_eq _ hne'; simp only [Mem.metaReadable, hp]; exact hprev.1.2.1
          · change s5.mem.read8 _ = _; simp only [Mem.read8, hmem5_eq _ hne']; exact hprev.2)
        (fun i hi j hj => by
          have h1 : outPtr + 1#64 + BitVec.ofNat 64 i = outPtr + BitVec.ofNat 64 (i + 1) := by bv_omega
          have h2 : inPtr + 1#64 + BitVec.ofNat 64 j = inPtr + BitVec.ofNat 64 (j + 1) := by bv_omega
          rw [h1, h2]; exact hdisjIn (i + 1) (by simp; omega) (j + 1) (by simp; omega))
        (fun i hi j hj => by
          have h1 : outPtr + 1#64 + BitVec.ofNat 64 i = outPtr + BitVec.ofNat 64 (i + 1) := by bv_omega
          have h2 : ksPtr + 1#64 + BitVec.ofNat 64 j = ksPtr + BitVec.ofNat 64 (j + 1) := by bv_omega
          rw [h1, h2]; exact hdisjKs (i + 1) (by simp; omega) (j + 1) (by simp; omega))
        hcc5) fun sf ⟨hret, hccp, hsatf⟩ => ⟨hret, hccp, by
          have h1 : ((((outPtr + 1#64) ↦ₛ xorBytes aRest kRest) ∗ R_out') : Specs.Dsl.SepProp) =
              (outPtr ↦ₛ xorBytes (ab :: aRest) (kb :: kRest)) ∗ R_out := by
            dsimp only [xorBytes, List.zipWith_cons_cons, pointsToBytes, R_out']
            rw [AtomSep.Effects.sepProp_sepConj_comm _ (pointsTo8 outPtr (ab ^^^ kb) ∗ R_out),
                AtomSep.Effects.sepProp_sepConj_assoc,
                AtomSep.Effects.sepProp_sepConj_comm R_out,
                ← AtomSep.Effects.sepProp_sepConj_assoc]
          rwa [← h1]⟩

/-! ## 4. End-to-End Origin-Lifted `subroutine_ok_with` + Composed CT Lifting -/

/-- End-to-end **Origin-Lifted** `Specs.Dsl.subroutine_ok_with` for Clang `-O2`
    `chacha20_xor_stream` (`0x201164`): `subroutine_ok_with_of_origin_lift` automatically frames
    BOTH read-only inputs `(inPtr ↦ₛ inBs) ∗ (ksPtr ↦ₛ ksBs)` AND arbitrary caller frame `R`! -/
public theorem chacha20_xor_stream_origin_lifted_subroutine_ok :
    ∃ img, ElfImage.parse cryptoAcidArm64Lib.bytes = .ok img ∧
      Specs.Dsl.subroutine_ok_with .sysvPreserveTpidr Program.pureMem (ElfCodeLoaded img) 0x201164#64
        (chacha20XorEnc.toSpec (fun _ s => xorBytes s.inBs.val s.ksBs.val)) Specs.Dsl.WellFormedEntry := by
  obtain ⟨syms, hparse⟩ := ElfImage.exists_parse_of_fastCheckDesc cryptoAcid_fastCheck_ok
  refine ⟨_, hparse, ?_⟩
  refine subroutine_ok_with_of_origin_lift
    (bs := chacha20XorBytes) (entryIdx := 0) (policy := [.dyn (.reg 0#5) 3#5 1])
    (trackedGprs := [0, 1, 2]) (cursors := [(0, 3, 1)])
    (P_w := fun ⟨loc, ⟨p, s⟩⟩ s0 =>
      ⌜s0.readReg64 .x0 = loc.outPtr ∧ s0.readReg64 .x1 = loc.inPtr ∧
       s0.readReg64 .x2 = loc.ksPtr ∧ s0.readReg64 .x3 = BitVec.ofNat 64 p.val⌝ ∗
      (loc.outPtr ↦ₛ s.out0.val))
    (P_ro := fun ⟨loc, ⟨_, s⟩⟩ _ => (loc.inPtr ↦ₛ s.inBs.val) ∗ (loc.ksPtr ↦ₛ s.ksBs.val))
    (Q_w := fun ⟨loc, ⟨_, s⟩⟩ _ _ => loc.outPtr ↦ₛ xorBytes s.inBs.val s.ksBs.val)
    chacha20_xor_stream_origin_ok (by decide) (by decide) (by decide)
    (fun _ hm => elfCodeLoaded_to_xor hm)
    (fun ⟨loc, ⟨p, s⟩⟩ s0 => by
      dsimp only [FnEncoding.toSpec, chacha20XorEnc]
      rw [AtomSep.Effects.sepProp_sepConj_assoc])
    (fun ⟨loc, ⟨p, s⟩⟩ s0 sf => by
      dsimp only [FnEncoding.toSpec, chacha20XorEnc])
    (fun ⟨loc, ⟨p, s⟩⟩ s0 => by
      intro h hh a ha
      rcases hh with ⟨h1, h2, hd, rfl, ⟨rfl, hregs⟩, hh2⟩
      have hlen : s.out0.val.length = (s0.readReg64 (.gpr 3#5)).toNat := by
        rw [hregs.2.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans p.property (by decide)), s.out0.property]
      have hcov := coversRw_pointsToBytes_regLen s0 0x201164#64 0#5 3#5 s.out0.val hlen
      rw [hregs.1] at hcov
      have hc := hcov h2 hh2 a (by simpa [inWritePolicy] using ha)
      rcases hc with ⟨v, hv⟩
      exact ⟨v, by simp [Specs.Dsl.Heap.union, Specs.Dsl.Heap.empty, hv]⟩)
    (fun ⟨loc, ⟨p, s⟩⟩ s0 sf hpre => by
      obtain ⟨hregs, _⟩ := dsl_sat_pure_elim (sat_sep_left hpre)
      have hlen : (xorBytes s.inBs.val s.ksBs.val).length = (s0.readReg64 (.gpr 3#5)).toNat := by
        rw [hregs.2.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans p.property (by decide))]
        simp [xorBytes, s.inBs.property, s.ksBs.property]
      have hdom := domSub_pointsToBytes_regLen s0 0x201164#64 0#5 3#5 (xorBytes s.inBs.val s.ksBs.val) hlen
      rw [hregs.1] at hdom
      exact domSub_mono hdom (fun a ha => by simpa [inWritePolicy] using ha))
    ?_
  intro ⟨loc, ⟨p, s⟩⟩ s0 haapcs hwf hcl hic hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3⟩, hout0⟩ := dsl_sat_pure_elim (sat_sep_left hpre)
  have hro := sat_sep_right hpre
  have hin0 := sat_sep_left hro
  have hks0 := sat_sep_right hro
  have hreg : OriginCodeRegion 0x201164#64 chacha20XorWords s0.mem s0.icache :=
    chacha20XorWords_eq ▸ OriginCodeRegion.of_codeBytesLoaded (by decide) (by decide)
      (fun _ hm => elfCodeLoaded_to_xor hm) hcl hic
  have hmov0 : s0.sve.pendingMovprfx = none := haapcs.2.2.2
  cases hlen : s.out0.val with
  | nil =>
    have hp0 : p.val = 0 := by rw [← s.out0.property, hlen]; rfl
    have hinNil : s.inBs.val = [] := List.eq_nil_of_length_eq_zero (s.inBs.property.trans hp0)
    have hksNil : s.ksBs.val = [] := List.eq_nil_of_length_eq_zero (s.ksBs.property.trans hp0)
    refine execUntilRet_step_eq (s' := s0.setPC (0x201164#64 + BitVec.ofNat 64 (4 * 7))) hreg (i := 0) (by decide)
      (by simpa using haapcs.1) haapcs.2.1 (by decide : Arm64.decode chacha20XorWords[0] = some (.cbz .W64 false (.gpr 3#5) 0x1c#64))
      (by decide) (fun _ h => by cases h) (by simp [execInstPure, CpuState.readReg, hx3, hp0, haapcs.1]) ?_
    exact execUntilRet_ret_eq hreg (i := 7) (by decide) rfl haapcs.2.1 (by decide : Arm64.decode chacha20XorWords[7] = some (.ret .lr))
      ⟨⟨rfl, rfl, haapcs.2.1⟩, ⟨⟨rfl, (ccp_refl s0).2.2.1⟩, (ccp_refl s0).2.2.2⟩, by
        simpa [hlen, hinNil, hksNil, xorBytes, execInstPure, CpuState.setPC] using hout0⟩
  | cons ob oRest =>
    have hne0 : (BitVec.ofNat 64 p.val == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq; have hp := p.property
      have hlen' : p.val = (ob :: oRest).length := s.out0.property.symm.trans (congrArg List.length hlen)
      simp only [BitVec.toNat_ofNat] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; simp [hlen'] at h1
    refine execUntilRet_step_eq (s' := s0.advancePC) hreg (i := 0) (by decide)
      (by simpa using haapcs.1) haapcs.2.1 (by decide : Arm64.decode chacha20XorWords[0] = some (.cbz .W64 false (.gpr 3#5) 0x1c#64))
      (by decide) (fun _ h => by cases h) (by simp [execInstPure, CpuState.readReg, hx3, hne0]) ?_
    have hpreFlat : s0.mem ⊨ (loc.outPtr ↦ₛ s.out0.val) ∗ (loc.inPtr ↦ₛ s.inBs.val) ∗ (loc.ksPtr ↦ₛ s.ksBs.val) := by
      rw [AtomSep.Effects.sepProp_sepConj_assoc] at hpre
      exact (dsl_sat_pure_elim hpre).2
    have hdisjIn := disjoint_addrs_of_sep (by
      have h1 := hpreFlat
      rw [← AtomSep.Effects.sepProp_sepConj_assoc] at h1
      exact sat_sep_left h1)
    have hdisjKs := disjoint_addrs_of_sep (by
      have h1 := hpreFlat
      rw [AtomSep.Effects.sepProp_sepConj_comm (loc.inPtr ↦ₛ s.inBs.val),
          ← AtomSep.Effects.sepProp_sepConj_assoc] at h1
      exact sat_sep_left h1)
    rw [hlen] at hout0 hdisjIn hdisjKs
    refine execUntilRet_mono
      (xorLoop_unframed (ob :: oRest) s.inBs.val s.ksBs.val (by simp)
        (by have := p.property; have : (ob :: oRest).length = p.val := hlen ▸ s.out0.property; omega)
        (by rw [s.inBs.property, ← s.out0.property, hlen])
        (by rw [s.ksBs.property, ← s.out0.property, hlen])
        loc.outPtr loc.inPtr loc.ksPtr Specs.Dsl.emp s0.advancePC hreg
        (by simp [CpuState.advancePC, haapcs.1]) haapcs.2.1 hmov0 hwf.1 hx0 hx1 hx2
        (by rw [← s.out0.property, hlen] at hx3; exact hx3)
        (by rwa [dsl_sep_emp_right])
        (pointsToBytes_all_read hin0) (pointsToBytes_all_read hks0)
        hdisjIn hdisjKs (ccp_refl s0))
      (fun sf ⟨hret, hccp, hsatf⟩ => ⟨hret, hccp, by rwa [dsl_sep_emp_right] at hsatf⟩)

/-- Direct composition of **Proposal #4 (Read-Only Base-Origin Lifting)** and
    **Proposal #2 (Functional-to-CT Lifting)**: takes our origin-lifted
    `chacha20_xor_stream_origin_lifted_subroutine_ok` (which eliminated read-only buffer and
    caller-frame `R` plumbing) and upgrades it via `elfLib_computesCt_of_subroutine_ok_ct_lift`
    directly to full `Specs.Dsl.ElfLib.computesCt` under `.armFeatDit .callerEnabled`! -/
public theorem chacha20_xor_stream_origin_ct_composed
    (htotal : ∀ img, ElfImage.parse cryptoAcidArm64Lib.bytes = .ok img →
      chacha20XorEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .noSyscalls
        (ElfCodeLoaded img) 0x201164#64) :
    cryptoAcidArm64Lib.computesCt (.armFeatDit .callerEnabled) .noSyscalls "chacha20_xor_stream"
      (fun _ s => xorBytes s.inBs.val s.ksBs.val) chacha20XorEnc := by
  obtain ⟨syms, hparse⟩ := ElfImage.exists_parse_of_fastCheckDesc cryptoAcid_fastCheck_ok
  obtain ⟨img', hparse', hsub⟩ := chacha20_xor_stream_origin_lifted_subroutine_ok
  have himg : img' = { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } := by
    have h1 : Except.ok img' = Except.ok { cryptoAcidArm64Desc.toElfImage cryptoAcidArm64Bytes with symbols := syms } :=
      hparse'.symm.trans hparse
    exact Except.ok.inj h1
  subst himg
  exact (by decide : String.ofList ((asciiBytes "chacha20_xor_stream").map (fun b => Char.ofNat b.toNat)) = "chacha20_xor_stream") ▸
    elfLib_computesCt_of_subroutine_ok_ct_lift
      (lib := cryptoAcidArm64Lib) (target := asciiBytes "chacha20_xor_stream")
      (base := 0x201164#64) (entry_pc := 0x201164#64) (segStart := 0x201000) (segLen := 0x1000)
      (bs := chacha20XorBytes) (entryIdx := 0) (pubGprs := [0, 1, 2, 3]) (pubVregs := [])
      (prog_e := Program.pureMem) (abi := .sysvPreserveTpidr)
      hparse cryptoAcid_sym_xor cryptoAcid_hasRx (by decide) (by decide) (by decide)
      (htotal _ hparse) chacha20Xor_ct_ok (by decide) rfl
      (fun _ hm => elfCodeLoaded_to_xor hm) envNonSvcDet_noSyscalls
      (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => by
        dsimp only [chacha20XorEnc] at h1 h2
        rw [AtomSep.Effects.sepProp_sepConj_assoc] at h1 h2
        have r1 := (dsl_sat_pure_elim h1).1; have r2 := (dsl_sat_pure_elim h2).1
        refine ⟨fun i hi _ => ?_, fun _ h => nomatch h⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;>
          first | exact r1.1.trans r2.1.symm | exact r1.2.1.trans r2.2.1.symm
                | exact r1.2.2.1.trans r2.2.2.1.symm | exact r1.2.2.2.trans r2.2.2.2.symm)
      hsub

end ProofLib.Arm64.Testing.Origin.CryptoAcidOriginLiftTests
