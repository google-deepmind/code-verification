/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ModelSyscalls
import ProofLib.Arm64.Core.Model

/-!
# Raw AArch64 I-Cache Coherency Step Rules (`ProofLib.Core.ModelIcache`)

- **Layer / Role**: Internal engine I-cache maintenance model (`ProofLib:Proof`, imported
  **privately** by `ProofLib.Logic.Core`).
- **Purpose**: Algebra (`fragRxStage_nil`, `fragRxStage_append`) and `RawStepAt4` soundness rules
  for AArch64 instruction/data cache coherency maintenance after one-way W^X freezing
  (`mprotect(RW → RX)`):
  `DC CVAU` (`.dirty → .dcCleaned`), `DSB ISH/OSH/SY` (`.dcCleaned → .dsbAfterDc`,
  `.icInvalidated → .dsbAfterIc`, and no-op), `IC IVAU` (`.dsbAfterDc → .icInvalidated`),
  and `ISB` (`.dsbAfterIc → fragCodeAt`, and no-op).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64

local infixr:65 " ⊙ " => Iris.ORA.op

/-! ## 1. `ICacheState` Monotonicity Helpers -/

theorem icache_rank_le_onDcCvau (st : ICacheState) : st.rank ≤ st.onDcCvau.rank := by
  cases st <;> decide

theorem icache_one_le_onDcCvau (st : ICacheState) : 1 ≤ st.onDcCvau.rank := by
  cases st <;> decide

theorem icache_rank_le_onIcIvau (st : ICacheState) : st.rank ≤ st.onIcIvau.rank := by
  cases st <;> decide

theorem icache_three_le_onIcIvau {st : ICacheState} (h : 2 ≤ st.rank) :
    3 ≤ st.onIcIvau.rank := by
  cases st <;> simp [ICacheState.rank, ICacheState.onIcIvau] at h ⊢

theorem icache_rank_le_onDsb (st : ICacheState) : st.rank ≤ st.onDsb.rank := by
  cases st <;> decide

theorem icache_two_le_onDsb {st : ICacheState} (h : 1 ≤ st.rank) :
    2 ≤ st.onDsb.rank := by
  cases st <;> simp [ICacheState.rank, ICacheState.onDsb] at h ⊢

theorem icache_four_le_onDsb {st : ICacheState} (h : 3 ≤ st.rank) :
    4 ≤ st.onDsb.rank := by
  cases st <;> simp [ICacheState.rank, ICacheState.onDsb] at h ⊢

theorem icache_rank_le_onIsb (st : ICacheState) : st.rank ≤ st.onIsb.rank := by
  cases st <;> decide

theorem icache_five_le_onIsb {st : ICacheState} (h : 4 ≤ st.rank) :
    5 ≤ st.onIsb.rank := by
  cases st <;> simp [ICacheState.rank, ICacheState.onIsb] at h ⊢

private theorem option_none_op {α : Type} [Iris.ORA α] (x : Option α) :
    (none : Option α) ⊙ x = x :=
  Iris.UORA.unit_left_id

/-! ## 2. `fragRxStage` Algebra -/

@[simp] theorem fragRxStage_nil (stage : ICacheState) (addr : BitVec 64) :
    fragRxStage stage addr [] = ({} : MachineFrag) := by
  refine MachineFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  funext a
  simp [fragRxStage, fragRxStageCore]; rfl

theorem fragRxStage_append (stage : ICacheState) {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    fragRxStage stage addr (bs1 ++ bs2) =
      fragRxStage stage addr bs1 • fragRxStage stage (addr + BitVec.ofNat 64 bs1.length) bs2 := by
  have h1 : bs1.length ≤ 2 ^ 64 := by omega
  have h2 : bs2.length ≤ 2 ^ 64 := by omega
  refine MachineFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  funext a
  change (fragRxStage stage addr (bs1 ++ bs2)).rxStage a =
    (fragRxStage stage addr bs1).rxStage a ⊙
      (fragRxStage stage (addr + BitVec.ofNat 64 bs1.length) bs2).rxStage a
  simp only [fragRxStage, fragRxStageCore, List.length_append, h, h1, h2, ↓reduceIte]
  have hsub : (a - (addr + BitVec.ofNat 64 bs1.length)).toNat =
      if (a - addr).toNat < bs1.length then
        2 ^ 64 + (a - addr).toNat - bs1.length
      else
        (a - addr).toNat - bs1.length := by
    have hEq : a - (addr + BitVec.ofNat 64 bs1.length) =
        (a - addr) - BitVec.ofNat 64 bs1.length := by bv_omega
    rw [hEq]
    split
    · next hlt =>
      have hsub_nat := BitVec.toNat_sub (a - addr) (BitVec.ofNat 64 bs1.length)
      have hb1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length % 2 ^ 64 := BitVec.toNat_ofNat ..
      by_cases hlt64 : bs1.length < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hlt64] at hb1
        rw [hsub_nat, hb1]
        have hle : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
        omega
      · omega
    · next hge =>
      have hsub_nat := BitVec.toNat_sub (a - addr) (BitVec.ofNat 64 bs1.length)
      have hb1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length % 2 ^ 64 := BitVec.toNat_ofNat ..
      by_cases hlt64 : bs1.length < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hlt64] at hb1
        rw [hsub_nat, hb1]
        have hle : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
        omega
      · have hle : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
        omega
  by_cases hA : (a - addr).toNat < bs1.length
  · have hA' : (a - addr).toNat < bs1.length + bs2.length := by omega
    have hB : ¬ (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
      simp only [hsub, hA, ↓reduceIte]; omega
    simp only [hA', hA, hB, ↓reduceDIte, List.getElem_append_left hA]
    rfl
  · by_cases hA' : (a - addr).toNat < bs1.length + bs2.length
    · have hB : (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
        simp only [hsub, hA, ↓reduceIte]; omega
      simp only [hA', hA, hB, ↓reduceDIte]
      have hidx : (a - (addr + BitVec.ofNat 64 bs1.length)).toNat = (a - addr).toNat - bs1.length := by
        simp only [hsub, hA, ↓reduceIte]
      have hA_app : (a - addr).toNat < (bs1 ++ bs2).length := by rw [List.length_append]; exact hA'
      have hget : (bs1 ++ bs2)[(a - addr).toNat]'hA_app = bs2[(a - (addr + BitVec.ofNat 64 bs1.length)).toNat]'hB := by
        rw [List.getElem_append_right (Nat.le_of_not_lt hA)]
        congr 1
        exact hidx.symm
      rw [hget]; rfl
    · have hB : ¬ (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
        simp only [hsub, hA, ↓reduceIte]; omega
      simp only [hA', hA, hB, ↓reduceDIte]
      rfl

theorem canRead_of_fragRxStage {s : State} {stage : ICacheState} {addr : BitVec 64}
    {bs : List (BitVec 8)} {bf : MachineFrag}
    (hlen : bs.length ≤ 2 ^ 64)
    (hrel : MachineRelProp s (fragRxStage stage addr bs • bf)) :
    s.mem.canRead addr bs.length = true := by
  have hsub : MachineRelProp s (fragRxStage stage addr bs) :=
    machineRelProp_mono hrel ⟨bf, rfl⟩
  have hrx := ((machineRelProp_iff_linux s _).mp hsub).2.2.2.1.2
  have hbyte : ∀ i : Nat, i < bs.length →
      let a := addr + BitVec.ofNat 64 i
      s.mem.perm a = some Perm.rx ∧ s.mem.isLazyFree a = false := by
    intro i hi
    have hdiff : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hidx : ((addr + BitVec.ofNat 64 i) - addr).toNat < bs.length := by omega
    have hr : (fragRxStage stage addr bs).rxStage (addr + BitVec.ofNat 64 i) =
        some (Iris.toAgree ⟨bs[((addr + BitVec.ofNat 64 i) - addr).toNat]'hidx⟩, ⟨stage.rank⟩) := by
      simp only [fragRxStage, fragRxStageCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    obtain ⟨_, _, hperm, hlf, _, _⟩ := hrx _ _ hr
    exact ⟨hperm, hlf⟩
  unfold Mem.canRead
  have hp : s.mem.allPerm (·.r) addr bs.length = true :=
    allPerm_of_pointwise fun i hi => by
      rw [(hbyte i hi).1]; rfl
  have hmr : s.mem.allMetaReadable addr bs.length = true :=
    allMetaReadable_of_pointwise fun i hi => (hbyte i hi).2
  simp [hp, hmr]

/-! ## 3. Shared `MachineRelProp` Transport for I-Cache-Only Updates -/

private theorem machineRelProp_icache_advance_rxStage {s s' : State} {rb : MachineRegs}
    {stPre stPost : ICacheState} {addr : BitVec 64} {bs : List (BitVec 8)} {bf : MachineFrag}
    (hlen : bs.length ≤ 2 ^ 64)
    (hrel : MachineRelProp s ((fragRegs rb • fragRxStage stPre addr bs) • bf))
    (hregs' : MachineRegs.ofState s' = rb)
    (hmem' : s'.mem = s.mem) (htp' : s'.tpidrEl0 = s.tpidrEl0)
    (hos' : s'.os = s.os) (hexcl' : s'.exclFails = s.exclFails)
    (hmono : ∀ a, (s.icache a).rank ≤ (s'.icache a).rank)
    (hadv : ∀ a, (a - addr).toNat < bs.length →
      stPre.rank ≤ (s.icache a).rank → stPost.rank ≤ (s'.icache a).rank) :
    MachineRelProp s' ((fragRegs rb • fragRxStage stPost addr bs) • bf) := by
  rw [machineRelProp_iff_linux] at hrel ⊢
  rcases hrel with ⟨hregs, htp, hexcl, hic, hlin⟩
  refine ⟨?_, by rw [htp']; exact htp, by rw [hexcl']; exact hexcl, ?_, ?_⟩
  · change ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs ⊙ bf.regs) at hregs
    obtain ⟨hbf_none, _⟩ := exclOptRel_op_some_frame_none hregs
    change ExclOptRel (fun r => MachineRegs.ofState s' = r) ((fragRegs rb).regs ⊙ bf.regs)
    rw [hbf_none]; exact hregs'
  · refine ⟨fun a ag hag => ?_, fun a r hr => ?_⟩
    · have hpre : ((fragRegs rb ⊙ fragRxStage stPre addr bs) ⊙ bf).codeMem a = some ag := hag
      exact Nat.le_trans (hic.1 a ag hpre) (hmono a)
    · change ((none : Option RxStageUR) ⊙ (fragRxStage stPost addr bs).rxStage a) ⊙ bf.rxStage a = some r at hr
      rw [option_none_op] at hr
      by_cases hidx : (a - addr).toNat < bs.length
      · have hpost_a : (fragRxStage stPost addr bs).rxStage a =
            some (Iris.toAgree ⟨bs[(a - addr).toNat]'hidx⟩, ⟨stPost.rank⟩) := by
          simp only [fragRxStage, fragRxStageCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
        have hpre_a : (fragRxStage stPre addr bs).rxStage a =
            some (Iris.toAgree ⟨bs[(a - addr).toNat]'hidx⟩, ⟨stPre.rank⟩) := by
          simp only [fragRxStage, fragRxStageCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
        rw [hpost_a] at hr
        cases hbf : bf.rxStage a with
        | none =>
          rw [hbf] at hr
          injection hr with hreq; subst hreq
          have hpre_tot : ((fragRegs rb ⊙ fragRxStage stPre addr bs) ⊙ bf).rxStage a =
              some (Iris.toAgree ⟨bs[(a - addr).toNat]'hidx⟩, ⟨stPre.rank⟩) := by
            change ((none : Option RxStageUR) ⊙ (fragRxStage stPre addr bs).rxStage a) ⊙ bf.rxStage a = _
            rw [option_none_op, hpre_a, hbf]; rfl
          obtain ⟨b, hag, hperm, hlf, hrd, hrank⟩ := hic.2 a _ hpre_tot
          refine ⟨b, hag, ?_, ?_, ?_, hadv a hidx hrank⟩
          · dsimp only [arm64LinuxCpuView] at hperm ⊢; rw [hmem']; exact hperm
          · dsimp only [arm64LinuxCpuView] at hlf ⊢; rw [hmem']; exact hlf
          · dsimp only [arm64LinuxCpuView] at hrd ⊢; rw [hmem']; exact hrd
        | some rbf =>
          rw [hbf] at hr
          injection hr with hreq; subst hreq
          have hpre_tot : ((fragRegs rb ⊙ fragRxStage stPre addr bs) ⊙ bf).rxStage a =
              some ((Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)), MaxNat.mk stPre.rank) ⊙ rbf) := by
            change ((none : Option RxStageUR) ⊙ (fragRxStage stPre addr bs).rxStage a) ⊙ bf.rxStage a = _
            rw [option_none_op, hpre_a, hbf]; rfl
          obtain ⟨b, hag, hperm, hlf, hrd, hrank⟩ := hic.2 a _ hpre_tot
          have hpre_le : stPre.rank ≤ (s.icache a).rank :=
            Nat.le_trans (Nat.le_max_left _ _) hrank
          have hbf_le : rbf.2.val ≤ (s.icache a).rank :=
            Nat.le_trans (Nat.le_max_right _ _) hrank
          refine ⟨b, hag, ?_, ?_, ?_, ?_⟩
          · dsimp only [arm64LinuxCpuView] at hperm ⊢; rw [hmem']; exact hperm
          · dsimp only [arm64LinuxCpuView] at hlf ⊢; rw [hmem']; exact hlf
          · dsimp only [arm64LinuxCpuView] at hrd ⊢; rw [hmem']; exact hrd
          · exact Nat.max_le.mpr ⟨hadv a hidx hpre_le, Nat.le_trans hbf_le (hmono a)⟩
      · have hpost_a : (fragRxStage stPost addr bs).rxStage a = none := by
          simp only [fragRxStage, fragRxStageCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
        have hpre_a : (fragRxStage stPre addr bs).rxStage a = none := by
          simp only [fragRxStage, fragRxStageCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
        rw [hpost_a] at hr
        have hpre_tot : ((fragRegs rb ⊙ fragRxStage stPre addr bs) ⊙ bf).rxStage a = some r := by
          change ((none : Option RxStageUR) ⊙ (fragRxStage stPre addr bs).rxStage a) ⊙ bf.rxStage a = some r
          rw [option_none_op, hpre_a]; exact hr
        obtain ⟨b, hag, hperm, hlf, hrd, hrank⟩ := hic.2 a r hpre_tot
        refine ⟨b, hag, ?_, ?_, ?_, Nat.le_trans hrank (hmono a)⟩
        · dsimp only [arm64LinuxCpuView] at hperm ⊢; rw [hmem']; exact hperm
        · dsimp only [arm64LinuxCpuView] at hlf ⊢; rw [hmem']; exact hlf
        · dsimp only [arm64LinuxCpuView] at hrd ⊢; rw [hmem']; exact hrd
  · have hlin_eq : toLinux ((fragRegs rb ⊙ fragRxStage stPost addr bs) ⊙ bf) =
        toLinux ((fragRegs rb ⊙ fragRxStage stPre addr bs) ⊙ bf) := rfl
    rw [hmem', hos', hlin_eq]; exact hlin

/-! ## 4. `DC CVAU`, `DSB ISH/OSH/SY`, `IC IVAU`, & `ISB` Raw Step Rules -/

private theorem toNat_lt_2_48_of_and_alignMask_lt (x : BitVec 64) (c : AsmCore.CacheLineSize)
    (h : (x &&& c.alignMask).toNat < 2 ^ 48) :
    x.toNat < 2 ^ 48 := by
  have hhi : (x &&& c.alignMask) >>> 48 = x >>> 48 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
    by_cases hlt : 48 + i < 64
    · have hm : c.alignMask.getLsbD (48 + i) = true := by
        have hi16 : i < 16 := by omega
        cases c with
        | b64 => revert i hi16; decide
        | b128 => revert i hi16; decide
      rw [hm, Bool.and_true]
    · have h1 : x.getLsbD (48 + i) = false := BitVec.getLsbD_of_ge x (48 + i) (by omega)
      rw [h1, Bool.false_and]
  have hdiv : x.toNat / 2 ^ 48 = (x &&& c.alignMask).toNat / 2 ^ 48 := by
    have hnat := congrArg BitVec.toNat hhi
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnat
    exact hnat.symm
  have hzero : (x &&& c.alignMask).toNat / 2 ^ 48 = 0 := Nat.div_eq_of_lt h
  rw [hzero] at hdiv
  have := Nat.div_add_mod x.toNat (2 ^ 48)
  have := Nat.mod_lt x.toNat (show 0 < 2 ^ 48 by decide)
  omega

/-- `DC CVAU, Xt`: cleans the `c.bytes`-byte D-cache line `[ea, ea + c.bytes)`
    (`ea = rb.readReg64 rt &&& c.alignMask`) to Point of Unification, advancing
    `fragRxStage stage ea bs` to `fragRxStage .dcCleaned ea bs`. -/
theorem step_dc_cvau_raw {pc : BitVec 64} {word : BitVec 32} {rt : Reg}
    {rb : MachineRegs} {c : AsmCore.CacheLineSize} {stage : ICacheState} {ea : BitVec 64}
    {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.dcCvau rt))
    (hea : rb.readReg64 rt &&& c.alignMask = ea)
    (hlen_cl : bs.length = c.bytes) :
    RawStepAt4 word pc
      iprop(ownFrag (fragCacheLine c) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragRxStage stage ea bs))
      iprop(ownFrag (fragCacheLine c) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragRxStage .dcCleaned ea bs)) := by
  refine rawStepAt4_of_frag_va
    (b := fragCacheLine c ⊙ (fragRegs rb ⊙ fragRxStage stage ea bs))
    halign hdec (by rw [ownFrag_op, ownFrag_op])
    (fun _ _ _ _ _ hf _ _ _ => Arm64.Process.arm64ExclMonReady_of_not_stx hf
      (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))
    (fun _ s hva hrun hpc _ hrel _ hhw => ?_)
  have hc_eq : s.cacheLine = c := by
    have hag : (fragCacheLine c ⊙ (fragRegs rb ⊙ fragRxStage stage ea bs)).hwMon.cacheLine =
        some (Iris.toAgree ⟨c⟩) := rfl
    have heq := hhw.2.2.1 _ hag
    exact congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) heq)).symm
  have hpos : 0 < c.bytes := by cases c <;> decide
  have hle64 : c.bytes ≤ 2 ^ 64 := by cases c <;> decide
  have hlen : bs.length ≤ 2 ^ 64 := by omega
  have hrel_rest : MachineRelProp s (fragRegs rb ⊙ fragRxStage stage ea bs) :=
    machineRelProp_mono hrel ⟨fragCacheLine c, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hrel_rest
  have hea_s : s.readReg64 rt &&& c.alignMask = ea := by
    rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hcr : s.mem.canRead ea c.bytes = true := by
    have hrel' : MachineRelProp s (fragRxStage stage ea bs ⊙ fragRegs rb) := by
      rwa [Iris.ORA.comm]
    have hc := canRead_of_fragRxStage hlen hrel'
    rwa [hlen_cl] at hc
  have hrt_lt : (s.readReg64 rt).toNat < 2 ^ 48 := by
    have hb := va_bound_of_canRead hva hpos hle64 hcr
    unfold USER_VA_LIMIT at hb
    have hea_lt : ea.toNat < 2 ^ 48 := by omega
    exact toNat_lt_2_48_of_and_alignMask_lt (s.readReg64 rt) c (by rw [hea_s]; exact hea_lt)
  have huntag : s.untagDataAddr (s.readReg64 rt) = s.readReg64 rt :=
    untagDataAddr_eq_of_lt_2_48 s hrt_lt
  have hstep_eq : execInstPure (.dcCvau rt) s = (s.dcCvauLine ea).advancePC := by
    change (let ea' := s.untagDataAddr (s.readReg64 rt) &&& s.cacheLine.alignMask
      if !s.mem.canRead ea' s.cacheLine.bytes then s.setStatus (.Exception "permission fault")
      else (s.dcCvauLine ea').advancePC) = _
    dsimp only
    rw [huntag, hc_eq, hea_s, hcr]
    rfl
  rw [hstep_eq]
  refine ⟨hrun, by simp [CpuState.advancePC, CpuState.dcCvauLine, hpc],
    fragCacheLine c ⊙ (fragRegs rb ⊙ fragRxStage .dcCleaned ea bs), fun bf hrel_bf => ?_,
    fun bf hmon => by
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none hmon
      change ExclMonOptRel _ ((none ⊙ (some (.excl ⟨none⟩) ⊙ none)) ⊙ bf.exclMon)
      rw [hbf]; trivial,
    fun _ hhw_bf => hhw_bf,
    by rw [ownFrag_op, ownFrag_op]⟩
  have hrel_bf' : MachineRelProp s ((fragRegs rb ⊙ fragRxStage stage ea bs) ⊙ (fragCacheLine c ⊙ bf)) := by
    have heq : (fragCacheLine c ⊙ (fragRegs rb ⊙ fragRxStage stage ea bs)) ⊙ bf =
        (fragRegs rb ⊙ fragRxStage stage ea bs) ⊙ (fragCacheLine c ⊙ bf) := by
      rw [← Iris.ORA.assoc, Iris.ORA.comm (x := fragCacheLine c),
          ← Iris.ORA.assoc, Iris.ORA.comm (x := bf)]
    exact heq ▸ hrel_bf
  have hpost := machineRelProp_icache_advance_rxStage (s' := (s.dcCvauLine ea).advancePC)
    (stPost := .dcCleaned) hlen hrel_bf' hrb
    rfl rfl rfl rfl
    (fun a => by
      dsimp only [CpuState.advancePC, CpuState.dcCvauLine]
      split
      · exact icache_rank_le_onDcCvau _
      · exact Nat.le_refl _)
    (fun a hidx _ => by
      have hlt : (a - ea).toNat < s.cacheLine.bytes := by rw [hc_eq]; omega
      simp only [CpuState.advancePC, CpuState.dcCvauLine, hlt, ↓reduceIte]
      exact icache_one_le_onDcCvau _)
  have heq : (fragCacheLine c ⊙ (fragRegs rb ⊙ fragRxStage .dcCleaned ea bs)) ⊙ bf =
      (fragRegs rb ⊙ fragRxStage .dcCleaned ea bs) ⊙ (fragCacheLine c ⊙ bf) := by
    rw [← Iris.ORA.assoc, Iris.ORA.comm (x := fragCacheLine c),
        ← Iris.ORA.assoc, Iris.ORA.comm (x := bf)]
  exact heq.symm ▸ hpost

/-- `DSB ISH`/`OSH`/`SY` (`crm ∈ {0xb, 0x3, 0xf}`, `op2 = 4`): orders completed `DC CVAU`
    operations across an arbitrary byte slice, advancing `fragRxStage .dcCleaned addr bs` to
    `fragRxStage .dsbAfterDc addr bs`. -/
theorem step_dsb_ish_dc_raw {pc : BitVec 64} {word : BitVec 32} {crm : BitVec 4}
    {rb : MachineRegs} {addr : BitVec 64} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 4#3))
    (hcrm : crm = 0xb#4 ∨ crm = 0x3#4 ∨ crm = 0xf#4)
    (hlen : bs.length ≤ 2 ^ 64) :
    RawStepAt4 word pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragRxStage .dcCleaned addr bs))
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragRxStage .dsbAfterDc addr bs)) := by
  refine rawStepAt4_of_frag halign hdec (by rw [ownFrag_op])
    (fun _ _ _ _ hf _ _ _ => Arm64.Process.arm64ExclMonReady_of_not_stx hf
      (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))
    (fun _ s hrun hpc _ hrel _ _ => ?_)
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hrel
  have hstep_eq : execInstPure (.barrier crm 4#3) s = s.dsbIcache.advancePC := by
    rcases hcrm with rfl | rfl | rfl <;> rfl
  rw [hstep_eq]
  refine ⟨hrun, by simp [CpuState.advancePC, CpuState.dsbIcache, hpc],
    fragRegs rb ⊙ fragRxStage .dsbAfterDc addr bs, fun bf hrel_bf => ?_,
    fun bf hmon => by
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none hmon
      change ExclMonOptRel _ ((some (.excl ⟨none⟩) ⊙ none) ⊙ bf.exclMon)
      rw [hbf]; trivial,
    fun _ hhw_bf => hhw_bf,
    by rw [ownFrag_op]⟩
  refine machineRelProp_icache_advance_rxStage hlen hrel_bf hrb
    rfl rfl rfl rfl
    (fun a => icache_rank_le_onDsb (s.icache a))
    (fun a _ hrank => icache_two_le_onDsb hrank)

/-- `IC IVAU, Xt`: invalidates the `c.bytes`-byte I-cache line `[ea, ea + c.bytes)`
    (`ea = rb.readReg64 rt &&& c.alignMask`) to Point of Unification, advancing
    `fragRxStage .dsbAfterDc ea bs` to `fragRxStage .icInvalidated ea bs`. -/
theorem step_ic_ivau_raw {pc : BitVec 64} {word : BitVec 32} {rt : Reg}
    {rb : MachineRegs} {c : AsmCore.CacheLineSize} {ea : BitVec 64} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.icIvau rt))
    (hea : rb.readReg64 rt &&& c.alignMask = ea)
    (hlen_cl : bs.length = c.bytes) :
    RawStepAt4 word pc
      iprop(ownFrag (fragCacheLine c) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragRxStage .dsbAfterDc ea bs))
      iprop(ownFrag (fragCacheLine c) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragRxStage .icInvalidated ea bs)) := by
  refine rawStepAt4_of_frag_va
    (b := fragCacheLine c ⊙ (fragRegs rb ⊙ fragRxStage .dsbAfterDc ea bs))
    halign hdec (by rw [ownFrag_op, ownFrag_op])
    (fun _ _ _ _ _ hf _ _ _ => Arm64.Process.arm64ExclMonReady_of_not_stx hf
      (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))
    (fun _ s hva hrun hpc _ hrel _ hhw => ?_)
  have hc_eq : s.cacheLine = c := by
    have hag : (fragCacheLine c ⊙ (fragRegs rb ⊙ fragRxStage .dsbAfterDc ea bs)).hwMon.cacheLine =
        some (Iris.toAgree ⟨c⟩) := rfl
    have heq := hhw.2.2.1 _ hag
    exact congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) heq)).symm
  have hpos : 0 < c.bytes := by cases c <;> decide
  have hle64 : c.bytes ≤ 2 ^ 64 := by cases c <;> decide
  have hlen : bs.length ≤ 2 ^ 64 := by omega
  have hrel_rest : MachineRelProp s (fragRegs rb ⊙ fragRxStage .dsbAfterDc ea bs) :=
    machineRelProp_mono hrel ⟨fragCacheLine c, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hrel_rest
  have hea_s : s.readReg64 rt &&& c.alignMask = ea := by
    rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hcr : s.mem.canRead ea c.bytes = true := by
    have hrel' : MachineRelProp s (fragRxStage .dsbAfterDc ea bs ⊙ fragRegs rb) := by
      rwa [Iris.ORA.comm]
    have hc := canRead_of_fragRxStage hlen hrel'
    rwa [hlen_cl] at hc
  have hrt_lt : (s.readReg64 rt).toNat < 2 ^ 48 := by
    have hb := va_bound_of_canRead hva hpos hle64 hcr
    unfold USER_VA_LIMIT at hb
    have hea_lt : ea.toNat < 2 ^ 48 := by omega
    exact toNat_lt_2_48_of_and_alignMask_lt (s.readReg64 rt) c (by rw [hea_s]; exact hea_lt)
  have huntag : s.untagDataAddr (s.readReg64 rt) = s.readReg64 rt :=
    untagDataAddr_eq_of_lt_2_48 s hrt_lt
  have hstep_eq : execInstPure (.icIvau rt) s = (s.icIvauLine ea).advancePC := by
    change (let ea' := s.untagDataAddr (s.readReg64 rt) &&& s.cacheLine.alignMask
      if !s.mem.canRead ea' s.cacheLine.bytes then s.setStatus (.Exception "permission fault")
      else (s.icIvauLine ea').advancePC) = _
    dsimp only
    rw [huntag, hc_eq, hea_s, hcr]
    rfl
  rw [hstep_eq]
  refine ⟨hrun, by simp [CpuState.advancePC, CpuState.icIvauLine, hpc],
    fragCacheLine c ⊙ (fragRegs rb ⊙ fragRxStage .icInvalidated ea bs), fun bf hrel_bf => ?_,
    fun bf hmon => by
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none hmon
      change ExclMonOptRel _ ((none ⊙ (some (.excl ⟨none⟩) ⊙ none)) ⊙ bf.exclMon)
      rw [hbf]; trivial,
    fun _ hhw_bf => hhw_bf,
    by rw [ownFrag_op, ownFrag_op]⟩
  have hrel_bf' : MachineRelProp s ((fragRegs rb ⊙ fragRxStage .dsbAfterDc ea bs) ⊙ (fragCacheLine c ⊙ bf)) := by
    have heq : (fragCacheLine c ⊙ (fragRegs rb ⊙ fragRxStage .dsbAfterDc ea bs)) ⊙ bf =
        (fragRegs rb ⊙ fragRxStage .dsbAfterDc ea bs) ⊙ (fragCacheLine c ⊙ bf) := by
      rw [← Iris.ORA.assoc, Iris.ORA.comm (x := fragCacheLine c),
          ← Iris.ORA.assoc, Iris.ORA.comm (x := bf)]
    exact heq ▸ hrel_bf
  have hpost := machineRelProp_icache_advance_rxStage (s' := (s.icIvauLine ea).advancePC)
    (stPost := .icInvalidated) hlen hrel_bf' hrb
    rfl rfl rfl rfl
    (fun a => by
      dsimp only [CpuState.advancePC, CpuState.icIvauLine]
      split
      · exact icache_rank_le_onIcIvau _
      · exact Nat.le_refl _)
    (fun a hidx hrank => by
      have hlt : (a - ea).toNat < s.cacheLine.bytes := by rw [hc_eq]; omega
      simp only [CpuState.advancePC, CpuState.icIvauLine, hlt, ↓reduceIte]
      exact icache_three_le_onIcIvau hrank)
  have heq : (fragCacheLine c ⊙ (fragRegs rb ⊙ fragRxStage .icInvalidated ea bs)) ⊙ bf =
      (fragRegs rb ⊙ fragRxStage .icInvalidated ea bs) ⊙ (fragCacheLine c ⊙ bf) := by
    rw [← Iris.ORA.assoc, Iris.ORA.comm (x := fragCacheLine c),
        ← Iris.ORA.assoc, Iris.ORA.comm (x := bf)]
  exact heq.symm ▸ hpost

/-- `DSB ISH`/`OSH`/`SY` (`crm ∈ {0xb, 0x3, 0xf}`, `op2 = 4`): orders completed `IC IVAU`
    operations across an arbitrary byte slice, advancing `fragRxStage .icInvalidated addr bs` to
    `fragRxStage .dsbAfterIc addr bs`. -/
theorem step_dsb_ish_ic_raw {pc : BitVec 64} {word : BitVec 32} {crm : BitVec 4}
    {rb : MachineRegs} {addr : BitVec 64} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 4#3))
    (hcrm : crm = 0xb#4 ∨ crm = 0x3#4 ∨ crm = 0xf#4)
    (hlen : bs.length ≤ 2 ^ 64) :
    RawStepAt4 word pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragRxStage .icInvalidated addr bs))
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragRxStage .dsbAfterIc addr bs)) := by
  refine rawStepAt4_of_frag halign hdec (by rw [ownFrag_op])
    (fun _ _ _ _ hf _ _ _ => Arm64.Process.arm64ExclMonReady_of_not_stx hf
      (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))
    (fun _ s hrun hpc _ hrel _ _ => ?_)
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hrel
  have hstep_eq : execInstPure (.barrier crm 4#3) s = s.dsbIcache.advancePC := by
    rcases hcrm with rfl | rfl | rfl <;> rfl
  rw [hstep_eq]
  refine ⟨hrun, by simp [CpuState.advancePC, CpuState.dsbIcache, hpc],
    fragRegs rb ⊙ fragRxStage .dsbAfterIc addr bs, fun bf hrel_bf => ?_,
    fun bf hmon => by
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none hmon
      change ExclMonOptRel _ ((some (.excl ⟨none⟩) ⊙ none) ⊙ bf.exclMon)
      rw [hbf]; trivial,
    fun _ hhw_bf => hhw_bf,
    by rw [ownFrag_op]⟩
  refine machineRelProp_icache_advance_rxStage hlen hrel_bf hrb
    rfl rfl rfl rfl
    (fun a => icache_rank_le_onDsb (s.icache a))
    (fun a _ hrank => icache_four_le_onDsb hrank)

/-- `ISB` (`op2 = 6`): flushes the instruction pipeline, synchronizing `fragRxStage .dsbAfterIc addr bs`
    into persistent executable `fragCodeAt addr bs`. -/
theorem step_isb_to_codeAt_raw {pc : BitVec 64} {word : BitVec 32} {crm : BitVec 4}
    {rb : MachineRegs} {addr : BitVec 64} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 6#3))
    (hlen : bs.length ≤ 2 ^ 64) :
    RawStepAt4 word pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragRxStage .dsbAfterIc addr bs))
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragCodeAt addr bs)) := by
  refine rawStepAt4_of_frag halign hdec (by rw [ownFrag_op])
    (fun _ _ _ _ hf _ _ _ => Arm64.Process.arm64ExclMonReady_of_not_stx hf
      (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))
    (fun _ s hrun hpc _ hrel _ _ => ?_)
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hrel
  have hstep_eq : execInstPure (.barrier crm 6#3) s = s.isbIcache.advancePC := rfl
  rw [hstep_eq]
  refine ⟨hrun, by simp [CpuState.advancePC, CpuState.isbIcache, hpc],
    fragRegs rb ⊙ fragCodeAt addr bs, fun bf hrel_bf => ?_,
    fun bf hmon => by
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none hmon
      change ExclMonOptRel _ ((some (.excl ⟨none⟩) ⊙ none) ⊙ bf.exclMon)
      rw [hbf]; trivial,
    fun _ hhw_bf => hhw_bf,
    by rw [ownFrag_op]⟩
  rw [machineRelProp_iff_linux] at hrel_bf ⊢
  rcases hrel_bf with ⟨hregs, htp, hexcl, hic, hlin⟩
  have hregs' : MachineRegs.ofState s.isbIcache.advancePC = rb := hrb
  have hrx_byte : ∀ (a : BitVec 64) (hidx : (a - addr).toNat < bs.length),
      s.mem.perm a = some Perm.rx ∧ s.mem.isLazyFree a = false ∧
      s.mem.read8 a = bs[(a - addr).toNat]'hidx ∧ 4 ≤ (s.icache a).rank := by
    intro a hidx
    have hpre_a : (fragRxStage .dsbAfterIc addr bs).rxStage a =
        some (Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)), MaxNat.mk 4) := by
      simp only [fragRxStage, fragRxStageCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]; rfl
    have hpre_tot : ∃ r, ((fragRegs rb ⊙ fragRxStage .dsbAfterIc addr bs) ⊙ bf).rxStage a = some r ∧
        (r.1 = Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)) ∨
          ∃ rbf : RxStageUR, r.1 = Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)) ⊙ rbf.1) ∧
        4 ≤ r.2.val := by
      cases hbf : bf.rxStage a with
      | none =>
        refine ⟨(Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)), MaxNat.mk 4), ?_, Or.inl rfl, Nat.le_refl 4⟩
        change ((none : Option RxStageUR) ⊙ (fragRxStage .dsbAfterIc addr bs).rxStage a) ⊙ bf.rxStage a = _
        rw [option_none_op, hpre_a, hbf]; rfl
      | some rbf =>
        refine ⟨(Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)), MaxNat.mk 4) ⊙ rbf, ?_,
          Or.inr ⟨rbf, rfl⟩, Nat.le_max_left 4 rbf.2.val⟩
        change ((none : Option RxStageUR) ⊙ (fragRxStage .dsbAfterIc addr bs).rxStage a) ⊙ bf.rxStage a = _
        rw [option_none_op, hpre_a, hbf]; rfl
    obtain ⟨r, hr_tot, hshape, hr4⟩ := hpre_tot
    obtain ⟨b, hag, hperm, hlf, hrd, hrank⟩ := hic.2 a r hr_tot
    have hb_eq : bs[(a - addr).toNat]'hidx = b := by
      have htag : Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)) = Iris.toAgree ⟨b⟩ := by
        rcases hshape with h1 | ⟨rbf, h1⟩
        · rw [← h1]; exact hag
        · rw [h1] at hag; exact agree_eq_of_op_eq_toAgree hag
      exact congrArg DiscreteVal.val (Iris.toAgree.inj (n := 0) (Iris.OFE.Dist.of_eq htag))
    exact ⟨hperm, hlf, hrd.trans hb_eq.symm, Nat.le_trans hr4 hrank⟩
  refine ⟨?_, htp, hexcl, ?_, ?_⟩
  · change ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs ⊙ bf.regs) at hregs
    obtain ⟨hbf_none, _⟩ := exclOptRel_op_some_frame_none hregs
    change ExclOptRel (fun r => MachineRegs.ofState s.isbIcache.advancePC = r) ((fragRegs rb).regs ⊙ bf.regs)
    rw [hbf_none]; exact hregs'
  · refine ⟨fun a ag hag => ?_, fun a r hr => ?_⟩
    · change ((none : Option CodeCellUR) ⊙ (fragCodeAt addr bs).codeMem a) ⊙ bf.codeMem a = some ag at hag
      by_cases hidx : (a - addr).toNat < bs.length
      · exact icache_five_le_onIsb (hrx_byte a hidx).2.2.2
      · have hc0 : (fragCodeAt addr bs).codeMem a = none := by
          simp only [fragCodeAt, hlen, hidx, ↓reduceIte, ↓reduceDIte]
        rw [option_none_op, hc0] at hag
        have hpre : ((fragRegs rb ⊙ fragRxStage .dsbAfterIc addr bs) ⊙ bf).codeMem a = some ag := by
          change ((none : Option CodeCellUR) ⊙ (none : Option CodeCellUR)) ⊙ bf.codeMem a = some ag
          rw [show (none : Option CodeCellUR) ⊙ none = none from rfl]; exact hag
        exact Nat.le_trans (hic.1 a ag hpre) (icache_rank_le_onIsb _)
    · have hbf_r : bf.rxStage a = some r := by
        change ((none : Option RxStageUR) ⊙ (none : Option RxStageUR)) ⊙ bf.rxStage a = some r at hr
        rw [show (none : Option RxStageUR) ⊙ none = none from rfl, option_none_op] at hr
        exact hr
      have hpre_r : ∃ r0, ((fragRegs rb ⊙ fragRxStage .dsbAfterIc addr bs) ⊙ bf).rxStage a = some r0 ∧
          (r0 = r ∨ ∃ rp : RxStageUR, r0 = rp ⊙ r) := by
        cases hp : (fragRxStage .dsbAfterIc addr bs).rxStage a with
        | none =>
          refine ⟨r, ?_, Or.inl rfl⟩
          change ((none : Option RxStageUR) ⊙ (fragRxStage .dsbAfterIc addr bs).rxStage a) ⊙ bf.rxStage a = some r
          rw [option_none_op, hp, hbf_r]; rfl
        | some rp =>
          refine ⟨rp ⊙ r, ?_, Or.inr ⟨rp, rfl⟩⟩
          change ((none : Option RxStageUR) ⊙ (fragRxStage .dsbAfterIc addr bs).rxStage a) ⊙ bf.rxStage a = some (rp ⊙ r)
          rw [option_none_op, hp, hbf_r]; rfl
      obtain ⟨r0, hr0, hshape⟩ := hpre_r
      obtain ⟨b, hag0, hperm, hlf, hrd, hrank0⟩ := hic.2 a r0 hr0
      rcases hshape with rfl | ⟨rp, rfl⟩
      · exact ⟨b, hag0, hperm, hlf, hrd, Nat.le_trans hrank0 (icache_rank_le_onIsb _)⟩
      · have hag_r : r.1 = Iris.toAgree ⟨b⟩ := by
          have hcomm : r.1 ⊙ rp.1 = Iris.toAgree ⟨b⟩ := Iris.ORA.comm.trans hag0
          exact agree_eq_of_op_eq_toAgree hcomm
        exact ⟨b, hag_r, hperm, hlf, hrd,
          Nat.le_trans (Nat.le_trans (Nat.le_max_right rp.2.val r.2.val) hrank0) (icache_rank_le_onIsb _)⟩
  · rcases hlin with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    refine ⟨h1, fun a ag hag => ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    change ((none : Option CodeCellUR) ⊙ (fragCodeAt addr bs).codeMem a) ⊙ bf.codeMem a = some ag at hag
    rw [option_none_op] at hag
    by_cases hidx : (a - addr).toNat < bs.length
    · obtain ⟨hperm, hlf, hrd, _⟩ := hrx_byte a hidx
      have hca : (fragCodeAt addr bs).codeMem a =
          some (Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx))) := by
        simp only [fragCodeAt, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hca] at hag
      cases hbf : bf.codeMem a with
      | none =>
        rw [hbf] at hag
        exact ⟨bs[(a - addr).toNat]'hidx, (Option.some.inj hag).symm, hperm, hlf, hrd⟩
      | some agbf =>
        rw [hbf] at hag
        have hbf_tot : (toLinux ((fragRegs rb ⊙ fragRxStage .dsbAfterIc addr bs) ⊙ bf)).codeMem a = some agbf := by
          change ((none : Option CodeCellUR) ⊙ (none : Option CodeCellUR)) ⊙ bf.codeMem a = some agbf
          rw [show (none : Option CodeCellUR) ⊙ none = none from rfl, hbf]; rfl
        obtain ⟨b2, hag2, _, _, hrd2⟩ := h2 a agbf hbf_tot
        have hb2 : b2 = bs[(a - addr).toNat]'hidx := hrd2.symm.trans hrd
        subst hb2; subst hag2
        have hag_eq : ag = Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)) := by
          have h1 := Option.some.inj hag
          rw [← h1]; exact Iris.Agree.idemp
        exact ⟨bs[(a - addr).toNat]'hidx, hag_eq, hperm, hlf, hrd⟩
    · have hca : (fragCodeAt addr bs).codeMem a = none := by
        simp only [fragCodeAt, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hca] at hag
      have hbf_tot : (toLinux ((fragRegs rb ⊙ fragRxStage .dsbAfterIc addr bs) ⊙ bf)).codeMem a = some ag := by
        change ((none : Option CodeCellUR) ⊙ (none : Option CodeCellUR)) ⊙ bf.codeMem a = some ag
        rw [show (none : Option CodeCellUR) ⊙ none = none from rfl]; exact hag
      exact h2 a ag hbf_tot

/-- Standalone `DSB ISH`/`OSH`/`SY` (`crm ∈ {0xb, 0x3, 0xf}`, `op2 = 4`) no-op step preserving
    all framed resources. -/
theorem step_dsb_ish_noop_raw {pc : BitVec 64} {word : BitVec 32} {crm : BitVec 4}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 4#3))
    (hcrm : crm = 0xb#4 ∨ crm = 0x3#4 ∨ crm = 0xf#4) :
    RawStepAt4 word pc (ownFrag (fragRegs rb)) (ownFrag (fragRegs rb)) := by
  refine rawStepAt4_of_frag halign hdec .rfl
    (fun _ _ _ _ hf _ _ _ => Arm64.Process.arm64ExclMonReady_of_not_stx hf
      (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))
    (fun _ s hrun hpc _ hrel _ _ => ?_)
  have hrb : MachineRegs.ofState s = rb := hrel.1
  have hstep_eq : execInstPure (.barrier crm 4#3) s = s.dsbIcache.advancePC := by
    rcases hcrm with rfl | rfl | rfl <;> rfl
  rw [hstep_eq]
  refine ⟨hrun, by simp [CpuState.advancePC, CpuState.dsbIcache, hpc], fragRegs rb, fun bf hrel_bf => ?_,
    fun bf hmon => by
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none hmon
      change ExclMonOptRel _ (some (.excl ⟨none⟩) ⊙ bf.exclMon)
      rw [hbf]; trivial,
    fun _ hhw_bf => hhw_bf,
    .rfl⟩
  exact machineRelPropCore_update_regs arm64LinuxCpuView (s := s) hrb
    rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel_bf rfl rfl
    (fun a => icache_rank_le_onDsb (s.icache a))

/-- Standalone `ISB` (`op2 = 6`) no-op step preserving all framed resources. -/
theorem step_isb_noop_raw {pc : BitVec 64} {word : BitVec 32} {crm : BitVec 4}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 6#3)) :
    RawStepAt4 word pc (ownFrag (fragRegs rb)) (ownFrag (fragRegs rb)) := by
  refine rawStepAt4_of_frag halign hdec .rfl
    (fun _ _ _ _ hf _ _ _ => Arm64.Process.arm64ExclMonReady_of_not_stx hf
      (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))
    (fun _ s hrun hpc _ hrel _ _ => ?_)
  have hrb : MachineRegs.ofState s = rb := hrel.1
  have hstep_eq : execInstPure (.barrier crm 6#3) s = s.isbIcache.advancePC := rfl
  rw [hstep_eq]
  refine ⟨hrun, by simp [CpuState.advancePC, CpuState.isbIcache, hpc], fragRegs rb, fun bf hrel_bf => ?_,
    fun bf hmon => by
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none hmon
      change ExclMonOptRel _ (some (.excl ⟨none⟩) ⊙ bf.exclMon)
      rw [hbf]; trivial,
    fun _ hhw_bf => hhw_bf,
    .rfl⟩
  exact machineRelPropCore_update_regs arm64LinuxCpuView (s := s) hrb
    rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel_bf rfl rfl
    (fun a => icache_rank_le_onIsb (s.icache a))

end AtomSep
