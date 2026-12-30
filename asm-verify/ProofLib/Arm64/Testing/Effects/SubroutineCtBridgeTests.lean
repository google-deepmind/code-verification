/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Specs.Dsl.Ct
import ProofLib.Arm64.Effects.SubroutineCt
import ProofLib.Arm64.Process.FastElf
import ProofLib.Arm64.Sep.Tactics

/-!
# End-to-End `ProofLib.Effects` → `Specs.Dsl.Ct` Bridge Tests

Verifies the 0-TCB adequacy bridge `ProofLib.Effects.SubroutineCt` end-to-end strictly through
`ProofLib.Effects` (`ReachesEff` / `ReachesEffAt` / `FnSpecEffAt`, never manual `Step` unrolling):
1. `.armFeatDit .callerEnabled`: `ADD X0, X0, X1; RET` via both `computesCt_of_reachesEff_dit`
   and `subroutine_ct_with_of_fnSpecEffAt_dit`.
2. `.armFeatDit .selfEnabled`: `MSR DIT, #1; ADD X0, X0, X1; RET` via `step_msr_dit_ct` +
   `step_pure_ct` + `step_ret_ct` + `computesCt_of_reachesEff_dit`.
3. `.armFeatDitPlusFmov .callerEnabled`: `FMOV D0, X1; FMOV X0, D0; RET` via
   `step_bitwise_fmov_ct` + `step_ret_ct` + `computesCt_of_reachesEff_fmov`.
4. `.classicCt`: `MRS X2, NZCV; MSR NZCV, X2; ADD X0, X0, X1; RET` via `step_mrs_nzcv_ct` +
   `step_msr_nzcv_ct` + `step_pure_anyDit_ct` + `step_ret_anyDit_ct` +
   `computesCt_of_reachesEff_classicCt`.
5. `EnvModel.linuxAlloc` + `TotalOnSecrets` via `patchRwBytesOnly` / `totalOnSecrets_of_patchRw`:
   memory-buffer secret XOR executing a real `SVC #0` (`SYS_mmap` with `len = 0` returning
   `-EINVAL`, folded into the output alongside the secret load) stepped via
   `step_mem_read_ct_spend`, `step_sys_mmap_zero_einval_ct`, `step_pure_ct`, and `step_ret_ct`.
6. `ElfLib.computesCt`, `ElfLib.rustComputesCt`, and `ElfLib.uniqueSubroutineCt` +
   `entryInRx_of_fastHasRxSegment` on a minimal synthetic static ELF64 binary with both a C symbol
   and a Rust v0 symbol.
7. Boundary / negative sanity checks for `patchRwBytesOnly` (`LinuxVmPub` preservation and
   immutability of `Perm.rx` / unmapped cells), `exists_validMmapAddr_avoiding_ranges`, and
   `fastHasRxSegment` failure on out-of-bounds ranges.
-/

set_option autoImplicit false

namespace ProofLib.Testing.Effects.SubroutineCtBridgeTests

open Arm64 Arm64.Process AtomSep AtomSep.Effects AtomSep.DslBridge AtomSep.Process Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. Shared Test Helpers (`CodeBytesLoaded`, `regPairEnc`, `codeAt` Splitting) -/

private def testCodeBase : BitVec 64 := 0x1000#64

private def mkRxCodeMem (base : BitVec 64) (bs : List (BitVec 8)) : Memory :=
  ⟨fun a =>
    if h : (a - base).toNat < bs.length then
      some (some (Perm.rx, {}), bs[(a - base).toNat]'h)
    else none⟩

private theorem mkRxCodeMem_loaded (base : BitVec 64) (bs : List (BitVec 8))
    (hbound : base.toNat + bs.length ≤ 2 ^ 64) :
    CodeBytesLoaded base bs (mkRxCodeMem base bs) := by
  intro i hi
  have hsub : ((base + BitVec.ofNat 64 i) - base).toNat = i := by
    rw [BitVec.add_comm base (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt : ((base + BitVec.ofNat 64 i) - base).toNat < bs.length := by omega
  have hc : (mkRxCodeMem base bs).cells (base + BitVec.ofNat 64 i) =
      some (some (Perm.rx, {}), bs[i]'hi) := by
    simp only [mkRxCodeMem, hlt, ↓reduceDIte]
    congr 2
    simp [hsub]
  exact ⟨by simp [Mem.perm, hc], by simp [Mem.isLazyFree, hc], by simp [Mem.read8, hc]⟩

private theorem mkRxCodeMem_userVa (base : BitVec 64) (bs : List (BitVec 8))
    (hva : base.toNat + bs.length ≤ USER_VA_LIMIT) :
    Specs.Dsl.UserVaMapped (mkRxCodeMem base bs) := by
  intro a hmap
  by_cases hlt : (a - base).toNat < bs.length
  · have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    have ha := a.isLt
    have hb := base.isLt
    rw [BitVec.toNat_sub] at hlt
    omega
  · simp only [Mem.perm, mkRxCodeMem, hlt, ↓reduceDIte] at hmap
    cases hmap

private theorem codeBytesLoaded_frozen {base : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    (hcode : CodeBytesLoaded base bs m) :
    ∀ a, addrRangeDom base bs.length a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
  intro a ha
  simp only [addrRangeDom, decide_eq_true_eq] at ha
  have heq : base + BitVec.ofNat 64 (a - base).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hc := hcode (a - base).toNat ha
  rw [heq] at hc
  exact ⟨Or.inl hc.1, hc.2.1⟩

private theorem codeBytesLoaded_to_codeAt {base : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    (hbound : bs.length ≤ 2 ^ 64) (hcode : CodeBytesLoaded base bs m) :
    memPool m (addrRangeDom base bs.length) ⊢ |==> codeAt base bs := by
  rw [memPool_range_rx m base bs hbound hcode]
  exact Entails.trans (sepConj_elim_left _ _) (bupd_intro _)

private theorem codeBytesLoaded_isRxWord {base : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    {off : Nat} (hcode : CodeBytesLoaded base bs m) (hoff : off + 4 ≤ bs.length) :
    isRxWord m (base + BitVec.ofNat 64 off) = true := by
  have hat : ∀ j, j < 4 → m.perm ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) = some Perm.rx := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hcode (off + j) (by omega)).1
  have h0 := hat 0 (by omega)
  have h1 := hat 1 (by omega)
  have h2 := hat 2 (by omega)
  have h3 := hat 3 (by omega)
  have ha0 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 0 = base + BitVec.ofNat 64 off := by bv_omega
  have ha1 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 1 = (base + BitVec.ofNat 64 off) + 1#64 := rfl
  have ha2 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 2 = (base + BitVec.ofNat 64 off) + 1#64 + 1#64 := by
    bv_omega
  have ha3 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 3 =
      (base + BitVec.ofNat 64 off) + 1#64 + 1#64 + 1#64 := by
    bv_omega
  rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
  simp [isRxWord, Mem.allPerm, h0, h1, h2, h3]

private theorem codeBytesLoaded_fetchWord {base : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    {off : Nat} {w : BitVec 32}
    (hcode : CodeBytesLoaded base bs m) (hoff : off + 4 ≤ bs.length)
    (halign : (base + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hbytes : (bs.drop off).take 4 = leBytes32 w) :
    fetchMemStatic m (base + BitVec.ofNat 64 off) = Arm64.decode w := by
  have hat : ∀ j (hj : j < 4),
      m.perm ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) = some Perm.rx ∧
      m.read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) = (leBytes32 w)[j]'(by simp [leBytes32]; omega) := by
    intro j hj
    have h1 := hcode (off + j) (by omega)
    have hadd : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]
    refine ⟨h1.1, ?_⟩
    rw [h1.2.2]
    have hget : ((bs.drop off).take 4)[j]'(by simp; omega) = bs[off + j]'(by omega) := by
      simp [List.getElem_take, List.getElem_drop]
    rw [← hget]
    exact congrArg (fun l => l.getD j 0#8) hbytes |> fun heq => by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < ((bs.drop off).take 4).length by simp; omega),
        List.getElem?_eq_getElem (show j < (leBytes32 w).length by simp [leBytes32]; omega)] using heq
  have hce : m.canExec (base + BitVec.ofNat 64 off) 4 = true := by
    have h0 := (hat 0 (by omega)).1
    have h1 := (hat 1 (by omega)).1
    have h2 := (hat 2 (by omega)).1
    have h3 := (hat 3 (by omega)).1
    have ha0 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 0 = base + BitVec.ofNat 64 off := by bv_omega
    have ha1 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 1 = (base + BitVec.ofNat 64 off) + 1#64 := rfl
    have ha2 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 2 = (base + BitVec.ofNat 64 off) + 1#64 + 1#64 := by
      bv_omega
    have ha3 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 3 =
        (base + BitVec.ofNat 64 off) + 1#64 + 1#64 + 1#64 := by
      bv_omega
    rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
    simp [Mem.canExec, Mem.allPerm, h0, h1, h2, h3, Perm.rx]
  have hr32 : m.read32 (base + BitVec.ofNat 64 off) = w := by
    unfold Mem.read32
    have ha0 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 0 = (base + BitVec.ofNat 64 off) + 0#64 := rfl
    have ha1 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 1 = (base + BitVec.ofNat 64 off) + 1#64 := rfl
    have ha2 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 2 = (base + BitVec.ofNat 64 off) + 2#64 := rfl
    have ha3 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 3 = (base + BitVec.ofNat 64 off) + 3#64 := rfl
    have r0 := (hat 0 (by omega)).2; rw [ha0] at r0
    have r1 := (hat 1 (by omega)).2; rw [ha1] at r1
    have r2 := (hat 2 (by omega)).2; rw [ha2] at r2
    have r3 := (hat 3 (by omega)).2; rw [ha3] at r3
    rw [r0, r1, r2, r3]
    have hround := word32OfBytesLE_leBytes32 w
    simpa [AsmCore.word32OfBytesLE, leBytes32] using hround
  unfold fetchMemStatic CpuProgram.fetchMem
  simp only [halign, hce, hr32]; rfl

private theorem codeAt_append_words2 {base : BitVec 64} (w0 w1 : BitVec 32) :
    codeAt base (leBytes32 w0 ++ leBytes32 w1) =
      (codeAt base (leBytes32 w0) ∗ codeAt (base + 4#64) (leBytes32 w1)) :=
  codeAt_append (by simp [leBytes32])

private theorem codeAt_append_words3 {base : BitVec 64} (w0 w1 w2 : BitVec 32) :
    codeAt base (leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2) =
      (codeAt base (leBytes32 w0) ∗ codeAt (base + 4#64) (leBytes32 w1) ∗
        codeAt (base + 8#64) (leBytes32 w2)) := by
  rw [codeAt_append (by simp [leBytes32]), codeAt_append (by simp [leBytes32])]
  simp only [List.length_append, leBytes32, List.length_cons, List.length_nil]
  sep_perm

private theorem codeAt_append_words4 {base : BitVec 64} (w0 w1 w2 w3 : BitVec 32) :
    codeAt base (leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 ++ leBytes32 w3) =
      (codeAt base (leBytes32 w0) ∗ codeAt (base + 4#64) (leBytes32 w1) ∗
        codeAt (base + 8#64) (leBytes32 w2) ∗ codeAt (base + 12#64) (leBytes32 w3)) := by
  rw [codeAt_append (by simp [leBytes32]), codeAt_append (by simp [leBytes32]),
    codeAt_append (by simp [leBytes32])]
  simp only [List.length_append, leBytes32, List.length_cons, List.length_nil]
  sep_perm

private def codeWords : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws => leBytes32 w ++ codeWords ws

private theorem codeAt_codeWords_cons {base : BitVec 64} {w : BitVec 32} {ws : List (BitVec 32)}
    (hbound : 4 + (codeWords ws).length ≤ 2 ^ 64) :
    codeAt base (codeWords (w :: ws)) =
      (codeAt base (leBytes32 w) ∗ codeAt (base + 4#64) (codeWords ws)) :=
  codeAt_append (by simpa [leBytes32] using hbound)

private theorem step_movz_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rd : Reg} {imm16 : BitVec 16}
    {rb : MachineRegs} {dq : Dfrac} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.moveWide .W64 .MOVZ rd imm16 0)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true) ∗
        regsOwn (rb.writeReg64 rd (imm16.zeroExtend 64))) := by
  have heval : evalPureInstr? pc (.moveWide .W64 .MOVZ rd imm16 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (imm16.zeroExtend 64)) := by
    change some (evalMoveWidePure pc .W64 .MOVZ rd imm16 0 rb) = _
    simp only [evalMoveWidePure, BitVec.shiftLeft_zero, MachineRegs.writeReg]
  exact step_pure_ct halign hdec heval rfl (execInstPure_dit_of_isPureAluBranch rfl)

private theorem dslHeap_empty_matches (m : Memory) : Specs.Dsl.Heap.empty.Matches m :=
  ⟨(fun _ _ h => nomatch h),
   ⟨⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ => ⟨0, fun _ _ => rfl⟩,
    fun _ _ _ _ h _ => nomatch h⟩⟩

private theorem dslHeap_union_empty (h : Specs.Dsl.Heap) :
    h.union Specs.Dsl.Heap.empty = h := by
  cases h with | mk phys auth frag =>
  simp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.empty]
  congr 1
  · funext a; cases phys a <;> rfl
  · funext γ; cases auth γ <;> rfl
  · funext γ k; cases frag γ k <;> rfl

private theorem dslHeap_ghostValid_of_empty {h : Specs.Dsl.Heap}
    (ha : h.auth = fun _ => none) (hf : h.frag = fun _ _ => none) :
    h.GhostValid :=
  ⟨⟨0, fun _ _ => ⟨congrFun ha _, fun k => congrFun (congrFun hf _) k⟩⟩,
   fun _ => ⟨0, fun k _ => congrFun (congrFun hf _) k⟩,
   fun γ _ _ _ h1 _ => by rw [congrFun ha γ] at h1; cases h1⟩

private def regPairEnc : FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout := fun _ _ _ => True
  pre  := fun _ p s s0 =>
    Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = p ∧ s0.readReg64 .x1 = s)
  post := fun _ _ _ out _ sf =>
    Specs.Dsl.SepProp.pure (sf.readReg64 .x0 = out)

private theorem regPairEnc_total {model : LeakageModel} {code : List (BitVec 8)}
    (hva : testCodeBase.toNat + code.length ≤ USER_VA_LIMIT) :
    regPairEnc.TotalOnSecrets model .noSyscalls (CodeBytesLoaded testCodeBase code) testCodeBase := by
  refine totalOnSecrets_of_patchRw
    (hpub_vm := fun _ _ _ => rfl)
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_codeBytesLoaded hc)
    (mkLayout := fun _ => (0x2000#64, ()))
    (hlayout_ok := fun _ => ⟨by decide, trivial⟩)
    (baseMem := fun _ _ _ => mkRxCodeMem testCodeBase code)
    (baseOs := fun _ _ _ => {})
    (baseTpidr := fun _ _ _ => 0#64)
    (mkRegs := fun cenv _ p s => ((RegFile.empty.write 30#5 cenv.lr).write 0#5 p).write 1#5 s)
    (mkVRegs := fun _ _ _ _ => VRegFile.empty)
    (mkPatches := fun _ _ _ => [])
    (hbase_wf := fun _ _ _ _ _ =>
      ⟨mkRxCodeMem_userVa testCodeBase code hva, rfl, rfl, rfl, rfl, rfl,
        mkRxCodeMem_loaded testCodeBase code (by
          have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl; omega)⟩)
    (hmkRegs_lr := fun _ _ _ _ => by simp [RegFile.read, RegFile.write])
    (hbase_pre := fun _ _ p _ _ _ _ s _ _ _ => by
      refine ⟨Specs.Dsl.emp, Specs.Dsl.Heap.empty,
        ⟨Specs.Dsl.Heap.empty, Specs.Dsl.Heap.empty, ?_, rfl, ?_, rfl⟩,
        dslHeap_empty_matches _⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
          fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩
      · exact ⟨rfl, by simp [CpuState.readReg64, RegFile.read, RegFile.write],
          by simp [CpuState.readReg64, RegFile.read, RegFile.write]⟩)
    (hfiber := fun cenv _ p _ R₁ s0₁ s₂ _ _ hsat₁ => by
      rcases hsat₁ with ⟨h_tot, ⟨h_pre, h_fr, hd, rfl, hpre₁, hfr₁⟩, hm₁⟩
      rcases hpre₁ with ⟨rfl, _, _⟩
      refine ⟨R₁, h_fr,
        ⟨Specs.Dsl.Heap.empty, h_fr, hd, ?_, ?_, hfr₁⟩, ?_⟩
      · cases h_fr; rfl
      · exact ⟨rfl, by simp [CpuState.readReg64, RegFile.read, RegFile.write],
          by simp [CpuState.readReg64, RegFile.read, RegFile.write]⟩
      · have hfr_m : h_fr.Matches s0₁.mem := by
          have : Specs.Dsl.Heap.empty.union h_fr = h_fr := by cases h_fr; rfl
          rwa [this] at hm₁
        exact hfr_m)

private theorem calleeSaved_write_x0 (rb : MachineRegs) (v : BitVec 64) :
    AtomSep.CalleeSavedPreserved rb (rb.writeReg64 .x0 v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Test 1: `.armFeatDit .callerEnabled` (`ADD X0, X0, X1; RET`) via `ReachesEff` & `FnSpecEffAt` -/

private def wordAddX0X0X1 : BitVec 32 := 0x8b010000#32
private def wordRet       : BitVec 32 := 0xd65f03c0#32
private def addRetBytes   : List (BitVec 8) := leBytes32 wordAddX0X0X1 ++ leBytes32 wordRet

private theorem addRet_reachesEff {base : BitVec 64} (halign : base.toNat % 4 = 0)
    (rb : MachineRegs) (dq : Dfrac) (ct0 : List Effect) :
    ReachesEff (fun _ _ => False) base
      (codeAt base addRetBytes ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc base, .pc (base + 4#64)]) ∗ ditOwn dq true) ∗
        regsOwn (rb.writeReg64 .x0 (rb.x0 + rb.x1))) := by
  have halign4 : (base + 4#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hdec0 : Arm64.decode wordAddX0X0X1 =
      some (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) := by decide
  have hdec1 : Arm64.decode wordRet = some (.ret .lr) := by decide
  have heval0 : evalPureInstr? base (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) rb =
      some (base + 4#64, rb.writeReg64 .x0 (rb.x0 + rb.x1)) := by
    change some (evalAddSubShiftPure base .W64 .ADD .x0 .x0 .x1 .LSL 0 rb) = _
    simp only [evalAddSubShiftPure, evalAddSubNoCarry, applyOptPState,
      shiftVal, shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
      Nat.zero_mod, BitVec.shiftLeft_zero]
    rfl
  have hs0 := step_pure_ct (onExit := fun _ _ => False) (dq := dq) (ct0 := ct0)
    halign hdec0 heval0 (by decide) (execInstPure_dit_of_isPureAluBranch (by decide))
  have hs1 := step_ret_ct (onExit := fun _ _ => False) (dq := dq)
    (ct0 := ct0 ++ [.pc base]) (rb := rb.writeReg64 .x0 (rb.x0 + rb.x1)) halign4 hdec1
  have hret_pc : (rb.writeReg64 .x0 (rb.x0 + rb.x1)).readReg64 .lr = rb.x30 := rfl
  rw [hret_pc, List.append_assoc] at hs1
  have hbind := (hs0.frame (codeAt (base + 4#64) (leBytes32 wordRet))).bind
    (hs1.conseq (by sep_perm) (Entails.refl _))
  refine ReachesEff.conseq ?_ hbind (fun _ => Entails.refl _)
  rw [addRetBytes, codeAt_append_words2]
  sep_perm

/-- Positive test 1a: `ADD X0, X0, X1; RET` satisfies `ComputesCT (.armFeatDit .callerEnabled) .noSyscalls`
    via `ProofLib.Effects` (`ReachesEff` + `computesCt_of_reachesEff_dit`). -/
theorem test_addRet_computesCt_dit_callerEnabled :
    ComputesCT (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded testCodeBase addRetBytes) testCodeBase
      (fun p s => p + s) regPairEnc := by
  refine computesCt_of_reachesEff_dit .callerEnabled .noSyscalls
    (pureMemEnvRefines_ofProgram Program.noSyscalls) .sysvPreserveTpidr
    (CodeBytesLoaded testCodeBase addRetBytes) testCodeBase (fun p s => p + s) regPairEnc
    (frozenDom := addrRangeDom testCodeBase addRetBytes.length)
    (ctx := codeAt testCodeBase addRetBytes)
    (regPairEnc_total (by decide)) (fun _ h => h)
    (fun _ hc => codeBytesLoaded_frozen hc)
    (fun _ hc => codeBytesLoaded_to_codeAt (by decide) hc) ?_
  intro _ _ _ _ _ p _
  refine ⟨[.pc testCodeBase, .pc (testCodeBase + 4#64)], true, (fun _ => rfl), (fun h _ => by cases h),
    (fun _ e he => by simp at he; rcases he with rfl | rfl <;> rfl), ?_⟩
  intro s s0 h_pre hentry _ hpre_dsl _
  rcases hpre_dsl with ⟨rfl, hx0, hx1⟩
  have hcode := hentry.2.2.2.2.1
  have hdit : s0.dit = true := hentry.2.2.1.1
  have hrx0 : isRxWord s0.mem testCodeBase = true := by
    simpa using codeBytesLoaded_isRxWord (off := 0) hcode (by decide)
  have hrx4 : isRxWord s0.mem (testCodeBase + 4#64) = true := by
    simpa using codeBytesLoaded_isRxWord (off := 4) hcode (by decide)
  have hf0 : fetchMemStatic s0.mem testCodeBase = some (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) := by
    simpa using (codeBytesLoaded_fetchWord (off := 0) (w := wordAddX0X0X1) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf4 : fetchMemStatic s0.mem (testCodeBase + 4#64) = some (.ret .lr) := by
    simpa using (codeBytesLoaded_fetchWord (off := 4) (w := wordRet) hcode (by decide) (by decide) (by decide)).trans (by decide)
  refine ⟨.discarded, Or.inr rfl, ?_, AtomSep.emp, fun _ rb' => ⌜rb'.x0 = p + s⌝,
    fun _ _ => inferInstance, by simpa using GroundHoldsExactBupd.emp, ?_, ?_⟩
  · intro pc0 hpc0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc0
    rcases hpc0 with h | h <;> (injection h with h; subst h)
    · exact ⟨hrx0, fun inst hf => by rw [hf0] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
    · exact ⟨hrx4, fun inst hf => by rw [hf4] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
  · rw [hdit]
    have hstep := addRet_reachesEff (base := testCodeBase) (by decide) (MachineRegs.ofState s0) .discarded []
    have hfr := ReachesEff.frame (syscallTraceIgnored ∗ memCreditsUnbounded) hstep
    refine ReachesEff.conseq ?_ hfr (fun pc' => ?_)
    · unfold ctUnboundedCtx; rw [emp_sepConj]; sep_perm
    · refine Entails.trans ?_ (sepExists_intro _ ((MachineRegs.ofState s0).writeReg64 .x0 ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1)))
      have hcs := calleeSaved_write_x0 (MachineRegs.ofState s0) ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1)
      have hres : ((MachineRegs.ofState s0).writeReg64 .x0 ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1)).x0 = p + s := by
        change (MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1 = p + s
        rw [show (MachineRegs.ofState s0).x0 = s0.readReg64 .x0 from rfl,
          show (MachineRegs.ofState s0).x1 = s0.readReg64 .x1 from rfl, hx0, hx1]
      rw [List.nil_append, sepConj_assoc]
      refine pure_sepConj_elim_left fun hpc' => ?_
      refine pure_sepConj_intro_left ⟨hpc', hcs, fun h => nomatch h⟩ ?_
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (pure_sepConj_intro_left hres (Entails.refl _)))
      unfold ctUnboundedCtx; sep_perm
  · intro sf h_post _ _ _ _ _ _ hpost_at
    have hres := GroundHoldsAt.pure_elim hpost_at
    exact ⟨Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
      ⟨rfl, hres⟩⟩

/-- Positive test 1b: the exact same kernel bridged through `FnSpecEffAt` + `CallSpec.withCt` +
    `subroutine_ct_with_of_fnSpecEffAt_dit`. -/
theorem test_addRet_subroutineCt_via_fnSpecEffAt :
    subroutine_ct (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded testCodeBase addRetBytes) testCodeBase
      regPairEnc.validLayout (regPairEnc.toSpec (fun p s => p + s)) := by
  let sig : AtomSep.ABI.V2.CallSig := AtomSep.ABI.V2.CallSig.c 2 1 0 .sysv
  refine subroutine_ct_with_of_fnSpecEffAt_dit .noSyscalls
    (pureMemEnvRefines_ofProgram Program.noSyscalls) .sysvPreserveTpidr
    (CodeBytesLoaded testCodeBase addRetBytes) testCodeBase regPairEnc.validLayout
    (regPairEnc.toSpec (fun p s => p + s))
    (frozenDom := addrRangeDom testCodeBase addRetBytes.length)
    (ctx := codeAt testCodeBase addRetBytes)
    (fun _ hc => codeBytesLoaded_frozen hc)
    (fun _ hc => codeBytesLoaded_to_codeAt (by decide) hc) ?_
  intro _ _ _ _ _ p _
  refine ⟨[.pc testCodeBase, .pc (testCodeBase + 4#64)],
    (fun _ e he => by simp at he; rcases he with rfl | rfl <;> rfl), ?_⟩
  intro s s0 h_pre hentry _ hpre_dsl _
  rcases hpre_dsl with ⟨rfl, hx0, hx1⟩
  have hcode := hentry.2.2.2.2.1
  have hrx0 : isRxWord s0.mem testCodeBase = true := by
    simpa using codeBytesLoaded_isRxWord (off := 0) hcode (by decide)
  have hrx4 : isRxWord s0.mem (testCodeBase + 4#64) = true := by
    simpa using codeBytesLoaded_isRxWord (off := 4) hcode (by decide)
  have hf0 : fetchMemStatic s0.mem testCodeBase = some (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) := by
    simpa using (codeBytesLoaded_fetchWord (off := 0) (w := wordAddX0X0X1) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf4 : fetchMemStatic s0.mem (testCodeBase + 4#64) = some (.ret .lr) := by
    simpa using (codeBytesLoaded_fetchWord (off := 4) (w := wordRet) hcode (by decide) (by decide) (by decide)).trans (by decide)
  let cspec : AtomSep.ABI.V2.CallSpec :=
    { sig := sig
      pre := fun args => ⌜args = [.gpr p, .gpr s]⌝
      post := fun _ rets => ⌜rets = [.gpr (p + s)]⌝ }
  refine ⟨0, .discarded, cspec, Or.inr rfl, rfl, Nat.le_refl _, ?_, ?_,
    fun _ => inferInstance, ?_, ?_⟩
  · refine fnSpecEffAt_intro fun rb cap _ _ => ?_
    dsimp only [CallSpec.withCt, cspec, sig]
    have hargs : AtomSep.ABI.V2.CallSig.readArgs sig rb = [.gpr rb.x0, .gpr rb.x1] := rfl
    have hrw_in :
        ((codeAt testCodeBase addRetBytes ∗ ctUnboundedCtx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜AtomSep.ABI.V2.CallSig.readArgs sig rb = [.gpr p, .gpr s]⌝ ∗
            ctTraceOwn [] ∗ ditOwn .discarded true)) ⊢
        (⌜rb.x0 = p ∧ rb.x1 = s⌝ ∗
          ((codeAt testCodeBase addRetBytes ∗
            (effectsIgnored ∗ ctTraceOwn [] ∗ ditOwn .discarded true) ∗ regsOwn rb) ∗
            StackBelow rb.sp cap)) := by
      rw [hargs]
      have heq : ([AtomSep.ABI.V2.AbiVal.gpr rb.x0, .gpr rb.x1] = [.gpr p, .gpr s]) ↔
          (rb.x0 = p ∧ rb.x1 = s) := by simp
      rw [heq]
      have hdrop : ctUnboundedCtx ⊢ effectsIgnored := by
        unfold ctUnboundedCtx; exact sepConj_elim_left _ _
      refine Entails.trans (sepConj_mono (sepConj_mono (Entails.refl _) hdrop) (Entails.refl _)) ?_
      sep_perm
    refine ReachesEff.conseq hrw_in (ReachesEff.pure_left fun ⟨hrbx0, hrbx1⟩ => ?_) (fun _ => Entails.refl _)
    have hstep := addRet_reachesEff (base := testCodeBase) (by decide) rb .discarded []
    have hfr := ReachesEff.frame (StackBelow rb.sp cap) hstep
    refine ReachesEff.conseq (Entails.refl _) hfr (fun pc' => ?_)
    have hcs := calleeSaved_write_x0 rb (rb.x0 + rb.x1)
    have hrets : AtomSep.ABI.V2.CallSig.readRets sig (rb.writeReg64 .x0 (rb.x0 + rb.x1)) = [.gpr (p + s)] := by
      change [AtomSep.ABI.V2.AbiVal.gpr (rb.writeReg64 .x0 (rb.x0 + rb.x1)).x0] = [.gpr (p + s)]
      rw [hrbx0, hrbx1]; rfl
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hpc' => ?_
    refine Entails.trans ?_ (pure_sepConj_intro_left hpc' (sepExists_intro _ (rb.writeReg64 .x0 (rb.x0 + rb.x1))))
    refine pure_sepConj_intro_left hcs ?_
    refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (pure_sepConj_intro_left hrets (Entails.refl _))))
    have hrw_out :
        (((effectsIgnored ∗ ctTraceOwn ([] ++ [.pc testCodeBase, .pc (testCodeBase + 4#64)]) ∗
            ditOwn .discarded true) ∗ regsOwn (rb.writeReg64 .x0 (rb.x0 + rb.x1))) ∗
          StackBelow rb.sp cap) ⊢
        (effectsIgnored ∗
          (regsOwn (rb.writeReg64 .x0 (rb.x0 + rb.x1)) ∗ StackBelow rb.sp cap ∗
            (ctTraceOwn ([] ++ [.pc testCodeBase, .pc (testCodeBase + 4#64)]) ∗
              ditOwn .discarded true))) := by
      sep_perm
    exact Entails.trans hrw_out (sepConj_elim_right _ _)
  · intro pc0 hpc0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc0
    rcases hpc0 with h | h <;> (injection h with h; subst h)
    · exact ⟨hrx0, fun inst hf => by rw [hf0] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
    · exact ⟨hrx4, fun inst hf => by rw [hf4] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
  · rw [toGroundHeap_empty]
    refine GroundHoldsExactBupd.emp.entails ?_
    rw [stackBelow_zero, emp_sepConj]
    have hargs : AtomSep.ABI.V2.CallSig.readArgs sig (MachineRegs.ofState s0) = [.gpr p, .gpr s] := by
      change [AtomSep.ABI.V2.AbiVal.gpr (s0.readReg64 .x0), .gpr (s0.readReg64 .x1)] = [.gpr p, .gpr s]
      rw [hx0, hx1]
    exact pure_intro hargs
  · intro sf h_post _ _ _ _ _ _ hpost_at
    have hres : AtomSep.ABI.V2.CallSig.readRets sig (MachineRegs.ofState sf) = [.gpr (p + s)] :=
      GroundHoldsAt.pure_elim (hpost_at.entails (by rw [stackBelow_zero, emp_sepConj]; exact Entails.refl _))
    have hx0' : sf.readReg64 .x0 = p + s := by
      change [AtomSep.ABI.V2.AbiVal.gpr (sf.readReg64 .x0)] = [.gpr (p + s)] at hres
      injection hres with h1; injection h1
    exact ⟨Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
      ⟨rfl, hx0'⟩⟩

/-! ## 3. Test 2: `.armFeatDit .selfEnabled` (`MSR DIT, #1; ADD X0, X0, X1; RET`) -/

private def wordMsrDit1 : BitVec 32 := 0xd503415f#32
private def selfDitAddBytes : List (BitVec 8) :=
  leBytes32 wordMsrDit1 ++ leBytes32 wordAddX0X0X1 ++ leBytes32 wordRet

/-- Direct `ReachesEff` composition test for `step_msr_dit_ct` (requiring persistent `cpuDit`)
    followed by `addRet_reachesEff`. -/
theorem test_selfDitAdd_reachesEff_with_cpuDit (rb : MachineRegs) (oldDit : Bool) :
    ReachesEff (fun _ _ => False) testCodeBase
      (codeAt testCodeBase selfDitAddBytes ∗ regsOwn rb ∗ ctUnboundedCtx ∗
        ctTraceOwn [] ∗ ditOwn .full oldDit ∗ cpuDit)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ regsOwn (rb.writeReg64 .x0 (rb.x0 + rb.x1)) ∗
        ctUnboundedCtx ∗
        ctTraceOwn [.pc testCodeBase, .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64)] ∗
        ditOwn .full true) := by
  have hdec_dit : Arm64.decode wordMsrDit1 = some (.msrDitImm 1#4) := by decide
  have hs_dit := step_msr_dit_ct (onExit := fun _ _ => False) (pc := testCodeBase)
    (oldDit := oldDit) (ct0 := []) (by decide) hdec_dit
  have hbit1 : (1#4 : BitVec 4).getLsbD 0 = true := rfl
  rw [hbit1, List.nil_append] at hs_dit
  have hrest := addRet_reachesEff (base := testCodeBase + 4#64) (by decide)
    rb .full [.pc testCodeBase]
  have hstep1 := hs_dit.frame (codeAt (testCodeBase + 4#64) addRetBytes ∗
    regsOwn rb ∗ syscallTraceIgnored ∗ memCreditsUnbounded)
  have hstep2 := ReachesEff.frame (syscallTraceIgnored ∗ memCreditsUnbounded) hrest
  have hcomb := ReachesEff.bind_at hstep1 (ReachesEff.conseq (by sep_perm) hstep2 (fun _ => Entails.refl _))
  refine ReachesEff.conseq ?_ hcomb (fun pc' => ?_)
  · have hsplit : selfDitAddBytes = leBytes32 wordMsrDit1 ++ addRetBytes := by
      simp [selfDitAddBytes, addRetBytes, List.append_assoc]
    rw [hsplit, codeAt_append (by decide)]
    unfold ctUnboundedCtx; sep_perm
  · have htrace_eq : [Effect.pc testCodeBase] ++ [Effect.pc (testCodeBase + 4#64), Effect.pc (testCodeBase + 4#64 + 4#64)] =
        [Effect.pc testCodeBase, Effect.pc (testCodeBase + 4#64), Effect.pc (testCodeBase + 8#64)] := rfl
    rw [htrace_eq]
    unfold ctUnboundedCtx; sep_perm

private theorem modelStepReaches_prepend_pc_selfEnabled {done1 done2 : State → List Effect → Prop}
    {pc0 : BitVec 64} {s : State} {tr : List Effect}
    (h : ModelStepReaches (.armFeatDit .callerEnabled) .noSyscalls () done1 s tr)
    (himp : ∀ sf tr', done1 sf tr' → done2 sf (.pc pc0 :: tr')) :
    ModelStepReaches (.armFeatDit .selfEnabled) .noSyscalls () done2 s (.pc pc0 :: tr) := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | @step s tr hrun hprog _ ih =>
    refine .step hrun hprog fun s' hs' => ?_
    have heff : (.pc pc0 :: tr) ++
          LeakageModel.stepEffects (.armFeatDit .selfEnabled) EnvModel.noSyscalls.prog s s' =
        .pc pc0 :: (tr ++
          LeakageModel.stepEffects (.armFeatDit .callerEnabled) EnvModel.noSyscalls.prog s s') := by
      rfl
    rw [heff]
    exact ih s' hs'

/-- Lift a `callerEnabled` `subroutine_ct_with` proof at `entry + 4` across a leading
    `MSR DIT, #1` at `entry` into `.armFeatDit .selfEnabled`. -/
private theorem subroutine_ct_selfEnabled_of_msrDit1_prefix {Layout Pub : Type} {Sec : Pub → Type}
    {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    (hRxMsr : ∀ m, codeLoaded m → isRxWord m entry = true)
    (hFetchMsr : ∀ m, codeLoaded m → fetchMemStatic m entry = some (.msrDitImm 1#4))
    (hPreDit : ∀ x s0, spec.pre x (s0.setDit true).advancePC = spec.pre x s0)
    (hPostDit : ∀ x s0 sf, spec.post x (s0.setDit true).advancePC sf = spec.post x s0 sf)
    (hPanicDit : ∀ x s0 sf, spec.onPanic x (s0.setDit true).advancePC sf = spec.onPanic x s0 sf)
    (hExitDit : ∀ x c s0 sf, spec.onExit x c (s0.setDit true).advancePC sf = spec.onExit x c s0 sf)
    (hOomDit : ∀ x s0 sf, spec.onOom x (s0.setDit true).advancePC sf = spec.onOom x s0 sf)
    (hTail : subroutine_ct_with (.armFeatDit .callerEnabled) .noSyscalls .sysvPreserveTpidr
      codeLoaded (entry + 4#64) validLayout spec WellFormedEntry) :
    subroutine_ct_with (.armFeatDit .selfEnabled) .noSyscalls .sysvPreserveTpidr
      codeLoaded entry validLayout spec WellFormedEntry := by
  intro () _ cenv () loc p hvl
  obtain ⟨tailTrace, exitEnv, exitStatus, hBody⟩ :=
    hTail () trivial { cenv with dit := true } () loc p hvl
  refine ⟨.pc entry :: tailTrace, exitEnv, exitStatus, fun s R s0 hentry _ hpre => ?_⟩
  rcases hentry with ⟨⟨hpc, hrun, hsp, hmov⟩, hcenv, ⟨_, hcpuVal, hcpuDit⟩, hwf, hcode, hic⟩
  have hic0 := codeIcacheSynced_word_of_isRxWord hic hRxMsr
  have hfetch : Program.noSyscalls.fetchState s0 = some (.msrDitImm 1#4) := by
    have h1 := fetchState_eq_of_keepsFrozen_rx_word (prog := Program.noSyscalls) (m0 := s0.mem)
      (fun _ _ => rfl) (by simpa [hpc] using hic0) (by simpa [hpc] using hRxMsr s0.mem hcode)
    rw [h1, hpc]
    exact hFetchMsr s0.mem hcode
  let s1 : State := (s0.setDit true).advancePC
  have hstep1 : Step Program.noSyscalls s0 s1 :=
    Step.exec hrun hfetch (by decide)
      (by simp [execInst, hmov, execInstCore, execInstPure, hcpuDit, ExecResult.Rel, s1])
  have hOk1 : CtEntryOk (.armFeatDit .callerEnabled) codeLoaded (entry + 4#64)
      WellFormedEntry { cenv with dit := true } s1 := by
    refine ⟨⟨by simp [s1, CpuState.advancePC, CpuState.setDit, hpc], hrun, hsp, hmov⟩,
      by cases hcenv; rfl, ⟨rfl, hcpuVal, hcpuDit⟩, hwf, hcode, hic⟩
  have hpre1 : s1.mem ⊨ spec.pre (loc, ⟨p, s⟩) s1 ∗ R := by
    change s0.mem ⊨ spec.pre (loc, ⟨p, s⟩) (s0.setDit true).advancePC ∗ R
    rw [hPreDit]; exact hpre
  have htailRun := hBody s R s1 hOk1 rfl hpre1
  refine .step hrun ⟨s1, hstep1⟩ fun s' hs' => ?_
  have hs'_eq : s' = s1 := by
    cases hs' with
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
    | exec_svc _ hf _ => rw [hfetch] at hf; cases hf
    | exec_svc_movprfx _ hf _ => rw [hfetch] at hf; cases hf
    | exec _ hf _ hrel =>
      rw [hfetch] at hf; injection hf with hi; subst hi
      simpa [execInst, hmov, execInstCore, execInstPure, hcpuDit, ExecResult.Rel, s1] using hrel
  subst hs'_eq
  have heff0 : [] ++ LeakageModel.stepEffects (.armFeatDit .selfEnabled) EnvModel.noSyscalls.prog s0 s1 =
      [.pc entry] := by
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, List.nil_append,
      LeakageModel.stepEffects, stepEffects, hfetch, hpc]
    simp [instEffects, instEffectsBase, nonDitDataVals, hcpuDit]
  rw [heff0]
  refine modelStepReaches_prepend_pc_selfEnabled htailRun fun sf tr' ⟨hout, hst, hexit, htr⟩ => ?_
  refine ⟨?_, hst, ?_, ?_⟩
  · rcases hout with ⟨hret, hcc, hpost⟩ | ⟨hpan, hpp⟩ | ⟨c, hex, hpe⟩ | ⟨hoom, hpo⟩
    · exact .inl ⟨hret, hcc, by simpa [s1, hPostDit] using hpost⟩
    · exact .inr (.inl ⟨hpan, by simpa [s1, hPanicDit] using hpp⟩)
    · exact .inr (.inr (.inl ⟨c, hex, by simpa [s1, hExitDit] using hpe⟩))
    · exact .inr (.inr (.inr ⟨hoom, by simpa [s1, hOomDit] using hpo⟩))
  · intro hret
    have hx := hexit hret
    exact ⟨fun _ => hx.1, hx.2⟩
  · simp only [ctTrace?, List.mapM_cons, ctEffect?]
    change (ctTrace? tr').bind (fun t => some (.pc entry :: t)) = _
    rw [htr]; rfl

/-- Positive test 2: `MSR DIT, #1; ADD X0, X0, X1; RET` satisfies
    `ComputesCT (.armFeatDit .selfEnabled) .noSyscalls` via `subroutine_ct_selfEnabled_of_msrDit1_prefix`
    + `addRet_reachesEff` + `subroutine_ct_with_of_reachesEff_dit` (with `step_msr_dit_ct` +
    `cpuDit` also tested directly in `test_selfDitAdd_reachesEff_with_cpuDit`). -/
theorem test_selfDitAdd_computesCt_dit_selfEnabled :
    ComputesCT (.armFeatDit .selfEnabled) .noSyscalls
      (CodeBytesLoaded testCodeBase selfDitAddBytes) testCodeBase
      (fun p s => p + s) regPairEnc := by
  refine ⟨regPairEnc_total (by decide), ?_⟩
  refine subroutine_ct_selfEnabled_of_msrDit1_prefix
    (fun _ hc => by simpa using codeBytesLoaded_isRxWord (off := 0) hc (by decide))
    (fun _ hc => by
      simpa using (codeBytesLoaded_fetchWord (off := 0) (w := wordMsrDit1) hc (by decide) (by decide) (by decide)).trans (by decide))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) ?_
  refine subroutine_ct_with_of_reachesEff_dit .callerEnabled .noSyscalls
    (pureMemEnvRefines_ofProgram Program.noSyscalls) .sysvPreserveTpidr
    (CodeBytesLoaded testCodeBase selfDitAddBytes) (testCodeBase + 4#64)
    regPairEnc.validLayout (regPairEnc.toSpec (fun p s => p + s))
    (frozenDom := addrRangeDom testCodeBase selfDitAddBytes.length)
    (ctx := codeAt testCodeBase selfDitAddBytes)
    (fun _ h => h)
    (fun _ hc => codeBytesLoaded_frozen hc)
    (fun _ hc => codeBytesLoaded_to_codeAt (by decide) hc) ?_
  intro _ _ _ _ _ p _
  refine ⟨[.pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64)], true,
    (fun _ => rfl), (fun h _ => by cases h),
    (fun _ e he => by simp at he; rcases he with rfl | rfl <;> rfl), ?_⟩
  intro s s0 h_pre hentry _ hpre_dsl _
  rcases hpre_dsl with ⟨rfl, hx0, hx1⟩
  have hcode := hentry.2.2.2.2.1
  have hdit : s0.dit = true := hentry.2.2.1.1
  have hrx4 : isRxWord s0.mem (testCodeBase + 4#64) = true := by
    simpa using codeBytesLoaded_isRxWord (off := 4) hcode (by decide)
  have hrx8 : isRxWord s0.mem (testCodeBase + 8#64) = true := by
    simpa using codeBytesLoaded_isRxWord (off := 8) hcode (by decide)
  have hf4 : fetchMemStatic s0.mem (testCodeBase + 4#64) = some (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) := by
    simpa using (codeBytesLoaded_fetchWord (off := 4) (w := wordAddX0X0X1) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf8 : fetchMemStatic s0.mem (testCodeBase + 8#64) = some (.ret .lr) := by
    simpa using (codeBytesLoaded_fetchWord (off := 8) (w := wordRet) hcode (by decide) (by decide) (by decide)).trans (by decide)
  refine ⟨.discarded, Or.inr rfl, ?_, AtomSep.emp, fun _ rb' => ⌜rb'.x0 = p + s⌝,
    fun _ _ => inferInstance, by simpa using GroundHoldsExactBupd.emp, ?_, ?_⟩
  · intro pc0 hpc0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc0
    rcases hpc0 with h | h <;> (injection h with h; subst h)
    · exact ⟨hrx4, fun inst hf => by rw [hf4] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
    · exact ⟨hrx8, fun inst hf => by rw [hf8] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
  · rw [hdit]
    have hrest := addRet_reachesEff (base := testCodeBase + 4#64) (by decide)
      (MachineRegs.ofState s0) .discarded []
    have hstep := ReachesEff.frame (codeAt testCodeBase (leBytes32 wordMsrDit1) ∗
      syscallTraceIgnored ∗ memCreditsUnbounded) hrest
    refine ReachesEff.conseq ?_ hstep (fun pc' => ?_)
    · have hsplit : selfDitAddBytes = leBytes32 wordMsrDit1 ++ addRetBytes := by
        simp [selfDitAddBytes, addRetBytes, List.append_assoc]
      rw [hsplit, codeAt_append (by decide)]
      unfold ctUnboundedCtx; rw [emp_sepConj]; sep_perm
    · refine Entails.trans ?_ (sepExists_intro _ ((MachineRegs.ofState s0).writeReg64 .x0 ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1)))
      have hcs := calleeSaved_write_x0 (MachineRegs.ofState s0) ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1)
      have hres : ((MachineRegs.ofState s0).writeReg64 .x0 ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1)).x0 = p + s := by
        change (MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1 = p + s
        rw [show (MachineRegs.ofState s0).x0 = s0.readReg64 .x0 from rfl,
          show (MachineRegs.ofState s0).x1 = s0.readReg64 .x1 from rfl, hx0, hx1]
      have htrace_eq : [] ++ [Effect.pc (testCodeBase + 4#64), Effect.pc (testCodeBase + 4#64 + 4#64)] =
          [Effect.pc (testCodeBase + 4#64), Effect.pc (testCodeBase + 8#64)] := rfl
      rw [htrace_eq]
      refine Entails.trans (by unfold ctUnboundedCtx; sep_perm :
        ((⌜pc' = (MachineRegs.ofState s0).x30⌝ ∗
          (effectsIgnored ∗ ctTraceOwn [Effect.pc (testCodeBase + 4#64), Effect.pc (testCodeBase + 8#64)] ∗
            ditOwn .discarded true) ∗
          regsOwn ((MachineRegs.ofState s0).writeReg64 .x0 ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1))) ∗
         codeAt testCodeBase (leBytes32 wordMsrDit1) ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ⊢
        (⌜pc' = (MachineRegs.ofState s0).x30⌝ ∗
          (codeAt testCodeBase (leBytes32 wordMsrDit1) ∗
            (regsOwn ((MachineRegs.ofState s0).writeReg64 .x0 ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1)) ∗
              ctUnboundedCtx ∗
              ctTraceOwn [Effect.pc (testCodeBase + 4#64), Effect.pc (testCodeBase + 8#64)] ∗
              ditOwn .discarded true)))) ?_
      refine pure_sepConj_elim_left fun hpc' => ?_
      refine pure_sepConj_intro_left ⟨hpc', hcs, fun h => nomatch h⟩ ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_
      refine sepConj_mono (Entails.refl _) (pure_sepConj_intro_left hres (Entails.refl _))
  · intro sf h_post _ _ _ _ _ _ hpost_at
    have hres := GroundHoldsAt.pure_elim hpost_at
    exact ⟨Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
      ⟨rfl, hres⟩⟩

/-! ## 4. Test 3: `.armFeatDitPlusFmov .callerEnabled` (`FMOV D0, X1; FMOV X0, D0; RET`) -/

private def wordFmovD0X1 : BitVec 32 := 0x9e670020#32
private def wordFmovX0D0 : BitVec 32 := 0x9e660000#32
private def fmovCopyBytes : List (BitVec 8) :=
  leBytes32 wordFmovD0X1 ++ leBytes32 wordFmovX0D0 ++ leBytes32 wordRet

/-- Positive test 3: `FMOV D0, X1; FMOV X0, D0; RET` (which copies the secret `X1` through `D0`
    into `X0` using two bitwise `FMOV (general)` instructions) satisfies
    `ComputesCT (.armFeatDitPlusFmov .callerEnabled) .noSyscalls` via `step_bitwise_fmov_ct` +
    `step_ret_ct` + `computesCt_of_reachesEff_fmov`. -/
theorem test_fmovCopy_computesCt_plusFmov :
    ComputesCT (.armFeatDitPlusFmov .callerEnabled) .noSyscalls
      (CodeBytesLoaded testCodeBase fmovCopyBytes) testCodeBase
      (fun _ s => s) regPairEnc := by
  let fmovPcs : List (BitVec 64) := [testCodeBase, testCodeBase + 4#64]
  refine computesCt_of_reachesEff_fmov .callerEnabled .noSyscalls
    (pureMemEnvRefines_ofProgram Program.noSyscalls) .sysvPreserveTpidr
    (CodeBytesLoaded testCodeBase fmovCopyBytes) testCodeBase (fun _ s => s) regPairEnc fmovPcs
    (frozenDom := addrRangeDom testCodeBase fmovCopyBytes.length)
    (ctx := codeAt testCodeBase fmovCopyBytes)
    (regPairEnc_total (by decide)) (fun _ h => h)
    (fun _ hc => codeBytesLoaded_frozen hc)
    (fun _ hc => codeBytesLoaded_to_codeAt (by decide) hc) ?_
  intro _ _ _ _ _ p _
  refine ⟨[.pc testCodeBase, .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64)], true,
    (fun _ => rfl), (fun h _ => by cases h), ?_⟩
  intro s s0 h_pre hentry _ hpre_dsl _
  rcases hpre_dsl with ⟨rfl, _, hx1⟩
  have hcode := hentry.2.2.2.2.1
  have hdit : s0.dit = true := hentry.2.2.1.1
  let i0 := Instr.fmovGprVec true 0b01#2 0b00#2 0b111#3 1#5 0#5
  let i1 := Instr.fmovGprVec true 0b01#2 0b00#2 0b110#3 0#5 0#5
  have hrx0 : isRxWord s0.mem testCodeBase = true := by
    simpa using codeBytesLoaded_isRxWord (off := 0) hcode (by decide)
  have hrx4 : isRxWord s0.mem (testCodeBase + 4#64) = true := by
    simpa using codeBytesLoaded_isRxWord (off := 4) hcode (by decide)
  have hrx8 : isRxWord s0.mem (testCodeBase + 8#64) = true := by
    simpa using codeBytesLoaded_isRxWord (off := 8) hcode (by decide)
  have hf0 : fetchMemStatic s0.mem testCodeBase = some i0 := by
    simpa using (codeBytesLoaded_fetchWord (off := 0) (w := wordFmovD0X1) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf4 : fetchMemStatic s0.mem (testCodeBase + 4#64) = some i1 := by
    simpa using (codeBytesLoaded_fetchWord (off := 4) (w := wordFmovX0D0) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf8 : fetchMemStatic s0.mem (testCodeBase + 8#64) = some (.ret .lr) := by
    simpa using (codeBytesLoaded_fetchWord (off := 8) (w := wordRet) hcode (by decide) (by decide) (by decide)).trans (by decide)
  let ctRaw : List Effect :=
    [.pc testCodeBase, .nonDit [s], .pc (testCodeBase + 4#64), .nonDit [s], .pc (testCodeBase + 8#64)]
  refine ⟨.discarded, ctRaw, Or.inr rfl,
    (by simp [ctRaw, fmovPcs, stripNonDitAfter]),
    (fun _ e he => by simp [ctRaw] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl),
    (by rw [hdit]; simp [ctRaw, fmovPcs, ditValidAtFmov, hf0, hf4, hf8]),
    ?_, AtomSep.emp, fun _ rb' => ⌜rb'.x0 = s⌝,
    fun _ _ => inferInstance, by simpa using GroundHoldsExactBupd.emp, ?_, ?_⟩
  · intro pc0 hpc0
    simp only [ctRaw, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hpc0
    rcases hpc0 with h | h | h <;> (injection h with h; subst h)
    · refine ⟨hrx0, fun inst hf => by rw [hf0] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩, ?_⟩
      simp [isBitwiseFmovStatic, hf0, i0, isBitwiseFmovInstr, fmovGprVecIsBitwise, fmovPcs]
    · refine ⟨hrx4, fun inst hf => by rw [hf4] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩, ?_⟩
      simp [isBitwiseFmovStatic, hf4, i1, isBitwiseFmovInstr, fmovGprVecIsBitwise, fmovPcs]
    · refine ⟨hrx8, fun inst hf => by rw [hf8] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩, ?_⟩
      simp only [isBitwiseFmovStatic, hf8, Option.elim, isBitwiseFmovInstr, fmovPcs]
      decide
  · rw [hdit]
    let rb0 := MachineRegs.ofState s0
    let rb1 := rb0.writeVReg64 0#5 s
    let rb2 := rb1.writeReg64 .x0 s
    have hrb0_x1 : rb0.readReg64 (Reg.fromZRBits 1#5) = s := by
      change s0.readReg64 .x1 = s; exact hx1
    have hdec0 : Arm64.decode wordFmovD0X1 = some i0 := by decide
    have hdec1 : Arm64.decode wordFmovX0D0 = some i1 := by decide
    have hdec2 : Arm64.decode wordRet = some (.ret .lr) := by decide
    have heval0 : evalPureInstr? testCodeBase i0 rb0 = some (testCodeBase + 4#64, rb1) := by
      change evalFmovGprVecPure? testCodeBase true 0b01#2 0b00#2 0b111#3 1#5 0#5 rb0 =
        some (testCodeBase + 4#64, rb1)
      unfold evalFmovGprVecPure?
      simp only [show (0b111#3 == 0b110#3) = false from rfl,
        show (0b111#3 == 0b111#3) = true from rfl,
        show (!true && 0b01#2 == 0b00#2 && 0b00#2 == 0b00#2) = false from rfl,
        show (true && 0b01#2 == 0b01#2 && 0b00#2 == 0b00#2) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, hrb0_x1]
      rfl
    have hrb1_d0 : rb1.readVReg64 0#5 = s := by
      change (s.zeroExtend 128).truncate 64 = s
      bv_omega
    have heval1 : evalPureInstr? (testCodeBase + 4#64) i1 rb1 = some (testCodeBase + 8#64, rb2) := by
      change evalFmovGprVecPure? (testCodeBase + 4#64) true 0b01#2 0b00#2 0b110#3 0#5 0#5 rb1 =
        some (testCodeBase + 8#64, rb2)
      unfold evalFmovGprVecPure?
      simp only [show (0b110#3 == 0b110#3) = true from rfl,
        show (!true && 0b01#2 == 0b00#2 && 0b00#2 == 0b00#2) = false from rfl,
        show (true && 0b01#2 == 0b01#2 && 0b00#2 == 0b00#2) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, hrb1_d0]
      rfl
    have hs0 := step_bitwise_fmov_ct (onExit := fun _ _ => False) (dq := .discarded) (ct0 := [])
      (vals := [s]) (by decide) hdec0 rfl heval0
      (fun st hst => by
        simp only [nonDitDataVals, ← MachineRegs.readReg64_ofState, hst, hrb0_x1]; rfl)
      (by simp)
    have hs1 := step_bitwise_fmov_ct (onExit := fun _ _ => False) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .nonDit [s]]) (vals := [s]) (by decide) hdec1 rfl heval1
      (fun st hst => by
        simp only [nonDitDataVals, ← MachineRegs.readVReg64_ofState, hst, hrb1_d0]; rfl)
      (by simp)
    have hs2 := step_ret_ct (onExit := fun _ _ => False) (pc := testCodeBase + 8#64) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .nonDit [s], .pc (testCodeBase + 4#64), .nonDit [s]])
      (rb := rb2) (by decide) hdec2
    have hret_pc : rb2.readReg64 .lr = rb0.x30 := rfl
    rw [List.nil_append] at hs0
    rw [hret_pc] at hs2
    have hchain :=
      (hs0.frame (codeAt (testCodeBase + 4#64) (leBytes32 wordFmovX0D0) ∗
        codeAt (testCodeBase + 8#64) (leBytes32 wordRet) ∗
        syscallTraceIgnored ∗ memCreditsUnbounded)).bind
      (((hs1.frame (codeAt (testCodeBase + 8#64) (leBytes32 wordRet) ∗
        syscallTraceIgnored ∗ memCreditsUnbounded)).conseq
          (by sep_perm) (Entails.refl _)).bind
      ((hs2.frame (syscallTraceIgnored ∗ memCreditsUnbounded)).conseq
          (by sep_perm) (Entails.refl _)))
    refine ReachesEff.conseq ?_ hchain (fun pc' => ?_)
    · rw [fmovCopyBytes, codeAt_append_words3]
      unfold ctUnboundedCtx; rw [emp_sepConj]; sep_perm
    · refine Entails.trans ?_ (sepExists_intro _ rb2)
      have hcs : AtomSep.CalleeSavedPreserved rb0 rb2 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hres : rb2.x0 = s := rfl
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hpc' => ?_
      refine pure_sepConj_intro_left ⟨hpc', hcs, fun h => nomatch h⟩ ?_
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (pure_sepConj_intro_left hres (Entails.refl _)))
      unfold ctUnboundedCtx; sep_perm
  · intro sf h_post _ _ _ _ _ _ hpost_at
    have hres := GroundHoldsAt.pure_elim hpost_at
    exact ⟨Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
      ⟨rfl, hres⟩⟩

/-! ## 5. Test 4: `.classicCt` (`MRS X2, NZCV; MSR NZCV, X2; ADD X0, X0, X1; RET`) -/

private def wordMrsX2Nzcv : BitVec 32 := 0xd53b4202#32
private def wordMsrNzcvX2 : BitVec 32 := 0xd51b4202#32
private def nzcvAddBytes : List (BitVec 8) :=
  leBytes32 wordMrsX2Nzcv ++ leBytes32 wordMsrNzcvX2 ++
    leBytes32 wordAddX0X0X1 ++ leBytes32 wordRet

/-- Positive test 4: `MRS X2, NZCV; MSR NZCV, X2; ADD X0, X0, X1; RET` (touching unpinned caller
    `NZCV` flags and running under arbitrary `PSTATE.DIT ∈ {0, 1}`) satisfies
    `ComputesCT .classicCt .noSyscalls` via `step_mrs_nzcv_ct` + `step_msr_nzcv_ct` +
    `step_pure_anyDit_ct` + `step_ret_anyDit_ct` + `computesCt_of_reachesEff_classicCt`. -/
theorem test_nzcvAdd_computesCt_classicCt :
    ComputesCT .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase nzcvAddBytes) testCodeBase
      (fun p s => p + s) regPairEnc := by
  refine computesCt_of_reachesEff_classicCt .noSyscalls
    (pureMemEnvRefines_ofProgram Program.noSyscalls) .sysvPreserveTpidr
    (CodeBytesLoaded testCodeBase nzcvAddBytes) testCodeBase (fun p s => p + s) regPairEnc
    (frozenDom := addrRangeDom testCodeBase nzcvAddBytes.length)
    (ctx := codeAt testCodeBase nzcvAddBytes)
    (regPairEnc_total (by decide)) (fun _ h => h)
    (fun _ hc => codeBytesLoaded_frozen hc)
    (fun _ hc => codeBytesLoaded_to_codeAt (by decide) hc) ?_
  intro _ _ cenv _ _ p _
  refine ⟨[.pc testCodeBase, .pc (testCodeBase + 4#64),
      .pc (testCodeBase + 8#64), .pc (testCodeBase + 12#64)], cenv.dit, ?_⟩
  intro s s0 h_pre hentry _ hpre_dsl _
  rcases hpre_dsl with ⟨rfl, hx0, hx1⟩
  have hcode := hentry.2.2.2.2.1
  have hdit_eq : s0.dit = cenv.dit := congrArg CallEnv.dit hentry.2.1
  have hrx0 : isRxWord s0.mem testCodeBase = true := by
    simpa using codeBytesLoaded_isRxWord (off := 0) hcode (by decide)
  have hrx4 : isRxWord s0.mem (testCodeBase + 4#64) = true := by
    simpa using codeBytesLoaded_isRxWord (off := 4) hcode (by decide)
  have hrx8 : isRxWord s0.mem (testCodeBase + 8#64) = true := by
    simpa using codeBytesLoaded_isRxWord (off := 8) hcode (by decide)
  have hrx12 : isRxWord s0.mem (testCodeBase + 12#64) = true := by
    simpa using codeBytesLoaded_isRxWord (off := 12) hcode (by decide)
  have hf0 : fetchMemStatic s0.mem testCodeBase = some (.sysReg true 0x5a10#15 .x2) := by
    simpa using (codeBytesLoaded_fetchWord (off := 0) (w := wordMrsX2Nzcv) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf4 : fetchMemStatic s0.mem (testCodeBase + 4#64) = some (.sysReg false 0x5a10#15 .x2) := by
    simpa using (codeBytesLoaded_fetchWord (off := 4) (w := wordMsrNzcvX2) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf8 : fetchMemStatic s0.mem (testCodeBase + 8#64) = some (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) := by
    simpa using (codeBytesLoaded_fetchWord (off := 8) (w := wordAddX0X0X1) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf12 : fetchMemStatic s0.mem (testCodeBase + 12#64) = some (.ret .lr) := by
    simpa using (codeBytesLoaded_fetchWord (off := 12) (w := wordRet) hcode (by decide) (by decide) (by decide)).trans (by decide)
  let rb0 := MachineRegs.ofState s0
  let nzcv : BitVec 64 := pstateBits rb0.pstate <<< 28
  let rb1 := rb0.writeReg64 .x2 nzcv
  let rb2 : MachineRegs := { rb1 with pstate := PState.ofBits4 (nzcv.extractLsb' 28 4) }
  let rb3 := rb2.writeReg64 .x0 (p + s)
  let dAdd : List Effect := if s0.dit then [] else [.nonDit [p, s]]
  let dRet : List Effect := if s0.dit then [] else [.nonDit [rb0.x30]]
  let ctRaw : List Effect :=
    [.pc testCodeBase, .nonDit [nzcv], .pc (testCodeBase + 4#64), .nonDit [nzcv]] ++
      (.pc (testCodeBase + 8#64) :: dAdd) ++ (.pc (testCodeBase + 12#64) :: dRet)
  refine ⟨.discarded, ctRaw, Or.inr rfl,
    (by dsimp only [ctRaw, dAdd, dRet]; cases s0.dit <;> simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] <;> rfl),
    (fun _ e he => by
      dsimp only [ctRaw, dAdd, dRet] at he
      cases hdit : s0.dit
      · simp only [hdit, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [hdit, ↓reduceIte, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl),
    ?_, AtomSep.emp, fun _ rb' => ⌜rb'.x0 = p + s⌝,
    fun _ _ => inferInstance, by simpa using GroundHoldsExactBupd.emp, ?_, ?_⟩
  · intro pc0 hpc0
    have hcases : pc0 = testCodeBase ∨ pc0 = testCodeBase + 4#64 ∨
        pc0 = testCodeBase + 8#64 ∨ pc0 = testCodeBase + 12#64 := by
      dsimp only [ctRaw, dAdd, dRet] at hpc0
      cases hdit : s0.dit <;> simp [hdit] at hpc0 <;> exact hpc0
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨hrx0, fun inst hf => by rw [hf0] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
    · exact ⟨hrx4, fun inst hf => by rw [hf4] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
    · exact ⟨hrx8, fun inst hf => by rw [hf8] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
    · exact ⟨hrx12, fun inst hf => by rw [hf12] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
  · have hdec0 : Arm64.decode wordMrsX2Nzcv = some (.sysReg true 0x5a10#15 .x2) := by decide
    have hdec1 : Arm64.decode wordMsrNzcvX2 = some (.sysReg false 0x5a10#15 .x2) := by decide
    have hdec2 : Arm64.decode wordAddX0X0X1 =
        some (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) := by decide
    have hdec3 : Arm64.decode wordRet = some (.ret .lr) := by decide
    have hs0 := step_mrs_nzcv_ct (onExit := fun _ _ => False) (pc := testCodeBase)
      (dq := .discarded) (dit := s0.dit) (ct0 := []) (rb := rb0) (by decide) hdec0
    have hs1 := step_msr_nzcv_ct (onExit := fun _ _ => False) (pc := testCodeBase + 4#64)
      (dq := .discarded) (dit := s0.dit)
      (ct0 := [.pc testCodeBase, .nonDit [nzcv]]) (rb := rb1) (by decide) hdec1
    have hrb2_x0 : rb2.x0 = p := hx0
    have hrb2_x1 : rb2.x1 = s := hx1
    have heval2 : evalPureInstr? (testCodeBase + 8#64) (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) rb2 =
        some (testCodeBase + 12#64, rb3) := by
      change some (evalAddSubShiftPure (testCodeBase + 8#64) .W64 .ADD .x0 .x0 .x1 .LSL 0 rb2) = _
      simp only [evalAddSubShiftPure, evalAddSubNoCarry, applyOptPState,
        shiftVal, shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
        Nat.zero_mod, BitVec.shiftLeft_zero]
      change some (testCodeBase + 8#64 + 4#64, rb2.writeReg64 .x0 (rb2.x0 + rb2.x1)) = _
      rw [hrb2_x0, hrb2_x1]; rfl
    have hs2 := step_pure_anyDit_ct (onExit := fun _ _ => False) (dq := .discarded) (dit := s0.dit)
      (ct0 := [.pc testCodeBase, .nonDit [nzcv], .pc (testCodeBase + 4#64), .nonDit [nzcv]])
      (vals := [p, s]) (by decide) hdec2 heval2 (by decide)
      (execInstPure_dit_of_isPureAluBranch (by decide))
      (fun st hst => by
        simp only [nonDitDataVals, CpuState.readReg, ← MachineRegs.readReg64_ofState, hst]
        change [rb2.x0, rb2.x1] = [p, s]
        rw [hrb2_x0, hrb2_x1])
    have hs3 := step_ret_anyDit_ct (onExit := fun _ _ => False) (pc := testCodeBase + 12#64)
      (dq := .discarded) (dit := s0.dit)
      (ct0 := [.pc testCodeBase, .nonDit [nzcv], .pc (testCodeBase + 4#64), .nonDit [nzcv]] ++
        (.pc (testCodeBase + 8#64) :: dAdd))
      (rb := rb3) (by decide) hdec3
    have hrb1_x2 : rb1.readReg64 .x2 = nzcv := rfl
    have hrb3_lr : rb3.readReg64 .lr = rb0.x30 := rfl
    simp only [List.nil_append] at hs0
    simp only [hrb1_x2] at hs1
    simp only [hrb3_lr] at hs3
    have hchain :=
      (hs0.frame (codeAt (testCodeBase + 4#64) (leBytes32 wordMsrNzcvX2) ∗
        codeAt (testCodeBase + 8#64) (leBytes32 wordAddX0X0X1) ∗
        codeAt (testCodeBase + 12#64) (leBytes32 wordRet) ∗
        syscallTraceIgnored ∗ memCreditsUnbounded)).bind
      (((hs1.frame (codeAt (testCodeBase + 8#64) (leBytes32 wordAddX0X0X1) ∗
        codeAt (testCodeBase + 12#64) (leBytes32 wordRet) ∗
        syscallTraceIgnored ∗ memCreditsUnbounded)).conseq
          (by sep_perm) (Entails.refl _)).bind
      (((hs2.frame (codeAt (testCodeBase + 12#64) (leBytes32 wordRet) ∗
        syscallTraceIgnored ∗ memCreditsUnbounded)).conseq
          (by sep_perm) (Entails.refl _)).bind
      ((hs3.frame (syscallTraceIgnored ∗ memCreditsUnbounded)).conseq
          (by sep_perm) (Entails.refl _))))
    refine ReachesEff.conseq ?_ hchain (fun pc' => ?_)
    · rw [nzcvAddBytes, codeAt_append_words4]
      unfold ctUnboundedCtx; rw [emp_sepConj]; sep_perm
    · refine Entails.trans ?_ (sepExists_intro _ rb3)
      have hcs : AtomSep.CalleeSavedPreserved rb0 rb3 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hres : rb3.x0 = p + s := rfl
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hpc' => ?_
      refine pure_sepConj_intro_left ⟨hpc', hcs, fun h => nomatch h⟩ ?_
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (pure_sepConj_intro_left hres (Entails.refl _)))
      have htr :
          (([Effect.pc testCodeBase, Effect.nonDit [nzcv], Effect.pc (testCodeBase + 4#64), Effect.nonDit [nzcv]] ++
              (Effect.pc (testCodeBase + 8#64) :: dAdd)) ++
            (Effect.pc (testCodeBase + 12#64) :: if s0.dit = true then [] else [Effect.nonDit [rb0.x30]])) = ctRaw := rfl
      rw [htr, hdit_eq]
      unfold ctUnboundedCtx; sep_perm
  · intro sf h_post _ _ _ _ _ _ hpost_at
    have hres := GroundHoldsAt.pure_elim hpost_at
    exact ⟨Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
      ⟨rfl, hres⟩⟩

/-! ## 6. Test 5: `EnvModel.linuxAlloc` + `SVC #0` (`SYS_mmap`) + `TotalOnSecrets` via `patchRwBytesOnly` -/

private def wordLdrX9X1     : BitVec 32 := 0xf9400029#32
private def wordEorX9X0X9   : BitVec 32 := 0xca090009#32
private def wordMovzX1_0    : BitVec 32 := 0xd2800001#32
private def wordMovzX2_3    : BitVec 32 := 0xd2800062#32
private def wordMovzX3_22   : BitVec 32 := 0xd2800443#32
private def wordMovzX5_0    : BitVec 32 := 0xd2800005#32
private def wordMovzX8_222  : BitVec 32 := 0xd2801bc8#32
private def wordEorX0X0X9   : BitVec 32 := 0xca090000#32

private def svcMemXorWords : List (BitVec 32) :=
  [wordLdrX9X1, wordEorX9X0X9, wordMovzX1_0, wordMovzX2_3, wordMovzX3_22,
    wordMovzX5_0, wordMovzX8_222, svc0InstrWord, wordEorX0X0X9, wordRet]

private def memXorBytes : List (BitVec 8) := codeWords svcMemXorWords

private def memXorEnc : FnEncoding (BitVec 64) (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout := fun _ ptr _ =>
    ptr.toNat + 8 ≤ USER_VA_LIMIT ∧
    (ptr.toNat + 8 ≤ testCodeBase.toNat ∨ testCodeBase.toNat + memXorBytes.length ≤ ptr.toNat)
  pre := fun ptr p s s0 =>
    Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = p ∧ s0.readReg64 .x1 = ptr) ∗
    Specs.Dsl.pointsToBytes ptr (leBytes64 s)
  post := fun ptr _ s out _ sf =>
    Specs.Dsl.SepProp.pure (sf.readReg64 .x0 = out) ∗
    Specs.Dsl.pointsToBytes ptr (leBytes64 s)

private theorem metaReadable_iff_isLazyFree_false (m : Memory) (a : BitVec 64) :
    m.metaReadable a = true ↔ m.isLazyFree a = false := by
  unfold Mem.metaReadable Mem.isLazyFree
  cases m.cells a with
  | none => simp
  | some c =>
    rcases c with ⟨p, b⟩
    cases p with
    | none => simp
    | some pv => rcases pv with ⟨perm, v⟩; simp [VmMeta.readable]

private theorem pointsToBytes_holds_exact_dom {ptr : BitVec 64} {bs : List (BitVec 8)}
    {h : Specs.Dsl.Heap} (hbound : ptr.toNat + bs.length ≤ 2 ^ 64)
    (hp : (Specs.Dsl.pointsToBytes ptr bs).holds h) :
    ∀ a, (h.phys a = if hlt : (a - ptr).toNat < bs.length then some (.rw (bs[(a - ptr).toNat]'hlt)) else none) ∧
      h.auth = (fun _ => none) ∧ h.frag = (fun _ _ => none) := by
  induction bs generalizing ptr h with
  | nil =>
    have hh : h = Specs.Dsl.Heap.empty := hp
    subst hh; intro a; simp [Specs.Dsl.Heap.empty]
  | cons b rest ih =>
    rcases hp with ⟨h1, h2, hd, rfl, hp1, hp2⟩
    have hh1 : h1 = Specs.Dsl.Heap.singleton ptr b := hp1
    subst hh1
    have hptr1 : (ptr + 1#64).toNat + rest.length ≤ 2 ^ 64 := by
      have hp_lt := ptr.isLt
      simp only [List.length_cons] at hbound
      by_cases hmax : ptr.toNat + 1 < 2 ^ 64
      · have : (ptr + 1#64).toNat = ptr.toNat + 1 := by
          rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        omega
      · have : rest.length = 0 := by omega
        have := (ptr + 1#64).isLt; omega
    have ih2 := ih (ptr := ptr + 1#64) hptr1 hp2
    intro a
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singleton]
      by_cases ha : a = ptr
      · subst ha; simp
      · have hne : (a == ptr) = false := beq_false_of_ne ha
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [(ih2 a).1]
        have hpos : 0 < (a - ptr).toNat := by
          by_cases hz : (a - ptr).toNat = 0
          · exfalso; apply ha
            have h0 : a - ptr = 0#64 := BitVec.eq_of_toNat_eq (by simp [hz])
            rw [← BitVec.sub_add_cancel a ptr, h0, BitVec.zero_add]
          · omega
        have hsub : (a - (ptr + 1#64)).toNat = (a - ptr).toNat - 1 := by
          have h1' : a - (ptr + 1#64) = (a - ptr) - 1#64 := by bv_omega
          rw [h1', BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega))]
          simp only [BitVec.toNat_ofNat]
        by_cases hlt : (a - ptr).toNat < rest.length + 1
        · have hlt' : (a - (ptr + 1#64)).toNat < rest.length := by omega
          simp only [List.length_cons, hlt, hlt', ↓reduceDIte]
          congr 2
          have hidx : (a - ptr).toNat = (a - (ptr + 1#64)).toNat + 1 := by omega
          simp [hidx]
        · have hlt' : ¬ (a - (ptr + 1#64)).toNat < rest.length := by omega
          simp only [List.length_cons, hlt, hlt', ↓reduceDIte]
    · funext γ; dsimp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singleton]
      exact congrFun (ih2 a).2.1 γ
    · funext γ k; dsimp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.singleton]
      exact congrFun (congrFun (ih2 a).2.2 γ) k

private theorem exists_pointsToBytes_heap (ptr : BitVec 64) (bs : List (BitVec 8))
    (hbound : ptr.toNat + bs.length ≤ 2 ^ 64) :
    ∃ h : Specs.Dsl.Heap, (Specs.Dsl.pointsToBytes ptr bs).holds h := by
  induction bs generalizing ptr with
  | nil => exact ⟨Specs.Dsl.Heap.empty, rfl⟩
  | cons b rest ih =>
    have hptr1 : (ptr + 1#64).toNat + rest.length ≤ 2 ^ 64 := by
      have hp_lt := ptr.isLt
      simp only [List.length_cons] at hbound
      by_cases hmax : ptr.toNat + 1 < 2 ^ 64
      · have : (ptr + 1#64).toNat = ptr.toNat + 1 := by
          rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        omega
      · have : rest.length = 0 := by omega
        have := (ptr + 1#64).isLt; omega
    obtain ⟨h2, hp2⟩ := ih (ptr + 1#64) hptr1
    have hdom := pointsToBytes_holds_exact_dom hptr1 hp2
    have hd : (Specs.Dsl.Heap.singleton ptr b).Disjoint h2 := by
      refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun γ m k v hc => ?_⟩
      · by_cases ha : a = ptr
        · subst ha
          right; left
          rw [(hdom a).1]
          have hwrap : (a - (a + 1#64)).toNat = 2 ^ 64 - 1 := by
            have : a - (a + 1#64) = (0#64 : BitVec 64) - 1#64 := by bv_omega
            rw [this]; rfl
          have hnot : ¬ (a - (a + 1#64)).toNat < rest.length := by
            simp only [List.length_cons] at hbound; omega
          simp only [hnot, ↓reduceDIte]
        · left
          simp only [Specs.Dsl.Heap.singleton, beq_eq_false_iff_ne.mpr ha, Bool.false_eq_true, ↓reduceIte]
      · rcases hc with ⟨ha, _⟩ | ⟨_, hf⟩
        · cases ha
        · cases hf
    exact ⟨(Specs.Dsl.Heap.singleton ptr b).union h2,
      Specs.Dsl.Heap.singleton ptr b, h2, hd, rfl, rfl, hp2⟩

private theorem memXorEnc_total_linuxAlloc :
    memXorEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .linuxAlloc
      (CodeBytesLoaded testCodeBase memXorBytes) testCodeBase := by
  refine totalOnSecrets_of_patchRw
    (hpub_vm := fun _ _ h => h)
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_codeBytesLoaded hc)
    (mkLayout := fun _ => (0x3000#64, 0x2000#64))
    (hlayout_ok := fun _ => ⟨by decide, by decide, Or.inr (by decide)⟩)
    (baseMem := fun _ ptr _ => patchRw (mkRxCodeMem testCodeBase memXorBytes) ptr (List.replicate 8 0#8))
    (baseOs := fun _ _ _ => {})
    (baseTpidr := fun _ _ _ => 0#64)
    (mkRegs := fun cenv ptr p _ => ((RegFile.empty.write 30#5 cenv.lr).write 0#5 p).write 1#5 ptr)
    (mkVRegs := fun _ _ _ _ => VRegFile.empty)
    (mkPatches := fun ptr _ s => [(ptr, leBytes64 s)])
    (hbase_wf := fun _ ptr _ _ hvl => by
      have hcode0 := mkRxCodeMem_loaded testCodeBase memXorBytes (by decide)
      have hva0 := mkRxCodeMem_userVa testCodeBase memXorBytes (by decide)
      have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hdisj : ∀ i, i < memXorBytes.length →
          ¬ (((testCodeBase + BitVec.ofNat 64 i) - ptr).toNat < 8) := by
        intro i hi hlt
        have ha : (testCodeBase + BitVec.ofNat 64 i).toNat = testCodeBase.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have htb : testCodeBase.toNat = 0x1000 := rfl
          have hlen : memXorBytes.length = 40 := by decide
          omega
        have hptr_lt : ptr.toNat + 8 ≤ 2 ^ 48 := hvl.1
        have htb : testCodeBase.toNat = 0x1000 := rfl
        have hlen : memXorBytes.length = 40 := by decide
        rw [BitVec.toNat_sub] at hlt
        rcases hvl.2 with h1 | h2 <;> omega
      refine ⟨patchRw_userVaMapped hva0 (by simpa using hvl.1), rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro i hi
      have hc := hcode0 i hi
      have hcell := patchRw_other (m := mkRxCodeMem testCodeBase memXorBytes)
        (addr := ptr) (bs := List.replicate 8 0#8) (a := testCodeBase + BitVec.ofNat 64 i)
        (by rw [List.length_replicate]; exact hdisj i hi)
      exact ⟨by simp only [Mem.perm, hcell]; exact hc.1,
        by simp only [Mem.isLazyFree, hcell]; exact hc.2.1,
        by simp only [Mem.read8, hcell]; exact hc.2.2⟩)
    (hmkRegs_lr := fun _ _ _ _ => by simp [RegFile.read, RegFile.write])
    (hbase_pre := fun _ ptr p _ _ _ _ s _ hvl _ => by
      have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hptr_va : ptr.toNat + 8 ≤ USER_VA_LIMIT := hvl.1
      have hbound : ptr.toNat + (leBytes64 s).length ≤ 2 ^ 64 := by simp [leBytes64]; omega
      obtain ⟨h_buf, hbuf_holds⟩ := exists_pointsToBytes_heap ptr (leBytes64 s) hbound
      have hdom := pointsToBytes_holds_exact_dom hbound hbuf_holds
      have hrw_base : ∀ i, i < (leBytes64 s).length →
          (patchRw (mkRxCodeMem testCodeBase memXorBytes) ptr (List.replicate 8 0#8)).perm
            (ptr + BitVec.ofNat 64 i) = some Perm.rw ∧
          (patchRw (mkRxCodeMem testCodeBase memXorBytes) ptr (List.replicate 8 0#8)).isLazyFree
            (ptr + BitVec.ofNat 64 i) = false := by
        intro i hi
        have hs := patchRw_self (m := mkRxCodeMem testCodeBase memXorBytes) (addr := ptr)
          (bs := List.replicate 8 0#8) (by simp; omega) i (by simp [leBytes64] at hi ⊢; omega)
        exact ⟨hs.1, hs.2.1⟩
      have hself := patchRwBytesOnly_self hbound hrw_base
      have hm_buf : h_buf.Matches (patchRwBytesOnly
          (patchRw (mkRxCodeMem testCodeBase memXorBytes) ptr (List.replicate 8 0#8))
          ptr (leBytes64 s)) := by
        refine ⟨fun a c hc => ?_, dslHeap_ghostValid_of_empty (hdom ptr).2.1 (hdom ptr).2.2⟩
        rw [(hdom a).1] at hc
        split at hc
        · rename_i hlt
          injection hc with heq; subst heq
          have ha_eq : ptr + BitVec.ofNat 64 (a - ptr).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          have hsi := hself (a - ptr).toNat hlt
          rw [ha_eq] at hsi
          exact ⟨hsi.2.2, hsi.1, (metaReadable_iff_isLazyFree_false _ _).mpr hsi.2.1⟩
        · cases hc
      have hd_emp : Specs.Dsl.Heap.empty.Disjoint h_buf := by
        refine ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ h => ?_⟩
        rcases h with ⟨h, _⟩ | ⟨_, h⟩
        · cases h
        · cases h
      have hd_r : h_buf.Disjoint Specs.Dsl.Heap.empty :=
        ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
         fun _ _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h⟩
      refine ⟨Specs.Dsl.emp, h_buf,
        ⟨h_buf, Specs.Dsl.Heap.empty, hd_r, (dslHeap_union_empty h_buf).symm,
          ⟨Specs.Dsl.Heap.empty, h_buf, hd_emp, by cases h_buf; rfl,
            ⟨rfl, by simp [CpuState.readReg64, RegFile.read, RegFile.write],
              by simp [CpuState.readReg64, RegFile.read, RegFile.write]⟩,
            hbuf_holds⟩, rfl⟩,
        by simpa [patchRwBytesOnlyList] using hm_buf⟩)
    (hfiber := fun cenv ptr p s₁ R₁ s0₁ s₂ hvl _ hsat₁ => by
      rcases hsat₁ with ⟨h_tot, ⟨h_pre, h_fr, hd_tot, rfl, hpre₁, hfr₁⟩, hm₁⟩
      rcases hpre₁ with ⟨h_pure, h_buf₁, hd_p, rfl, hpure₁, hbuf₁_holds⟩
      rcases hpure₁ with ⟨rfl, _, _⟩
      have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hptr_va : ptr.toNat + 8 ≤ USER_VA_LIMIT := hvl.1
      have hbound₁ : ptr.toNat + (leBytes64 s₁).length ≤ 2 ^ 64 := by simp [leBytes64]; omega
      have hbound₂ : ptr.toNat + (leBytes64 s₂).length ≤ 2 ^ 64 := by simp [leBytes64]; omega
      have hdom₁ := pointsToBytes_holds_exact_dom hbound₁ hbuf₁_holds
      obtain ⟨h_buf₂, hbuf₂_holds⟩ := exists_pointsToBytes_heap ptr (leBytes64 s₂) hbound₂
      have hdom₂ := pointsToBytes_holds_exact_dom hbound₂ hbuf₂_holds
      have hu_eq : Specs.Dsl.Heap.empty.union h_buf₁ = h_buf₁ := by cases h_buf₁; rfl
      rw [hu_eq] at hd_tot hm₁
      have hm_buf₁ : h_buf₁.Matches s0₁.mem := by
        have hg := (toGroundHeap_matches_iff _ _).mpr hm₁
        rw [toGroundHeap_union] at hg
        exact (toGroundHeap_matches_iff _ _).mp
          (GroundHeap.matches_union_left ((toGroundHeap_disjoint_iff _ _).mpr hd_tot) hg)
      have hm_fr₁ : h_fr.Matches s0₁.mem := by
        have hg := (toGroundHeap_matches_iff _ _).mpr hm₁
        rw [toGroundHeap_union] at hg
        exact (toGroundHeap_matches_iff _ _).mp
          (GroundHeap.matches_union_right ((toGroundHeap_disjoint_iff _ _).mpr hd_tot) hg)
      have hrw₁ : ∀ i, i < (leBytes64 s₂).length →
          s0₁.mem.perm (ptr + BitVec.ofNat 64 i) = some Perm.rw ∧
          s0₁.mem.isLazyFree (ptr + BitVec.ofNat 64 i) = false := by
        intro i hi
        have hsub : ((ptr + BitVec.ofNat 64 i) - ptr).toNat = i := by
          rw [BitVec.add_comm ptr (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        have hlt₁ : ((ptr + BitVec.ofNat 64 i) - ptr).toNat < (leBytes64 s₁).length := by
          simp [leBytes64] at hi ⊢; omega
        have hcell := (hdom₁ (ptr + BitVec.ofNat 64 i)).1
        simp only [hlt₁, ↓reduceDIte] at hcell
        have hm_i := hm_buf₁.1 _ _ hcell
        exact ⟨hm_i.2.1, (metaReadable_iff_isLazyFree_false _ _).mp hm_i.2.2⟩
      have hself₂ := patchRwBytesOnly_self hbound₂ hrw₁
      have hd_buf₂_fr : h_buf₂.Disjoint h_fr := by
        refine ⟨fun a => ?_, fun γ => Or.inl (congrFun (hdom₂ ptr).2.1 γ),
          fun γ k => Or.inl (congrFun (congrFun (hdom₂ ptr).2.2 γ) k), fun γ m k v hc => ?_⟩
        · rw [(hdom₂ a).1]
          split
          · rename_i hlt₂
            have hlt₁ : (a - ptr).toNat < (leBytes64 s₁).length := by simp [leBytes64] at hlt₂ ⊢; omega
            have hc₁ := (hdom₁ a).1; simp only [hlt₁, ↓reduceDIte] at hc₁
            rcases hd_tot.1 a with h1n | h2n | ⟨_, h1r, _⟩
            · rw [hc₁] at h1n; cases h1n
            · exact Or.inr (Or.inl h2n)
            · rw [hc₁] at h1r; cases h1r
          · exact Or.inl rfl
        · rcases hc with ⟨ha, _⟩ | ⟨_, hf⟩
          · rw [congrFun (hdom₂ ptr).2.1 γ] at ha; cases ha
          · rw [congrFun (congrFun (hdom₂ ptr).2.2 γ) k] at hf; cases hf
      have hm_fr₂ : h_fr.Matches (patchRwBytesOnly s0₁.mem ptr (leBytes64 s₂)) := by
        refine patchRwBytesOnly_matches_of_disjoint hm_fr₁ fun a b hfr_a hlt₂ => ?_
        have hlt₁ : (a - ptr).toNat < (leBytes64 s₁).length := by simp [leBytes64] at hlt₂ ⊢; omega
        have hc₁ := (hdom₁ a).1; simp only [hlt₁, ↓reduceDIte] at hc₁
        rcases hd_tot.1 a with h1n | h2n | ⟨_, h1r, _⟩
        · rw [hc₁] at h1n; cases h1n
        · rcases hfr_a with hfr_a | hfr_a <;> (rw [hfr_a] at h2n; cases h2n)
        · rw [hc₁] at h1r; cases h1r
      have hm_buf₂ : h_buf₂.Matches (patchRwBytesOnly s0₁.mem ptr (leBytes64 s₂)) := by
        refine ⟨fun a c hc => ?_, dslHeap_ghostValid_of_empty (hdom₂ ptr).2.1 (hdom₂ ptr).2.2⟩
        rw [(hdom₂ a).1] at hc
        split at hc
        · rename_i hlt
          injection hc with heq; subst heq
          have ha_eq : ptr + BitVec.ofNat 64 (a - ptr).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          have hsi := hself₂ (a - ptr).toNat hlt
          rw [ha_eq] at hsi
          exact ⟨hsi.2.2, hsi.1, (metaReadable_iff_isLazyFree_false _ _).mpr hsi.2.1⟩
        · cases hc
      have hm_tot₂ : (h_buf₂.union h_fr).Matches (patchRwBytesOnly s0₁.mem ptr (leBytes64 s₂)) := by
        refine ⟨fun a c hc => ?_, ?_⟩
        · dsimp only [Specs.Dsl.Heap.union] at hc
          cases hb : h_buf₂.phys a with
          | some c' =>
            rw [hb] at hc; injection hc with heq; subst heq
            exact hm_buf₂.1 a c' hb
          | none =>
            rw [hb] at hc
            exact hm_fr₂.1 a c hc
        · have hau : (h_buf₂.union h_fr).auth = h_fr.auth := by
            funext γ; dsimp only [Specs.Dsl.Heap.union]
            rw [congrFun (hdom₂ ptr).2.1 γ]
          have hfrg : (h_buf₂.union h_fr).frag = h_fr.frag := by
            funext γ k; dsimp only [Specs.Dsl.Heap.union]
            rw [congrFun (congrFun (hdom₂ ptr).2.2 γ) k]
          refine ⟨by rw [hau, hfrg]; exact hm_fr₂.2.1,
            by rw [hfrg]; exact hm_fr₂.2.2.1,
            by rw [hau, hfrg]; exact hm_fr₂.2.2.2⟩
      have hd_emp₂ : Specs.Dsl.Heap.empty.Disjoint h_buf₂ := by
        refine ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ h => ?_⟩
        rcases h with ⟨h, _⟩ | ⟨_, h⟩
        · cases h
        · cases h
      refine ⟨R₁, h_buf₂.union h_fr,
        ⟨h_buf₂, h_fr, hd_buf₂_fr, rfl,
          ⟨Specs.Dsl.Heap.empty, h_buf₂, hd_emp₂, by cases h_buf₂; rfl,
            ⟨rfl, by simp [CpuState.readReg64, RegFile.read, RegFile.write],
              by simp [CpuState.readReg64, RegFile.read, RegFile.write]⟩,
            hbuf₂_holds⟩,
          hfr₁⟩,
        by simpa [patchRwBytesOnlyList] using hm_tot₂⟩)

/-- Positive test 5: memory-buffer secret XOR executing a real `SVC #0` allocator syscall
    (`SYS_mmap` with `len = 0` returning `-EINVAL`, folded into the returned output) satisfies
    `ComputesCT (.armFeatDit .callerEnabled) .linuxAlloc` through `ProofLib.Effects`
    (`step_mem_read_ct_spend` + `step_sys_mmap_zero_einval_ct` + `step_pure_ct` + `step_ret_ct` +
    `computesCt_of_reachesEff_dit`) and `TotalOnSecrets` via `patchRwBytesOnly` /
    `totalOnSecrets_of_patchRw`. -/
theorem test_memXor_computesCt_linuxAlloc :
    ComputesCT (.armFeatDit .callerEnabled) .linuxAlloc
      (CodeBytesLoaded testCodeBase memXorBytes) testCodeBase
      (fun p s => (-EINVAL) ^^^ (p ^^^ s)) memXorEnc := by
  refine computesCt_of_reachesEff_dit_linuxAlloc .callerEnabled .sysvPreserveTpidr
    (CodeBytesLoaded testCodeBase memXorBytes) testCodeBase
    (fun p s => (-EINVAL) ^^^ (p ^^^ s)) memXorEnc
    (frozenDom := addrRangeDom testCodeBase memXorBytes.length)
    (ctx := codeAt testCodeBase memXorBytes)
    memXorEnc_total_linuxAlloc (fun _ h => h)
    (fun _ hc => codeBytesLoaded_frozen hc)
    (fun _ hc => codeBytesLoaded_to_codeAt (by decide) hc) ?_
  intro _ _ _ _ ptr p hvl
  let svcObsEv : Effect :=
    .svcObs SYS_MMAP [p, 0#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, -EINVAL]
  let expectedTrace : List Effect :=
    [.pc testCodeBase, .memRead ptr 8,
      .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64),
      .pc (testCodeBase + 20#64), .pc (testCodeBase + 24#64),
      .pc (testCodeBase + 28#64), svcObsEv,
      .pc (testCodeBase + 32#64), .pc (testCodeBase + 36#64)]
  refine ⟨expectedTrace, true, (fun _ => rfl), (fun h _ => by cases h), ?_, ?_⟩
  · intro e he
    simp only [expectedTrace, svcObsEv, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [isAllocOrNonSvcEffect, isAllocSyscallNr]
  intro s s0 h_pre hentry _ hpre_dsl _
  rcases hpre_dsl with ⟨h_pure, h_buf, hd_p, rfl, ⟨rfl, hx0, hx1⟩, hbuf_holds⟩
  have hcode := hentry.2.2.2.2.1
  have hdit : s0.dit = true := hentry.2.2.1.1
  have hrx_at : ∀ off : Nat, off + 4 ≤ 40 → isRxWord s0.mem (testCodeBase + BitVec.ofNat 64 off) = true :=
    fun off hoff => codeBytesLoaded_isRxWord (off := off) hcode (by simpa [memXorBytes, svcMemXorWords, codeWords, leBytes32] using hoff)
  have hdec0 : Arm64.decode wordLdrX9X1 = some (.ldr .W64 .X64 false .x9 (.Offset .x1 0#64)) := by decide
  have hdec1 : Arm64.decode wordEorX9X0X9 = some (.logicalShift .W64 .EOR .x9 .x0 .x9 .LSL 0) := by decide
  have hdec2 : Arm64.decode wordMovzX1_0 = some (.moveWide .W64 .MOVZ .x1 0#16 0) := by decide
  have hdec3 : Arm64.decode wordMovzX2_3 = some (.moveWide .W64 .MOVZ .x2 3#16 0) := by decide
  have hdec4 : Arm64.decode wordMovzX3_22 = some (.moveWide .W64 .MOVZ .x3 0x22#16 0) := by decide
  have hdec5 : Arm64.decode wordMovzX5_0 = some (.moveWide .W64 .MOVZ .x5 0#16 0) := by decide
  have hdec6 : Arm64.decode wordMovzX8_222 = some (.moveWide .W64 .MOVZ .x8 222#16 0) := by decide
  have hdec7 : Arm64.decode svc0InstrWord = some (.system false 0#16) := by decide
  have hdec8 : Arm64.decode wordEorX0X0X9 = some (.logicalShift .W64 .EOR .x0 .x0 .x9 .LSL 0) := by decide
  have hdec9 : Arm64.decode wordRet = some (.ret .lr) := by decide
  have hexact : GroundHoldsExactBupd (toGroundHeap (Specs.Dsl.Heap.empty.union h_buf))
      (ptsTo ptr .full (leBytes64 s)) := by
    have hu : Specs.Dsl.Heap.empty.union h_buf = h_buf := by cases h_buf; rfl
    rw [hu]
    exact dsl_pointsToBytes_to_exact (by simp [leBytes64]) hbuf_holds
  refine ⟨.discarded, Or.inr rfl, ?_, ptsTo ptr .full (leBytes64 s),
    fun _ rb' => ⌜rb'.x0 = (-EINVAL) ^^^ (p ^^^ s)⌝ ∗ ptsTo ptr .full (leBytes64 s),
    fun _ _ => inferInstance, hexact, ?_, ?_⟩
  · intro pc0 hpc0
    have hmem_off :
        pc0 = testCodeBase + BitVec.ofNat 64 0 ∨ pc0 = testCodeBase + BitVec.ofNat 64 4 ∨
        pc0 = testCodeBase + BitVec.ofNat 64 8 ∨ pc0 = testCodeBase + BitVec.ofNat 64 12 ∨
        pc0 = testCodeBase + BitVec.ofNat 64 16 ∨ pc0 = testCodeBase + BitVec.ofNat 64 20 ∨
        pc0 = testCodeBase + BitVec.ofNat 64 24 ∨ pc0 = testCodeBase + BitVec.ofNat 64 28 ∨
        pc0 = testCodeBase + BitVec.ofNat 64 32 ∨ pc0 = testCodeBase + BitVec.ofNat 64 36 := by
      simp only [expectedTrace, svcObsEv, List.mem_cons, List.not_mem_nil, or_false, false_or,
        reduceCtorEq] at hpc0
      rcases hpc0 with h | h | h | h | h | h | h | h | h | h <;> (injection h with h; subst h)
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    rcases hmem_off with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨hrx_at 0 (by decide), fun inst hf => ?_⟩
      have h0 := (codeBytesLoaded_fetchWord (off := 0) (w := wordLdrX9X1) hcode (by decide) (by decide) (by decide)).trans hdec0
      rw [h0] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
    · refine ⟨hrx_at 4 (by decide), fun inst hf => ?_⟩
      have h1 := (codeBytesLoaded_fetchWord (off := 4) (w := wordEorX9X0X9) hcode (by decide) (by decide) (by decide)).trans hdec1
      rw [h1] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
    · refine ⟨hrx_at 8 (by decide), fun inst hf => ?_⟩
      have h2 := (codeBytesLoaded_fetchWord (off := 8) (w := wordMovzX1_0) hcode (by decide) (by decide) (by decide)).trans hdec2
      rw [h2] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
    · refine ⟨hrx_at 12 (by decide), fun inst hf => ?_⟩
      have h3 := (codeBytesLoaded_fetchWord (off := 12) (w := wordMovzX2_3) hcode (by decide) (by decide) (by decide)).trans hdec3
      rw [h3] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
    · refine ⟨hrx_at 16 (by decide), fun inst hf => ?_⟩
      have h4 := (codeBytesLoaded_fetchWord (off := 16) (w := wordMovzX3_22) hcode (by decide) (by decide) (by decide)).trans hdec4
      rw [h4] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
    · refine ⟨hrx_at 20 (by decide), fun inst hf => ?_⟩
      have h5 := (codeBytesLoaded_fetchWord (off := 20) (w := wordMovzX5_0) hcode (by decide) (by decide) (by decide)).trans hdec5
      rw [h5] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
    · refine ⟨hrx_at 24 (by decide), fun inst hf => ?_⟩
      have h6 := (codeBytesLoaded_fetchWord (off := 24) (w := wordMovzX8_222) hcode (by decide) (by decide) (by decide)).trans hdec6
      rw [h6] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
    · refine ⟨hrx_at 28 (by decide), fun inst hf => ?_⟩
      have h7 := (codeBytesLoaded_fetchWord (off := 28) (w := svc0InstrWord) hcode (by decide) (by decide) (by decide)).trans hdec7
      rw [h7] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
    · refine ⟨hrx_at 32 (by decide), fun inst hf => ?_⟩
      have h8 := (codeBytesLoaded_fetchWord (off := 32) (w := wordEorX0X0X9) hcode (by decide) (by decide) (by decide)).trans hdec8
      rw [h8] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
    · refine ⟨hrx_at 36 (by decide), fun inst hf => ?_⟩
      have h9 := (codeBytesLoaded_fetchWord (off := 36) (w := wordRet) hcode (by decide) (by decide) (by decide)).trans hdec9
      rw [h9] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
  · rw [hdit]
    let rb0 := MachineRegs.ofState s0
    let rb1 := rb0.writeReg64 .x9 s
    let rb2 := rb1.writeReg64 .x9 (p ^^^ s)
    let rb3 := rb2.writeReg64 .x1 0#64
    let rb4 := rb3.writeReg64 .x2 MMAP_PROT_RW
    let rb5 := rb4.writeReg64 .x3 MMAP_FLAGS_PRIVATE_ANON
    let rb6 := rb5.writeReg64 .x5 0#64
    let rb7 := rb6.writeReg64 .x8 SYS_MMAP
    let rb8 : MachineRegs := { rb7 with x0 := -EINVAL }
    let rb9 := rb8.writeReg64 .x0 ((-EINVAL) ^^^ (p ^^^ s))
    have hrb0_x1 : rb0.x1 = ptr := hx1
    have hrb1_x0 : rb1.x0 = p := hx0
    have hrb1_x9 : rb1.x9 = s := rfl
    have hrb7_x0 : rb7.x0 = p := hx0
    have hrb7_x2 : rb7.x2 = MMAP_PROT_RW := rfl
    have hrb7_x3 : rb7.x3 = MMAP_FLAGS_PRIVATE_ANON := rfl
    have hrb8_x0 : rb8.x0 = -EINVAL := rfl
    have hrb8_x9 : rb8.x9 = p ^^^ s := rfl
    have had0 : evalMemReadAddr? testCodeBase (.ldr .W64 .X64 false .x9 (.Offset .x1 0#64)) rb0 =
        some (ptr, 8) := by
      simp only [evalMemReadAddr?, evalAddrModePure, MemWidth.bytes]
      change some (rb0.x1 + 0#64, 8) = some (ptr, 8)
      rw [hrb0_x1, BitVec.add_zero]
    have hfin0 : evalMemReadFinish? testCodeBase (.ldr .W64 .X64 false .x9 (.Offset .x1 0#64)) rb0 (leBytes64 s) =
        some (testCodeBase + 4#64, rb1) := by
      change some (testCodeBase + 4#64,
        (applyAddrWritebackPure rb0 (evalAddrModePure rb0 (.Offset .x1 0#64)).2).writeReg .W64 .x9
          (decodeMemSizedPure .X64 false (leBytes64 s) 0)) = _
      simp only [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure,
        word64OfBytesLE_leBytes64, MachineRegs.writeReg]
      rfl
    have heff0 : evalMemReadEff? testCodeBase (.ldr .W64 .X64 false .x9 (.Offset .x1 0#64)) rb0 =
        some [.memRead ptr 8] := by
      simp only [evalMemReadEff?, evalAddrModePure, MemWidth.bytes]
      change some [Effect.memRead (rb0.x1 + 0#64) 8] = some [Effect.memRead ptr 8]
      rw [hrb0_x1, BitVec.add_zero]
    have hs0 := step_mem_read_ct_spend (onExit := fun _ _ => False) (dq := .full) (dqDit := .discarded)
      (ct0 := []) (by decide) hdec0 rfl had0 (by simp [leBytes64]) hfin0 heff0 (by decide)
    have heval1 : evalPureInstr? (testCodeBase + 4#64) (.logicalShift .W64 .EOR .x9 .x0 .x9 .LSL 0) rb1 =
        some (testCodeBase + 8#64, rb2) := by
      change some (evalLogicalShiftPure (testCodeBase + 4#64) .W64 .EOR .x9 .x0 .x9 .LSL 0 rb1) = _
      simp only [evalLogicalShiftPure, evalLogicalPure, applyOptPState,
        shiftVal, shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
        Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ↓reduceIte]
      change some (testCodeBase + 4#64 + 4#64, rb1.writeReg64 .x9 (rb1.x0 ^^^ rb1.x9)) = _
      rw [hrb1_x0, hrb1_x9]; rfl
    have hs1 := step_pure_ct (onExit := fun _ _ => False) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .memRead ptr 8]) (by decide) hdec1 heval1
      (by decide) (execInstPure_dit_of_isPureAluBranch (by decide))
    have hs2 := step_movz_ct (onExit := fun _ _ => False) (pc := testCodeBase + 8#64) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .memRead ptr 8, .pc (testCodeBase + 4#64)])
      (rb := rb2) (by decide) hdec2
    have hs3 := step_movz_ct (onExit := fun _ _ => False) (pc := testCodeBase + 12#64) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .memRead ptr 8, .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64)])
      (rb := rb3) (by decide) hdec3
    have hs4 := step_movz_ct (onExit := fun _ _ => False) (pc := testCodeBase + 16#64) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .memRead ptr 8, .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64)])
      (rb := rb4) (by decide) hdec4
    have hs5 := step_movz_ct (onExit := fun _ _ => False) (pc := testCodeBase + 20#64) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .memRead ptr 8, .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64)])
      (rb := rb5) (by decide) hdec5
    have hs6 := step_movz_ct (onExit := fun _ _ => False) (pc := testCodeBase + 24#64) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .memRead ptr 8, .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64)])
      (rb := rb6) (by decide) hdec6
    have hs7 := step_sys_mmap_zero_einval_ct (onExit := fun _ _ => False) (pc := testCodeBase + 28#64)
      (rb := rb7) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .memRead ptr 8, .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
        .pc (testCodeBase + 24#64)])
      (by decide) rfl rfl (Or.inl rfl) (Or.inl rfl) rfl
    have heval8 : evalPureInstr? (testCodeBase + 32#64) (.logicalShift .W64 .EOR .x0 .x0 .x9 .LSL 0) rb8 =
        some (testCodeBase + 36#64, rb9) := by
      change some (evalLogicalShiftPure (testCodeBase + 32#64) .W64 .EOR .x0 .x0 .x9 .LSL 0 rb8) = _
      simp only [evalLogicalShiftPure, evalLogicalPure, applyOptPState,
        shiftVal, shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
        Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ↓reduceIte]
      change some (testCodeBase + 32#64 + 4#64, rb8.writeReg64 .x0 (rb8.x0 ^^^ rb8.x9)) = _
      rw [hrb8_x0, hrb8_x9]; rfl
    have hs8 := step_pure_ct (onExit := fun _ _ => False) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .memRead ptr 8, .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
        .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64), svcObsEv])
      (by decide) hdec8 heval8 (by decide) (execInstPure_dit_of_isPureAluBranch (by decide))
    have hs9 := step_ret_ct (onExit := fun _ _ => False) (pc := testCodeBase + 36#64) (dq := .discarded)
      (ct0 := [.pc testCodeBase, .memRead ptr 8, .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
        .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64), svcObsEv, .pc (testCodeBase + 32#64)])
      (rb := rb9) (by decide) hdec9
    have hret_pc : rb9.readReg64 .lr = rb0.x30 := rfl
    have htr7 :
        ([Effect.pc testCodeBase, Effect.memRead ptr 8, Effect.pc (testCodeBase + 4#64),
          Effect.pc (testCodeBase + 8#64), Effect.pc (testCodeBase + 12#64),
          Effect.pc (testCodeBase + 16#64), Effect.pc (testCodeBase + 20#64),
          Effect.pc (testCodeBase + 24#64)] ++
          [Effect.pc (testCodeBase + 28#64),
           Effect.svcObs SYS_MMAP [rb7.x0, 0#64, rb7.x2, rb7.x3, 0#64, 0#64, -EINVAL]]) =
        [Effect.pc testCodeBase, Effect.memRead ptr 8, Effect.pc (testCodeBase + 4#64),
          Effect.pc (testCodeBase + 8#64), Effect.pc (testCodeBase + 12#64),
          Effect.pc (testCodeBase + 16#64), Effect.pc (testCodeBase + 20#64),
          Effect.pc (testCodeBase + 24#64), Effect.pc (testCodeBase + 28#64), svcObsEv] := by
      simp only [svcObsEv, hrb7_x0, hrb7_x2, hrb7_x3, List.cons_append, List.nil_append]
    rw [List.nil_append] at hs0
    rw [htr7] at hs7
    rw [hret_pc] at hs9
    let frCommon : AtomSep.SepProp :=
      ptsTo ptr .full (leBytes64 s) ∗ memSpent 8 ∗ syscallTraceIgnored ∗ memCreditsUnbounded
    have h9 : ReachesEff (fun _ _ => False) (testCodeBase + 36#64)
        (codeAt (testCodeBase + 36#64) (codeWords [wordRet]) ∗
          (effectsIgnored ∗ ctTraceOwn ([.pc testCodeBase, .memRead ptr 8, .pc (testCodeBase + 4#64),
            .pc (testCodeBase + 8#64), .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64),
            .pc (testCodeBase + 20#64), .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64),
            svcObsEv, .pc (testCodeBase + 32#64)]) ∗ ditOwn .discarded true) ∗ regsOwn rb9 ∗ frCommon)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ((effectsIgnored ∗ ctTraceOwn expectedTrace ∗ ditOwn .discarded true) ∗ regsOwn rb9) ∗ frCommon) := by
      refine ReachesEff.conseq ?_ (hs9.frame frCommon) (fun _ => Entails.refl _)
      rw [codeAt_codeWords_cons (by decide), show codeWords [] = [] from rfl, codeAt_nil]
      sep_perm
    have h8 := ReachesEff.bind_at (hs8.frame (codeAt (testCodeBase + 36#64) (codeWords [wordRet]) ∗ frCommon))
      (ReachesEff.conseq (by sep_perm) h9 (fun _ => Entails.refl _))
    have h7 := ReachesEff.bind_at (hs7.frame (codeAt (testCodeBase + 32#64) (codeWords [wordEorX0X0X9, wordRet]) ∗ frCommon))
      (ReachesEff.conseq (by rw [codeAt_codeWords_cons (by decide)]; sep_perm) h8 (fun _ => Entails.refl _))
    have h6 := ReachesEff.bind_at (hs6.frame (codeAt (testCodeBase + 28#64) (codeWords [svc0InstrWord, wordEorX0X0X9, wordRet]) ∗ frCommon))
      (ReachesEff.conseq (by rw [codeAt_codeWords_cons (by decide)]; sep_perm) h7 (fun _ => Entails.refl _))
    have h5 := ReachesEff.bind_at (hs5.frame (codeAt (testCodeBase + 24#64) (codeWords [wordMovzX8_222, svc0InstrWord, wordEorX0X0X9, wordRet]) ∗ frCommon))
      (ReachesEff.conseq (by rw [codeAt_codeWords_cons (by decide)]; sep_perm) h6 (fun _ => Entails.refl _))
    have h4 := ReachesEff.bind_at (hs4.frame (codeAt (testCodeBase + 20#64) (codeWords [wordMovzX5_0, wordMovzX8_222, svc0InstrWord, wordEorX0X0X9, wordRet]) ∗ frCommon))
      (ReachesEff.conseq (by rw [codeAt_codeWords_cons (by decide)]; sep_perm) h5 (fun _ => Entails.refl _))
    have h3 := ReachesEff.bind_at (hs3.frame (codeAt (testCodeBase + 16#64) (codeWords [wordMovzX3_22, wordMovzX5_0, wordMovzX8_222, svc0InstrWord, wordEorX0X0X9, wordRet]) ∗ frCommon))
      (ReachesEff.conseq (by rw [codeAt_codeWords_cons (by decide)]; sep_perm) h4 (fun _ => Entails.refl _))
    have h2 := ReachesEff.bind_at (hs2.frame (codeAt (testCodeBase + 12#64) (codeWords [wordMovzX2_3, wordMovzX3_22, wordMovzX5_0, wordMovzX8_222, svc0InstrWord, wordEorX0X0X9, wordRet]) ∗ frCommon))
      (ReachesEff.conseq (by rw [codeAt_codeWords_cons (by decide)]; sep_perm) h3 (fun _ => Entails.refl _))
    have h1 := ReachesEff.bind_at (hs1.frame (codeAt (testCodeBase + 8#64) (codeWords [wordMovzX1_0, wordMovzX2_3, wordMovzX3_22, wordMovzX5_0, wordMovzX8_222, svc0InstrWord, wordEorX0X0X9, wordRet]) ∗ frCommon))
      (ReachesEff.conseq (by rw [codeAt_codeWords_cons (by decide)]; sep_perm) h2 (fun _ => Entails.refl _))
    have h0 := ReachesEff.bind_at (hs0.frame (codeAt (testCodeBase + 4#64) (codeWords [wordEorX9X0X9, wordMovzX1_0, wordMovzX2_3, wordMovzX3_22, wordMovzX5_0, wordMovzX8_222, svc0InstrWord, wordEorX0X0X9, wordRet]) ∗ syscallTraceIgnored ∗ memCreditsUnbounded))
      (ReachesEff.conseq (by rw [codeAt_codeWords_cons (by decide)]; dsimp only [frCommon]; sep_perm) h1 (fun _ => Entails.refl _))
    refine ReachesEff.conseq ?_ h0 (fun pc' => ?_)
    · rw [memXorBytes, svcMemXorWords, codeAt_codeWords_cons (by decide)]
      unfold ctUnboundedCtx
      have hsp := memCreditsUnbounded_split 8
      conv => lhs; rw [hsp]
      sep_perm
    · refine Entails.trans ?_ (sepExists_intro _ rb9)
      have hcs : AtomSep.CalleeSavedPreserved rb0 rb9 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hres : rb9.x0 = (-EINVAL) ^^^ (p ^^^ s) := rfl
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hpc' => ?_
      refine pure_sepConj_intro_left ⟨hpc', hcs, fun h => nomatch h⟩ ?_
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _)
        (sepConj_mono (pure_sepConj_intro_left hres (Entails.refl _)) (Entails.refl _)))
      dsimp only [frCommon]; unfold ctUnboundedCtx; sep_perm
  · intro sf h_post _ _ _ _ _ _ hpost_at
    obtain ⟨hres, hbuf_at⟩ := GroundHoldsAt.pure_sep_elim hpost_at
    have hbuf_emp : GroundHoldsAt sf h_post (ptsTo ptr .full (leBytes64 s) ∗ AtomSep.emp) :=
      hbuf_at.entails (by rw [sepConj_emp]; exact Entails.refl _)
    obtain ⟨h_dsl, h_rem, _, hsub, hdsl_pts, _⟩ := peel_ptsTo_full_to_pointsToBytes hbuf_emp
    have hsub_dsl : (toGroundHeap h_dsl).Sub h_post :=
      GroundHeap.sub_trans (gh_sub_union_left (toGroundHeap h_dsl) h_rem) hsub
    refine ⟨h_dsl, hsub_dsl, Specs.Dsl.Heap.empty, h_dsl,
      ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
       fun _ _ _ _ hc => by
         rcases hc with ⟨ha, _⟩ | ⟨_, hf⟩
         · cases ha
         · cases hf⟩,
      by cases h_dsl; rfl, ⟨rfl, hres⟩, hdsl_pts⟩

/-! ## 7. Test 6: `ElfLib.computesCt` & `ElfLib.rustComputesCt` + `entryInRx_of_fastHasRxSegment` -/

private def u16le (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 n, BitVec.ofNat 8 (n >>> 8)]

private def u32le (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 n, BitVec.ofNat 8 (n >>> 8),
   BitVec.ofNat 8 (n >>> 16), BitVec.ofNat 8 (n >>> 24)]

private def u64le (n : Nat) : List (BitVec 8) :=
  u32le n ++ u32le (n >>> 32)

private def mkPhdr (pType pFlags pOffset pVaddr pFilesz pMemsz pAlign : Nat) : List (BitVec 8) :=
  u32le pType ++ u32le pFlags ++ u64le pOffset ++ u64le pVaddr ++
  u64le pVaddr ++ u64le pFilesz ++ u64le pMemsz ++ u64le pAlign

private def mkShdr (shName shType shFlags shAddr shOffset shSize shLink shInfo shAddralign shEntsize : Nat) :
    List (BitVec 8) :=
  u32le shName ++ u32le shType ++ u64le shFlags ++ u64le shAddr ++
  u64le shOffset ++ u64le shSize ++ u32le shLink ++ u32le shInfo ++
  u64le shAddralign ++ u64le shEntsize

private def mkSym (stName stInfo stOther stShndx stValue stSize : Nat) : List (BitVec 8) :=
  u32le stName ++ [BitVec.ofNat 8 stInfo, BitVec.ofNat 8 stOther] ++
  u16le stShndx ++ u64le stValue ++ u64le stSize

private def bytesOfAscii (s : String) : List (BitVec 8) :=
  s.toList.map fun c => BitVec.ofNat 8 c.toNat

private def ctRustMangled : String := "_RNvCs1234_6widget10ct_add_u64"
private def ctRustPath    : String := "widget::ct_add_u64"

private def ctStrtab : List (BitVec 8) :=
  [0#8] ++ bytesOfAscii "ct_add_u64" ++ [0#8] ++ bytesOfAscii ctRustMangled ++ [0#8]

private def ctOffRust : Nat := 1 + "ct_add_u64".length + 1

private def ctSymtab : List (BitVec 8) :=
  mkSym 0 0 0 0 0 0 ++
  mkSym 1 0x12 0 1 0x401080 8 ++
  mkSym ctOffRust 0x12 0 1 0x401090 8

/-- Minimal static AArch64 ELF64 binary with one `Perm.rx` `PT_LOAD` segment at `0x401000`
    (`0x1000` bytes) placing `ADD X0, X0, X1; RET` at `0x401080` (`ct_add_u64`) and `0x401090`
    (`widget::ct_add_u64`). -/
private def sampleCtElfBytes : List (BitVec 8) :=
  let ehdr : List (BitVec 8) :=
    [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8] ++
    List.replicate 8 0#8 ++
    u16le 2 ++ u16le 183 ++ u32le 1 ++
    u64le 0x401080 ++ u64le 64 ++ u64le 0x1000 ++
    u32le 0 ++ u16le 64 ++ u16le 56 ++ u16le 1 ++
    u16le 64 ++ u16le 3 ++ u16le 0
  let phdr := mkPhdr 1 5 0 0x401000 0x1000 0x1000 0x1000
  let padBeforeCode := List.replicate (0x80 - (ehdr.length + phdr.length)) 0#8
  let padBetween := List.replicate 8 0#8
  let padAfterCode := List.replicate (0x1000 - 0x98) 0#8
  let symOff : Nat := 0x1000 + 3 * 64
  let strOff : Nat := symOff + ctSymtab.length
  let shdrs :=
    mkShdr 0 0 0 0 0 0 0 0 0 0 ++
    mkShdr 0 2 0 0 symOff ctSymtab.length 2 1 8 24 ++
    mkShdr 0 3 0 0 strOff ctStrtab.length 0 0 1 0
  ehdr ++ phdr ++ padBeforeCode ++ addRetBytes ++ padBetween ++ addRetBytes ++
    padAfterCode ++ shdrs ++ ctSymtab ++ ctStrtab

private def sampleCtRxSeg : FastSegDesc :=
  { start := 0x401000#64, perm := Perm.rx, regionSize := 0x1000,
    fileStart := 0, fileLen := 0x1000, padLen := 0, nonAnonLen := 0x1000 }

private def sampleCtElfDesc : FastElfDesc :=
  { entry := 0x401080#64
    phdrVaddr := 0x401040#64
    phent := 56
    phnum := 1
    segments := [sampleCtRxSeg]
    brkStart := 0x402000#64 }

private def sampleCtElfLib : Specs.Dsl.ElfLib := ⟨sampleCtElfBytes⟩

section
set_option maxRecDepth 65536

private theorem sampleCtElf_fastCheck_ok :
    fastCheckElfDesc sampleCtElfBytes sampleCtElfDesc = true :=
  Eq.refl true

private theorem sampleCtElf_hasRx :
    fastHasRxSegment sampleCtElfBytes 0x401000 0x1000 = true :=
  Eq.refl true

private theorem sampleCtElf_cSym :
    fastCheckUniqueSym sampleCtElfBytes (bytesOfAscii "ct_add_u64") 0x401080#64 = true :=
  Eq.refl true

private theorem sampleCtElf_rustSym :
    fastCheckRustSym sampleCtElfBytes ctRustPath 0x401090#64 = true :=
  Eq.refl true

private theorem sampleCtElf_rx_bytes_80 :
    ((FastSegDesc.toBytes sampleCtElfBytes sampleCtRxSeg).drop 0x80).take 8 = addRetBytes :=
  Eq.refl addRetBytes

private theorem sampleCtElf_rx_bytes_90 :
    ((FastSegDesc.toBytes sampleCtElfBytes sampleCtRxSeg).drop 0x90).take 8 = addRetBytes :=
  Eq.refl addRetBytes

private theorem elfCodeLoaded_addRet_computesCt {img : ElfImage} {entry : BitVec 64} {off : Nat}
    (hparse : ElfImage.parse sampleCtElfBytes = .ok img)
    (hseg : ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ reg.start = 0x401000#64 ∧
      reg.bytes.length = 0x1000 ∧ (reg.bytes.drop off).take 8 = addRetBytes)
    (hentry_eq : entry = 0x401000#64 + BitVec.ofNat 64 off)
    (hoff_hi : off + 8 ≤ 0x1000)
    (halign : entry.toNat % 4 = 0) :
    ComputesCT (.armFeatDit .callerEnabled) .noSyscalls (ElfCodeLoaded img) entry
      (fun p s => p + s) regPairEnc := by
  obtain ⟨reg, hreg_mem, hreg_rx, hreg_start, hreg_len, hreg_slice⟩ := hseg
  have hslice_loaded : ∀ m, ElfCodeLoaded img m → CodeBytesLoaded entry addRetBytes m := by
    intro m hm i hi
    have hc := hm reg hreg_mem (Or.inl hreg_rx) (off + i) (by simp [addRetBytes, leBytes32] at hi; omega)
    have hadd : entry + BitVec.ofNat 64 i = reg.start + BitVec.ofNat 64 (off + i) := by
      rw [hentry_eq, hreg_start, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]
    refine ⟨hreg_rx ▸ hc.1, hc.2.1, ?_⟩
    rw [hc.2.2]
    have hget : ((reg.bytes.drop off).take 8)[i]'(by simp [hreg_len]; simp [addRetBytes, leBytes32] at hi; omega) =
        reg.bytes[off + i]'(by simp [addRetBytes, leBytes32] at hi; omega) := by
      simp [List.getElem_take, List.getElem_drop]
    rw [← hget]
    exact congrArg (fun l => l.getD i 0#8) hreg_slice |> fun heq => by
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < ((reg.bytes.drop off).take 8).length by simp [hreg_len]; simp [addRetBytes, leBytes32] at hi; omega),
        List.getElem?_eq_getElem hi] using heq
  -- Build a witness memory satisfying `ElfCodeLoaded img` for `TotalOnSecrets`:
  let mkElfMem : Memory :=
    ⟨fun a =>
      match img.segments.find? (fun r => (r.perm == Perm.rx || r.perm == Perm.ro) &&
          decide (r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length)) with
      | some r => some (some (r.perm, {}), r.bytes.getD (a.toNat - r.start.toNat) 0#8)
      | none => none⟩
  have hsegs_single : img.segments = [reg] := by
    -- From `fastCheckElfDesc`, `img.segments` has length 1!
    obtain ⟨syms, hparse_desc⟩ := ElfImage.exists_parse_of_fastCheckDesc sampleCtElf_fastCheck_ok
    rw [hparse] at hparse_desc
    injection hparse_desc with himg_eq
    subst himg_eq
    cases hreg_mem with
    | head => rfl
    | tail _ h => cases h
  have hmem_elf : ElfCodeLoaded img mkElfMem := by
    intro r hr hrxro i hi
    rw [hsegs_single] at hr
    cases hr with
    | tail _ h => cases h
    | head =>
      have ha_nat : (reg.start + BitVec.ofNat 64 i).toNat = reg.start.toNat + i := by
        rw [hreg_start, BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [BitVec.toNat_ofNat]; omega
      have hpred : ((reg.perm == Perm.rx || reg.perm == Perm.ro) &&
          decide (reg.start.toNat ≤ (reg.start + BitVec.ofNat 64 i).toNat ∧
            (reg.start + BitVec.ofNat 64 i).toNat < reg.start.toNat + reg.bytes.length)) = true := by
        rw [ha_nat, hreg_rx]; simp [hi]
      have hcell : mkElfMem.cells (reg.start + BitVec.ofNat 64 i) =
          some (some (reg.perm, {}), reg.bytes[i]'hi) := by
        dsimp only [mkElfMem]
        simp only [hsegs_single, List.find?_cons, hpred]
        simp [ha_nat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact ⟨by simp [Mem.perm, hcell], by simp [Mem.isLazyFree, hcell], by simp [Mem.read8, hcell]⟩
  have hmem_va : Specs.Dsl.UserVaMapped mkElfMem := by
    intro a hmap
    dsimp only [Mem.perm, mkElfMem] at hmap
    rw [hsegs_single] at hmap
    cases hf : List.find? _ [reg] with
    | none => rw [hf] at hmap; cases hmap
    | some r =>
      have hp := List.find?_some hf
      have hrm := List.mem_of_find?_eq_some hf
      cases hrm with
      | tail _ h => cases h
      | head =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        have : 0x401000 + 0x1000 ≤ USER_VA_LIMIT := by decide
        rw [hreg_start, hreg_len] at hp
        have : (0x401000#64 : BitVec 64).toNat = 0x401000 := by decide
        omega
  have htotal : regPairEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .noSyscalls (ElfCodeLoaded img) entry := by
    refine totalOnSecrets_of_patchRw
      (hpub_vm := fun _ _ _ => rfl)
      (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_elfCodeLoaded hc)
      (mkLayout := fun _ => (0x2000#64, ()))
      (hlayout_ok := fun _ => ⟨by decide, trivial⟩)
      (baseMem := fun _ _ _ => mkElfMem)
      (baseOs := fun _ _ _ => {})
      (baseTpidr := fun _ _ _ => 0#64)
      (mkRegs := fun cenv _ p s => ((RegFile.empty.write 30#5 cenv.lr).write 0#5 p).write 1#5 s)
      (mkVRegs := fun _ _ _ _ => VRegFile.empty)
      (mkPatches := fun _ _ _ => [])
      (hbase_wf := fun _ _ _ _ _ => ⟨hmem_va, rfl, rfl, rfl, rfl, rfl, hmem_elf⟩)
      (hmkRegs_lr := fun _ _ _ _ => by simp [RegFile.read, RegFile.write])
      (hbase_pre := fun _ _ p _ _ _ _ s _ _ _ => by
        refine ⟨Specs.Dsl.emp, Specs.Dsl.Heap.empty,
          ⟨Specs.Dsl.Heap.empty, Specs.Dsl.Heap.empty, ?_, rfl, ?_, rfl⟩,
          dslHeap_empty_matches _⟩
        · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
            fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩
        · exact ⟨rfl, by simp [CpuState.readReg64, RegFile.read, RegFile.write],
            by simp [CpuState.readReg64, RegFile.read, RegFile.write]⟩)
      (hfiber := fun cenv _ p _ R₁ s0₁ s₂ _ _ hsat₁ => by
        rcases hsat₁ with ⟨h_tot, ⟨h_pre, h_fr, hd, rfl, ⟨rfl, _, _⟩, hfr₁⟩, hm₁⟩
        refine ⟨R₁, h_fr,
          ⟨Specs.Dsl.Heap.empty, h_fr, hd, by cases h_fr; rfl,
            ⟨rfl, by simp [CpuState.readReg64, RegFile.read, RegFile.write],
              by simp [CpuState.readReg64, RegFile.read, RegFile.write]⟩, hfr₁⟩,
          by have : Specs.Dsl.Heap.empty.union h_fr = h_fr := by cases h_fr; rfl
             rwa [this] at hm₁⟩)
  refine computesCt_of_reachesEff_dit .callerEnabled .noSyscalls
    (pureMemEnvRefines_ofProgram Program.noSyscalls) .sysvPreserveTpidr
    (ElfCodeLoaded img) entry (fun p s => p + s) regPairEnc
    (frozenDom := addrRangeDom entry addRetBytes.length)
    (ctx := codeAt entry addRetBytes)
    htotal (fun _ h => h)
    (fun m hc => codeBytesLoaded_frozen (hslice_loaded m hc))
    (fun m hc => codeBytesLoaded_to_codeAt (by decide) (hslice_loaded m hc)) ?_
  intro _ _ _ _ _ p _
  refine ⟨[.pc entry, .pc (entry + 4#64)], true, (fun _ => rfl), (fun h _ => by cases h),
    (fun _ e he => by simp at he; rcases he with rfl | rfl <;> rfl), ?_⟩
  intro s s0 h_pre hentry _ hpre_dsl _
  rcases hpre_dsl with ⟨rfl, hx0, hx1⟩
  have hcode := hslice_loaded s0.mem hentry.2.2.2.2.1
  have hdit : s0.dit = true := hentry.2.2.1.1
  have hrx0 : isRxWord s0.mem entry = true := by
    simpa using codeBytesLoaded_isRxWord (off := 0) hcode (by decide)
  have hrx4 : isRxWord s0.mem (entry + 4#64) = true := by
    simpa using codeBytesLoaded_isRxWord (off := 4) hcode (by decide)
  have halign4 : (entry + 4#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hf0 : fetchMemStatic s0.mem entry = some (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) := by
    simpa using (codeBytesLoaded_fetchWord (off := 0) (w := wordAddX0X0X1) hcode (by decide) (by simpa using halign) (by decide)).trans (by decide)
  have hf4 : fetchMemStatic s0.mem (entry + 4#64) = some (.ret .lr) := by
    simpa using (codeBytesLoaded_fetchWord (off := 4) (w := wordRet) hcode (by decide) (by simpa using halign4) (by decide)).trans (by decide)
  refine ⟨.discarded, Or.inr rfl, ?_, AtomSep.emp, fun _ rb' => ⌜rb'.x0 = p + s⌝,
    fun _ _ => inferInstance, by simpa using GroundHoldsExactBupd.emp, ?_, ?_⟩
  · intro pc0 hpc0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc0
    rcases hpc0 with h | h <;> (injection h with h; subst h)
    · exact ⟨hrx0, fun inst hf => by rw [hf0] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
    · exact ⟨hrx4, fun inst hf => by rw [hf4] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩⟩
  · rw [hdit]
    have hstep := addRet_reachesEff (base := entry) halign (MachineRegs.ofState s0) .discarded []
    have hfr := ReachesEff.frame (syscallTraceIgnored ∗ memCreditsUnbounded) hstep
    refine ReachesEff.conseq ?_ hfr (fun pc' => ?_)
    · unfold ctUnboundedCtx; rw [emp_sepConj]; sep_perm
    · refine Entails.trans ?_ (sepExists_intro _ ((MachineRegs.ofState s0).writeReg64 .x0 ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1)))
      have hcs := calleeSaved_write_x0 (MachineRegs.ofState s0) ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1)
      have hres : ((MachineRegs.ofState s0).writeReg64 .x0 ((MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1)).x0 = p + s := by
        change (MachineRegs.ofState s0).x0 + (MachineRegs.ofState s0).x1 = p + s
        rw [show (MachineRegs.ofState s0).x0 = s0.readReg64 .x0 from rfl,
          show (MachineRegs.ofState s0).x1 = s0.readReg64 .x1 from rfl, hx0, hx1]
      rw [List.nil_append, sepConj_assoc]
      refine pure_sepConj_elim_left fun hpc' => ?_
      refine pure_sepConj_intro_left ⟨hpc', hcs, fun h => nomatch h⟩ ?_
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (pure_sepConj_intro_left hres (Entails.refl _)))
      unfold ctUnboundedCtx; sep_perm
  · intro sf h_post _ _ _ _ _ _ hpost_at
    have hres := GroundHoldsAt.pure_elim hpost_at
    exact ⟨Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
      ⟨rfl, hres⟩⟩

/-- Positive test 6a: `ElfLib.computesCt` proved via `elfLib_computesCt_of_fastCheck` +
    `entryInRx_of_fastHasRxSegment` + `ProofLib.Effects`. -/
theorem test_sampleCtElf_computesCt :
    sampleCtElfLib.computesCt (.armFeatDit .callerEnabled) .noSyscalls
      "ct_add_u64" (fun p s => p + s) regPairEnc := by
  obtain ⟨syms, hparse⟩ := ElfImage.exists_parse_of_fastCheckDesc sampleCtElf_fastCheck_ok
  have hseg : ∃ reg ∈ ({ sampleCtElfDesc.toElfImage sampleCtElfBytes with symbols := syms }).segments,
      reg.perm = Perm.rx ∧ reg.start = 0x401000#64 ∧
      reg.bytes.length = 0x1000 ∧ (reg.bytes.drop 0x80).take 8 = addRetBytes := by
    refine ⟨_, List.mem_cons_self .., rfl, rfl, by decide, ?_⟩
    simpa [FastElfDesc.toElfImage, FastSegDesc.toRegion, sampleCtElfDesc] using sampleCtElf_rx_bytes_80
  have hct := elfCodeLoaded_addRet_computesCt (entry := 0x401080#64) (off := 0x80)
    hparse hseg (by decide) (by decide) (by decide)
  exact elfLib_computesCt_of_fastCheck hparse sampleCtElf_cSym sampleCtElf_hasRx
    (by decide) (by decide) (by decide) hct

/-- Positive test 6b: `ElfLib.rustComputesCt` proved via `elfLib_rustComputesCt_of_fastCheck` +
    `entryInRx_of_fastHasRxSegment` + `ProofLib.Effects`. -/
theorem test_sampleCtElf_rustComputesCt :
    sampleCtElfLib.rustComputesCt (.armFeatDit .callerEnabled) .noSyscalls
      ctRustPath (fun p s => p + s) regPairEnc := by
  obtain ⟨syms, hparse⟩ := ElfImage.exists_parse_of_fastCheckDesc sampleCtElf_fastCheck_ok
  have hseg : ∃ reg ∈ ({ sampleCtElfDesc.toElfImage sampleCtElfBytes with symbols := syms }).segments,
      reg.perm = Perm.rx ∧ reg.start = 0x401000#64 ∧
      reg.bytes.length = 0x1000 ∧ (reg.bytes.drop 0x90).take 8 = addRetBytes := by
    refine ⟨_, List.mem_cons_self .., rfl, rfl, by decide, ?_⟩
    simpa [FastElfDesc.toElfImage, FastSegDesc.toRegion, sampleCtElfDesc] using sampleCtElf_rx_bytes_90
  have hct := elfCodeLoaded_addRet_computesCt (entry := 0x401090#64) (off := 0x90)
    hparse hseg (by decide) (by decide) (by decide)
  exact elfLib_rustComputesCt_of_fastCheck hparse sampleCtElf_rustSym sampleCtElf_hasRx
    (by decide) (by decide) (by decide) hct

/-- Positive test 6c: `ElfLib.uniqueSubroutineCt` proved via `elfLib_uniqueSubroutineCt_of_fastCheck`
    + `entryInRx_of_fastHasRxSegment` + `ProofLib.Effects`. -/
theorem test_sampleCtElf_uniqueSubroutineCt :
    sampleCtElfLib.uniqueSubroutineCt (.armFeatDit .callerEnabled) .noSyscalls
      "ct_add_u64" regPairEnc.validLayout (regPairEnc.toSpec (fun p s => p + s)) := by
  obtain ⟨syms, hparse⟩ := ElfImage.exists_parse_of_fastCheckDesc sampleCtElf_fastCheck_ok
  have hseg : ∃ reg ∈ ({ sampleCtElfDesc.toElfImage sampleCtElfBytes with symbols := syms }).segments,
      reg.perm = Perm.rx ∧ reg.start = 0x401000#64 ∧
      reg.bytes.length = 0x1000 ∧ (reg.bytes.drop 0x80).take 8 = addRetBytes := by
    refine ⟨_, List.mem_cons_self .., rfl, rfl, by decide, ?_⟩
    simpa [FastElfDesc.toElfImage, FastSegDesc.toRegion, sampleCtElfDesc] using sampleCtElf_rx_bytes_80
  have hct := elfCodeLoaded_addRet_computesCt (entry := 0x401080#64) (off := 0x80)
    hparse hseg (by decide) (by decide) (by decide)
  exact elfLib_uniqueSubroutineCt_of_fastCheck hparse sampleCtElf_cSym sampleCtElf_hasRx
    (by decide) (by decide) (by decide) hct.2

/-- Boundary test: `fastHasRxSegment` returns `false` when the queried bounds exceed the `Perm.rx`
    segment length. -/
theorem test_fastHasRxSegment_oob_false :
    fastHasRxSegment sampleCtElfBytes 0x401000 0x2000 = false :=
  Eq.refl false

end

/-! ## 8. Boundary & Sanity Tests (`patchRwBytesOnly` & `exists_validMmapAddr_avoiding_ranges`) -/

/-- Boundary test: `patchRwBytesOnly` preserves `LinuxVmPub.ofState` identically while leaving
    `Perm.rx` and unmapped (`none`) cells completely untouched (never converting `rx` or `none`
    into `rw`). -/
theorem test_patchRwBytesOnly_preserves_linuxVmPub_and_nonRw (s : State) :
    let m' := patchRwBytesOnly (mkRxCodeMem 0x1000#64 [0x11#8, 0x22#8]) 0x1000#64 [0xaa#8, 0xbb#8, 0xcc#8]
    LinuxVmPub.ofState { s with mem := patchRwBytesOnly s.mem 0x2000#64 [0xde#8, 0xad#8] } =
      LinuxVmPub.ofState s ∧
    m'.perm 0x1000#64 = some Perm.rx ∧
    m'.read8 0x1000#64 = 0x11#8 ∧
    m'.perm 0x1002#64 = none := by
  refine ⟨patchRwBytesOnly_linuxVmPub s 0x2000#64 [0xde#8, 0xad#8], ?_, ?_, ?_⟩
  · rw [patchRwBytesOnly_perm]; decide
  · have hne : (mkRxCodeMem 0x1000#64 [0x11#8, 0x22#8]).perm 0x1000#64 ≠ some Perm.rw := by decide
    have hc := patchRwBytesOnly_cells_nonRw (addr := 0x1000#64) (bs := [0xaa#8, 0xbb#8, 0xcc#8]) hne
    simp only [Mem.read8, hc]; decide
  · rw [patchRwBytesOnly_perm]; decide

/-- Boundary test: `exists_validMmapAddr_avoiding_ranges` guarantees a clean `PAGE_SIZE`-aligned
    `ValidMmapAddr` avoiding multiple ranges including one near the top of user VA space. -/
theorem test_exists_validMmapAddr_avoiding_ranges :
    ∃ base : BitVec 64,
      AsmCore.ValidMmapAddr USER_VA_LIMIT (Mem.empty : Memory) base 4096 ∧
      (base.toNat + 4096 ≤ 0x400000 ∨ 0x500000 ≤ base.toNat) ∧
      (base.toNat + 4096 ≤ 0x7fff00000000 ∨ 0x7fff00100000 ≤ base.toNat) := by
  let ranges : List (Nat × Nat) := [(0x400000, 0x500000), (0x7fff00000000, 0x7fff00100000)]
  obtain ⟨base, hvalid, hdisj⟩ := exists_validMmapAddr_avoiding_ranges
    (vaLimit := USER_VA_LIMIT) (size := 4096) (m := (Mem.empty : Memory)) ranges
    (by decide) (by decide) (by decide) (by decide) (fun _ _ => rfl)
  exact ⟨base, hvalid,
    hdisj (0x400000, 0x500000) (by simp [ranges]),
    hdisj (0x7fff00000000, 0x7fff00100000) (by simp [ranges])⟩

end ProofLib.Testing.Effects.SubroutineCtBridgeTests
