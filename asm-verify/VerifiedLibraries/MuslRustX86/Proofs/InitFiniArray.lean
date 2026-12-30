/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.CrtContract
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import ProofLib.X86.Sep.Tactics
import ProofLib.X86.Lowering.Placement
import ProofLib.X86.SymExec.StepShapes

/-!
# Verified 1-Entry `.init_array` / `.fini_array` Runtime Loops (`VerifiedLibraries.MuslRustX86.Proofs.InitFiniArray`)

Proves `libc_exit_fini_fnSpecAt_one` (`__libc_exit_fini` with a 1-entry `.fini_array`) and
`libc_start_init_fnSpecAt_one` (`__libc_start_init` with a 1-entry `.init_array`), as linked into
static Rust `x86_64-unknown-linux-musl` executables (`crtbegin.o` `__do_init` / `__do_fini`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Indirect Memory-Operand Call Helper (`call *(%reg)`) -/

private theorem elim_agreeExcept_zero_ifa {rb' : X86Regs} {P Q : X86.SepProp} :
    (P ∗ (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb' rbF⌝ ∗
      X86.regsOwn rbF) ∗ Q) ⊢ (P ∗ X86.regsOwn rb' ∗ Q) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepExists_elim fun _ =>
    X86.pure_sepConj_elim_left fun hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl))

private theorem read64_of_leBytes_ifa {m : X86.Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have hlen : (AsmCore.leBytes64 v).length = 8 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
              show 16 + (i - 8 - 8) = i by omega]
      · by_cases c3 : i < 32
        · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases c4 : i < 40
          · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
                  show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases c5 : i < 48
            · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                    show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                    show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                    show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases c6 : i < 56
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem step_call_mem64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac} {fnAddr : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.mem { base := some base, disp := 0#64 }), bs.length)) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let newRsp := rb.readReg64 .rsp - 8#64
    let ptrAddr := rb.readReg64 base
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 ptrAddr q fnAddr ∗ X86.ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = fnAddr⌝ ∗
        X86.regsOwn (rb.writeReg64 .rsp newRsp) ∗
        X86.ptsToU64 ptrAddr q fnAddr ∗ X86.retSlot newRsp nextRip) := by
  intro nextRip newRsp ptrAddr
  have hlen8 : (AsmCore.leBytes64 nextRip).length = 8 := by simp [AsmCore.leBytes64]
  have hraw := X86.Reaches.step_mem_read_write_uninit
    (cfg := cfg) (pc := pc) (nextPc := fnAddr) (readAddr := ptrAddr) (writeAddr := newRsp)
    (bs := bs) (inst := .callInd (.mem { base := some base, disp := 0#64 }))
    (rb := rb) (rb' := rb.writeReg64 .rsp newRsp) (q := q)
    (readBs := AsmCore.leBytes64 fnAddr) (bsNew := AsmCore.leBytes64 nextRip)
    (ug := 0#16) (uf := RFlagsMask.none)
    hext hpos hle15 hdec fun s hrun hrip hrb hcr hread hcw => by
      subst hrb; subst hrip
      have hcr8 : s.mem.canRead ptrAddr 8 = true := hcr
      have hr64 : s.mem.read64 ptrAddr = fnAddr := read64_of_leBytes_ifa hread
      have hcw8 : s.mem.canWrite newRsp 8 = true := hcw
      have hres : X86.execInstPure (.callInd (.mem { base := some base, disp := 0#64 })) bs.length s =
          EvalResult.pure (((s.setMem (s.mem.writeBytes newRsp (AsmCore.leBytes64 nextRip))).writeReg64
            .rsp newRsp).setRip fnAddr) := by
        dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
          readOpSize, writeOpSize, OpSize.bytes]
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        have hcr8' : s.mem.canRead (s.readReg64 base) 8 = true := hcr8
        have hr64' : s.mem.read64 (s.readReg64 base) = fnAddr := hr64
        have hcw8' : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hcw8
        simp only [hcr8', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr64', hcw8',
          mem_write64_eq_writeBytes]
        rfl
      dsimp only; rw [hres]
      have hlen264 : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 := by rw [hlen8]; decide
      exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
        fun a => mem_writeBytes_anon _ _ _ a,
        mem_writeBytes_in _ _ _ hlen264,
        fun a hout => mem_writeBytes_cells_out _ _ _ hlen264 hout,
        rfl, rfl, rfl, rfl, rfl⟩
  rw [hlen8] at hraw
  exact X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ifa) hraw

/-! ## 2. Shared Stage Helpers & 1-Entry `__libc_exit_fini` (`libc_exit_fini_fnSpecAt_one`) -/

private theorem bv64_sub_k_add_8_ifa (x : BitVec 64) (k : Nat) :
    (x - BitVec.ofNat 64 (k + 8)) + 8#64 = x - BitVec.ofNat 64 k := by
  rw [← bv64_sub_sub_8, BitVec.sub_add_cancel]

private theorem stage_bind_ifa {cfg : RunCfg} {pc nextPc : BitVec 64} {R Q F Pre : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hstep : X86.Reaches cfg pc R (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Pre ⊢ (R ∗ F))
    (hcont : X86.Reaches cfg nextPc (Q ∗ F) post) :
    X86.Reaches cfg pc Pre post :=
  X86.Reaches.bind_at (X86.Reaches.conseq hpre (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame F hstep)) hcont

private theorem rflags_writeReg64_ifa (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags_ifa (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem computeAdd_df_ifa (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeAdd sz a b c df).2.df = df := by simp [computeAdd]

private theorem computeSub_df_ifa (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeSub sz a b c df).2.df = df := by simp [computeSub]

private theorem step_ifa_prologue {cfg : RunCfg} {C : X86.SepProp} [X86.SepPersistent C]
    {base rsp : BitVec 64} {rb : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hrsp : rb.readReg64 .rsp = rsp)
    (hc0 : C ⊢ X86.codeAt base [0x55#8])
    (hc1 : C ⊢ X86.codeAt (base + 1#64) [0x53#8])
    (hc2 : C ⊢ X86.codeAt (base + 2#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8]) :
    let rb3 := (rb.writeReg64 .rsp (rsp - 24#64)).setRFlags
      (computeSub .Q64 (rsp - 16#64) 8#64 false rb.rflags.df).2
    X86.Reaches cfg base
      (C ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ C ∗ X86.regsOwn rb3 ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx)) := by
  intro rb3
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  let rb1 := rb.writeReg64 .rsp rsp1
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x55#8] ∗ X86.regsOwn rb ∗ X86.ptsToUninit rsp1 8)
      (fun pc' => ⌜pc' = base + 1#64⌝ ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb)
      (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h; rw [hrsp] at h; exact h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rsp rsp2
  have hs1 : X86.Reaches cfg (base + 1#64)
      (X86.codeAt (base + 1#64) [0x53#8] ∗ X86.regsOwn rb1 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = base + 2#64⌝ ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 1#64) (bs := [0x53#8]) (src := .rbx) (rb := rb1)
      (hext _) (by decide) (by decide) rfl
    have hsp : rb1.readReg64 .rsp - 8#64 = rsp2 := hr2
    have hrbx : rb1.readReg64 .rbx = rb.readReg64 .rbx := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hsp, hrbx, bv64_add_ofNat] at h; exact h
  refine step_bind hc1 hs1 (by sep_perm) ?_
  have hs2 : X86.Reaches cfg (base + 2#64)
      (X86.codeAt (base + 2#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 2#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb2) (hext _) (by decide) (by decide) rfl
    have hsp0 : rb2.readReg64 .rsp = rsp2 := rfl
    have hrb2_eq : (rb2.writeReg64 .rsp rsp3).setRFlags (computeSub .Q64 rsp2 8#64 false rb2.rflags.df).2 = rb3 := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hsp0, hr3, hrb2_eq, bv64_add_ofNat] at h; exact h
  refine step_bind hc2 hs2 (by sep_perm) ?_
  exact X86.Reaches.mono_post (fun _ => by sep_perm) (X86.Reaches.refl cfg (base + 6#64) _)

private theorem step_exit_fini_one_iter1_call {cfg : RunCfg} {pl : LinkPlacement} {C : X86.SepProp}
    [X86.SepPersistent C] {base rsp fnAddr : BitVec 64} {qArr : Dfrac} {rb3 : X86Regs}
    {s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 t6 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hpl : MuslRustX86ExitPlacementCore pl)
    (hOne : pl.symAddr "__fini_array_end" = pl.symAddr "__fini_array_start" + 8#64)
    (hLt : pl.symAddr "__fini_array_start" < pl.symAddr "__fini_array_end")
    (hrsp3 : rb3.readReg64 .rsp = rsp - 24#64)
    (hdf3 : rb3.rflags.df = false)
    (hchk1 : checkGotWindow7 .gotpcrel (base + 9#64) (pl.codeTargetBase (.sym "__fini_array_end" true))
      (pl.gotSlot (.sym "__fini_array_end" true)) (-4) 0x48#8 0x8b#8 0x1d#8 s0 s1 s2 s3 s4 s5 s6 = true)
    (hchk2 : checkGotWindow7 .gotpcrel (base + 16#64) (pl.codeTargetBase (.sym "__fini_array_start" true))
      (pl.gotSlot (.sym "__fini_array_start" true)) (-4) 0x48#8 0x8b#8 0x2d#8 t0 t1 t2 t3 t4 t5 t6 = true)
    (hc6 : C ⊢ X86.codeAt (base + 6#64) [s0, s1, s2, s3, s4, s5, s6])
    (hc13 : C ⊢ X86.codeAt (base + 13#64) [t0, t1, t2, t3, t4, t5, t6])
    (hc20 : C ⊢ X86.codeAt (base + 20#64) [0x48#8, 0x39#8, 0xeb#8])
    (hc23 : C ⊢ X86.codeAt (base + 23#64) [0x76#8, 0x0a#8])
    (hc25 : C ⊢ X86.codeAt (base + 25#64) [0x48#8, 0x83#8, 0xeb#8, 0x08#8])
    (hc29 : C ⊢ X86.codeAt (base + 29#64) [0x31#8, 0xc0#8])
    (hc31 : C ⊢ X86.codeAt (base + 31#64) [0xff#8, 0x13#8]) :
    X86.Reaches cfg (base + 6#64)
      (C ∗ GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
        X86.regsOwn rb3 ∗
        X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗
        X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = fnAddr⌝ ∗
        (∃ₛ rb9 : X86Regs,
          ⌜rb9.readReg64 .rsp = rsp - 32#64 ∧
           rb9.readReg64 .rbx = pl.symAddr "__fini_array_start" ∧
           rb9.readReg64 .rbp = pl.symAddr "__fini_array_start" ∧
           rb9.rflags.df = false ∧
           rb9.readReg64 .r12 = rb3.readReg64 .r12 ∧
           rb9.readReg64 .r13 = rb3.readReg64 .r13 ∧
           rb9.readReg64 .r14 = rb3.readReg64 .r14 ∧
           rb9.readReg64 .r15 = rb3.readReg64 .r15⌝ ∗
          X86.regsOwn rb9) ∗
        C ∗ GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
        X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗
        X86.retSlot (rsp - 32#64) (base + 33#64)) := by
  let rEnd : RelocSite := { offset := 0x9, kind := .gotpcrel, target := .sym "__fini_array_end" true, addend := -4 }
  let rStart : RelocSite := { offset := 0x10, kind := .gotpcrel, target := .sym "__fini_array_start" true, addend := -4 }
  have hEndCode : pl.codeTargetBase rEnd.target = pl.symAddr "__fini_array_end" := by
    simp [rEnd, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.fini_array_end_def]
  let rb4 := rb3.writeReg64 .rbx (pl.symAddr "__fini_array_end")
  have hs3 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [s0, s1, s2, s3, s4, s5, s6] ∗
        GotSlotFrozen pl (.sym "__fini_array_end" true) ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗
        GotSlotFrozen pl (.sym "__fini_array_end" true) ∗ X86.regsOwn rb4) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 6) (r := rEnd)
      (a0 := 0x48#8) (a2 := 0x1d#8) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
      (dst := .rbx) (rb := rb3) (hext _) rfl hpl.fini_array_end_def rfl rfl (by decide) (by decide)
      decode_lea_rbx_rip decode_mov_rbx_rip decode_mov_rbx_imm32s hchk1
    rw [hEndCode] at h; exact h
  refine step_bind hc6 hs3 (by sep_perm) ?_
  have hStartCode : pl.codeTargetBase rStart.target = pl.symAddr "__fini_array_start" := by
    simp [rStart, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.fini_array_start_def]
  let rb5 := rb4.writeReg64 .rbp (pl.symAddr "__fini_array_start")
  have hs4 : X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) [t0, t1, t2, t3, t4, t5, t6] ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true) ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 20#64⌝ ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true) ∗ X86.regsOwn rb5) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 13) (r := rStart)
      (a0 := 0x48#8) (a2 := 0x2d#8) (s0 := t0) (s1 := t1) (s2 := t2) (s3 := t3) (s4 := t4) (s5 := t5) (s6 := t6)
      (dst := .rbp) (rb := rb4) (hext _) rfl hpl.fini_array_start_def rfl rfl (by decide) (by decide)
      decode_lea_rbp_rip decode_mov_rbp_rip decode_mov_rbp_imm32s hchk2
    rw [hStartCode] at h; exact h
  refine step_bind hc13 hs4 (by sep_perm) ?_
  let rb6 := rb5.setRFlags (computeSub .Q64 (pl.symAddr "__fini_array_end") (pl.symAddr "__fini_array_start") false rb5.rflags.df).2
  have hs5 : X86.Reaches cfg (base + 20#64)
      (X86.codeAt (base + 20#64) [0x48#8, 0x39#8, 0xeb#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 23#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 20#64)
      (bs := [0x48#8, 0x39#8, 0xeb#8]) (lhs := .rbx) (rhs := .rbp) (rb := rb5)
      (hext _) (by decide) (by decide) rfl
    have h5a : rb5.readReg64 .rbx = pl.symAddr "__fini_array_end" := rfl
    have h5b : rb5.readReg64 .rbp = pl.symAddr "__fini_array_start" := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h5a, h5b, bv64_add_ofNat] at h; exact h
  refine step_bind hc20 hs5 (by sep_perm) ?_
  have hjbe1 : evalCond .be rb6.rflags = false := by
    change evalCond .be (computeSub .Q64 (pl.symAddr "__fini_array_end") (pl.symAddr "__fini_array_start") false rb5.rflags.df).2 = false
    rw [evalCond_jbe_subFlags]
    have hnot : ¬ (pl.symAddr "__fini_array_end" ≤ pl.symAddr "__fini_array_start") := by
      intro hle
      have h1 : (pl.symAddr "__fini_array_start").toNat < (pl.symAddr "__fini_array_end").toNat := hLt
      have h2 : (pl.symAddr "__fini_array_end").toNat ≤ (pl.symAddr "__fini_array_start").toNat := hle
      omega
    simp [hnot]
  have hs6 : X86.Reaches cfg (base + 23#64)
      (X86.codeAt (base + 23#64) [0x76#8, 0x0a#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 25#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 23#64) (disp := 0xa#64)
      (bs := [0x76#8, 0x0a#8]) (cc := .be) (rb := rb6) (hext _) (by decide) (by decide) rfl
    simp only [List.length_cons, List.length_nil, hjbe1, Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat] at h; exact h
  refine step_bind hc23 hs6 (by sep_perm) ?_
  have hSubEnd : pl.symAddr "__fini_array_end" - 8#64 = pl.symAddr "__fini_array_start" := by
    rw [hOne, BitVec.add_sub_cancel]
  let rb7 := (rb6.writeReg64 .rbx (pl.symAddr "__fini_array_start")).setRFlags
    (computeSub .Q64 (pl.symAddr "__fini_array_end") 8#64 false rb6.rflags.df).2
  have hs7 : X86.Reaches cfg (base + 25#64)
      (X86.codeAt (base + 25#64) [0x48#8, 0x83#8, 0xeb#8, 0x08#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 29#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 25#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xeb#8, 0x08#8]) (r := .rbx) (rb := rb6) (hext _) (by decide) (by decide) rfl
    have hr6 : rb6.readReg64 .rbx = pl.symAddr "__fini_array_end" := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr6, hSubEnd, bv64_add_ofNat] at h; exact h
  refine step_bind hc25 hs7 (by sep_perm) ?_
  refine step_bind_exists_pure hc29 (step_xor_reg32_self (cfg := cfg) (pc := base + 29#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb7) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb8 hag8 => ?_
  have hr8sp : rb8.readReg64 .rsp = rsp - 24#64 := by rw [agreeExcept_af_regs hag8]; exact hrsp3
  have hr8bx : rb8.readReg64 .rbx = pl.symAddr "__fini_array_start" := by rw [agreeExcept_af_regs hag8]; rfl
  have hr8bp : rb8.readReg64 .rbp = pl.symAddr "__fini_array_start" := by rw [agreeExcept_af_regs hag8]; rfl
  have hr8df : rb8.rflags.df = false := by rw [agreeExcept_af_df hag8]; exact hdf3
  let rb9 := rb8.writeReg64 .rsp (rsp - 32#64)
  have hCall : X86.Reaches cfg (base + 31#64)
      (X86.codeAt (base + 31#64) [0xff#8, 0x13#8] ∗ X86.regsOwn rb8 ∗
        X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗ X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = fnAddr⌝ ∗ X86.regsOwn rb9 ∗
        X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗ X86.retSlot (rsp - 32#64) (base + 33#64)) := by
    have h := step_call_mem64 (cfg := cfg) (pc := base + 31#64) (bs := [0xff#8, 0x13#8])
      (base := .rbx) (rb := rb8) (q := qArr) (fnAddr := fnAddr)
      (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr8sp, hr8bx, bv64_sub_sub_8 rsp 24, bv64_add_ofNat] at h; exact h
  rw [bv64_add_ofNat]
  refine step_bind hc31 hCall (by sep_perm) ?_
  have hcond : rb9.readReg64 .rsp = rsp - 32#64 ∧
      rb9.readReg64 .rbx = pl.symAddr "__fini_array_start" ∧
      rb9.readReg64 .rbp = pl.symAddr "__fini_array_start" ∧
      rb9.rflags.df = false ∧
      rb9.readReg64 .r12 = rb3.readReg64 .r12 ∧ rb9.readReg64 .r13 = rb3.readReg64 .r13 ∧
      rb9.readReg64 .r14 = rb3.readReg64 .r14 ∧ rb9.readReg64 .r15 = rb3.readReg64 .r15 :=
    ⟨rfl, hr8bx, hr8bp, hr8df,
     by change rb8.readReg64 .r12 = _; rw [agreeExcept_af_regs hag8]; rfl,
     by change rb8.readReg64 .r13 = _; rw [agreeExcept_af_regs hag8]; rfl,
     by change rb8.readReg64 .r14 = _; rw [agreeExcept_af_regs hag8]; rfl,
     by change rb8.readReg64 .r15 = _; rw [agreeExcept_af_regs hag8]; rfl⟩
  let Pex : X86Regs → X86.SepProp := fun rb9 =>
    ⌜rb9.readReg64 .rsp = rsp - 32#64 ∧
     rb9.readReg64 .rbx = pl.symAddr "__fini_array_start" ∧
     rb9.readReg64 .rbp = pl.symAddr "__fini_array_start" ∧
     rb9.rflags.df = false ∧
     rb9.readReg64 .r12 = rb3.readReg64 .r12 ∧ rb9.readReg64 .r13 = rb3.readReg64 .r13 ∧
     rb9.readReg64 .r14 = rb3.readReg64 .r14 ∧ rb9.readReg64 .r15 = rb3.readReg64 .r15⌝ ∗
    X86.regsOwn rb9
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl cfg fnAddr _)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.regsOwn rb9 ∗ (⌜pc' = fnAddr⌝ ∗ C ∗
        GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
        X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗
        X86.retSlot (rsp - 32#64) (base + 33#64)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.pure_sepConj_intro_left hcond X86.Entails.rfl) (X86.sepExists_intro Pex rb9))) ?_
  sep_perm

private theorem step_exit_fini_one_iter2_and_epilogue {cfg : RunCfg} {C : X86.SepProp}
    [X86.SepPersistent C] {base rsp tgt startAddr savedRbx savedRbp : BitVec 64} {rb10 : X86Regs}
    {j0 j1 j2 j3 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hr10sp : rb10.readReg64 .rsp = rsp - 24#64)
    (hr10bx : rb10.readReg64 .rbx = startAddr)
    (hr10bp : rb10.readReg64 .rbp = startAddr)
    (hTgt : (base + 48#64) + (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64 = tgt)
    (hc20 : C ⊢ X86.codeAt (base + 20#64) [0x48#8, 0x39#8, 0xeb#8])
    (hc23 : C ⊢ X86.codeAt (base + 23#64) [0x76#8, 0x0a#8])
    (hc33 : C ⊢ X86.codeAt (base + 33#64) [0xeb#8, 0xf1#8])
    (hc35 : C ⊢ X86.codeAt (base + 35#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc39 : C ⊢ X86.codeAt (base + 39#64) [0x31#8, 0xc0#8])
    (hc41 : C ⊢ X86.codeAt (base + 41#64) [0x5b#8])
    (hc42 : C ⊢ X86.codeAt (base + 42#64) [0x5d#8])
    (hc43 : C ⊢ X86.codeAt (base + 43#64) [0xe9#8, j0, j1, j2, j3]) :
    X86.Reaches cfg (base + 33#64)
      (C ∗ X86.regsOwn rb10 ∗ X86.ptsToU64 (rsp - 16#64) .full savedRbx ∗
        X86.ptsToU64 (rsp - 8#64) .full savedRbp)
      (fun pc' => ⌜pc' = tgt⌝ ∗
        (∃ₛ rb15 : X86Regs,
          ⌜rb15.readReg64 .rsp = rsp ∧ rb15.rflags.df = rb10.rflags.df ∧
           rb15.readReg64 .rbx = savedRbx ∧ rb15.readReg64 .rbp = savedRbp ∧
           rb15.readReg64 .r12 = rb10.readReg64 .r12 ∧ rb15.readReg64 .r13 = rb10.readReg64 .r13 ∧
           rb15.readReg64 .r14 = rb10.readReg64 .r14 ∧ rb15.readReg64 .r15 = rb10.readReg64 .r15⌝ ∗
          X86.regsOwn rb15) ∗
        C ∗ X86.ptsToU64 (rsp - 16#64) .full savedRbx ∗
        X86.ptsToU64 (rsp - 8#64) .full savedRbp) := by
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  have hrsp32 : rsp3 + 8#64 = rsp2 := bv64_sub_k_add_8_ifa rsp 16
  have hrsp21 : rsp2 + 8#64 = rsp1 := bv64_sub_k_add_8_ifa rsp 8
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  -- 33: jmp 20
  have hsJmp : X86.Reaches cfg (base + 33#64)
      (X86.codeAt (base + 33#64) [0xeb#8, 0xf1#8] ∗ X86.regsOwn rb10)
      (fun pc' => ⌜pc' = base + 20#64⌝ ∗ X86.regsOwn rb10) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 33#64) (disp := 0xfffffffffffffff1#64)
      (bs := [0xeb#8, 0xf1#8]) (rb := rb10) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [BitVec.add_assoc, BitVec.add_assoc] at h
    have h20 : (33#64 : BitVec 64) + (BitVec.ofNat 64 (0 + 1 + 1) + 0xfffffffffffffff1#64) = 20#64 := rfl
    rw [h20] at h; exact h
  refine step_bind hc33 hsJmp (by sep_perm) ?_
  -- 20: cmp rbx, rbp
  let rb11 := rb10.setRFlags (computeSub .Q64 startAddr startAddr false rb10.rflags.df).2
  have hsCmp2 : X86.Reaches cfg (base + 20#64)
      (X86.codeAt (base + 20#64) [0x48#8, 0x39#8, 0xeb#8] ∗ X86.regsOwn rb10)
      (fun pc' => ⌜pc' = base + 23#64⌝ ∗ X86.regsOwn rb11) := by
    have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 20#64)
      (bs := [0x48#8, 0x39#8, 0xeb#8]) (lhs := .rbx) (rhs := .rbp) (rb := rb10)
      (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr10bx, hr10bp, bv64_add_ofNat] at h; exact h
  refine step_bind hc20 hsCmp2 (by sep_perm) ?_
  -- 23: jbe 35 (taken)
  have hjbe2 : evalCond .be rb11.rflags = true := by
    change evalCond .be (computeSub .Q64 startAddr startAddr false rb10.rflags.df).2 = true
    rw [evalCond_jbe_subFlags]; simp
  have hsJbe2 : X86.Reaches cfg (base + 23#64)
      (X86.codeAt (base + 23#64) [0x76#8, 0x0a#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 35#64⌝ ∗ X86.regsOwn rb11) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 23#64) (disp := 0xa#64)
      (bs := [0x76#8, 0x0a#8]) (cc := .be) (rb := rb11) (hext _) (by decide) (by decide) rfl
    simp only [List.length_cons, List.length_nil, hjbe2, ↓reduceIte, bv64_add_ofNat] at h; exact h
  refine step_bind hc23 hsJbe2 (by sep_perm) ?_
  -- 35: add rsp, 8
  let rb12 := (rb11.writeReg64 .rsp rsp2).setRFlags (computeAdd .Q64 rsp3 8#64 false rb11.rflags.df).2
  have hsAdd : X86.Reaches cfg (base + 35#64)
      (X86.codeAt (base + 35#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 39#64⌝ ∗ X86.regsOwn rb12) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 35#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb11) (hext _) (by decide) (by decide) rfl
    have hr11sp : rb11.readReg64 .rsp = rsp3 := hr10sp
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr11sp, hrsp32, bv64_add_ofNat] at h; exact h
  refine step_bind hc35 hsAdd (by sep_perm) ?_
  -- 39: xor eax, eax
  refine step_bind_exists_pure hc39 (step_xor_reg32_self (cfg := cfg) (pc := base + 39#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb12) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb13 hag13 => ?_
  -- 41: pop rbx; 42: pop rbp
  let rb14 := (rb13.writeReg64 .rsp rsp1).writeReg64 .rbx savedRbx
  have hsPop1 : X86.Reaches cfg (base + 41#64)
      (X86.codeAt (base + 41#64) [0x5b#8] ∗ X86.regsOwn rb13 ∗ X86.ptsToU64 rsp2 .full savedRbx)
      (fun pc' => ⌜pc' = base + 42#64⌝ ∗ X86.regsOwn rb14 ∗ X86.ptsToU64 rsp2 .full savedRbx) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 41#64) (bs := [0x5b#8]) (dst := .rbx) (rb := rb13)
      (q := .full) (v := savedRbx) (hext _) (by decide) (by decide) rfl
    have hr13sp : rb13.readReg64 .rsp = rsp2 := by rw [agreeExcept_af_regs hag13]; rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr13sp, hrsp21, bv64_add_ofNat] at h; exact h
  rw [bv64_add_ofNat]
  refine step_bind hc41 hsPop1 (by sep_perm) ?_
  let rb15 := (rb14.writeReg64 .rsp rsp).writeReg64 .rbp savedRbp
  have hsPop2 : X86.Reaches cfg (base + 42#64)
      (X86.codeAt (base + 42#64) [0x5d#8] ∗ X86.regsOwn rb14 ∗ X86.ptsToU64 rsp1 .full savedRbp)
      (fun pc' => ⌜pc' = base + 43#64⌝ ∗ X86.regsOwn rb15 ∗ X86.ptsToU64 rsp1 .full savedRbp) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 42#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb14)
      (q := .full) (v := savedRbp) (hext _) (by decide) (by decide) rfl
    have hr14sp : rb14.readReg64 .rsp = rsp1 := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr14sp, hrsp10, bv64_add_ofNat] at h; exact h
  refine step_bind hc42 hsPop2 (by sep_perm) ?_
  -- 43: jmp _fini
  have hsTail : X86.Reaches cfg (base + 43#64)
      (X86.codeAt (base + 43#64) [0xe9#8, j0, j1, j2, j3] ∗ X86.regsOwn rb15)
      (fun pc' => ⌜pc' = tgt⌝ ∗ X86.regsOwn rb15) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 43#64)
      (disp := (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64)
      (bs := [0xe9#8, j0, j1, j2, j3]) (rb := rb15) (hext _) (by simp) (by simp) (decode_jmpRel_5 j0 j1 j2 j3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgt] at h; exact h
  refine step_bind hc43 hsTail (by sep_perm) ?_
  have hcond : rb15.readReg64 .rsp = rsp ∧ rb15.rflags.df = rb10.rflags.df ∧
      rb15.readReg64 .rbx = savedRbx ∧ rb15.readReg64 .rbp = savedRbp ∧
      rb15.readReg64 .r12 = rb10.readReg64 .r12 ∧ rb15.readReg64 .r13 = rb10.readReg64 .r13 ∧
      rb15.readReg64 .r14 = rb10.readReg64 .r14 ∧ rb15.readReg64 .r15 = rb10.readReg64 .r15 :=
    ⟨rfl,
     by change rb13.rflags.df = rb10.rflags.df; rw [agreeExcept_af_df hag13]; rfl,
     rfl, rfl,
     by change rb13.readReg64 .r12 = _; rw [agreeExcept_af_regs hag13]; rfl,
     by change rb13.readReg64 .r13 = _; rw [agreeExcept_af_regs hag13]; rfl,
     by change rb13.readReg64 .r14 = _; rw [agreeExcept_af_regs hag13]; rfl,
     by change rb13.readReg64 .r15 = _; rw [agreeExcept_af_regs hag13]; rfl⟩
  let Pex : X86Regs → X86.SepProp := fun rb15 =>
    ⌜rb15.readReg64 .rsp = rsp ∧ rb15.rflags.df = rb10.rflags.df ∧
     rb15.readReg64 .rbx = savedRbx ∧ rb15.readReg64 .rbp = savedRbp ∧
     rb15.readReg64 .r12 = rb10.readReg64 .r12 ∧ rb15.readReg64 .r13 = rb10.readReg64 .r13 ∧
     rb15.readReg64 .r14 = rb10.readReg64 .r14 ∧ rb15.readReg64 .r15 = rb10.readReg64 .r15⌝ ∗
    X86.regsOwn rb15
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl cfg tgt _)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.regsOwn rb15 ∗ (⌜pc' = tgt⌝ ∗ C ∗ X86.ptsToU64 rsp2 .full savedRbx ∗
        X86.ptsToU64 rsp1 .full savedRbp))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.pure_sepConj_intro_left hcond X86.Entails.rfl) (X86.sepExists_intro Pex rb15))) ?_
  sep_perm

/-- `__libc_exit_fini` on a 1-entry `.fini_array` (`__fini_array_end = __fini_array_start + 8`):
    loads the single function pointer at `__fini_array_start`, invokes `fnSpec`, and tail-calls
    `_fini` (`crti_fini_s4Atom` + `crtn_fini_s4Atom`). -/
theorem libc_exit_fini_fnSpecAt_one {cfg : RunCfg} {pl : LinkPlacement}
    {fnAddr : BitVec 64} {qArr : Dfrac} {fnCtx P Q : X86.SepProp} {fnSpec : FnSpec}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86ExitPlacementCore pl)
    (hOne : pl.symAddr "__fini_array_end" = pl.symAddr "__fini_array_start" + 8#64)
    (hLt : pl.symAddr "__fini_array_start" < pl.symAddr "__fini_array_end")
    (hFnCc : fnSpec.cc = sysv6Cc)
    (hFnTls : fnSpec.tls = none)
    (hFnLm : fnSpec.lm = .erased)
    (hFn : FnSpecAt cfg fnAddr fnCtx fnSpec)
    (hFnPre : ∀ args, P ⊢ fnSpec.spec.pre args)
    (hFnPost : ∀ args rets, fnSpec.spec.post args rets ⊢ Q) :
    FnSpecAt cfg (pl.atomAddr libc_exit_finiAtomId)
      (CodeAtomLoaded libc_exit_finiAtom pl ∗
        CodeAtomLoaded crti_fini_s4Atom pl ∗ CodeAtomLoaded crtn_fini_s4Atom pl ∗
        GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
        fnCtx)
      (voidTransformFnSpec
        (X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗ P)
        (X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗ Q)
        (32 + fnSpec.stackNeed)) := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr libc_exit_finiAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [voidTransformFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_exit_finiAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 48 := hb.1
  have hrealBytes : codeAtomRealizesBytes pl base 0 libc_exit_finiAtom.bytes slice
      (sortRelocsByOffset libc_exit_finiAtom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  let rEnd : RelocSite := { offset := 0x9, kind := .gotpcrel, target := .sym "__fini_array_end" true, addend := -4 }
  let rStart : RelocSite := { offset := 0x10, kind := .gotpcrel, target := .sym "__fini_array_start" true, addend := -4 }
  have hG1 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rEnd) (by decide) rfl
  obtain ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, hta1, hts1, hchk1⟩ := hG1
  have ha1Eq : [a0, a1, a2] = [0x48#8, 0x8b#8, 0x1d#8] := hta1.symm
  rcases List.cons.inj ha1Eq with ⟨rfl, ha1Eq'⟩; rcases List.cons.inj ha1Eq' with ⟨rfl, ha1Eq''⟩
  rcases List.cons.inj ha1Eq'' with ⟨rfl, _⟩
  have hG2 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rStart) (by decide) rfl
  obtain ⟨b0, b1, b2, t0, t1, t2, t3, t4, t5, t6, hta2, hts2, hchk2⟩ := hG2
  have ha2Eq : [b0, b1, b2] = [0x48#8, 0x8b#8, 0x2d#8] := hta2.symm
  rcases List.cons.inj ha2Eq with ⟨rfl, ha2Eq'⟩; rcases List.cons.inj ha2Eq' with ⟨rfl, ha2Eq''⟩
  rcases List.cons.inj ha2Eq'' with ⟨rfl, _⟩
  have hTgtFini : (base + BitVec.ofNat 64 48) + (X86.Obj.word32OfBytesLE slice 44).signExtend 64 =
      pl.atomAddr crti_fini_s4AtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x2c, kind := .plt32, target := .sym "_fini" true, addend := -4 })
      (by simp [libc_exit_finiAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_exit_finiAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hpl.fini_def 48
    dsimp only at h
    refine h.trans ?_
    change pl.symAddr "_fini" + 0#64 = _
    rw [BitVec.add_zero, hpl.fini_addr]
  obtain ⟨j0, j1, j2, j3, hJBs, hJW⟩ := slice_word32_take4 (slice := slice) (off := 44) (by omega)
  rw [← hJW] at hTgtFini
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (sub := [0x55#8]) rfl (by decide) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc1 := codeAt_atom_noReloc_eq hreal (off := 1) (len := 1) (sub := [0x53#8]) rfl (by decide) rfl
  have hc2 := codeAt_atom_noReloc_eq hreal (off := 2) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) rfl (by decide) rfl
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [s0, s1, s2, s3, s4, s5, s6] := by
    have h := codeAt_atom_subslice hreal (off := 6) (len := 7) (by decide)
    rw [show (slice.drop 6).take 7 = [s0, s1, s2, s3, s4, s5, s6] from hts1] at h; exact h
  have hc13 : X86.codeAt base slice ⊢ X86.codeAt (base + 13#64) [t0, t1, t2, t3, t4, t5, t6] := by
    have h := codeAt_atom_subslice hreal (off := 13) (len := 7) (by decide)
    rw [show (slice.drop 13).take 7 = [t0, t1, t2, t3, t4, t5, t6] from hts2] at h; exact h
  have hc20 := codeAt_atom_noReloc_eq hreal (off := 20) (len := 3) (sub := [0x48#8, 0x39#8, 0xeb#8]) rfl (by decide) rfl
  have hc23 := codeAt_atom_noReloc_eq hreal (off := 23) (len := 2) (sub := [0x76#8, 0x0a#8]) rfl (by decide) rfl
  have hc25 := codeAt_atom_noReloc_eq hreal (off := 25) (len := 4) (sub := [0x48#8, 0x83#8, 0xeb#8, 0x08#8]) rfl (by decide) rfl
  have hc29 := codeAt_atom_noReloc_eq hreal (off := 29) (len := 2) (sub := [0x31#8, 0xc0#8]) rfl (by decide) rfl
  have hc31 := codeAt_atom_noReloc_eq hreal (off := 31) (len := 2) (sub := [0xff#8, 0x13#8]) rfl (by decide) rfl
  have hc33 := codeAt_atom_noReloc_eq hreal (off := 33) (len := 2) (sub := [0xeb#8, 0xf1#8]) rfl (by decide) rfl
  have hc35 := codeAt_atom_noReloc_eq hreal (off := 35) (len := 4) (sub := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) rfl (by decide) rfl
  have hc39 := codeAt_atom_noReloc_eq hreal (off := 39) (len := 2) (sub := [0x31#8, 0xc0#8]) rfl (by decide) rfl
  have hc41 := codeAt_atom_noReloc_eq hreal (off := 41) (len := 1) (sub := [0x5b#8]) rfl (by decide) rfl
  have hc42 := codeAt_atom_noReloc_eq hreal (off := 42) (len := 1) (sub := [0x5d#8]) rfl (by decide) rfl
  have hc43 : X86.codeAt base slice ⊢ X86.codeAt (base + 43#64) [0xe9#8, j0, j1, j2, j3] := by
    have h := codeAt_atom_subslice hreal (off := 43) (len := 5) (by decide)
    have hsplit : (slice.drop 43).take 5 = (slice.drop 43).take 1 ++ (slice.drop 44).take 4 := list_take_split slice 43 1 4
    have hop : (slice.drop 43).take 1 = [0xe9#8] :=
      codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 43) (len := 1) rfl
    rw [hsplit, hop, hJBs] at h; exact h
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64) (cap - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8) (by omega) ?_
  rw [hr2, hr3, hr4]
  -- Stage 1: prologue (0..6)
  refine stage_bind_ifa (step_ifa_prologue (C := X86.codeAt base slice) (rb := rb) hext rfl hc0 hc1 hc2)
    (by dsimp only [rsp2]; sep_perm) ?_
  let rb3 := (rb.writeReg64 .rsp rsp3).setRFlags (computeSub .Q64 rsp2 8#64 false rb.rflags.df).2
  -- Stage 2: GOT loads + iter 1 + call *(%rbx) (6..fnAddr)
  refine stage_bind_ifa
    (step_exit_fini_one_iter1_call (C := X86.codeAt base slice) (rb3 := rb3) (rsp := rsp)
      (qArr := qArr) (fnAddr := fnAddr)
      hext hpl hOne hLt rfl hdf hchk1 hchk2 hc6 hc13 hc20 hc23 hc25 hc29 hc31)
    (by dsimp only [rsp4]; sep_perm) ?_
  rw [X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb9 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hr9sp, hr9bx, hr9bp, hr9df, hr9r12, hr9r13, hr9r14, hr9r15⟩ => ?_
  have hAlign4 : X86.rspAlignedEntry rsp4 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hsub : rsp4.toNat = rsp.toNat - 32 := bv64_toNat_sub_of_le (by omega)
    omega
  have hFnRun := hFn rb9 (base + 33#64) (cap - 8 - 8 - 8 - 8) (by rw [hr9sp]; exact hAlign4) hr9df (by omega)
  rw [hr9sp, hFnCc, hFnTls, hFnLm] at hFnRun
  dsimp only [tlsRes, x86V4Arch, x86V4ArchWith] at hFnRun
  simp only [X86.emp_sepConj] at hFnRun
  refine X86.Reaches.bind_at (X86.Reaches.conseq
    (X86.Entails.trans (by dsimp only [rsp4]; sep_perm :
        _ ⊢ ((fnCtx ∗ X86.regsOwn rb9 ∗ X86.retSlot rsp4 (base + 33#64) ∗
              X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗ P) ∗
          (X86.codeAt base slice ∗ CodeAtomLoaded crti_fini_s4Atom pl ∗
           CodeAtomLoaded crtn_fini_s4Atom pl ∗
           GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
           GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
           X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗
           X86.retSlot rsp retAddr ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp) ∗
           X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx) ∗ X86.ptsToUninit rsp3 8)))
      (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (hFnPre _)))))))
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame _ hFnRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb10 : X86Regs, ⌜SysvPreserved sysv6Cc rb9 rb10⌝ ∗ X86.regsOwn rb10 ∗
        X86.retSlot rsp4 (base + 33#64) ∗ X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗
        fnSpec.spec.post (readCallConvArgs sysv6Cc rb9) (readCallConvRets sysv6Cc rb10)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb10 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb9 rb10⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres10 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (fnSpec.spec.post (readCallConvArgs sysv6Cc rb9) (readCallConvRets sysv6Cc rb10) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (hFnPost _ _)) ?_
  have hr10sp : rb10.readReg64 .rsp = rsp3 := by
    have h := hpres10.1; rw [hr9sp] at h; exact h.trans (bv64_sub_k_add_8_ifa rsp 24)
  have hr10bx : rb10.readReg64 .rbx = pl.symAddr "__fini_array_start" := by
    have h := hpres10.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h' : rb10.readReg64 .rbx = rb9.readReg64 .rbx := by injection h
    rw [h', hr9bx]
  have hr10bp : rb10.readReg64 .rbp = pl.symAddr "__fini_array_start" := by
    have h := hpres10.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h' : rb10.readReg64 .rbp = rb9.readReg64 .rbp := by injection h
    rw [h', hr9bp]
  have hr10df : rb10.rflags.df = false := hpres10.2.1.trans hr9df
  refine reclaim_pushed_slot (rsp := rsp3) (v := base + 33#64) (cap := cap - 8 - 8 - 8)
    (by omega) (by omega) (by dsimp only [X86.retSlot]; rw [hr4]; sep_perm) ?_
  -- Stage 3: iter 2 exit + epilogue + tail jmp _fini (33..crti_fini_s4AtomId)
  refine stage_bind_ifa
    (step_exit_fini_one_iter2_and_epilogue (C := X86.codeAt base slice) (rb10 := rb10) (rsp := rsp)
      (savedRbx := rb.readReg64 .rbx) (savedRbp := rb.readReg64 .rbp)
      hext hr10sp hr10bx hr10bp hTgtFini hc20 hc23 hc33 hc35 hc39 hc41 hc42 hc43)
    (by dsimp only [rsp1, rsp2]; sep_perm) ?_
  rw [X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb15 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hr15sp, hr15df, hr15bx, hr15bp, hr15r12, hr15r13, hr15r14, hr15r15⟩ => ?_
  refine join_uninit_slot (rsp := rsp2) (cap := cap - 8 - 8) (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := rb.readReg64 .rbx) (cap := cap - 8) (by omega) (by omega)
    (by rw [hr2]; dsimp only [rsp2]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap) (by omega) h264
    (by dsimp only [rsp1]; sep_perm) ?_
  have hFiniRun := crti_fini_fnSpecAt (cfg := cfg) (pl := pl) hprog hpl.crtn_fini_adj 8 (Nat.le_refl _)
    rb15 retAddr cap (by rw [hr15sp]; exact halign) (hr15df.trans hr10df) (by change 8 ≤ _; omega)
  rw [hr15sp] at hFiniRun
  dsimp only [dummyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hFiniRun
  simp only [X86.emp_sepConj, X86.sepConj_emp] at hFiniRun
  refine X86.Reaches.conseq ?_ (fun pc' => ?_)
    (X86.Reaches.frame (X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗ Q) hFiniRun)
  · dsimp only [X86.retSlot]; sep_cancel
  · refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜pc' = retAddr⌝ ∗
          ((∃ₛ rb16 : X86Regs, ⌜SysvPreserved sysv6Cc rb15 rb16⌝ ∗ X86.regsOwn rb16 ∗
            X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap) ∗
            (X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗ Q)))) ?_
    refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun rb16 => X86.Entails.trans ?_ (X86.sepExists_intro _ rb16)
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜SysvPreserved sysv6Cc rb15 rb16⌝ ∗
          X86.regsOwn rb16 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr fnAddr ∗ Q)) ?_
    refine X86.pure_sepConj_elim_left fun hpres16 => ?_
    have hpres : SysvPreserved sysv6Cc rb rb16 := by
      refine sysvPreserved_of_same_calleeSaved (by rw [hpres16.1, hr15sp])
        (by rw [hpres16.2.1, hr15df, hr10df, hdf]) ?_ ?_ ?_ ?_ ?_ ?_
      · have h := hpres16.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb16.readReg64 .rbx = rb15.readReg64 .rbx := by injection h
        rw [h', hr15bx]
      · have h := hpres16.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb16.readReg64 .rbp = rb15.readReg64 .rbp := by injection h
        rw [h', hr15bp]
      · have h16 := hpres16.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h10 := hpres10.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h16' : rb16.readReg64 .r12 = rb15.readReg64 .r12 := by injection h16
        have h10' : rb10.readReg64 .r12 = rb9.readReg64 .r12 := by injection h10
        rw [h16', hr15r12, h10', hr9r12]; rfl
      · have h16 := hpres16.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h10 := hpres10.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h16' : rb16.readReg64 .r13 = rb15.readReg64 .r13 := by injection h16
        have h10' : rb10.readReg64 .r13 = rb9.readReg64 .r13 := by injection h10
        rw [h16', hr15r13, h10', hr9r13]; rfl
      · have h16 := hpres16.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h10 := hpres10.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h16' : rb16.readReg64 .r14 = rb15.readReg64 .r14 := by injection h16
        have h10' : rb10.readReg64 .r14 = rb9.readReg64 .r14 := by injection h10
        rw [h16', hr15r14, h10', hr9r14]; rfl
      · have h16 := hpres16.2.2 (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h10 := hpres10.2.2 (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h16' : rb16.readReg64 .r15 = rb15.readReg64 .r15 := by injection h16
        have h10' : rb10.readReg64 .r15 = rb9.readReg64 .r15 := by injection h10
        rw [h16', hr15r15, h10', hr9r15]; rfl
    exact X86.pure_sepConj_intro_left hpres X86.Entails.rfl

/-! ## 3. 1-Entry `__libc_start_init` (`libc_start_init_fnSpecAt_one`) -/

private theorem step_start_init_one_iter1_call {cfg : RunCfg} {pl : LinkPlacement} {C : X86.SepProp}
    [X86.SepPersistent C] {base rsp fnAddr : BitVec 64} {qArr : Dfrac} {rb5 : X86Regs}
    {s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 t6 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hpl : MuslRustX86CrtPlacementCore pl)
    (hLt : pl.symAddr "__init_array_start" < pl.symAddr "__init_array_end")
    (hrsp5 : rb5.readReg64 .rsp = rsp - 24#64)
    (hchk1 : checkGotWindow7 .gotpcrel (base + 14#64) (pl.codeTargetBase (.sym "__init_array_start" true))
      (pl.gotSlot (.sym "__init_array_start" true)) (-4) 0x48#8 0x8b#8 0x1d#8 s0 s1 s2 s3 s4 s5 s6 = true)
    (hchk2 : checkGotWindow7 .gotpcrel (base + 21#64) (pl.codeTargetBase (.sym "__init_array_end" true))
      (pl.gotSlot (.sym "__init_array_end" true)) (-4) 0x48#8 0x8b#8 0x2d#8 t0 t1 t2 t3 t4 t5 t6 = true)
    (hc11 : C ⊢ X86.codeAt (base + 11#64) [s0, s1, s2, s3, s4, s5, s6])
    (hc18 : C ⊢ X86.codeAt (base + 18#64) [t0, t1, t2, t3, t4, t5, t6])
    (hc25 : C ⊢ X86.codeAt (base + 25#64) [0x48#8, 0x39#8, 0xeb#8])
    (hc28 : C ⊢ X86.codeAt (base + 28#64) [0x73#8, 0x08#8])
    (hc30 : C ⊢ X86.codeAt (base + 30#64) [0xff#8, 0x13#8]) :
    let rb9 := (((rb5.writeReg64 .rbx (pl.symAddr "__init_array_start")).writeReg64 .rbp (pl.symAddr "__init_array_end")).setRFlags
      (computeSub .Q64 (pl.symAddr "__init_array_start") (pl.symAddr "__init_array_end") false rb5.rflags.df).2).writeReg64 .rsp (rsp - 32#64)
    X86.Reaches cfg (base + 11#64)
      (C ∗ GotSlotFrozen pl (.sym "__init_array_start" true) ∗
        GotSlotFrozen pl (.sym "__init_array_end" true) ∗
        X86.regsOwn rb5 ∗
        X86.ptsToU64 (pl.symAddr "__init_array_start") qArr fnAddr ∗
        X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = fnAddr⌝ ∗ C ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗
        GotSlotFrozen pl (.sym "__init_array_end" true) ∗
        X86.regsOwn rb9 ∗
        X86.ptsToU64 (pl.symAddr "__init_array_start") qArr fnAddr ∗
        X86.retSlot (rsp - 32#64) (base + 32#64)) := by
  intro rb9
  let rStart : RelocSite := { offset := 0xe, kind := .gotpcrel, target := .sym "__init_array_start" true, addend := -4 }
  let rEnd : RelocSite := { offset := 0x15, kind := .gotpcrel, target := .sym "__init_array_end" true, addend := -4 }
  have hStartCode : pl.codeTargetBase rStart.target = pl.symAddr "__init_array_start" := by
    simp [rStart, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.init_array_start_def]
  let rb6 := rb5.writeReg64 .rbx (pl.symAddr "__init_array_start")
  have hs5 : X86.Reaches cfg (base + 11#64)
      (X86.codeAt (base + 11#64) [s0, s1, s2, s3, s4, s5, s6] ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 18#64⌝ ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗ X86.regsOwn rb6) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 11) (r := rStart)
      (a0 := 0x48#8) (a2 := 0x1d#8) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
      (dst := .rbx) (rb := rb5) (hext _) rfl hpl.init_array_start_def rfl rfl (by decide) (by decide)
      decode_lea_rbx_rip decode_mov_rbx_rip decode_mov_rbx_imm32s hchk1
    rw [hStartCode] at h; exact h
  refine step_bind hc11 hs5 (by sep_perm) ?_
  have hEndCode : pl.codeTargetBase rEnd.target = pl.symAddr "__init_array_end" := by
    simp [rEnd, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.init_array_end_def]
  let rb7 := rb6.writeReg64 .rbp (pl.symAddr "__init_array_end")
  have hs6 : X86.Reaches cfg (base + 18#64)
      (X86.codeAt (base + 18#64) [t0, t1, t2, t3, t4, t5, t6] ∗
        GotSlotFrozen pl (.sym "__init_array_end" true) ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 25#64⌝ ∗
        GotSlotFrozen pl (.sym "__init_array_end" true) ∗ X86.regsOwn rb7) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 18) (r := rEnd)
      (a0 := 0x48#8) (a2 := 0x2d#8) (s0 := t0) (s1 := t1) (s2 := t2) (s3 := t3) (s4 := t4) (s5 := t5) (s6 := t6)
      (dst := .rbp) (rb := rb6) (hext _) rfl hpl.init_array_end_def rfl rfl (by decide) (by decide)
      decode_lea_rbp_rip decode_mov_rbp_rip decode_mov_rbp_imm32s hchk2
    rw [hEndCode] at h; exact h
  refine step_bind hc18 hs6 (by sep_perm) ?_
  let rb8 := rb7.setRFlags (computeSub .Q64 (pl.symAddr "__init_array_start") (pl.symAddr "__init_array_end") false rb7.rflags.df).2
  have hs7 : X86.Reaches cfg (base + 25#64)
      (X86.codeAt (base + 25#64) [0x48#8, 0x39#8, 0xeb#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 28#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 25#64)
      (bs := [0x48#8, 0x39#8, 0xeb#8]) (lhs := .rbx) (rhs := .rbp) (rb := rb7)
      (hext _) (by decide) (by decide) rfl
    have h7a : rb7.readReg64 .rbx = pl.symAddr "__init_array_start" := rfl
    have h7b : rb7.readReg64 .rbp = pl.symAddr "__init_array_end" := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h7a, h7b, bv64_add_ofNat] at h; exact h
  refine step_bind hc25 hs7 (by sep_perm) ?_
  have hjae1 : evalCond .ae rb8.rflags = false := by
    change evalCond .ae (computeSub .Q64 (pl.symAddr "__init_array_start") (pl.symAddr "__init_array_end") false rb7.rflags.df).2 = false
    rw [evalCond_jae_subFlags]
    have hnot : ¬ (pl.symAddr "__init_array_end" ≤ pl.symAddr "__init_array_start") := by
      intro hle
      have h1 : (pl.symAddr "__init_array_start").toNat < (pl.symAddr "__init_array_end").toNat := hLt
      have h2 : (pl.symAddr "__init_array_end").toNat ≤ (pl.symAddr "__init_array_start").toNat := hle
      omega
    simp [hnot]
  have hs8 : X86.Reaches cfg (base + 28#64)
      (X86.codeAt (base + 28#64) [0x73#8, 0x08#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 30#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 28#64) (disp := 8#64)
      (bs := [0x73#8, 0x08#8]) (cc := .ae) (rb := rb8) (hext _) (by decide) (by decide) rfl
    simp only [List.length_cons, List.length_nil, hjae1, Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat] at h; exact h
  refine step_bind hc28 hs8 (by sep_perm) ?_
  have hCall2 : X86.Reaches cfg (base + 30#64)
      (X86.codeAt (base + 30#64) [0xff#8, 0x13#8] ∗ X86.regsOwn rb8 ∗
        X86.ptsToU64 (pl.symAddr "__init_array_start") qArr fnAddr ∗ X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = fnAddr⌝ ∗ X86.regsOwn rb9 ∗
        X86.ptsToU64 (pl.symAddr "__init_array_start") qArr fnAddr ∗ X86.retSlot (rsp - 32#64) (base + 32#64)) := by
    have h := step_call_mem64 (cfg := cfg) (pc := base + 30#64) (bs := [0xff#8, 0x13#8])
      (base := .rbx) (rb := rb8) (q := qArr) (fnAddr := fnAddr)
      (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    have hr8sp : rb8.readReg64 .rsp = rsp - 24#64 := hrsp5
    have hr8bx : rb8.readReg64 .rbx = pl.symAddr "__init_array_start" := rfl
    rw [hr8sp, hr8bx, bv64_sub_sub_8 rsp 24, bv64_add_ofNat] at h; exact h
  refine step_bind hc30 hCall2 (by sep_perm) ?_
  exact X86.Reaches.mono_post (fun _ => by sep_perm) (X86.Reaches.refl cfg fnAddr _)

private theorem step_start_init_one_iter2_and_pops {cfg : RunCfg} {C : X86.SepProp}
    [X86.SepPersistent C] {base rsp startAddr endAddr savedRbx savedRbp : BitVec 64} {rb10 : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hOne : endAddr = startAddr + 8#64)
    (hr10sp : rb10.readReg64 .rsp = rsp - 24#64)
    (hr10bx : rb10.readReg64 .rbx = startAddr)
    (hr10bp : rb10.readReg64 .rbp = endAddr)
    (hc25 : C ⊢ X86.codeAt (base + 25#64) [0x48#8, 0x39#8, 0xeb#8])
    (hc28 : C ⊢ X86.codeAt (base + 28#64) [0x73#8, 0x08#8])
    (hc32 : C ⊢ X86.codeAt (base + 32#64) [0x48#8, 0x83#8, 0xc3#8, 0x08#8])
    (hc36 : C ⊢ X86.codeAt (base + 36#64) [0xeb#8, 0xf3#8])
    (hc38 : C ⊢ X86.codeAt (base + 38#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc42 : C ⊢ X86.codeAt (base + 42#64) [0x5b#8])
    (hc43 : C ⊢ X86.codeAt (base + 43#64) [0x5d#8]) :
    X86.Reaches cfg (base + 32#64)
      (C ∗ X86.regsOwn rb10 ∗ X86.ptsToU64 (rsp - 16#64) .full savedRbx ∗
        X86.ptsToU64 (rsp - 8#64) .full savedRbp)
      (fun pc' => ⌜pc' = base + 44#64⌝ ∗
        (∃ₛ rb15 : X86Regs,
          ⌜rb15.readReg64 .rsp = rsp ∧ rb15.rflags.df = rb10.rflags.df ∧
           rb15.readReg64 .rbx = savedRbx ∧ rb15.readReg64 .rbp = savedRbp ∧
           rb15.readReg64 .r12 = rb10.readReg64 .r12 ∧ rb15.readReg64 .r13 = rb10.readReg64 .r13 ∧
           rb15.readReg64 .r14 = rb10.readReg64 .r14 ∧ rb15.readReg64 .r15 = rb10.readReg64 .r15⌝ ∗
          X86.regsOwn rb15) ∗
        C ∗ X86.ptsToU64 (rsp - 16#64) .full savedRbx ∗
        X86.ptsToU64 (rsp - 8#64) .full savedRbp) := by
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  have hrsp32 : rsp3 + 8#64 = rsp2 := bv64_sub_k_add_8_ifa rsp 16
  have hrsp21 : rsp2 + 8#64 = rsp1 := bv64_sub_k_add_8_ifa rsp 8
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  -- 32: add rbx, 8 -> rbx = endAddr
  let rb11 := (rb10.writeReg64 .rbx endAddr).setRFlags (computeAdd .Q64 startAddr 8#64 false rb10.rflags.df).2
  have hsAddBx : X86.Reaches cfg (base + 32#64)
      (X86.codeAt (base + 32#64) [0x48#8, 0x83#8, 0xc3#8, 0x08#8] ∗ X86.regsOwn rb10)
      (fun pc' => ⌜pc' = base + 36#64⌝ ∗ X86.regsOwn rb11) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 32#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc3#8, 0x08#8]) (r := .rbx) (rb := rb10) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr10bx, ← hOne, bv64_add_ofNat] at h; exact h
  refine step_bind hc32 hsAddBx (by sep_perm) ?_
  -- 36: jmp 25
  have hsJmp : X86.Reaches cfg (base + 36#64)
      (X86.codeAt (base + 36#64) [0xeb#8, 0xf3#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 25#64⌝ ∗ X86.regsOwn rb11) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 36#64) (disp := 0xfffffffffffffff3#64)
      (bs := [0xeb#8, 0xf3#8]) (rb := rb11) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [BitVec.add_assoc, BitVec.add_assoc] at h
    have h25 : (36#64 : BitVec 64) + (BitVec.ofNat 64 (0 + 1 + 1) + 0xfffffffffffffff3#64) = 25#64 := rfl
    rw [h25] at h; exact h
  refine step_bind hc36 hsJmp (by sep_perm) ?_
  -- 25: cmp rbx, rbp
  let rb12 := rb11.setRFlags (computeSub .Q64 endAddr endAddr false rb11.rflags.df).2
  have hsCmp2 : X86.Reaches cfg (base + 25#64)
      (X86.codeAt (base + 25#64) [0x48#8, 0x39#8, 0xeb#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 28#64⌝ ∗ X86.regsOwn rb12) := by
    have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 25#64)
      (bs := [0x48#8, 0x39#8, 0xeb#8]) (lhs := .rbx) (rhs := .rbp) (rb := rb11)
      (hext _) (by decide) (by decide) rfl
    have hr11bx : rb11.readReg64 .rbx = endAddr := by
      simp only [rb11, readReg64_setRFlags, readReg64_writeReg64_self]
    have hr11bp : rb11.readReg64 .rbp = endAddr := by
      simp only [rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, hr10bp]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr11bx, hr11bp, bv64_add_ofNat] at h; exact h
  refine step_bind hc25 hsCmp2 (by sep_perm) ?_
  -- 28: jae 38 (taken)
  have hjae2 : evalCond .ae rb12.rflags = true := by
    change evalCond .ae (computeSub .Q64 endAddr endAddr false rb11.rflags.df).2 = true
    rw [evalCond_jae_subFlags]; simp
  have hsJae2 : X86.Reaches cfg (base + 28#64)
      (X86.codeAt (base + 28#64) [0x73#8, 0x08#8] ∗ X86.regsOwn rb12)
      (fun pc' => ⌜pc' = base + 38#64⌝ ∗ X86.regsOwn rb12) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 28#64) (disp := 8#64)
      (bs := [0x73#8, 0x08#8]) (cc := .ae) (rb := rb12) (hext _) (by decide) (by decide) rfl
    simp only [List.length_cons, List.length_nil, hjae2, ↓reduceIte, bv64_add_ofNat] at h; exact h
  refine step_bind hc28 hsJae2 (by sep_perm) ?_
  -- 38: add rsp, 8
  let rb13 := (rb12.writeReg64 .rsp rsp2).setRFlags (computeAdd .Q64 rsp3 8#64 false rb12.rflags.df).2
  have hsAddSp : X86.Reaches cfg (base + 38#64)
      (X86.codeAt (base + 38#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb12)
      (fun pc' => ⌜pc' = base + 42#64⌝ ∗ X86.regsOwn rb13) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 38#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb12) (hext _) (by decide) (by decide) rfl
    have hr12sp : rb12.readReg64 .rsp = rsp3 := by
      simp only [rb12, rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, hr10sp, rsp3]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr12sp, hrsp32, bv64_add_ofNat] at h; exact h
  refine step_bind hc38 hsAddSp (by sep_perm) ?_
  -- 42: pop rbx; 43: pop rbp
  let rb14 := (rb13.writeReg64 .rsp rsp1).writeReg64 .rbx savedRbx
  have hsPop1 : X86.Reaches cfg (base + 42#64)
      (X86.codeAt (base + 42#64) [0x5b#8] ∗ X86.regsOwn rb13 ∗ X86.ptsToU64 rsp2 .full savedRbx)
      (fun pc' => ⌜pc' = base + 43#64⌝ ∗ X86.regsOwn rb14 ∗ X86.ptsToU64 rsp2 .full savedRbx) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 42#64) (bs := [0x5b#8]) (dst := .rbx) (rb := rb13)
      (q := .full) (v := savedRbx) (hext _) (by decide) (by decide) rfl
    have hr13sp : rb13.readReg64 .rsp = rsp2 := by
      simp only [rb13, readReg64_setRFlags, readReg64_writeReg64_self]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr13sp, hrsp21, bv64_add_ofNat] at h; exact h
  refine step_bind hc42 hsPop1 (by sep_perm) ?_
  let rb15 := (rb14.writeReg64 .rsp rsp).writeReg64 .rbp savedRbp
  have hsPop2 : X86.Reaches cfg (base + 43#64)
      (X86.codeAt (base + 43#64) [0x5d#8] ∗ X86.regsOwn rb14 ∗ X86.ptsToU64 rsp1 .full savedRbp)
      (fun pc' => ⌜pc' = base + 44#64⌝ ∗ X86.regsOwn rb15 ∗ X86.ptsToU64 rsp1 .full savedRbp) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 43#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb14)
      (q := .full) (v := savedRbp) (hext _) (by decide) (by decide) rfl
    have hr14sp : rb14.readReg64 .rsp = rsp1 := by
      simp only [rb14, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq,
        not_false_eq_true]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr14sp, hrsp10, bv64_add_ofNat] at h; exact h
  refine step_bind hc43 hsPop2 (by sep_perm) ?_
  have hcond : rb15.readReg64 .rsp = rsp ∧ rb15.rflags.df = rb10.rflags.df ∧
      rb15.readReg64 .rbx = savedRbx ∧ rb15.readReg64 .rbp = savedRbp ∧
      rb15.readReg64 .r12 = rb10.readReg64 .r12 ∧ rb15.readReg64 .r13 = rb10.readReg64 .r13 ∧
      rb15.readReg64 .r14 = rb10.readReg64 .r14 ∧ rb15.readReg64 .r15 = rb10.readReg64 .r15 := by
    simp only [rb15, rb14, rb13, rb12, rb11, readReg64_writeReg64_self, readReg64_writeReg64_of_ne,
      readReg64_setRFlags, rflags_writeReg64_ifa, rflags_setRFlags_ifa,
      computeAdd_df_ifa, computeSub_df_ifa, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
  let Pex : X86Regs → X86.SepProp := fun rb15 =>
    ⌜rb15.readReg64 .rsp = rsp ∧ rb15.rflags.df = rb10.rflags.df ∧
     rb15.readReg64 .rbx = savedRbx ∧ rb15.readReg64 .rbp = savedRbp ∧
     rb15.readReg64 .r12 = rb10.readReg64 .r12 ∧ rb15.readReg64 .r13 = rb10.readReg64 .r13 ∧
     rb15.readReg64 .r14 = rb10.readReg64 .r14 ∧ rb15.readReg64 .r15 = rb10.readReg64 .r15⌝ ∗
    X86.regsOwn rb15
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl cfg (base + 44#64) _)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.regsOwn rb15 ∗ (⌜pc' = base + 44#64⌝ ∗ C ∗ X86.ptsToU64 rsp2 .full savedRbx ∗
        X86.ptsToU64 rsp1 .full savedRbp))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.pure_sepConj_intro_left hcond X86.Entails.rfl) (X86.sepExists_intro Pex rb15))) ?_
  sep_perm

/-- `__libc_start_init` on a 1-entry `.init_array` (`__init_array_end = __init_array_start + 8`):
    calls `_init` (`crti_init_s3Atom` + `crtn_init_s3Atom`), loads and invokes the single function
    pointer at `__init_array_start` via `fnSpec`, and returns. -/
theorem libc_start_init_fnSpecAt_one {cfg : RunCfg} {pl : LinkPlacement}
    {fnAddr : BitVec 64} {qArr : Dfrac} {fnCtx P Q : X86.SepProp} {fnSpec : FnSpec}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86CrtPlacementCore pl)
    (hOne : pl.symAddr "__init_array_end" = pl.symAddr "__init_array_start" + 8#64)
    (hLt : pl.symAddr "__init_array_start" < pl.symAddr "__init_array_end")
    (hFnCc : fnSpec.cc = sysv6Cc)
    (hFnTls : fnSpec.tls = none)
    (hFnLm : fnSpec.lm = .erased)
    (hFn : FnSpecAt cfg fnAddr fnCtx fnSpec)
    (hFnPre : ∀ args, P ⊢ fnSpec.spec.pre args)
    (hFnPost : ∀ args rets, fnSpec.spec.post args rets ⊢ Q) :
    FnSpecAt cfg (pl.atomAddr libc_start_initAtomId)
      (CodeAtomLoaded libc_start_initAtom pl ∗
        CodeAtomLoaded crti_init_s3Atom pl ∗ CodeAtomLoaded crtn_init_s3Atom pl ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗
        GotSlotFrozen pl (.sym "__init_array_end" true) ∗
        fnCtx)
      (voidTransformFnSpec
        (X86.ptsToU64 (pl.symAddr "__init_array_start") qArr fnAddr ∗ P)
        (X86.ptsToU64 (pl.symAddr "__init_array_start") qArr fnAddr ∗ Q)
        (32 + Nat.max 8 fnSpec.stackNeed)) := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr libc_start_initAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [voidTransformFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_start_initAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 45 := hb.1
  have hrealBytes : codeAtomRealizesBytes pl base 0 libc_start_initAtom.bytes slice
      (sortRelocsByOffset libc_start_initAtom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  have hTgtInit : (base + BitVec.ofNat 64 11) + (X86.Obj.word32OfBytesLE slice 7).signExtend 64 =
      pl.atomAddr crti_init_s3AtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x7, kind := .plt32, target := .sym "_init" true, addend := -4 })
      (by simp [libc_start_initAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_start_initAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hpl.init_def 11
    dsimp only at h
    refine h.trans ?_
    change pl.symAddr "_init" + 0#64 = _
    rw [BitVec.add_zero, hpl.init_addr]
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 7) (by omega)
  let rStart : RelocSite := { offset := 0xe, kind := .gotpcrel, target := .sym "__init_array_start" true, addend := -4 }
  let rEnd : RelocSite := { offset := 0x15, kind := .gotpcrel, target := .sym "__init_array_end" true, addend := -4 }
  have hG1 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rStart) (by decide) rfl
  obtain ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, hta1, hts1, hchk1⟩ := hG1
  have ha1Eq : [a0, a1, a2] = [0x48#8, 0x8b#8, 0x1d#8] := hta1.symm
  rcases List.cons.inj ha1Eq with ⟨rfl, ha1Eq'⟩; rcases List.cons.inj ha1Eq' with ⟨rfl, ha1Eq''⟩
  rcases List.cons.inj ha1Eq'' with ⟨rfl, _⟩
  have hG2 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rEnd) (by decide) rfl
  obtain ⟨b0, b1, b2, t0, t1, t2, t3, t4, t5, t6, hta2, hts2, hchk2⟩ := hG2
  have ha2Eq : [b0, b1, b2] = [0x48#8, 0x8b#8, 0x2d#8] := hta2.symm
  rcases List.cons.inj ha2Eq with ⟨rfl, ha2Eq'⟩; rcases List.cons.inj ha2Eq' with ⟨rfl, ha2Eq''⟩
  rcases List.cons.inj ha2Eq'' with ⟨rfl, _⟩
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (sub := [0x55#8]) rfl (by decide) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc1 := codeAt_atom_noReloc_eq hreal (off := 1) (len := 1) (sub := [0x53#8]) rfl (by decide) rfl
  have hc2 := codeAt_atom_noReloc_eq hreal (off := 2) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) rfl (by decide) rfl
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 6) (len := 5) (by decide)
    have hsplit : (slice.drop 6).take 5 = (slice.drop 6).take 1 ++ (slice.drop 7).take 4 := list_take_split slice 6 1 4
    have hop : (slice.drop 6).take 1 = [0xe8#8] :=
      codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 6) (len := 1) rfl
    rw [hsplit, hop, hCBs] at h; exact h
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 11#64) [s0, s1, s2, s3, s4, s5, s6] := by
    have h := codeAt_atom_subslice hreal (off := 11) (len := 7) (by decide)
    rw [show (slice.drop 11).take 7 = [s0, s1, s2, s3, s4, s5, s6] from hts1] at h; exact h
  have hc18 : X86.codeAt base slice ⊢ X86.codeAt (base + 18#64) [t0, t1, t2, t3, t4, t5, t6] := by
    have h := codeAt_atom_subslice hreal (off := 18) (len := 7) (by decide)
    rw [show (slice.drop 18).take 7 = [t0, t1, t2, t3, t4, t5, t6] from hts2] at h; exact h
  have hc25 := codeAt_atom_noReloc_eq hreal (off := 25) (len := 3) (sub := [0x48#8, 0x39#8, 0xeb#8]) rfl (by decide) rfl
  have hc28 := codeAt_atom_noReloc_eq hreal (off := 28) (len := 2) (sub := [0x73#8, 0x08#8]) rfl (by decide) rfl
  have hc30 := codeAt_atom_noReloc_eq hreal (off := 30) (len := 2) (sub := [0xff#8, 0x13#8]) rfl (by decide) rfl
  have hc32 := codeAt_atom_noReloc_eq hreal (off := 32) (len := 4) (sub := [0x48#8, 0x83#8, 0xc3#8, 0x08#8]) rfl (by decide) rfl
  have hc36 := codeAt_atom_noReloc_eq hreal (off := 36) (len := 2) (sub := [0xeb#8, 0xf3#8]) rfl (by decide) rfl
  have hc38 := codeAt_atom_noReloc_eq hreal (off := 38) (len := 4) (sub := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) rfl (by decide) rfl
  have hc42 := codeAt_atom_noReloc_eq hreal (off := 42) (len := 1) (sub := [0x5b#8]) rfl (by decide) rfl
  have hc43 := codeAt_atom_noReloc_eq hreal (off := 43) (len := 1) (sub := [0x5d#8]) rfl (by decide) rfl
  have hc44 := codeAt_atom_noReloc_eq hreal (off := 44) (len := 1) (sub := [0xc3#8]) rfl (by decide) rfl
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64) (cap - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8) (by omega) ?_
  rw [hr2, hr3, hr4]
  -- Stage 1: prologue (0..6)
  refine stage_bind_ifa (step_ifa_prologue (C := X86.codeAt base slice) (rb := rb) hext rfl hc0 hc1 hc2)
    (by dsimp only [rsp2]; sep_perm) ?_
  -- 6: call _init
  let rb3 := (rb.writeReg64 .rsp rsp3).setRFlags (computeSub .Q64 rsp2 8#64 false rb.rflags.df).2
  let rb4 := rb3.writeReg64 .rsp rsp4
  have hCall1 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb3 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = pl.atomAddr crti_init_s3AtomId⌝ ∗ X86.regsOwn rb4 ∗ X86.retSlot rsp4 (base + 11#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 6#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb3) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb3.readReg64 .rsp - 8#64 = rsp4 := hr4
    rw [hsp, hCW, bv64_add_ofNat, hTgtInit] at h; exact h
  refine step_bind hc6 hCall1 (by sep_perm) ?_
  have hAlign4 : X86.rspAlignedEntry rsp4 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hsub : rsp4.toNat = rsp.toNat - 32 := bv64_toNat_sub_of_le (by omega)
    omega
  have hInitRun := crti_init_fnSpecAt (cfg := cfg) (pl := pl) hprog hpl.crtn_init_adj 8 (Nat.le_refl _)
    rb4 (base + 11#64) (cap - 8 - 8 - 8 - 8) hAlign4 (by exact hdf)
    (by have h1 : 8 ≤ Nat.max 8 fnSpec.stackNeed := Nat.le_max_left _ _
        have h2 : 32 + Nat.max 8 fnSpec.stackNeed ≤ cap := hcap
        change 8 ≤ _; omega)
  have hrsp4_eq : rb4.readReg64 .rsp = rsp4 := rfl
  rw [hrsp4_eq] at hInitRun
  dsimp only [dummyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hInitRun
  simp only [X86.emp_sepConj, X86.sepConj_emp] at hInitRun
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ GotSlotFrozen pl (.sym "__init_array_start" true) ∗
      GotSlotFrozen pl (.sym "__init_array_end" true) ∗ fnCtx ∗
      X86.ptsToU64 (pl.symAddr "__init_array_start") qArr fnAddr ∗ P ∗
      X86.retSlot rsp retAddr ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp) ∗
      X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx) ∗ X86.ptsToUninit rsp3 8) hInitRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb5 : X86Regs, ⌜SysvPreserved sysv6Cc rb4 rb5⌝ ∗ X86.regsOwn rb5 ∗
        X86.retSlot rsp4 (base + 11#64) ∗ X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb5 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb4 rb5⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres5 => ?_
  have hrsp5 : rb5.readReg64 .rsp = rsp3 := by
    have h := hpres5.1; change rb5.readReg64 .rsp = rsp4 + 8#64 at h
    rw [h]; exact bv64_sub_k_add_8_ifa rsp 24
  have hdf5 : rb5.rflags.df = false := hpres5.2.1.trans hdf
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.retSlot rsp4 (base + 11#64) ∗ _)) ?_
  refine X86.Reaches.bupd_left (X86.Entails.trans
    (X86.sepConj_mono_left _ (by dsimp only [X86.retSlot, X86.ptsToU64]; exact X86.ptsTo_to_uninit rsp4 (AsmCore.leBytes64 (base + 11#64))))
    (X86.bupd_frame_r _ _)) ?_
  change X86.Reaches _ _ (X86.ptsToUninit rsp4 8 ∗ _) _
  -- Stage 2: GOT loads + iter 1 + call *(%rbx) (11..fnAddr)
  refine stage_bind_ifa
    (step_start_init_one_iter1_call (C := X86.codeAt base slice) (rb5 := rb5) (rsp := rsp)
      (qArr := qArr) (fnAddr := fnAddr)
      hext hpl hLt hrsp5 hchk1 hchk2 hc11 hc18 hc25 hc28 hc30)
    (by dsimp only [rsp4]; sep_perm) ?_
  let rb9 := (((rb5.writeReg64 .rbx (pl.symAddr "__init_array_start")).writeReg64 .rbp (pl.symAddr "__init_array_end")).setRFlags
    (computeSub .Q64 (pl.symAddr "__init_array_start") (pl.symAddr "__init_array_end") false rb5.rflags.df).2).writeReg64 .rsp rsp4
  have hFnRun := hFn rb9 (base + 32#64) (cap - 8 - 8 - 8 - 8) hAlign4 hdf5
    (by have h1 : fnSpec.stackNeed ≤ Nat.max 8 fnSpec.stackNeed := Nat.le_max_right _ _
        have h2 : 32 + Nat.max 8 fnSpec.stackNeed ≤ cap := hcap
        omega)
  have hr9sp : rb9.readReg64 .rsp = rsp4 := rfl
  rw [hr9sp, hFnCc, hFnTls, hFnLm] at hFnRun
  dsimp only [tlsRes, x86V4Arch, x86V4ArchWith] at hFnRun
  simp only [X86.emp_sepConj] at hFnRun
  refine X86.Reaches.bind_at (X86.Reaches.conseq
    (X86.Entails.trans (by dsimp only [rsp4]; sep_perm :
        _ ⊢ ((fnCtx ∗ X86.regsOwn rb9 ∗ X86.retSlot rsp4 (base + 32#64) ∗
              X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗ P) ∗
          (X86.codeAt base slice ∗
           GotSlotFrozen pl (.sym "__init_array_start" true) ∗
           GotSlotFrozen pl (.sym "__init_array_end" true) ∗
           X86.ptsToU64 (pl.symAddr "__init_array_start") qArr fnAddr ∗
           X86.retSlot rsp retAddr ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp) ∗
           X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx) ∗ X86.ptsToUninit rsp3 8)))
      (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (hFnPre _)))))))
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame _ hFnRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb10 : X86Regs, ⌜SysvPreserved sysv6Cc rb9 rb10⌝ ∗ X86.regsOwn rb10 ∗
        X86.retSlot rsp4 (base + 32#64) ∗ X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗
        fnSpec.spec.post (readCallConvArgs sysv6Cc rb9) (readCallConvRets sysv6Cc rb10)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb10 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb9 rb10⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres10 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (fnSpec.spec.post (readCallConvArgs sysv6Cc rb9) (readCallConvRets sysv6Cc rb10) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (hFnPost _ _)) ?_
  have hr10sp : rb10.readReg64 .rsp = rsp3 := by
    have h := hpres10.1; change rb10.readReg64 .rsp = rsp4 + 8#64 at h
    rw [h]; exact bv64_sub_k_add_8_ifa rsp 24
  have hr10bx : rb10.readReg64 .rbx = pl.symAddr "__init_array_start" := by
    have h := hpres10.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h
  have hr10bp : rb10.readReg64 .rbp = pl.symAddr "__init_array_end" := by
    have h := hpres10.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h
  have hr10df : rb10.rflags.df = false := hpres10.2.1.trans hdf5
  refine reclaim_pushed_slot (rsp := rsp3) (v := base + 32#64) (cap := cap - 8 - 8 - 8)
    (by omega) (by omega) (by dsimp only [X86.retSlot]; rw [hr4]; sep_perm) ?_
  -- Stage 3: iter 2 exit + epilogue pops (32..44)
  refine stage_bind_ifa
    (step_start_init_one_iter2_and_pops (C := X86.codeAt base slice) (rb10 := rb10) (rsp := rsp)
      (savedRbx := rb.readReg64 .rbx) (savedRbp := rb.readReg64 .rbp)
      hext hOne hr10sp hr10bx hr10bp hc25 hc28 hc32 hc36 hc38 hc42 hc43)
    (by dsimp only [rsp1, rsp2]; sep_perm) ?_
  rw [X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb15 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hr15sp, hr15df, hr15bx, hr15bp, hr15r12, hr15r13, hr15r14, hr15r15⟩ => ?_
  refine join_uninit_slot (rsp := rsp2) (cap := cap - 8 - 8) (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := rb.readReg64 .rbx) (cap := cap - 8) (by omega) (by omega)
    (by rw [hr2]; dsimp only [rsp2]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap) (by omega) h264
    (by dsimp only [rsp1]; sep_perm) ?_
  -- 44: ret
  let rb16 := rb15.writeReg64 .rsp (rsp + 8#64)
  have hsRet : X86.Reaches cfg (base + 44#64)
      (X86.codeAt (base + 44#64) [0xc3#8] ∗ X86.regsOwn rb15 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb16 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 44#64) (retAddr := retAddr) (rb := rb15) (q := .full) (hext _)
    dsimp only [X86.retSlot]; rw [hr15sp] at h; exact h
  refine X86.Reaches.conseq (by dsimp only [X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗
        GotSlotFrozen pl (.sym "__init_array_end" true) ∗
        X86.ptsToU64 (pl.symAddr "__init_array_start") qArr fnAddr ∗ Q)
      (step_with_code hc44 hsRet))
  have hcal : ∀ loc ∈ x86PreservedLocs, loc ≠ .gpr .rbx → loc ≠ .gpr .rbp →
      x86LocEnv rb10 loc = x86LocEnv rb loc := by
    intro loc hmem hnbx hnbp
    have h10 := hpres10.2.2 loc (by simpa [sysv6Cc, mkX86Cc] using hmem)
    have h5 := hpres5.2.2 loc (by simpa [sysv6Cc, mkX86Cc] using hmem)
    rw [h10]
    simp only [x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnbx
    · exact absurd rfl hnbp
    · exact h5
    · exact h5
    · exact h5
    · exact h5
  have hpres16 : SysvPreserved sysv6Cc rb rb16 := by
    refine sysvPreserved_of_same_calleeSaved rfl (by change rb15.rflags.df = rb.rflags.df; rw [hr15df, hr10df, hdf])
      hr15bx hr15bp ?_ ?_ ?_ ?_
    · have h := hcal (.gpr .r12) (by simp [x86PreservedLocs]) (by intro h; cases h) (by intro h; cases h)
      have h' : rb10.readReg64 .r12 = rb.readReg64 .r12 := by injection h
      exact hr15r12.trans h'
    · have h := hcal (.gpr .r13) (by simp [x86PreservedLocs]) (by intro h; cases h) (by intro h; cases h)
      have h' : rb10.readReg64 .r13 = rb.readReg64 .r13 := by injection h
      exact hr15r13.trans h'
    · have h := hcal (.gpr .r14) (by simp [x86PreservedLocs]) (by intro h; cases h) (by intro h; cases h)
      have h' : rb10.readReg64 .r14 = rb.readReg64 .r14 := by injection h
      exact hr15r14.trans h'
    · have h := hcal (.gpr .r15) (by simp [x86PreservedLocs]) (by intro h; cases h) (by intro h; cases h)
      have h' : rb10.readReg64 .r15 = rb.readReg64 .r15 := by injection h
      exact hr15r15.trans h'
  exact finish_fnSpec_post
    (PostFn := fun _ => X86.ptsToU64 (pl.symAddr "__init_array_start") qArr fnAddr ∗ Q)
    (Drop := X86.codeAt base slice ∗ GotSlotFrozen pl (.sym "__init_array_start" true) ∗
      GotSlotFrozen pl (.sym "__init_array_end" true))
    hpres16
    (by dsimp only [rsp, X86.retSlot]; sep_perm)

/-! ## 4. `crtbegin.o` `__do_init` / `__do_fini` & 1-Entry Instantiations -/

private abbrev crtRipAddr (disp : BitVec 64) : X86.MemAddr :=
  { disp := disp, ripRel := true }

private theorem bv64_add_ofNat_ifa (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem list_take_split_ifa {α : Type} (l : List α) (off k1 k2 : Nat) :
    (l.drop off).take (k1 + k2) = (l.drop off).take k1 ++ (l.drop (off + k1)).take k2 := by
  rw [List.take_add, List.drop_drop, Nat.add_comm off k1]

private theorem decode_cmp_rip_mem8_imm0 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x80#8, 0x3d#8, b0, b1, b2, b3, 0x00#8] =
      some (.alu .cmp .B8 (.mem (crtRipAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)))
        (.imm 0#64), 7) := rfl

private theorem decode_cmp_rip_mem64_imm0 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x83#8, 0x3d#8, b0, b1, b2, b3, 0x00#8] =
      some (.alu .cmp .Q64 (.mem (crtRipAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)))
        (.imm 0#64), 8) := rfl

private theorem decode_mov_rip_mem8_imm1 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xc6#8, 0x05#8, b0, b1, b2, b3, 0x01#8] =
      some (.mov .B8 (.mem (crtRipAddr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)))
        (.imm 1#64), 7) := rfl

private theorem step_cmp_rip_mem8_imm0 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {q : Dfrac} {b : BitVec 8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.mem (crtRipAddr disp)) (.imm 0#64), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let rf := (X86.computeSub .B8 (b.zeroExtend 64) 0#64 false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsTo addr q [b]) := by
  intro addr rf
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ifa)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (bs := bs) (rb := rb) (rb' := rb.setRFlags rf)
      (q := q) (memBs := [b]) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcan hmem => ?_)
  have h0 : s.mem.read8 addr = b := by
    simpa [BitVec.add_zero] using hmem 0 (by simp)
  have hdf : s.rflags.df = rb.rflags.df := by rw [← hrb]; rfl
  have hcan1 : s.mem.canRead addr 1 = true := hcan
  have hres : X86.execInstPure (.alu .cmp .B8 (.mem (crtRipAddr disp)) (.imm 0#64)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, readOpSize,
      evalAddr, evalEffectiveOffset, crtRipAddr, OpSize.bytes, opSizeMask, EvalResult.pure]
    simp only [hrip, show pc + BitVec.ofNat 64 bs.length + disp = addr from rfl,
      Bool.false_eq_true, ↓reduceIte, hcan1, Bool.not_true, h0, hdf]
    rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

private theorem step_cmp_rip_mem64_imm0 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {q : Dfrac} {v : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.mem (crtRipAddr disp)) (.imm 0#64), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let rf := (X86.computeSub .Q64 v 0#64 false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr q v) := by
  intro addr rf
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ifa)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (bs := bs) (rb := rb) (rb' := rb.setRFlags rf)
      (q := q) (memBs := AsmCore.leBytes64 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcan hmem => ?_)
  have hdf : s.rflags.df = rb.rflags.df := by rw [← hrb]; rfl
  have hcan8 : s.mem.canRead addr 8 = true := hcan
  have hread : s.mem.read64 addr = v := read64_of_leBytes_ifa hmem
  have hres : X86.execInstPure (.alu .cmp .Q64 (.mem (crtRipAddr disp)) (.imm 0#64)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, readOpSize,
      evalAddr, evalEffectiveOffset, crtRipAddr, OpSize.bytes, opSizeMask, EvalResult.pure]
    simp only [hrip, show pc + BitVec.ofNat 64 bs.length + disp = addr from rfl,
      Bool.false_eq_true, ↓reduceIte, hcan8, Bool.not_true, hread, hdf]
    rfl
  dsimp only; rw [hres]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hrb]; rfl

private theorem step_mov_rip_mem8_imm1 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {bOld : BitVec 8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem (crtRipAddr disp)) (.imm 1#64), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full [bOld])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addr .full [1#8]) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ifa)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc)
      (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (bs := bs) (rb := rb) (rb' := rb)
      (bsOld := [bOld]) (bsNew := [1#8]) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec rfl fun s hrun hrip hrb hcanW _ _ => ?_)
  have hcan1 : s.mem.canWrite addr 1 = true := hcanW
  have hres : X86.execInstPure (.mov .B8 (.mem (crtRipAddr disp)) (.imm 1#64)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr [1#8])).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, writeRmOperand, writeOpSize, readOperand,
      evalAddr, evalEffectiveOffset, crtRipAddr, OpSize.bytes, opSizeMask, EvalResult.pure]
    simp only [hrip, show pc + BitVec.ofNat 64 bs.length + disp = addr from rfl,
      Bool.false_eq_true, ↓reduceIte, hcan1, Bool.not_true]
    rfl
  dsimp only; rw [hres]
  have hlen1 : ([1#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by decide
  refine ⟨hrun, rfl, hrb, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a, mem_writeBytes_in _ _ _ hlen1,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen1 hout, rfl, rfl, rfl, rfl, rfl⟩

private theorem checkGotWindow7_cmpq_gotpcrel {place target gotSlot : BitVec 64} {addend : Int}
    {s0 s1 s2 s3 s4 s5 s6 : BitVec 8}
    (h : checkGotWindow7 .gotpcrel place target gotSlot addend
      0x48#8 0x83#8 0x3d#8 s0 s1 s2 s3 s4 s5 s6 = true) :
    s0 = 0x48#8 ∧ s1 = 0x83#8 ∧ s2 = 0x3d#8 ∧
    X86.Obj.relocInRange .gotpcrel place gotSlot addend = true ∧
    [s3, s4, s5, s6] = X86.Obj.leBytes32 (X86.Obj.relocWord32 .gotpcrel place gotSlot addend) := by
  have hDet : detectGotRelaxBytes 0x83#8 0x3d#8 s1 s2 s6 (some 0x48#8) (some s0) = none := rfl
  unfold checkGotWindow7 at h
  rw [hDet] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, ?_⟩
  simpa [patchCodeRelocBytes, X86.Obj.relocPatchBytes] using h.2

private theorem leBytes32_word32_ifa (w : BitVec 32) {b0 b1 b2 b3 : BitVec 8}
    (h : [b0, b1, b2, b3] = X86.Obj.leBytes32 w) :
    X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = w := by
  rw [h]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  dsimp only [X86.Obj.word32OfBytesLE, X86.Obj.leBytes32, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp [show k < 8 by omega]
  · split
    · simp [show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
    · split
      · simp [show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
      · simp [show k - 8 - 8 - 8 < 8 by omega, show 24 + (k - 8 - 8 - 8) = k by omega]

/-- Verified `__do_init` (`crtbegin.o`, 49 bytes) when `__initialized.1729 = 0` and
    weak `__register_frame_info` resolves to `0`: sets `__initialized.1729 := 1` and returns. -/
theorem do_init_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hRegZero : pl.targetBase (.sym "__register_frame_info" true) = 0#64) :
    FnSpecAt cfg (pl.atomAddr do_initAtomId)
      (CodeAtomLoaded do_initAtom pl ∗ GotSlotFrozen pl (.sym "__register_frame_info" true))
      (voidTransformFnSpec
        (BssDataAtomInit initialized_1729Atom pl)
        (X86.ptsTo (pl.atomAddr initialized_1729AtomId) .full [1#8]) 0) := by
  intro rb0 retAddr cap hAlign hDf _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr do_initAtomId
  let initAddr := pl.atomAddr initialized_1729AtomId
  dsimp only [voidTransformFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded do_initAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hLenS : slice.length = 49 := (codeAtomRealizesSlice_bounds hreal).1
  have hRealB : codeAtomRealizesBytes pl base 0 do_initAtom.bytes slice
      (sortRelocsByOffset do_initAtom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  have hNotTls : ∀ r, notTlsPaired do_initAtom.relocs r := by
    intro r r1 hr1; simp [do_initAtom] at hr1
    rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  let C : X86.SepProp := X86.codeAt base slice ∗ GotSlotFrozen pl (.sym "__register_frame_info" true)
  have hCPers : X86.SepPersistent C := by unfold C; infer_instance
  obtain ⟨a0, a1, a2, a3, hA4, hAW⟩ := slice_word32_take4 (slice := slice) (off := 2) (by omega)
  have hC0 : C ⊢ X86.codeAt base [0x80#8, 0x3d#8, a0, a1, a2, a3, 0x00#8] := by
    have hPre : (slice.drop 0).take 2 = [0x80#8, 0x3d#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0) (len := 2) (by decide)]; decide
    have hPost : (slice.drop 6).take 1 = [0x00#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 6) (len := 1) (by decide)]; decide
    have hEq7 : slice.take 7 = [0x80#8, 0x3d#8, a0, a1, a2, a3, 0x00#8] := by
      have h1 := list_take_split_ifa slice 0 2 5
      have h2 := list_take_split_ifa slice 2 4 1
      rw [hPre, h2, hA4, hPost, List.drop_zero] at h1; exact h1
    rw [← hEq7]
    exact X86.Entails.trans (X86.sepConj_elim_left _ _)
      (by simpa [BitVec.add_zero, base, do_initAtom] using codeAt_atom_subslice hreal (off := 0) (len := 7) (by decide))
  have hTgt0 : base + BitVec.ofNat 64 7 + (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64 = initAddr := by
    rw [hAW]
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 2, kind := .pc32, target := .atom initialized_1729AtomId 0, addend := -5 })
      (by decide) (Or.inl rfl) (hNotTls _) rfl 7
    simpa [LinkPlacement.targetBase, BitVec.add_zero, base, initAddr, do_initAtom] using h
  have hC7 : C ⊢ X86.codeAt (base + 7#64) [0x75#8, 0x27#8] := by
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact codeAt_atom_noReloc_eq hreal (off := 7) (len := 2) (by decide) (by decide) (by decide)
  obtain ⟨ga0, ga1, ga2, g0, g1, g2, g3, g4, g5, g6, hGOrig, hGSlice, hGChk⟩ :=
    codeAtomRealizesBytes_got7 hRealB (by decide) (by decide) (by decide) (by decide) (by decide)
      (r := { offset := 12, kind := .gotpcrel, target := .sym "__register_frame_info" true, addend := -5 })
      (by decide) rfl
  dsimp only at hGOrig hGSlice hGChk
  have hGOrigEq : [ga0, ga1, ga2] = [0x48#8, 0x83#8, 0x3d#8] :=
    hGOrig.symm.trans (by decide)
  simp only [List.cons.injEq, and_true] at hGOrigEq
  rcases hGOrigEq with ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, hGRng, hGBytes⟩ := checkGotWindow7_cmpq_gotpcrel hGChk
  have hC9 : C ⊢ X86.codeAt (base + 9#64) [0x48#8, 0x83#8, 0x3d#8, g3, g4, g5, g6, 0x00#8] := by
    have hPost : (slice.drop 16).take 1 = [0x00#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 16) (len := 1) (by decide)]; decide
    have hEq8 : (slice.drop 9).take 8 = [0x48#8, 0x83#8, 0x3d#8, g3, g4, g5, g6, 0x00#8] := by
      have h1 := list_take_split_ifa slice 9 7 1
      rw [hGSlice, hPost] at h1; exact h1
    rw [← hEq8]
    exact X86.Entails.trans (X86.sepConj_elim_left _ _)
      (codeAt_atom_subslice hreal (off := 9) (len := 8) (by decide))
  have hTgtGot : base + 17#64 + (X86.Obj.word32OfBytesLE [g3, g4, g5, g6] 0).signExtend 64 =
      pl.gotSlot (.sym "__register_frame_info" true) := by
    rw [leBytes32_word32_ifa _ hGBytes]
    have h := pcRel_target_eq (k := .gotpcrel) (Or.inr (Or.inr rfl))
      (base := base) (target := pl.gotSlot (.sym "__register_frame_info" true))
      (relocOff := 12) (nextOff := 17) (addend := -5) hGRng
    simpa [BitVec.add_zero] using h
  obtain ⟨m0, m1, m2, m3, hM4, hMW⟩ := slice_word32_take4 (slice := slice) (off := 19) (by omega)
  have hC17 : C ⊢ X86.codeAt (base + 17#64) [0xc6#8, 0x05#8, m0, m1, m2, m3, 0x01#8] := by
    have hPre : (slice.drop 17).take 2 = [0xc6#8, 0x05#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 17) (len := 2) (by decide)]; decide
    have hPost : (slice.drop 23).take 1 = [0x01#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 23) (len := 1) (by decide)]; decide
    have hEq7 : (slice.drop 17).take 7 = [0xc6#8, 0x05#8, m0, m1, m2, m3, 0x01#8] := by
      have h1 := list_take_split_ifa slice 17 2 5
      have h2 := list_take_split_ifa slice 19 4 1
      rw [hPre, h2, hM4, hPost] at h1; exact h1
    rw [← hEq7]
    exact X86.Entails.trans (X86.sepConj_elim_left _ _)
      (codeAt_atom_subslice hreal (off := 17) (len := 7) (by decide))
  have hTgt17 : base + 24#64 + (X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64 = initAddr := by
    rw [hMW]
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 19, kind := .pc32, target := .atom initialized_1729AtomId 0, addend := -5 })
      (by decide) (Or.inl rfl) (hNotTls _) rfl 24
    simpa [LinkPlacement.targetBase, BitVec.add_zero, base, initAddr, do_initAtom] using h
  have hC24 : C ⊢ X86.codeAt (base + 24#64) [0x74#8, 0x16#8] := by
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact codeAt_atom_noReloc_eq hreal (off := 24) (len := 2) (by decide) (by decide) (by decide)
  have hC48 : C ⊢ X86.codeAt (base + 48#64) [0xc3#8] := by
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact codeAt_atom_noReloc_eq hreal (off := 48) (len := 1) (by decide) (by decide) (by decide)
  have hGotSlot : C ⊢ X86.ptsToU64 (pl.gotSlot (.sym "__register_frame_info" true)) .discarded 0#64 := by
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    unfold GotSlotFrozen AtomSep.ObjLink.GotSlotFrozenG
    rw [hRegZero]; exact X86.Entails.rfl
  have hInitUnf : BssDataAtomInit initialized_1729Atom pl = X86.ptsTo initAddr .full [0#8] := rfl
  rw [hInitUnf]
  refine X86.Reaches.mono_pre (by unfold C; sep_perm : _ ⊢
    C ∗ X86.regsOwn rb0 ∗ X86.ptsTo initAddr .full [0#8] ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap) ?_
  let rb1 := rb0.setRFlags (X86.computeSub .B8 (BitVec.zeroExtend 64 0#8) 0#64 false rb0.rflags.df).2
  have hS1 := step_cmp_rip_mem8_imm0 (cfg := cfg) (pc := base) (q := .full) (b := 0#8) (rb := rb0)
    (hext _) (by simp) (by simp) (decode_cmp_rip_mem8_imm0 a0 a1 a2 a3)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, hTgt0] at hS1
  refine step_bind hC0 hS1 (by sep_perm) ?_
  have hS2 := step_jcc_rel (cfg := cfg) (pc := base + 7#64)
    (disp := 0x27#64) (bs := [0x75#8, 0x27#8]) (cc := .ne) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  have hNotTaken1 : X86.evalCond .ne rb1.rflags = false := by
    simp [rb1, X86.evalCond, X86.computeSub, X86Regs.setRFlags, hDf]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, hNotTaken1,
    Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat_ifa] at hS2
  refine step_bind hC7 hS2 (by sep_perm) ?_
  let rb2 := rb1.setRFlags (X86.computeSub .Q64 0#64 0#64 false rb1.rflags.df).2
  have hS3 := step_cmp_rip_mem64_imm0 (cfg := cfg) (pc := base + 9#64) (q := .discarded)
    (v := 0#64) (rb := rb1) (hext _) (by simp) (by simp)
    (decode_cmp_rip_mem64_imm0 g3 g4 g5 g6)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    bv64_add_ofNat_ifa, hTgtGot] at hS3
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C))
      (X86.sepConj_mono_right _ hGotSlot))) (by sep_perm)) ?_
  refine step_bind hC9 hS3 (by sep_perm) ?_
  have hS4 := step_mov_rip_mem8_imm1 (cfg := cfg) (pc := base + 17#64) (bOld := 0#8) (rb := rb2)
    (hext _) (by simp) (by simp) (decode_mov_rip_mem8_imm1 m0 m1 m2 m3)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    bv64_add_ofNat_ifa, hTgt17] at hS4
  refine step_bind hC17 hS4 (by sep_perm) ?_
  have hS5 := step_jcc_rel (cfg := cfg) (pc := base + 24#64)
    (disp := 0x16#64) (bs := [0x74#8, 0x16#8]) (cc := .e) (rb := rb2)
    (hext _) (by decide) (by decide) (by decide)
  have hTaken2 : X86.evalCond .e rb2.rflags = true := by
    simp [rb2, rb1, X86.evalCond, X86.computeSub, X86Regs.setRFlags, hDf]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, hTaken2,
    ↓reduceIte, bv64_add_ofNat_ifa] at hS5
  refine step_bind hC24 hS5 (by sep_perm) ?_
  have hS6 := X86.step_ret (cfg := cfg) (pc := base + 48#64) (retAddr := retAddr) (rb := rb2)
    (q := .full) (hext _)
  refine step_bind hC48 hS6 (by unfold X86.retSlot; sep_perm) ?_
  have hPres : SysvPreserved sysv6Cc rb0
      (rb2.writeReg64 .rsp (rb2.readReg64 .rsp + 8#64)) := by
    refine ⟨by simp [rb2, rb1, readReg64_writeReg64_self, readReg64_setRFlags],
      by simp [rb2, rb1, X86Regs.writeReg64, X86Regs.setRFlags, X86.computeSub, hDf],
      fun loc hloc => ?_⟩
    simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons,
      List.not_mem_nil, or_false] at hloc
    rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl cfg retAddr _)
  refine X86.pure_sepConj_elim_left fun hPc' => ?_
  refine X86.pure_sepConj_intro_left hPc' ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb2.writeReg64 .rsp (rb2.readReg64 .rsp + 8#64)))
  refine X86.pure_sepConj_intro_left hPres ?_
  have hRsp2 : rb2.readReg64 .rsp = rb0.readReg64 .rsp := rfl
  rw [hRsp2]
  refine X86.Entails.trans (by unfold X86.retSlot; sep_perm : _ ⊢
    (X86.regsOwn (rb2.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) ∗
     X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
     X86.stackBytes (rb0.readReg64 .rsp) cap ∗
     X86.ptsTo initAddr .full [1#8]) ∗ _) (X86.sepConj_elim_left _ _)

/-- Verified `__do_fini` (`crtbegin.o`, 105 bytes) when `__finalized.1738 = 0` and
    weak `__cxa_finalize` and `__deregister_frame_info` both resolve to `0`:
    sets `__finalized.1738 := 1` and returns. -/
theorem do_fini_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hCxaZero : pl.targetBase (.sym "__cxa_finalize" true) = 0#64)
    (hDeregZero : pl.targetBase (.sym "__deregister_frame_info" true) = 0#64) :
    FnSpecAt cfg (pl.atomAddr do_finiAtomId)
      (CodeAtomLoaded do_finiAtom pl ∗
       GotSlotFrozen pl (.sym "__cxa_finalize" true) ∗
       GotSlotFrozen pl (.sym "__deregister_frame_info" true))
      (voidTransformFnSpec
        (BssDataAtomInit finalized_1738Atom pl)
        (X86.ptsTo (pl.atomAddr finalized_1738AtomId) .full [1#8]) 0) := by
  intro rb0 retAddr cap hAlign hDf _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr do_finiAtomId
  let finAddr := pl.atomAddr finalized_1738AtomId
  dsimp only [voidTransformFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded do_finiAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hLenS : slice.length = 105 := (codeAtomRealizesSlice_bounds hreal).1
  have hRealB : codeAtomRealizesBytes pl base 0 do_finiAtom.bytes slice
      (sortRelocsByOffset do_finiAtom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  have hNotTls : ∀ r, notTlsPaired do_finiAtom.relocs r := by
    have hNo : ∀ r1 ∈ do_finiAtom.relocs, r1.kind ≠ .tlsgd ∧ r1.kind ≠ .tlsld := by decide
    intro r r1 hr1
    exact ⟨fun h => absurd h (hNo r1 hr1).1, fun h => absurd h (hNo r1 hr1).2⟩
  let C : X86.SepProp := X86.codeAt base slice ∗
    GotSlotFrozen pl (.sym "__cxa_finalize" true) ∗
    GotSlotFrozen pl (.sym "__deregister_frame_info" true)
  have hCPers : X86.SepPersistent C := by unfold C; infer_instance
  obtain ⟨a0, a1, a2, a3, hA4, hAW⟩ := slice_word32_take4 (slice := slice) (off := 2) (by omega)
  have hC0 : C ⊢ X86.codeAt base [0x80#8, 0x3d#8, a0, a1, a2, a3, 0x00#8] := by
    have hPre : (slice.drop 0).take 2 = [0x80#8, 0x3d#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0) (len := 2) (by decide)]; decide
    have hPost : (slice.drop 6).take 1 = [0x00#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 6) (len := 1) (by decide)]; decide
    have hEq7 : slice.take 7 = [0x80#8, 0x3d#8, a0, a1, a2, a3, 0x00#8] := by
      have h1 := list_take_split_ifa slice 0 2 5
      have h2 := list_take_split_ifa slice 2 4 1
      rw [hPre, h2, hA4, hPost, List.drop_zero] at h1; exact h1
    rw [← hEq7]
    exact X86.Entails.trans (X86.sepConj_elim_left _ _)
      (by simpa [BitVec.add_zero, base, do_finiAtom] using codeAt_atom_subslice hreal (off := 0) (len := 7) (by decide))
  have hTgt0 : base + BitVec.ofNat 64 7 + (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64 = finAddr := by
    rw [hAW]
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 2, kind := .pc32, target := .atom finalized_1738AtomId 0, addend := -5 })
      (by decide) (Or.inl rfl) (hNotTls _) rfl 7
    simpa [LinkPlacement.targetBase, BitVec.add_zero, base, finAddr, do_finiAtom] using h
  have hC7 : C ⊢ X86.codeAt (base + 7#64) [0x75#8, 0x5f#8] := by
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact codeAt_atom_noReloc_eq hreal (off := 7) (len := 2) (by decide) (by decide) (by decide)
  obtain ⟨ga0, ga1, ga2, g0, g1, g2, g3, g4, g5, g6, hGOrig, hGSlice, hGChk⟩ :=
    codeAtomRealizesBytes_got7 hRealB (by decide) (by decide) (by decide) (by decide) (by decide)
      (r := { offset := 12, kind := .gotpcrel, target := .sym "__cxa_finalize" true, addend := -5 })
      (by decide) rfl
  dsimp only at hGOrig hGSlice hGChk
  have hGOrigEq : [ga0, ga1, ga2] = [0x48#8, 0x83#8, 0x3d#8] :=
    hGOrig.symm.trans (by decide)
  simp only [List.cons.injEq, and_true] at hGOrigEq
  rcases hGOrigEq with ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, hGRng, hGBytes⟩ := checkGotWindow7_cmpq_gotpcrel hGChk
  have hC9 : C ⊢ X86.codeAt (base + 9#64) [0x48#8, 0x83#8, 0x3d#8, g3, g4, g5, g6, 0x00#8] := by
    have hPost : (slice.drop 16).take 1 = [0x00#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 16) (len := 1) (by decide)]; decide
    have hEq8 : (slice.drop 9).take 8 = [0x48#8, 0x83#8, 0x3d#8, g3, g4, g5, g6, 0x00#8] := by
      have h1 := list_take_split_ifa slice 9 7 1
      rw [hGSlice, hPost] at h1; exact h1
    rw [← hEq8]
    exact X86.Entails.trans (X86.sepConj_elim_left _ _)
      (codeAt_atom_subslice hreal (off := 9) (len := 8) (by decide))
  have hTgtCxa : base + 17#64 + (X86.Obj.word32OfBytesLE [g3, g4, g5, g6] 0).signExtend 64 =
      pl.gotSlot (.sym "__cxa_finalize" true) := by
    rw [leBytes32_word32_ifa _ hGBytes]
    have h := pcRel_target_eq (k := .gotpcrel) (Or.inr (Or.inr rfl))
      (base := base) (target := pl.gotSlot (.sym "__cxa_finalize" true))
      (relocOff := 12) (nextOff := 17) (addend := -5) hGRng
    simpa [BitVec.add_zero] using h
  obtain ⟨m0, m1, m2, m3, hM4, hMW⟩ := slice_word32_take4 (slice := slice) (off := 19) (by omega)
  have hC17 : C ⊢ X86.codeAt (base + 17#64) [0xc6#8, 0x05#8, m0, m1, m2, m3, 0x01#8] := by
    have hPre : (slice.drop 17).take 2 = [0xc6#8, 0x05#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 17) (len := 2) (by decide)]; decide
    have hPost : (slice.drop 23).take 1 = [0x01#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 23) (len := 1) (by decide)]; decide
    have hEq7 : (slice.drop 17).take 7 = [0xc6#8, 0x05#8, m0, m1, m2, m3, 0x01#8] := by
      have h1 := list_take_split_ifa slice 17 2 5
      have h2 := list_take_split_ifa slice 19 4 1
      rw [hPre, h2, hM4, hPost] at h1; exact h1
    rw [← hEq7]
    exact X86.Entails.trans (X86.sepConj_elim_left _ _)
      (codeAt_atom_subslice hreal (off := 17) (len := 7) (by decide))
  have hTgt17 : base + 24#64 + (X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64 = finAddr := by
    rw [hMW]
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 19, kind := .pc32, target := .atom finalized_1738AtomId 0, addend := -5 })
      (by decide) (Or.inl rfl) (hNotTls _) rfl 24
    simpa [LinkPlacement.targetBase, BitVec.add_zero, base, finAddr, do_finiAtom] using h
  have hC24 : C ⊢ X86.codeAt (base + 24#64) [0x74#8, 0x2e#8] := by
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact codeAt_atom_noReloc_eq hreal (off := 24) (len := 2) (by decide) (by decide) (by decide)
  obtain ⟨da0, da1, da2, d0, d1, d2, d3, d4, d5, d6, hDOrig, hDSlice, hDChk⟩ :=
    codeAtomRealizesBytes_got7 hRealB (by decide) (by decide) (by decide) (by decide) (by decide)
      (r := { offset := 75, kind := .gotpcrel, target := .sym "__deregister_frame_info" true, addend := -5 })
      (by decide) rfl
  dsimp only at hDOrig hDSlice hDChk
  have hDOrigEq : [da0, da1, da2] = [0x48#8, 0x83#8, 0x3d#8] :=
    hDOrig.symm.trans (by decide)
  simp only [List.cons.injEq, and_true] at hDOrigEq
  rcases hDOrigEq with ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, hDRng, hDBytes⟩ := checkGotWindow7_cmpq_gotpcrel hDChk
  have hC72 : C ⊢ X86.codeAt (base + 72#64) [0x48#8, 0x83#8, 0x3d#8, d3, d4, d5, d6, 0x00#8] := by
    have hPost : (slice.drop 79).take 1 = [0x00#8] := by
      rw [codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 79) (len := 1) (by decide)]; decide
    have hEq8 : (slice.drop 72).take 8 = [0x48#8, 0x83#8, 0x3d#8, d3, d4, d5, d6, 0x00#8] := by
      have h1 := list_take_split_ifa slice 72 7 1
      rw [hDSlice, hPost] at h1; exact h1
    rw [← hEq8]
    exact X86.Entails.trans (X86.sepConj_elim_left _ _)
      (codeAt_atom_subslice hreal (off := 72) (len := 8) (by decide))
  have hTgtDereg : base + 80#64 + (X86.Obj.word32OfBytesLE [d3, d4, d5, d6] 0).signExtend 64 =
      pl.gotSlot (.sym "__deregister_frame_info" true) := by
    rw [leBytes32_word32_ifa _ hDBytes]
    have h := pcRel_target_eq (k := .gotpcrel) (Or.inr (Or.inr rfl))
      (base := base) (target := pl.gotSlot (.sym "__deregister_frame_info" true))
      (relocOff := 75) (nextOff := 80) (addend := -5) hDRng
    simpa [BitVec.add_zero] using h
  have hC80 : C ⊢ X86.codeAt (base + 80#64) [0x74#8, 0x16#8] := by
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact codeAt_atom_noReloc_eq hreal (off := 80) (len := 2) (by decide) (by decide) (by decide)
  have hC104 : C ⊢ X86.codeAt (base + 104#64) [0xc3#8] := by
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact codeAt_atom_noReloc_eq hreal (off := 104) (len := 1) (by decide) (by decide) (by decide)
  have hGotCxa : C ⊢ X86.ptsToU64 (pl.gotSlot (.sym "__cxa_finalize" true)) .discarded 0#64 := by
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans (X86.sepConj_elim_left _ _) ?_)
    unfold GotSlotFrozen AtomSep.ObjLink.GotSlotFrozenG
    rw [hCxaZero]; exact X86.Entails.rfl
  have hGotDereg : C ⊢ X86.ptsToU64 (pl.gotSlot (.sym "__deregister_frame_info" true)) .discarded 0#64 := by
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans (X86.sepConj_elim_right _ _) ?_)
    unfold GotSlotFrozen AtomSep.ObjLink.GotSlotFrozenG
    rw [hDeregZero]; exact X86.Entails.rfl
  have hFinUnf : BssDataAtomInit finalized_1738Atom pl = X86.ptsTo finAddr .full [0#8] := rfl
  rw [hFinUnf]
  refine X86.Reaches.mono_pre (by unfold C; sep_perm : _ ⊢
    C ∗ X86.regsOwn rb0 ∗ X86.ptsTo finAddr .full [0#8] ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap) ?_
  let rb1 := rb0.setRFlags (X86.computeSub .B8 (BitVec.zeroExtend 64 0#8) 0#64 false rb0.rflags.df).2
  have hS1 := step_cmp_rip_mem8_imm0 (cfg := cfg) (pc := base) (q := .full) (b := 0#8) (rb := rb0)
    (hext _) (by simp) (by simp) (decode_cmp_rip_mem8_imm0 a0 a1 a2 a3)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, hTgt0] at hS1
  refine step_bind hC0 hS1 (by sep_perm) ?_
  have hS2 := step_jcc_rel (cfg := cfg) (pc := base + 7#64)
    (disp := 0x5f#64) (bs := [0x75#8, 0x5f#8]) (cc := .ne) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  have hNotTaken1 : X86.evalCond .ne rb1.rflags = false := by
    simp [rb1, X86.evalCond, X86.computeSub, X86Regs.setRFlags, hDf]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, hNotTaken1,
    Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat_ifa] at hS2
  refine step_bind hC7 hS2 (by sep_perm) ?_
  let rb2 := rb1.setRFlags (X86.computeSub .Q64 0#64 0#64 false rb1.rflags.df).2
  have hS3 := step_cmp_rip_mem64_imm0 (cfg := cfg) (pc := base + 9#64) (q := .discarded)
    (v := 0#64) (rb := rb1) (hext _) (by simp) (by simp)
    (decode_cmp_rip_mem64_imm0 g3 g4 g5 g6)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    bv64_add_ofNat_ifa, hTgtCxa] at hS3
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C))
      (X86.sepConj_mono_right _ hGotCxa))) (by sep_perm)) ?_
  refine step_bind hC9 hS3 (by sep_perm) ?_
  have hS4 := step_mov_rip_mem8_imm1 (cfg := cfg) (pc := base + 17#64) (bOld := 0#8) (rb := rb2)
    (hext _) (by simp) (by simp) (decode_mov_rip_mem8_imm1 m0 m1 m2 m3)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    bv64_add_ofNat_ifa, hTgt17] at hS4
  refine step_bind hC17 hS4 (by sep_perm) ?_
  have hS5 := step_jcc_rel (cfg := cfg) (pc := base + 24#64)
    (disp := 0x2e#64) (bs := [0x74#8, 0x2e#8]) (cc := .e) (rb := rb2)
    (hext _) (by decide) (by decide) (by decide)
  have hTaken2 : X86.evalCond .e rb2.rflags = true := by
    simp [rb2, rb1, X86.evalCond, X86.computeSub, X86Regs.setRFlags, hDf]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, hTaken2,
    ↓reduceIte, bv64_add_ofNat_ifa] at hS5
  refine step_bind hC24 hS5 (by sep_perm) ?_
  let rb3 := rb2.setRFlags (X86.computeSub .Q64 0#64 0#64 false rb2.rflags.df).2
  have hS6 := step_cmp_rip_mem64_imm0 (cfg := cfg) (pc := base + 72#64) (q := .discarded)
    (v := 0#64) (rb := rb2) (hext _) (by simp) (by simp)
    (decode_cmp_rip_mem64_imm0 d3 d4 d5 d6)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    bv64_add_ofNat_ifa, hTgtDereg] at hS6
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C))
      (X86.sepConj_mono_right _ hGotDereg))) (by sep_perm)) ?_
  refine step_bind hC72 hS6 (by sep_perm) ?_
  have hS7 := step_jcc_rel (cfg := cfg) (pc := base + 80#64)
    (disp := 0x16#64) (bs := [0x74#8, 0x16#8]) (cc := .e) (rb := rb3)
    (hext _) (by decide) (by decide) (by decide)
  have hTaken3 : X86.evalCond .e rb3.rflags = true := by
    simp [rb3, rb2, rb1, X86.evalCond, X86.computeSub, X86Regs.setRFlags, hDf]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, hTaken3,
    ↓reduceIte, bv64_add_ofNat_ifa] at hS7
  refine step_bind hC80 hS7 (by sep_perm) ?_
  have hS8 := X86.step_ret (cfg := cfg) (pc := base + 104#64) (retAddr := retAddr) (rb := rb3)
    (q := .full) (hext _)
  refine step_bind hC104 hS8 (by unfold X86.retSlot; sep_perm) ?_
  have hPres : SysvPreserved sysv6Cc rb0
      (rb3.writeReg64 .rsp (rb3.readReg64 .rsp + 8#64)) := by
    refine ⟨by simp [rb3, rb2, rb1, readReg64_writeReg64_self, readReg64_setRFlags],
      by simp [rb3, rb2, rb1, X86Regs.writeReg64, X86Regs.setRFlags, X86.computeSub, hDf],
      fun loc hloc => ?_⟩
    simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons,
      List.not_mem_nil, or_false] at hloc
    rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl cfg retAddr _)
  refine X86.pure_sepConj_elim_left fun hPc' => ?_
  refine X86.pure_sepConj_intro_left hPc' ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb3.writeReg64 .rsp (rb3.readReg64 .rsp + 8#64)))
  refine X86.pure_sepConj_intro_left hPres ?_
  have hRsp3 : rb3.readReg64 .rsp = rb0.readReg64 .rsp := rfl
  rw [hRsp3]
  refine X86.Entails.trans (by unfold X86.retSlot; sep_perm : _ ⊢
    (X86.regsOwn (rb3.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) ∗
     X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
     X86.stackBytes (rb0.readReg64 .rsp) cap ∗
     X86.ptsTo finAddr .full [1#8]) ∗ _) (X86.sepConj_elim_left _ _)

/-- Verified 1-entry `__libc_start_init` invoking `_init` and `crtbegin.o`'s `__do_init`. -/
theorem libc_start_init_do_init_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (qArr : Dfrac) (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86CrtPlacementCore pl)
    (hOne : pl.symAddr "__init_array_end" = pl.symAddr "__init_array_start" + 8#64)
    (hLt : pl.symAddr "__init_array_start" < pl.symAddr "__init_array_end")
    (hRegZero : pl.targetBase (.sym "__register_frame_info" true) = 0#64) :
    FnSpecAt cfg (pl.atomAddr libc_start_initAtomId)
      (CodeAtomLoaded libc_start_initAtom pl ∗
       CodeAtomLoaded crti_init_s3Atom pl ∗ CodeAtomLoaded crtn_init_s3Atom pl ∗
       GotSlotFrozen pl (.sym "__init_array_start" true) ∗
       GotSlotFrozen pl (.sym "__init_array_end" true) ∗
       (CodeAtomLoaded do_initAtom pl ∗ GotSlotFrozen pl (.sym "__register_frame_info" true)))
      (voidTransformFnSpec
        (X86.ptsToU64 (pl.symAddr "__init_array_start") qArr (pl.atomAddr do_initAtomId) ∗
         BssDataAtomInit initialized_1729Atom pl)
        (X86.ptsToU64 (pl.symAddr "__init_array_start") qArr (pl.atomAddr do_initAtomId) ∗
         X86.ptsTo (pl.atomAddr initialized_1729AtomId) .full [1#8])
        40) :=
  libc_start_init_fnSpecAt_one hprog hpl hOne hLt rfl rfl rfl
    (do_init_fnSpecAt hprog hRegZero) (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl)

/-- Verified 1-entry `__libc_exit_fini` invoking `crtbegin.o`'s `__do_fini` and `_fini`. -/
theorem libc_exit_fini_do_fini_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (qArr : Dfrac) (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86ExitPlacementCore pl)
    (hOne : pl.symAddr "__fini_array_end" = pl.symAddr "__fini_array_start" + 8#64)
    (hLt : pl.symAddr "__fini_array_start" < pl.symAddr "__fini_array_end")
    (hCxaZero : pl.targetBase (.sym "__cxa_finalize" true) = 0#64)
    (hDeregZero : pl.targetBase (.sym "__deregister_frame_info" true) = 0#64) :
    FnSpecAt cfg (pl.atomAddr libc_exit_finiAtomId)
      (CodeAtomLoaded libc_exit_finiAtom pl ∗
       CodeAtomLoaded crti_fini_s4Atom pl ∗ CodeAtomLoaded crtn_fini_s4Atom pl ∗
       GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
       GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
       (CodeAtomLoaded do_finiAtom pl ∗
        GotSlotFrozen pl (.sym "__cxa_finalize" true) ∗
        GotSlotFrozen pl (.sym "__deregister_frame_info" true)))
      (voidTransformFnSpec
        (X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr (pl.atomAddr do_finiAtomId) ∗
         BssDataAtomInit finalized_1738Atom pl)
        (X86.ptsToU64 (pl.symAddr "__fini_array_start") qArr (pl.atomAddr do_finiAtomId) ∗
         X86.ptsTo (pl.atomAddr finalized_1738AtomId) .full [1#8])
        32) :=
  libc_exit_fini_fnSpecAt_one hprog hpl hOne hLt rfl rfl rfl
    (do_fini_fnSpecAt hprog hCxaZero hDeregZero)
    (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl)

end VerifiedLibraries.MuslRustX86

end
