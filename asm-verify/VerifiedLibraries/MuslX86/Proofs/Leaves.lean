/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Proofs.Spec
import VerifiedLibraries.MuslX86.Proofs.StepHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Musl Leaf Runtime Atoms (`VerifiedLibraries.MuslX86.Proofs.Leaves`)

Proves canonical `ProofLib.X86.ABI.FnSpecAt` contracts for the leaf runtime atoms:
1. No-op stubs (`initAtom`, `init_sspAtom`, `funcs_on_exitAtom`: `_init`, `__init_ssp`, `_fini`,
   `__funcs_on_exit`, `__stdio_exit`);
2. `__errno_location` / `___errno_location` (`errno_locationAtom`);
3. `__syscall_ret` (`syscall_retAtom`, success path);
4. `libc_exit_fini` (`libc_exit_finiAtom`, empty `.fini_array` → `_fini`);
5. `libc_start_init` (`libc_start_initAtom`, `_init` + empty `.init_array`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Reusable Stepping & Unpacking Combinators -/

theorem sysvPreserved_of_same_calleeSaved {rb rb' : X86Regs}
    (hrsp : rb'.readReg64 .rsp = rb.readReg64 .rsp + 8#64)
    (hdf : rb'.rflags.df = rb.rflags.df)
    (hrbx : rb'.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rb'.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rb'.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rb'.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rb'.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rb'.readReg64 .r15 = rb.readReg64 .r15) :
    SysvPreserved sysv6Cc rb rb' := by
  refine ⟨hrsp, hdf, fun loc hmem => ?_⟩
  simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [x86LocEnv, hrbx, hrbp, hr12, hr13, hr14, hr15]

theorem step_with_code {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C P Q R : X86.SepProp} [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)) :
    X86.Reaches cfg pc (C ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ C ∗ Q) := by
  have hdup : C ⊢ (C ∗ P) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C)) (X86.sepConj_mono_right _ hcode)
  refine X86.Reaches.conseq ?_ (fun _ => by sep_perm) (X86.Reaches.frame C hstep)
  exact X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)

/-- Execute one instruction step extracted from persistent code context `C`, framing `F`, and
    continuing at `nextPc`. -/
theorem step_bind {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C P Q R F Pre : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Pre ⊢ (C ∗ R ∗ F))
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc Pre post := by
  refine X86.Reaches.bind_at ?_ hcont
  refine X86.Reaches.conseq (X86.Entails.trans hpre (by sep_perm)) (fun _ => by sep_perm)
    (X86.Reaches.frame F (step_with_code hcode hstep))

theorem bv64_add_ofNat (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem reaches_of_codeAtomLoaded {cfg : RunCfg} {pc : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ slice : List (BitVec 8), codeAtomRealizesSlice atom pl slice = true →
      X86.Reaches cfg pc (X86.codeAt (pl.atomAddr atom.id) slice ∗ R) post) :
    X86.Reaches cfg pc (CodeAtomLoaded atom pl ∗ R) post := by
  have hsub : CodeAtomLoaded atom pl ⊢
      (∃ₛ slice, ⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 0) ((slice.drop 0).take atom.bytes.length)) :=
    codeAtomLoaded_subslice (off := 0) (len := atom.bytes.length) (Nat.le_of_eq (Nat.zero_add _))
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hsub) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun slice => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 0) ((slice.drop 0).take atom.bytes.length) ∗ R))) ?_
  refine X86.reaches_pure_elim fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have htake : (slice.drop 0).take atom.bytes.length = slice := by
    rw [List.drop_zero, ← hb.1, List.take_length]
  have haddr : pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id := BitVec.add_zero _
  rw [htake, haddr]
  exact h slice hreal

theorem reaches_stackBytes_cap {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : cap ≤ 2 ^ 64 → X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post) :
    X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (X86.extract_pers (X86.stackBytes_length_le rsp cap))) ?_
  rw [X86.sepConj_assoc]
  exact X86.reaches_pure_elim h

theorem reclaim_pushed_slot {cfg : RunCfg} {pc rsp v : BitVec 64} {cap : Nat}
    {P F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hpre : P ⊢ (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToU64 (rsp - 8#64) .full v) ∗ F)
    (hk : X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ F) post) :
    X86.Reaches cfg pc P post := by
  refine X86.Reaches.bupd_left ?_ hk
  refine X86.Entails.trans hpre ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.retSlot_pop_join (rsp := rsp) (retAddr := v) h8 h264)) ?_
  exact X86.bupd_frame_r _ _

theorem split_stackBytes_pre {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hk : X86.Reaches cfg pc ((X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗ R) post) :
    X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post :=
  X86.Reaches.mono_pre (X86.sepConj_mono_left _ (by rw [X86.stackBytes_split_eq h8 h264]; exact X86.Entails.rfl)) hk

theorem slice_word32_take4 {slice : List (BitVec 8)} {off : Nat} (h : off + 4 ≤ slice.length) :
    ∃ b0 b1 b2 b3,
      (slice.drop off).take 4 = [b0, b1, b2, b3] ∧
      X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = X86.Obj.word32OfBytesLE slice off := by
  have hlen4 : ((slice.drop off).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]; omega
  rcases ht : (slice.drop off).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · cases rest with
    | cons _ _ => simp [ht] at hlen4
    | nil =>
      refine ⟨b0, b1, b2, b3, rfl, ?_⟩
      unfold X86.Obj.word32OfBytesLE
      have hget : ∀ k < 4, slice.getD (off + k) 0#8 = [b0, b1, b2, b3].getD k 0#8 := by
        intro k hk
        have := congrArg (fun l => l.getD k 0#8) ht
        simp only [List.getD, List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop] at this
        exact this
      have g0 := hget 0 (by omega); have g1 := hget 1 (by omega)
      have g2 := hget 2 (by omega); have g3 := hget 3 (by omega)
      simp only [Nat.add_zero] at g0
      rw [g0, g1, g2, g3]

private theorem codeAt_subslice_eq {base : BitVec 64} {bs sub : List (BitVec 8)}
    {off len : Nat} (hsub : off + len ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64)
    (heq : (bs.drop off).take len = sub) :
    X86.codeAt base bs ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact ProofLib.X86.Lowering.codeAt_subslice hsub h264

private theorem codeAt_atom_noReloc_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice sub : List (BitVec 8)} (hreal : codeAtomRealizesSlice atom pl slice = true)
    {off len : Nat} (hno : sliceHasNoReloc atom.relocs off len = true)
    (hoff : off + len ≤ atom.bytes.length) (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact codeAt_atom_slice_of_noReloc hreal hno hoff

/-! ## 2. Six-Byte No-Op Frame Stub (`push rbp; mov rbp, rsp; pop rbp; ret`) -/

/-- Generic `FnSpecAt` proof for any 6-byte `push rbp; mov rbp, rsp; pop rbp; ret` no-op stub
    (`initAtom`, `init_sspAtom`, `funcs_on_exitAtom`). -/
theorem dummy6_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {atom : CodeAtom}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hbytes : atom.bytes = [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x5d#8, 0xc3#8])
    (hrel : atom.relocs = []) (sn : Nat) (hsn : 8 ≤ sn) :
    FnSpecAt cfg (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) (dummyFnSpec sn) := by
  intro rb retAddr cap _ hdf hcap
  have h8 : 8 ≤ cap := Nat.le_trans hsn hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr atom.id
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  let bs6 : List (BitVec 8) := [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x5d#8, 0xc3#8]
  have hcodeAll : CodeAtomLoaded atom pl ⊢ X86.codeAt base bs6 := by
    dsimp only [bs6]; rw [← hbytes]; exact codeAtomLoaded_bytes_noReloc hrel
  have hc0 : X86.codeAt base bs6 ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := bs6) (off := 0) (len := 1)
      (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base bs6 ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_subslice_eq (base := base) (bs := bs6) (off := 1) (len := 3) (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base bs6 ⊢ X86.codeAt (base + 4#64) [0x5d#8] :=
    codeAt_subslice_eq (base := base) (bs := bs6) (off := 4) (len := 1) (by decide) (by decide) (by decide)
  have hc5 : X86.codeAt base bs6 ⊢ X86.codeAt (base + 5#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := bs6) (off := 5) (len := 1) (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_cap fun h264 => ?_
  refine split_stackBytes_pre h8 h264 ?_
  -- 0: push rbp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  -- 1: mov rbp, rsp
  let rb2 := rb1.writeReg64 .rbp rsp1
  have hs1 : X86.Reaches cfg (base + 1#64)
      (X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb2) := by
    have hr1 : rb1.readReg64 .rsp = rsp1 := rfl
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp)
      (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    rw [hr1] at h
    simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc1 hs1 (by sep_perm) ?_
  -- 4: pop rbp
  let rb3 := (rb2.writeReg64 .rsp (rsp1 + 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  have hrsp_back : rsp1 + 8#64 = rsp := by dsimp only [rsp1]; rw [BitVec.sub_add_cancel]
  have hs2 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x5d#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have hr2 : rb2.readReg64 .rsp = rsp1 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 4#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb2)
      (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
    rw [hr2] at h
    simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc4 hs2 (by sep_perm) ?_
  -- Reclaim pushed rbp slot back into `stackBytes rsp cap`.
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap) h8 h264
    (by sep_perm) ?_
  -- 5: ret
  let rb4 := rb3.writeReg64 .rsp (rsp + 8#64)
  have hs3 : X86.Reaches cfg (base + 5#64)
      (X86.codeAt (base + 5#64) [0xc3#8] ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb4 ∗ X86.retSlot rsp retAddr) := by
    have hr3 : rb3.readReg64 .rsp = rsp := by
      simp [rb3, hrsp_back, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
    have h := step_ret (cfg := cfg) (pc := base + 5#64) (retAddr := retAddr) (rb := rb3) (q := .full) (hext _)
    rw [hr3] at h
    simpa [rb4, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.emp)
      (step_with_code hc5 hs3))
  have hpres : SysvPreserved sysv6Cc rb rb4 := by
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [rb4, rb3, rb2, rb1, rsp, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ (X86.regsOwn rb4 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.emp) ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_elim_left _ _) ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb4)
  exact X86.pure_sepConj_intro_left hpres X86.Entails.rfl

theorem init_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr initAtomId) (CodeAtomLoaded initAtom pl) (dummyFnSpec 32) :=
  dummy6_fnSpecAt (atom := initAtom) hprog rfl rfl 32 (by decide)

theorem init_ssp_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr init_sspAtomId) (CodeAtomLoaded init_sspAtom pl) (dummyFnSpec 32) :=
  dummy6_fnSpecAt (atom := init_sspAtom) hprog rfl rfl 32 (by decide)

theorem funcs_on_exit_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr funcs_on_exitAtomId) (CodeAtomLoaded funcs_on_exitAtom pl) (dummyFnSpec 32) :=
  dummy6_fnSpecAt (atom := funcs_on_exitAtom) hprog rfl rfl 32 (by decide)

/-! ## 3. `__errno_location` / `___errno_location` (`errno_locationAtom`) -/

theorem errno_location_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {tp : BitVec 64}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr errno_locationAtomId) (CodeAtomLoaded errno_locationAtom pl)
      (errnoLocationFnSpec tp) := by
  intro rb retAddr cap _ hdf hcap
  dsimp only [errnoLocationFnSpec, tlsRes]
  have h8 : 8 ≤ cap := Nat.le_trans (show 8 ≤ 16 by decide) hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr errno_locationAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  have hcodeAll : CodeAtomLoaded errno_locationAtom pl ⊢ X86.codeAt base errno_locationAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base errno_locationAtom.bytes ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := errno_locationAtom.bytes)
      (off := 0) (len := 1) (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base errno_locationAtom.bytes ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_subslice_eq (base := base) (bs := errno_locationAtom.bytes) (off := 1) (len := 3)
      (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base errno_locationAtom.bytes ⊢
      X86.codeAt (base + 4#64) [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_subslice_eq (base := base) (bs := errno_locationAtom.bytes) (off := 4) (len := 9)
      (by decide) (by decide) (by decide)
  have hcd : X86.codeAt base errno_locationAtom.bytes ⊢ X86.codeAt (base + 13#64) [0x48#8, 0x83#8, 0xc0#8, 0x34#8] :=
    codeAt_subslice_eq (base := base) (bs := errno_locationAtom.bytes) (off := 13) (len := 4)
      (by decide) (by decide) (by decide)
  have hc11 : X86.codeAt base errno_locationAtom.bytes ⊢ X86.codeAt (base + 17#64) [0x5d#8] :=
    codeAt_subslice_eq (base := base) (bs := errno_locationAtom.bytes) (off := 17) (len := 1)
      (by decide) (by decide) (by decide)
  have hc12 : X86.codeAt base errno_locationAtom.bytes ⊢ X86.codeAt (base + 18#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := errno_locationAtom.bytes) (off := 18) (len := 1)
      (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_cap fun h264 => ?_
  refine split_stackBytes_pre h8 h264 ?_
  -- 0: push rbp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  -- 1: mov rbp, rsp
  let rb2 := rb1.writeReg64 .rbp rsp1
  have hs1 : X86.Reaches cfg (base + 1#64)
      (X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb2) := by
    have hr1 : rb1.readReg64 .rsp = rsp1 := rfl
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp)
      (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    rw [hr1] at h
    simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc1 hs1 (by sep_perm) ?_
  -- 4: mov rax, fs:[0]
  let rb3 := rb2.writeReg64 .rax tp
  have hs2 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb2 ∗ X86.fsBaseOwnAt .discarded tp ∗ TlsSelfPtr tp)
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗ X86.regsOwn rb3 ∗ X86.fsBaseOwnAt .discarded tp ∗ TlsSelfPtr tp) := by
    have h := step_mov_rax_fs0 (cfg := cfg) (pc := base + 4#64) (fsVal := tp) (v := tp) (rb := rb2)
      (dqFs := .discarded) (q := .discarded) (hext _)
    simpa [rb3, TlsSelfPtr, bv64_add_ofNat] using h
  refine step_bind hc4 hs2 (by sep_perm) ?_
  -- 13: add rax, 0x34
  let rb4 := (rb3.writeReg64 .rax (tp + 0x34#64)).setRFlags (computeAdd .Q64 tp 0x34#64 false rb3.rflags.df).2
  have hs3 : X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) [0x48#8, 0x83#8, 0xc0#8, 0x34#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 17#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 13#64)
      (bs := [0x48#8, 0x83#8, 0xc0#8, 0x34#8]) (imm := 0x34#64) (r := .rax)
      (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    have hrax : rb3.readReg64 .rax = tp := rfl
    rw [hrax] at h
    simpa [rb4, bv64_add_ofNat] using h
  refine step_bind hcd hs3 (by sep_perm) ?_
  -- 17: pop rbp
  let rb5 := (rb4.writeReg64 .rsp (rsp1 + 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  have hrsp_back : rsp1 + 8#64 = rsp := by dsimp only [rsp1]; rw [BitVec.sub_add_cancel]
  have hs4 : X86.Reaches cfg (base + 17#64)
      (X86.codeAt (base + 17#64) [0x5d#8] ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 18#64⌝ ∗ X86.regsOwn rb5 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have hr4 : rb4.readReg64 .rsp = rsp1 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 17#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb4)
      (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
    rw [hr4] at h
    simpa [rb5, bv64_add_ofNat] using h
  refine step_bind hc11 hs4 (by sep_perm) ?_
  -- Reclaim pushed rbp slot
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap) h8 h264
    (by sep_perm) ?_
  -- 18: ret
  let rb6 := rb5.writeReg64 .rsp (rsp + 8#64)
  have hs5 : X86.Reaches cfg (base + 18#64)
      (X86.codeAt (base + 18#64) [0xc3#8] ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb6 ∗ X86.retSlot rsp retAddr) := by
    have hr5 : rb5.readReg64 .rsp = rsp := by
      simp [rb5, hrsp_back, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
    have h := step_ret (cfg := cfg) (pc := base + 18#64) (retAddr := retAddr) (rb := rb5) (q := .full) (hext _)
    rw [hr5] at h
    simpa [rb6, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ X86.fsBaseOwnAt .discarded tp ∗ TlsSelfPtr tp ∗
      x86V4Arch.ditInv .erased) (step_with_code hc12 hs5))
  have hpres : SysvPreserved sysv6Cc rb rb6 := by
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [rb6, rb5, rb4, rb3, rb2, rb1, rsp, computeAdd, X86Regs.readReg64, X86Regs.writeReg64,
        X86Regs.setRFlags, RegFile.get, RegFile.set]
  have hret : readCallConvRets sysv6Cc rb6 = [.int .w64 (tp + 0x34#64)] := by
    simp [sysv6Cc, readCallConvRets_rax, rb6, rb5, rb4, X86Regs.readReg64, X86Regs.writeReg64,
      X86Regs.setRFlags, RegFile.get, RegFile.set]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ (X86.regsOwn rb6 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ TlsSelfPtr tp) ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_elim_left _ _) ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb6)
  refine X86.pure_sepConj_intro_left hpres ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  exact X86.pure_sepConj_intro_left hret X86.Entails.rfl

/-! ## 4. `__syscall_ret` (`syscall_retAtom`, Success Path) -/

/-- Fast success-path contract for `__syscall_ret(r)` (`r < 0xfffffffffffff001#64`):
    executes `mov rax, rdi; cmp rdi, -4095; jb 0x2b; ret` with zero stack or TLS requirements. -/
theorem syscall_ret_ok_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {r : BitVec 64}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr syscall_retAtomId) (CodeAtomLoaded syscall_retAtom pl)
      (syscallRetOkFnSpec r) := by
  intro rb retAddr cap _ hdf _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr syscall_retAtom.id
  let rsp := rb.readReg64 .rsp
  dsimp only [syscallRetOkFnSpec, sysv6Cc, readCallConvArgs_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = r ∧ r < 0xfffffffffffff001#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hlt⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded syscall_retAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xf8#8] := by
    have h := codeAt_atom_noReloc_eq hreal (sub := [0x48#8, 0x89#8, 0xf8#8]) (off := 0) (len := 3)
      (by decide) (by decide) (by decide)
    simpa [base, BitVec.add_zero] using h
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x81#8, 0xff#8, 0x01#8, 0xf0#8, 0xff#8, 0xff#8] :=
    codeAt_atom_noReloc_eq hreal (off := 3) (len := 7) (by decide) (by decide) (by decide)
  have hca : X86.codeAt base slice ⊢ X86.codeAt (base + 10#64) [0x72#8, 0x1f#8] :=
    codeAt_atom_noReloc_eq hreal (off := 10) (len := 2) (by decide) (by decide) (by decide)
  have hc2b : X86.codeAt base slice ⊢ X86.codeAt (base + 43#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 43) (len := 1) (by decide) (by decide) (by decide)
  -- 0: mov rax, rdi
  let rb1 := rb.writeReg64 .rax r
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x48#8, 0x89#8, 0xf8#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 3#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base)
      (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi)
      (rb := rb) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi] at h
    exact h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 3: cmp rdi, -4095
  let rb2 := rb1.setRFlags (computeSub .Q64 r 0xfffffffffffff001#64 false rb1.rflags.df).2
  have hs1 : X86.Reaches cfg (base + 3#64)
      (X86.codeAt (base + 3#64) [0x48#8, 0x81#8, 0xff#8, 0x01#8, 0xf0#8, 0xff#8, 0xff#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 10#64⌝ ∗ X86.regsOwn rb2) := by
    have hrdi1 : rb1.readReg64 .rdi = r := hrdi
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 3#64)
      (bs := [0x48#8, 0x81#8, 0xff#8, 0x01#8, 0xf0#8, 0xff#8, 0xff#8])
      (imm := 0xfffffffffffff001#64) (r := .rdi)
      (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    rw [hrdi1] at h
    simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc3 hs1 (by sep_perm) ?_
  -- 10: jb 0x2b
  have hcond : evalCond .b rb2.rflags = true := by
    dsimp only [rb2, X86Regs.setRFlags]; rw [evalCond_jb_subFlags]; exact decide_eq_true hlt
  have hs2 : X86.Reaches cfg (base + 10#64)
      (X86.codeAt (base + 10#64) [0x72#8, 0x1f#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 43#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 10#64) (bs := [0x72#8, 0x1f#8])
      (disp := 0x1f#64) (cc := .b) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    simpa [hcond, bv64_add_ofNat] using h
  refine step_bind hca hs2 (by sep_perm) ?_
  -- 43: ret
  let rb3 := rb2.writeReg64 .rsp (rsp + 8#64)
  have hs3 : X86.Reaches cfg (base + 43#64)
      (X86.codeAt (base + 43#64) [0xc3#8] ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr) := by
    have hr2 : rb2.readReg64 .rsp = rsp := rfl
    have h := step_ret (cfg := cfg) (pc := base + 43#64) (retAddr := retAddr) (rb := rb2) (q := .full) (hext _)
    rw [hr2] at h
    simpa [rb3, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
      (step_with_code hc2b hs3))
  have hpres : SysvPreserved sysv6Cc rb rb3 := by
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [rb3, rb2, rb1, rsp, computeSub, X86Regs.readReg64, X86Regs.writeReg64,
        X86Regs.setRFlags, RegFile.get, RegFile.set]
  have hret : readCallConvRets sysv6Cc rb3 = [.int .w64 r] := by
    simp [sysv6Cc, readCallConvRets_rax, rb3, rb2, rb1, X86Regs.readReg64, X86Regs.writeReg64,
      X86Regs.setRFlags, RegFile.get, RegFile.set]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ (X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap) ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_elim_left _ _) ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb3)
  refine X86.pure_sepConj_intro_left hpres ?_
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ X86.emp)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  exact X86.pure_intro hret

/-! ## 5. `libc_exit_fini` (`libc_exit_finiAtom`, Empty `.fini_array` → `_fini`) -/

theorem libc_exit_fini_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslX86ExitPlacement pl) :
    FnSpecAt cfg (pl.atomAddr libc_exit_finiAtomId)
      (CodeAtomLoaded libc_exit_finiAtom pl ∗ CodeAtomLoaded funcs_on_exitAtom pl)
      (dummyFnSpec 32) := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr libc_exit_finiAtom.id
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_exit_finiAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have h54 : slice.length = 54 := hb.1
  have hsimple : ∀ r' ∈ libc_exit_finiAtom.relocs,
      r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by
    intro r' hr'; simp [libc_exit_finiAtom] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨e0, e1, e2, e3, hEndBs, hEndVal⟩ :=
    codeAtomRealizesSlice_abs32_val hreal hsimple
      (r := { offset := 0x1, kind := .abs32, target := .sym "__fini_array_end" true, addend := 0 })
      (by simp [libc_exit_finiAtom]) rfl hpl.fini_array_end_def rfl
  obtain ⟨s0, s1, s2, s3, hStartBs, hStartVal⟩ :=
    codeAtomRealizesSlice_abs32s_val hreal hsimple
      (r := { offset := 0x8, kind := .abs32s, target := .sym "__fini_array_start" true, addend := 0 })
      (by simp [libc_exit_finiAtom]) rfl hpl.fini_array_start_def rfl
  have hFiniPc : (base + BitVec.ofNat 64 54) + (X86.Obj.word32OfBytesLE slice 50).signExtend 64 =
      pl.atomAddr funcs_on_exitAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x32, kind := .plt32, target := .sym "_fini" true, addend := -4 })
      (by simp [libc_exit_finiAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_exit_finiAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.fini_def 54
    simpa [base, LinkPlacement.targetBase, hpl.fini_addr] using h
  obtain ⟨f0, f1, f2, f3, hFiniBs, hFiniW⟩ := slice_word32_take4 (slice := slice) (off := 50) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0xb9#8, e0, e1, e2, e3] := by
    have h := codeAt_atom_subslice hreal (off := 0) (len := 5) (by decide)
    have hsplit : (slice.drop 0).take 5 = (slice.drop 0).take 1 ++ (slice.drop 1).take 4 :=
      list_take_split slice 0 1 4
    have hop : (slice.drop 0).take 1 = [0xb9#8] := by
      simpa [libc_exit_finiAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0) (len := 1) (by decide)
    rw [hsplit, hop, hEndBs] at h; simpa [base, BitVec.add_zero] using h
  have hc5 : X86.codeAt base slice ⊢ X86.codeAt (base + 5#64) [0x48#8, 0x81#8, 0xf9#8, s0, s1, s2, s3] := by
    have h := codeAt_atom_subslice hreal (off := 5) (len := 7) (by decide)
    have hsplit : (slice.drop 5).take 7 = (slice.drop 5).take 3 ++ (slice.drop 8).take 4 :=
      list_take_split slice 5 3 4
    have hop : (slice.drop 5).take 3 = [0x48#8, 0x81#8, 0xf9#8] := by
      simpa [libc_exit_finiAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 5) (len := 3) (by decide)
    rw [hsplit, hop, hStartBs] at h; simpa [base] using h
  have hc12 : X86.codeAt base slice ⊢ X86.codeAt (base + 12#64) [0x76#8, 0x21#8] :=
    codeAt_atom_noReloc_eq hreal (off := 12) (len := 2) (by decide) (by decide) (by decide)
  have hc47 : X86.codeAt base slice ⊢ X86.codeAt (base + 47#64) [0x31#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 47) (len := 2) (by decide) (by decide) (by decide)
  have hc49 : X86.codeAt base slice ⊢ X86.codeAt (base + 49#64) [0xe9#8, f0, f1, f2, f3] := by
    have h := codeAt_atom_subslice hreal (off := 49) (len := 5) (by decide)
    have hsplit : (slice.drop 49).take 5 = (slice.drop 49).take 1 ++ (slice.drop 50).take 4 :=
      list_take_split slice 49 1 4
    have hop : (slice.drop 49).take 1 = [0xe9#8] := by
      simpa [libc_exit_finiAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 49) (len := 1) (by decide)
    rw [hsplit, hop, hFiniBs] at h; simpa [base] using h
  -- 0: mov ecx, __fini_array_end
  let endAddr := pl.symAddr "__fini_array_end"
  let startAddr := pl.symAddr "__fini_array_start"
  let rb1 := rb.writeReg64 .rcx endAddr
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0xb9#8, e0, e1, e2, e3] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base) (dst := .rcx) (rb := rb)
      (hext _) (by simp) (by simp) (decode_mov_ecx_imm32 e0 e1 e2 e3)
    have ht : (((X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0).zeroExtend 64).truncate 32).zeroExtend 64 = endAddr := by
      have hz : ((X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0).zeroExtend 64).truncate 32 =
          X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _
        simp [hi]
      rw [hz]; exact hEndVal
    rw [ht] at h
    exact h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 5: cmp rcx, __fini_array_start
  let rb2 := rb1.setRFlags (computeSub .Q64 endAddr startAddr false rb1.rflags.df).2
  have hs1 : X86.Reaches cfg (base + 5#64)
      (X86.codeAt (base + 5#64) [0x48#8, 0x81#8, 0xf9#8, s0, s1, s2, s3] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 12#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 5#64) (r := .rcx) (rb := rb1)
      (hext _) (by simp) (by simp) (decode_cmp_rcx_imm32s s0 s1 s2 s3)
    have hrcx : rb1.readReg64 .rcx = endAddr := rfl
    rw [hrcx, hStartVal] at h
    simpa [rb2, startAddr, LinkPlacement.targetBase, bv64_add_ofNat] using h
  refine step_bind hc5 hs1 (by sep_perm) ?_
  -- 12: jbe 0x2f (47)
  have hcond : evalCond .be rb2.rflags = true := by
    dsimp only [rb2, X86Regs.setRFlags]; rw [evalCond_jbe_subFlags]; exact decide_eq_true hpl.fini_array_empty
  have hs2 : X86.Reaches cfg (base + 12#64)
      (X86.codeAt (base + 12#64) [0x76#8, 0x21#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 47#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 12#64) (bs := [0x76#8, 0x21#8])
      (disp := 0x21#64) (cc := .be) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    simpa [hcond, bv64_add_ofNat] using h
  refine step_bind hc12 hs2 (by sep_perm) ?_
  -- 47: xor eax, eax
  let rb3Base := (rb2.writeReg64 .rax 0#64).setRFlags (computeLogicFlags .D32 0#64 rb2.rflags.df).1
  have hs3 : X86.Reaches cfg (base + 47#64)
      (X86.codeAt (base + 47#64) [0x31#8, 0xc0#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 49#64⌝ ∗
        ∃ₛ rb3 : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb3Base rb3⌝ ∗ X86.regsOwn rb3) := by
    have h := step_xor_reg32_self (cfg := cfg) (pc := base + 47#64) (bs := [0x31#8, 0xc0#8])
      (r := .rax) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    simpa [rb3Base, bv64_add_ofNat] using h
  refine step_bind hc47 hs3 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb3 : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb3Base rb3⌝ ∗ X86.regsOwn rb3) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb3 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜X86Regs.agreeExcept 0#16 { af := true } rb3Base rb3⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hag => ?_
  -- 49: jmp _fini (tail-call)
  have hs4 : X86.Reaches cfg (base + 49#64)
      (X86.codeAt (base + 49#64) [0xe9#8, f0, f1, f2, f3] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = pl.atomAddr funcs_on_exitAtomId⌝ ∗ X86.regsOwn rb3) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 49#64) (rb := rb3)
      (hext _) (by simp) (by simp) (decode_jmpRel_5 f0 f1 f2 f3)
    have htgt : base + 49#64 + BitVec.ofNat 64 5 + (X86.Obj.word32OfBytesLE [f0, f1, f2, f3] 0).signExtend 64 =
        pl.atomAddr funcs_on_exitAtomId := by
      rw [hFiniW, bv64_add_ofNat]; exact hFiniPc
    simpa [htgt] using h
  refine step_bind hc49 hs4 (by sep_perm) ?_
  -- Close via `funcs_on_exit_fnSpecAt`
  have hrsp3 : rb3.readReg64 .rsp = rsp := by
    rw [agreeExcept_af_regs hag .rsp]; rfl
  have hdf3 : rb3.rflags.df = false := by
    rw [agreeExcept_af_df hag]; exact hdf
  have hFini := funcs_on_exit_fnSpecAt (cfg := cfg) (pl := pl) hprog rb3 retAddr cap
    (hrsp3 ▸ halign) hdf3 hcap
  rw [hrsp3] at hFini
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hFini
  · refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded funcs_on_exitAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ X86.emp) ∗ _)) ?_
    exact X86.sepConj_elim_left _ _
  · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    refine X86.pure_sepConj_elim_left fun hpres3 => ?_
    have hloc := hpres3.sysv_gprs lookup_sysv6Cc
    have hpres : SysvPreserved sysv6Cc rb rb' :=
      sysvPreserved_of_same_calleeSaved (by rw [hpres3.rsp_eq, hrsp3])
        (by rw [hpres3.df_eq, hdf3, hdf])
        (by rw [hloc.1, agreeExcept_af_regs hag .rbx]; rfl)
        (by rw [hloc.2.1, agreeExcept_af_regs hag .rbp]; rfl)
        (by rw [hloc.2.2.1, agreeExcept_af_regs hag .r12]; rfl)
        (by rw [hloc.2.2.2.1, agreeExcept_af_regs hag .r13]; rfl)
        (by rw [hloc.2.2.2.2.1, agreeExcept_af_regs hag .r14]; rfl)
        (by rw [hloc.2.2.2.2.2, agreeExcept_af_regs hag .r15]; rfl)
    exact X86.pure_sepConj_intro_left hpres X86.Entails.rfl

end VerifiedLibraries.MuslX86

end
